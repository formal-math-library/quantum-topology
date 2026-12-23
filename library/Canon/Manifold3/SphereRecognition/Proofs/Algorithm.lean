/-
The algorithm that recognises the 3-sphere, from the theorems on normal spheres.
-/
import Canon.Lemmas.NormalSurface.Gluing.WeightBound
import Canon.Lemmas.NormalSurfaces.Decide.CrushLoop
import Canon.Lemmas.NormalSurfaces.Orientation.SignOrientation
import Canon.Lemmas.NormalSurfaces.Orientation.Signs
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Manifold3.SphereRecognition.Proofs.ListedGluing
import Canon.NormalSurfaces.ZeroEfficient.Proofs.TwoVertices
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The algorithm that recognises the 3-sphere

The tetrahedra are glued, connectedness and coherent signs are tested, and the crushing loop is
run.  A piece that it leaves is a sphere exactly when it has two vertices or when the search finds
coordinates of an octagonal sphere.

## Main results

* `NormalSurfaces.exists_algorithm_sphere_recognition_of`: the algorithm, from the soundness of a
  crushing step and the two theorems on almost normal spheres.

This file contains lemmas and auxiliary definitions only.
-/

open Metric TetrahedralGluing Manifold3

namespace NormalSurfaces

/-- Two vertices, or coordinates of an octagonal sphere. -/
def spherePieceTest (c : List ℕ) : Bool :=
  hasTwoVerticesList c || NormalSurface.sphereSearch c

/-- The answer from the list of a gluing. -/
def recogniseSphere (c : List ℕ) : Bool :=
  bif isConnectedList c && hasSignsList c then
    ((crushLoop c).map (·.all spherePieceTest)).getD false
  else false

/-- A computable test of all members of a list is computable. -/
theorem computable_list_all {β : Type*} [Primcodable β] {p : β → Bool} (hp : Computable p) :
    Computable fun L : List β => L.all p := by
  have hstep : Computable fun q : List β × ℕ × Bool =>
      q.2.2 && ((q.1[q.2.1]?).map p).getD true :=
    Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.option_getD (Computable.option_map
        (Computable.list_getElem?.comp Computable.fst (Computable.fst.comp Computable.snd))
        (hp.comp Computable.snd).to₂) (Computable.const true))
  have key : ∀ (L : List β) (k : ℕ),
      (Nat.rec true (fun i s => s && ((L[i]?).map p).getD true) k : Bool) = (L.take k).all p := by
    intro L k
    induction k with
    | zero => simp
    | succ k ih =>
      show (_ && _) = _
      rw [ih, List.take_add_one, List.all_append]
      rcases L[k]? with _ | a <;> simp
  exact (Computable.nat_rec Computable.list_length (Computable.const true) hstep.to₂).of_eq
    fun L => by rw [key, List.take_length]

/-- The algorithm is computable. -/
theorem computable_recogniseSphere : Computable recogniseSphere :=
  Computable.cond (Primrec.and.comp primrec_isConnectedList primrec_hasSignsList).to_comp
    (Computable.option_getD
      (Computable.option_map primrec_crushLoop.to_comp
        ((computable_list_all (Primrec.or.to_comp.comp primrec_hasTwoVerticesList.to_comp
          NormalSurface.computable_sphereSearch)).comp Computable.snd).to₂)
      (Computable.const false))
    (Computable.const false)

/-- What is asked of gluings without normal spheres other than vertex links: an almost normal
sphere makes a sphere, and a sphere with one vertex has an octagonal one. -/
structure HasZeroEfficientTheory : Prop where
  /-- An almost normal sphere makes the manifold a sphere. -/
  homeomorph : ∀ {n : ℕ} (g : TetrahedralGluing (Fin n)) [ConnectedSpace g.space],
    TopManifold.IsClosedManifold 3 g.space → Nonempty (TopManifold.Orientation 3 g.space) →
    (∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) →
    (∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
    Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- A sphere with one vertex has an octagonal almost normal sphere. -/
  octagonal : ∀ {n : ℕ} (g : TetrahedralGluing (Fin n)) [ConnectedSpace g.space],
    TopManifold.IsClosedManifold 3 g.space → Nonempty (TopManifold.Orientation 3 g.space) →
    (∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) →
    (∀ p q : Fin n × Fin 4, g.vertex p.1 p.2 = g.vertex q.1 q.2) →
    Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
    ∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The test is right on the pieces of the loop. -/
theorem spherePieceTest_iff (hZ : HasZeroEfficientTheory) {t : ℕ}
    {T : Σ k, TetrahedralGluing (Fin k)} (hT : IsLoopPiece t T)
    (hN : ∀ S : Set T.2.space, T.2.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, T.2.IsVertexLink v S) :
    spherePieceTest T.2.numberList = true ↔
      Nonempty (T.2.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨-, hcon, hM, ε, hε⟩ := hT
  have hO := nonempty_orientation_of_isSigning hM hε
  have hrev := T.2.hasNoReversedEdge_of_isClosedManifold hM
  rw [spherePieceTest, Bool.or_eq_true, hasTwoVerticesList_iff,
    (T.2.isCellDictionary hrev).sphereSearch_eq_true_iff hrev hN]
  constructor
  · rintro (⟨p, q, h⟩ | ⟨S, ⟨t₀, A, B, hA, h⟩, hS⟩)
    · exact hZ.homeomorph _ hM hO hN (exists_almostNormal_sphere_of_two_vertices _ hM h)
    · exact hZ.homeomorph _ hM hO hN ⟨S, ⟨t₀, A, B, Or.inl hA, h⟩,
        not_hasParallelTube_of_isOctagonalAlmostNormalSurface ⟨t₀, A, B, hA, h⟩, hS⟩
  · intro h
    by_cases h2 : ∃ p q : Fin T.1 × Fin 4, T.2.vertex p.1 p.2 ≠ T.2.vertex q.1 q.2
    · exact Or.inl h2
    · push Not at h2
      exact Or.inr (hZ.octagonal _ hM hO hN h2 h)

/-- A gluing of the 3-sphere is connected and has signs. -/
theorem connectedSpace_and_hasSigns_of_homeomorph_sphere {n : ℕ} (g : TetrahedralGluing (Fin n))
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (e : g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ConnectedSpace g.space ∧ HasSigns g := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  have hcon : ConnectedSpace g.space := e.symm.surjective.connectedSpace e.symm.continuous
  refine ⟨hcon, exists_isSigning_of_subsingleton_homology hM ?_⟩
  have := AlgebraicTopology.subsingleton_singularHomology_sphere (R := ℤ)
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 1) (d := 3) one_ne_zero (by norm_num)
  exact ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of g.space) (Y := TopCat.of _) e)).toLinearEquiv).subsingleton

/-- The answer is right on gluings that are closed manifolds. -/
theorem recogniseSphere_iff (hstep : IsSoundStep) (hZ : HasZeroEfficientTheory) {n : ℕ}
    (g : TetrahedralGluing (Fin n)) (hM : TopManifold.IsClosedManifold 3 g.space) :
    recogniseSphere g.numberList = true ↔
      Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  by_cases h : ConnectedSpace g.space ∧ HasSigns g
  · rw [recogniseSphere,
      show isConnectedList g.numberList = true from (isConnectedList_iff g).2 h.1,
      show hasSignsList g.numberList = true from (hasSignsList_iff g).2 h.2, Bool.and_self,
      cond_true]
    rcases crushLoop_spec hstep (g := g) ⟨le_rfl, h.1, hM, h.2⟩ with ⟨e, hS⟩ | ⟨L, e, hL, hiff⟩
    · simpa [e] using hS
    · rw [e, hiff, Option.map_some, Option.getD_some, List.all_eq_true]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun T hT => spherePieceTest_iff hZ (hL T hT).1 (hL T hT).2
  · refine iff_of_false (fun hr => h ?_) fun ⟨e⟩ =>
      h (connectedSpace_and_hasSigns_of_homeomorph_sphere g hM e)
    simp only [recogniseSphere, Bool.cond_eq_ite] at hr
    split_ifs at hr with hc
    rw [Bool.and_eq_true] at hc
    exact ⟨(isConnectedList_iff g).1 hc.1, (hasSignsList_iff g).1 hc.2⟩

/-- **The algorithm that recognises the 3-sphere, from the theorems on normal spheres.** -/
theorem exists_algorithm_sphere_recognition_of (hstep : IsSoundStep)
    (hZ : HasZeroEfficientTheory) :
    ∃ f : ℕ × List (List ℕ) →. Bool, Partrec f ∧
      ∀ c : ℕ × List (List ℕ), IsTriangulatedClosedManifold c →
        ∃ b : Bool, b ∈ f c ∧
          (b = true ↔
            Nonempty (tetrahedraSpace c ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  refine ⟨fun c => Part.some (recogniseSphere (listedGluing c)),
    (computable_recogniseSphere.comp computable_listedGluing).partrec, fun c hc => ?_⟩
  obtain ⟨g, hg, ⟨e⟩⟩ := exists_gluing_of_isTriangulatedClosedManifold hc
  refine ⟨_, Part.mem_some _, ?_⟩
  rw [← hg, recogniseSphere_iff hstep hZ g (hc.2.of_homeomorph e.symm)]
  exact ⟨fun ⟨h⟩ => ⟨e.symm.trans h⟩, fun ⟨h⟩ => ⟨e.trans h⟩⟩

end NormalSurfaces
