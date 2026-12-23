/-
The sign change on the traces of disjoint triangles.
-/
import Canon.Lemmas.QuantumTrace.SLn.DisjointFaces
import Canon.Lemmas.QuantumTrace.SLn.TorusSign

/-!
# The sign change on the cut traces of disjoint triangles

Let `σ` send `w` to `-w`.  A value `φ₀` of the webs of one triangle is invariant under the sign
change when the semilinear sign change of the torus sends each value to itself times `-1` for
every vertex of the web.  A cut trace of it on disjoint triangles then has the same invariance:
the sign change of the torus of the faces respects the products over the faces, and the vertices
of a web are those of its parts.

## Main results

* `SLnTriangle.exists_faceTwist`: the sign change on the torus of the faces.
* `SLnTriangle.signInvariant_of_isCutTrace`: the invariance on disjoint triangles.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

noncomputable section

namespace SLnTriangle

variable {F : Type v} [Fintype F]

/-- The number, modulo two, of the pairs of a face and a side at which an exponent is odd. -/
def faceParity (x : F × SmallVertex 3 → ℤ) : ZMod 2 :=
  ∑ f, ∑ k : Fin 3, pairParity (x (f, .onSide k false)) (x (f, .onSide k true))

/-- The form of the faces modulo two is the polar form of the parity. -/
theorem faceParity_add (x y : F × SmallVertex 3 → ℤ) :
    faceParity (x + y) = faceParity x + faceParity y + ((faceForm 3 F x y : ℤ) : ZMod 2) := by
  simp only [faceParity, faceForm_apply, Int.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simpa [Int.cast_sum, Finset.sum_add_distrib] using
    sum_pairParity_add (fun b => x (f, b)) (fun b => y (f, b))

/-- The parity on the surface is that on the faces. -/
theorem faceParity_faceExponent {S : Type*} [TopologicalSpace S] {E : Type*}
    (lam : IdealTriangulation S F E) (a : lam.smallVertices 3 → ℤ) :
    faceParity (faceExponent 3 lam a) = lam.sideParity a := by
  simp [faceParity, IdealTriangulation.sideParity, Fintype.sum_prod_type,
    IdealTriangulation.sideTerm, faceExponent_apply]

/-- An exponent of one face has the parity of that face. -/
theorem faceParity_singleFace (f : F) (k : SmallVertex 3 → ℤ) :
    faceParity (singleFace f k) =
      ∑ j : Fin 3, pairParity (k (.onSide j false)) (k (.onSide j true)) := by
  rw [faceParity, Finset.sum_eq_single f]
  · simp only [singleFace_self]
  · exact fun g _ hg => Finset.sum_eq_zero fun j _ => by simp [singleFace_of_ne hg, pairParity]
  · simp

variable {R : Type*} [CommRing R] {σ : R →+* R} {w : Rˣ}

/-- **The sign change on the torus of the faces.**  It is semilinear, respects the inclusions of
the torus of a triangulated surface and of the torus of a triangle on a face. -/
theorem exists_faceTwist (hw : σ (w : R) = -(w : R)) :
    ∃ Ψ : Skein.QuantumTorus R w (faceForm 3 F) →+* Skein.QuantumTorus R w (faceForm 3 F),
      (∀ r x, Ψ (r • x) = σ r • Ψ x) ∧
      (∀ {S : Type u} [TopologicalSpace S] {E : Type t} (lam : IdealTriangulation S F E)
        (ΨS : Skein.FockGoncharovTorus R w lam 3 →+* Skein.FockGoncharovTorus R w lam 3),
        (∀ r x, ΨS (r • x) = σ r • ΨS x) →
        (∀ a, ΨS (Skein.QuantumTorus.e w (lam.nForm 3) a) =
          ((-1 : R) ^ (lam.sideParity a).val) • Skein.QuantumTorus.e w (lam.nForm 3) a) →
        ∀ x, Ψ (toFaceTorus 3 lam w x) = toFaceTorus 3 lam w (ΨS x)) ∧
      ∀ {D : Type u} [TopologicalSpace D] (τ : IdealTriangulation D Unit (Fin 3))
        (ΨD : Skein.FockGoncharovTorus R w τ 3 →+* Skein.FockGoncharovTorus R w τ 3),
        (∀ r x, ΨD (r • x) = σ r • ΨD x) →
        (∀ a, ΨD (Skein.QuantumTorus.e w (τ.nForm 3) a) =
          ((-1 : R) ^ (τ.sideParity a).val) • Skein.QuantumTorus.e w (τ.nForm 3) a) →
        ∀ f x, Ψ (ofTriangle τ () (fun _ => rfl) w f x) =
          ofTriangle τ () (fun _ => rfl) w f (ΨD x) := by
  obtain ⟨Ψ, hs, he⟩ := Skein.FockGoncharovTorus.exists_semilinearTwist σ hw
    (faceParity (F := F)) (by simp [faceParity, pairParity]) faceParity_add
  refine ⟨Ψ, hs, fun lam ΨS hSs hSe x => ?_, fun τ ΨD hDs hDe f x => ?_⟩
  · have hx : x ∈ Submodule.span R (range (Skein.QuantumTorus.e w (lam.nForm 3))) := by
      rw [Skein.QuantumTorus.span_e]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rw [hSe, map_smul, toFaceTorus_e, he, faceParity_faceExponent]
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul r y _ hy => rw [map_smul, hs, hSs, map_smul, hy]
  · have hx : x ∈ Submodule.span R (range (Skein.QuantumTorus.e w (τ.nForm 3))) := by
      rw [Skein.QuantumTorus.span_e]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rw [hDe, map_smul, ofTriangle_e, he, faceParity_singleFace]
      congr 3
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul r y _ hy => rw [map_smul, hs, hDs, map_smul, hy]

variable {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {E : Type t} {lam : IdealTriangulation S F E} {χ : F → D → S}
  {φ₀ : Skein.StatedSLnSkein 3 o' R (w ^ 3) →ₐ[R] Skein.FockGoncharovTorus R w τ 3}

/-- **The sign invariance of a cut trace on disjoint triangles.** -/
theorem signInvariant_of_isCutTrace (hw : σ (w : R) = -(w : R)) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hχ : lam.IsFaceMapFamily τ χ)
    (hφ : ∀ ΨD : Skein.FockGoncharovTorus R w τ 3 →+* Skein.FockGoncharovTorus R w τ 3,
      (∀ r x, ΨD (r • x) = σ r • ΨD x) →
      (∀ a, ΨD (Skein.QuantumTorus.e w (τ.nForm 3) a) =
        ((-1 : R) ^ (τ.sideParity a).val) • Skein.QuantumTorus.e w (τ.nForm 3) a) →
      ∀ U, ΨD (φ₀ (Skein.StatedSLnSkein.mk o' R (w ^ 3) U)) =
        ((-1 : R) ^ U.vertices.ncard) • φ₀ (Skein.StatedSLnSkein.mk o' R (w ^ 3) U))
    {T : Skein.StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] Skein.FockGoncharovTorus R w lam 3}
    (hT : IsCutTrace φ₀ lam χ ((toFaceTorus 3 lam w).comp T))
    {ΨS : Skein.FockGoncharovTorus R w lam 3 →+* Skein.FockGoncharovTorus R w lam 3}
    (hΨs : ∀ r x, ΨS (r • x) = σ r • ΨS x)
    (hΨe : ∀ a, ΨS (Skein.QuantumTorus.e w (lam.nForm 3) a) =
      ((-1 : R) ^ (lam.sideParity a).val) • Skein.QuantumTorus.e w (lam.nForm 3) a)
    (W : Skein.FramedWeb (𝓡∂ 2) S 3) :
    ΨS (T (Skein.StatedSLnSkein.mk o R (w ^ 3) W)) =
      ((-1 : R) ^ W.vertices.ncard) • T (Skein.StatedSLnSkein.mk o R (w ^ 3) W) := by
  classical
  obtain ⟨c, hc⟩ := lam.exists_forall_faceMap_eq_of_injective τ hinj
  have h := fun f => hχ.isSummand_of_injective hlam hτ hinj hc f
  obtain ⟨hdisj, hcover⟩ := disjoint_range_of_injective hχ hinj
  have htr : W.IsTransverse lam.interiorEdgeSet := by
    rw [lam.interiorEdgeSet_eq_empty hinj]
    obtain ⟨nC, nE, cc, e, st, hp, hf, hv, hs⟩ := W.exists_param
    exact ⟨nC, nE, cc, e, st, hp, hf, hv, hs, ⟨fun _ h => h.elim, fun _ _ h => h.elim,
      fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩⟩
  obtain ⟨Ψ, hs, hS, hD⟩ := exists_faceTwist (F := F) hw
  obtain ⟨ΨD, hDs, hDe⟩ := Skein.FockGoncharovTorus.exists_signTwist σ w hw τ
  apply toFaceTorus_injective lam w
  rw [map_smul, ← hS lam ΨS hΨs hΨe]
  have hval := hT W htr
  rw [faceLifts_eq_singleton h hdisj, finsum_mem_singleton, AlgHom.comp_apply] at hval
  rw [hval]
  let L := fun f => (h f).webPart W
  have key : ∀ s : Finset F,
      Ψ (s.noncommProd (fun f => faceFactor φ₀ f (L f)) (pairwise_commute_faceFactor φ₀ L _)) =
        ((-1 : R) ^ ∑ f ∈ s, (L f).vertices.ncard) •
          s.noncommProd (fun f => faceFactor φ₀ f (L f)) (pairwise_commute_faceFactor φ₀ L _) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert f s hf ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hf, map_mul, ih, Finset.sum_insert hf,
        pow_add]
      have hfac : Ψ (faceFactor φ₀ f (L f)) =
          ((-1 : R) ^ (L f).vertices.ncard) • faceFactor φ₀ f (L f) := by
        rw [faceFactor, hD τ ΨD hDs hDe, hφ ΨD hDs hDe, map_smul]
      rw [hfac, smul_mul_smul_comm]
  have hsum : ∑ f, (L f).vertices.ncard = W.vertices.ncard := by
    have hinjF : ∀ f, Function.Injective (Prod.map (χ f) (id : ℝ → ℝ)) := fun f =>
      (h f).injective.prodMap Function.injective_id
    have hfin : W.vertices.Finite := by
      obtain ⟨nC, nE, cc, e, st, hp, -, hv, -⟩ := W.exists_param
      rw [hv]
      refine (finite_range fun x => (Skein.endFrame e x).proj).subset ?_
      rintro p ⟨-, x, rfl⟩
      exact ⟨x, rfl⟩
    have himg : ∀ f, (L f).vertices.ncard =
        (Prod.map (χ f) id '' (L f).vertices).ncard := fun f =>
      (ncard_image_of_injective _ (hinjF f)).symm
    have hU : ⋃ f ∈ (univ : Set F), Prod.map (χ f) id '' (L f).vertices = W.vertices := by
      ext p
      simp only [mem_iUnion, mem_univ, exists_true_left, mem_image]
      constructor
      · rintro ⟨f, q, hq, rfl⟩
        rw [(h f).webPart_vertices] at hq
        exact hq
      · intro hp
        obtain ⟨f, d, hd⟩ := hcover p.1
        refine ⟨f, (d, p.2), ?_, Prod.ext hd rfl⟩
        rw [(h f).webPart_vertices]
        have he : Prod.map (χ f) (id : ℝ → ℝ) (d, p.2) = p := Prod.ext hd rfl
        rwa [mem_preimage, he]
    rw [Finset.sum_congr rfl fun f _ => himg f, ← hU]
    rw [Set.Finite.ncard_biUnion finite_univ (fun f _ => ?_) (fun f _ g _ hfg => ?_),
      finsum_mem_univ, finsum_eq_sum_of_fintype]
    · refine hfin.subset ?_
      rw [← hU]
      exact subset_biUnion_of_mem (u := fun f => Prod.map (χ f) id '' (L f).vertices) (mem_univ f)
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨q, -, rfl⟩ ⟨q', -, he⟩
      exact Set.disjoint_left.1 (hdisj f g hfg) (mem_range_self q.1)
        ⟨q'.1, congrArg Prod.fst he⟩
  rw [← hsum]
  exact key Finset.univ

end SLnTriangle
