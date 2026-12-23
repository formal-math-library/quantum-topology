/-
The piece of a surgery link as the exterior piece of the surgery.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.MultiplicativeMatching
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.ExteriorCharge
import Canon.Manifold3.SurgeryMap

/-!
# The link piece of a surgery as its exterior piece

The piece of a link with the tube of a surgery, its tori in multiplicative coordinates, is
carried by the surgery map onto the complement of the new cores.  Its ends go linearly onto the
punctured new solid tori.  So a field of a structure of a datum on the piece agrees below any
large height with a field of the result of the surgery whose charge is read from the doubled
class.

## Main results

* `Knot.Tube.twist_toSphere_ofPeriodOne_two_pi`: the twisted tubes of a family of period one in
  the sphere.
* `SeibergWitten.TorsionSide.isExteriorPiece_linkPiece`: the piece.
* `SeibergWitten.TorsionSide.exists_endCollar_linkPiece`: its ends.
* `SeibergWitten.TorsionSide.exists_hasCharge_linkPiece`: the charge.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module AlgebraicTopology

noncomputable section

/-- The twisted tubes of a family of period one, in the sphere. -/
theorem Knot.Tube.twist_toSphere_ofPeriodOne_two_pi {n : ℕ} {F : Canon.Link}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : F.IsOpenTubeFamily τ)
    (e : Fin n ≃ Fin F.numComponents) (k : Fin n → ℤ) (i : Fin n) (t : ℝ) (z : ℂ) :
    (Knot.Tube.ofPeriodOne h e).toSphere.twist k i (2 * Real.pi * t, z) =
      Canon.toSphereThree (τ (e i) (t, Canon.unitPoint (k i * t) * z)) := by
  rw [Knot.Tube.twist_apply]
  show Knot.stereoInv (τ (e i) ((2 * Real.pi)⁻¹ * (2 * Real.pi * t), _)) = _
  rw [inv_mul_cancel_left₀ (by positivity), Knot.toSphereThree_eq_stereoInv,
    Canon.unitPoint_eq_exp]
  congr 5
  push_cast
  ring_nf

namespace SeibergWitten.TorsionSide

open Canon (differential toSphereThree unitPoint)
open Cylinder

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The orientation of the sphere. -/
private abbrev o3 : Manifold.Orientation (𝓡 3) Canon.SphereThree := Manifold.sphereOrientation 3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {n : ℕ} {L' : Knot.Link (𝓡 3) Canon.SphereThree n} {T T₀ : Knot.Tube L'} {k : Fin n → ℤ}
  (g : L.IsSurgeryGluing o τ ψ σ) (e : Fin n ≃ Fin L.numComponents)
  (hT : ∀ i t z,
    T i (2 * Real.pi * t, z) = toSphereThree (τ (e i) (t, unitPoint (k i * t) * z)))
  (φ : Fin n → TorusDiffeomorph)

include g hT

/-- The link of the tube is the link of the surgery in the sphere. -/
theorem mem_complement_iff_notMem_sphereImage (x : Canon.SphereThree) :
    x ∈ L'.complement ↔ x ∉ L.sphereImage := by
  rw [Knot.Link.mem_complement]
  constructor
  · rintro h ⟨y, hy, rfl⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨i, rfl⟩ := e.surjective j
    exact h i (2 * Real.pi * s) (by rw [← T.core, hT, mul_zero, g.tubes.core])
  · intro h i t ht
    refine h ⟨τ (e i) ((2 * Real.pi)⁻¹ * t, 0),
      mem_iUnion.2 ⟨e i, _, (g.tubes.core _ _).symm⟩, ?_⟩
    rw [← mul_zero (unitPoint (k i * ((2 * Real.pi)⁻¹ * t))), ← hT,
      mul_inv_cancel_left₀ (by positivity), T.core, ht]

/-- **The piece of the link is the exterior piece.**  The surgery map takes the piece onto the
complement of the new cores, and positive frames to positive frames. -/
theorem isExteriorPiece_linkPiece {p q : Fin n → ℤ}
    (hm : Manifold3.IsSurgeryMap o3 T₀ p q (Manifold.Orientation.ofOther o) ψ) {m : ℕ}
    {b : Basis (Fin m) ℤ ((linkPiece T o3).reparam φ).H}
    (d : ((linkPiece T o3).reparam φ).PreData b) :
    IsExteriorPiece L o σ d.frame
      (fun x : ((linkPiece T o3).reparam φ).carrier => ψ x.1) := by
  have hU : ∀ x : ↥L'.complement, (x : Canon.SphereThree) ∉ L.sphereImage := fun x =>
    (mem_complement_iff_notMem_sphereImage g e hT x.1).1 x.2
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x : ↥L'.complement => ψ x.1 := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M (Manifold.isLocalDiffeomorph_subtype_val _ x)
      (g.exterior_localDiffeomorph _ (hU x))
  have hinj : Injective fun x : ↥L'.complement => ψ x.1 := fun x y h =>
    Subtype.ext (g.exterior_injective (hU x) (hU y) h)
  obtain ⟨-, -, h, r, s, -, -, ⟨oU, hoU, hoe⟩, -⟩ := hm
  rw [Manifold.Orientation.eq_restrictOpens_of_preserves hoU] at hoe
  refine ⟨hloc.isLocalHomeomorph.isOpenEmbedding_of_injective hinj, hloc, ?_, fun x => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun x i t h => g.core_notMem i t
      ⟨x.1, hU x, h.symm⟩) fun q hq => ?_
    obtain ⟨y, hy, rfl⟩ | ⟨i, t, h⟩ := g.cover q
    · exact ⟨⟨y, (mem_complement_iff_notMem_sphereImage g e hT y).2 hy⟩, rfl⟩
    · exact absurd h (hq i t)
  · obtain ⟨hd, hfr⟩ := ((((linkPiece T o3).reparam φ).orientation).preservesAt_iff_other
      (Manifold.Orientation.ofOther o) _ x).1 (hoe x)
    have h1 := Canon.isPositiveFrame_orientation_self
      ((d.isFrame.toBasisAt (mem_univ x)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))
    rw [d.orientation_eq x] at h1
    refine Eq.mp (congrArg (Canon.IsPositiveFrame (o.orient (ψ x.1))) ?_) ((hfr _).1 h1)
    funext i
    simp [Canon.frameMap]
    rfl

/-- **The ends go linearly onto the new solid tori.** -/
theorem exists_endCollar_linkPiece (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y) :
    ∃ A : Fin n → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ i (v : Fin 3 → ℝ),
      ψ (((linkPiece T o3).reparam φ).endCollar i v).1 = σ (e i)
        ((A i (v 0, v 1)).1, Real.exp (-v 2) • unitPoint (A i (v 0, v 1)).2) := by
  choose a b c d hmon using fun i => TorusDiffeomorph.exists_monomial (φ i) (hφ i)
  let B : Fin n → ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := fun i =>
    (((c i + k i * a i : ℤ) : ℝ) • LinearMap.fst ℝ ℝ ℝ +
        ((d i + k i * b i : ℤ) : ℝ) • LinearMap.snd ℝ ℝ ℝ).prod
      ((a i : ℝ) • LinearMap.fst ℝ ℝ ℝ + (b i : ℝ) • LinearMap.snd ℝ ℝ ℝ)
  have hexp : ∀ i (w : ℝ × ℝ), φ i (Circle.exp (2 * Real.pi * w.1),
      Circle.exp (2 * Real.pi * w.2)) =
      (Circle.exp (2 * Real.pi * (B i w).2),
        Circle.exp (2 * Real.pi * ((B i w).1 - k i * (B i w).2))) := by
    intro i w
    rw [hmon]
    simp only [← Circle.exp_intCast_mul, ← Circle.exp_add]
    refine Prod.ext (congrArg Circle.exp ?_) (congrArg Circle.exp ?_) <;>
      simp [B] <;> ring
  have hone : ∀ i, φ i (1 : Torus) = 1 := fun i => by
    rw [hmon]
    simp
  have hB : ∀ i, Injective (B i) := by
    intro i
    refine (injective_iff_map_eq_zero (B i)).2 fun w hw => ?_
    have key : ∀ u : ℝ, Circle.exp (2 * Real.pi * (u * w.1)) = 1 ∧
        Circle.exp (2 * Real.pi * (u * w.2)) = 1 := fun u => by
      refine Prod.ext_iff.1 ((φ i).injective (((hexp i (u • w)).trans ?_).trans (hone i).symm))
      rw [map_smul, hw, smul_zero]
      simp
    have hzero : ∀ y : ℝ, (∀ u : ℝ, Circle.exp (2 * Real.pi * (u * y)) = 1) → y = 0 := by
      intro y hy
      by_contra hy0
      have h := hy (1 / (2 * y))
      rw [show 2 * Real.pi * (1 / (2 * y) * y) = Real.pi by field_simp, Circle.exp_eq_one] at h
      obtain ⟨z, hz⟩ := h
      have hz' : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have := Int.cast_injective hz'
      omega
    exact Prod.ext (hzero _ fun u => (key u).1) (hzero _ fun u => (key u).2)
  refine ⟨fun i => (LinearEquiv.ofInjectiveEndo (B i) (hB i)).toContinuousLinearEquiv,
    fun i v => ?_⟩
  show ψ (punctMap T i (φ i (Circle.exp (2 * Real.pi * v 0), Circle.exp (2 * Real.pi * v 1)),
    v 2)) = σ (e i) ((B i (v 0, v 1)).1, Real.exp (-v 2) • unitPoint (B i (v 0, v 1)).2)
  rw [hexp i (v 0, v 1)]
  refine (congrArg ψ ((punctMap_exp T i _ _ (v 2)).trans (hT _ _ _))).trans ?_
  rw [Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, mul_left_comm,
    Complex.real_smul, g.gluing _ _ _ _ (Real.exp_pos _)]
  refine congrArg (fun z => ψ (toSphereThree (τ (e i) ((B i (v 0, v 1)).2,
    (Real.exp (-v 2) : ℂ) * z)))) ?_
  rw [Canon.unitPoint_eq_exp, Canon.unitPoint_eq_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The charge on the link piece.**  For `π` which reads the class of a loop off the link by
its linking numbers, and a field of a structure, there is below every large height a field of
the result of the surgery equal to it whose charge is `π` of the class with twice the degrees as
coordinates. -/
theorem exists_hasCharge_linkPiece [ConnectedSpace M] {p q : Fin n → ℤ}
    (hm : Manifold3.IsSurgeryMap o3 T₀ p q (Manifold.Orientation.ofOther o) ψ)
    (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y) {m : ℕ}
    {b : Basis (Fin m) ℤ ((linkPiece T o3).reparam φ).H}
    (d : ((linkPiece T o3).reparam φ).PreData b)
    (π : ((linkPiece T o3).reparam φ).H →+ Fin L.numComponents → ℤ)
    (hπ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3))
      (h : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
      (γ : C(stdSimplex ℝ (Fin 2), ((linkPiece T o3).reparam φ).carrier)),
      (∀ s, ψ (γ s).1 = ψ (toSphereThree (δ (s.1 1)))) → ∀ i,
        π (((linkPiece T o3).reparam φ).classMap
          (cycleClass ℤ (singularChainComplexB ℤ ((linkPiece T o3).reparam φ).carrier) 1
            (singularChainComplexB.ofSimplex ℤ 1 γ))) i = Canon.linkingNumber (h i))
    {u : ((linkPiece T o3).reparam φ).Field} (hu : IsEndField d.isFrame d.endField u) :
    ∃ R₀, ∀ R, R₀ ≤ R → ∃ (G : Canon.NonsingularVectorField 3 M)
        (c : ((linkPiece T o3).reparam φ).H),
      (∀ x, d.exhaustion x ≤ R → (G (ψ x.1) : E3) = differential (𝓡 3) (𝓡 3)
        (fun y : ((linkPiece T o3).reparam φ).carrier => ψ y.1) x (u x)) ∧
      L.HasCharge o τ ψ σ G (π c) ∧
      ∀ j, (b.coord j c : ℝ) = 2 * IsTuraevClass.degree
        ((linkPiece T o3).reparam φ).orientation d.isFrame (d.circleMap j) u := by
  obtain ⟨A, hA⟩ := exists_endCollar_linkPiece g e hT φ hφ
  obtain ⟨y, hy⟩ : ∃ y, y ∉ L.image := by
    by_contra h
    push Not at h
    exact noncompact_univ E3 (eq_univ_of_forall h ▸ L.isCompact_image)
  have : Nonempty ((linkPiece T o3).reparam φ).carrier :=
    ⟨⟨toSphereThree y, (mem_complement_iff_notMem_sphereImage g e hT (toSphereThree y)).2
      fun ⟨z, hz, hzy⟩ => hy (Canon.toSphereThree_injective hzy ▸ hz)⟩⟩
  exact d.exists_hasCharge_doubledDegree (isExteriorPiece_linkPiece g e hT φ hm d) g e
    (r := fun _ => 1) (fun _ => one_pos) A
    (fun i v _ => (hA i v).trans (by rw [one_mul]; rfl)) π hπ hu

end SeibergWitten.TorsionSide
