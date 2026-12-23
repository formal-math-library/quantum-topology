import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Squeeze
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Ends

/-!
# The moves of a squeeze

The shifts of a squeeze move string links over the half plane with the bands by isotopies: they
rest near the end points, start from the identity and keep the links straight where they are.

## Main definitions

* `Canon.BandSurface.Squeeze.move`

## Main results

* `Canon.BandSurface.Squeeze.isLinkFamily_move`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.BandSurface

open SurfaceStringLink (cylinderPoint cylinderPoint_height cylinderPoint_fst cylinderPoint_coe
  IsShift heightShift heightDomain IsLinkFamily StraightBottom StraightTop)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}
  {B : BandSurface I x}

/-- The cylinder between the ends over the half plane with the bands lies in the domains of the
shifts over it. -/
lemma openCylinder_subset_heightDomain (N : Set S) :
    B.openCylinder ⊆ heightDomain B.domain N := fun _ hq => ⟨hq.1, Or.inl hq.2⟩

namespace Squeeze

variable (R : B.Squeeze)

/-- The shift of a squeeze at a time. -/
def move (u : ℝ) : S × unitInterval → S × unitInterval :=
  heightShift (R.map u) (R.start u) (R.factor u)

include R in
/-- The end points lie in the half plane with the bands. -/
lemma mem_domain (i : Fin n) : x i ∈ B.domain := (R.isShift 0).fixed_subset (R.mem_fixed i)

/-- The lines over the end points stay. -/
lemma move_end (u : ℝ) (i : Fin n) (t : ℝ) :
    R.move u (cylinderPoint (x i) t) = cylinderPoint (x i) t :=
  (R.isShift u).apply_eq (q := cylinderPoint (x i) t) (R.mem_fixed i)

/-- A squeeze starts from the identity. -/
lemma move_zero {q : S × unitInterval} (hq : q.1 ∈ B.domain) : R.move 0 q = q := by
  obtain ⟨h1, h2, h3⟩ := R.zero _ hq
  simp only [move, heightShift, h1, h2, h3, zero_add, one_mul, cylinderPoint_coe]

/-- The shifts of a squeeze keep straight bottoms. -/
lemma straightBottom_move {γ : Fin n → ℝ → S × unitInterval} {η : ℝ}
    (h : StraightBottom x γ η) (u : ℝ) : StraightBottom x (fun i t => R.move u (γ i t)) η :=
  fun i s hs => (congrArg (R.move u) (h i s hs)).trans (R.move_end u i s)

/-- The shifts of a squeeze keep straight tops. -/
lemma straightTop_move {γ : Fin n → ℝ → S × unitInterval} {η : ℝ}
    (h : StraightTop x γ η) (u : ℝ) : StraightTop x (fun i t => R.move u (γ i t)) η :=
  fun i s hs => (congrArg (R.move u) (h i s hs)).trans (R.move_end u i s)

/-- The shifts of a squeeze depend smoothly on the time. -/
theorem contMDiffOn_move :
    ContMDiffOn (𝓘(ℝ).prod (surfaceCylinderModel I)) (surfaceCylinderModel I) ∞
      (fun q : ℝ × (S × unitInterval) => R.move q.1 q.2) (univ ×ˢ (Prod.fst ⁻¹' B.domain)) :=
  SurfaceStringLink.contMDiffOn_heightShift R.isShift R.smooth R.smooth_start R.smooth_factor

variable [IsManifold I ∞ S] [T2Space S]

/-- The shifts of a squeeze are injective between the ends. -/
theorem injOn_move (u : ℝ) : InjOn (R.move u) B.openCylinder :=
  (R.isShift u).isMoveOn.injOn.mono (openCylinder_subset_heightDomain _)

/-- The shifts of a squeeze move families of string links over the half plane with the bands to
families of string links. -/
theorem isLinkFamily_move {Ψ : Fin n → ℝ × ℝ → S × unitInterval} (hΨ : IsLinkFamily I x Ψ)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hW : ∀ i u, ∀ t ∈ Ioo (0 : ℝ) 1, (Ψ i (u, t)).1 ∈ B.domain) :
    IsLinkFamily I x fun i q => R.move (ρ q.1) (Ψ i q) := by
  refine hΨ.heightShift R.isShift R.smooth R.smooth_start R.smooth_factor hρ ?_ R.mem_fixed
  rintro i ⟨u, t⟩ ⟨-, ht⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · rw [hΨ.start]; exact R.mem_domain i
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · rw [hΨ.finish]; exact R.mem_domain i
  exact hW i u t ⟨h0, h1⟩

end Squeeze

end Canon.BandSurface
