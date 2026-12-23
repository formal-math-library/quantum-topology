import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.MainEquivalence.Chart.Isotropy
import Canon.Lemmas.MainEquivalence.Chart.TwistedGrading

/-!
# Fields of infinitesimal automorphisms in coordinates

An infinitesimal automorphism `t` of a fibre of a submersive family of torsors extends to the family
over a vector field on the parameters that vanishes at the point. A linear form on the first order
deformations of the fibre gives a function on this field: its differential at the point is the form
on the commutators with `t`.

## Main results

* `SatakeTheory.CoarseFunctor.IsKodairaSpencer.apply_eq_sum`
* `SatakeTheory.CoarseFunctor.IsSubmersive.exists_field`
-/

noncomputable section

open TensorProduct RightComodule
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open DerivedGeometry (CoordinateSystem)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R] {U : TwoChartTorsor H C R} {F : TwoChartTorsor H C k}
  {z : R →ₐ[k] k} {h : TwoChartTorsor.Hom z U F}

/-- Kodaira–Spencer classes in terms of chart lifts. -/
theorem isKodairaSpencer_iff {D : Derivation k R R} {η : Module.End k F.P} :
    IsKodairaSpencer h D η ↔ η ∈ verticalDerivations F.P ∧
      ∃ e₀ e₁, ExtendChartLifts U D e₀ e₁ ∧ ∀ a, h.map (e₀ a - e₁ a) = η (h.map a) := by
  constructor
  · rintro ⟨d₀, d₁, e₀, e₁, h₀, h₁, he₀, he₁, hr₀, hr₁, hη, hr⟩
    exact ⟨.mem_verticalDerivations (fun _ ↦ rfl) hη,
      e₀, e₁, ⟨he₀, he₁, ⟨d₀, h₀, hr₀⟩, d₁, h₁, hr₁⟩, fun a ↦ (hr a).symm⟩
  · rintro ⟨hη, e₀, e₁, ⟨he₀, he₁, ⟨d₀, h₀, hr₀⟩, d₁, h₁, hr₁⟩, hr⟩
    exact ⟨d₀, d₁, e₀, e₁, h₀, h₁, he₀, he₁, hr₀, hr₁,
      ⟨hη.leibniz, hη.isEquivariant, hη.apply_algebraMap⟩, fun a ↦ (hr a).symm⟩

namespace IsKodairaSpencer

variable {D D' : Derivation k R R} {η η' : Module.End k F.P}

/-- The classes of the zero field are coboundaries. -/
theorem mem_sup (hD : IsKodairaSpencer h 0 η) : η ∈ extensions F.ι₀ ⊔ extensions F.ι₁ := by
  obtain ⟨hη, e₀, e₁, he, hr⟩ := isKodairaSpencer_iff.1 hD
  obtain ⟨ε₀, ε₁, hε, h₀, h₁⟩ := he.exists_extend h (D' := 0) fun r ↦ by simp
  obtain ⟨δ₀, hδ₀, hs₀⟩ := hε.exists₀
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hε.exists₁
  have hv : IsTorsorDerivation (HopfAlgebra.AffineTorsor.Hom.id F.P) 0 η := hη
  have hε' : IsTorsorDerivation (HopfAlgebra.AffineTorsor.Hom.id F.P) 0 (ε₀ - ε₁) := hε.sub_mem
  have hη' : η = ε₀ - ε₁ := hv.ext_of_apply h.homOverlap hε' fun a ↦
    (hr a).symm.trans ((map_sub h.map _ _).trans (congrArg₂ (· - ·) (h₀ a) (h₁ a)).symm)
  rw [hη']
  refine sub_mem (Submodule.mem_sup_left ⟨?_, δ₀, ?_, hs₀⟩)
    (Submodule.mem_sup_right ⟨?_, δ₁, ?_, hs₁⟩)
  · exact .mem_verticalDerivations (fun _ ↦ rfl) (by simpa using hε.isDerivation₀)
  · exact .mem_verticalDerivations (fun _ ↦ rfl) (by simpa using hδ₀)
  · exact .mem_verticalDerivations (fun _ ↦ rfl) (by simpa using hε.isDerivation₁)
  · exact .mem_verticalDerivations (fun _ ↦ rfl) (by simpa using hδ₁)

theorem add (hD : IsKodairaSpencer h D η) (hD' : IsKodairaSpencer h D' η') :
    IsKodairaSpencer h (D + D') (η + η') := by
  obtain ⟨hη, e₀, e₁, he, hr⟩ := isKodairaSpencer_iff.1 hD
  obtain ⟨hη', e₀', e₁', he', hr'⟩ := isKodairaSpencer_iff.1 hD'
  refine isKodairaSpencer_iff.2 ⟨add_mem hη hη', _, _, he.add he', fun a ↦ ?_⟩
  rw [LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm, map_add, hr, hr']
  rfl

theorem smul (hD : IsKodairaSpencer h D η) (r : R) : IsKodairaSpencer h (r • D) (z r • η) := by
  obtain ⟨hη, e₀, e₁, he, hr⟩ := isKodairaSpencer_iff.1 hD
  refine isKodairaSpencer_iff.2 ⟨Submodule.smul_mem _ _ hη, _, _, he.smul r, fun a ↦ ?_⟩
  show h.map (paramHom U.P r * e₀ a - paramHom U.P r * e₁ a) = z r • η (h.map a)
  rw [← mul_sub, map_mul, hr, Algebra.smul_def]
  exact congrArg (· * η (h.map a)) ((h.homOverlap.apply_paramHom r).trans
    (paramHom_algebraMap F.P (z r)))

theorem sum {ι : Type*} {D : ι → Derivation k R R} {η : ι → Module.End k F.P}
    (hD : ∀ i, IsKodairaSpencer h (D i) (η i)) (s : Finset ι) :
    IsKodairaSpencer h (∑ i ∈ s, D i) (∑ i ∈ s, η i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact isKodairaSpencer_iff.2 ⟨by simp, 0, 0, by simpa using .zero U, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hD i).add ih

variable {f : Module.Dual k (Module.End k F.P)}
  (hf : extensions F.ι₀ ⊔ extensions F.ι₁ ≤ LinearMap.ker f)
  {ι : Type*} [Fintype ι] {c : CoordinateSystem k R ι} {θ : ι → Module.End k F.P}
  (hθ : ∀ i, IsKodairaSpencer h (c.deriv i) (θ i))

include hf hθ in
/-- **Linear forms on Kodaira–Spencer classes** in coordinates. -/
theorem apply_eq_sum (hD : IsKodairaSpencer h D η) :
    f η = ∑ i, z (D (c.coord i)) * f (θ i) := by
  have h₁ := sum (fun i ↦ (hθ i).smul (D (c.coord i))) Finset.univ
  rw [← c.derivation_eq_sum] at h₁
  have h₂ := hD.sub_zsmul h₁ 1
  rw [one_smul, one_smul, sub_self] at h₂
  have h₃ := hf h₂.mem_sup
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, map_sum] at h₃
  simpa using h₃

end IsKodairaSpencer

variable {f : Module.Dual k (Module.End k F.P)}
  (hf : extensions F.ι₀ ⊔ extensions F.ι₁ ≤ LinearMap.ker f)
  {ι : Type*} [Fintype ι] {c : CoordinateSystem k R ι} {θ : ι → Module.End k F.P}
  (hθ : ∀ i, IsKodairaSpencer h (c.deriv i) (θ i))

include hf hθ in
/-- **Infinitesimal automorphisms of a fibre give vector fields** that vanish at the point. A linear
form on the deformations of the fibre gives a function on such a field; its differential at the
point is the form on the commutators. -/
theorem IsSubmersive.exists_field [Algebra.FiniteType k H] (hU : IsSubmersive U) {t : Atiyah F}
    (ht : t.base = 0) : ∃ x : Atiyah U, (∀ r, z (x.base r) = 0) ∧
      ∀ l, ∑ i, f (θ i) * z (c.deriv l (x.base (c.coord i))) = f ⁅θ l, t.map⁆ := by
  obtain ⟨x, hx⟩ := hU.exists_ofSource_eq_ofTarget (fun a ↦ ⟨algebraMap k R a, by simp⟩) h ht
  have hz (r : R) : z (x.base r) = 0 :=
    (LinearMap.congr_fun (congrArg FamilyDerivation.base hx) r).trans (by
      show t.base (z r) = 0
      rw [ht, LinearMap.zero_apply])
  refine ⟨x, hz, fun l ↦ ?_⟩
  have h₁ : f ⁅θ l, t.map⁆ = -f ⁅t.map, θ l⁆ :=
    (congrArg f (neg_sub (t.map ∘ₗ θ l) (θ l ∘ₗ t.map)).symm).trans (map_neg f _)
  rw [h₁, ((hθ l).lie hx).apply_eq_sum hf hθ, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Atiyah.map_apply_base hz, mul_neg, mul_comm]

end SatakeTheory.CoarseFunctor
