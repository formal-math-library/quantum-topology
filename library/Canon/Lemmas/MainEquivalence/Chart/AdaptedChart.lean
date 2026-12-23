import Canon.Lemmas.MainEquivalence.Chart.ChartCoordinates

/-!
# Coordinates adapted to infinitesimal automorphisms

Let the multiplicative group act on a bundle on a curve, and let a linear form of weight two on its
first order deformations be given. A chart at this bundle has adapted coordinates if the values of
the form on commutators with a basis of the infinitesimal automorphisms of positive weight are the
differentials of some of the coordinates.

## Main definitions

* `SatakeTheory.CoarseFunctor.ExponentialChart.IsAdapted`: adapted coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.IsKodairaSpencer.lie_mem_sup`: automorphisms of a family act trivially
  on its deformations.
* `SatakeTheory.CoarseFunctor.ExponentialChart.apply_eq_zero_of_toPoint`: classes of the fields of the
  base of a chart have weight zero.
-/

noncomputable section

open Module
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

section Family

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R] {U : TwoChartTorsor H C R} {F : TwoChartTorsor H C k}
  {z : R →ₐ[k] k} {h : TwoChartTorsor.Hom z U F}

/-- Vertical derivations over the overlap that extend to both charts are infinitesimal
automorphisms. -/
theorem exists_atiyah {d : Module.End k U.P} (h₀ : d ∈ extensions U.ι₀) (h₁ : d ∈ extensions U.ι₁) :
    ∃ t : Atiyah U, t.base = 0 ∧ t.map = d := by
  obtain ⟨hd, δ₀, hδ₀, hr₀⟩ := h₀
  obtain ⟨-, δ₁, hδ₁, hr₁⟩ := h₁
  exact ⟨{
    base := 0
    map₀ := δ₀
    map₁ := δ₁
    map := d
    leibniz := by simp
    isDerivation₀ := by
      rw [LinearMap.rTensor_zero]
      exact ⟨hδ₀.leibniz, hδ₀.isEquivariant, hδ₀.apply_algebraMap⟩
    isDerivation₁ := by
      rw [LinearMap.rTensor_zero]
      exact ⟨hδ₁.leibniz, hδ₁.isEquivariant, hδ₁.apply_algebraMap⟩
    isDerivation := by
      rw [LinearMap.rTensor_zero]
      exact ⟨hd.leibniz, hd.isEquivariant, hd.apply_algebraMap⟩
    map_ι₀ := hr₀
    map_ι₁ := hr₁ }, rfl, rfl⟩

/-- Infinitesimal automorphisms of a family act trivially on its deformations at a point. -/
theorem IsKodairaSpencer.lie_mem_sup {D : Derivation k R R} {κ : Module.End k F.P}
    (hD : IsKodairaSpencer h D κ) {d : Module.End k U.P} (h₀ : d ∈ extensions U.ι₀)
    (h₁ : d ∈ extensions U.ι₁) {e : Module.End k F.P} (he : e ∈ verticalDerivations F.P)
    (hde : ∀ a, h.map (d a) = e (h.map a)) : ⁅e, κ⁆ ∈ extensions F.ι₀ ⊔ extensions F.ι₁ := by
  obtain ⟨x, hx, rfl⟩ := exists_atiyah h₀ h₁
  obtain ⟨hκ, e₀, e₁, hl, hr⟩ := isKodairaSpencer_iff.1 hD
  have hl' := hl.lie x
  have h₂ : x.toDerivation = 0 := Derivation.ext fun r ↦ LinearMap.congr_fun hx r
  rw [h₂, zero_lie] at hl'
  refine IsKodairaSpencer.mem_sup (h := h) (isKodairaSpencer_iff.2
    ⟨commutator_mem_verticalDerivations he hκ, _, _, hl', fun a ↦ ?_⟩)
  show h.map (x.map (e₀ a) - e₀ (x.map a) - (x.map (e₁ a) - e₁ (x.map a))) =
    e (κ (h.map a)) - κ (e (h.map a))
  rw [← hr, ← hde, ← hde, ← hr]
  simp only [map_sub]
  abel

/-- A linear form that lives in one weight other than zero vanishes on derivations on which the
action is trivial for it. -/
theorem IsGrading.apply_eq_zero_of_lie [CharZero k] [Algebra.FiniteType k H] {B : Type u}
    [CommRing B] [Algebra k B] {P : AffineTorsor k H B} {e κ : Module.End k P} (he : IsGrading P e)
    {s : Dual k (Module.End k P)} {l : ℤ} (hl : l ≠ 0)
    (hs : ∀ m ≠ l, weightDerivations P e m ≤ LinearMap.ker s) (hκ : κ ∈ verticalDerivations P)
    (h : s ⁅e, κ⁆ = 0) : s κ = 0 := by
  suffices h' : s (e.commutator κ) = (l : k) * s κ by
    rw [show s ⁅e, κ⁆ = _ from h', mul_eq_zero, Int.cast_eq_zero] at h
    exact h.resolve_left hl
  rw [← he.iSup_weightDerivations] at hκ
  clear h
  induction hκ using Submodule.iSup_induction' with
  | mem m θ hθ =>
    have h₁ : e.commutator θ = (m : k) • θ := LinearMap.ext hθ.2
    rw [h₁, map_smul, smul_eq_mul]
    obtain rfl | hm := eq_or_ne m l
    · rfl
    · rw [show s θ = 0 from hs m hm hθ, mul_zero, mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]

end Family

section Chart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}

namespace ExponentialChart

variable (V : ExponentialChart T₀ R d n)

/-- The derivations that change the gluing, at the point. -/
def pointDerivation (i : Fin n) : nilpotentDerivations T₀.P :=
  pushNilpotent V.toPoint.homOverlap (V.derivation i)

theorem pointDerivation_map (i : Fin n) (a : V.family.P) :
    (V.pointDerivation i).1 (V.toPoint.map a) = V.toPoint.map ((V.derivation i).1 a) :=
  pushNilpotent_apply V.toPoint.homOverlap (V.derivation i) a

variable {V} in
theorem pointDerivation_eq {i : Fin n} {η : Module.End k T₀.P} (hη : η ∈ verticalDerivations T₀.P)
    (h : ∀ a, V.toPoint.map ((V.derivation i).1 a) = η (V.toPoint.map a)) :
    (V.pointDerivation i).1 = η :=
  (show IsTorsorDerivation (AffineTorsor.Hom.id T₀.P) 0 _ from
    (V.pointDerivation i).2.1).ext_of_apply V.toPoint.homOverlap hη fun a ↦
      (V.pointDerivation_map i a).trans (h a)

/-- **Adapted coordinates** of a chart at a bundle with an action `e`: the derivations that change
the gluing are a basis of the deformations of weights other than zero, and the automorphisms `t j`
are a basis of those of positive weight. The form `f` on commutators with `t j` is the differential
of the coordinate `J j`. -/
structure IsAdapted (e : Module.End k T₀.P) (f : Dual k (Module.End k T₀.P)) {s : ℕ}
    (t : Fin s → Atiyah T₀) (J : Fin s ↪ Fin (d + n)) : Prop where
  map_action : ∀ a, V.toPoint.map (V.action a) = e (V.toPoint.map a)
  weightDerivations_le : ∀ m ≠ 0, weightDerivations T₀.P e m ≤ extensions T₀.ι₀ ⊔
    extensions T₀.ι₁ ⊔ Submodule.span k (Set.range fun i ↦ (V.pointDerivation i).1)
  linearIndependent : LinearIndependent k fun i ↦
    (extensions T₀.ι₀ ⊔ extensions T₀.ι₁).mkQ (V.pointDerivation i).1
  weights_nonpos : ∀ j, V.weights (J j) ≤ 0
  base_eq_zero : ∀ j, (t j).base = 0
  map_mem_raising : ∀ j, ((t j).map : Module.End k T₀.P) ∈ e.raising 1
  mem_span : ∀ x ∈ extensions T₀.ι₀, x ∈ extensions T₀.ι₁ → x ∈ e.raising 1 →
    x ∈ Submodule.span k (Set.range fun j ↦ ((t j).map : Module.End k T₀.P))
  apply_lie : ∀ l κ, IsKodairaSpencer V.toOrigin (V.coordinates.deriv l) κ →
    ∀ j, f ⁅κ, ((t j).map : Module.End k T₀.P)⁆ = if J j = l then 1 else 0

variable {V} {e : Module.End k T₀.P}

/-- Classes of the fields of the base have weight zero. -/
theorem apply_eq_zero_of_toPoint [Algebra.FiniteType k H]
    (hV : ∀ a, V.toPoint.map (V.action a) = e (V.toPoint.map a)) (he : IsGrading T₀.P e)
    {s : Dual k (Module.End k T₀.P)} (hs : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker s)
    {l : ℤ} (hl : l ≠ 0) (hsl : ∀ m ≠ l, weightDerivations T₀.P e m ≤ LinearMap.ker s)
    {D : Derivation k R R} {κ : Module.End k T₀.P} (hκ : IsKodairaSpencer V.toPoint D κ) :
    s κ = 0 :=
  he.apply_eq_zero_of_lie hl hsl (isKodairaSpencer_iff.1 hκ).1 (hs (hκ.lie_mem_sup
    V.isFamilyGrading.mem_extensions₀ V.isFamilyGrading.mem_extensions₁ he.mem hV))

end ExponentialChart

end Chart

end SatakeTheory.CoarseFunctor
