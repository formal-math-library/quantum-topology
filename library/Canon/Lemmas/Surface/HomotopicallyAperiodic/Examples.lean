/-
Peripheral elements and homotopically aperiodic homeomorphisms on the circle, the torus, the
punctured plane and the punctured torus.
-/
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Basic
import Canon.Lemmas.FundamentalGroup.PuncturedPlaneLoop
import Canon.Lemmas.FundamentalGroup.PuncturedTorusLoop
import Canon.Lemmas.FundamentalGroup.TorusMonomial

/-!
# Homotopic aperiodicity: the circle, the torus, the punctured plane, the punctured torus

* The inversion of the circle fixes the conjugacy class of no non-trivial element of the
  fundamental group, but its square is the identity: it is not homotopically aperiodic.
* The cat map `(a, b) ↦ (a² b, a b)` of the torus is homotopically aperiodic, the identity of
  the torus is not.  The torus is compact, so no element of its fundamental group is peripheral.
* Every element of the fundamental group of the punctured plane is peripheral, so every
  homeomorphism of the punctured plane is homotopically aperiodic.
* On the punctured torus the class of the closed curve `z ↦ (z, -1)` is neither trivial nor
  peripheral, so the identity is not homotopically aperiodic; the small closed curves round the
  puncture give peripheral elements.
-/

open Topology Metric FundamentalGroup
open Homeomorph.IsHomotopicallyAperiodic (IsPeripheral)

namespace FundamentalGroup

/-- Every element of the fundamental group of the punctured plane is peripheral. -/
theorem isPeripheral_puncturedPlane {x : {z : ℂ // z ≠ 0}}
    (γ : FundamentalGroup {z : ℂ // z ≠ 0} x) : IsPeripheral γ := by
  obtain ⟨c, hc⟩ := exists_representsLoop_self γ
  obtain ⟨c', hc', hcc'⟩ := exists_homotopic_range_puncturedDiscToPlane c
  exact ⟨puncturedDiscToPlane, isClosedEmbedding_puncturedDiscToPlane, c', hc',
    hc.of_homotopic hcc'⟩

/-- An element of the fundamental group is peripheral exactly when the closed curves that it
represents are freely homotopic to a closed curve in one closed punctured disc. -/
theorem isPeripheral_iff_forall_homotopic {S : Type*} [TopologicalSpace S] {x : S}
    (γ : FundamentalGroup S x) :
    IsPeripheral γ ↔ ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S, IsClosedEmbedding f ∧
      ∀ c : C(Circle, S), RepresentsLoop γ c →
        ∃ c' : C(Circle, S), (∀ z, c' z ∈ Set.range f) ∧ c.Homotopic c' := by
  constructor
  · rintro ⟨f, hf, c', hc', hr⟩
    exact ⟨f, hf, fun c hc => ⟨c', hc', hc.homotopic_of_representsLoop hr⟩⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨c, hc⟩ := exists_representsLoop_self γ
    obtain ⟨c', hc', hcc'⟩ := h c hc
    exact ⟨f, hf, c', hc', hc.of_homotopic hcc'⟩

end FundamentalGroup

namespace Surface.puncturedTorus

/-- A peripheral element of the fundamental group of the punctured torus has winding number zero
under the first coordinate. -/
theorem fundamentalGroupEquiv_map_fstMap_eq_one_of_isPeripheral {x : puncturedTorus}
    {γ : FundamentalGroup puncturedTorus x} (h : IsPeripheral γ) :
    Circle.fundamentalGroupEquiv (fstMap x) (map fstMap x γ) = 1 := by
  obtain ⟨f, hf, c, hc, hr⟩ := h
  exact fundamentalGroupEquiv_map_fstMap_eq_one hf hc hr

/-- The class of the closed curve `z ↦ (z, -1)` of the punctured torus is not peripheral. -/
theorem not_isPeripheral_circleClass_longitude : ¬ IsPeripheral (circleClass longitude) := by
  intro h
  have h1 := fundamentalGroupEquiv_map_fstMap_longitude
  rw [fundamentalGroupEquiv_map_fstMap_eq_one_of_isPeripheral h] at h1
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd h1).symm

/-- An element of the fundamental group of the punctured torus that represents a closed curve
`c` with `c z = (z, -1)` is neither trivial nor peripheral. -/
theorem ne_one_and_not_isPeripheral_of_representsLoop {c : C(Circle, puncturedTorus)}
    (hc : ∀ z, (c z : Circle × Circle) = (z, -1)) {x : puncturedTorus}
    {γ : FundamentalGroup puncturedTorus x} (hr : RepresentsLoop γ c) :
    γ ≠ 1 ∧ ¬ IsPeripheral γ := by
  have hcl : c = longitude := ContinuousMap.ext fun z => Subtype.ext (hc z)
  subst hcl
  have hconj : ∀ γ' : FundamentalGroup puncturedTorus x, RepresentsLoop γ' longitude →
      ∃ q : Path x (longitude 1), fundamentalGroupMulEquivOfPath q γ' = circleClass longitude :=
    fun γ' h => h
  obtain ⟨q, hq⟩ := hconj γ hr
  constructor
  · intro h1
    rw [h1, map_one (fundamentalGroupMulEquivOfPath q)] at hq
    exact circleClass_longitude_ne_one hq.symm
  · intro hp
    exact not_isPeripheral_circleClass_longitude (hq ▸ (isPeripheral_mulEquivOfPath_iff q).2 hp)

/-- An element of the fundamental group of the punctured torus that represents a closed curve in
the punctured disc `w ↦ (exp (re w), exp (im w))` round the puncture is peripheral. -/
theorem isPeripheral_of_representsLoop_cuspDisc {c : C(Circle, puncturedTorus)}
    (hc : ∀ z, c z ∈ Set.range cuspDisc) {x : puncturedTorus}
    {γ : FundamentalGroup puncturedTorus x} (hr : RepresentsLoop γ c) : IsPeripheral γ :=
  ⟨cuspDisc, isClosedEmbedding_cuspDisc, c, hc, hr⟩

end Surface.puncturedTorus

namespace Homeomorph

variable {S : Type*} [TopologicalSpace S]

/-- If every element of the fundamental groups of a space is peripheral, every homeomorphism of
the space is homotopically aperiodic. -/
theorem isHomotopicallyAperiodic_of_forall_isPeripheral
    (h : ∀ (x : S) (γ : FundamentalGroup S x), IsPeripheral γ) (φ : S ≃ₜ S) :
    φ.IsHomotopicallyAperiodic :=
  fun _ _ x γ _ hnper => (hnper (h x γ)).elim

/-- Every homeomorphism of the punctured plane is homotopically aperiodic: every element of its
fundamental group is peripheral. -/
theorem isHomotopicallyAperiodic_puncturedPlane (φ : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0}) :
    φ.IsHomotopicallyAperiodic :=
  isHomotopicallyAperiodic_of_forall_isPeripheral
    (fun _ γ => FundamentalGroup.isPeripheral_puncturedPlane γ) φ

/-- On a compact space no element is peripheral: a homeomorphism is homotopically aperiodic
exactly when no positive power of it fixes the conjugacy class of a non-trivial element. -/
theorem isHomotopicallyAperiodic_iff_of_compactSpace [CompactSpace S] (φ : S ≃ₜ S) :
    φ.IsHomotopicallyAperiodic ↔ ∀ n : ℕ, 0 < n → ∀ (x : S) (γ : FundamentalGroup S x), γ ≠ 1 →
      ∀ p : Path ((φ ^ n) x) x, ¬ IsConj γ (fundamentalGroupMulEquivOfPath p
        (map ((φ ^ n : S ≃ₜ S) : C(S, S)) x γ)) :=
  ⟨fun h n hn x γ hne => h n hn x γ hne (not_isPeripheral_of_compactSpace γ),
    fun h n hn x γ hne _ => h n hn x γ hne⟩

/-- The inversion of the circle is not homotopically aperiodic: its square is the identity. -/
theorem not_isHomotopicallyAperiodic_inv_circle :
    ¬ (Homeomorph.inv Circle).IsHomotopicallyAperiodic := by
  have hsq : (Homeomorph.inv Circle) ^ 2 = 1 := by
    refine Homeomorph.ext fun z => ?_
    rw [pow_two, Homeomorph.mul_apply]
    exact inv_inv z
  have hne : (Circle.fundamentalGroupEquiv (1 : Circle)).symm (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h
    have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 :=
      (MulEquiv.symm_apply_eq _).1 h |>.trans (map_one _)
    exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd h1)
  exact not_isHomotopicallyAperiodic_of_pow_eq_one two_pos hsq hne
    (not_isPeripheral_of_compactSpace _)

/-- The cat map of the torus is homotopically aperiodic. -/
theorem isHomotopicallyAperiodic_catMap : Torus.catMap.IsHomotopicallyAperiodic :=
  fun _ hn _ _ hne _ p => Torus.not_isConj_mulEquivOfPath_map_catMap_pow hn hne p

/-- The identity of the torus is not homotopically aperiodic. -/
theorem not_isHomotopicallyAperiodic_one_torus :
    ¬ (1 : Circle × Circle ≃ₜ Circle × Circle).IsHomotopicallyAperiodic :=
  not_isHomotopicallyAperiodic_of_pow_eq_one one_pos (pow_one _)
    (Torus.torusEquiv_symm_ne_one 1 1) (not_isPeripheral_of_compactSpace _)

/-- A shear `(a, b) ↦ (a, a b)` of the torus is not homotopically aperiodic: it has infinite
order on the fundamental group `ℤ²`, but it fixes the class with winding numbers `(0, 1)`. -/
theorem not_isHomotopicallyAperiodic_of_forall_shear {φ : Circle × Circle ≃ₜ Circle × Circle}
    (hφ : ∀ a b : Circle, φ (a, b) = (a, a * b)) : ¬ φ.IsHomotopicallyAperiodic := by
  intro h
  have h1 : ∀ a b : Circle, ((φ ^ 1 : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)) (a, b) = (a, a ^ (1 : ℤ) * b) := by
    intro a b
    show (φ ^ 1) (a, b) = (a, a ^ (1 : ℤ) * b)
    rw [pow_one, zpow_one, hφ]
  have hfix : (φ ^ 1) ((1 : Circle), (1 : Circle)) = (1, 1) := by
    rw [pow_one, hφ, mul_one]
  set γ : FundamentalGroup (Circle × Circle) (1, 1) :=
    (torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1) with hγ
  have hne : γ ≠ 1 := by
    intro h2
    have h3 : (((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) :
        Multiplicative ℤ × Multiplicative ℤ) = 1 :=
      (MulEquiv.symm_apply_eq _).1 h2 |>.trans (map_one _)
    exact one_ne_zero (α := ℤ) (congrArg (fun v => Multiplicative.toAdd v.2) h3)
  refine h 1 one_pos (1, 1) γ hne (not_isPeripheral_of_compactSpace γ)
    ((Path.refl _).cast hfix rfl) ?_
  have h4 := torusEquiv_mulEquivOfPath_map ((φ ^ 1 : Circle × Circle ≃ₜ Circle × Circle) :
    C(Circle × Circle, Circle × Circle)) 1 h1 1 1 ((Path.refl _).cast hfix rfl) γ
  have h5 : torusEquiv 1 1 γ = (1, Multiplicative.ofAdd 1) := MulEquiv.apply_symm_apply _ _
  rw [h5, one_zpow, one_mul] at h4
  have h6 := (torusEquiv 1 1).injective (h4.trans h5.symm)
  rw [h6]

/-- The identity of the punctured torus is not homotopically aperiodic: it fixes the class of the
closed curve `z ↦ (z, -1)`, which is neither trivial nor peripheral. -/
theorem not_isHomotopicallyAperiodic_one_puncturedTorus :
    ¬ (1 : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus).IsHomotopicallyAperiodic :=
  not_isHomotopicallyAperiodic_of_pow_eq_one one_pos (pow_one _)
    Surface.puncturedTorus.circleClass_longitude_ne_one
    Surface.puncturedTorus.not_isPeripheral_circleClass_longitude

end Homeomorph
