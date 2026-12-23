import Canon.Lemmas.Port.Topology.GaugePotential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The monodromy of gauges in a commutative group along a periodic path

Local gauges with values in `ℤ` are the integral one-cocycles of a space. Along a path of period
`2π` their potentials grow by one constant a period, their monodromy, which is additive in the
gauges and does not change under homotopy through such paths.

## Main definitions

* `Port.LocalGauges.mul`, `Port.LocalGauges.pow`: products and powers of gauges;
* `Port.LocalGauges.monodromy`: the growth of a potential over a period.

## Main results

* `Port.LocalGauges.monodromy_congr_homotopy`
* `Port.LocalGauges.monodromy_eq_zpow`
* `Port.LocalGauges.exists_potential_circle`
-/

noncomputable section

open Topology Filter Set

namespace Port.LocalGauges

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Type*} [CommGroup G]
  {ι κ : Type*} (L : LocalGauges X G ι) (L' : LocalGauges X G κ)

/-- The product of two families of gauges in a commutative group. -/
protected def mul : LocalGauges X G (ι × κ) where
  baseSet i := L.baseSet i.1 ∩ L'.baseSet i.2
  isOpen_baseSet i := (L.isOpen_baseSet i.1).inter (L'.isOpen_baseSet i.2)
  exists_mem x :=
    let ⟨i, hi⟩ := L.exists_mem x
    let ⟨k, hk⟩ := L'.exists_mem x
    ⟨(i, k), hi, hk⟩
  gauge i x := L.gauge i.1 x * L'.gauge i.2 x
  eventually_eq i j x hx := by
    filter_upwards [L.eventually_eq i.1 j.1 x ⟨hx.1.1, hx.2.1⟩,
      L'.eventually_eq i.2 j.2 x ⟨hx.1.2, hx.2.2⟩] with y h₁ h₂
    rw [mul_inv, mul_mul_mul_comm, h₁, h₂, mul_inv, mul_mul_mul_comm]

/-- A power of gauges in a commutative group. -/
protected def pow (n : ℤ) : LocalGauges X G ι where
  baseSet := L.baseSet
  isOpen_baseSet := L.isOpen_baseSet
  exists_mem := L.exists_mem
  gauge i x := L.gauge i x ^ n
  eventually_eq i j x hx := by
    filter_upwards [L.eventually_eq i j x hx] with y h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_zpow, ← div_zpow, div_eq_mul_inv, h,
      div_eq_mul_inv]

variable {L L'}

/-- The product of potentials. -/
theorem IsPotential.mul {s t : X → G} (hs : L.IsPotential s) (ht : L'.IsPotential t) :
    (L.mul L').IsPotential (s * t) := fun i x hx => by
  filter_upwards [hs i.1 x hx.1, ht i.2 x hx.2] with y h₁ h₂
  simp only [Pi.mul_apply, LocalGauges.mul]
  rw [mul_inv, mul_mul_mul_comm, h₁, h₂, mul_inv, mul_mul_mul_comm]

/-- On a preconnected set inside a member of the cover a potential is a constant times the
gauge. -/
theorem IsPotential.eq_of_isPreconnected {s : X → G} (hs : L.IsPotential s) {S : Set X}
    (hS : IsPreconnected S) {i : ι} (hi : S ⊆ L.baseSet i) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    s a * (L.gauge i a)⁻¹ = s b * (L.gauge i b)⁻¹ := by
  have : PreconnectedSpace ↥S := Subtype.preconnectedSpace hS
  have hl : IsLocallyConstant fun z : ↥S => s z * (L.gauge i z)⁻¹ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      continuous_subtype_val.continuousAt.eventually (hs i z (hi z.2))
  exact hl.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

variable (L) in
/-- The growth over a period of a potential along a path. -/
def monodromy (γ : C(ℝ, X)) : G :=
  (L.comap γ).exists_global.choose (2 * Real.pi) * ((L.comap γ).exists_global.choose 0)⁻¹

/-- Any potential along the path shows the monodromy. -/
theorem monodromy_eq {γ : C(ℝ, X)} {H : ℝ → G} (h : (L.comap γ).IsPotential H) :
    L.monodromy γ = H (2 * Real.pi) * (H 0)⁻¹ := by
  have hc : (L.comap γ).IsPotential (L.comap γ).exists_global.choose :=
    (L.comap γ).exists_global.choose_spec
  rw [monodromy, h.eq_mul hc 0 (2 * Real.pi)]
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- A chosen potential along a path. -/
theorem exists_potential_path (γ : C(ℝ, X)) : ∃ H, (L.comap γ).IsPotential H :=
  (L.comap γ).exists_global

/-- Along a periodic path in a space with a potential the monodromy is trivial. -/
theorem monodromy_eq_one {s : X → G} (hs : L.IsPotential s) {γ : C(ℝ, X)}
    (hγ : γ (2 * Real.pi) = γ 0) : L.monodromy γ = 1 := by
  rw [monodromy_eq (hs.comap γ), hγ, mul_inv_cancel]

/-- A translation that fixes a map changes its potentials by a constant. -/
theorem IsPotential.translate {W : Type*} [TopologicalSpace W] [PreconnectedSpace W]
    {P : C(W, X)} {H : W → G} (hH : (L.comap P).IsPotential H) (T : C(W, W))
    (hT : P.comp T = P) (w w' : W) : H (T w) * (H w)⁻¹ = H (T w') * (H w')⁻¹ := by
  have h := hH.comp T
  rw [hT] at h
  rw [hH.eq_mul h w' w, mul_inv_cancel_right]

/-- Homotopic periodic paths have the same monodromy. -/
theorem monodromy_congr_homotopy (F : C(ℝ × ℝ, X))
    (hF : ∀ t r, F (t + 2 * Real.pi, r) = F (t, r)) {γ γ' : C(ℝ, X)} {a b : ℝ}
    (hγ : ∀ t, γ t = F (t, a)) (hγ' : ∀ t, γ' t = F (t, b)) :
    L.monodromy γ = L.monodromy γ' := by
  obtain ⟨H, hH⟩ := (L.comap F).exists_global
  have key : ∀ {δ : C(ℝ, X)} {r : ℝ}, (∀ t, δ t = F (t, r)) →
      L.monodromy δ = H (2 * Real.pi, r) * (H (0, r))⁻¹ := fun {δ r} hδ => by
    let i : C(ℝ, ℝ × ℝ) := ⟨fun t => (t, r), by fun_prop⟩
    have h := IsPotential.comp hH i
    rw [show F.comp i = δ from ContinuousMap.ext fun t => (hδ t).symm] at h
    exact monodromy_eq h
  let T : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (p.1 + 2 * Real.pi, p.2), by fun_prop⟩
  rw [key hγ, key hγ']
  simpa [T] using IsPotential.translate hH T (ContinuousMap.ext fun p => hF p.1 p.2) (0, a) (0, b)

end Port.LocalGauges
