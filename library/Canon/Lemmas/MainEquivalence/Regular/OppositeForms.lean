import Canon.Lemmas.MainEquivalence.Regular.RegularFrames
import Canon.Lemmas.MainEquivalence.Regular.TransverseOrbits

/-!
# Opposite forms of a bundle on a curve

A bundle on a curve has a form in each of two opposite Borel subgroups. The orders of the two torus
points at a place differ by a sum of positive coroots. So the degrees of the two forms satisfy an
inequality, and if they are equal, then the second form may be replaced by the torus points of the
first.

## Main results

* `HopfAlgebra.mem_integralPoints_iff`: points over the ring of a place and arcs.
* `HopfAlgebra.CellDatum.exists_coweight`: the orders of a torus point.
* `HopfAlgebra.CellDatum.BorelForm.inv_point_mul_tor_mem`: opposite forms of the same degree split.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LaurentSeries
open AlgebraicGeometry (ArcGroup)
open Multiplicative (ofAdd)

namespace HopfAlgebra

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] [IsCurveField k F] {x : Place k F} {e : F →ₐ[k] LaurentSeries k}
  (he : ∀ f ≠ 0, (e f).order = ord x f)

include he

omit [IsAlgClosed k] [IsCurveField k F] in
/-- The points over the ring of a place are those whose expansion is an arc. -/
theorem mem_integralPoints_iff {g : Points k H F} :
    g ∈ integralPoints k H x ↔ pointsMap k H e g ∈ (ArcGroup.toLoopGroup k H k).range := by
  constructor
  · rintro ⟨g, rfl⟩
    refine CellDatum.mem_range_of_forall_degreeGE fun a ↦ ?_
    exact (mem_ring_iff_of_order he).1 (g.toAlgHom a).2
  · rintro ⟨c, hc⟩
    obtain ⟨q, hq⟩ := Place.exists_comp_eq (p := g.toAlgHom) (x := x) fun a ↦
      (mem_ring_iff_of_order he).2 (mem_degreeGE_zero_iff.2
        ⟨c.toAlgHom a, DFunLike.congr_fun (congrArg Points.toAlgHom hc) a⟩)
    exact ⟨.ofAlgHom k H q, Points.toAlgHom_injective hq⟩

omit [IsAlgClosed k] [IsCurveField k F] in
/-- **The orders of a torus point** form a coweight, whose translation is the point up to an arc. -/
theorem CellDatum.exists_coweight {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) (τ : Multiplicative X →* F) :
    ∃ y : Y, (∀ χ, ord x (τ (ofAdd χ)) = D.P.toLinearMap χ y) ∧
      ∃ c ∈ D.torusArcs, pointsMap k H e (D.tor τ) = D.tpow (ofAdd y) * c := by
  have hne (χ) : τ χ ≠ 0 := (τ.toHomUnits χ).ne_zero
  let d : X →ₗ[ℤ] ℤ := ({
    toFun := fun χ ↦ ord x (τ (ofAdd χ))
    map_zero' := by simp
    map_add' := fun χ χ' ↦ by rw [ofAdd_add, map_mul, ord_mul _ (hne _) (hne _)] } :
      X →+ ℤ).toIntLinearMap
  obtain ⟨y, hy⟩ : ∃ y, D.P.toLinearMap.flip y = d :=
    (LinearMap.IsPerfPair.bijective_right D.P.toLinearMap).2 d
  have h (χ : X) : ord x (τ (ofAdd χ)) = D.P.toLinearMap χ y := (LinearMap.congr_fun hy χ).symm
  refine ⟨y, h, _, D.inv_tpow_mul_tor_mem_torusArcs (t := e.toRingHom.toMonoidHom.comp τ) (y := y)
    fun χ ↦ ?_, ?_⟩
  · rw [← h, ← he _ (hne _)]
    exact fun m hm ↦ HahnSeries.coeff_eq_zero_of_lt_order hm
  · rw [mul_inv_cancel_left, map_tor]
    rfl

namespace CellDatum

variable {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
  {b : D.P.Base} [Finite ι] [D.P.IsReduced] (hsurj : Function.Surjective D.torus)
  {τ τ' : Multiplicative X →* F} {m v : Points k H F}
  (hm : m ∈ D.rootSubgroup {i | b.IsPos i}) (hv : v ∈ D.rootSubgroup {i | ¬ b.IsPos i})
  (h : (m * D.tor τ)⁻¹ * (v * D.tor τ') ∈ integralPoints k H x)

omit he in
include hsurj hm hv h in
/-- **The orders of opposite forms** at a place differ by a sum of positive coroots. If they are
equal, then the second form may be replaced by a torus point. -/
theorem exists_coweights [NeZero (2 : k)] {n : ℕ} (V : WeightRep D.torus n) :
    ∃ y z : Y, (∀ χ, ord x (τ' (ofAdd χ)) = D.P.toLinearMap χ y) ∧
      (∀ χ, ord x (τ (ofAdd χ)) = D.P.toLinearMap χ z) ∧ z - y ∈ b.corootCone ∧
        (y = z → (v * D.tor τ')⁻¹ * D.tor τ ∈ integralPoints k H x) := by
  obtain ⟨e, he⟩ := exists_laurentExpansion x
  obtain ⟨y, hy, c, hc, hyc⟩ := D.exists_coweight he τ'
  obtain ⟨z, hz, d, hd, hzd⟩ := D.exists_coweight he τ
  have hq : pointsMap k H e v ∈ D.rootSubgroup {i | ¬ b.IsPos i} := D.map_mem_rootSubgroup _ hv
  have hc := D.torusArcs_le_range hc
  have hd := D.torusArcs_le_range hd
  have hs : pointsMap k H e v * D.tpow (ofAdd y) ∈ D.semiOrbit b z := by
    refine ⟨pointsMap k H e m, (Subgroup.closure_le _).2 ?_ (D.map_mem_rootSubgroup e hm), _,
      mul_mem (mul_mem hd ((mem_integralPoints_iff he).1 h)) (inv_mem hc), ?_⟩
    · rintro _ ⟨i, hi, r, rfl⟩
      exact D.x_mem_loopUnipotent b hi r
    · simp only [map_mul, map_inv, hyc, hzd]
      group
  refine ⟨y, z, hy, hz, sub_mem_corootCone_of_mem_semiOrbit b hsurj hq hs, ?_⟩
  rintro rfl
  have h₁ := conj_mem_range_of_mem_semiOrbit b hsurj hq V hs
  rw [mem_integralPoints_iff he]
  convert mul_mem (mul_mem (inv_mem hc) (inv_mem h₁)) hd using 1
  simp only [map_mul, map_inv, hyc, hzd]
  group

omit he [IsAlgClosed k] [IsCurveField k F] [Finite ι] [D.P.IsReduced] in
/-- Weights that are positive on the simple coroots are positive on the sums of positive coroots. -/
theorem eq_zero_or_pos_of_mem_corootCone {χ : X} (hχ : ∀ i ∈ b.support, 0 < D.P.coroot' i χ) {y : Y}
    (hy : y ∈ b.corootCone) : y = 0 ∨ 0 < D.P.toLinearMap χ y := by
  induction hy using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, hi, rfl⟩ := h
    exact .inr (hχ i hi)
  | zero => exact .inl rfl
  | add y z _ _ hy hz =>
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact .inl (add_zero 0)
    · exact .inr (by rwa [zero_add])
    · exact .inr (by rwa [add_zero])
    · exact .inr (by rw [map_add]; exact add_pos hy hz)

omit he hm hv h in
include hsurj in
/-- **Opposite forms of the same degree split**. -/
theorem BorelForm.inv_point_mul_tor_mem [NeZero (2 : k)] {n : ℕ} (V : WeightRep D.torus n)
    {b' : D.P.Base} (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {β : D.BorelForm F b}
    {β' : D.BorelForm F b'} {q : Points k H F} (hq : q ∈ D.rootSubgroup {i | b.IsPos i})
    (h : ∀ x, (β.point x)⁻¹ * (q * β'.point x) ∈ integralPoints k H x) {χ : X}
    (hχ : ∀ i ∈ b.support, 0 < D.P.coroot' i χ) (hdeg : β'.degree χ ≤ β.degree χ) (x : Place k F) :
    (β'.point x)⁻¹ * D.tor (β.torus x) ∈ integralPoints k H x := by
  choose y z hy hz hyz hmem using fun x ↦ exists_coweights (b := b) (x := x) hsurj
    (m := q⁻¹ * β.unipotent x) (v := β'.unipotent x) (τ := β.torus x) (τ' := β'.torus x)
    (mul_mem (inv_mem hq) (β.unipotent_mem x)) (by
      have := β'.unipotent_mem x
      simpa only [hb'] using this) (by
      convert h x using 1
      simp only [BorelForm.point]
      group) V
  let f (x : Place k F) := ord x (β.torus x (ofAdd χ))
  let f' (x : Place k F) := ord x (β'.torus x (ofAdd χ))
  have hf : (Function.support f).Finite := β.finite_torus.subset fun x hx h ↦ hx (by simp [f, h])
  have hf' : (Function.support f').Finite :=
    β'.finite_torus.subset fun x hx h ↦ hx (by simp [f', h])
  have h₀ (x) := eq_zero_or_pos_of_mem_corootCone hχ (hyz x)
  have h₁ (x) : f x - f' x = D.P.toLinearMap χ (z x - y x) := by rw [map_sub, ← hy, ← hz]
  have h₂ : ∑ᶠ x, (f x - f' x) ≤ 0 := by
    rw [finsum_sub_distrib hf hf']
    exact sub_nonpos.2 (neg_le_neg_iff.1 hdeg)
  have h₃ := (single_le_finsum x ((hf.union hf').subset (Function.support_sub f f')) fun x ↦ by
    rw [h₁]
    exact (h₀ x).elim (fun h ↦ by rw [h, map_zero]) le_of_lt).trans h₂
  rw [h₁] at h₃
  exact hmem x (sub_eq_zero.1 ((h₀ x).resolve_right h₃.not_gt)).symm

end CellDatum

end HopfAlgebra

end
