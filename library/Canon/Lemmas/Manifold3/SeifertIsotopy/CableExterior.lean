/-
The exterior of a curve on the boundary of an embedded solid torus.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampenAmalgam
import Canon.Lemmas.Knot.Cable.GroupModel
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Topology.HomotopyEquivPathConnected
import Mathlib.Analysis.Complex.Circle

/-!
# The exterior of a cable in a manifold

Let `e` be an open embedding of the solid torus `S¹ × ℂ` into a Hausdorff space and `q > 0` prime
to `p`. The complement of the curve of type `(p, q)` on the torus of radius one is the union of
the complement of the inner fins, homotopy equivalent to the complement of the core, and a piece
of the solid torus homotopy equivalent to the core. So its group is that of the complement of the
core with a `q`-th root of the class of the curve adjoined.

## Main results

* `Manifold3.SeifertIsotopy.exists_radialHomotopy`: pushing away from the core.
* `Manifold3.SeifertIsotopy.exists_cable_pushout`: the group.
-/

noncomputable section

open Set Function Topology Metric FundamentalGroup Knot.CableModel
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

variable {X : Type*} [TopologicalSpace X] [T2Space X] {e : Circle × ℂ → X}

/-- Pushing radially away from the core of an open solid torus, at the end out to radius at least
two. -/
theorem exists_radialHomotopy (he : IsOpenEmbedding e) {K : Set X}
    (hK : K = e '' {m | m.2 = 0}) :
    ∃ R : C(I × ↥Kᶜ, ↥Kᶜ), (∀ y, R (0, y) = y) ∧
      (∀ t (y : ↥Kᶜ), (y : X) ∉ range e → R (t, y) = y) ∧
      ∀ t (y : ↥Kᶜ) m, e m = y → ∃ c : ℝ, 1 ≤ c ∧
        (R (t, y) : X) = e (m.1, (c : ℂ) * m.2) ∧ (t = 1 → 2 ≤ ‖(c : ℂ) * m.2‖) := by
  classical
  have hne : ∀ (y : ↥Kᶜ) m, e m = y → m.2 ≠ 0 := fun y m h h0 =>
    y.2 (hK.symm.subset ⟨m, h0, h⟩)
  set k : I × ℂ → ℝ := fun a => 1 + (a.1 : ℝ) * max 0 (2 - 2 * ‖a.2‖ / 3) / ‖a.2‖
  have hk1 : ∀ a, 1 ≤ k a := fun a => le_add_of_nonneg_right
    (div_nonneg (mul_nonneg a.1.2.1 (le_max_left _ _)) (norm_nonneg _))
  set G : I × (Circle × ℂ) → Circle × ℂ := fun a => (a.2.1, (k (a.1, a.2.2) : ℂ) * a.2.2)
  have hG0 : ∀ t m, 3 ≤ ‖(m : Circle × ℂ).2‖ → G (t, m) = m := fun t m h => by
    simp [G, k, max_eq_left (show 2 - 2 * ‖m.2‖ / 3 ≤ 0 by linarith)]
  set F : I × X → X := fun a => extend e (fun m => e (G (a.1, m))) id a.2
  have hFe : ∀ t m, F (t, e m) = e (G (t, m)) := fun t m => he.injective.extend_apply _ _ m
  have hFo : ∀ t, ∀ y ∉ range e, F (t, y) = y := fun t y hy => extend_apply' _ _ _ hy
  have hmem : ∀ t (y : ↥Kᶜ), F (t, y.1) ∉ K := by
    intro t y
    by_cases hr : y.1 ∈ range e
    · obtain ⟨m, hm⟩ := hr
      rw [← hm, hFe, hK]
      rintro ⟨m', h0, h'⟩
      refine hne y m hm ((mul_eq_zero.1 ?_).resolve_left
        (Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (hk1 (t, m.2))).ne'))
      exact (congrArg Prod.snd (he.injective h')).symm.trans h0
    · rw [hFo t _ hr]
      exact y.2
  have hS : IsCompact (e '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 3)) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image he.continuous
  have hFc : Continuous fun a : I × ↥Kᶜ => F (a.1, a.2.1) := by
    refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    suffices h : ContinuousAt F (t, y.1) from
      ContinuousAt.comp (g := F) (f := fun a : I × ↥Kᶜ => (a.1, a.2.1)) (x := (t, y)) h
        (by fun_prop)
    by_cases hr : y.1 ∈ range e
    · obtain ⟨m, hm⟩ := hr
      have hq : IsOpenEmbedding (Prod.map id e : I × (Circle × ℂ) → I × X) :=
        IsOpenEmbedding.id.prodMap he
      rw [show (t, y.1) = Prod.map id e (t, m) from Prod.ext rfl hm.symm]
      refine hq.continuousAt_iff.1 ?_
      refine ContinuousAt.congr (f := fun a => e (G a)) ?_
        (Filter.Eventually.of_forall fun a => (hFe a.1 a.2).symm)
      refine he.continuous.continuousAt.comp (ContinuousAt.prodMk (by fun_prop) ?_)
      have hk : ContinuousAt k (t, m.2) :=
        continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop)
          (norm_ne_zero_iff.2 (hne y m hm)))
      exact ((Complex.continuous_ofReal.continuousAt.comp hk).comp
        (f := fun a : I × (Circle × ℂ) => (a.1, a.2.2)) (x := (t, m)) (by fun_prop)).mul
          (by fun_prop)
    · refine ContinuousAt.congr continuousAt_snd ?_
      filter_upwards [(hS.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (t, y.1) ∈ Prod.snd ⁻¹' (e '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 3))ᶜ from
          fun h => hr (image_subset_range _ _ h))] with a ha
      by_cases har : a.2 ∈ range e
      · obtain ⟨m, hm⟩ := har
        have h3 : 3 ≤ ‖m.2‖ := not_lt.1 fun h =>
          ha ⟨m, ⟨mem_univ _, mem_closedBall_zero_iff.2 h.le⟩, hm⟩
        rw [show a = (a.1, e m) from Prod.ext rfl hm.symm, hFe, hG0 a.1 m h3]
      · exact (hFo a.1 a.2 har).symm
  refine ⟨⟨fun a => ⟨F (a.1, a.2.1), hmem a.1 a.2⟩, hFc.subtype_mk _⟩, fun y => Subtype.ext ?_,
    fun t y hy => Subtype.ext (hFo t _ hy), fun t y m hm => ⟨k (t, m.2), hk1 _, ?_, ?_⟩⟩
  · show F (0, y.1) = y.1
    by_cases hr : y.1 ∈ range e
    · obtain ⟨m, hm⟩ := hr
      rw [← hm, hFe]
      simp [G, k]
    · exact hFo 0 _ hr
  · show F (t, y.1) = _
    rw [← hm, hFe]
  · rintro rfl
    have hr : (0 : ℝ) < ‖m.2‖ := norm_pos_iff.2 (hne y m hm)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hk1 _))]
    simp only [k, Icc.coe_one, one_mul]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
    linarith [le_max_right (0 : ℝ) (2 - 2 * ‖m.2‖ / 3), norm_nonneg m.2]

/-- The curve of type `(p, q)` is the part of radius one of the fins. -/
theorem exists_zpow_eq_iff {p q : ℤ} (hpq : IsCoprime p q) (m : Circle × ℂ) :
    (∃ s : Circle, (s ^ q, ((s ^ p : Circle) : ℂ)) = m) ↔ ‖m.2‖ = 1 ∧ IsDir p q m := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨Circle.norm_coe _, ?_⟩
    have h := (isDir_mul_coe_iff (p := p) (q := q) one_pos (s ^ q) (s ^ p)).2 (by
      rw [← zpow_mul, ← zpow_mul, mul_comm])
    simpa using h
  · obtain ⟨z, w⟩ := m
    rintro ⟨hn, hd⟩
    let d : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hn⟩
    have hd' : d ^ q = z ^ p := by
      refine (isDir_mul_coe_iff one_pos z d).1 ?_
      rw [Complex.ofReal_one, one_mul]
      exact hd
    obtain ⟨u, v, huv⟩ := hpq
    refine ⟨d ^ u * z ^ v, Prod.ext ?_ (congrArg Subtype.val (show _ = d from ?_))⟩
    · rw [mul_zpow, ← zpow_mul, mul_comm u q, zpow_mul, hd', ← zpow_mul, ← zpow_mul, ← zpow_add,
        show p * u + v * q = 1 by linear_combination huv, zpow_one]
    · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm v p, zpow_mul z, ← hd', ← zpow_mul,
        ← zpow_add, show u * p + q * v = 1 by linear_combination huv, zpow_one]

set_option maxHeartbeats 800000 in
/-- **The group of a cable.** The group of the complement of the curve `C` of type `(p, q)`,
`q > 0`, on the boundary of a solid torus is that of the complement of the core `K` with a `q`-th
root of any class of the curve adjoined. -/
theorem exists_cable_pushout (he : IsOpenEmbedding e) {p q : ℤ} (hq : 0 < q)
    (hpq : IsCoprime p q) {K C : Set X} (hK : K = e '' {m | m.2 = 0})
    (hC : C = range fun s : Circle => e (s ^ q, ((s ^ p : Circle) : ℂ)))
    [PathConnectedSpace ↥Kᶜ] (γ : C(Circle, ↥Kᶜ))
    (hγ : ∀ s, (γ s : X) = e (s ^ q, ((s ^ p : Circle) : ℂ)))
    {k₀ : ↥Kᶜ} {m : FundamentalGroup ↥Kᶜ k₀} (hm : RepresentsLoop m γ) :
    ∃ (x₀ : ↥Cᶜ) (j : FundamentalGroup ↥Kᶜ k₀ →* FundamentalGroup ↥Cᶜ x₀)
      (c : FundamentalGroup ↥Cᶜ x₀),
      j m = c ^ q ∧
        (∀ (H : Type) [Group H] (f : FundamentalGroup ↥Kᶜ k₀ →* H) (x : H), f m = x ^ q →
          ∃ g : FundamentalGroup ↥Cᶜ x₀ →* H, g.comp j = f ∧ g c = x) ∧
        ∀ (H : Type) [Group H] (g g' : FundamentalGroup ↥Cᶜ x₀ →* H),
          g.comp j = g'.comp j → g c = g' c → g = g' := by
  obtain ⟨u, v, huv⟩ := id hpq
  have hCm : ∀ m, e m ∈ C ↔ ‖m.2‖ = 1 ∧ IsDir p q m := fun m => by
    rw [← exists_zpow_eq_iff hpq, hC, mem_range]
    exact exists_congr fun s => he.injective.eq_iff
  have hCe : C ⊆ range e := by
    rw [hC]
    exact range_subset_iff.2 fun s => mem_range_self _
  -- the two pieces
  set N : Set X := e '' {m | ‖m.2‖ ≤ 1 ∧ IsDir p q m} with hN
  set U : Set ↥Cᶜ := {x | x.1 ∉ N}
  set V : Set ↥Cᶜ := {x | x.1 ∈ e '' inner p q}
  have hNc : IsClosed N := by
    refine (IsCompact.image ?_ he.continuous).isClosed
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
      ((isClosed_le continuous_snd.norm continuous_const).inter (isClosed_isDir hq)) ?_
    rintro m ⟨hm, -⟩
    exact ⟨mem_univ _, mem_closedBall_zero_iff.2 hm⟩
  have hUo : IsOpen U := hNc.isOpen_compl.preimage continuous_subtype_val
  have hVo : IsOpen V := (he.isOpenMap _ (isOpen_inner hq)).preimage continuous_subtype_val
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => by
    by_cases hx : x.1 ∈ N
    · obtain ⟨m, ⟨hm, hd⟩, hmx⟩ := hx
      have hne : ‖m.2‖ ≠ 1 := fun h => x.2 (hmx ▸ (hCm m).2 ⟨h, hd⟩)
      exact Or.inr ⟨m, ⟨by linarith, fun _ => lt_of_le_of_ne hm hne⟩, hmx⟩
    · exact Or.inl hx
  -- the outer piece and the complement of the core
  have hNK : K ⊆ N := by
    rw [hK]
    rintro _ ⟨⟨z, w⟩, hw, rfl⟩
    obtain rfl : w = 0 := hw
    exact ⟨(z, 0), ⟨by simp, isDir_zero hq z⟩, rfl⟩
  obtain ⟨R, hR0, hRo, hRe⟩ := exists_radialHomotopy he hK
  have hstay : ∀ t (y : ↥Kᶜ), y.1 ∉ N ∨ t = 1 → (R (t, y) : X) ∉ N := by
    intro t y h
    by_cases hr : y.1 ∈ range e
    · obtain ⟨m, hm⟩ := hr
      obtain ⟨c, hc1, hc, hc2⟩ := hRe t y m hm
      rintro ⟨m', ⟨hn, hd⟩, h'⟩
      rw [he.injective (h'.trans hc)] at hn hd
      rcases h with h | rfl
      · refine h ⟨m, ⟨le_trans ?_ hn, (isDir_smul_iff (zero_lt_one.trans_le hc1) _ _).1 hd⟩, hm⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hc1)]
        exact le_mul_of_one_le_left (norm_nonneg _) hc1
      · linarith [hc2 rfl]
    · rw [hRo t y hr]
      exact fun hy => hr (image_subset_range _ _ hy)
  have hoffC : ∀ y : X, y ∉ N → y ∉ C := fun y hy hyC => by
    obtain ⟨m, rfl⟩ := hCe hyC
    exact hy ⟨m, ⟨((hCm m).1 hyC).1.le, ((hCm m).1 hyC).2⟩, rfl⟩
  let toK : C(U, ↥Kᶜ) :=
    ⟨fun x => ⟨x.1.1, fun h => x.2 (hNK h)⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let hE : ContinuousMap.HomotopyEquiv U ↥Kᶜ :=
    { toFun := toK
      invFun := ⟨fun y => ⟨⟨(R (1, y)).1, hoffC _ (hstay 1 y (Or.inr rfl))⟩,
          hstay 1 y (Or.inr rfl)⟩,
        ((continuous_subtype_val.comp (R.continuous.comp (Continuous.prodMk_right 1))).subtype_mk
          _).subtype_mk _⟩
      left_inv := ContinuousMap.Homotopic.symm
        ⟨{ toFun := fun a => ⟨⟨(R (a.1, toK a.2)).1, hoffC _ (hstay a.1 _ (Or.inl a.2.2))⟩,
              hstay a.1 _ (Or.inl a.2.2)⟩
           continuous_toFun := ((continuous_subtype_val.comp (R.continuous.comp (by fun_prop))
             ).subtype_mk _).subtype_mk _
           map_zero_left := fun x => Subtype.ext (Subtype.ext (by
             show (R (0, toK x)).1 = x.1.1
             rw [hR0]
             rfl))
           map_one_left := fun x => rfl }⟩
      right_inv := ContinuousMap.Homotopic.symm
        ⟨{ toContinuousMap := R
           map_zero_left := hR0
           map_one_left := fun y => rfl }⟩ }
  -- the inner piece and the common part
  have hin : ∀ m ∈ inner p q, e m ∉ C := fun m hm h =>
    absurd (hm.2 ((hCm m).1 h).2) (not_lt.2 ((hCm m).1 h).1.ge)
  let fIn : ↥(inner p q) → ↥Cᶜ := fun m => ⟨e m, hin m m.2⟩
  have hfIn : IsEmbedding fIn :=
    (he.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict Cᶜ fun m => hin m.1 m.2
  let hIn : ↥(inner p q) ≃ₜ ↥V := hfIn.toHomeomorph.trans (Homeomorph.setCongr (by
    ext x
    exact ⟨fun ⟨m, hm⟩ => ⟨m.1, m.2, congrArg Subtype.val hm⟩,
      fun ⟨m, hm, hmx⟩ => ⟨⟨m, hm⟩, Subtype.ext hmx⟩⟩))
  let fOff : ↥(offFins p q) → ↥Cᶜ := fun m => ⟨e m, hin m (offFins_subset_inner m.2)⟩
  have hfOff : IsEmbedding fOff :=
    (he.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict Cᶜ fun m =>
      hin m.1 (offFins_subset_inner m.2)
  let hOff : ↥(offFins p q) ≃ₜ ↥(U ∩ V) := hfOff.toHomeomorph.trans (Homeomorph.setCongr (by
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun ⟨m', ⟨_, hd⟩, hm'⟩ => m.2.2 (he.injective hm' ▸ hd),
        ⟨m.1, offFins_subset_inner m.2, rfl⟩⟩
    · rintro ⟨hA, m, ⟨hm3, hm1⟩, hmx⟩
      exact ⟨⟨m, hm3, fun hd => hA ⟨m, ⟨(hm1 hd).le, hd⟩, hmx⟩⟩, Subtype.ext hmx⟩))
  let eOff : ContinuousMap.HomotopyEquiv Circle ↥(U ∩ V) :=
    (offHomotopyEquiv p hq u v huv).symm.trans hOff.toHomotopyEquiv
  let eIn : ContinuousMap.HomotopyEquiv ↥V Circle :=
    hIn.symm.toHomotopyEquiv.trans (innerHomotopyEquiv p q)
  have hpU : IsPathConnected U :=
    isPathConnected_iff_pathConnectedSpace.2 hE.pathConnectedSpace
  have hpV : IsPathConnected V :=
    isPathConnected_iff_pathConnectedSpace.2 eIn.pathConnectedSpace
  have hpUV : IsPathConnected (U ∩ V) :=
    isPathConnected_iff_pathConnectedSpace.2 eOff.symm.pathConnectedSpace
  let z₀ : Circle := 1
  let x₀ : ↥Cᶜ := (eOff.toFun z₀).1
  have hx₀U : x₀ ∈ U := (eOff.toFun z₀).2.1
  have hx₀V : x₀ ∈ V := (eOff.toFun z₀).2.2
  have hcoe : ∀ s : Circle, ((eOff.toFun s).1 : ↥Cᶜ).1 = e (point p q 2 (1 / 2) s) := fun s => rfl
  let ℓ : FundamentalGroup Circle z₀ := circleClass (ContinuousMap.id Circle)
  let w : FundamentalGroup ↥(U ∩ V) ⟨x₀, mem_inter hx₀U hx₀V⟩ :=
    FundamentalGroup.map eOff.toFun z₀ ℓ
  have hw : ∀ c : FundamentalGroup ↥(U ∩ V) ⟨x₀, mem_inter hx₀U hx₀V⟩, ∃ k : ℤ, c = w ^ k := by
    intro c
    obtain ⟨a, ha⟩ := (mulEquivOfHomotopyEquiv eOff z₀).surjective c
    refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv z₀ a), ?_⟩
    have ha' : a = ℓ ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv z₀ a) := by
      apply (Circle.fundamentalGroupEquiv z₀).injective
      rw [map_zpow, Circle.fundamentalGroupEquiv_circleClass_id, ← ofAdd_zsmul, smul_eq_mul, mul_one,
        ofAdd_toAdd]
    exact (ha.symm.trans (mulEquivOfHomotopyEquiv_apply eOff z₀ a)).trans
      ((congrArg (FundamentalGroup.map eOff.toFun z₀) ha').trans (map_zpow _ ℓ _))
  let eV : FundamentalGroup ↥V ⟨x₀, hx₀V⟩ ≃* Multiplicative ℤ :=
    (mulEquivOfHomotopyEquiv eIn ⟨x₀, hx₀V⟩).trans (Circle.fundamentalGroupEquiv _)
  have hwV : eV (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _ w) =
      Multiplicative.ofAdd q := by
    let turn : C(Circle, Circle) :=
      eIn.toFun.comp ((ContinuousMap.inclusion inter_subset_right).comp eOff.toFun)
    have hturn : turn = ⟨fun s => s ^ q, continuous_zpow q⟩ := by
      ext1 s
      have hpt : hIn.symm (ContinuousMap.inclusion inter_subset_right (eOff.toFun s)) =
          ⟨point p q 2 (1 / 2) s, offFins_subset_inner
            (point_mem_offFins hq two_pos (by norm_num) one_half_pos one_half_lt_one s)⟩ := by
        apply hIn.injective
        rw [Homeomorph.apply_symm_apply]
        exact Subtype.ext (Subtype.ext (hcoe s))
      exact congrArg (fun a => (Subtype.val a).1) hpt
    have hdeg : Circle.degree turn = q := by rw [hturn, Circle.degree_zpow]
    have h := Circle.fundamentalGroupEquiv_map turn z₀ ℓ
    rw [Circle.fundamentalGroupEquiv_circleClass_id, hdeg, ← ofAdd_zsmul,
      smul_eq_mul, mul_one] at h
    have h1 := mulEquivOfHomotopyEquiv_apply eIn (⟨x₀, hx₀V⟩ : ↥V)
      (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_right (s := U))) _ w)
    have h2 := map_comp_apply ((ContinuousMap.inclusion (inter_subset_right (s := U) (t := V))))
      eOff.toFun z₀ ℓ
    have h3 := map_comp_apply eIn.toFun
      ((ContinuousMap.inclusion (inter_subset_right (s := U) (t := V))).comp eOff.toFun) z₀ ℓ
    exact (congrArg (Circle.fundamentalGroupEquiv _)
      (h1.trans ((congrArg _ h2.symm).trans h3.symm))).trans h
  obtain ⟨c, hc, hex, huniq⟩ :=
    exists_root_of_isOpen_union hUo hVo hUV hpU hpV hpUV hx₀U hx₀V eV w hw q hwV
  -- the class of the curve in the complement of the core
  let wK : FundamentalGroup ↥Kᶜ (hE.toFun ⟨x₀, hx₀U⟩) := mulEquivOfHomotopyEquiv hE ⟨x₀, hx₀U⟩
    (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ w)
  have hwK : RepresentsLoop wK γ := by
    have hrep := (((representsLoop_circleClass (ContinuousMap.id Circle)).map eOff.toFun).map
      (ContinuousMap.inclusion (inter_subset_left (t := V)))).map hE.toFun
    have h : RepresentsLoop wK (hE.toFun.comp ((ContinuousMap.inclusion
        (inter_subset_left (t := V))).comp (eOff.toFun.comp (ContinuousMap.id Circle)))) := by
      have e1 : wK = FundamentalGroup.map hE.toFun _
          (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ w) :=
        mulEquivOfHomotopyEquiv_apply hE _ _
      rw [e1]
      exact hrep
    refine h.of_homotopic ?_
    have hF : ∀ a : I × Circle,
        e (point p q (2 - (a.1 : ℝ)) ((1 - (a.1 : ℝ)) / 2) a.2) ∈ Kᶜ := by
      intro a h
      obtain ⟨m, h0, hm⟩ := hK.subset h
      have hn : ‖m.2‖ = 2 - (a.1 : ℝ) := by
        rw [he.injective hm, norm_snd_point (by linarith [a.1.2.2])]
      rw [show m.2 = 0 from h0, norm_zero] at hn
      linarith [a.1.2.2]
    refine ⟨{ toFun := fun a => ⟨_, hF a⟩
              continuous_toFun := by
                refine (he.continuous.comp ?_).subtype_mk _
                unfold point
                exact (continuous_snd.zpow q).prodMk ((Complex.continuous_ofReal.comp
                  (by fun_prop)).mul (continuous_subtype_val.comp ((Circle.exp.continuous.comp
                    (by fun_prop)).mul (continuous_snd.zpow p))))
              map_zero_left := fun s => Subtype.ext ?_
              map_one_left := fun s => Subtype.ext ?_ }⟩
    · show e (point p q (2 - ((0 : I) : ℝ)) ((1 - ((0 : I) : ℝ)) / 2) s) =
        e (point p q 2 (1 / 2) s)
      norm_num
    · rw [hγ]
      show e (point p q (2 - ((1 : I) : ℝ)) ((1 - ((1 : I) : ℝ)) / 2) s) = _
      norm_num [point]
  let Ψ := fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath k₀ (hE.toFun ⟨x₀, hx₀U⟩))
  obtain ⟨a, ha⟩ := isConj_iff.1 (((representsLoop_mulEquivOfPath_iff _).2 hm).isConj hwK)
  let Φ : FundamentalGroup ↥Kᶜ k₀ ≃* FundamentalGroup ↥U ⟨x₀, hx₀U⟩ :=
    (Ψ.trans (MulAut.conj a)).trans (mulEquivOfHomotopyEquiv hE ⟨x₀, hx₀U⟩).symm
  have hΦ : Φ m = FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ w :=
    (mulEquivOfHomotopyEquiv hE _).symm_apply_eq.2 ha
  refine ⟨x₀, (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀U⟩).comp
    Φ.toMonoidHom, c, (congrArg _ hΦ).trans hc, fun H _ f x hf => ?_, fun H _ g g' hj hgc => ?_⟩
  · obtain ⟨g, hg, hgc⟩ := hex H (f.comp Φ.symm.toMonoidHom) x (by
      show f (Φ.symm _) = x ^ q
      rw [← hΦ, MulEquiv.symm_apply_apply]
      exact hf)
    exact ⟨g, MonoidHom.ext fun a => (DFunLike.congr_fun hg (Φ a)).trans
      (congrArg f (Φ.symm_apply_apply a)), hgc⟩
  · refine huniq H g g' (MonoidHom.ext fun a => ?_) hgc
    obtain ⟨b, rfl⟩ := Φ.surjective a
    exact DFunLike.congr_fun hj b

end Manifold3.SeifertIsotopy

end
