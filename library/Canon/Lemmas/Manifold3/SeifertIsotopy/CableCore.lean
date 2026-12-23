/-
A curve that runs once along a solid torus on its boundary is isotopic to the core.
-/
import Canon.Topology.IsotopyClasses
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Curves of winding one on the boundary of a solid torus

Let `e` be an open embedding of the open solid torus `ℂ × S¹` into a Hausdorff space `M`.
Isotopies of the torus `e (S¹ × S¹)` extend to `M` radially. A linear curve of winding one on
that torus is a graph over the core, so a translation in each disc carries it onto the core
`e (0 × S¹)` by a homeomorphism of `M` isotopic to the identity.

## Main results

* `Manifold3.SeifertIsotopy.exists_isotopicThrough_of_supported`: supported families extend.
* `Manifold3.SeifertIsotopy.exists_isotopic_image_eq_core`: the curve is isotopic to the core.
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

/-- A continuous bijection that is the identity off a compact set of a Hausdorff space is a
homeomorphism. -/
theorem isHomeomorph_of_eq_id_off_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {g : X → X} (hg : Continuous g) (hb : Bijective g) {K : Set X} (hK : IsCompact K)
    (hid : ∀ x ∉ K, g x = x) : IsHomeomorph g := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hg, fun A hA => ?_, hb⟩
  have hfix : closure Kᶜ ⊆ {x | g x = x} :=
    closure_minimal (fun x hx => hid x hx) (isClosed_eq hg continuous_id)
  have himage : g '' A = g '' (A ∩ K) ∪ A ∩ closure Kᶜ := by
    have h : g '' (A ∩ closure Kᶜ) = A ∩ closure Kᶜ := by
      rw [image_congr fun x hx => hfix hx.2, image_id']
    rw [← h, ← image_union, ← inter_union_distrib_left,
      eq_univ_of_subset (union_subset_union_right K subset_closure) (union_compl_self K),
      inter_univ]
  rw [himage]
  exact ((hK.inter_left hA).image hg).isClosed.union (hA.inter isClosed_closure)

/-- A family of bijections that starts at the identity and has compact support extends along an
open embedding to an isotopy of the identity. -/
theorem exists_isotopicThrough_of_supported {X M : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace M] [T2Space M] {e : X → M} (he : IsOpenEmbedding e) {G : I × X → X}
    (hG : Continuous G) (hb : ∀ t, Bijective fun x => G (t, x)) (h0 : ∀ x, G (0, x) = x)
    {K : Set X} (hK : IsCompact K) (hid : ∀ t, ∀ x ∉ K, G (t, x) = x) :
    ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ (∀ x, h (e x) = e (G (1, x))) ∧
      ∀ y ∉ e '' K, h y = y := by
  classical
  set F : I × M → M := fun p => extend e (fun x => e (G (p.1, x))) id p.2
  have hFe : ∀ t x, F (t, e x) = e (G (t, x)) := fun t x =>
    he.injective.extend_apply _ _ x
  have hFo : ∀ t, ∀ y ∉ e '' K, F (t, y) = y := fun t y hy => by
    by_cases h : y ∈ range e
    · obtain ⟨x, rfl⟩ := h
      rw [hFe, hid t x fun hx => hy (mem_image_of_mem e hx)]
    · exact extend_apply' _ _ _ h
  have hKc : IsClosed (e '' K) := (hK.image he.continuous).isClosed
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    by_cases h : y ∈ range e
    · obtain ⟨x, rfl⟩ := h
      have hq : IsOpenEmbedding (Prod.map id e : I × X → I × M) :=
        IsOpenEmbedding.id.prodMap he
      refine (hq.continuousAt_iff (g := F) (x := (t, x))).1 ?_
      exact ((he.continuous.comp hG).congr fun p => (hFe p.1 p.2).symm).continuousAt
    · refine ContinuousAt.congr continuousAt_snd ?_
      filter_upwards [((hKc.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (t, y) ∈ Prod.snd ⁻¹' (e '' K)ᶜ from
          fun hy => h (image_subset_range _ _ hy)))] with p hp
      exact (hFo p.1 p.2 hp).symm
  have hFb : ∀ t, Bijective fun y => F (t, y) := by
    intro t
    have hrange : ∀ y, F (t, y) ∈ range e ↔ y ∈ range e := fun y => by
      by_cases h : y ∈ range e
      · obtain ⟨x, rfl⟩ := h
        exact ⟨fun _ => mem_range_self x, fun _ => ⟨_, (hFe t x).symm⟩⟩
      · rw [show F (t, y) = y from extend_apply' _ _ _ h]
    refine ⟨fun y y' hyy => ?_, fun y => ?_⟩
    · change F (t, y) = F (t, y') at hyy
      have hiff : y ∈ range e ↔ y' ∈ range e := by rw [← hrange y, hyy, hrange y']
      by_cases h : y ∈ range e
      · obtain ⟨x', rfl⟩ := hiff.1 h
        obtain ⟨x, rfl⟩ := h
        rw [hFe, hFe] at hyy
        rw [(hb t).1 (he.injective hyy)]
      · rwa [show F (t, y) = y from extend_apply' _ _ _ h,
          show F (t, y') = y' from extend_apply' _ _ _ (mt hiff.2 h)] at hyy
    · by_cases h : y ∈ range e
      · obtain ⟨x, rfl⟩ := h
        obtain ⟨x', hx'⟩ := (hb t).2 x
        exact ⟨e x', (hFe t x').trans (congrArg e hx')⟩
      · exact ⟨y, extend_apply' _ _ _ h⟩
  have hhom : ∀ t, IsHomeomorph fun y => F (t, y) := fun t =>
    isHomeomorph_of_eq_id_off_isCompact (hFc.comp (Continuous.prodMk_right t)) (hFb t)
      (hK.image he.continuous) (hFo t)
  refine ⟨(hhom 1).homeomorph _, ?_, hFe 1, hFo 1⟩
  refine (Homeomorph.isotopicThrough_iff.2 ⟨⟨F, hFc⟩, fun y => ?_, fun y => rfl,
    fun t => ⟨(hhom t).homeomorph _, Subgroup.mem_top _, fun y => rfl⟩⟩).symm
  show F (0, y) = y
  by_cases h : y ∈ range e
  · obtain ⟨x, rfl⟩ := h
    rw [hFe, h0]
  · exact extend_apply' _ _ _ h

/-- The translation in each disc by a point of the unit circle, faded out at radius three. -/
theorem exists_translation_family {a : Circle → ℂ} (ha : Continuous a) (hn : ∀ v, ‖a v‖ = 1) :
    ∃ G : I × (ℂ × Circle) → ℂ × Circle, Continuous G ∧ (∀ t, Bijective fun x => G (t, x)) ∧
      (∀ x, G (0, x) = x) ∧
      (∀ t, ∀ x ∉ closedBall (0 : ℂ) 3 ×ˢ (univ : Set Circle), G (t, x) = x) ∧
      ∀ v, G (1, (a v, v)) = (0, v) := by
  set b : ℂ → ℝ := fun z => max (3 / 2 - ‖z‖ / 2) 0 with hb
  have hbl : ∀ z w, |b z - b w| ≤ 1 / 2 * ‖z - w‖ := fun z w => by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 3 / 2 - ‖z‖ / 2 - (3 / 2 - ‖w‖ / 2) = (1 / 2) * (‖w‖ - ‖z‖) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w z) (by norm_num)
  refine ⟨fun p => (p.2.1 - ((p.1 : ℝ) * b p.2.1) • a p.2.2, p.2.2), by fun_prop,
    fun t => ?_, fun x => by simp, ?_, fun v => ?_⟩
  · have hlip : ∀ v z w, dist (((t : ℝ) * b z) • a v) (((t : ℝ) * b w) • a v) ≤
        1 / 2 * dist z w := fun v z w => by
      rw [dist_eq_norm, ← sub_smul, norm_smul, hn, mul_one, ← mul_sub, norm_mul,
        Real.norm_of_nonneg t.2.1, Real.norm_eq_abs, dist_eq_norm]
      exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans (hbl z w)
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨z, v⟩ := x
      obtain ⟨w, v'⟩ := y
      obtain rfl : v = v' := h2
      have h3 : dist z w = dist (((t : ℝ) * b z) • a v) (((t : ℝ) * b w) • a v) := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        linear_combination h1
      have h4 : dist z w ≤ 0 := by linarith [hlip v z w]
      rw [dist_le_zero.1 h4]
    · have hc : ContractingWith (1 / 2 : NNReal)
          fun z => y.1 + ((t : ℝ) * b z) • a y.2 :=
        ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => by
          rw [dist_add_left, show (((1 / 2 : NNReal) : NNReal) : ℝ) = 1 / 2 by norm_num]
          exact hlip y.2 z w⟩
      exact ⟨(hc.fixedPoint _, y.2),
        Prod.ext (sub_eq_iff_eq_add.2 hc.fixedPoint_isFixedPt.symm) rfl⟩
  · rintro t ⟨z, v⟩ hx
    have h3 : 3 < ‖z‖ := by simpa using hx
    simp [hb, max_eq_right (show 3 / 2 - ‖z‖ / 2 ≤ 0 by linarith)]
  · have h1 : b (a v) = 1 := by simp [hb, hn]; norm_num
    simp [h1]

/-- An isotopy of the torus `S¹ × S¹` extends to the solid torus with support in a compact set. -/
theorem exists_radial_family (F : I × (Circle × Circle) ≃ₜ I × (Circle × Circle))
    (hfst : ∀ p, (F p).1 = p.1) (hF0 : ∀ x, F (0, x) = (0, x)) :
    ∃ G : I × (ℂ × Circle) → ℂ × Circle, Continuous G ∧ (∀ t, Bijective fun x => G (t, x)) ∧
      (∀ x, G (0, x) = x) ∧
      (∀ t, ∀ x ∉ closedBall (0 : ℂ) 2 ×ˢ (univ : Set Circle), G (t, x) = x) ∧
      ∀ (u v : Circle), G (1, ((u : ℂ), v)) = (((F (1, (u, v))).2.1 : ℂ), (F (1, (u, v))).2.2) := by
  set r : ℂ → I := fun z => Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * |‖z‖ - 1|) with hr
  set u : ℂ → Circle := fun z =>
    if h : z = 0 then 1 else ⟨(‖z‖⁻¹ : ℝ) • z, by
      show (‖z‖⁻¹ : ℝ) • z ∈ sphere (0 : ℂ) 1
      simpa using norm_smul_inv_norm (𝕜 := ℝ) h⟩ with hu
  have hu0 : ∀ z, z ≠ 0 → (u z : ℂ) = (‖z‖⁻¹ : ℝ) • z := fun z h => by
    rw [hu]
    exact congrArg Subtype.val (dif_neg h)
  have hur : ∀ z : ℂ, ‖z‖ • (u z : ℂ) = z := fun z => by
    by_cases h : z = 0
    · simp [h]
    · rw [hu0 z h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  have hru : ∀ (s : ℝ) (w : Circle), 0 < s → u (s • (w : ℂ)) = w := fun s w hs => by
    have hne : s • (w : ℂ) ≠ 0 := smul_ne_zero hs.ne' (Circle.coe_ne_zero w)
    refine Subtype.ext ?_
    rw [hu0 _ hne, norm_smul, Real.norm_of_nonneg hs.le, Circle.norm_coe, mul_one, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
  have hnorm : ∀ (z : ℂ) (w : Circle), ‖(‖z‖ • (w : ℂ))‖ = ‖z‖ := fun z w => by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z), Circle.norm_coe, mul_one]
  have hr0 : ∀ z, ‖z‖ ≤ 1 / 2 ∨ 3 / 2 ≤ ‖z‖ → r z = 0 := fun z h => by
    refine Set.projIcc_of_le_left _ ?_
    rcases h with h | h
    · linarith [neg_abs_le (‖z‖ - 1)]
    · linarith [le_abs_self (‖z‖ - 1)]
  set k : I → Circle × Circle → Circle × Circle := fun t x => (F (t, x)).2
  have hk : ∀ t x, F (t, x) = (t, k t x) := fun t x => Prod.ext (hfst _) rfl
  have hk0 : ∀ x, k 0 x = x := fun x => congrArg Prod.snd (hF0 x)
  set s : I → ℂ → I := fun t z => ⟨t.1 * (r z).1, mul_nonneg t.2.1 (r z).2.1,
    mul_le_one₀ t.2.2 (r z).2.1 (r z).2.2⟩
  set G : I × (ℂ × Circle) → ℂ × Circle := fun p =>
    (‖p.2.1‖ • ((k (s p.1 p.2.1) (u p.2.1, p.2.2)).1 : ℂ),
      (k (s p.1 p.2.1) (u p.2.1, p.2.2)).2)
  have hs0 : ∀ t z, r z = 0 → s t z = 0 := fun t z h => Subtype.ext (by simp [s, h])
  have hG0 : ∀ t z v, r z = 0 → G (t, (z, v)) = (z, v) := fun t z v h => by
    simp only [G, hs0 t z h, hk0, hur]
  refine ⟨G, ?_, fun t => ?_, fun ⟨z, v⟩ => ?_, ?_, fun w v => ?_⟩
  · refine continuous_iff_continuousAt.2 fun ⟨t, z, v⟩ => ?_
    by_cases hz : z = 0
    · subst hz
      refine ContinuousAt.congr continuousAt_snd ?_
      have hmem : {q : I × (ℂ × Circle) | ‖q.2.1‖ < 1 / 2} ∈ 𝓝 (t, ((0 : ℂ), v)) :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
      filter_upwards [hmem] with p hp
      exact (hG0 _ _ _ (hr0 _ (Or.inl (le_of_lt hp)))).symm
    · have hU : IsOpen {q : I × (ℂ × Circle) | q.2.1 ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hz)
      have hu' : ContinuousOn (fun q : I × (ℂ × Circle) => u q.2.1) {q | q.2.1 ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_induced_rng.2 ?_
        refine ((((continuous_norm.comp (continuous_fst.comp (continuous_snd.comp
          continuous_subtype_val))).inv₀ fun q => norm_ne_zero_iff.2 q.2).smul
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).congr fun q => ?_
        exact (hu0 _ q.2).symm
      have hs' : Continuous fun q : I × (ℂ × Circle) => s q.1 q.2.1 := by
        have : Continuous r := continuous_projIcc.comp (by fun_prop)
        exact Continuous.subtype_mk (by fun_prop) _
      have hkc : ContinuousOn (fun q : I × (ℂ × Circle) => k (s q.1 q.2.1) (u q.2.1, q.2.2))
          {q | q.2.1 ≠ 0} :=
        (continuous_snd.comp F.continuous).comp_continuousOn
          (hs'.continuousOn.prodMk (hu'.prodMk (by fun_prop)))
      exact ((by fun_prop : Continuous fun q : I × (ℂ × Circle) => ‖q.2.1‖).continuousOn.smul
        (continuous_subtype_val.comp_continuousOn (continuous_fst.comp_continuousOn hkc))).prodMk
        (continuous_snd.comp_continuousOn hkc)
  · have hrn : ∀ z w : ℂ, ‖z‖ = ‖w‖ → r z = r w := fun z w h => by simp [hr, h]
    have hkb : ∀ τ, Bijective (k τ) := fun τ => by
      refine ⟨fun x y h => (Prod.mk.inj (F.injective ((hk τ x).trans
        ((congrArg (Prod.mk τ) h).trans (hk τ y).symm)))).2, fun y => ⟨(F.symm (τ, y)).2, ?_⟩⟩
      have h := hfst (F.symm (τ, y))
      rw [F.apply_symm_apply] at h
      show (F (τ, (F.symm (τ, y)).2)).2 = y
      rw [show (τ, (F.symm (τ, y)).2) = F.symm (τ, y) from Prod.ext h rfl, F.apply_symm_apply]
    refine ⟨fun ⟨z, v⟩ ⟨z', v'⟩ h => ?_, fun ⟨y, v⟩ => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hn := congrArg norm h1
      rw [hnorm, hnorm] at hn
      rcases eq_or_ne z 0 with rfl | hz
      · have hz' : z' = 0 := norm_eq_zero.1 (by simpa using hn.symm)
        subst hz'
        simpa [hG0 t 0 v (hr0 0 (Or.inl (by simp))), hG0 t 0 v' (hr0 0 (Or.inl (by simp)))]
          using h
      · have hst : s t z' = s t z := by simp [s, hrn z' z hn.symm]
        rw [hst, ← hn] at h1
        rw [hst] at h2
        have := (hkb _).1 (Prod.ext (Subtype.ext (smul_right_injective ℂ
          (norm_ne_zero_iff.2 hz) h1)) h2)
        obtain ⟨h3, rfl⟩ := Prod.mk.inj this
        rw [← hur z, ← hur z', h3, hn]
    · rcases eq_or_ne y 0 with rfl | hy
      · exact ⟨(0, v), hG0 t 0 v (hr0 0 (Or.inl (by simp)))⟩
      · obtain ⟨x, hx⟩ := (hkb (s t y)).2 (u y, v)
        have hst : s t (‖y‖ • (x.1 : ℂ)) = s t y := by simp only [s, hrn _ y (hnorm y x.1)]
        refine ⟨(‖y‖ • (x.1 : ℂ), x.2), ?_⟩
        simp only [G, hst, hnorm, hru _ _ (norm_pos_iff.2 hy), hx, hur]
  · have h : s 0 z = 0 := Subtype.ext (by simp [s])
    simp only [G, h, hk0, hur]
  · rintro t ⟨z, v⟩ hx
    have h2 : 2 < ‖z‖ := by simpa using hx
    exact hG0 t z v (hr0 z (Or.inr (by linarith)))
  · have h1 : r (w : ℂ) = 1 := Set.projIcc_of_right_le _ (by simp [Circle.norm_coe])
    have hs1 : s 1 (w : ℂ) = 1 := Subtype.ext (by simp [s, h1])
    have hw : u (w : ℂ) = w := by simpa using hru 1 w one_pos
    simp [G, hs1, hw, k, Circle.norm_coe]

/-- **A curve of winding one on the boundary of a solid torus is isotopic to the core.** Such a
curve is linear, `z ↦ (z ^ q, z ^ p)` with `p = ±1`, after an isotopy of the torus. -/
theorem exists_isotopic_image_eq_core {M : Type*} [TopologicalSpace M] [T2Space M]
    {e : ℂ × Circle → M} (he : IsOpenEmbedding e) {p : ℤ} (hp : p = 1 ∨ p = -1) (q : ℤ) :
    ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧
      h '' range (fun z : Circle => e (((z ^ q : Circle) : ℂ), z ^ p)) =
        range fun v => e ((0 : ℂ), v) := by
  have hpp : p * p = 1 := by rcases hp with rfl | rfl <;> rfl
  obtain ⟨G, hG, hGb, hG0, hGid, hG1⟩ := exists_translation_family
    (a := fun v : Circle => ((v ^ (p * q) : Circle) : ℂ))
    (continuous_subtype_val.comp (continuous_zpow (p * q))) (fun v => Circle.norm_coe _)
  obtain ⟨h, hh, hhe, -⟩ := exists_isotopicThrough_of_supported he hG hGb hG0
    ((isCompact_closedBall 0 3).prod isCompact_univ) hGid
  have hval : ∀ z : Circle, h (e (((z ^ q : Circle) : ℂ), z ^ p)) = e ((0 : ℂ), z ^ p) :=
    fun z => by
      have hx : (z ^ q : Circle) = (z ^ p) ^ (p * q) := by
        rw [← zpow_mul, ← mul_assoc, hpp, one_mul]
      rw [hhe, hx, hG1]
  refine ⟨h, hh, ?_⟩
  rw [← range_comp]
  refine subset_antisymm (range_subset_iff.2 fun z => ⟨_, (hval z).symm⟩)
    (range_subset_iff.2 fun v => ⟨v ^ p, ?_⟩)
  rw [Function.comp_apply, hval, ← zpow_mul, hpp, zpow_one]

end Manifold3.SeifertIsotopy

end
