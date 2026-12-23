/-
A product region between two sets gives an isotopy from one to the other.
-/
import Canon.Lemmas.Surface.EndIsotopy
import Mathlib.Topology.UnitInterval

/-!
# Pushing a set through a product region

Let a product `S × [0, 1]` be embedded in a space, with its interior open.  A set that meets it in
the part `{s ≥ a}` is isotopic to the set that meets it in the part `{s ≥ b}` and agrees with the
first one elsewhere.  Products which meet along an end glue to one product.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.isotopic_of_product`: the isotopy.
* `ComparisonTheorems.RegularNeighbourhood.exists_glued_product`: gluing.
-/

open Set Function Filter Topology
open scoped unitInterval

noncomputable section

namespace ComparisonTheorems.RegularNeighbourhood

/-- The map of the interval that multiplies the odds `s / (1 - s)` by a positive factor. -/
def scaleOdds (l : {l : ℝ // 0 < l}) (s : I) : I :=
  ⟨l * s / (1 - s + l * s), by
    have h1 := s.2.1
    have h2 := s.2.2
    have h3 : 0 ≤ l.1 * s := mul_nonneg l.2.le h1
    exact ⟨div_nonneg h3 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩⟩

/-- The denominator in the definition of `scaleOdds` is positive. -/
private theorem scaleOdds_pos (l : {l : ℝ // 0 < l}) (s : I) : 0 < 1 - (s : ℝ) + l * s := by
  rcases s.2.1.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have := mul_pos l.2 h
    linarith [s.2.2]

/-- `scaleOdds` is continuous in the factor and the point together. -/
theorem continuous_scaleOdds : Continuous fun p : {l : ℝ // 0 < l} × I => scaleOdds p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_) _
  exact (scaleOdds_pos p.1 p.2).ne'

/-- The factor `1` moves no point of the interval. -/
theorem scaleOdds_one (s : I) : scaleOdds ⟨1, one_pos⟩ s = s :=
  Subtype.ext (by simp [scaleOdds])

/-- Scaling by `m` and then by `l` is scaling by `l * m`. -/
theorem scaleOdds_scaleOdds (l m : {l : ℝ // 0 < l}) (s : I) :
    scaleOdds l (scaleOdds m s) = scaleOdds ⟨l * m, mul_pos l.2 m.2⟩ s := by
  have h1 := (scaleOdds_pos m s).ne'
  have h2 := (scaleOdds_pos ⟨l * m, mul_pos l.2 m.2⟩ s).ne'
  have h3 := (scaleOdds_pos l (scaleOdds m s)).ne'
  refine Subtype.ext ?_
  simp only [scaleOdds] at h2 h3 ⊢
  rw [div_eq_div_iff h3 h2]
  field_simp
  ring

/-- The lower end of the interval stays fixed. -/
theorem scaleOdds_zero (l : {l : ℝ // 0 < l}) : scaleOdds l 0 = 0 :=
  Subtype.ext (by simp [scaleOdds])

/-- The upper end of the interval stays fixed. -/
theorem scaleOdds_top (l : {l : ℝ // 0 < l}) : scaleOdds l 1 = 1 :=
  Subtype.ext (by simp [scaleOdds, l.2.ne'])

/-- Scaling the odds preserves and reflects the order of the interval. -/
theorem scaleOdds_le_iff (l : {l : ℝ // 0 < l}) {s t : I} :
    scaleOdds l s ≤ scaleOdds l t ↔ s ≤ t := by
  have h := l.2
  rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe]
  simp only [scaleOdds]
  rw [div_le_div_iff₀ (scaleOdds_pos l s) (scaleOdds_pos l t), mul_assoc, mul_assoc,
    mul_le_mul_iff_right₀ h]
  constructor <;> intro h' <;> linarith

/-- A factor that moves `a` to `b`. -/
private theorem exists_scaleOdds_eq {a b : I} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0)
    (hb1 : b ≠ 1) : ∃ l, scaleOdds l a = b := by
  have h1 : 0 < (a : ℝ) := unitInterval.pos_iff_ne_zero.2 ha0
  have h2 : 0 < (b : ℝ) := unitInterval.pos_iff_ne_zero.2 hb0
  have h3 : 0 < 1 - (a : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 ha1)
  have h4 : 0 < 1 - (b : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hb1)
  refine ⟨⟨b * (1 - a) / (a * (1 - b)), by positivity⟩, Subtype.ext ?_⟩
  simp only [scaleOdds]
  field_simp
  ring

/-- A map is continuous on the range of an embedding `e` if its composite with `e` is continuous. -/
private theorem continuousOn_range_of_isEmbedding {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {e : Y → X} (he : IsEmbedding e) {f : X → Z}
    (hf : Continuous (f ∘ e)) : ContinuousOn f (range e) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hf.comp he.toHomeomorph.symm.continuous).congr fun x => ?_
  obtain ⟨y, rfl⟩ := he.toHomeomorph.surjective x
  simp [domRestrict]

variable {S X : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace X] [T2Space X]

/-- The scalings of the interval, on the second factor of a product embedded in a space and extended
by the identity. -/
private theorem continuous_extend {F : S × I → X} (hF : Continuous F) (hinj : Injective F)
    (hopen : IsOpen (F '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1})) {T : Type*} [TopologicalSpace T]
    {l : T → {l : ℝ // 0 < l}} (hl : Continuous l) : Continuous fun p : T × X =>
      Surface.extendThrough F (fun q => (q.1, scaleOdds (l p.1) q.2)) p.2 := by
  have hFc : IsClosedEmbedding F := hF.isClosedEmbedding hinj
  have he : IsClosedEmbedding (Prod.map (id : T → T) F) := IsClosedEmbedding.id.prodMap hFc
  rw [← continuousOn_univ]
  have h1 : ContinuousOn (fun p : T × X =>
      Surface.extendThrough F (fun q => (q.1, scaleOdds (l p.1) q.2)) p.2)
      (range (Prod.map (id : T → T) F)) := by
    refine continuousOn_range_of_isEmbedding he.isEmbedding ?_
    have : Continuous fun p : T × S × I => F (p.2.1, scaleOdds (l p.1) p.2.2) :=
      hF.comp ((continuous_snd.fst).prodMk
        (continuous_scaleOdds.comp ((hl.comp continuous_fst).prodMk continuous_snd.snd)))
    exact this.congr fun p => (Surface.extendThrough_apply hinj
      (fun q => (q.1, scaleOdds (l p.1) q.2)) p.2).symm
  have h2 : ContinuousOn (fun p : T × X =>
      Surface.extendThrough F (fun q => (q.1, scaleOdds (l p.1) q.2)) p.2)
      {p | p.2 ∉ F '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1}} := by
    refine continuous_snd.continuousOn.congr fun p hp => ?_
    by_cases h : p.2 ∈ range F
    · obtain ⟨q, hq⟩ := h
      have hq' : q.2 = 0 ∨ q.2 = 1 := by
        by_contra! h'
        exact hp ⟨q, h', hq⟩
      rw [← hq, Surface.extendThrough_apply hinj]
      refine congrArg F (Prod.ext rfl ?_)
      rcases hq' with h | h
      · rw [h, scaleOdds_zero]
      · rw [h, scaleOdds_top]
    · exact Surface.extendThrough_of_notMem _ h
  refine (h1.union_of_isClosed h2 he.isClosed_range
    (hopen.isClosed_compl.preimage continuous_snd)).mono fun p _ => ?_
  by_cases h : p.2 ∈ range F
  · obtain ⟨q, hq⟩ := h
    exact .inl ⟨(p.1, q), Prod.ext rfl hq⟩
  · exact .inr fun h' => h (image_subset_range _ _ h')

/-- **Pushing a set through a product region.**  Let the product `S × [0, 1]` be embedded in a space
so that the image of `S × (0, 1)` is open.  Two sets which agree outside the product and meet it in
the parts `{s ≥ a}` and `{s ≥ b}`, with `a` and `b` interior, are isotopic. -/
theorem isotopic_of_product {F : S × I → X} (hF : Continuous F) (hinj : Injective F)
    (hopen : IsOpen (F '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1})) {a b : I} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) {A B : Set X} (hA : ∀ p, F p ∈ A ↔ a ≤ p.2)
    (hB : ∀ p, F p ∈ B ↔ b ≤ p.2) (hAB : ∀ x ∉ range F, x ∈ A ↔ x ∈ B) :
    Surface.IsotopicWithCompactSupport A B := by
  obtain ⟨l, hl⟩ := exists_scaleOdds_eq ha0 ha1 hb0 hb1
  -- the factor moves from `1` to `l`
  let L : I → {l : ℝ // 0 < l} := fun t => ⟨1 - t + t * l, by
    have := scaleOdds_pos l t
    linarith⟩
  have hL : Continuous L := Continuous.subtype_mk (by fun_prop) _
  let g : {l : ℝ // 0 < l} → X → X := fun l =>
    Surface.extendThrough F fun q => (q.1, scaleOdds l q.2)
  have hgF : ∀ l q, g l (F q) = F (q.1, scaleOdds l q.2) := fun l =>
    Surface.extendThrough_apply hinj _
  have hgn : ∀ l, ∀ x ∉ range F, g l x = x := fun l x => Surface.extendThrough_of_notMem _
  have hg : Continuous fun p : {l : ℝ // 0 < l} × X => g p.1 p.2 :=
    continuous_extend hF hinj hopen continuous_id
  have hgg : ∀ l m : {l : ℝ // 0 < l}, l.1 * m = 1 → ∀ x, g l (g m x) = x := fun l m hlm x => by
    by_cases hx : x ∈ range F
    · obtain ⟨q, rfl⟩ := hx
      rw [hgF, hgF, scaleOdds_scaleOdds]
      simp only [hlm, scaleOdds_one]
    · rw [hgn m x hx, hgn l x hx]
  let h : I → X ≃ₜ X := fun t =>
    { toFun := g (L t)
      invFun := g ⟨(L t)⁻¹, inv_pos.2 (L t).2⟩
      left_inv := hgg _ _ (inv_mul_cancel₀ (L t).2.ne')
      right_inv := hgg _ _ (mul_inv_cancel₀ (L t).2.ne')
      continuous_toFun := hg.comp (.prodMk_right _)
      continuous_invFun := hg.comp (.prodMk_right _) }
  have h0 : h 0 = Homeomorph.refl X := Homeomorph.ext fun x => by
    have hL0 : L 0 = ⟨1, one_pos⟩ := Subtype.ext (by simp [L])
    show g (L 0) x = x
    by_cases hx : x ∈ range F
    · obtain ⟨q, rfl⟩ := hx
      rw [hgF, hL0, scaleOdds_one]
    · exact hgn _ x hx
  have hL1 : L 1 = l := Subtype.ext (by simp [L])
  have hmem : ∀ x, h 1 x ∈ B ↔ x ∈ A := fun x => by
    show g (L 1) x ∈ B ↔ x ∈ A
    by_cases hx : x ∈ range F
    · obtain ⟨q, rfl⟩ := hx
      rw [hgF, hB, hA, hL1, ← hl, scaleOdds_le_iff]
    · rw [hgn _ x hx, hAB x hx]
  convert! Surface.IsotopicWithCompactSupport.of_family h
    (hg.comp ((hL.comp continuous_fst).prodMk continuous_snd)) h0 (isCompact_range hF)
    (fun t => hgn (L t)) A using 1
  ext y
  obtain ⟨x, rfl⟩ := (h 1).surjective y
  rw [hmem, (h 1).injective.mem_set_image]

/-- The lower half of the interval, stretched to the interval, with the value `1` on the upper
half. -/
def lowerHalf (s : I) : I := projIcc 0 1 zero_le_one (2 * s)

/-- The upper half of the interval, stretched to the interval, with the value `0` on the lower
half. -/
def upperHalf (s : I) : I := projIcc 0 1 zero_le_one (2 * s - 1)

/-- Up to `1 / 2`, the map `lowerHalf` doubles its argument. -/
theorem coe_lowerHalf {s : I} (hs : (s : ℝ) ≤ 1 / 2) : (lowerHalf s : ℝ) = 2 * s := by
  rw [lowerHalf, projIcc_of_mem _ ⟨by linarith [s.2.1], by linarith⟩]

/-- From `1 / 2` on, the map `upperHalf` sends `s` to `2 * s - 1`. -/
theorem coe_upperHalf {s : I} (hs : 1 / 2 ≤ (s : ℝ)) : (upperHalf s : ℝ) = 2 * s - 1 := by
  rw [upperHalf, projIcc_of_mem _ ⟨by linarith, by linarith [s.2.2]⟩]

omit [CompactSpace S] [T2Space X] in
/-- **Gluing products.**  Two products embedded in a space which meet only along the upper end of
the first and the lower end of the second one, in the same way for all points of `S`, form a
product. -/
theorem exists_glued_product {F G : S × I → X} (hF : Continuous F) (hG : Continuous G)
    (hFi : Injective F) (hGi : Injective G) (hFG : ∀ x, F (x, 1) = G (x, 0))
    (hd : ∀ p q, F p = G q → p.2 = 1 ∨ q.2 = 0) :
    ∃ H : S × I → X, Continuous H ∧ Injective H ∧ range H = range F ∪ range G ∧
      (∀ p : S × I, (p.2 : ℝ) ≤ 1 / 2 → H p = F (p.1, lowerHalf p.2)) ∧
      ∀ p : S × I, 1 / 2 ≤ (p.2 : ℝ) → H p = G (p.1, upperHalf p.2) := by
  classical
  have hlo : Continuous lowerHalf := continuous_projIcc.comp (by fun_prop)
  have hup : Continuous upperHalf := continuous_projIcc.comp (by fun_prop)
  have hhalf : ∀ s : I, (s : ℝ) = 1 / 2 → lowerHalf s = 1 ∧ upperHalf s = 0 := fun s hs =>
    ⟨Subtype.ext (by rw [coe_lowerHalf hs.le, hs]; norm_num),
      Subtype.ext (by rw [coe_upperHalf hs.ge, hs]; norm_num)⟩
  let H : S × I → X := fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then F (p.1, lowerHalf p.2) else G (p.1, upperHalf p.2)
  have h1 : ∀ p : S × I, (p.2 : ℝ) ≤ 1 / 2 → H p = F (p.1, lowerHalf p.2) := fun p hp => if_pos hp
  have h2 : ∀ p : S × I, 1 / 2 ≤ (p.2 : ℝ) → H p = G (p.1, upperHalf p.2) := fun p hp => by
    rcases hp.eq_or_lt with h | h
    · rw [h1 p h.ge, (hhalf p.2 h.symm).1, (hhalf p.2 h.symm).2, hFG]
    · exact if_neg (not_le.2 h)
  have hc : Continuous H := Continuous.if_le
    (hF.comp (continuous_fst.prodMk (hlo.comp continuous_snd)))
    (hG.comp (continuous_fst.prodMk (hup.comp continuous_snd)))
    (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp => by
      rw [(hhalf p.2 hp).1, (hhalf p.2 hp).2, hFG]
  have hlo1 : ∀ s : I, (s : ℝ) ≤ 1 / 2 → lowerHalf s = 1 → (s : ℝ) = 1 / 2 := fun s hs h => by
    have := congrArg Subtype.val h
    rw [coe_lowerHalf hs, Icc.coe_one] at this
    linarith
  have hup0 : ∀ s : I, 1 / 2 ≤ (s : ℝ) → upperHalf s = 0 → (s : ℝ) = 1 / 2 := fun s hs h => by
    have := congrArg Subtype.val h
    rw [coe_upperHalf hs, Icc.coe_zero] at this
    linarith
  have key : ∀ p q : S × I, (p.2 : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (q.2 : ℝ) → H p = H q → p = q :=
    fun p q hp hq h => by
      rw [h1 p hp, h2 q hq] at h
      have h3 : p.1 = q.1 ∧ lowerHalf p.2 = 1 ∧ upperHalf q.2 = 0 := by
        rcases hd _ _ h with h' | h' <;> simp only at h'
        · rw [h', hFG] at h
          have := Prod.ext_iff.1 (hGi h)
          exact ⟨this.1, h', this.2.symm⟩
        · rw [h', ← hFG] at h
          have := Prod.ext_iff.1 (hFi h)
          exact ⟨this.1, this.2, h'⟩
      exact Prod.ext h3.1 (Subtype.ext ((hlo1 _ hp h3.2.1).trans (hup0 _ hq h3.2.2).symm))
  refine ⟨H, hc, fun p q h => ?_, ?_, h1, h2⟩
  · rcases le_total (p.2 : ℝ) (1 / 2) with hp | hp <;>
      rcases le_total (q.2 : ℝ) (1 / 2) with hq | hq
    · rw [h1 p hp, h1 q hq] at h
      have h3 := Prod.ext_iff.1 (hFi h)
      have h4 := congrArg Subtype.val h3.2
      simp only [coe_lowerHalf hp, coe_lowerHalf hq] at h4
      exact Prod.ext h3.1 (Subtype.ext (by linarith))
    · exact key p q hp hq h
    · exact (key q p hq hp h.symm).symm
    · rw [h2 p hp, h2 q hq] at h
      have h3 := Prod.ext_iff.1 (hGi h)
      have h4 := congrArg Subtype.val h3.2
      simp only [coe_upperHalf hp, coe_upperHalf hq] at h4
      exact Prod.ext h3.1 (Subtype.ext (by linarith))
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨p, rfl⟩
      rcases le_total (p.2 : ℝ) (1 / 2) with hp | hp
      · exact .inl ⟨_, (h1 p hp).symm⟩
      · exact .inr ⟨_, (h2 p hp).symm⟩
    · rintro _ ⟨p, rfl⟩
      let s : I := ⟨p.2 / 2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
      have hs : (s : ℝ) ≤ 1 / 2 := by linarith [p.2.2.2, show (s : ℝ) = p.2 / 2 from rfl]
      refine ⟨(p.1, s), (h1 _ hs).trans (congrArg F (Prod.ext rfl (Subtype.ext ?_)))⟩
      rw [coe_lowerHalf hs]
      exact mul_div_cancel₀ _ two_ne_zero
    · rintro _ ⟨p, rfl⟩
      let s : I := ⟨(p.2 + 1) / 2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
      have hs : 1 / 2 ≤ (s : ℝ) := by linarith [p.2.2.1, show (s : ℝ) = (p.2 + 1) / 2 from rfl]
      refine ⟨(p.1, s), (h2 _ hs).trans (congrArg G (Prod.ext rfl (Subtype.ext ?_)))⟩
      rw [coe_upperHalf hs]
      show 2 * (((p.2 : ℝ) + 1) / 2) - 1 = p.2
      ring

end ComparisonTheorems.RegularNeighbourhood
