/-
A compact space opened along the cores of disjoint bands.
-/
import Canon.Lemmas.Surface.CompletionPieces
import Canon.Lemmas.Topology.BandIsotopy

/-!
# Opening a space along the cores of bands

Let disjoint bands `c`, of height `t ∈ ℝ`, and half-open collars `d` lie in a compact space.  What
is left without the cores of the bands and the edges of the collars is carried, by widening the
cores, into what is left without the open bands `|t| < 1`, and there only circles are missing: two
for each band and the edges.

## Main results

* `Surface.exists_bandSide`: the part of a band beyond the height one is a half-open collar.
* `Surface.isCircleCompletion_of_bands`: the completion by circles.
-/

open Set Function Topology FurtherTheory.CutPieces
open scoped NNReal

namespace Surface

variable {X ι β : Type*} [TopologicalSpace X] [TopologicalSpace ι] [TopologicalSpace β]
  {c : (ι × Circle) × ℝ → X} {d : β × Circle × ℝ≥0 → X} {V X₀ : Set X}

/-- One side of the bands, beyond the height one, is a half-open collar of what is left when the
heights of absolute value less than one are taken out. -/
theorem exists_bandSide (hc : IsOpenEmbedding c)
    (hX₀ : ∀ x, x ∈ X₀ ↔ ∀ b t, |t| < 1 → c (b, t) ≠ x) {η : ℝ} (hη : |η| = 1) :
    ∃ h : ι × Circle × ℝ≥0 → X₀, IsOpenEmbedding h ∧
      ∀ i z t, (h (i, z, t) : X) = c ((i, z), η * (1 + t)) := by
  have hη0 : η ≠ 0 := fun h => by simp [h] at hη
  have hη2 : η * η = 1 := by rw [← abs_mul_abs_self, hη, one_mul]
  have hmem : ∀ b t, c (b, t) ∈ X₀ ↔ 1 ≤ |t| := fun b t => by
    rw [hX₀]
    refine ⟨fun h => not_lt.1 fun ht => h b t ht rfl, fun h b' t' ht' he => ?_⟩
    rw [(Prod.mk.inj (hc.injective he)).2] at ht'
    exact ht'.not_ge h
  let e : ι × Circle × ℝ≥0 → (ι × Circle) × ℝ := fun q => ((q.1, q.2.1), η * (1 + q.2.2))
  have he : IsEmbedding e :=
    (IsEmbedding.id.prodMap ((Homeomorph.mulLeft₀ η hη0).isEmbedding.comp
      ((Homeomorph.addLeft (1 : ℝ)).isEmbedding.comp NNReal.isEmbedding_coe))).comp
      (Homeomorph.prodAssoc ι Circle ℝ≥0).symm.isEmbedding
  have h1 : ∀ t : ℝ≥0, |η * (1 + t)| = 1 + t := fun t => by
    rw [abs_mul, hη, one_mul, abs_of_nonneg (by positivity)]
  have hm : ∀ q, c (e q) ∈ X₀ := fun q => (hmem _ _).2 (by
    rw [h1]
    exact le_add_of_nonneg_right q.2.2.2)
  refine ⟨fun q => ⟨c (e q), hm q⟩, ⟨(hc.isEmbedding.comp he).codRestrict _ hm, ?_⟩,
    fun i z t => rfl⟩
  have hr : range (fun q => (⟨c (e q), hm q⟩ : X₀)) = Subtype.val ⁻¹' (c '' {q | 0 < η * q.2}) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨e q, ?_, rfl⟩
      show 0 < η * (η * (1 + q.2.2))
      rw [← mul_assoc, hη2]
      positivity
    · rintro ⟨⟨b, t⟩, (h0 : 0 < η * t), hx⟩
      have h2 := (hmem b t).1 (hx ▸ x.2)
      have h3 : η * t = |t| := by rw [← abs_of_pos h0, abs_mul, hη, one_mul]
      have h4 : η * (1 + (|t| - 1)) = t := by
        rw [add_sub_cancel, ← h3, ← mul_assoc, hη2, one_mul]
      exact ⟨(b.1, b.2, ⟨|t| - 1, sub_nonneg.2 h2⟩),
        Subtype.ext ((congrArg (fun t => c (b, t)) h4).trans hx)⟩
  rw [hr]
  exact (hc.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).preimage continuous_subtype_val

variable [CompactSpace X] [T2Space X] [CompactSpace ι] [CompactSpace β]

/-- **Opening along the cores.**  The complement `V` of the cores of the bands `c` and of the edges
of the collars `d` is completed by circles to the complement `X₀` of the open bands `|t| < 1`.  The
inclusion `j` is a section of the collapse of the bands onto their cores. -/
theorem isCircleCompletion_of_bands (hc : IsOpenEmbedding c) (hd : IsOpenEmbedding d)
    (hcd : Disjoint (range c) (range d))
    (hV : ∀ x, x ∈ V ↔ (∀ b, c (b, 0) ≠ x) ∧ ∀ i z, d (i, z, 0) ≠ x)
    (hX₀ : ∀ x, x ∈ X₀ ↔ ∀ b t, |t| < 1 → c (b, t) ≠ x) {j : X → X}
    (hj : ∀ x, changeHeight c collapseLine (j x) = x) :
    (∀ x, changeHeight c collapseLine x ∈ V → j (changeHeight c collapseLine x) = x) ∧
    ∃ (hm : MapsTo j V X₀) (h : ((ι ⊕ ι) ⊕ β) × Circle × ℝ≥0 → X₀),
      IsCircleCompletion (hm.restrict j V X₀) h ∧
      (∀ i z t, (h (.inl (.inl i), z, t) : X) = c ((i, z), 1 + t)) ∧
      (∀ i z t, (h (.inl (.inr i), z, t) : X) = c ((i, z), -(1 + t))) ∧
      ∀ i z t, (h (.inr i, z, t) : X) = d (i, z, t) := by
  set T := changeHeight c collapseLine with hT
  have hTc : ∀ b t, T (c (b, t)) = c (b, collapseLine t) :=
    changeHeight_apply hc.injective collapseLine
  have hTn : ∀ x ∉ range c, T x = x := fun x => changeHeight_of_notMem
  have hTcont : Continuous T := (continuous_changeHeight (A := Unit) hc
    (f := fun q => collapseLine q.2) (continuous_collapseLine.comp continuous_snd)
    fun _ t ht => collapseLine_eq_self ht).comp (.prodMk_right ())
  -- the collapse is one to one over the open piece
  have hinj : ∀ {x y}, T x = T y → T x ∈ V → x = y := fun {x y} h hx => by
    by_cases hxc : x ∈ range c <;> by_cases hyc : y ∈ range c
    · obtain ⟨⟨b, t⟩, rfl⟩ := hxc
      obtain ⟨⟨b', t'⟩, rfl⟩ := hyc
      have h0 : collapseLine t ≠ 0 := fun h0 => ((hV _).1 hx).1 b (by rw [hTc, h0])
      rw [hTc, hTc] at h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (hc.injective h)
      rw [injOn_collapseLine (fun h1 => h0 (collapseLine_eq_zero_iff.2 h1))
        (fun h1 => h0 (h2.trans (collapseLine_eq_zero_iff.2 h1))) h2]
    · obtain ⟨⟨b, t⟩, rfl⟩ := hxc
      rw [hTc, hTn _ hyc] at h
      exact absurd ⟨_, h⟩ hyc
    · obtain ⟨⟨b, t⟩, rfl⟩ := hyc
      rw [hTc, hTn _ hxc] at h
      exact absurd ⟨_, h.symm⟩ hxc
    · rwa [hTn _ hxc, hTn _ hyc] at h
  have hjT : ∀ {x}, T x ∈ V → j (T x) = x := fun {x} hx => hinj (hj _) ((hj _).symm ▸ hx)
  have hm0 : ∀ x, T x ∈ V → x ∈ X₀ := fun x hx => (hX₀ x).2 fun b t ht h => by
    refine ((hV _).1 hx).1 b ?_
    rw [← h, hTc, collapseLine_eq_zero_iff.2 (abs_le.1 ht.le)]
  have hm : MapsTo j V X₀ := fun x hx => hm0 _ ((hj x).symm ▸ hx)
  have hVo : IsOpen V := by
    have h1 : V = (range (fun b => c (b, 0)) ∪ range fun q : β × Circle => d (q.1, q.2, 0))ᶜ := by
      ext x
      simp [hV]
    rw [h1]
    refine (IsCompact.union ?_ ?_).isClosed.isOpen_compl
    · exact isCompact_range (hc.continuous.comp (by fun_prop))
    · exact isCompact_range (hd.continuous.comp (by fun_prop))
  -- the open piece
  have hint : IsOpenEmbedding (hm.restrict j V X₀) := by
    have h1 : IsHomeomorph (V.restrictPreimage T) :=
      isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hTcont.restrictPreimage,
        hTcont.isClosedMap.restrictPreimage V,
        fun x y h => Subtype.ext (hinj (congrArg Subtype.val h) x.2),
        fun y => ⟨⟨j y, by rw [mem_preimage, hj]; exact y.2⟩, Subtype.ext (hj y)⟩⟩
    have h2 := (IsOpenEmbedding.inclusion (s := T ⁻¹' V) (t := X₀) hm0
      ((hVo.preimage hTcont).preimage continuous_subtype_val)).comp
        h1.homeomorph.symm.isOpenEmbedding
    convert h2 using 1
    funext y
    obtain ⟨x, rfl⟩ := h1.homeomorph.surjective y
    refine Subtype.ext ?_
    rw [comp_apply, Homeomorph.symm_apply_apply]
    exact hjT x.2
  -- the collars
  obtain ⟨a, ha, hac⟩ := exists_bandSide hc hX₀ (η := 1) abs_one
  obtain ⟨a', ha', hac'⟩ := exists_bandSide hc hX₀ (η := -1) (by rw [abs_neg, abs_one])
  simp only [one_mul] at hac
  simp only [neg_mul, one_mul] at hac'
  have hdX : ∀ q, d q ∈ X₀ := fun q => (hX₀ _).2 fun b t _ h =>
    disjoint_left.1 hcd ⟨_, h⟩ (mem_range_self q)
  let d' : β × Circle × ℝ≥0 → X₀ := fun q => ⟨d q, hdX q⟩
  have hd' : IsOpenEmbedding d' := by
    refine ⟨hd.isEmbedding.codRestrict _ hdX, ?_⟩
    have h1 : range d' = Subtype.val ⁻¹' range d := by
      ext x
      simp [d', Subtype.ext_iff]
    rw [h1]
    exact hd.isOpen_range.preimage continuous_subtype_val
  have haa : IsOpenEmbedding (Sum.elim a a') := ha.sumElim ha' <|
    ha.injective.sumElim ha'.injective fun q q' h => by
      obtain ⟨i, z, t⟩ := q
      obtain ⟨i', z', t'⟩ := q'
      have h1 := congrArg Subtype.val h
      rw [hac, hac'] at h1
      have h2 : 1 + (t : ℝ) = -(1 + t') := congrArg Prod.snd (hc.injective h1)
      linarith [t.2, t'.2]
  let h₁ : (ι ⊕ ι) × Circle × ℝ≥0 → X₀ := Sum.elim a a' ∘ Homeomorph.sumProdDistrib
  have hh₁ : IsOpenEmbedding h₁ := haa.comp Homeomorph.sumProdDistrib.isOpenEmbedding
  have hr₁ : ∀ q, (h₁ q : X) ∈ range c := by
    rintro ⟨i | i, z, t⟩
    · exact ⟨_, (hac i z t).symm⟩
    · exact ⟨_, (hac' i z t).symm⟩
  have hh : IsOpenEmbedding (Sum.elim h₁ d') := hh₁.sumElim hd' <|
    hh₁.injective.sumElim hd'.injective fun q q' h =>
      disjoint_left.1 hcd (hr₁ q) ⟨q', (congrArg Subtype.val h).symm⟩
  refine ⟨fun x => hjT, hm, Sum.elim h₁ d' ∘ Homeomorph.sumProdDistrib,
    ⟨hint, hh.comp Homeomorph.sumProdDistrib.isOpenEmbedding, fun x => ?_⟩, hac, hac',
    fun i z t => rfl⟩
  have hx : x ∈ range (hm.restrict j V X₀) ↔ T x ∈ V := by
    constructor
    · rintro ⟨y, rfl⟩
      exact (hj y).symm ▸ y.2
    · exact fun h => ⟨⟨T x, h⟩, Subtype.ext (hjT h)⟩
  rw [hx, hV]
  by_cases hxc : (x : X) ∈ range c
  · obtain ⟨⟨⟨i, z⟩, t⟩, ht⟩ := hxc
    have h1 : 1 ≤ |t| := not_lt.1 fun h => (hX₀ x).1 x.2 _ _ h ht
    have h0 : ∀ i' z' t', |t'| ≤ 1 → c ((i', z'), t') = x → c ((i, z), 0) = T x := by
      intro i' z' t' h' h
      rw [← ht, hTc, ← (Prod.mk.inj (hc.injective (h.trans ht.symm))).2,
        collapseLine_eq_zero_iff.2 (abs_le.1 h')]
    constructor
    · rintro ⟨h, -⟩ ((i' | i') | i') z' hz
      · exact h _ (h0 _ _ _ (by simp) ((hac i' z' 0).symm.trans (congrArg Subtype.val hz)))
      · exact h _ (h0 _ _ _ (by simp) ((hac' i' z' 0).symm.trans (congrArg Subtype.val hz)))
      · exact disjoint_left.1 hcd ⟨_, ht⟩ ⟨_, congrArg Subtype.val hz⟩
    · refine fun h => ⟨fun b hb => ?_, fun i' z' hz => ?_⟩
      · rw [← ht, hTc] at hb
        have h2 := collapseLine_eq_zero_iff.1 (Prod.mk.inj (hc.injective hb)).2.symm
        rcases abs_eq one_pos.le |>.1 (le_antisymm (abs_le.2 h2) h1) with rfl | rfl
        · exact h (.inl (.inl i)) z (Subtype.ext ((hac i z 0).trans (by simpa using ht)))
        · exact h (.inl (.inr i)) z (Subtype.ext ((hac' i z 0).trans (by simpa using ht)))
      · rw [← ht, hTc] at hz
        exact disjoint_left.1 hcd ⟨_, rfl⟩ ⟨_, hz⟩
  · rw [hTn _ hxc]
    refine ⟨?_, fun h => ⟨fun b hb => hxc ⟨_, hb⟩, fun i z hz => h (.inr i) z (Subtype.ext hz)⟩⟩
    rintro ⟨-, h⟩ ((i | i) | i) z hz
    · exact hxc ⟨_, (hac i z 0).symm.trans (congrArg Subtype.val hz)⟩
    · exact hxc ⟨_, (hac' i z 0).symm.trans (congrArg Subtype.val hz)⟩
    · exact h i z (congrArg Subtype.val hz)

end Surface
