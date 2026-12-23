import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircledArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Listing

/-!
# A steady listing with one circle

A steadily descending tangle with one circle over a disc gives descending arcs and a descending
circle of the link that cuts out the slice: the closed piece runs once round a component, and the
other pieces are, in their order, the arcs of the other components.

## Main results

* `LinkCobordism.IsSteadyListing.exists_circledArcs`.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.LinkCobordism

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {t r : ℝ} {c : ℝ × ℝ}

/-- A loop on a link, simple but for its ends, is read by a parameter that runs monotonically
through one period. -/
private theorem exists_loop_param {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ContinuousOn g (Icc 0 1)) (himg : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ L.image)
    (hclose : g 0 = g 1)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g u = g v →
      u = v ∨ u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0) :
    ∃ (i : Fin L.numComponents) (τ : ℝ → ℝ) (d : ℝ), (d = 1 ∨ d = -1) ∧
      ContinuousOn τ (Icc 0 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1, L.curve i (τ u) = g u) ∧
      τ 1 = τ 0 + d ∧ StrictMonoOn (fun u => d * τ u) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, τ u = τ 0 + d * s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨i, τ, hτc, hτ⟩ := L.exists_param hg himg
  have heq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, τ u = τ v →
      u = v ∨ u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 := fun u hu v hv h =>
    hinj u hu v hv (by rw [← hτ u hu, ← hτ v hv, h])
  -- the parameter has not come back at the end
  have hne : τ 0 ≠ τ 1 := fun he => by
    have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hhalf : τ (1 / 2) ≠ τ 0 := fun h => by
      rcases heq _ hh 0 h0 h with h | ⟨h, -⟩ | ⟨h, -⟩ <;> norm_num at h
    set y := (τ 0 + τ (1 / 2)) / 2 with hy
    have hyu : y ∈ uIcc (τ 0) (τ (1 / 2)) := by
      rw [mem_uIcc, hy]
      rcases lt_or_gt_of_ne hhalf with h | h
      · exact .inr ⟨by linarith, by linarith⟩
      · exact .inl ⟨by linarith, by linarith⟩
    obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1 / 2) (f := τ)
      (hτc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num)))
      hyu
    obtain ⟨v, hv, hv'⟩ := intermediate_value_uIcc (a := (1 / 2 : ℝ)) (b := 1) (f := τ)
      (hτc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl))
      (by rw [← he, uIcc_comm]; exact hyu)
    rw [uIcc_of_le (by norm_num)] at hu hv
    have hy0 : y ≠ τ 0 ∧ y ≠ τ (1 / 2) :=
      ⟨fun h => hhalf (by linarith), fun h => hhalf (by linarith)⟩
    have hlt : u < 1 / 2 := lt_of_le_of_ne hu.2 fun h => hy0.2 (by rw [← hu', h])
    rcases heq u ⟨hu.1, hu.2.trans (by norm_num)⟩ v ⟨by linarith [hv.1], hv.2⟩
      (hu'.trans hv'.symm) with h | ⟨h, -⟩ | ⟨h, -⟩
    · linarith [hv.1]
    · exact hy0.1 (by rw [← hu', h])
    · linarith
  have hinj' : InjOn τ (Icc 0 1) := fun u hu v hv h => by
    rcases heq u hu v hv h with g | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [g, absurd h hne, absurd h.symm hne]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, τ 1 = τ 0 + k :=
    (L.eq_imp i i _ _ (by rw [hτ 0 h0, hτ 1 h1, hclose])).2
  obtain ⟨d, hd, hmono⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧
      StrictMonoOn (fun u => d * τ u) (Icc 0 1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨1, .inl rfl, by simpa using hτc.strictMonoOn_of_injOn_Icc zero_le_one h.le hinj'⟩
    · exact ⟨-1, .inr rfl,
        by simpa using (hτc.strictAntiOn_of_injOn_Icc zero_le_one h.le hinj').neg⟩
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hpos : (0 : ℝ) < d * k := by
    have := hmono h0 h1 one_pos
    simp only [hk] at this
    linarith [mul_add d (τ 0) (k : ℝ)]
  -- it runs through a single period
  have hone : d * (k : ℝ) = 1 := by
    obtain ⟨N, hN⟩ : ∃ N : ℤ, (N : ℝ) = d * k := by
      rcases hd with rfl | rfl
      exacts [⟨k, by simp⟩, ⟨-k, by simp⟩]
    have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast (hN ▸ hpos : (0 : ℝ) < N)
    rcases hN1.eq_or_lt with h | h
    · rw [← hN, ← h, Int.cast_one]
    · have h2 : (2 : ℝ) ≤ N := by exact_mod_cast h
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc zero_le_one
        (continuousOn_const.mul hτc)
        (show d * τ 0 + 1 ∈ Icc (d * τ 0) (d * τ 1) by
          rw [hk]; constructor <;> linarith [mul_add d (τ 0) (k : ℝ)])
      have hτu : τ u = τ 0 + d := by
        have := congrArg (d * ·) (show d * τ u = d * τ 0 + 1 from hu')
        simpa [← mul_assoc, hdd, mul_add] using this
      have hg' : g u = g 0 := by
        rw [← hτ u hu, ← hτ 0 h0, hτu]
        rcases hd with rfl | rfl
        · simpa using L.curve_add_int i (τ 0) 1
        · simpa using L.curve_add_int i (τ 0) (-1)
      rcases hinj u hu 0 h0 hg' with rfl | ⟨-, h⟩ | ⟨rfl, -⟩
      · simp at hu'
      · norm_num at h
      · have h1u : d * τ 1 = d * τ 0 + 1 := hu'
        rw [hk, mul_add] at h1u
        linarith [hN]
  have hτ1 : τ 1 = τ 0 + d := by
    have := congrArg (d * ·) hone
    simp only [← mul_assoc, hdd, one_mul, mul_one] at this
    rw [hk, this]
  refine ⟨i, τ, d, hd, hτc, hτ, hτ1, hmono, fun s hs => ?_⟩
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc zero_le_one (continuousOn_const.mul hτc)
    (show d * τ 0 + s ∈ Icc (d * τ 0) (d * τ 1) by
      rw [hτ1, mul_add, hdd]; constructor <;> linarith [hs.1, hs.2])
  refine ⟨u, hu, ?_⟩
  have := congrArg (d * ·) (show d * τ u = d * τ 0 + s from hu')
  simpa [← mul_assoc, hdd, mul_add] using this

/-- A steady listing with one circle in a slice, its rim crossed transversally and at no crossing,
gives descending arcs and a circle of the link that cuts out the slice: the arcs run through the
pieces that are arcs, in their order. -/
theorem IsSteadyListing.exists_circledArcs {m : ℕ} {i₀ : Fin (m + 1)}
    {γ : Fin (m + 1) → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.IsSteadyListing t c r {i₀} γ)
    (hL : T.IsSliceAt t L) (hr : 0 < r)
    (htr : ∀ p ∈ T.carrier, p.2 = t → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hinj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q) :
    ∃ A : L.CircledArcs c r m, ∀ j,
      (L.without A.circle).curve (A.arcs.comp j) '' Icc (A.arcs.lo j) (A.arcs.hi j) =
        γ (i₀.succAbove j) '' Icc 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hi₀ : i₀ ∈ ({i₀} : Finset (Fin (m + 1))) := Finset.mem_singleton_self i₀
  have hpiece : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      γ i u ∈ L.image ∧ (γ i u 0, γ i u 1) ∈ roundDisc c r := fun i u hu =>
    have := h.1.cover.symm.subset (mem_iUnion.2 ⟨i, u, hu, rfl⟩)
    ⟨hL.1.subset this.1, this.2⟩
  obtain ⟨ic, τ, d, hd, hτc, hτ, hτ1, hmono, hsurj⟩ := exists_loop_param (h.1.continuousOn i₀)
    (fun u hu => (hpiece i₀ u hu).1) (h.1.closed_eq i₀ hi₀) fun u hu v hv e =>
      (h.1.eq_imp _ _ u hu v hv e).2.imp id fun g => g.2
  -- the circle is the whole component
  have hwhole : ∀ s, ∃ u ∈ Icc (0 : ℝ) 1, γ i₀ u = L.curve ic s := fun s => by
    obtain ⟨u, hu, e⟩ := hsurj (Int.fract (d * (s - τ 0)))
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, τ u = s + k := by
      rw [e, Int.fract]
      rcases hd with rfl | rfl
      · exact ⟨-⌊1 * (s - τ 0)⌋, by push_cast; ring⟩
      · exact ⟨⌊-1 * (s - τ 0)⌋, by ring⟩
    exact ⟨u, hu, by rw [← hτ u hu, hk, L.curve_add_int]⟩
  have hin : ∀ s, L.shadow ic s ∈ roundDisc c r := fun s => by
    obtain ⟨u, hu, e⟩ := hwhole s
    have := (hpiece i₀ u hu).2
    rwa [e] at this
  obtain ⟨A, hA⟩ := h.exists_descendingArcs_sublink hL hr htr hinj
    (L.withoutIndex_injective ic) (fun _ => rfl) (Fin.succAboveOrderEmb i₀)
    (fun i => by
      rw [Finset.mem_singleton]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ Fin.succAbove_ne i₀ j, Fin.exists_succAbove_eq⟩)
    (fun j u hu => by
      obtain ⟨l, s, e⟩ := mem_iUnion.1 (hpiece (i₀.succAbove j) u hu).1
      have hne : l ≠ ic := fun hl => by
        subst hl
        obtain ⟨w, hw, e'⟩ := hwhole s
        exact Fin.succAbove_ne i₀ j (h.1.eq_imp _ _ u hu w hw (e.symm.trans e'.symm)).1
      obtain ⟨k, rfl⟩ := L.exists_withoutIndex hne
      exact mem_iUnion.2 ⟨k, s, e⟩)
    fun i hi u hu hm => by
      obtain rfl := Finset.mem_singleton.1 hi
      obtain ⟨k, s, e⟩ := mem_iUnion.1 hm
      exact L.withoutIndex_ne ic k (L.eq_imp _ _ _ _ (e.trans (hτ u hu).symm)).1
  have hstrict : ∀ {a b u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      τ u = τ 0 + d * a → τ v = τ 0 + d * b → a < b → u < v := fun {a b u v} hu hv ea eb hab => by
    refine (hmono.lt_iff_lt hu hv).1 ?_
    simp only [ea, eb]
    rcases hd with rfl | rfl <;> linarith
  refine ⟨{
    circle := ic
    arcs := A
    base := τ 0
    dir := d
    pos := i₀
    dir_eq := hd
    mem_open := fun s => ?_
    base_immersed := ?_
    later_higher := fun s hs u hu hsu he hnot => ?_
    steady := fun s hs => ?_
    below := fun j s hs u he => ?_ }, fun j => (hA j).1⟩
  · refine (show L.sqDist c ic s ≤ r ^ 2 from hin s).lt_of_ne fun he => ?_
    have hmax : IsLocalMax (L.sqDist c ic) s :=
      .of_forall fun x => (show L.sqDist c ic x ≤ r ^ 2 from hin x).trans he.ge
    exact radialSpeed_ne_zero hL htr he
      (by linarith [hmax.hasDerivAt_eq_zero (L.hasDerivAt_sqDist_self c ic s)])
  · rcases h.2 i₀ 0 h0 with hv | ⟨hc, -⟩
    · rw [← hτ 0 h0] at hv
      exact IsSliceAt.deriv_shadow_ne_zero hL hv
    · exact absurd (hc hi₀).1 (lt_irrefl _)
  · obtain ⟨a, ha, ea⟩ := hsurj s hs
    obtain ⟨b, hb, eb⟩ := hsurj u hu
    have hab : a < b := hstrict ha hb ea eb hsu
    rw [← ea, ← eb] at he ⊢
    rw [hτ a ha, hτ b hb]
    refine h.1.later_higher i₀ i₀ a ha b hb (.inr ⟨rfl, hab⟩) ?_ fun g => ?_
    · rw [← hτ a ha, ← hτ b hb]; exact he
    · rcases (h.1.eq_imp _ _ a ha b hb g).2 with g | ⟨-, ⟨ga, gb⟩ | ⟨ga, -⟩⟩
      · exact hab.ne g
      · subst ga gb
        refine hnot ⟨?_, ?_⟩ <;> rcases hd with rfl | rfl <;> linarith
      · linarith [hb.2]
  · obtain ⟨a, ha, ea⟩ := hsurj s hs
    have := steady_of_strictMonoOn h hL hτc hτ hmono hd ha
    rwa [ea] at this
  · obtain ⟨v, hv, ev⟩ := (hA j).1.subset (mem_image_of_mem _ hs)
    obtain ⟨w, hw, ew⟩ := hwhole u
    have ev' : γ (i₀.succAbove j) v = (L.without ic).curve (A.comp j) s := ev
    have hne : γ (i₀.succAbove j) v ≠ γ i₀ w := fun g =>
      Fin.succAbove_ne i₀ j (h.1.eq_imp _ _ v hv w hw g).1
    have hsh : (γ (i₀.succAbove j) v 0, γ (i₀.succAbove j) v 1) = (γ i₀ w 0, γ i₀ w 1) := by
      rw [ev', ew]; exact he
    rw [← ev', ← ew]
    split_ifs with hj
    · refine h.1.later_higher _ _ v hv w hw (.inl ?_) hsh hne
      rw [Fin.succAbove_lt_iff_castSucc_lt]
      exact hj
    · refine h.1.later_higher _ _ w hw v hv (.inl ?_) hsh.symm hne.symm
      rw [Fin.lt_succAbove_iff_le_castSucc]
      exact not_lt.1 hj

end Canon.LinkCobordism

end
