import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEnds
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# The part of a filling that comes from the quotient

When some cusps of a truncated hyperbolic manifold are filled, the filling without the unfilled
boundary tori contains the quotient with the open horoballs of the filled cusps removed: the
unfilled cusps are pushed below the height of truncation, and nothing else is moved.

## Main results

* `Canon.IsCuspEnds.exists_partToFilling`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups unitInterval

namespace Canon

/-- An increasing map of the line onto `(-∞, H)` that is the identity up to `c`. -/
def lowerHeight (c H t : ℝ) : ℝ :=
  H - (H - c) ^ 2 / ((H - c) + max (t - c) 0) + min (t - c) 0

/-- The inverse of `lowerHeight c H` below `H`. -/
def raiseHeight (c H t : ℝ) : ℝ :=
  c + min (t - c) 0 + (H - c) ^ 2 / (H - max t c) - (H - c)

section Heights

variable {c H t : ℝ}

/-- `lowerHeight` is the identity up to `c`. -/
theorem lowerHeight_of_le (hc : c < H) (ht : t ≤ c) : lowerHeight c H t = t := by
  rw [lowerHeight, max_eq_right (by linarith), min_eq_left (by linarith)]
  field_simp [(sub_pos.2 hc).ne']
  ring

/-- `raiseHeight` is the identity up to `c`. -/
theorem raiseHeight_of_le (hc : c < H) (ht : t ≤ c) : raiseHeight c H t = t := by
  rw [raiseHeight, max_eq_right ht, min_eq_left (by linarith)]
  field_simp [(sub_pos.2 hc).ne']
  ring

/-- `lowerHeight` stays below `H` and, above `c`, above `c`. -/
theorem lowerHeight_mem (hc : c < H) (t : ℝ) :
    lowerHeight c H t < H ∧ (c ≤ t → c ≤ lowerHeight c H t) := by
  have hd : 0 < H - c := sub_pos.2 hc
  refine ⟨?_, fun ht => ?_⟩
  · rcases le_total t c with ht | ht
    · rw [lowerHeight_of_le hc ht]; linarith
    · rw [lowerHeight, min_eq_right (by linarith), add_zero, sub_lt_self_iff]
      positivity
  · rw [lowerHeight, min_eq_right (by linarith), add_zero, max_eq_left (by linarith)]
    have : (H - c) ^ 2 / ((H - c) + (t - c)) ≤ H - c := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- `raiseHeight` keeps heights above `c` there. -/
theorem le_raiseHeight (hc : c < H) (ht : c ≤ t) (htH : t < H) : c ≤ raiseHeight c H t := by
  rw [raiseHeight, max_eq_left ht, min_eq_right (by linarith)]
  have : H - c ≤ (H - c) ^ 2 / (H - t) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-- `raiseHeight` undoes `lowerHeight`. -/
theorem raiseHeight_lowerHeight (hc : c < H) (t : ℝ) :
    raiseHeight c H (lowerHeight c H t) = t := by
  rcases le_total t c with ht | ht
  · rw [lowerHeight_of_le hc ht, raiseHeight_of_le hc ht]
  · obtain ⟨-, h2⟩ := lowerHeight_mem hc t
    rw [raiseHeight, max_eq_left (h2 ht), min_eq_right (sub_nonneg.2 (h2 ht)), lowerHeight,
      max_eq_left (sub_nonneg.2 ht), min_eq_right (sub_nonneg.2 ht), add_zero, add_zero,
      sub_sub_cancel]
    field_simp [(sub_pos.2 hc).ne', (show (H - c) + (t - c) ≠ 0 by linarith)]
    ring

/-- `lowerHeight` undoes `raiseHeight` below `H`. -/
theorem lowerHeight_raiseHeight (hc : c < H) (ht : t < H) :
    lowerHeight c H (raiseHeight c H t) = t := by
  rcases le_total t c with h | h
  · rw [raiseHeight_of_le hc h, lowerHeight_of_le hc h]
  · have h2 := le_raiseHeight hc h ht
    rw [lowerHeight, max_eq_left (sub_nonneg.2 h2), min_eq_right (sub_nonneg.2 h2), add_zero,
      raiseHeight, max_eq_left h, min_eq_right (sub_nonneg.2 h), add_zero]
    have : H - t ≠ 0 := by linarith
    have hd : H - c ≠ 0 := by linarith
    rw [show H - c + (c + (H - c) ^ 2 / (H - t) - (H - c) - c) = (H - c) ^ 2 / (H - t) by ring,
      div_div_cancel₀ (by positivity)]
    ring

/-- `lowerHeight` is continuous. -/
theorem continuous_lowerHeight (hc : c < H) : Continuous (lowerHeight c H) := by
  unfold lowerHeight
  refine Continuous.add (continuous_const.sub (continuous_const.div₀ (by fun_prop) fun t => ?_))
    (by fun_prop)
  linarith [le_max_right (t - c) 0]

/-- `raiseHeight` is continuous below `H`. -/
theorem continuousAt_raiseHeight (hc : c < H) (ht : t < H) :
    ContinuousAt (raiseHeight c H) t := by
  unfold raiseHeight
  refine ContinuousAt.sub (ContinuousAt.add (by fun_prop) (ContinuousAt.div₀ continuousAt_const
    (by fun_prop) ?_)) continuousAt_const
  have : max t c < H := max_lt ht hc
  linarith

end Heights

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

/-- The quotient with the open horoballs of the cusps in `F` removed. -/
def filledDomain (F : Set ι) (h : ι → ℝ)
    (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :
    Set (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
  (⋃ i ∈ F, E i '' {p | h i < p.2})ᶜ

omit [Finite ι] in
/-- A point of an end is outside a part of an end exactly when it is another end or another
height. -/
theorem IsCuspEnds.mem_image_iff (hE : IsCuspEnds g h a b j e η E) {i k : ι} {p : Torus × ℝ}
    {S : Set (Torus × ℝ)} (hp : η i < p.2) (hS : ∀ q ∈ S, η k < q.2) :
    E i p ∈ E k '' S ↔ i = k ∧ p ∈ S := by
  constructor
  · rintro ⟨q, hq, e⟩
    have := hE.isOpenEmbedding.injective (a₁ := ⟨k, q, hS q hq⟩) (a₂ := ⟨i, p, hp⟩) e
    obtain rfl : k = i := congrArg Sigma.fst this
    obtain rfl : q = p := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
    exact ⟨rfl, hq⟩
  · rintro ⟨rfl, hp⟩
    exact mem_image_of_mem _ hp

omit [Finite ι] in
/-- An end point lies in the filled domain exactly when it is unfilled or low. -/
theorem IsCuspEnds.mem_filledDomain_iff (hE : IsCuspEnds g h a b j e η E) {F : Set ι} {i : ι}
    {p : Torus × ℝ} (hp : η i < p.2) : E i p ∈ filledDomain F h E ↔ (i ∈ F → p.2 ≤ h i) := by
  simp only [filledDomain, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
  refine ⟨fun H hi => le_of_not_gt fun hlt => H i hi (mem_image_of_mem _ hlt),
    fun H k hk hmem => ?_⟩
  obtain ⟨rfl, hlt⟩ := (hE.mem_image_iff hp fun q hq => (hE.eta_lt k).trans hq).1 hmem
  exact (H hk).not_gt hlt

omit [Finite ι] in
/-- An end point is in the truncation exactly when its height is at most that of truncation. -/
theorem IsCuspEnds.mem_range_iff (hE : IsCuspEnds g h a b j e η E) {i : ι} {p : Torus × ℝ}
    (hp : η i < p.2) : E i p ∈ range j ↔ p.2 ≤ h i := by
  rw [hE.range_eq]
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun H => le_of_not_gt fun hlt => H i (mem_image_of_mem _ hlt), fun H k hmem => ?_⟩
  obtain ⟨rfl, hlt⟩ := (hE.mem_image_iff hp fun q hq => (hE.eta_lt k).trans hq).1 hmem
  exact H.not_gt hlt

/-- The quotient without the open horoballs of the filled cusps sits in a filling as a closed
subset of the complement of the unfilled boundary tori, by a map that agrees on the filled tori
with the parametrisations, and is homotopic to the filling map off the unfilled tori. -/
theorem IsCuspEnds.exists_partToFilling (hE : IsCuspEnds g h a b j e η E) (hj : IsEmbedding j)
    [Nonempty M] (F : Set ι) {jN : M → N} (hjN : IsEmbedding jN) :
    ∃ k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N,
      ContinuousOn k (filledDomain F h E) ∧
      InjOn k (filledDomain F h E) ∧
      k '' filledDomain F h E = range jN \ jN '' (⋃ i ∈ Fᶜ, range (e i)) ∧
      (∀ U, IsOpen U → ∃ V, IsOpen V ∧
        k '' (filledDomain F h E ∩ U) = k '' filledDomain F h E ∩ V) ∧
      (∀ i ∈ F, ∀ x, k (E i (x, h i)) = jN (e i x)) ∧
      ∃ G : C({x : M // x ∉ ⋃ i ∈ Fᶜ, range (e i)} × I, N), ∀ x, G (x, 0) = jN x ∧
        G (x, 1) = k (j x) ∧ ∀ s, G (x, s) ∈ k '' filledDomain F h E := by
  classical
  set c : ι → ℝ := fun i => (η i + h i) / 2 with hc
  have hc1 : ∀ i, η i < c i := fun i => by simp only [hc]; linarith [hE.eta_lt i]
  have hc2 : ∀ i, c i < h i := fun i => by simp only [hc]; linarith [hE.eta_lt i]
  set f : ι → ℝ → ℝ := fun i => if i ∈ F then id else lowerHeight (c i) (h i) with hf
  set f' : ι → ℝ → ℝ := fun i => if i ∈ F then id else raiseHeight (c i) (h i) with hf'
  have hfid : ∀ i t, η i < t → t ≤ c i → f i t = t := fun i t _ ht => by
    simp only [hf]; split_ifs
    exacts [rfl, lowerHeight_of_le (hc2 i) ht]
  have hf'id : ∀ i t, η i < t → t ≤ c i → f' i t = t := fun i t _ ht => by
    simp only [hf']; split_ifs
    exacts [rfl, raiseHeight_of_le (hc2 i) ht]
  have hfη : ∀ i t, η i < t → η i < f i t := fun i t ht => by
    simp only [hf]; split_ifs
    · exact ht
    · rcases le_total t (c i) with h' | h'
      · rwa [lowerHeight_of_le (hc2 i) h']
      · exact (hc1 i).trans_le ((lowerHeight_mem (hc2 i) t).2 h')
  set D := filledDomain F h E with hD
  set R : Set (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    range j \ ⋃ i ∈ Fᶜ, j '' range (e i) with hR
  have hinj := hE.isOpenEmbedding.injective
  -- ends in `R`
  have hRiff : ∀ {i : ι} {p : Torus × ℝ}, η i < p.2 →
      (E i p ∈ R ↔ p.2 ≤ h i ∧ (i ∉ F → p.2 < h i)) := by
    intro i p hp
    simp only [hR, mem_sdiff, hE.mem_range_iff hp, mem_iUnion, exists_prop, not_exists, not_and]
    refine and_congr_right fun hle => ⟨fun H hi => hle.lt_of_ne fun he => H i hi ?_, ?_⟩
    · exact ⟨e i p.1, mem_range_self _, by rw [hE.apply_torus, ← he]⟩
    · rintro H k hk ⟨_, ⟨x, rfl⟩, hx⟩
      rw [hE.apply_torus] at hx
      have := hinj (a₁ := ⟨k, (x, h k), hE.eta_lt k⟩) (a₂ := ⟨i, p, hp⟩) hx
      obtain rfl : k = i := congrArg Sigma.fst this
      have hp2 : (x, h k) = p := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
      exact absurd (H hk) (by rw [← hp2]; exact lt_irrefl _)
  have hf'η : ∀ i p, η i < p.2 → E i p ∈ R → η i < f' i p.2 := fun i p hp hR' => by
    simp only [hf']; split_ifs with hi
    · exact hp
    · rcases le_total p.2 (c i) with h' | h'
      · rwa [raiseHeight_of_le (hc2 i) h']
      · exact (hc1 i).trans_le (le_raiseHeight (hc2 i) h' (((hRiff hp).1 hR').2 hi))
  -- the two changes of height
  set S := changeHeight η E f with hS
  set S' := changeHeight η E f' with hS'
  have hcontS : ContinuousOn S D := continuousOn_changeHeight hE.isOpenEmbedding hc1
    (fun i => hE.isClosed_image i (c i) (hc1 i)) hfid
    (fun i p _ _ => by
      simp only [hf]; split_ifs
      exacts [continuousAt_id, (continuous_lowerHeight (hc2 i)).continuousAt])
    (fun i p hp _ => hfη i _ hp)
  have hcontS' : ContinuousOn S' R := continuousOn_changeHeight hE.isOpenEmbedding hc1
    (fun i => hE.isClosed_image i (c i) (hc1 i)) hf'id
    (fun i p hp hR' => by
      simp only [hf']; split_ifs with hi
      exacts [continuousAt_id, continuousAt_raiseHeight (hc2 i) (((hRiff hp).1 hR').2 hi)])
    hf'η
  have hout : ∀ {q}, (∀ i p, η i < p.2 → E i p ≠ q) → q ∈ D ∧ q ∈ R := by
    intro q hq
    have hr : q ∈ range j := by
      rw [hE.range_eq, mem_compl_iff, mem_iUnion]
      rintro ⟨i, p, hp, rfl⟩
      exact hq i p ((hE.eta_lt i).trans hp) rfl
    refine ⟨?_, hr, ?_⟩
    · simp only [hD, filledDomain, mem_compl_iff, mem_iUnion]
      rintro ⟨i, -, p, hp, rfl⟩
      exact hq i p ((hE.eta_lt i).trans hp) rfl
    · simp only [mem_iUnion]
      rintro ⟨i, -, _, ⟨x, rfl⟩, rfl⟩
      exact hq i (x, h i) (hE.eta_lt i) (hE.apply_torus i x).symm
  have hmaps : ∀ q ∈ D, S q ∈ R ∧ S' (S q) = q := by
    intro q hq
    by_cases hq' : ∃ i p, η i < p.2 ∧ E i p = q
    · obtain ⟨i, p, hp, rfl⟩ := hq'
      rw [hS, changeHeight_apply f hinj hp, hRiff (p := (p.1, f i p.2)) (hfη i _ hp), hS',
        changeHeight_apply f' hinj (p := (p.1, f i p.2)) (hfη i _ hp)]
      have := (hE.mem_filledDomain_iff hp).1 hq
      by_cases hi : i ∈ F
      · simp [hf, hf', hi, this hi]
      · simp [hf, hf', hi, raiseHeight_lowerHeight (hc2 i), (lowerHeight_mem (hc2 i) p.2).1,
          (lowerHeight_mem (hc2 i) p.2).1.le]
    · simp only [not_exists, not_and] at hq'
      rw [hS, changeHeight_of_notMem f hq', hS', changeHeight_of_notMem f' hq']
      exact ⟨(hout hq').2, rfl⟩
  have hmaps' : ∀ q ∈ R, S' q ∈ D ∧ S (S' q) = q := by
    intro q hq
    by_cases hq' : ∃ i p, η i < p.2 ∧ E i p = q
    · obtain ⟨i, p, hp, rfl⟩ := hq'
      have hη' := hf'η i p hp hq
      rw [hS', changeHeight_apply f' hinj hp, hE.mem_filledDomain_iff (p := (p.1, f' i p.2)) hη',
        hS, changeHeight_apply f hinj (p := (p.1, f' i p.2)) hη']
      obtain ⟨h1, h2⟩ := (hRiff hp).1 hq
      by_cases hi : i ∈ F
      · simp [hf, hf', hi, h1]
      · simp [hf, hf', hi, lowerHeight_raiseHeight (hc2 i) (h2 hi)]
    · simp only [not_exists, not_and] at hq'
      rw [hS', changeHeight_of_notMem f' hq', hS, changeHeight_of_notMem f hq']
      exact ⟨(hout hq').1, rfl⟩
  -- back along `j`
  have hinv : ContinuousOn (Function.invFun j) (range j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hj.toHomeomorph.symm.continuous.congr fun x => ?_
    obtain ⟨m, hm⟩ := x.2
    have hx : x = hj.toHomeomorph m := Subtype.ext hm.symm
    subst hx
    show hj.toHomeomorph.symm (hj.toHomeomorph m) = Function.invFun j (j m)
    rw [Homeomorph.symm_apply_apply, Function.leftInverse_invFun hj.injective m]
  have hNinv : ContinuousOn (Function.invFun jN) (range jN) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hjN.toHomeomorph.symm.continuous.congr fun x => ?_
    obtain ⟨m, hm⟩ := x.2
    have hx : x = hjN.toHomeomorph m := Subtype.ext hm.symm
    subst hx
    show hjN.toHomeomorph.symm (hjN.toHomeomorph m) = Function.invFun jN (jN m)
    rw [Homeomorph.symm_apply_apply, Function.leftInverse_invFun hjN.injective m]
  set k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N :=
    fun q => jN (Function.invFun j (S q)) with hk
  have hjk : ∀ q ∈ D, j (Function.invFun j (S q)) = S q := fun q hq =>
    Function.invFun_eq (hmaps q hq).1.1
  set k' : N → MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
    fun n => S' (j (Function.invFun jN n)) with hk'
  have himage : k '' D = range jN \ jN '' (⋃ i ∈ Fᶜ, range (e i)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      rintro ⟨m, hm, hmeq⟩
      obtain rfl := hjN.injective hmeq
      obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 hm
      exact (hmaps q hq).1.2 (mem_iUnion₂.2 ⟨i, hi, _, hm, hjk q hq⟩)
    · rintro _ ⟨⟨m, rfl⟩, hm⟩
      have hmR : j m ∈ R := by
        refine ⟨mem_range_self _, fun hmem => ?_⟩
        obtain ⟨i, hi, x, hx, hxm⟩ := mem_iUnion₂.1 hmem
        exact hm (mem_image_of_mem _ (mem_iUnion₂.2 ⟨i, hi, hj.injective hxm ▸ hx⟩))
      refine ⟨S' (j m), (hmaps' _ hmR).1, ?_⟩
      simp only [hk]
      rw [(hmaps' _ hmR).2, Function.leftInverse_invFun hj.injective m]
  have hk'k : ∀ q ∈ D, k' (k q) = q := fun q hq => by
    simp only [hk', hk]
    rw [Function.leftInverse_invFun hjN.injective, hjk q hq, (hmaps q hq).2]
  have hk'c : ContinuousOn k' (k '' D) := by
    refine hcontS'.comp (hj.continuous.comp_continuousOn (hNinv.mono ?_)) ?_
    · rintro _ ⟨q, -, rfl⟩; exact mem_range_self _
    · rintro _ ⟨q, hq, rfl⟩
      simp only [hk]
      rw [Function.leftInverse_invFun hjN.injective, hjk q hq]
      exact (hmaps q hq).1
  refine ⟨k, hjN.continuous.comp_continuousOn (hinv.comp hcontS fun q hq => (hmaps q hq).1.1),
    fun x hx y hy hxy => by rw [← hk'k x hx, ← hk'k y hy, hxy], himage, fun U hU => ?_,
    fun i hi x => ?_, ?_⟩
  · obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hk'c U hU
    refine ⟨V, hV, ?_⟩
    rw [inter_comm _ V, ← hVeq]
    ext n
    constructor
    · rintro ⟨q, ⟨hq, hqU⟩, rfl⟩
      exact ⟨show k' (k q) ∈ U by rwa [hk'k q hq], mem_image_of_mem _ hq⟩
    · rintro ⟨hnU, q, hq, rfl⟩
      exact ⟨q, ⟨hq, by rwa [mem_preimage, hk'k q hq] at hnU⟩, rfl⟩
  · simp only [hk, hS]
    rw [changeHeight_apply f hinj (hE.eta_lt i), show f i (h i) = h i by simp [hf, hi],
      ← hE.apply_torus, Function.leftInverse_invFun hj.injective]
  · -- the heights are lowered gradually
    set fs : ℝ → ι → ℝ → ℝ := fun s i t => (1 - s) * t + s * f i t
    have hX : ∀ x : {x : M // x ∉ ⋃ i ∈ Fᶜ, range (e i)}, j x ∈ R := fun x =>
      ⟨mem_range_self _, fun hmem => by
        obtain ⟨i, hi, y, hy, hyx⟩ := mem_iUnion₂.1 hmem
        exact x.2 (mem_iUnion₂.2 ⟨i, hi, hj.injective hyx ▸ hy⟩)⟩
    have hfs : ∀ {s : ℝ} {i : ι} {p : Torus × ℝ}, s ∈ Icc (0 : ℝ) 1 → η i < p.2 → E i p ∈ R →
        η i < fs s i p.2 ∧ fs s i p.2 ≤ h i ∧ (i ∉ F → fs s i p.2 < h i) := by
      intro s i p hs hp hR'
      obtain ⟨h1, h2⟩ := (hRiff hp).1 hR'
      have h3 := hfη i p.2 hp
      have h4 : f i p.2 ≤ h i := by
        simp only [hf]; split_ifs with hi
        exacts [h1, (lowerHeight_mem (hc2 i) p.2).1.le]
      refine ⟨?_, ?_, fun hi => ?_⟩
      · exact convex_Ioi (η i) hp h3 (sub_nonneg.2 hs.2) hs.1 (by ring)
      · exact convex_Iic (h i) h1 h4 (sub_nonneg.2 hs.2) hs.1 (by ring)
      · refine convex_Iio (h i) (h2 hi) ?_ (sub_nonneg.2 hs.2) hs.1 (by ring)
        simp only [hf, hi, if_false]
        exact (lowerHeight_mem (hc2 i) p.2).1
    have hcont : ContinuousOn (fun x : ℝ × _ => changeHeight η E (fs x.1) x.2)
        (Icc (0 : ℝ) 1 ×ˢ R) := continuousOn_changeHeight_family hE.isOpenEmbedding hc1
      (fun i => hE.isClosed_image i (c i) (hc1 i))
      (fun s i t h1 h2 => by simp only [fs, hfid i t h1 h2]; ring)
      (fun s i p _ _ => by
        have : Continuous (f i) := by
          simp only [hf]; split_ifs
          exacts [continuous_id, continuous_lowerHeight (hc2 i)]
        simp only [fs]
        fun_prop)
      (fun s i p hp hS' => (hfs hS'.1 hp hS'.2).1)
    have hmem : ∀ x : {x : M // x ∉ ⋃ i ∈ Fᶜ, range (e i)} × I,
        changeHeight η E (fs x.2) (j x.1) ∈ R := by
      rintro ⟨x, s⟩
      by_cases hx' : ∃ i p, η i < p.2 ∧ E i p = j x
      · obtain ⟨i, p, hp, hxp⟩ := hx'
        obtain ⟨h1, h2, h3⟩ := hfs s.2 hp (hxp ▸ hX x)
        rw [← hxp, changeHeight_apply (fs s) hinj hp]
        exact (hRiff (p := (p.1, fs s i p.2)) h1).2 ⟨h2, h3⟩
      · simp only [not_exists, not_and] at hx'
        rw [changeHeight_of_notMem (fs s) hx']
        exact hX x
    refine ⟨⟨fun x => jN (Function.invFun j (changeHeight η E (fs x.2) (j x.1))),
      hjN.continuous.comp (hinv.comp_continuous
        (hcont.comp_continuous
          (f := fun x : {x : M // x ∉ ⋃ i ∈ Fᶜ, range (e i)} × I => ((x.2 : ℝ), j x.1))
          (by have := hj.continuous; fun_prop) fun x => ⟨x.2.2, hX x.1⟩)
        fun x => (hmem x).1)⟩, fun x => ⟨?_, ?_, fun s => ?_⟩⟩
    · show jN (Function.invFun j (changeHeight η E (fs (0 : ℝ)) (j x))) = _
      have h0 : changeHeight η E (fs 0) (j x) = j x := by
        by_cases hx' : ∃ i p, η i < p.2 ∧ E i p = j x
        · obtain ⟨i, p, hp, hxp⟩ := hx'
          rw [← hxp, changeHeight_apply (fs 0) hinj hp]
          simp [fs]
        · simp only [not_exists, not_and] at hx'
          exact changeHeight_of_notMem (fs 0) hx'
      rw [h0, Function.leftInverse_invFun hj.injective]
    · show jN (Function.invFun j (changeHeight η E (fs (1 : ℝ)) (j x))) = _
      rw [show fs 1 = f by funext i t; simp [fs]]
    · refine himage.symm.subset ⟨mem_range_self _, ?_⟩
      rintro ⟨m, hm, hmeq⟩
      obtain ⟨i, hi, hm'⟩ := mem_iUnion₂.1 hm
      refine (hmem (x, s)).2 (mem_iUnion₂.2 ⟨i, hi, m, hm', ?_⟩)
      rw [hjN.injective hmeq]
      exact Function.invFun_eq (hmem (x, s)).1

end Canon

end
