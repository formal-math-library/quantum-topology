/-
A product neighbourhood made to agree with a given one over a compact core.
-/
import Canon.Lemmas.Jordan.Arc
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Matching product neighbourhoods

Let `s` be a second product structure, over a closed zone `Z`, of a neighbourhood of `A × 0` in
`A × ℝ`.  The space is squeezed along `s` away from the middle as far as a bump function `φ` says;
the gap is filled with the fibres of `s`.  The result is a homeomorphism of `A × ℝ` fixing
`A × 0` that follows `s` over the core.

Route: Connelly's sliding of collars, done on both sides at once.

## Main results

* `Topology.exists_homeomorph_conjugate`: a homeomorphism with support in an open set, carried
  along an embedding of a compact set.
* `Topology.exists_homeomorph_collar_match`.
-/

open Set

noncomputable section

namespace Topology

/-- A homeomorphism resting outside an open `U` is carried along an embedding `s` of a compact
`K ⊇ U` that is open on `U`, by the identity outside. -/
theorem exists_homeomorph_conjugate {Y M : Type*} [TopologicalSpace Y] [Nonempty Y]
    [TopologicalSpace M] [T2Space M] {s : Y → M} {U K : Set Y} (hK : IsCompact K) (hUK : U ⊆ K)
    (hs : ContinuousOn s K) (hi : InjOn s K) (hU : IsOpen (s '' U)) (m : Y ≃ₜ Y)
    (hm : ∀ y ∉ U, m y = y) :
    ∃ g : M ≃ₜ M, (∀ y ∈ K, g (s y) = s (m y)) ∧ ∀ x ∉ s '' U, g x = x := by
  classical
  have hm' : ∀ y ∉ U, m.symm y = y := fun y hy => m.symm_apply_eq.2 (hm y hy).symm
  have keep : ∀ m : Y ≃ₜ Y, (∀ y ∉ U, m y = y) → ∀ y ∈ K, m y ∈ K := fun m hm y hy => by
    by_contra h
    exact h ((m.injective (hm _ fun hu => h (hUK hu))).symm ▸ hy)
  let act : (Y → Y) → M → M := fun f x =>
    if x ∈ s '' K then s (f (Function.invFunOn s K x)) else x
  have hval : ∀ (m : Y ≃ₜ Y), ∀ y ∈ K, act m (s y) = s (m y) := fun m y hy => by
    simp only [act, if_pos (mem_image_of_mem s hy), hi.leftInvOn_invFunOn hy]
  have hout : ∀ (m : Y ≃ₜ Y), (∀ y ∉ U, m y = y) → ∀ x ∉ s '' U, act m x = x := by
    intro m hm x hx
    by_cases hxK : x ∈ s '' K
    · obtain ⟨y, hy, rfl⟩ := hxK
      rw [hval m y hy, hm y fun hu => hx (mem_image_of_mem s hu)]
    · simp only [act, if_neg hxK]
  have hcont : ∀ (m : Y ≃ₜ Y), (∀ y ∉ U, m y = y) → Continuous (act m) := by
    intro m hm
    have hcover : s '' K ∪ (s '' U)ᶜ = univ := eq_univ_of_forall fun x => by
      by_cases hx : x ∈ s '' U
      · exact Or.inl (image_mono hUK hx)
      · exact Or.inr hx
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun x hx => hout m hm x hx)
      (hK.image_of_continuousOn hs).isClosed hU.isClosed_compl
    have h1 : ContinuousOn (fun x => s (m (Function.invFunOn s K x))) (s '' K) :=
      hs.comp (m.continuous.comp_continuousOn (Jordan.continuousOn_invFunOn hK hs hi))
        fun x hx => keep m hm _ (Function.invFunOn_mem hx)
    exact h1.congr fun x hx => if_pos hx
  have hinv : ∀ (m : Y ≃ₜ Y), (∀ y ∉ U, m y = y) → ∀ x, act m.symm (act m x) = x := by
    intro m hm x
    by_cases hx : x ∈ s '' K
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [hval m y hy, hval m.symm _ (keep m hm y hy), m.symm_apply_apply]
    · simp only [act, if_neg hx]
  exact ⟨⟨⟨act m, act m.symm, hinv m hm, fun x => by simpa using hinv m.symm hm' x⟩, hcont m hm,
    hcont m.symm hm'⟩, hval m, hout m hm⟩

/-- The line, with `0` moved to `f` and everything from `-1` down and from `1` up at rest. -/
def moveZero (f : ℝ) (v : ℝ) : ℝ :=
  v + f * max 0 (1 - |v|)

/-- Moving `0` back is inverse to moving it. -/
theorem moveZero_inv {f v : ℝ} (hf : |f| < 1) :
    (fun w => if f ≤ w then w - f * max 0 ((1 - w) / (1 - f))
      else w - f * max 0 ((1 + w) / (1 + f))) (moveZero f v) = v := by
  obtain ⟨hf1, hf2⟩ := abs_lt.1 hf
  have h1 : 0 < 1 - f := by linarith
  have h2 : 0 < 1 + f := by linarith
  dsimp only [moveZero]
  rcases le_or_gt 1 |v| with hv | hv
  · rw [max_eq_left (show 1 - |v| ≤ 0 by linarith), mul_zero, add_zero]
    rcases le_abs.1 hv with hv | hv
    · rw [if_pos (by linarith), max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le),
        mul_zero, sub_zero]
    · rw [if_neg (by linarith), max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le),
        mul_zero, sub_zero]
  · rw [max_eq_right (show 0 ≤ 1 - |v| by linarith)]
    obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0, if_pos (by nlinarith)]
      have e : (1 - (v + f * (1 - v))) / (1 - f) = 1 - v := by field_simp; ring
      rw [e, max_eq_right (by linarith)]
      ring
    · rw [abs_of_neg hv0, if_neg (by nlinarith)]
      have e : (1 + (v + f * (1 - -v))) / (1 + f) = 1 + v := by field_simp; ring
      rw [e, max_eq_right (by linarith)]
      ring

/-- Moving `0` is increasing. -/
theorem strictMono_moveZero {f : ℝ} (hf : |f| < 1) : StrictMono (moveZero f) := by
  intro v w hvw
  simp only [moveZero]
  set g : ℝ → ℝ := fun v => max 0 (1 - |v|)
  have hg : |g w - g v| ≤ w - v := by
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; linarith) ?_)
    rw [show 1 - |w| - (1 - |v|) = |v| - |w| by ring]
    refine (abs_abs_sub_abs_le_abs_sub v w).trans ?_
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hvw)]
  have h1 : |f * (g w - g v)| < w - v := by
    rw [abs_mul]
    calc |f| * |g w - g v| ≤ |f| * (w - v) := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
      _ < 1 * (w - v) := mul_lt_mul_of_pos_right hf (sub_pos.2 hvw)
      _ = w - v := one_mul _
  have h2 := (abs_lt.1 h1).1
  simp only [g] at h2
  linarith [mul_sub f (max 0 (1 - |w|)) (max 0 (1 - |v|))]

/-- The ends of the interval rest, and `0` goes to the given height. -/
theorem moveZero_values (f : ℝ) :
    moveZero f 0 = f ∧ moveZero f 1 = 1 ∧ moveZero f (-1) = -1 := by
  simp [moveZero]

variable {A : Type*} [TopologicalSpace A]

/-- Moving `0` to a varying height is a homeomorphism of the product with the line. -/
theorem exists_homeomorph_moveZero (φ : A → ℝ) (hφ : Continuous φ) (h : ∀ p, |φ p| < 1) :
    ∃ m : A × ℝ ≃ₜ A × ℝ, ∀ x, m x = (x.1, moveZero (φ x.1) x.2) := by
  have h1 : ∀ p, 1 - φ p ≠ 0 := fun p => by linarith [(abs_lt.1 (h p)).2]
  have h2 : ∀ p, 1 + φ p ≠ 0 := fun p => by linarith [(abs_lt.1 (h p)).1]
  let inv : A × ℝ → A × ℝ := fun x => (x.1,
    if φ x.1 ≤ x.2 then x.2 - φ x.1 * max 0 ((1 - x.2) / (1 - φ x.1))
      else x.2 - φ x.1 * max 0 ((1 + x.2) / (1 + φ x.1)))
  have hl : ∀ x : A × ℝ, inv (x.1, moveZero (φ x.1) x.2) = x := fun x =>
    Prod.ext rfl (moveZero_inv (h x.1))
  have hmc : Continuous fun x : A × ℝ => (x.1, moveZero (φ x.1) x.2) := by
    simp only [moveZero]
    fun_prop
  have hr : ∀ x : A × ℝ, ((inv x).1, moveZero (φ (inv x).1) (inv x).2) = x := by
    intro x
    obtain ⟨v, hv⟩ : ∃ v, moveZero (φ x.1) v = x.2 := by
      refine mem_range.1 ((Continuous.surjective ?_ ?_ ?_) x.2)
      · unfold moveZero; fun_prop
      · refine Filter.tendsto_id.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with v hv
        simp [moveZero, max_eq_left (show 1 - |v| ≤ 0 by
          rw [abs_of_nonneg (by linarith)]; linarith)]
      · refine Filter.tendsto_id.congr' ?_
        filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with v hv
        simp [moveZero, max_eq_left (show 1 - |v| ≤ 0 by
          rw [abs_of_nonpos (by linarith)]; linarith)]
    have : inv x = (x.1, v) := by
      conv_lhs => rw [show x = (x.1, moveZero (φ x.1) v) from Prod.ext rfl hv.symm]
      exact hl (x.1, v)
    rw [this, hv]
  refine ⟨⟨⟨fun x => (x.1, moveZero (φ x.1) x.2), inv, hl, hr⟩, hmc, ?_⟩, fun x => rfl⟩
  refine continuous_fst.prodMk (Continuous.if_le ?_ ?_ (hφ.comp continuous_fst) continuous_snd ?_)
  · have : Continuous fun x : A × ℝ => (1 - x.2) / (1 - φ x.1) :=
      (continuous_const.sub continuous_snd).div (continuous_const.sub (hφ.comp continuous_fst))
        fun x => h1 x.1
    fun_prop
  · have : Continuous fun x : A × ℝ => (1 + x.2) / (1 + φ x.1) :=
      (continuous_const.add continuous_snd).div (continuous_const.add (hφ.comp continuous_fst))
        fun x => h2 x.1
    fun_prop
  · intro x hx
    rw [← hx, div_self (h1 x.1), div_self (h2 x.1)]

variable [CompactSpace A] [T2Space A]

/-- **Product neighbourhoods can be matched.**  A product structure `s` of a neighbourhood of
`A × 0` over a closed zone extends, over a closed core inside the zone, to a homeomorphism of
`A × ℝ` fixing `A × 0`. -/
theorem exists_homeomorph_collar_match [Nonempty A] {Z Z₀ : Set A} (hZ : IsClosed Z)
    (hZ₀ : IsClosed Z₀) (hsub : Z₀ ⊆ interior Z) {s : A × ℝ → A × ℝ}
    (hs : ContinuousOn s (Z ×ˢ Icc (-1) 1)) (hi : InjOn s (Z ×ˢ Icc (-1) 1))
    (hopen : IsOpen (s '' (interior Z ×ˢ Ioo (-1) 1))) (h0 : ∀ p ∈ Z, s (p, 0) = (p, 0))
    (hsign : ∀ x ∈ Z ×ˢ Icc (-1 : ℝ) 1,
      (0 < x.2 → 0 < (s x).2) ∧ (x.2 < 0 → (s x).2 < 0)) :
    ∃ K : A × ℝ ≃ₜ A × ℝ, (∀ p, K (p, 0) = (p, 0)) ∧
      ∀ p ∈ Z₀, ∀ r : ℝ, |r| ≤ 1 / 2 → K (p, r) = s (p, r) := by
  classical
  obtain ⟨φ₁, hφ₁0, hφ₁1, hφ₁⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := Z)).isClosed_compl hZ₀ (disjoint_compl_left.mono_right hsub)
  let φ : A → ℝ := fun p => φ₁ p / 2
  have hφc : Continuous φ := φ₁.continuous.div_const 2
  have hφ0 : ∀ p ∉ interior Z, φ p = 0 := fun p hp => by simp [φ, hφ₁0 hp]
  have hφ : ∀ p, 0 ≤ φ p ∧ φ p ≤ 1 / 2 := fun p =>
    ⟨div_nonneg (hφ₁ p).1 (by norm_num), by simp only [φ]; linarith [(hφ₁ p).2]⟩
  let U : Set (A × ℝ) := interior Z ×ˢ Ioo (-1) 1
  have hK : IsCompact (Z ×ˢ Icc (-1 : ℝ) 1) := hZ.isCompact.prod isCompact_Icc
  have hUK : U ⊆ Z ×ˢ Icc (-1 : ℝ) 1 := prod_mono interior_subset Ioo_subset_Icc_self
  -- the two squeezes along `s`
  have key : ∀ ψ : A → ℝ, Continuous ψ → (∀ p, |ψ p| < 1) → (∀ p ∉ interior Z, ψ p = 0) →
      ∃ G : A × ℝ ≃ₜ A × ℝ, (∀ p ∈ Z, ∀ v ∈ Icc (-1 : ℝ) 1,
        G (s (p, v)) = s (p, moveZero (ψ p) v)) ∧ ∀ x ∉ s '' U, G x = x := by
    intro ψ hψ hlt hout
    obtain ⟨m, hm⟩ := exists_homeomorph_moveZero ψ hψ hlt
    obtain ⟨G, hG, hGo⟩ := exists_homeomorph_conjugate (U := U) hK hUK hs hi hopen m
      fun x hx => by
        rw [hm]
        refine Prod.ext rfl ?_
        by_cases hp : x.1 ∈ interior Z
        · have : 1 ≤ |x.2| := le_of_not_gt fun h => hx ⟨hp, abs_lt.1 h⟩
          simp [moveZero, max_eq_left (show 1 - |x.2| ≤ 0 by linarith)]
        · simp [moveZero, hout _ hp]
    exact ⟨G, fun p hp v hv => by rw [hG (p, v) ⟨hp, hv⟩, hm], hGo⟩
  have hlt : ∀ p, |φ p| < 1 := fun p => by rw [abs_of_nonneg (hφ p).1]; linarith [(hφ p).2]
  obtain ⟨Gp, hGp, hGpo⟩ := key φ hφc hlt hφ0
  obtain ⟨Gm, hGm, hGmo⟩ := key (fun p => -φ p) hφc.neg (fun p => by rw [abs_neg]; exact hlt p)
    fun p hp => by simp [hφ0 p hp]
  have hbase : ∀ p, Gp (p, 0) = (if φ p = 0 then (p, 0) else s (p, φ p)) ∧
      Gm (p, 0) = (if φ p = 0 then (p, 0) else s (p, -φ p)) := by
    intro p
    by_cases hp : p ∈ Z
    · have e : ∀ f : ℝ, moveZero f 0 = f := fun f => by simp [moveZero]
      rw [← h0 p hp, hGp p hp 0 (by simp), hGm p hp 0 (by simp), e, e]
      split_ifs with h <;> simp [h]
    · have h : φ p = 0 := hφ0 p fun hh => hp (interior_subset hh)
      have hno : (p, (0 : ℝ)) ∉ s '' U := by
        rintro ⟨⟨p', v⟩, hx, he⟩
        obtain ⟨hs1, hs2⟩ := hsign _ (hUK hx)
        rw [he] at hs1 hs2
        rcases lt_trichotomy v 0 with hv | rfl | hv
        · exact lt_irrefl _ (hs2 hv)
        · rw [h0 p' (hUK hx).1] at he
          exact hp ((show p' = p from congrArg Prod.fst he) ▸ (hUK hx).1)
        · exact lt_irrefl _ (hs1 hv)
      simp [hGpo _ hno, hGmo _ hno, h]
  -- the matched structure
  let f : A × ℝ → A × ℝ := fun x =>
    if φ x.1 ≤ x.2 then Gp (x.1, x.2 - φ x.1)
    else if x.2 ≤ -φ x.1 then Gm (x.1, x.2 + φ x.1) else s x
  let R : Set (A × ℝ) := {x | |x.2| ≤ φ x.1}
  have hRmem : ∀ x ∈ R, φ x.1 ≠ 0 → x ∈ Z ×ˢ Icc (-1 : ℝ) 1 := fun x hx h =>
    ⟨interior_subset (by_contra fun hh => h (hφ0 _ hh)),
      abs_le.1 ((show |x.2| ≤ φ x.1 from hx).trans (by linarith [(hφ x.1).2]))⟩
  let fR : A × ℝ → A × ℝ := fun x => if φ x.1 = 0 then (x.1, 0) else s x
  have hup : ∀ x : A × ℝ, φ x.1 ≤ x.2 → f x = Gp (x.1, x.2 - φ x.1) := fun x hx => if_pos hx
  have hdn : ∀ x : A × ℝ, x.2 ≤ -φ x.1 → f x = Gm (x.1, x.2 + φ x.1) := by
    intro x hx
    by_cases h : φ x.1 ≤ x.2
    · have h0' : φ x.1 = 0 := by linarith [(hφ x.1).1]
      have hx0 : x.2 = 0 := by linarith [(hφ x.1).1]
      rw [hup x h, h0', hx0, sub_zero, add_zero, (hbase _).1, (hbase _).2, if_pos h0', if_pos h0']
    · simp only [f, if_neg h, if_pos hx]
  have hmid : ∀ x ∈ R, f x = fR x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := abs_le.1 (show |x.2| ≤ φ x.1 from hx)
    rcases hx2.eq_or_lt with e | h2
    · rw [hup x e.ge, e, sub_self, (hbase _).1]
      simp only [fR]
      conv_rhs => rw [show x = (x.1, φ x.1) from Prod.ext rfl e]
    rcases hx1.eq_or_lt with e | h1
    · rw [hdn x e.ge, ← e, neg_add_cancel, (hbase _).2]
      simp only [fR]
      conv_rhs => rw [show x = (x.1, -φ x.1) from Prod.ext rfl e.symm]
    · simp only [f, fR, if_neg h2.not_ge, if_neg h1.not_ge]
      rw [if_neg (fun h : φ x.1 = 0 => by linarith)]
  have hRc : IsCompact R := by
    refine (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      (isClosed_le continuous_snd.abs (hφc.comp continuous_fst)) fun x hx => ⟨mem_univ _, ?_⟩
    exact abs_le.1 ((show |x.2| ≤ φ x.1 from hx).trans (by linarith [(hφ x.1).2]))
  have hfR : ContinuousOn f R := by
    refine ContinuousOn.congr ?_ hmid
    have hcover : R ⊆ (R ∩ Z ×ˢ Icc (-1 : ℝ) 1) ∪ (R ∩ {x | φ x.1 = 0}) := fun x hx => by
      by_cases h : φ x.1 = 0
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, hRmem x hx h⟩
    refine ContinuousOn.mono ?_ hcover
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hRc.isClosed.inter hK.isClosed)
      (hRc.isClosed.inter (isClosed_eq (hφc.comp continuous_fst) continuous_const))
    · refine (hs.mono inter_subset_right).congr fun x hx => ?_
      simp only [fR]
      split_ifs with h
      · have : x.2 = 0 := abs_nonpos_iff.1 (h ▸ (show |x.2| ≤ φ x.1 from hx.1))
        rw [show x = (x.1, 0) from Prod.ext rfl this, h0 _ hx.2.1]
      · rfl
    · exact (continuous_fst.prodMk continuous_const).continuousOn.congr fun x hx => if_pos hx.2
  let Ep : A × ℝ ≃ₜ A × ℝ :=
    { toFun := fun x => (x.1, x.2 - φ x.1), invFun := fun x => (x.1, x.2 + φ x.1)
      left_inv := fun x => by simp, right_inv := fun x => by simp }
  let Em : A × ℝ ≃ₜ A × ℝ :=
    { toFun := fun x => (x.1, x.2 + φ x.1), invFun := fun x => (x.1, x.2 - φ x.1)
      left_inv := fun x => by simp, right_inv := fun x => by simp }
  have hup' : EqOn f (Ep.trans Gp) {x | φ x.1 ≤ x.2} := fun x hx => hup x hx
  have hdn' : EqOn f (Em.trans Gm) {x | x.2 ≤ -φ x.1} := fun x hx => hdn x hx
  have hcup : IsClosed {x : A × ℝ | φ x.1 ≤ x.2} :=
    isClosed_le (hφc.comp continuous_fst) continuous_snd
  have hcdn : IsClosed {x : A × ℝ | x.2 ≤ -φ x.1} :=
    isClosed_le continuous_snd (hφc.comp continuous_fst).neg
  have huniv : ∀ x : A × ℝ, φ x.1 ≤ x.2 ∨ x.2 ≤ -φ x.1 ∨ x ∈ R := fun x => by
    by_cases h : x ∈ R
    · exact Or.inr (Or.inr h)
    · rcases lt_abs.1 (not_le.1 (show ¬|x.2| ≤ φ x.1 from h)) with h | h
      · exact Or.inl h.le
      · exact Or.inr (Or.inl (by linarith))
  have hfc : Continuous f := by
    rw [← continuousOn_univ]
    refine ContinuousOn.mono ?_ (fun x _ => huniv x :
      univ ⊆ {x | φ x.1 ≤ x.2} ∪ ({x | x.2 ≤ -φ x.1} ∪ R))
    exact ContinuousOn.union_of_isClosed ((Ep.trans Gp).continuous.continuousOn.congr hup')
      (ContinuousOn.union_of_isClosed ((Em.trans Gm).continuous.continuousOn.congr hdn') hfR hcdn
        hRc.isClosed) hcup (hcdn.union hRc.isClosed)
  have hclosed : IsClosedMap f := by
    intro S hS
    have e : f '' S = (Ep.trans Gp) '' (S ∩ {x | φ x.1 ≤ x.2}) ∪
        ((Em.trans Gm) '' (S ∩ {x | x.2 ≤ -φ x.1}) ∪ f '' (S ∩ R)) := by
      rw [← (hup'.mono inter_subset_right).image_eq, ← (hdn'.mono inter_subset_right).image_eq,
        ← image_union, ← image_union]
      refine congrArg _ (Subset.antisymm (fun x hx => ?_) ?_)
      · rcases huniv x with h | h | h
        exacts [Or.inl ⟨hx, h⟩, Or.inr (Or.inl ⟨hx, h⟩), Or.inr (Or.inr ⟨hx, h⟩)]
      · rintro x (h | h | h) <;> exact h.1
    rw [e]
    exact ((Ep.trans Gp).isClosedMap _ (hS.inter hcup)).union
      (((Em.trans Gm).isClosedMap _ (hS.inter hcdn)).union
        ((hRc.inter_left hS).image hfc).isClosed)
  -- the band between the squeezed sides, and what lies above and below it
  let Band : A × ℝ → Prop := fun w =>
    w.2 = 0 ∨ ∃ x ∈ Z ×ˢ Icc (-1 : ℝ) 1, s x = w ∧ |x.2| ≤ φ x.1
  have hiff : ∀ x ∈ Z ×ˢ Icc (-1 : ℝ) 1, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      (0 < ε * (s x).2 ↔ 0 < ε * x.2) := by
    intro x hx ε hε
    obtain ⟨hs1, hs2⟩ := hsign x hx
    have hzero : x.2 = 0 → (s x).2 = 0 := fun h => by
      rw [show x = (x.1, 0) from Prod.ext rfl h, h0 _ hx.1]
    rcases lt_trichotomy x.2 0 with h | h | h
    · have := hs2 h
      rcases hε with rfl | rfl <;> constructor <;> intro <;> linarith
    · rw [hzero h, h]
    · have := hs1 h
      rcases hε with rfl | rfl <;> constructor <;> intro <;> linarith
  have hshift : ∀ (ε : ℝ) (G : A × ℝ ≃ₜ A × ℝ), (ε = 1 ∨ ε = -1) →
      (∀ p ∈ Z, ∀ v ∈ Icc (-1 : ℝ) 1, G (s (p, v)) = s (p, moveZero (ε * φ p) v)) →
      (∀ x ∉ s '' U, G x = x) → ∀ w, (0 < ε * (G w).2 ∧ ¬Band (G w)) ↔ 0 < ε * w.2 := by
    intro ε G hε hG hGo w
    have hne : ∀ y : A × ℝ, 0 < ε * y.2 → y.2 ≠ 0 := fun y hy h => by simp [h] at hy
    by_cases hw : w ∈ s '' (Z ×ˢ Icc (-1 : ℝ) 1)
    · obtain ⟨⟨p, v⟩, ⟨hp, hv⟩, rfl⟩ := hw
      have hlt' : |ε * φ p| < 1 := by rcases hε with rfl | rfl <;> simpa using hlt p
      have hm := strictMono_moveZero hlt'
      obtain ⟨m0, m1, m2⟩ := moveZero_values (ε * φ p)
      have hmv : moveZero (ε * φ p) v ∈ Icc (-1 : ℝ) 1 :=
        ⟨m2.ge.trans (hm.monotone hv.1), (hm.monotone hv.2).trans m1.le⟩
      have hpm : (p, moveZero (ε * φ p) v) ∈ Z ×ˢ Icc (-1 : ℝ) 1 := mem_prod.2 ⟨hp, hmv⟩
      rw [hG p hp v hv, hiff _ hpm ε hε, hiff (p, v) ⟨hp, hv⟩ ε hε]
      dsimp only
      have hlift : 0 < ε * v ↔ φ p < ε * moveZero (ε * φ p) v := by
        rcases hε with rfl | rfl
        · simp only [one_mul] at m0 hm ⊢
          exact ⟨fun h => m0.symm.trans_lt (hm h), fun h => hm.lt_iff_lt.1 (m0.trans_lt h)⟩
        · simp only [neg_mul, one_mul, neg_pos] at m0 hm ⊢
          constructor
          · intro h
            linarith [hm h]
          · intro h
            exact hm.lt_iff_lt.1 (by linarith)
      constructor
      · rintro ⟨h1, h2⟩
        refine hlift.2 (not_le.1 fun h => h2 (Or.inr ⟨_, hpm, rfl, ?_⟩))
        dsimp only
        refine le_trans (le_of_eq ?_) h
        rcases hε with rfl | rfl
        · simp only [one_mul] at h1 ⊢
          exact abs_of_pos h1
        · simp only [neg_mul, one_mul] at h1 ⊢
          exact abs_of_neg (neg_pos.1 h1)
      · intro h
        have h1 := hlift.1 h
        refine ⟨lt_of_le_of_lt (hφ p).1 h1, ?_⟩
        rintro (h2 | ⟨x, hx, hxe, hxb⟩)
        · exact hne _ ((hiff _ hpm ε hε).2 (lt_of_le_of_lt (hφ p).1 h1)) h2
        · obtain rfl := hi hx hpm hxe
          dsimp only at hxb
          have : ε * moveZero (ε * φ p) v ≤ |moveZero (ε * φ p) v| := by
            rcases hε with rfl | rfl
            · rw [one_mul]; exact le_abs_self _
            · rw [neg_one_mul]; exact neg_le_abs _
          linarith
    · have hw' : w ∉ s '' U := fun h => hw (image_mono hUK h)
      rw [hGo w hw']
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rintro (h2 | ⟨x, hx, hxe, -⟩)
      · exact hne w h h2
      · exact hw ⟨x, hx, hxe⟩
  have hUp := hshift 1 Gp (Or.inl rfl) (by simpa using hGp) hGpo
  have hDn := hshift (-1) Gm (Or.inr rfl) (by simpa using hGm) hGmo
  simp only [one_mul, neg_one_mul, neg_pos] at hUp hDn
  have hBandR : ∀ x ∈ R, Band (f x) := by
    intro x hx
    rw [hmid x hx]
    simp only [fR]
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hRmem x hx h, rfl, hx⟩
  have hRinj : InjOn f R := by
    have hkey : ∀ x ∈ R, ∀ y ∈ R, φ x.1 = 0 → φ y.1 ≠ 0 → fR x ≠ fR y := by
      intro x hx y hy hx0 hy0 he
      simp only [fR, if_pos hx0, if_neg hy0] at he
      obtain ⟨hyZ, hyI⟩ := hRmem y hy hy0
      have hy2 : y.2 = 0 := by
        obtain ⟨hs1, hs2⟩ := hsign y ⟨hyZ, hyI⟩
        rw [← he] at hs1 hs2
        rcases lt_trichotomy y.2 0 with h | h | h
        exacts [absurd (hs2 h) (lt_irrefl _), h, absurd (hs1 h) (lt_irrefl _)]
      rw [show y = (y.1, 0) from Prod.ext rfl hy2, h0 _ hyZ] at he
      exact hy0 ((congrArg (fun z : A × ℝ => φ z.1) he).symm.trans hx0)
    intro x hx y hy he
    rw [hmid x hx, hmid y hy] at he
    by_cases h : φ x.1 = 0 <;> by_cases h' : φ y.1 = 0
    · simp only [fR, if_pos h, if_pos h'] at he
      refine Prod.ext (congrArg (fun z : A × ℝ => z.1) he :) ?_
      rw [(abs_nonpos_iff (a := x.2)).1 (h ▸ (show |x.2| ≤ φ x.1 from hx)),
        (abs_nonpos_iff (a := y.2)).1 (h' ▸ (show |y.2| ≤ φ y.1 from hy))]
    · exact absurd he (hkey x hx y hy h h')
    · exact absurd he.symm (hkey y hy x hx h' h)
    · simp only [fR, if_neg h, if_neg h'] at he
      exact hi (hRmem x hx h) (hRmem y hy h') he
  have hU : ∀ x : A × ℝ, φ x.1 < x.2 → 0 < (f x).2 ∧ ¬Band (f x) := fun x hx => by
    rw [hup x hx.le]
    exact (hUp _).2 (by dsimp only; linarith)
  have hD : ∀ x : A × ℝ, x.2 < -φ x.1 → (f x).2 < 0 ∧ ¬Band (f x) := fun x hx => by
    rw [hdn x hx.le]
    exact (hDn _).2 (by dsimp only; linarith)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y he
      have hcase : ∀ x : A × ℝ, φ x.1 < x.2 ∨ x.2 < -φ x.1 ∨ x ∈ R := fun x => by
        by_cases h : x ∈ R
        · exact Or.inr (Or.inr h)
        · rcases lt_abs.1 (not_le.1 (show ¬|x.2| ≤ φ x.1 from h)) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by linarith))
      rcases hcase x with hx | hx | hx <;> rcases hcase y with hy | hy | hy
      · rw [hup x hx.le, hup y hy.le] at he
        exact Ep.injective (Gp.injective he)
      · linarith [(hU x hx).1, (hD y hy).1, congrArg Prod.snd he]
      · exact absurd (he ▸ hBandR y hy) (hU x hx).2
      · linarith [(hD x hx).1, (hU y hy).1, congrArg Prod.snd he]
      · rw [hdn x hx.le, hdn y hy.le] at he
        exact Em.injective (Gm.injective he)
      · exact absurd (he ▸ hBandR y hy) (hD x hx).2
      · exact absurd (he.symm ▸ hBandR x hx) (hU y hy).2
      · exact absurd (he.symm ▸ hBandR x hx) (hD y hy).2
      · exact hRinj hx hy he
    · intro w
      by_cases hB : Band w
      · by_cases hw : ∃ x ∈ Z ×ˢ Icc (-1 : ℝ) 1, s x = w ∧ |x.2| ≤ φ x.1
        · obtain ⟨x, hx, rfl, hxb⟩ := hw
          refine ⟨x, ?_⟩
          rw [hmid x hxb]
          simp only [fR]
          split_ifs with h
          · rw [show x = (x.1, 0) from Prod.ext rfl (abs_nonpos_iff.1 (h ▸ hxb)), h0 _ hx.1]
          · rfl
        · have hw2 : w.2 = 0 := hB.resolve_right hw
          refine ⟨w, ?_⟩
          rw [hmid w (show |w.2| ≤ φ w.1 by rw [hw2, abs_zero]; exact (hφ _).1)]
          simp only [fR]
          split_ifs with h
          · exact Prod.ext rfl hw2.symm
          · rw [show w = (w.1, 0) from Prod.ext rfl hw2,
              h0 _ (interior_subset (by_contra fun hh => h (hφ0 _ hh)))]
      · rcases lt_trichotomy w.2 0 with h | h | h
        · obtain ⟨q, rfl⟩ := Gm.surjective w
          refine ⟨(q.1, q.2 - φ q.1), ?_⟩
          have hq := (hDn q).1 ⟨h, hB⟩
          rw [hdn _ (by dsimp only; linarith)]
          simp
        · exact absurd (Or.inl h) hB
        · obtain ⟨q, rfl⟩ := Gp.surjective w
          refine ⟨(q.1, q.2 + φ q.1), ?_⟩
          have hq := (hUp q).1 ⟨h, hB⟩
          rw [hup _ (by dsimp only; linarith)]
          simp
  refine ⟨(isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hfc, hclosed, hbij⟩).homeomorph f,
    fun p => ?_, fun p hp r hr => ?_⟩
  · show f (p, 0) = (p, 0)
    rw [hmid (p, 0) (show |(0 : ℝ)| ≤ φ p by simpa using (hφ p).1)]
    simp only [fR]
    split_ifs with h
    · rfl
    · exact h0 p (interior_subset (by_contra fun hh => h (hφ0 p hh)))
  · show f (p, r) = s (p, r)
    have hφp : φ p = 1 / 2 := by simp [φ, hφ₁1 hp]
    rw [hmid (p, r) (show |r| ≤ φ p by rwa [hφp])]
    simp only [fR]
    rw [if_neg (by rw [hφp]; norm_num)]

end Topology

end
