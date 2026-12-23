/-
Bigons and quadrilaterals of leaf segments on a simply connected flat surface with cone points.
-/
import Canon.Lemmas.Surface.FlatCover.Descent
import Canon.Lemmas.Surface.FlatCover.LoopChamber
import Canon.Lemmas.Surface.FlatCover.Rectangle

/-!
# No bigons, and quadrilaterals are rectangles

On a simply connected flat surface without saddle connections and closed leaves a horizontal and
a vertical segment meet at most once, and a quadrilateral of two horizontal and two vertical
segments bounds an embedded natural rectangle.  In both cases the horizontal runs across the
chamber inside the figure are followed: they would pair the points of the only side of a bigon
without crossing, and they cross a quadrilateral by one translation.

* `Surface.FlatCover.meet_unique`.
* `Surface.FlatCover.exists_rectangle`.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] [T2Space X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {g g' m m' : ℝ → X}

/-- A horizontal segment leaves a vertical one at once. -/
theorem IsHSeg.eventually_notMem_image {s : Set ℝ} (hg : D.IsHSeg g s) {x : ℝ} (hx : x ∈ s)
    {y₀ y₁ : ℝ} (hm : D.IsVSeg m (Icc y₀ y₁)) :
    ∀ᶠ u in 𝓝[s] x, u ≠ x → g u ∉ m '' Icc y₀ y₁ := by
  obtain ⟨e, he, σ, c, hsx, hev⟩ := isHSeg_iff.1 hg x hx
  have hgx : Tendsto g (𝓝[s] x) (𝓝 (g x)) := hg.continuousOn x hx
  have key : ∀ v ∈ Icc y₀ y₁, ∀ᶠ z : ℝ × ℝ in 𝓝[s] x ×ˢ 𝓝[Icc y₀ y₁] v,
      g z.1 = m z.2 → z.1 = x := by
    intro v hv
    by_cases hgm : g x = m v
    · obtain ⟨τ, d, hev'⟩ := D.exists_reading hm (mem_image_of_mem _ hv) he
        (show m ((v : ℂ) * I).im ∈ e.source by simpa [← hgm] using hsx)
      rw [nhdsWithin_imaginary, eventually_map] at hev'
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at hev'
      filter_upwards [hev.prod_inl _, hev'.prod_inr _] with z h1' h2' h
      obtain ⟨-, h1⟩ := h1'
      obtain ⟨-, h2⟩ := h2'
      have h0 : ((σ : ℤ) : ℂ) * x + c = ((τ : ℤ) : ℂ) * (v * I) + d := by
        rw [← (hev.self_of_nhdsWithin hx).2, ← (hev'.self_of_nhdsWithin hv).2, hgm]
      rw [h, h2] at h1
      have e1 : ((σ : ℤ) : ℂ) * (z.1 - x) = ((τ : ℤ) : ℂ) * ((z.2 - v) * I) := by
        linear_combination -h1 - h0
      have := congrArg re e1
      simp only [mul_re, intCast_re, intCast_im, sub_re, ofReal_re, sub_im, ofReal_im, I_re, I_im,
        mul_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by exact_mod_cast σ.ne_zero))
    · obtain ⟨U, V, hU, hV, hxU, hvV, hd⟩ := t2_separation hgm
      filter_upwards [(hgx.eventually (hU.mem_nhds hxU)).prod_inl _,
        ((hm.continuousOn v hv).eventually (hV.mem_nhds hvV)).prod_inr _] with z h1 h2 h
      exact absurd (h ▸ h2) (disjoint_left.1 hd h1)
  have hall := isCompact_Icc.induction_on (s := Icc y₀ y₁)
    (p := fun K => ∀ᶠ u in 𝓝[s] x, ∀ v ∈ K, g u = m v → u = x)
    (Eventually.of_forall fun _ _ h => h.elim)
    (fun K L hKL hL => hL.mono fun u hu v hv => hu v (hKL hv))
    (fun K L hK hL => (hK.and hL).mono fun u hu v hv => hv.elim (hu.1 v) (hu.2 v))
    fun v hv => by
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (key v hv)
      exact ⟨B, hB, mem_of_superset hA fun u hu v' hv' =>
        hAB (show (u, v') ∈ A ×ˢ B from ⟨hu, hv'⟩)⟩
  filter_upwards [hall] with u hu hne
  rintro ⟨v, hv, e⟩
  exact hne (hu v hv e.symm)

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **No bigons.** A horizontal and a vertical segment meet at most once. -/
theorem meet_unique (P : D.IsIrreducible) {s t : Set ℝ} (hs : s.OrdConnected)
    (ht : t.OrdConnected) (hg : D.IsHSeg g s) (hm : D.IsVSeg m t) {a a' b b' : ℝ} (ha : a ∈ s)
    (ha' : a' ∈ s) (hb : b ∈ t) (hb' : b' ∈ t) (h : g a = m b) (h' : g a' = m b') :
    a = a' ∧ b = b' := by
  suffices key : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ t, ∀ b' ∈ t, a < a' → g a = m b → g a' = m b' → False by
    rcases lt_trichotomy a a' with hlt | rfl | hlt
    · exact (key a ha a' ha' b hb b' hb' hlt h h').elim
    · exact ⟨rfl, hm.injOn P.noInvariantLeaf_rotate ht hb hb' (h.symm.trans h')⟩
    · exact (key a' ha' a ha b' hb' b hb hlt h' h).elim
  intro a ha a' ha' b hb b' hb' hlt h h'
  have hsub : Icc a a' ⊆ s := hs.out ha ha'
  set y₀ := min b b'
  set y₁ := max b b'
  have htsub : Icc y₀ y₁ ⊆ t := by
    rcases le_total b b' with hle | hle
    · simpa [y₀, y₁, hle] using ht.out hb hb'
    · simpa [y₀, y₁, hle] using ht.out hb' hb
  have hgi := hg.injOn P.noInvariantLeaf hs
  have hmi := hm.injOn P.noInvariantLeaf_rotate ht
  -- the first meeting after `a`
  obtain ⟨η, hη, hη'⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (nhdsWithin_Icc_eq_nhdsGE hlt ▸
      (hg.mono hsub).eventually_notMem_image (left_mem_Icc.2 hlt.le) (hm.mono htsub))
  set η' := min η a'
  have hη'a : a < η' := lt_min hη hlt
  set S := Icc η' a' ∩ g ⁻¹' (m '' Icc y₀ y₁)
  have hS : IsClosed S := ((hg.mono hsub).continuousOn.mono
    (Icc_subset_Icc_left hη'a.le)).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn (hm.mono htsub).continuousOn).isClosed
  have hne : S.Nonempty :=
    ⟨a', ⟨min_le_right _ _, le_rfl⟩, b', ⟨min_le_right _ _, le_max_right _ _⟩, h'.symm⟩
  have hbdd : BddBelow S := ⟨η', fun v hv => hv.1.1⟩
  obtain ⟨⟨hx1, hx2⟩, y, hy, hxy⟩ := hS.csInf_mem hne hbdd
  set x := sInf S
  have hax : a < x := hη'a.trans_le hx1
  have hbetween : ∀ u ∈ Ioo a x, g u ∉ m '' Icc y₀ y₁ := fun u hu hmem => by
    rcases lt_or_ge u η' with hlt' | hge
    · exact hη' ⟨hu.1.le, hlt'.trans_le (min_le_left _ _)⟩ hu.1.ne' hmem
    · exact (csInf_le hbdd ⟨⟨hge, hu.2.le.trans hx2⟩, hmem⟩).not_gt hu.2
  have hby : b ≠ y := fun e => hax.ne (hgi ha (hsub ⟨hax.le, hx2⟩) (by rw [h, e, hxy]))
  -- the simple bigon
  obtain ⟨v, n, hn, hv0, hvn, hv⟩ : ∃ (v : ℝ → ℝ) (n : ℝ), 0 < n ∧ v 0 = b ∧ v n = y ∧
      (∀ u ∈ Icc 0 n, v u ∈ Icc y₀ y₁) ∧ D.IsVSeg (fun u => m (v u)) (Icc 0 n) ∧
      InjOn v (Icc 0 n) := by
    have hbI : b ∈ Icc y₀ y₁ := ⟨min_le_left _ _, le_max_left _ _⟩
    rcases lt_or_gt_of_ne hby with hlt' | hgt
    · refine ⟨fun u => u + b, y - b, by linarith, by simp, by simp, fun u hu => ?_, ?_,
        fun u _ u' _ e => add_right_cancel e⟩
      · exact ⟨by linarith [hu.1, hbI.1], by linarith [hu.2, hy.2]⟩
      · exact (hm.mono htsub).comp_add_const b fun u hu =>
          ⟨by linarith [hu.1, hbI.1], by linarith [hu.2, hy.2]⟩
    · refine ⟨fun u => b - u, b - y, by linarith, by simp, by simp, fun u hu => ?_, ?_,
        fun u _ u' _ e => sub_right_injective e⟩
      · exact ⟨by linarith [hu.2, hy.1], by linarith [hu.1, hbI.2]⟩
      · exact (hm.mono htsub).comp_const_sub b fun u hu =>
          ⟨by linarith [hu.2, hy.1], by linarith [hu.1, hbI.2]⟩
  obtain ⟨hvI, hvm, hvi⟩ := hv
  have hsub' : MapsTo (· + a) (Icc 0 (x - a)) s := fun u hu =>
    hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨C, i, hone, hcorn⟩ := exists_chamber_bigon (sub_pos.2 hax) hn
    (hg.comp_add_const a hsub') hvm
    (fun u hu u' hu' e => add_right_cancel (hgi (hsub' hu) (hsub' hu') e))
    (fun u hu u' hu' e => hvi hu hu' (hmi (htsub (hvI u hu)) (htsub (hvI u' hu')) e))
    (by simp [hv0, h]) (by simp [hvn, hxy]) fun u hu w hw e => by
      rcases hu.1.eq_or_lt with rfl | h0
      · refine Or.inl ⟨rfl, hvi hw ⟨le_rfl, hn.le⟩ (hmi (htsub (hvI w hw)) (htsub (hvI 0 ⟨le_rfl,
          hn.le⟩)) ?_)⟩
        rw [← e, hv0, zero_add, h]
      rcases hu.2.eq_or_lt with rfl | h1
      · refine Or.inr ⟨rfl, hvi hw ⟨hn.le, le_rfl⟩ (hmi (htsub (hvI w hw)) (htsub (hvI n ⟨hn.le,
          le_rfl⟩)) ?_)⟩
        rw [← e, hvn, sub_add_cancel, hxy]
      · exact absurd (e ▸ mem_image_of_mem m (hvI w hw))
          (hbetween (u + a) ⟨by linarith, by linarith⟩)
  exact C.false_of_single_side P.noSaddle P.noInvariantLeaf hone hcorn

/-- Two horizontal segments starting at different points of a vertical segment are disjoint. -/
theorem disjoint_image_of_cross (P : D.IsIrreducible) {n n' : ℝ} (hn : 0 ≤ n) (hn' : 0 ≤ n')
    (hg : D.IsHSeg g (Icc 0 n)) (hg' : D.IsHSeg g' (Icc 0 n')) {t : Set ℝ}
    (ht : t.OrdConnected) (hm : D.IsVSeg m t) {y y' : ℝ} (hy : y ∈ t) (hy' : y' ∈ t) (hne : y ≠ y')
    (h : g 0 = m y) (h' : g' 0 = m y') : Disjoint (g '' Icc 0 n) (g' '' Icc 0 n') := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
  rcases hx.1.eq_or_lt with rfl | hx0
  · exact hne (meet_unique P ordConnected_Icc ht hg' hm hx' ⟨le_rfl, hn'⟩ hy hy'
      (e.trans h) h').2
  rcases hx'.1.eq_or_lt with rfl | hx0'
  · exact hne (meet_unique P ordConnected_Icc ht hg hm ⟨le_rfl, hn⟩ hx hy hy' h
      (e.symm.trans h')).2
  rcases (hg.comp_const_sub x (s' := Icc 0 x) fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1, hx.2]⟩).eqOn_or_glue
    (hg'.comp_const_sub x' (s' := Icc 0 x') fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1, hx'.2]⟩) hx0 hx0' (by simp [e]) with heq | hgl
  · rcases le_total x x' with hle | hle
    · have e1 := heq ⟨hx.1, by simp [hle]⟩
      simp only [sub_self] at e1
      exact hne (meet_unique P ordConnected_Icc ht hg' hm
        (a := x' - x) ⟨by linarith, by linarith [hx'.2, hx.1]⟩ ⟨le_rfl, hn'⟩ hy hy'
        (e1.symm.trans h) h').2
    · have e1 := heq ⟨hx'.1, by simp [hle]⟩
      simp only [sub_self] at e1
      exact hne (meet_unique P ordConnected_Icc ht hg hm ⟨le_rfl, hn⟩
        (a' := x - x') ⟨by linarith, by linarith [hx.2, hx'.1]⟩ hy hy' h (e1.trans h')).2
  · exact hne (meet_unique P ordConnected_Icc ht hgl hm (a := -x) (a' := x')
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hy hy'
      (by simp [not_le.2 hx0, h]) (by simp [hx0'.le, h'])).2

/-- **Quadrilaterals are rectangles.** -/
theorem exists_rectangle (P : D.IsIrreducible) {a a' b b' : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : 0 < a') (hb' : 0 < b') (hg : D.IsHSeg g (Icc 0 a)) (hm' : D.IsVSeg m' (Icc 0 b'))
    (hm : D.IsVSeg m (Icc 0 b)) (hg' : D.IsHSeg g' (Icc 0 a')) (e₀ : g 0 = m 0)
    (e₁ : g a = m' 0) (e₂ : m b = g' 0) (e₃ : g' a' = m' b') :
    a' = a ∧ b' = b ∧ ∃ c f, (c = b ∨ c = -b) ∧
      IsNatural D.charts f {z | z.re ∈ uIcc 0 a ∧ z.im ∈ uIcc 0 c} ∧
      InjOn f {z | z.re ∈ uIcc 0 a ∧ z.im ∈ uIcc 0 c} ∧
      (∀ x ∈ Icc 0 a, f x = g x ∧ f (x + c * I) = g' x) ∧
      ∀ y ∈ Icc 0 b, f (y * (c / b) * I) = m y ∧ f (a + y * (c / b) * I) = m' y := by
  have oc : ∀ n : ℝ, (Icc 0 n).OrdConnected := fun n => ordConnected_Icc
  have hgi := hg.injOn P.noInvariantLeaf (oc a)
  have hgi' := hg'.injOn P.noInvariantLeaf (oc a')
  have hmi := hm.injOn P.noInvariantLeaf_rotate (oc b)
  have hmi' := hm'.injOn P.noInvariantLeaf_rotate (oc b')
  have l0 : ∀ {n : ℝ}, 0 < n → (0 : ℝ) ∈ Icc 0 n := fun h => ⟨le_rfl, h.le⟩
  have r0 : ∀ {n : ℝ}, 0 < n → n ∈ Icc 0 n := fun h => ⟨h.le, le_rfl⟩
  have hgm : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, g x = m y → x = 0 ∧ y = 0 := fun x hx y hy e =>
    meet_unique P (oc a) (oc b) hg hm hx (l0 ha) hy (l0 hb) e e₀
  have hgm' : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b', g x = m' y → x = a ∧ y = 0 := fun x hx y hy e =>
    meet_unique P (oc a) (oc b') hg hm' hx (r0 ha) hy (l0 hb') e e₁
  have hg'm : ∀ x ∈ Icc 0 a', ∀ y ∈ Icc 0 b, g' x = m y → x = 0 ∧ y = b := fun x hx y hy e =>
    meet_unique P (oc a') (oc b) hg' hm hx (l0 ha') hy (r0 hb) e e₂.symm
  have hg'm' : ∀ x ∈ Icc 0 a', ∀ y ∈ Icc 0 b', g' x = m' y → x = a' ∧ y = b' := fun x hx y hy e =>
    meet_unique P (oc a') (oc b') hg' hm' hx (r0 ha') hy (r0 hb') e e₃
  have hgg := disjoint_image_of_cross P ha.le ha'.le hg hg' (oc b) hm (l0 hb) (r0 hb) hb.ne e₀
    e₂.symm
  have hmm : Disjoint (m '' Icc 0 b) (m' '' Icc 0 b') := by
    have hflip : ∀ {μ : ℝ → X} {n : ℝ}, D.IsVSeg μ (Icc 0 n) →
        D.rotate.IsHSeg (fun u => μ (n - u)) (Icc 0 n) := fun {μ n} h =>
      isHSeg_rotate.2 (by
        simpa [add_comm] using h.comp_add_const n (s' := -Icc 0 n) fun u hu => by
          simp at hu ⊢
          constructor <;> linarith [hu.1, hu.2])
    have himg : ∀ (μ : ℝ → X) (n : ℝ), (fun u => μ (n - u)) '' Icc 0 n = μ '' Icc 0 n :=
      fun μ n => by
        rw [← image_image μ (n - ·)]
        simp
    have := disjoint_image_of_cross P.rotate hb.le hb'.le (hflip hm) (hflip hm') (oc a')
      (isVSeg_rotate.2 hg') (l0 ha') (r0 ha') ha'.ne (by simp [e₂]) (by simp [e₃])
    rwa [himg, himg] at this
  obtain ⟨C, i, j, hij, htwo, hli, hlj, hor, hcorn, hout, hoff⟩ :=
    exists_chamber_quadrilateral ha ha' hb hb' hg hg' hm hm' hgi hgi' hmi hmi' e₀ e₁ e₂ e₃ hgg
      hmm hgm hgm' hg'm hg'm'
  have hside : ∀ l, D.IsVSeg (fun y : ℝ => C.side l (y * I)) (Icc 0 (C.len l)) := fun l => by
    simpa using isVSeg_comp (C.side_natural l) 1 0 (s := Icc 0 (C.len l)) fun y hy => by
      simpa using C.mul_I_mem_strip hy
  -- no run meets its side again
  have hne : ∀ (l : C.ι) t T t', ¬C.Exits l t T l t' := fun l t T t' H => by
    obtain ⟨ht, ht', r, hr, e⟩ := H
    exact hr.1.ne (meet_unique P (oc T) (oc _) hr.2.1 (hside l) (l0 hr.1) (r0 hr.1)
      (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') hr.apply_zero e).1
  -- the horizontal sides with the ends they join
  obtain ⟨p, p', n, n', hn, hn', hp, hp', hp0, hpn, hp'0, hp'n, hpi, hpi', hpp, hsub, hcase⟩ :
      ∃ (p p' : ℝ → X) (n n' : ℝ), 0 < n ∧ 0 < n' ∧ D.IsHSeg p (Icc 0 n) ∧
        D.IsHSeg p' (Icc 0 n') ∧ p 0 = C.side i 0 ∧ p n = C.side j (b' * I) ∧
        p' 0 = C.side i (b * I) ∧ p' n' = C.side j 0 ∧ InjOn p (Icc 0 n) ∧
        InjOn p' (Icc 0 n') ∧ Disjoint (p '' Icc 0 n) (p' '' Icc 0 n') ∧
        p '' Icc 0 n ∪ p' '' Icc 0 n' = g '' Icc 0 a ∪ g' '' Icc 0 a' ∧
        ((p = g ∧ n = a ∧ p' = g' ∧ n' = a' ∧ (∀ y ∈ Icc 0 b, C.side i (y * I) = m y) ∧
            ∀ y ∈ Icc 0 b', C.side j (y * I) = m' (b' - y)) ∨
          (p = g' ∧ n = a' ∧ p' = g ∧ n' = a ∧ (∀ y ∈ Icc 0 b, C.side i (y * I) = m (b - y)) ∧
            ∀ y ∈ Icc 0 b', C.side j (y * I) = m' y)) := by
    rcases hor with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · refine ⟨g, g', a, a', ha, ha', hg, hg', ?_, ?_, ?_, ?_, hgi, hgi', hgg, rfl,
        Or.inl ⟨rfl, rfl, rfl, rfl, hi, hj⟩⟩
      · rw [e₀, ← hi 0 (l0 hb)]; simp
      · rw [e₁, hj b' (r0 hb'), sub_self]
      · rw [hi b (r0 hb), e₂]
      · rw [e₃, show C.side j 0 = C.side j (((0 : ℝ) : ℂ) * I) by simp, hj 0 (l0 hb'), sub_zero]
    · refine ⟨g', g, a', a, ha', ha, hg', hg, ?_, ?_, ?_, ?_, hgi', hgi, hgg.symm, union_comm _ _,
        Or.inr ⟨rfl, rfl, rfl, rfl, hi, hj⟩⟩
      · rw [← e₂, show C.side i 0 = C.side i (((0 : ℝ) : ℂ) * I) by simp, hi 0 (l0 hb), sub_zero]
      · rw [e₃, hj b' (r0 hb')]
      · rw [hi b (r0 hb), sub_self, e₀]
      · rw [e₁, ← hj 0 (l0 hb')]; simp
  -- no run ends in a corner
  have hcorn' : ∀ (l : C.ι) y T h, y ∈ Ioo 0 (C.len l) → C.IsRun l y T h → h T ∉ C.corners := by
    intro l y T h hy hr hc
    obtain ⟨k, hk⟩ := hcorn _ hc
    have hy' := Ioo_subset_Icc_self hy
    rcases eq_or_ne k l with rfl | hkl
    · obtain ⟨e, he, hce⟩ : ∃ e ∈ Icc 0 (C.len k), h T = C.side k (e * I) := by
        rcases hk with h0 | h0
        · exact ⟨0, l0 (C.len_pos k), by simpa using h0⟩
        · exact ⟨_, r0 (C.len_pos k), h0⟩
      exact hr.1.ne (meet_unique P (oc T) (oc _) hr.2.1 (hside k) (l0 hr.1) (r0 hr.1) hy' he
        hr.apply_zero hce).1
    obtain ⟨q, r, e, hr0, hq, hq0, hqr, he⟩ : ∃ (q : ℝ → X) (r e : ℝ), 0 < r ∧
        D.IsHSeg q (Icc 0 r) ∧ q 0 = h T ∧ q r = C.side l (e * I) ∧ (e = 0 ∨ e = C.len l) := by
      have hrev : ∀ {q : ℝ → X} {r : ℝ}, D.IsHSeg q (Icc 0 r) →
          D.IsHSeg (fun u => q (r - u)) (Icc 0 r) := fun {q r} h =>
        h.comp_const_sub r fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rcases htwo k with rfl | rfl
      · obtain rfl := (htwo l).resolve_left hkl.symm
        rcases hk with h0 | h0
        · exact ⟨p, n, b', hn, hp, by rw [hp0, h0], hpn, Or.inr hlj.symm⟩
        · exact ⟨p', n', 0, hn', hp', by rw [hp'0, h0, hli], by rw [hp'n]; simp, Or.inl rfl⟩
      · obtain rfl := (htwo l).resolve_right hkl.symm
        rcases hk with h0 | h0
        · exact ⟨_, n', b, hn', hrev hp', by simp [hp'n, h0], by simp [hp'0], Or.inr hli.symm⟩
        · exact ⟨_, n, 0, hn, hrev hp, by simp [hpn, h0, hlj], by simp [hp0], Or.inl rfl⟩
    have hye : y ≠ e := by
      rcases he with rfl | rfl
      · exact hy.1.ne'
      · exact hy.2.ne
    have heI : e ∈ Icc 0 (C.len l) := by
      rcases he with rfl | rfl
      · exact l0 (C.len_pos l)
      · exact r0 (C.len_pos l)
    rcases hq.eqOn_or_glue (hr.2.1.comp_const_sub T (s' := Icc 0 T) fun u hu =>
        ⟨by linarith [hu.2], by linarith [hu.1]⟩) hr0 hr.1 (by simp [hq0]) with heq | hgl
    · rcases le_total r T with hle | hle
      · have e1 := heq ⟨hr0.le, by simp [hle]⟩
        simp only at e1
        exact hye (meet_unique P (oc T) (oc _) hr.2.1 (hside l) (a' := T - r) (l0 hr.1)
          ⟨by linarith, by linarith⟩ hy' heI hr.apply_zero (by rw [← e1, hqr])).2
      · have e1 := heq ⟨hr.1.le, by simp [hle]⟩
        simp only [sub_self] at e1
        exact hye (meet_unique P (oc r) (oc _) hq (hside l) (a := T) (a' := r) ⟨hr.1.le, hle⟩
          (r0 hr0) hy' heI (e1.trans hr.apply_zero) hqr).2
    · exact hye (meet_unique P ordConnected_Icc (oc _) hgl (hside l) (a := T) (a' := -r)
        ⟨by linarith [hr.1], le_rfl⟩ ⟨le_rfl, by linarith [hr.1]⟩ hy' heI
        (by simp [hr.1.le, hr.apply_zero]) (by simp [not_le.2 hr0, hqr])).2
  -- the translation
  have hoff' : ∀ k, ∀ x ∈ Ioo (-C.width) C.width, ∀ y ∈ Ioo 0 (C.len k),
      C.side k (x + y * I) ∉ p '' Icc 0 n ∪ p' '' Icc 0 n' := by rwa [hsub]
  have hanti : ∀ {t T t' u U u'}, C.Exits i t T j t' → C.Exits i u U j u' → t < u → u' < t' :=
    fun {t T t' u U u'} H H' htu => H.antitone hij hn hp hp0 (by rw [hlj, hpn])
      (fun x hx hin => disjoint_left.1 hout hin (hsub.subset (Or.inl (mem_image_of_mem p hx))))
      (fun k x hx y hy hmem => hoff' k x hx y hy (Or.inl hmem)) H' htu
  obtain ⟨hlen, T, hT⟩ := C.exists_exits_of_two_sides P.noSaddle hij htwo hne hcorn' hanti
  rw [hli, hlj] at hlen
  subst hlen
  rw [hli] at hT
  obtain ⟨hnT, hn'T, Ψ, hΨ, hΨi, hΨp, hΨs⟩ := C.exists_rectangle_of_exits P.noSaddle
    P.noInvariantLeaf hij hli hlj hT hn hn' hp hp' hp0 hpn hp'0 hp'n hpi hpi' hpp
    (hsub ▸ hout) hoff'
  have haT : a = T ∧ a' = T := by
    rcases hcase with ⟨-, h1, -, h2, -⟩ | ⟨-, h1, -, h2, -⟩ <;> constructor <;> linarith
  obtain ⟨haT, ha'T⟩ := haT
  rw [← haT] at hΨ hΨi hΨp hΨs
  have hone : (b' : ℝ) / b' = 1 := div_self hb.ne'
  have hmone : -b' / b' = -1 := by rw [neg_div, hone]
  rcases hcase with ⟨rfl, -, rfl, -, hi, hj⟩ | ⟨rfl, -, rfl, -, hi, hj⟩
  · refine ⟨ha'T.trans haT.symm, rfl, b', Ψ, Or.inl rfl, ?_, ?_, fun x hx => hΨp x hx,
      fun y hy => ?_⟩
    · rw [uIcc_of_le ha.le, uIcc_of_le hb.le]; exact hΨ
    · rw [uIcc_of_le ha.le, uIcc_of_le hb.le]; exact hΨi
    · obtain ⟨h1, h2⟩ := hΨs y hy
      have hcast : ((y : ℂ) * ((b' : ℂ) / (b' : ℂ))) = (y : ℂ) := by
        rw [← ofReal_div, hone, ofReal_one, mul_one]
      rw [hcast]
      exact ⟨h1.trans (hi y hy), h2.trans ((hj _ ⟨by linarith [hy.2], by linarith [hy.1]⟩).trans
        (by rw [sub_sub_cancel]))⟩
  · have hbneg : uIcc 0 (-b') = Icc (-b') 0 := uIcc_of_ge (by linarith)
    have hmaps : MapsTo (fun z : ℂ => (((1 : ℤˣ) : ℤ) : ℂ) * z + b' * I)
        {z | z.re ∈ uIcc 0 a ∧ z.im ∈ uIcc 0 (-b')}
        {z | z.re ∈ Icc 0 a ∧ z.im ∈ Icc 0 b'} := fun z hz => by
      rw [mem_ofPred_eq, uIcc_of_le ha.le, hbneg] at hz
      refine ⟨by simpa using hz.1, ?_⟩
      simp
      constructor <;> linarith [hz.2.1, hz.2.2]
    refine ⟨ha'T.trans haT.symm, rfl, -b', fun z => Ψ (z + b' * I), Or.inr rfl, ?_, ?_,
      fun x hx => ?_,
      fun y hy => ?_⟩
    · simpa using hΨ.comp_affine 1 (b' * I) hmaps
    · intro z hz w hw e
      exact add_right_cancel (hΨi (by simpa using hmaps hz) (by simpa using hmaps hw) e)
    · obtain ⟨h1, h2⟩ := hΨp x hx
      refine ⟨h2, ?_⟩
      rw [← h1]
      push_cast
      ring_nf
    · have hy' : b' - y ∈ Icc 0 b' := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      obtain ⟨h1, h2⟩ := hΨs (b' - y) hy'
      have hcast : ((y : ℂ) * (((-b' : ℝ) : ℂ) / (b' : ℂ))) = -(y : ℂ) := by
        rw [← ofReal_div, hmone]
        push_cast
        ring
      simp only [hcast]
      refine ⟨Eq.trans (congrArg Ψ ?_) (h1.trans ((hi _ hy').trans (by rw [sub_sub_cancel]))),
        Eq.trans (congrArg Ψ ?_) (h2.trans ?_)⟩
      · push_cast; ring
      · push_cast; ring
      · rw [sub_sub_cancel]
        exact hj y hy

end Surface.FlatCover
