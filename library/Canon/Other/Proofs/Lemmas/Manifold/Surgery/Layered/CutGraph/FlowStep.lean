import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Dual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.ArcPair

/-!
# One step of the surgery flow of curves

Finitely many curves of an open connected set, none separating it, are in general position to a
curve of the set. If one of them crosses it twice, some curve among them can be traded for two
curves with fewer crossings, with at most one common point, such that any curve crossing the old
one at most once crosses one of the new ones at most once, and that one does not separate.

## Main results

* `Canon.exists_flow_step`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The points of a curve in a set: the two ends of an arc and those of the two open arcs. -/
lemma SimpleClosedCurve.ncard_inter_arcs (γ : SimpleClosedCurve (𝓡 2) F) {S : Set F}
    (hS : (S ∩ γ.range).Finite) {φ₀ φ₁ : ℝ} (h : φ₀ < φ₁) (h' : φ₁ < φ₀ + 1) :
    (S ∩ γ.range).ncard = (S ∩ {γ φ₀, γ φ₁}).ncard + (S ∩ γ.toFun '' Ioo φ₀ φ₁).ncard +
      (S ∩ γ.toFun '' Ioo φ₁ (φ₀ + 1)).ncard := by
  have hinj := γ.injOn_Ico φ₀
  have hsub : ∀ {A : Set F}, A ⊆ γ.range → (S ∩ A).Finite := fun hA =>
    hS.subset (inter_subset_inter_right _ hA)
  have hpair : γ.toFun '' {φ₀, φ₁} = {γ φ₀, γ φ₁} := image_pair _ _ _
  have hrange : γ.range = {γ φ₀, γ φ₁} ∪ γ.toFun '' Ioo φ₀ φ₁ ∪
      γ.toFun '' Ioo φ₁ (φ₀ + 1) := by
    rw [← hpair, ← image_union, ← image_union]
    refine subset_antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, hts⟩ := γ.periodic.exists_mem_Ico one_pos t φ₀
    refine ⟨s, ?_, hts.symm⟩
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_Ioo]
    rcases hs.1.eq_or_lt with e | e
    · exact .inl (.inl (.inl e.symm))
    rcases lt_trichotomy s φ₁ with e' | e' | e'
    exacts [.inl (.inr ⟨e, e'⟩), .inl (.inl (.inr e')), .inr ⟨e', hs.2⟩]
  have hd : ∀ {A B : Set ℝ}, A ⊆ Ico φ₀ (φ₀ + 1) → B ⊆ Ico φ₀ (φ₀ + 1) → Disjoint A B →
      Disjoint (S ∩ γ.toFun '' A) (S ∩ γ.toFun '' B) := fun hA hB hAB =>
    ((disjoint_image_image fun a ha b hb hab =>
      disjoint_left.1 hAB ha (hinj (hA ha) (hB hb) hab ▸ hb)).mono inter_subset_right
        inter_subset_right)
  have hI : ∀ {t}, t ∈ ({φ₀, φ₁} : Set ℝ) → t ∈ Ico φ₀ (φ₀ + 1) := by
    rintro t (rfl | rfl)
    exacts [⟨le_rfl, lt_add_one _⟩, ⟨h.le, h'⟩]
  have hA : Ioo φ₀ φ₁ ⊆ Ico φ₀ (φ₀ + 1) := fun t ht => ⟨ht.1.le, ht.2.trans h'⟩
  have hB : Ioo φ₁ (φ₀ + 1) ⊆ Ico φ₀ (φ₀ + 1) := fun t ht => ⟨(h.trans ht.1).le, ht.2⟩
  conv_lhs => rw [hrange, inter_union_distrib_left, inter_union_distrib_left, ← hpair]
  rw [ncard_union_eq ?_ ((hsub (image_subset_range _ _)).union (hsub (image_subset_range _ _)))
      (hsub (image_subset_range _ _)),
    ncard_union_eq ?_ (hsub (image_subset_range _ _)) (hsub (image_subset_range _ _)), hpair]
  · refine hd (fun t => hI) hA (disjoint_left.2 ?_)
    rintro t (rfl | rfl) ht <;> linarith [ht.1, ht.2]
  · refine disjoint_union_left.2 ⟨hd (fun t => hI) hB (disjoint_left.2 ?_),
      hd hA hB (disjoint_left.2 fun t ht ht' => by linarith [ht.2, ht'.1])⟩
    rintro t (rfl | rfl) ht <;> linarith [ht.1, ht.2]

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A band has parallels as near as wished which avoid finitely many points and are transverse to
given curves. -/
lemma IsAnnularBand.exists_parallel_avoiding {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {ι : Type*} [Finite ι] (g : ι → SimpleClosedCurve (𝓡 2) F) {P : Set F} (hP : P.Finite)
    {p : ℝ → Prop} {a b : ℝ} (hab : a < b) (hp : ∀ s ∈ Ioo a b, p s) :
    ∃ s, s ≠ 0 ∧ p s ∧ Disjoint (he.parallel s).range P ∧
      ∀ i, (he.parallel s).IsTransverse (g i) := by
  obtain ⟨s, hs, hsS, hst⟩ := he.exists_isTransverse_parallel g hab
    ((hP.image (bandHeight e)).insert 0)
  rw [mem_insert_iff, not_or] at hsS
  exact ⟨s, hsS.1, hp s hs,
    disjoint_left.2 fun x hx hxP => hsS.2 ⟨x, hxP, (he.mem_range_parallel_iff.1 hx).2⟩, hst⟩

/-- Curves in general position to a curve which do not all cross it at most once allow a step of
the surgery flow. -/
theorem exists_flow_step (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    (hUc : IsPreconnected U) {α : SimpleClosedCurve (𝓡 2) F} (hα : α.range ⊆ U)
    {s : Set (SimpleClosedCurve (𝓡 2) F)} (hs : s.Finite) (hsU : ∀ x ∈ s, x.range ⊆ U)
    (hsn : ∀ x ∈ s, IsPreconnected (U \ x.range)) (hst : ∀ x ∈ s, α.IsTransverse x)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      x.IsTransverse y ∧ Disjoint (x.range ∩ y.range) α.range)
    (hμ : ∃ x ∈ s, 1 < (α.range ∩ x.range).ncard) :
    ∃ z ∈ s, ∃ δ₀ δ₁ : SimpleClosedCurve (𝓡 2) F, δ₀.IsTransverse δ₁ ∧
      (δ₀.range ∩ δ₁.range).ncard ≤ 1 ∧ Disjoint (δ₀.range ∩ δ₁.range) α.range ∧
      (∀ δ ∈ [δ₀, δ₁], δ.range ⊆ U ∧ α.IsTransverse δ ∧
        (α.range ∩ δ.range).ncard < (α.range ∩ z.range).ncard ∧
        (z.range ∩ δ.range).ncard ≤ 1 ∧
        ∀ x ∈ s, δ.IsTransverse x ∧ Disjoint (δ.range ∩ x.range) α.range) ∧
      ∀ x ∈ s, (x = z ∨ (z.range ∩ x.range).ncard ≤ 1) →
        ∃ δ ∈ [δ₀, δ₁], (x.range ∩ δ.range).ncard ≤ 1 ∧ IsPreconnected (U \ δ.range) := by
  classical
  -- the shortest interval between two crossings of one curve
  set Z := fun x : SimpleClosedCurve (𝓡 2) F => α.toFun ⁻¹' x.range with hZ
  have hZfin : ∀ x ∈ s, ∀ a b, (Icc a b ∩ Z x).Finite := fun x hx a b =>
    finite_crossings o (hst x hx).symm a b
  have hZper : ∀ x (t : ℝ) (m : ℤ), t + m ∈ Z x ↔ t ∈ Z x := fun x t m => by
    have : α (t + m) = α t := by simpa using α.periodic.int_mul m t
    simp [hZ, this]
  set Q := {q : ℝ × ℝ | q.1 ∈ Ico (0 : ℝ) 1 ∧ q.1 < q.2 ∧ q.2 < q.1 + 1 ∧
    ∃ x ∈ s, q.1 ∈ Z x ∧ q.2 ∈ Z x} with hQ
  have hQfin : Q.Finite := by
    have hI : (⋃ x ∈ s, Icc (0 : ℝ) 2 ∩ Z x).Finite := hs.biUnion fun x hx => hZfin x hx 0 2
    refine (hI.prod hI).subset ?_
    rintro q ⟨⟨h₁, h₂⟩, h₃, h₄, x, hx, hq₁, hq₂⟩
    exact ⟨mem_biUnion hx ⟨⟨h₁, by linarith⟩, hq₁⟩,
      mem_biUnion hx ⟨⟨by linarith, by linarith⟩, hq₂⟩⟩
  have hmk : ∀ x ∈ s, ∀ t ∈ Z x, ∀ t' ∈ Z x, t < t' → t' < t + 1 →
      (Int.fract t, Int.fract t + (t' - t)) ∈ Q := fun x hx t htZ t' ht'Z h h' => by
    refine ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by dsimp only; linarith,
      by dsimp only; linarith, x, hx, ?_, ?_⟩
    · rw [← hZper x _ ⌊t⌋, Int.fract_add_floor]; exact htZ
    · rw [← hZper x _ ⌊t⌋, show Int.fract t + (t' - t) + (⌊t⌋ : ℝ) = t' by
        rw [Int.fract]; ring]
      exact ht'Z
  have hQne : Q.Nonempty := by
    obtain ⟨x, hx, h1⟩ := hμ
    rw [inter_comm, α.ncard_inter_range x.range 0] at h1
    obtain ⟨t, ht, t', ht', hne⟩ :=
      (one_lt_ncard ((hZfin x hx 0 (0 + 1)).subset
        (inter_subset_inter_left _ Ico_subset_Icc_self))).1 h1
    rcases hne.lt_or_gt with h | h
    · exact ⟨_, hmk x hx t ht.2 t' ht'.2 h (by linarith [ht.1.1, ht'.1.2])⟩
    · exact ⟨_, hmk x hx t' ht'.2 t ht.2 h (by linarith [ht'.1.1, ht.1.2])⟩
  obtain ⟨⟨t₀, t₁⟩, hq, hmin⟩ := hQfin.exists_minimalFor (fun q => q.2 - q.1) Q hQne
  obtain ⟨-, ht01, ht10, z, hz, hzt₀, hzt₁⟩ := hq
  dsimp only at ht01 ht10 hzt₀ hzt₁
  have hshort : ∀ x ∈ s, ∀ t ∈ Z x, ∀ t' ∈ Z x, t < t' → t' - t < t₁ - t₀ → False :=
    fun x hx t ht t' ht' h hlt => by
      have := hmin (hmk x hx t ht t' ht' h (by linarith)) (by dsimp only; linarith)
      dsimp only at this
      linarith
  have hinner : ∀ x ∈ s, (Ioo t₀ t₁ ∩ Z x).Subsingleton := fun x hx t ht t' ht' => by
    rcases lt_trichotomy t t' with h | h | h
    · exact (hshort x hx t ht.2 t' ht'.2 h (by linarith [ht.1.1, ht'.1.2])).elim
    · exact h
    · exact (hshort x hx t' ht'.2 t ht.2 h (by linarith [ht'.1.1, ht.1.2])).elim
  have hzfree : ∀ t ∈ Ioo t₀ t₁, t ∉ Z z := fun t ht htZ =>
    hshort z hz t₀ hzt₀ t htZ ht.1 (by linarith [ht.2])
  have hend : ∀ x ∈ s, x ≠ z → t₀ ∉ Z x ∧ t₁ ∉ Z x := fun x hx hne =>
    ⟨fun h => disjoint_left.1 (hsep x hx z hz hne).2 ⟨h, hzt₀⟩ ⟨t₀, rfl⟩,
      fun h => disjoint_left.1 (hsep x hx z hz hne).2 ⟨h, hzt₁⟩ ⟨t₁, rfl⟩⟩
  -- a dual of the curve, in general position
  obtain ⟨d₀, hd₀U, hzd₀, hd₀1⟩ := exists_dual o hU (hsU z hz) (hsn z hz)
  obtain ⟨g, hg, hg0, hgU⟩ := exists_annularBand_subset o hU hd₀U
  obtain ⟨ε, hε, hεd⟩ := Metric.eventually_nhds_iff.1
    (hg.eventually_ncard_eq o (g := z) (hg0 ▸ hzd₀.symm))
  set Pα := ⋃ x ∈ s, x.range ∩ α.range
  have hPα : Pα.Finite := hs.biUnion fun x hx => finite_inter_range o (hst x hx).symm
  obtain ⟨sd, -, ⟨hsdz, hsd1⟩, hdP, hdα⟩ := hg.exists_parallel_avoiding (ι := Unit) (fun _ => α)
    hPα (p := fun s => (hg.parallel s).IsTransverse z ∧
      ((hg.parallel s).range ∩ z.range).ncard = ((hg.parallel 0).range ∩ z.range).ncard) hε
    fun s hs => hεd (show dist s 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
  set d := hg.parallel sd
  replace hdα : α.IsTransverse d := (hdα ()).symm
  have hdU : d.range ⊆ U := range_subset_iff.2 fun t => hgU (mem_range_self _)
  have hzd1 : (z.range ∩ d.range).ncard = 1 := by
    rw [inter_comm, hsd1, hg0, inter_comm]; exact hd₀1
  -- a near parallel of the curve
  obtain ⟨f, hf, hf0, hfU⟩ := exists_annularBand_subset o hU (hsU z hz)
  have hzα : (hf.parallel 0).IsTransverse α := hf0 ▸ (hst z hz).symm
  have hall : (insert d s).Finite := hs.insert d
  have hαall : ∀ x ∈ insert d s, α.IsTransverse x := by
    rintro x (rfl | hx)
    exacts [hdα, hst x hx]
  obtain ⟨η, hη, hη₁, hη₂, hηgap⟩ : ∃ η > 0, 2 * η < t₁ - t₀ ∧ 2 * η < t₀ + 1 - t₁ ∧
      ∀ x ∈ insert d s, ∀ t ∈ Icc (t₀ - 1) (t₁ + 1) ∩ Z x, ∀ u ∈ ({t₀, t₁} : Set ℝ), t ≠ u →
        2 * η < |t - u| := by
    have hev : ∀ᶠ η in 𝓝 (0 : ℝ), 2 * η < t₁ - t₀ ∧ 2 * η < t₀ + 1 - t₁ ∧
        ∀ x ∈ insert d s, ∀ t ∈ Icc (t₀ - 1) (t₁ + 1) ∩ Z x, ∀ u ∈ ({t₀, t₁} : Set ℝ), t ≠ u →
          2 * η < |t - u| := by
      have h2 : Tendsto (fun η : ℝ => 2 * η) (𝓝 0) (𝓝 0) :=
        (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero 2)
      refine (h2.eventually (gt_mem_nhds (by linarith))).and
        ((h2.eventually (gt_mem_nhds (by linarith))).and
        ((eventually_all_finite hall).2 fun x hx => (eventually_all_finite
          (finite_crossings o (hαall x hx).symm _ _)).2 fun t _ => ?_))
      exact (eventually_all_finite ((finite_singleton t₁).insert t₀)).2 fun u _ =>
        eventually_imp_distrib_left.2 fun h =>
          h2.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 h)))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε / 2, by positivity, @hb (ε / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)⟩
  obtain ⟨ρ, hρ, hcont⟩ := hf.exists_continuation hzα hη
  set D := deriv (fun u => bandHeight f (α u)) t₀ with hD
  have hzt₀' : α t₀ ∈ (hf.parallel 0).range := hf0.symm ▸ hzt₀
  have hzt₁' : α t₁ ∈ (hf.parallel 0).range := hf0.symm ▸ hzt₁
  have hD0 : D ≠ 0 := (hf.isTransverse_parallel_iff α 0).1 hzα t₀
    (hf.mem_range_parallel_iff.1 hzt₀').1 (hf.mem_range_parallel_iff.1 hzt₀').2
  set Γ := insert d (insert α s) with hΓ
  have : Finite Γ := ((hs.insert α).insert d).to_subtype
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < ρ ∧ ∀ x ∈ Γ, z.IsTransverse x →
      ((hf.parallel c).range ∩ x.range).ncard = (z.range ∩ x.range).ncard := by
    refine ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (gt_mem_nhds hρ)).and
      ((eventually_all_finite ((hs.insert α).insert d)).2 fun x _ => ?_)
    by_cases h : z.IsTransverse x
    · filter_upwards [hf.eventually_ncard_eq o (g := x) (hf0.symm ▸ h)] with c hc _
      rw [hc.2, hf0]
    · exact .of_forall fun c h' => absurd h' h
  obtain ⟨ε', hε', hb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨a', b', hab', hI'⟩ : ∃ a' b', a' < b' ∧ ∀ c ∈ Ioo a' b', |c| < ε' ∧ 0 < c * D := by
    rcases hD0.lt_or_gt with h | h
    · exact ⟨-ε', 0, by linarith, fun c hc => ⟨by rw [abs_of_neg hc.2]; linarith [hc.1],
        mul_pos_of_neg_of_neg hc.2 h⟩⟩
    · exact ⟨0, ε', hε', fun c hc => ⟨by rw [abs_of_pos hc.1]; exact hc.2, mul_pos hc.1 h⟩⟩
  set Pall := ⋃ x ∈ insert d s, x.range ∩ α.range
  have hPall : Pall.Finite :=
    hall.biUnion fun x hx => finite_inter_range o (hαall x hx).symm
  obtain ⟨c, hc0, ⟨hcε, hcD⟩, hcP, hct⟩ := hf.exists_parallel_avoiding
    (fun x : Γ => x.1) hPall hab' hI'
  obtain ⟨hcρ, hcount⟩ := hb (show dist c 0 < ε' by simpa [Real.dist_eq] using hcε)
  obtain ⟨-, τ, hτ, hsurj⟩ := hcont c hcρ
  set zc := hf.parallel c with hzc
  have hzzc : Disjoint zc.range z.range := hf0 ▸ disjoint_left.2 fun x h h' =>
    hc0 ((hf.mem_range_parallel_iff.1 h).2.symm.trans (hf.mem_range_parallel_iff.1 h').2)
  have hzcU : zc.range ⊆ U := range_subset_iff.2 fun t => hfU (mem_range_self _)
  have hct' : ∀ x ∈ Γ, zc.IsTransverse x := fun x hx => hct ⟨x, hx⟩
  obtain ⟨hu₀, hτ₀, hτ₀s, -⟩ := hτ t₀ hzt₀'
  obtain ⟨hu₁, hτ₁, -, -⟩ := hτ t₁ hzt₁'
  have hτ₀pos : 0 < τ t₀ := pos_of_mul_pos_right (hτ₀s hc0) hcD.le
  rw [abs_lt] at hτ₀ hτ₁
  set u₀ := t₀ + τ t₀ with hu₀def
  set u₁ := t₁ + τ t₁ with hu₁def
  have hu : u₀ < u₁ := by linarith
  have hu' : u₁ < u₀ + 1 := by linarith
  have hfree : ∀ t ∈ Ioo u₀ u₁, α t ∉ zc.range := fun t ht htZ => by
    obtain ⟨t', ht'Z, rfl⟩ := hsurj t htZ
    rw [hf0] at ht'Z
    obtain ⟨hlo, hhi⟩ := abs_lt.1 (hτ t' (hf0.symm ▸ ht'Z)).2.1
    have hin : t' ∈ Icc (t₀ - 1) (t₁ + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases h₀ : t' = t₀
    · subst h₀; linarith [ht.1]
    by_cases h₁ : t' = t₁
    · subst h₁; linarith [ht.2]
    have g₀ := hηgap z (mem_insert_of_mem _ hz) t' ⟨hin, ht'Z⟩ t₀ (mem_insert _ _) h₀
    have g₁ := hηgap z (mem_insert_of_mem _ hz) t' ⟨hin, ht'Z⟩ t₁ (mem_insert_of_mem _ rfl) h₁
    rcases lt_abs.1 g₀ with g | g <;> rcases lt_abs.1 g₁ with g' | g'
    all_goals first
      | linarith [ht.1, ht.2]
      | exact hzfree t' ⟨by linarith, by linarith⟩ ht'Z
  -- in the interval every curve crosses at most once
  have hk : ∀ x ∈ s, (Ioo u₀ u₁ ∩ α.toFun ⁻¹' x.range).ncard ≤ 1 := fun x hx => by
    have hsub : Ioo u₀ u₁ ∩ Z x ⊆ Ioo t₀ t₁ ∩ Z x ∪ {t₁} ∩ Z x := fun t ⟨ht, htZ⟩ => by
      rcases lt_trichotomy t t₁ with h | h | h
      · exact .inl ⟨⟨by linarith [ht.1], h⟩, htZ⟩
      · exact .inr ⟨h, htZ⟩
      · have := hηgap x (mem_insert_of_mem _ hx) t
          ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, htZ⟩ t₁ (mem_insert_of_mem _ rfl) h.ne'
        rw [abs_of_pos (sub_pos.2 h)] at this
        linarith [ht.2]
    have := ((((hinner x hx).finite).union ((finite_singleton t₁).inter_of_left _)).subset
      hsub).to_subtype
    refine ncard_le_one_iff_subsingleton.2 ?_
    refine Subsingleton.anti ?_ hsub
    rcases eq_or_ne x z with rfl | hne
    · rw [show Ioo t₀ t₁ ∩ Z x = ∅ from eq_empty_of_forall_notMem fun t ht =>
        hzfree t ht.1 ht.2, empty_union]
      exact subsingleton_singleton.anti inter_subset_left
    · rw [show ({t₁} : Set ℝ) ∩ Z x = ∅ from eq_empty_of_forall_notMem fun t ht =>
        (hend x hx hne).2 (ht.1 ▸ ht.2), union_empty]
      exact hinner x hx
  -- the crossings on the parallel
  obtain ⟨φ₀, hφ₀⟩ := hu₀
  obtain ⟨ψ, hψ⟩ := hu₁
  obtain ⟨φ₁, hφ₁I, hψφ⟩ := zc.periodic.exists_mem_Ioc one_pos ψ φ₀
  have hφ₁ : zc φ₁ = α u₁ := hψφ.symm.trans hψ
  have hne01 : α u₀ ≠ α u₁ := fun h => by
    have := α.injOn_Ico u₀ ⟨le_rfl, lt_add_one _⟩ ⟨hu.le, hu'⟩ h
    linarith
  have hφlt : φ₁ < φ₀ + 1 := lt_of_le_of_ne hφ₁I.2 fun h => hne01 <| by
    rw [← hφ₀, ← hφ₁, h]; exact (zc.periodic φ₀).symm
  -- the band straightening all of them
  set ι := {x : SimpleClosedCurve (𝓡 2) F // x ∈ insert zc (insert d s)}
  have : Finite ι := ((hs.insert d).insert zc).to_subtype
  have hιt : ∀ i : ι, α.IsTransverse i.1 := by
    rintro ⟨x, rfl | hx⟩
    exacts [(hct' α (mem_insert_of_mem _ (mem_insert _ _))).symm, hαall x hx]
  have hιsep : ∀ i i' : ι, i ≠ i' → Disjoint (i.1.range ∩ i'.1.range) α.range := by
    have key : ∀ x ∈ insert d s, Disjoint (zc.range ∩ x.range) α.range := fun x hx =>
      disjoint_left.2 fun p hp hpα => disjoint_left.1 hcP hp.1 (mem_biUnion hx ⟨hp.2, hpα⟩)
    have keyd : ∀ x ∈ s, Disjoint (d.range ∩ x.range) α.range := fun x hx =>
      disjoint_left.2 fun p hp hpα => disjoint_left.1 hdP hp.1 (mem_biUnion hx ⟨hp.2, hpα⟩)
    rintro ⟨x, rfl | rfl | hx⟩ ⟨y, rfl | rfl | hy⟩ hne
    exacts [(hne rfl).elim, key _ (mem_insert _ _), key y (mem_insert_of_mem _ hy),
      inter_comm d.range zc.range ▸ key _ (mem_insert _ _), (hne rfl).elim, keyd y hy,
      inter_comm x.range zc.range ▸ key x (mem_insert_of_mem _ hx),
      inter_comm x.range d.range ▸ keyd x hx, (hsep x hx y hy fun h => hne (Subtype.ext h)).2]
  obtain ⟨E, w, hE, hEcore, hEU, hEmem, hEfib⟩ := exists_straightBand o (fun i : ι => i.1) hU hα
    hιt hιsep
  obtain ⟨δ₀, δ₁, hU₀, hU₁, ht01', hle, hoff, hpair⟩ := exists_arcPair o hE hEU hEcore hιt hιsep
    hEmem hEfib (j := ⟨zc, mem_insert _ _⟩) hzcU (fun i hi => by
      obtain ⟨x, rfl | rfl | hx⟩ := i
      exacts [(hi rfl).elim, hct' _ (mem_insert _ _),
        hct' x (mem_insert_of_mem _ (mem_insert_of_mem _ hx))])
    hu hu' hφ₁I.1 hφlt hφ₀ hφ₁ hfree
  obtain ⟨⟨h₀t, h₀α, h₀x⟩, ⟨h₁t, h₁α, h₁x⟩⟩ :=
    And.intro (hpair _ (List.mem_cons_self ..)) (hpair (δ₁, φ₁, φ₀ + 1) (by simp))
  dsimp only at h₀t h₀α h₀x h₁t h₁α h₁x
  -- points and crossings of the parallel
  have hne : ∀ x (hx : x ∈ insert d s), x ≠ zc := fun x hx h => by
    refine disjoint_left.1 hcP ⟨φ₀, rfl⟩ (mem_biUnion hx ⟨?_, u₀, hφ₀.symm⟩)
    exact h ▸ ⟨φ₀, rfl⟩
  have hout : ∀ x ∈ insert d s, α u₀ ∉ x.range ∧ α u₁ ∉ x.range := fun x hx =>
    ⟨fun h => disjoint_left.1 hcP ⟨φ₀, hφ₀⟩ (mem_biUnion hx ⟨h, u₀, rfl⟩),
      fun h => disjoint_left.1 hcP ⟨φ₁, hφ₁⟩ (mem_biUnion hx ⟨h, u₁, rfl⟩)⟩
  have harcs : ∀ x ∈ insert d s, (x.range ∩ zc.toFun '' Ioo φ₀ φ₁).ncard +
      (x.range ∩ zc.toFun '' Ioo φ₁ (φ₀ + 1)).ncard = (zc.range ∩ x.range).ncard := fun x hx => by
    have hxΓ : x ∈ Γ := by
      rcases hx with rfl | hx
      exacts [mem_insert _ _, mem_insert_of_mem _ (mem_insert_of_mem _ hx)]
    rw [inter_comm zc.range, zc.ncard_inter_arcs (inter_comm x.range zc.range ▸
      finite_inter_range o (hct' x hxΓ)) hφ₁I.1 hφlt, hφ₀, hφ₁,
      show x.range ∩ {α u₀, α u₁} = ∅ from eq_empty_of_forall_notMem fun q ⟨hq, hq'⟩ => by
        rcases hq' with rfl | rfl
        exacts [(hout x hx).1 hq, (hout x hx).2 hq], ncard_empty, zero_add]
  have hαarcs : (α.range ∩ zc.toFun '' Ioo φ₀ φ₁).ncard +
      (α.range ∩ zc.toFun '' Ioo φ₁ (φ₀ + 1)).ncard + 2 = (α.range ∩ z.range).ncard := by
    have hαΓ : α ∈ Γ := mem_insert_of_mem _ (mem_insert _ _)
    rw [inter_comm α.range z.range, ← hcount α hαΓ (hst z hz).symm, inter_comm zc.range,
      zc.ncard_inter_arcs (inter_comm α.range zc.range ▸ finite_inter_range o (hct' α hαΓ))
        hφ₁I.1 hφlt, hφ₀, hφ₁, inter_eq_right.2
          (pair_subset ⟨u₀, rfl⟩ ⟨u₁, rfl⟩ : ({α u₀, α u₁} : Set F) ⊆ α.range),
      ncard_pair hne01]
    omega
  have h₀n : ∀ x (hx : x ∈ insert d s), δ₀.IsTransverse x ∧
      Disjoint (δ₀.range ∩ x.range) α.range ∧ (x.range ∩ δ₀.range).ncard =
        (x.range ∩ zc.toFun '' Ioo φ₀ φ₁).ncard +
          (Ioo u₀ u₁ ∩ α.toFun ⁻¹' x.range).ncard := fun x hx =>
    h₀x ⟨x, mem_insert_of_mem _ hx⟩ fun h => hne x hx (congrArg Subtype.val h)
  have h₁n : ∀ x (hx : x ∈ insert d s), δ₁.IsTransverse x ∧
      Disjoint (δ₁.range ∩ x.range) α.range ∧ (x.range ∩ δ₁.range).ncard =
        (x.range ∩ zc.toFun '' Ioo φ₁ (φ₀ + 1)).ncard +
          (Ioo u₀ u₁ ∩ α.toFun ⁻¹' x.range).ncard := fun x hx =>
    h₁x ⟨x, mem_insert_of_mem _ hx⟩ fun h => hne x hx (congrArg Subtype.val h)
  have hz0 := harcs z (mem_insert_of_mem _ hz)
  rw [disjoint_iff_inter_eq_empty.1 hzzc, ncard_empty] at hz0
  refine ⟨z, hz, δ₀, δ₁, ht01', hle, hoff, ?_, fun x hx hzx => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro δ (rfl | rfl)
    · exact ⟨hU₀, h₀t.symm, by omega,
        by rw [(h₀n z (mem_insert_of_mem _ hz)).2.2]; have := hk z hz; omega,
        fun x hx => ⟨(h₀n x (mem_insert_of_mem _ hx)).1, (h₀n x (mem_insert_of_mem _ hx)).2.1⟩⟩
    · exact ⟨hU₁, h₁t.symm, by omega,
        by rw [(h₁n z (mem_insert_of_mem _ hz)).2.2]; have := hk z hz; omega,
        fun x hx => ⟨(h₁n x (mem_insert_of_mem _ hx)).1, (h₁n x (mem_insert_of_mem _ hx)).2.1⟩⟩
  have hsum : (x.range ∩ zc.toFun '' Ioo φ₀ φ₁).ncard +
      (x.range ∩ zc.toFun '' Ioo φ₁ (φ₀ + 1)).ncard ≤ 1 := by
    rw [harcs x (mem_insert_of_mem _ hx)]
    rcases eq_or_ne x z with rfl | hne'
    · rw [disjoint_iff_inter_eq_empty.1 hzzc, ncard_empty]
      exact Nat.zero_le _
    · rw [hcount x (mem_insert_of_mem _ (mem_insert_of_mem _ hx)) (hsep x hx z hz hne').1.symm]
      exact hzx.resolve_left hne'
  have hodd : ∀ δ ∈ [δ₀, δ₁], ∀ y ∈ insert d s, Odd (y.range ∩ δ.range).ncard →
      IsPreconnected (U \ δ.range) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro δ hδ y hy ho
    have hyU : y.range ⊆ U := by
      rcases hy with rfl | hy'
      exacts [hdU, hsU y hy']
    rw [inter_comm] at ho
    rcases hδ with rfl | rfl
    exacts [isPreconnected_diff_of_odd o hU hUc hU₀ hyU (h₀n y hy).1 ho,
      isPreconnected_diff_of_odd o hU hUc hU₁ hyU (h₁n y hy).1 ho]
  have hx' : x ∈ insert d s := mem_insert_of_mem _ hx
  have e₀ := (h₀n x hx').2.2
  have e₁ := (h₁n x hx').2.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hk x hx) with h | h
  · -- both are good, and the dual shows that one does not separate
    have d₀ := (h₀n d (mem_insert _ _)).2.2
    have d₁ := (h₁n d (mem_insert _ _)).2.2
    have hsumd := harcs d (mem_insert _ _)
    rw [hcount d (mem_insert _ _) (show z.IsTransverse d from hsdz.symm), hzd1] at hsumd
    rcases Nat.even_or_odd (d.range ∩ δ₀.range).ncard with he | ho
    · refine ⟨δ₁, by simp, by omega, hodd δ₁ (by simp) d (mem_insert _ _) ?_⟩
      obtain ⟨m, hm⟩ := he
      rw [Nat.odd_iff]
      omega
    · exact ⟨δ₀, by simp, by omega, hodd δ₀ (by simp) d (mem_insert _ _) ho⟩
  · -- the one whose arc misses the curve crosses it once
    rcases Nat.eq_zero_or_pos (x.range ∩ zc.toFun '' Ioo φ₀ φ₁).ncard with h₀ | h₀
    · exact ⟨δ₀, by simp, by omega, hodd δ₀ (by simp) x hx' (by rw [e₀, h₀, h]; decide)⟩
    · exact ⟨δ₁, by simp, by omega, hodd δ₁ (by simp) x hx' (by
        rw [e₁, h, show (x.range ∩ zc.toFun '' Ioo φ₁ (φ₀ + 1)).ncard = 0 by omega]; decide)⟩

end Canon

end
