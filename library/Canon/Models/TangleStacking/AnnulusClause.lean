import Canon.Models.TangleStacking.PointMove

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The annulus clause of `Isotopic` for a reparametrisation `ρ`: the side `s = 0` is kept and a
lift of the angle turns once in the positive sense. -/
def AnnulusClause (ρ : Circle × I ≃ₜ Circle × I) : Prop :=
  (∀ z, (ρ (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
    (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
    ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi

/-- Two tangles with the same ends and the same points are isotopic by the constant isotopy, when
corresponding components carry the same label and each annulus reparametrisation satisfies the
annulus clause. -/
theorem isotopic_of_range_eq_clause {T T' : RibbonTangle Lab} (hs : T.source = T'.source)
    (ht : T.target = T'.target) (hK : range T.toFun = range T'.toFun)
    (hlab : ∀ c, T'.label (Sum.map (bandEquiv hK) (annulusEquiv hK) c) = T.label c)
    (hcl : ∀ (j : Fin T.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (annulusEquiv hK j, ρ q))) →
        AnnulusClause ρ) :
    T.Isotopic T' := by
  have hρb : ∀ b : Fin T.bands, ∃ ρ : I × I ≃ₜ I × I,
      ∀ p, T.toFun (.inl (b, p)) = T'.toFun (.inl (bandEquiv hK b, ρ p)) := fun b => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Continuous fun p : I × I => S.toFun (.inl (c, p)) := fun S c =>
      S.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Function.Injective fun p : I × I => S.toFun (.inl (c, p)) := fun S c p p' hpp => by
      have := S.isEmbedding.injective hpp
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T b) (hi T b) (hc T' _) (hi T' _)
      (compImage_bandEquiv hK b)
  have hρa : ∀ j : Fin T.annuli, ∃ ρ : Circle × I ≃ₜ Circle × I,
      ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (annulusEquiv hK j, ρ q)) := fun j => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Continuous fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c =>
      S.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Function.Injective fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c q q' hqq => by
      have := S.isEmbedding.injective hqq
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T j) (hi T j) (hc T' _) (hi T' _)
      (compImage_annulusEquiv hK j)
  choose ρb hb using hρb
  choose ρa ha using hρa
  exact ⟨hs, ht, Prod.snd, bandEquiv hK, annulusEquiv hK, ρb, ρa, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, hlab, fun b p => (hb b p).symm ▸ rfl,
    fun j q => (ha j q).symm ▸ rfl, fun j => hcl j (ρa j) (ha j)⟩

/-- If a smooth level map `f` with positive horizontal slope carries every labelled point of `T`
to a labelled point of `S` and reaches every point of `S`, and every reparametrisation that
carries an annulus of `T`, moved by `f`, onto an annulus of `S` satisfies the annulus clause, then
`T` and `S` (with the same ends) are isotopic. -/
theorem isotopic_of_levelMap_points_clause {T S : RibbonTangle Lab} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfpos : ∀ p, 0 < fderiv ℝ f p (1, 0))
    (hpt : ∀ x, ∃ x', S.toFun x' = levelMap f (T.toFun x) ∧
      S.label (compOf x') = T.label (compOf x))
    (hpt' : ∀ x', ∃ x, S.toFun x' = levelMap f (T.toFun x))
    (hclause : ∀ (j : Fin T.annuli) (j' : Fin S.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, levelMap f (T.toFun (.inr (j, q))) = S.toFun (.inr (j', ρ q))) → AnnulusClause ρ)
    (hs : S.source = T.source) (ht : S.target = T.target) : T.Isotopic S := by
  have h₁ : ∀ x, ∃ x', S.toFun x' = levelMap f (T.toFun x) := fun x => by
    obtain ⟨x', hx', -⟩ := hpt x
    exact ⟨x', hx'⟩
  obtain ⟨εT, hT⟩ := exists_straightAt T
  obtain ⟨εS, hS⟩ := exists_straightAt S
  set δ := min (min εT εS) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hT.1 hS.1) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hTδ : StraightAt T δ := hT.mono hδ ((min_le_left _ _).trans (min_le_left _ _))
  have hSδ : StraightAt S δ := hS.mono hδ ((min_le_left _ _).trans (min_le_right _ _))
  set ρ : ℝ → ℝ := heightProfile (δ / 2) (1 - δ / 2) with hρdef
  have hρmem : ∀ h, 0 ≤ ρ h ∧ ρ h ≤ 1 := fun h => heightProfile_mem _ _ h
  have hρone : ∀ h, δ / 2 ≤ h → h ≤ 1 - δ / 2 → ρ h = 1 := fun h h1 h2 =>
    heightProfile_of_mem (by linarith) (by linarith) h1 h2
  have hρzero : ∀ h, h ≤ δ / 2 / 2 ∨ (1 + (1 - δ / 2)) / 2 ≤ h → ρ h = 0 := fun h hh =>
    heightProfile_of_out (by linarith) (by linarith) hh
  have hzone : ∀ h, ρ h ≠ 1 → h < δ / 2 ∨ 1 - δ / 2 < h := fun h hne => by
    by_contra hc
    push Not at hc
    exact hne (hρone h hc.1 hc.2)
  set B : ℝ × ℝ → ℝ := fun p => (1 - ρ p.2) * p.1 + ρ p.2 * f p with hBdef
  have hρc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := contDiff_heightProfile _ _
  have hρ2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => ρ p.2 :=
    hρc.comp contDiff_snd
  have hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B :=
    (((contDiff_const (c := (1 : ℝ))).sub hρ2).mul contDiff_fst).add (hρ2.mul hf)
  have hfd := differentiable_of_top hf
  have hBpos : ∀ p, 0 < fderiv ℝ B p (1, 0) := by
    rintro ⟨x, h⟩
    have hd : HasDerivAt (fun x => B (x, h))
        ((1 - ρ h) * 1 + ρ h * fderiv ℝ f (x, h) (1, 0)) x :=
      ((hasDerivAt_id' x).const_mul (1 - ρ h)).add ((hasDerivAt_level hfd x h).const_mul (ρ h))
    rw [(hasDerivAt_level (differentiable_of_top hB) x h).unique hd]
    obtain ⟨h0, h1⟩ := hρmem h
    have := hfpos (x, h)
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e]
      simp
    · nlinarith [mul_pos e this]
  have hBid : ∀ x h, h ≤ δ / 2 / 2 ∨ (1 + (1 - δ / 2)) / 2 ≤ h → B (x, h) = x :=
    fun x h hh => by
      show (1 - ρ h) * x + ρ h * f (x, h) = x
      rw [hρzero h hh]
      ring
  obtain ⟨K, hK, ⟨m, hm, hKpos⟩, hKB, ε₀, hε₀, hKid⟩ := exists_levelExtension hB hBpos
    (a := δ / 2 / 2) (b := (1 + (1 - δ / 2)) / 2) (by positivity) (by linarith) (by linarith)
    hBid (R := fstBound T + 1) (by linarith [fstBound_nonneg T])
  set T'' := levelMove T hK hm hKpos hε₀ hKid with hT''def
  have h1 : T.Isotopic T'' := isotopic_levelMove T hK hm hKpos hε₀ hKid
  have hT''x : ∀ x, T''.toFun x = levelMap B (T.toFun x) := fun x => by
    show levelMap K (T.toFun x) = _
    simp only [levelMap]
    rw [hKB _ _ ((abs_fst_le_fstBound T x).trans (by linarith))]
  have hmid : ∀ p : ℝ × ℝ × ℝ, ρ p.2.2 = 1 → levelMap B p = levelMap f p := by
    rintro ⟨x, y, h⟩ hp
    have hp' : ρ h = 1 := hp
    show ((1 - ρ h) * x + ρ h * f (x, h), y, h) = (f (x, h), y, h)
    rw [hp']
    congr 1
    ring
  have hlow : ∀ h, 0 ≤ h → h < δ → ∀ k : Fin T.source.length,
      (∀ x₁, InSeg k x₁ → InSeg k (f (x₁, h))) ∧ f ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 ∧
        f ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 := fun h h0 hh k =>
    row_facts_of_points hf hfpos h₁ hpt'
      (fun x hx => (inRow_of_low hTδ hδ1 x (by rw [hx]; exact hh)).1)
      (fun x' hx' => by
        have := (inRow_of_low hSδ hδ1 x' (by rw [hx']; exact hh)).1
        rwa [hs] at this)
      (fun k x₁ hk => exists_of_low hTδ hδ1 k hk h0 hh)
      (fun k y hk => exists_of_low hSδ hδ1 (Fin.cast (congrArg List.length hs.symm) k) hk h0 hh) k
  have hhigh : ∀ h, 1 - δ < h → h ≤ 1 → ∀ k : Fin T.target.length,
      (∀ x₁, InSeg k x₁ → InSeg k (f (x₁, h))) ∧ f ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 ∧
        f ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 := fun h hh h1 k =>
    row_facts_of_points hf hfpos h₁ hpt'
      (fun x hx => (inRow_of_high hTδ hδ1 x (by rw [hx]; exact hh)).1)
      (fun x' hx' => by
        have := (inRow_of_high hSδ hδ1 x' (by rw [hx']; exact hh)).1
        rwa [ht] at this)
      (fun k x₁ hk => exists_of_high hTδ hδ1 k hk hh h1)
      (fun k y hk => exists_of_high hSδ hδ1 (Fin.cast (congrArg List.length ht.symm) k) hk hh h1) k
  have hK' : range T''.toFun = range S.toFun := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hT''x]
      have hIcc := T.mem_Icc x
      by_cases hρp : ρ (T.toFun x).2.2 = 1
      · rw [hmid _ hρp]
        obtain ⟨x', hx'⟩ := h₁ x
        exact ⟨x', hx'⟩
      have hρm := hρmem (T.toFun x).2.2
      rcases hzone _ hρp with hl | hh
      · obtain ⟨⟨k, hk⟩, hy⟩ := inRow_of_low hTδ hδ1 x (by linarith)
        have hin := (hlow _ hIcc.1 (by linarith) k).1 _ hk
        obtain ⟨x', hx'⟩ := exists_of_low hSδ hδ1 (Fin.cast (congrArg List.length hs.symm) k)
          (inSeg_blend hk hin hρm.1 hρm.2) hIcc.1 (by linarith)
        refine ⟨x', ?_⟩
        rw [hx']
        show _ = (B ((T.toFun x).1, (T.toFun x).2.2), (T.toFun x).2.1, (T.toFun x).2.2)
        rw [hy]
      · obtain ⟨⟨k, hk⟩, hy⟩ := inRow_of_high hTδ hδ1 x (by linarith)
        have hin := (hhigh _ (by linarith) hIcc.2 k).1 _ hk
        obtain ⟨x', hx'⟩ := exists_of_high hSδ hδ1 (Fin.cast (congrArg List.length ht.symm) k)
          (inSeg_blend hk hin hρm.1 hρm.2) (by linarith) hIcc.2
        refine ⟨x', ?_⟩
        rw [hx']
        show _ = (B ((T.toFun x).1, (T.toFun x).2.2), (T.toFun x).2.1, (T.toFun x).2.2)
        rw [hy]
    · rintro _ ⟨x', rfl⟩
      obtain ⟨x, hx⟩ := hpt' x'
      rw [hx]
      have hIcc := T.mem_Icc x
      by_cases hρp : ρ (T.toFun x).2.2 = 1
      · exact ⟨x, (hT''x x).trans (hmid _ hρp)⟩
      set h := (T.toFun x).2.2 with hhdef
      have hρm := hρmem h
      have hBc : Continuous fun z => B (z, h) :=
        hB.continuous.comp (continuous_id.prodMk continuous_const)
      have key : ∀ (k : ℕ), InSeg k (T.toFun x).1 → InSeg k (f ((T.toFun x).1, h)) →
          B ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 → B ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 →
          ∃ z, InSeg k z ∧ B (z, h) = f ((T.toFun x).1, h) := fun k _ hin hl hr => by
        obtain ⟨z, hz, hBz⟩ := intermediate_value_Icc
          (show (k : ℝ) - 1 / 4 ≤ k + 1 / 4 by linarith) hBc.continuousOn
          (show f ((T.toFun x).1, h) ∈ Icc (B ((k : ℝ) - 1 / 4, h)) (B ((k : ℝ) + 1 / 4, h)) by
            rw [hl, hr]
            exact hin)
        exact ⟨z, hz, hBz⟩
      rcases hzone _ hρp with hl | hh
      · obtain ⟨⟨k, hk⟩, hy⟩ := inRow_of_low hTδ hδ1 x (by linarith)
        obtain ⟨hin, hfl, hfr⟩ := hlow _ hIcc.1 (by linarith) k
        obtain ⟨z, hz, hBz⟩ := key k hk (hin _ hk)
          (by show (1 - ρ h) * _ + ρ h * f _ = _; rw [hfl]; ring)
          (by show (1 - ρ h) * _ + ρ h * f _ = _; rw [hfr]; ring)
        obtain ⟨x'', hx''⟩ := exists_of_low hTδ hδ1 k hz hIcc.1 (by linarith)
        refine ⟨x'', (hT''x x'').trans ?_⟩
        rw [hx'']
        show (B (z, h), 0, h) = (f ((T.toFun x).1, h), (T.toFun x).2.1, h)
        rw [hBz, hy]
      · obtain ⟨⟨k, hk⟩, hy⟩ := inRow_of_high hTδ hδ1 x (by linarith)
        obtain ⟨hin, hfl, hfr⟩ := hhigh _ (by linarith) hIcc.2 k
        obtain ⟨z, hz, hBz⟩ := key k hk (hin _ hk)
          (by show (1 - ρ h) * _ + ρ h * f _ = _; rw [hfl]; ring)
          (by show (1 - ρ h) * _ + ρ h * f _ = _; rw [hfr]; ring)
        obtain ⟨x'', hx''⟩ := exists_of_high hTδ hδ1 k hz (by linarith) hIcc.2
        refine ⟨x'', (hT''x x'').trans ?_⟩
        rw [hx'']
        show (B (z, h), 0, h) = (f ((T.toFun x).1, h), (T.toFun x).2.1, h)
        rw [hBz, hy]
  have hann' : ∀ j q, ρ (T.toFun (.inr (j, q))).2.2 = 1 := fun j q => by
    have hmem : δ ≤ (T.toFun (.inr (j, q))).2.2 ∧ (T.toFun (.inr (j, q))).2.2 ≤ 1 - δ := by
      by_contra hc
      have : (T.toFun (.inr (j, q))).2.2 < δ ∨ 1 - δ < (T.toFun (.inr (j, q))).2.2 := by
        rcases not_and_or.1 hc with h' | h'
        · exact Or.inl (lt_of_not_ge h')
        · exact Or.inr (lt_of_not_ge h')
      obtain ⟨b, e, t, s, -, hx⟩ := hTδ.2.2 _ this
      cases hx
    exact hρone _ (by linarith [hmem.1]) (by linarith [hmem.2])
  have hcompmid : ∀ c : Fin T.bands ⊕ Fin T.annuli, ∃ x, compOf x = c ∧
      ρ (T.toFun x).2.2 = 1 := by
    rintro (b | j)
    · set t₀ : I := ⟨3 * δ / 4, by linarith, by linarith⟩
      have ht₀ : |(t₀ : ℝ) - (if false then 1 else 0)| = 3 * δ / 4 := by
        simp only [Bool.false_eq_true, if_false, sub_zero, t₀]
        exact abs_of_nonneg (by linarith)
      refine ⟨.inl (b, t₀, 0), rfl, ?_⟩
      rcases height_of_near hTδ (b := b) (e := false) (t := t₀) (s := 0) (by rw [ht₀]; linarith)
        with hh | hh <;> rw [hh, ht₀] <;> exact hρone _ (by linarith) (by linarith)
    · exact ⟨.inr (j, 1, 0), rfl, hann' j _⟩
  have hlab : ∀ c, S.label (Sum.map (bandEquiv hK') (annulusEquiv hK') c) = T''.label c := by
    intro c
    obtain ⟨x, hxc, hxρ⟩ := hcompmid c
    obtain ⟨x', hx', hl⟩ := hpt x
    have hpt : S.toFun x' = T''.toFun x := hx'.trans ((hmid _ hxρ).symm.trans (hT''x x).symm)
    have h1 : S.toFun x' ∈ compImage S (compOf x') := mem_compImage_compOf S x'
    have h2 : S.toFun x' ∈ compImage S (Sum.map (bandEquiv hK') (annulusEquiv hK') c) := by
      rw [← compImage_sumMap hK' c, hpt, ← hxc]
      exact mem_compImage_compOf T'' x
    have hcc : compOf x' = Sum.map (bandEquiv hK') (annulusEquiv hK') c := by
      by_contra hne
      exact Set.disjoint_left.1 (disjoint_compImage S hne) h1 h2
    rw [← hcc, hl, hxc]
    rfl
  have hcl : ∀ (j : Fin T''.annuli) (ρ' : Circle × I ≃ₜ Circle × I),
      (∀ q, T''.toFun (.inr (j, q)) = S.toFun (.inr (annulusEquiv hK' j, ρ' q))) →
        AnnulusClause ρ' := fun j ρ' hρ' =>
    hclause j (annulusEquiv hK' j) ρ' fun q =>
      ((hmid _ (hann' j q)).symm.trans (hT''x _).symm).trans (hρ' q)
  exact isotopic_trans h1 (isotopic_of_range_eq_clause hs.symm ht.symm hK' hlab hcl)

end TangleStacking
