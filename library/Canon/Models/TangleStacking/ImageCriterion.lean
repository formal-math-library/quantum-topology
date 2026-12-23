import Canon.Models.TangleStacking.StackingUnique

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Every forward flag on an annulus of `T` is a finite concatenation of flags of `T'` (its pieces
over a subdivision of `[0, 1]`). -/
def AnnuliRefine (T T' : RibbonTangle Lab) : Prop :=
  ∀ (j : Fin T.annuli), ∀ q ∈ T.flagsOf (.inr j), ∃ (n : ℕ) (u : Fin (n + 2) → I), Monotone u ∧
    u 0 = 0 ∧ u (Fin.last _) = 1 ∧ ∀ i : Fin (n + 1),
      (fun v : I => q.1 (projIcc 0 1 zero_le_one ((1 - v) * u i.castSucc + v * u i.succ)), q.2) ∈
        ⋃ c, T'.flagsOf c

/-- Two tangles assembled from the same flags refine each other on annuli. -/
theorem annuliRefine_of_isAssembledFrom {T T' : RibbonTangle Lab}
    {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} (h : T.IsAssembledFrom F) (h' : T'.IsAssembledFrom F) :
    AnnuliRefine T T' := fun j q hq => by
  obtain ⟨n, u, hu, h0, h1, hp⟩ := h.2 q (mem_iUnion.2 ⟨_, hq⟩)
  exact ⟨n, u, hu, h0, h1, fun i => h'.1 (hp i)⟩

/-- A tangle without annuli refines every tangle on annuli. -/
theorem annuliRefine_of_annuli_eq_zero {T : RibbonTangle Lab} (ha : T.annuli = 0)
    (T' : RibbonTangle Lab) : AnnuliRefine T T' := fun j => Fin.elim0 (ha ▸ j)

/-- A forward path of `T` on an annulus, carried by the reparametrisation `ρ` to the
corresponding annulus of a tangle `T'` that it refines on annuli, is piecewise a forward path of
`T'`. -/
theorem pieces_of_forward_of_refine {T T' : RibbonTangle Lab} (h : AnnuliRefine T T')
    {j : Fin T.annuli} {j' : Fin T'.annuli} {ρ : Circle × I ≃ₜ Circle × I}
    (hρ : ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (j', ρ q))) {θ : C(I, ℝ)} {s : C(I, I)}
    (hθ : Monotone θ) (hs : Monotone s) :
    ∃ (n : ℕ) (u : Fin (n + 2) → I), Monotone u ∧ u 0 = 0 ∧ u (Fin.last _) = 1 ∧
      ∀ i : Fin (n + 1), ∃ (θ' : C(I, ℝ)) (s' : C(I, I)), Monotone θ' ∧ Monotone s' ∧
        ∀ v : I, ρ (Circle.exp (θ (pieceParam (u i.castSucc) (u i.succ) v)),
          s (pieceParam (u i.castSucc) (u i.succ) v)) = (Circle.exp (θ' v), s' v) := by
  set γ : I → (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I) :=
    fun w => .inr (j, Circle.exp (θ w), s w)
  have hγ : γ ∈ forwardPaths (.inr j) := ⟨θ, s, hθ, hs, rfl⟩
  have hq : (T.toFun ∘ γ, T.label (.inr j)) ∈ T.flagsOf (.inr j) := ⟨γ, hγ, rfl⟩
  obtain ⟨n, u, hu, h0, h1, hpieces⟩ := h j _ hq
  refine ⟨n, u, hu, h0, h1, fun i => ?_⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hpieces i)
  obtain ⟨γ', hγ', hq'⟩ := hc
  have hpt : ∀ v : I, T'.toFun (.inr (j', ρ (Circle.exp (θ (pieceParam (u i.castSucc)
      (u i.succ) v)), s (pieceParam (u i.castSucc) (u i.succ) v)))) = T'.toFun (γ' v) := by
    intro v
    have := congrFun (congrArg Prod.fst hq') v
    rw [← hρ]
    exact this
  rcases c with b | j''
  · exfalso
    obtain ⟨t, s'', -, -, rfl⟩ := hγ'
    have := T'.isEmbedding.injective (hpt 0)
    cases this
  · obtain ⟨θ', s', hθ', hs', rfl⟩ := hγ'
    refine ⟨θ', s', hθ', hs', fun v => ?_⟩
    have := T'.isEmbedding.injective (hpt v)
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    exact this.2

section Side

variable {T T' : RibbonTangle Lab} (h : AnnuliRefine T T') {j : Fin T.annuli}
  {j' : Fin T'.annuli} {ρ : Circle × I ≃ₜ Circle × I}
  (hρ : ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (j', ρ q)))
include h hρ

/-- Along a forward path of `T` on the annulus, the side coordinate after `ρ` is monotone. -/
theorem side_monotone_of_refine {θ : C(I, ℝ)} {s : C(I, I)} (hθ : Monotone θ)
    (hs : Monotone s) : Monotone fun w => ((ρ (Circle.exp (θ w), s w)).2 : ℝ) := by
  obtain ⟨n, u, hu, h0, h1, hp⟩ := pieces_of_forward_of_refine h hρ hθ hs
  refine monotone_of_pieces u hu h0 h1 _ fun i => ?_
  obtain ⟨θ', s', -, hs', heq⟩ := hp i
  intro v v' hvv'
  simp only [heq]
  exact hs' hvv'

/-- On every level circle the side coordinate after `ρ` is constant. -/
theorem side_const_of_refine (s₀ : I) (z z' : Circle) : (ρ (z, s₀)).2 = (ρ (z', s₀)).2 := by
  have hpi := Real.pi_pos
  set a := Complex.arg (z : ℂ)
  set a' := Complex.arg (z' : ℂ)
  have hθ : Monotone (fun w : I => a + 2 * Real.pi * (w : ℝ)) := fun w w' hww' => by
    have : (w : ℝ) ≤ w' := hww'
    nlinarith
  have hm := side_monotone_of_refine h hρ
    (θ := ⟨fun w : I => a + 2 * Real.pi * (w : ℝ), by fun_prop⟩)
    (s := ContinuousMap.const I s₀) hθ monotone_const
  have hz : Circle.exp a = z := Circle.exp_arg z
  have hz1 : Circle.exp (a + 2 * Real.pi * ((1 : I) : ℝ)) = z := by
    rw [Set.Icc.coe_one, mul_one, Circle.exp_add_two_pi, hz]
  have hz0 : Circle.exp (a + 2 * Real.pi * ((0 : I) : ℝ)) = z := by
    rw [Set.Icc.coe_zero, mul_zero, add_zero, hz]
  have hconst : ∀ w : I, (ρ (Circle.exp (a + 2 * Real.pi * (w : ℝ)), s₀)).2 = (ρ (z, s₀)).2 := by
    intro w
    have h0w := hm (show (0 : I) ≤ w from w.2.1)
    have hw1 := hm (show w ≤ (1 : I) from w.2.2)
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, hz0, hz1] at h0w hw1
    exact Subtype.ext (le_antisymm hw1 h0w)
  have ha := Complex.neg_pi_lt_arg (z : ℂ)
  have ha' := Complex.arg_le_pi (z : ℂ)
  have hb := Complex.neg_pi_lt_arg (z' : ℂ)
  have hb' := Complex.arg_le_pi (z' : ℂ)
  by_cases hd : a ≤ a'
  · have hw0 : 0 ≤ (a' - a) / (2 * Real.pi) := div_nonneg (by linarith) (by linarith)
    have hw1 : (a' - a) / (2 * Real.pi) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have := hconst ⟨_, hw0, hw1⟩
    have he : a + 2 * Real.pi * ((a' - a) / (2 * Real.pi)) = a' := by field_simp; ring
    simp only [he] at this
    rw [← this, Circle.exp_arg]
  · have hw0 : 0 ≤ (a' - a + 2 * Real.pi) / (2 * Real.pi) :=
      div_nonneg (by linarith) (by linarith)
    have hw1 : (a' - a + 2 * Real.pi) / (2 * Real.pi) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith)
    have := hconst ⟨_, hw0, hw1⟩
    have he : a + 2 * Real.pi * ((a' - a + 2 * Real.pi) / (2 * Real.pi)) = a' + 2 * Real.pi := by
      field_simp; ring
    simp only [he, Circle.exp_add_two_pi] at this
    rw [← this, Circle.exp_arg]

/-- The reparametrisation keeps the side `s = 0`. -/
theorem side_zero_of_refine (z : Circle) : (ρ (z, 0)).2 = 0 := by
  have hm := side_monotone_of_refine h hρ (θ := ContinuousMap.const I 0)
    (s := ContinuousMap.id I) monotone_const monotone_id
  obtain ⟨q, hq⟩ := ρ.surjective (1, 0)
  have h1 : (ρ q).2 = (ρ (1, q.2)).2 := side_const_of_refine h hρ q.2 q.1 1
  have h2 : ((ρ (1, 0)).2 : ℝ) ≤ (ρ (1, q.2)).2 := by
    have := hm (show (0 : I) ≤ q.2 from q.2.2.1)
    simpa [Circle.exp_zero] using this
  rw [← h1, hq] at h2
  rw [side_const_of_refine h hρ 0 z 1]
  exact Subtype.ext (le_antisymm h2 (ρ (1, 0)).2.2.1)

/-- Any continuous angle lift `Θ` of the reparametrisation is monotone along every level loop. -/
theorem lift_monotone_of_refine (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) (s₀ : I) :
    Monotone fun w : I => Θ (2 * Real.pi * (w : ℝ), s₀) := by
  have hθ : Monotone (fun w : I => 2 * Real.pi * (w : ℝ)) := fun w w' hww' => by
    have : (w : ℝ) ≤ w' := hww'
    have := Real.pi_pos
    nlinarith
  obtain ⟨n, u, hu, h0, h1, hp⟩ := pieces_of_forward_of_refine h hρ
    (θ := ⟨fun w : I => 2 * Real.pi * (w : ℝ), by fun_prop⟩) (s := ContinuousMap.const I s₀)
    hθ monotone_const
  refine monotone_of_pieces u hu h0 h1 _ fun i => ?_
  obtain ⟨θ', s', hθ', -, heq⟩ := hp i
  set pw := pieceParam (u i.castSucc) (u i.succ)
  have hpw : Continuous pw := by
    show Continuous fun v : I => projIcc (0 : ℝ) 1 zero_le_one
      ((1 - (v : ℝ)) * (u i.castSucc : ℝ) + (v : ℝ) * (u i.succ : ℝ))
    exact continuous_projIcc.comp (by fun_prop)
  have hZ : ∀ v : I, ∃ k : ℤ, Θ (2 * Real.pi * (pw v : ℝ), s₀) - θ' v = k * (2 * Real.pi) := by
    intro v
    have h1 := hΘ (2 * Real.pi * (pw v : ℝ)) s₀
    have h2 := congrArg Prod.fst (heq v)
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply] at h2
    rw [h2] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1.symm
    exact ⟨m, by rw [hm]; ring⟩
  have hD : Continuous fun v : I => Θ (2 * Real.pi * (pw v : ℝ), s₀) - θ' v := by
    have : Continuous fun v : I => ((2 * Real.pi * (pw v : ℝ)), s₀) :=
      (continuous_const.mul (continuous_subtype_val.comp hpw)).prodMk continuous_const
    exact (Θ.continuous.comp this).sub θ'.continuous
  intro v v' hvv'
  have e1 := eq_of_forall_mem hD hZ v 0
  have e2 := eq_of_forall_mem hD hZ v' 0
  have := hθ' hvv'
  show Θ (2 * Real.pi * (pw v : ℝ), s₀) ≤ Θ (2 * Real.pi * (pw v' : ℝ), s₀)
  linarith

/-- The angle lift turns exactly once along every level loop. -/
theorem lift_turns_once_of_refine (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) (s₀ : I) :
    Θ (2 * Real.pi, s₀) = Θ (0, s₀) + 2 * Real.pi := by
  have hpi := Real.pi_pos
  have hmono := lift_monotone_of_refine h hρ Θ hΘ s₀
  have h01 := hmono (show (0 : I) ≤ 1 from zero_le_one)
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one] at h01
  obtain ⟨d, hd⟩ : ∃ d : ℤ, Θ (2 * Real.pi, s₀) = Θ (0, s₀) + d * (2 * Real.pi) := by
    have e := hΘ (2 * Real.pi) s₀
    rw [Circle.exp_two_pi, ← Circle.exp_zero, hΘ] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.symm
    exact ⟨m, hm⟩
  have hpt : ∀ x y : ℝ, Circle.exp (Θ (x, s₀)) = Circle.exp (Θ (y, s₀)) →
      Circle.exp x = Circle.exp y := by
    intro x y hxy
    have e : ρ (Circle.exp x, s₀) = ρ (Circle.exp y, s₀) :=
      Prod.ext (by rw [hΘ, hΘ, hxy]) (side_const_of_refine h hρ s₀ _ _)
    exact congrArg Prod.fst (ρ.injective e)
  have hd0 : 0 ≤ d := by
    have : (0 : ℝ) ≤ d * (2 * Real.pi) := by linarith
    have : (0 : ℝ) ≤ d := nonneg_of_mul_nonneg_left this (by linarith)
    exact_mod_cast this
  rcases lt_trichotomy d 1 with hlt | heq | hgt
  · have hd0' : d = 0 := by omega
    subst hd0'
    have hmid := hmono (show (0 : I) ≤ ⟨1 / 2, by norm_num, by norm_num⟩ from by
      show (0 : ℝ) ≤ 1 / 2; norm_num)
    have hmid' := hmono (show (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≤ 1 from by
      show (1 / 2 : ℝ) ≤ 1; norm_num)
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one] at hmid hmid'
    have heqΘ : Θ (2 * Real.pi * (1 / 2), s₀) = Θ (0, s₀) := by
      simp only [Int.cast_zero, zero_mul, add_zero] at hd
      linarith
    have := hpt _ _ (congrArg Circle.exp heqΘ)
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring] at this
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this
    have h1 : (1 : ℝ) = 2 * m := by nlinarith
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega
  · rw [hd, heq]
    simp
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have hc : ContinuousOn (fun x : ℝ => Θ (x, s₀)) (Icc 0 (2 * Real.pi)) :=
      (by fun_prop : Continuous fun x : ℝ => Θ (x, s₀)).continuousOn
    obtain ⟨x, hx, hxΘ⟩ := intermediate_value_Icc (by linarith) hc
      (show Θ (0, s₀) + 2 * Real.pi ∈ Icc (Θ (0, s₀)) (Θ (2 * Real.pi, s₀)) from
        ⟨by linarith, by rw [hd]; nlinarith⟩)
    have e : Circle.exp (Θ (x, s₀)) = Circle.exp (Θ (0, s₀)) := by
      simp only at hxΘ
      rw [hxΘ, Circle.exp_add_two_pi]
    have := hpt _ _ e
    rw [Circle.exp_zero, Circle.exp_eq_one] at this
    obtain ⟨m, hm⟩ := this
    have hm0 : (0 : ℝ) ≤ m := by
      have : (0 : ℝ) ≤ m * (2 * Real.pi) := hm ▸ hx.1
      exact nonneg_of_mul_nonneg_left this (by linarith)
    have hm1 : (m : ℝ) ≤ 1 := by
      have : m * (2 * Real.pi) ≤ 1 * (2 * Real.pi) := by rw [← hm]; linarith [hx.2]
      exact le_of_mul_le_mul_right this (by linarith)
    have hm0' : 0 ≤ m := by exact_mod_cast hm0
    have hm1' : m ≤ 1 := by exact_mod_cast hm1
    interval_cases m
    · simp only [Int.cast_zero, zero_mul] at hm
      simp only at hxΘ
      rw [hm] at hxΘ
      linarith
    · simp only [Int.cast_one, one_mul] at hm
      simp only at hxΘ
      rw [hm, hd] at hxΘ
      nlinarith

/-- The annulus clause of isotopy for a reparametrisation between corresponding annuli. -/
theorem annulus_reparam_clause_of_refine :
    (∀ z, (ρ (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
      (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
      ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi := by
  obtain ⟨Θ, hΘ⟩ := exists_angle_lift ρ
  exact ⟨side_zero_of_refine h hρ, Θ, hΘ, lift_turns_once_of_refine h hρ Θ hΘ⟩

end Side

/-- If every labelled point of `T` is a labelled point of `T'` and the two tangles have the same
points, corresponding components carry the same label. -/
theorem label_sumMap_of_range_eq {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun)
    (hl : ∀ x, ∃ x', T'.toFun x' = T.toFun x ∧ T'.label (compOf x') = T.label (compOf x))
    (c : Fin T.bands ⊕ Fin T.annuli) :
    T'.label (Sum.map (bandEquiv hK) (annulusEquiv hK) c) = T.label c := by
  obtain ⟨y, hy⟩ := compImage_nonempty T c
  obtain ⟨x, hxc, rfl⟩ := exists_of_mem_compImage hy
  obtain ⟨x', hx', hlx⟩ := hl x
  have h1 : T'.toFun x' ∈ compImage T' (compOf x') := mem_compImage_compOf T' x'
  have h2 : T'.toFun x' ∈ compImage T' (Sum.map (bandEquiv hK) (annulusEquiv hK) c) := by
    rw [← compImage_sumMap hK c, hx']
    exact hy
  have hcc : compOf x' = Sum.map (bandEquiv hK) (annulusEquiv hK) c := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_compImage T' hne) h1 h2
  rw [← hcc, hlx, hxc]

/-- The criterion: two tangles with the same ends and the same points, such that every labelled
point of the first is a labelled point of the second and every forward annulus flag of the first
is a concatenation of flags of the second, are isotopic by the constant isotopy. -/
theorem isotopic_of_range_eqU {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun)
    (hl : ∀ x, ∃ x', T'.toFun x' = T.toFun x ∧ T'.label (compOf x') = T.label (compOf x))
    (ha : AnnuliRefine T T') (hs : T.source = T'.source) (ht : T.target = T'.target) :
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
  choose ρa hra using hρa
  exact ⟨hs, ht, Prod.snd, bandEquiv hK, annulusEquiv hK, ρb, ρa, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, label_sumMap_of_range_eq hK hl,
    fun b p => (hb b p).symm ▸ rfl, fun j q => (hra j q).symm ▸ rfl,
    fun j => annulus_reparam_clause_of_refine ha (hra j)⟩

end TangleStacking
