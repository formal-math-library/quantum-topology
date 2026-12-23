/-
A bound on the orbits of prongs by the number of generators of the deck group.
-/
import Canon.Lemmas.StandardForms.CurveGraph.ProngBound.Values

/-!
# Counting prongs

Let `N` prongs represent the orbits and let the deck group have `r` generators.  A choice
`w : κ → ZMod 2` with an even number of prongs used has an invariant staircase and a side function.
The signs of this function under the generators and, up to the identifications made by the
returns, its values beside the intervals of a transversal determine the prongs used; at most
`2 ^ (N / 3)` choices use the same prongs.  So `N - 1 ≤ r + (N + 6) / 2 + N / 3`.

* `StandardForms.CurveGraph.card_quotient_mul_le`.
* `StandardForms.CurveGraph.card_le_of_isProngBasis`: at most `6 r + 24` of them.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

/-- A partition into classes of at least `c` members has at most `|V| / c` classes. -/
theorem card_quotient_mul_le {V : Type*} [Finite V] (r : Setoid V) (c : ℕ)
    (h : ∀ v, ∃ s : Finset V, c ≤ s.card ∧ ∀ u ∈ s, r u v) :
    Nat.card (Quotient r) * c ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (Quotient r)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm]
  refine Finset.mul_card_image_le_card_of_maps_to (f := fun v => Quotient.mk r v)
    (fun v _ => Finset.mem_univ _) c fun b _ => ?_
  induction b using Quotient.inductionOn with
  | h v =>
    obtain ⟨s, hs, hsv⟩ := h v
    exact hs.trans (Finset.card_le_card fun u hu =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Quotient.sound (hsv u hu)⟩)

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  [T2Space X]

variable [ContinuousConstSMul G X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

namespace Frame

variable {κ : Type*} [Finite κ] {Φ : Frame D κ} {τ : Turns D Φ.p} {δ s : ℝ}

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X] [T2Space X] in
/-- The turns divide the prongs at singular points into at most a third as many classes, and the
choices with the prongs used prescribed differ on these classes only. -/
theorem card_bdry_fiber_le [Fintype κ] [DecidableEq κ] :
    ∃ m, 3 * m ≤ Nat.card κ ∧ ∀ w : κ → ZMod 2,
      (Finset.univ.filter fun w' => ∀ a, Φ.bdry τ w' a = Φ.bdry τ w a).card ≤ 2 ^ m := by
  classical
  let I := {a : κ // D.point (τ.star a) ≠ none}
  let nx : I → I := fun a => ⟨τ.next a.1, mt (τ.point_next a.1).1 a.2⟩
  let cyc : Setoid I := Relation.EqvGen.setoid fun a b => nx a = b
  refine ⟨Nat.card (Quotient cyc), ?_, fun w => ?_⟩
  · rw [mul_comm]
    refine le_trans (card_quotient_mul_le cyc 3 fun a => ⟨{a, nx a, nx (nx a)}, le_of_eq ?_, ?_⟩)
      (Finite.card_subtype_le _)
    · obtain ⟨n1, n2⟩ := τ.next_ne a.1 a.2
      obtain ⟨n3, -⟩ := τ.next_ne (nx a).1 (nx a).2
      symm
      rw [Finset.card_eq_three]
      exact ⟨a, nx a, nx (nx a), fun e => n1 (congrArg Subtype.val e).symm,
        fun e => n2 (congrArg Subtype.val e).symm, fun e => n3 (congrArg Subtype.val e).symm, rfl⟩
    · intro b hb
      have s1 : cyc (nx a) a := Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact s1
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl)) s1
  have := Fintype.ofFinite (Quotient cyc)
  have hadd : ∀ z : ZMod 2, z + z = 0 := by decide
  have hconst : ∀ w' : κ → ZMod 2, (∀ a, Φ.bdry τ w' a = Φ.bdry τ w a) →
      ∀ a b, cyc a b → (w' + w) a.1 = (w' + w) b.1 := by
    intro w' hw' a b hab
    induction hab with
    | rel a b e =>
      subst e
      have h0 := bdry_add Φ τ w' w (τ.next a.1)
      rw [hw', hadd, bdry, if_neg (mt (τ.point_next a.1).1 a.2)] at h0
      rw [show (Equiv.ofBijective τ.next τ.bijective).symm (τ.next a.1) = a.1 from
        (Equiv.ofBijective τ.next τ.bijective).symm_apply_apply a.1] at h0
      show (w' + w) a.1 = (w' + w) (τ.next a.1)
      linear_combination h0 - hadd ((w' + w) (τ.next a.1))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  rw [show 2 ^ Nat.card (Quotient cyc) = (Finset.univ : Finset (Quotient cyc → ZMod 2)).card
    by simp]
  refine Finset.card_le_card_of_injOn (fun w' q => (w' + w) q.out.1)
    (fun _ _ => Finset.mem_univ _) fun w₁ h₁ w₂ h₂ e => funext fun a => ?_
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at h₁ h₂
  by_cases hca : D.point (τ.star a) = none
  · simpa [bdry, hca] using (h₁ a).trans (h₂ a).symm
  · have key : ∀ w', (∀ a, Φ.bdry τ w' a = Φ.bdry τ w a) →
        (w' + w) a = (w' + w) (Quotient.mk cyc ⟨a, hca⟩).out.1 := fun w' hw' =>
      hconst w' hw' ⟨a, hca⟩ _ (Relation.EqvGen.symm _ _ (Quotient.mk_out (s := cyc) ⟨a, hca⟩))
    exact add_right_cancel (((key w₁ h₁).trans (congrFun e _)).trans (key w₂ h₂).symm)

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X] [T2Space X]
  [Finite κ] in
/-- Half of all choices, at least, use an even number of prongs. -/
theorem two_pow_le_card_even [Fintype κ] [DecidableEq κ] :
    2 ^ Nat.card κ ≤
      2 * (Finset.univ.filter fun w : κ → ZMod 2 => ∑ a, Φ.bdry τ w a = 0).card := by
  let L : (κ → ZMod 2) → ZMod 2 := fun w => ∑ a, Φ.bdry τ w a
  have hadd : ∀ z : ZMod 2, z + z = 0 := by decide
  have hWc : ∀ z, (Finset.univ.filter fun w => L w = z).card ≤
      (Finset.univ.filter fun w => L w = 0).card := by
    intro z
    rcases (Finset.univ.filter fun w => L w = z).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
    · simp [h0]
    refine Finset.card_le_card_of_injOn (fun w => w + w₀) (fun w hw => ?_)
      (add_left_injective w₀).injOn
    simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_univ, true_and] at hw ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
    simp only [L, bdry_add, Finset.sum_add_distrib] at hw hw₀ ⊢
    rw [hw, hw₀, hadd]
  calc 2 ^ Nat.card κ = (Finset.univ : Finset (κ → ZMod 2)).card := by simp
    _ = ∑ z : ZMod 2, (Finset.univ.filter fun w => L w = z).card :=
      Finset.card_eq_sum_card_fiberwise fun w _ => Finset.mem_univ _
    _ ≤ ∑ _z : ZMod 2, (Finset.univ.filter fun w => L w = 0).card :=
      Finset.sum_le_sum fun z _ => hWc z
    _ = 2 * (Finset.univ.filter fun w => L w = 0).card := by simp

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X] in
/-- **The values beside the transversal determine the prongs used.** -/
theorem IsApart.bdry_eq_of_probe_eq (hδ : Φ.IsApart δ s) (hns : D.NoSaddle)
    {w w' : κ → ZMod 2} {f f' : X → ℤˣ}
    (hf : D.IsSideOn (Φ.pieces τ δ w) (Φ.lengths τ δ w) f univ)
    (hf' : D.IsSideOn (Φ.pieces τ δ w') (Φ.lengths τ δ w') f' univ)
    (h : ∀ σ, ∀ y ∈ Ioo 0 Φ.ε, y ∉ Φ.cuts σ → f (Φ.probe σ y) = f' (Φ.probe σ y)) (a : κ) :
    Φ.bdry τ w a = Φ.bdry τ w' a := by
  classical
  have hfin := Φ.finite_cuts (Φ.side a)
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < Φ.height a ∧ η < Φ.ε - Φ.height a ∧
      ∀ d ∈ Φ.cuts (Φ.side a), d ≠ Φ.height a → η < |d - Φ.height a| := by
    refine ((eventually_lt_nhds (Φ.height_mem a).1).filter_mono nhdsWithin_le_nhds).and
      (((eventually_lt_nhds (sub_pos.2 (Φ.height_mem a).2)).filter_mono nhdsWithin_le_nhds).and
        ?_)
    refine (eventually_all_finite hfin).2 fun d hd => ?_
    by_cases hda : d = Φ.height a
    · exact Eventually.of_forall fun η h => absurd hda h
    · exact ((eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hda))).filter_mono
        nhdsWithin_le_nhds).mono fun η h _ => h
  obtain ⟨η, ⟨h1, h2, h3⟩, hη0⟩ := (hev.and self_mem_nhdsWithin).exists
  set y := Φ.height a - η
  set y' := Φ.height a + η
  have hη : 0 < η := hη0
  have hy : y ∈ Ioo 0 Φ.ε := ⟨by linarith, by linarith [(Φ.height_mem a).2]⟩
  have hy' : y' ∈ Ioo 0 Φ.ε := ⟨by linarith [(Φ.height_mem a).1], by linarith⟩
  have honly : ∀ d ∈ Icc y y', d ∈ Φ.cuts (Φ.side a) → d = Φ.height a := fun d hd hdc => by
    by_contra hne
    exact (h3 d hdc hne).not_ge (abs_le.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩)
  have hyc : y ∉ Φ.cuts (Φ.side a) := fun hm => by
    linarith [honly y ⟨le_rfl, by linarith⟩ hm]
  have hyc' : y' ∉ Φ.cuts (Φ.side a) := fun hm => by
    linarith [honly y' ⟨by linarith, le_rfl⟩ hm]
  -- no other prong arrives at the height of `a`
  have hsolo : ∀ d ∈ Icc y y', ∀ b, Φ.side b = Φ.side a → Φ.height b = d → b = a := by
    intro d hd b hb hbd
    have hd' := honly d hd (Or.inl ⟨b, hb, hbd⟩)
    have hε := Φ.isTransversal.pos
    have hsmall : ∀ z, Φ.ε / 4 < Φ.len z := fun z => by linarith [(Φ.arrive_eq hns z).1]
    have habs : |Φ.ε / 4| ≤ Φ.ε := by rw [abs_of_pos (by linarith)]; linarith
    have e : Φ.p b (Φ.len b - Φ.ε / 4) = Φ.p a (Φ.len a - Φ.ε / 4) := by
      rw [(Φ.arrive_eq hns b).2 _ habs, (Φ.arrive_eq hns a).2 _ habs, hb, hbd, hd']
    obtain ⟨e1, -⟩ := hprong_eqOn_of_meet hns (Φ.basis.1 b) (Φ.basis.1 a)
      (sub_pos.2 (hsmall b)) (sub_pos.2 (hsmall a)) e
    rw [e1] at e
    exact Φ.basis.2.2 b a 1 _ (sub_pos.2 (hsmall a)) (by rw [one_smul]; exact e)
  have hflip : ∀ {z : κ → ZMod 2} {g : X → ℤˣ},
      D.IsSideOn (Φ.pieces τ δ z) (Φ.lengths τ δ z) g univ →
      (g (Φ.probe (Φ.side a) y') = g (Φ.probe (Φ.side a) y) ↔ Φ.bdry τ z a ≠ 1) := by
    intro z g hg
    constructor
    · intro e h1
      rw [hδ.probe_flip hns hg (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hy')
        (by linarith) (by linarith) h1 hsolo] at e
      rcases Int.units_eq_one_or (g (Φ.probe (Φ.side a) y)) with h | h <;> simp [h] at e
    · intro hne
      refine hδ.probe_eq hns hg (Ioo_subset_Icc_self hy') (Ioo_subset_Icc_self hy) ?_
      intro d hd b hb hsb hhb
      rw [uIcc_comm, uIcc_of_le (show y ≤ y' by linarith)] at hd
      exact hne (hsolo d hd b hsb hhb ▸ hb)
  have h4 := hflip hf
  rw [h _ y hy hyc, h _ y' hy' hyc', hflip hf'] at h4
  generalize Φ.bdry τ w a = x at h4
  generalize Φ.bdry τ w' a = x' at h4
  revert x x'
  decide

omit [ContinuousConstSMul G X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Room for the turns.** Some radius of turns keeps off the rectangle around the transversal and
off finitely many returns. -/
theorem exists_isApart {V : Type*} [Finite V] {σ σ' : V → ℤˣ} {t u T : V → ℝ} {h : V → ℝ → X}
    {γ : V → G} (hR : ∀ v, IsReturn D Φ.F Φ.ε (σ v) (t v) (h v) (T v) (γ v) (σ' v) (u v)) :
    ∃ δ s, Φ.IsApart δ s ∧ ∀ v, ∀ c ∈ Icc 0 (T v), D.OutsideStars s (h v c) := by
  have hF := Φ.isTransversal
  set B : Set ℂ := Icc (-Φ.ε) Φ.ε ×ℂ Icc 0 Φ.ε
  set K : Set X := Φ.F '' B ∪ ⋃ v, h v '' Icc 0 (T v)
  have hbox : ∀ z ∈ B, z ∈ square (2 * Φ.ε) := fun z hz => by
    have := hF.mem_square (x := z.re) (abs_le.2 hz.1) hz.2
    rwa [re_add_im] at this
  have hK : IsCompact K := ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    (hF.natural.continuousOn.mono hbox)).union
    (isCompact_iUnion fun v => isCompact_Icc.image_of_continuousOn (hR v).seg.continuousOn)
  obtain ⟨s, hs, -, hout⟩ := exists_outsideStars (D := D) hK (by
    rintro y (⟨z, hz, rfl⟩ | hy)
    · exact point_ne_of_isNatural hF.natural (hbox z hz)
    · obtain ⟨v, c, hc, rfl⟩ := mem_iUnion.1 hy
      exact (hR v).seg.point_ne hc)
  have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 3 * δ < D.radius ∧ (∀ a, 2 * δ < Φ.len a) ∧ 2 * δ < s := by
    have hlim : ∀ c : ℝ, Tendsto (fun δ : ℝ => c * δ) (𝓝[>] 0) (𝓝 0) := fun c =>
      (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds
    exact ((hlim 3).eventually (gt_mem_nhds D.radius_pos)).and
      ((eventually_all.2 fun a => (hlim 2).eventually (gt_mem_nhds (Φ.len_pos a))).and
        ((hlim 2).eventually (gt_mem_nhds hs)))
  obtain ⟨δ, ⟨h1, h2, h3⟩, hδ0⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨δ, s, ⟨⟨hδ0, h1, h2⟩, h3, fun x y hx hy => hout _
    (Or.inl ⟨_, ⟨by simpa using abs_le.1 hx, by simpa using hy⟩, rfl⟩)⟩,
    fun v c hc => hout _ (Or.inr (mem_iUnion.2 ⟨v, c, hc, rfl⟩))⟩

/-- **Few choices share their signs.** The choices with an even number of prongs used are at most
`2 ^ (|S| + c + m)`, with `c` the classes of intervals and `m` those of turns. -/
theorem card_even_le [Fintype κ] [DecidableEq κ] (P : D.IsIrreducible) (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ c m, 2 * c ≤ Nat.card κ + 6 ∧ 3 * m ≤ Nat.card κ ∧
      (Finset.univ.filter fun w : κ → ZMod 2 => ∑ a, Φ.bdry τ w a = 0).card ≤
        2 ^ (c + m) * 2 ^ S.card := by
  classical
  have hns := P.noSaddle
  obtain ⟨hVf, hVc⟩ := Φ.card_intervals_le
  set V := Φ.intervals
  have := hVf.to_subtype
  choose t ht htc hti using fun v : V => v.2
  choose h T γ σ u hR hu using fun v : V => Φ.exists_return P (ht v) (htc v)
  have huc : ∀ v : V, u v ∉ Φ.cuts (σ v) := fun v =>
    Φ.notMem_cuts_of_return hns (hR v) (ht v)
  -- the interval in which the return from an interval ends
  let φ : V → V := fun v => ⟨(σ v, Φ.index (σ v) (u v)), u v, hu v, huc v, rfl⟩
  have hφ : ∀ v, φ v ≠ v := fun v e => by
    refine Φ.index_ne_of_return P (ht v) (htc v) (hR v) (hu v) ?_
    show (φ v).1 = _
    rw [congrArg Subtype.val e, hti v]
  let cls : Setoid V := Relation.EqvGen.setoid fun v v' => φ v = v'
  have := Fintype.ofFinite (Quotient cls)
  obtain ⟨m, hm, hker⟩ := card_bdry_fiber_le (Φ := Φ) (τ := τ)
  refine ⟨Nat.card (Quotient cls), m, ?_, hm, ?_⟩
  · rw [mul_comm]
    refine le_trans (card_quotient_mul_le cls 2 fun v => ⟨{v, φ v}, ?_, ?_⟩)
      (by rw [Nat.card_coe_set_eq]; exact hVc)
    · rw [Finset.card_pair (hφ v).symm]
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl)
  obtain ⟨δ, s, hδ, hout⟩ := exists_isApart (Φ := Φ) hR
  set W : Finset (κ → ZMod 2) := Finset.univ.filter fun w => ∑ a, Φ.bdry τ w a = 0
  choose f hf using fun w : W => hδ.toIsClear.exists_side (τ := τ) (w := (w : κ → ZMod 2)) (by
    simpa using (Finset.mem_filter.1 w.2).2)
  choose c hc using fun (w : W) (g : G) => hδ.toIsClear.exists_sign (hf w) g
  let smp : V → X := fun v => Φ.probe v.1.1 (t v)
  have hoff : ∀ (w : W) (σ : ℤˣ) (y : ℝ), y ∈ Ioo 0 Φ.ε → y ∉ Φ.cuts σ →
      Φ.probe σ y ∉ Φ.staircase τ δ w := fun w σ y hy hyc =>
    hδ.probe_notMem hns (Ioo_subset_Icc_self hy) fun a _ h1 h2 => hyc (Or.inl ⟨a, h1, h2⟩)
  have hsame : ∀ (w : W) (σ : ℤˣ) (y : ℝ) (hy : y ∈ Ioo 0 Φ.ε) (hyc : y ∉ Φ.cuts σ),
      f w (Φ.probe σ y) = f w (smp ⟨(σ, Φ.index σ y), y, hy, hyc, rfl⟩) := fun w σ y hy hyc =>
    hδ.probe_eq hns (hf w) (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self (ht _))
      fun d hd a _ h1 h2 => Φ.notMem_of_index_eq (Φ.finite_cuts σ) hyc
        (htc ⟨(σ, Φ.index σ y), y, hy, hyc, rfl⟩) (hti ⟨(σ, Φ.index σ y), y, hy, hyc, rfl⟩).symm
        hd (Or.inl ⟨a, h1, h2⟩)
  -- two choices with the same signs
  have hinv : ∀ w w' : W, (∀ g ∈ S, c w g = c w' g) → ∀ g : G, ∀ x,
      x ∉ Φ.staircase τ δ w → x ∉ Φ.staircase τ δ w' →
        f w (g • x) * f w' (g • x) = f w x * f w' x := by
    intro w w' hcc g
    have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      intro x hx hx'
      rw [hc w g x hx, hc w' g x hx', hcc g hg, mul_mul_mul_comm, Int.units_mul_self, one_mul]
    | one => simp
    | mul g₁ g₂ _ _ h1 h2 =>
      intro x hx hx'
      rw [mul_smul, h1 _ (mt smul_mem_staircase.1 hx) (mt smul_mem_staircase.1 hx'), h2 x hx hx']
    | inv g₁ _ h1 =>
      intro x hx hx'
      have := h1 (g₁⁻¹ • x) (mt smul_mem_staircase.1 hx) (mt smul_mem_staircase.1 hx')
      rw [smul_inv_smul] at this
      exact this.symm
  have hcls : ∀ w w' : W, (∀ g ∈ S, c w g = c w' g) → ∀ v v', cls v v' →
      f w (smp v) * f w' (smp v) = f w (smp v') * f w' (smp v') := by
    intro w w' hcc v v' hvv
    induction hvv with
    | rel v v' e =>
      subst e
      obtain ⟨-, hw⟩ := hδ.probe_return (hf w) (hR v) (hout v)
      obtain ⟨-, hw'⟩ := hδ.probe_return (hf w') (hR v) (hout v)
      show f w (Φ.probe v.1.1 (t v)) * f w' (Φ.probe v.1.1 (t v)) = _
      rw [hw, hw', hinv w w' hcc _ _ (hoff w _ _ (hu v) (huc v)) (hoff w' _ _ (hu v) (huc v)),
        hsame w _ _ (hu v) (huc v), hsame w' _ _ (hu v) (huc v)]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let χ : W → S → ℤˣ := fun w g => c w g.1
  have hsign : ∀ {w w' : W}, χ w = χ w' → ∀ g ∈ S, c w g = c w' g := fun e g hg =>
    congrFun e ⟨g, hg⟩
  have hfib : ∀ w₀ : W, (Finset.univ.filter fun w : W => χ w = χ w₀).card ≤
      2 ^ (Nat.card (Quotient cls) + m) := by
    intro w₀
    let val : W → Quotient cls → ℤˣ := fun w q => f w (smp q.out) * f w₀ (smp q.out)
    have hle : ∀ q ∈ (Finset.univ : Finset (Quotient cls → ℤˣ)),
        ((Finset.univ.filter fun w : W => χ w = χ w₀).filter fun w => val w = q).card ≤ 2 ^ m := by
      intro q _
      rcases ((Finset.univ.filter fun w : W => χ w = χ w₀).filter
        fun w => val w = q).eq_empty_or_nonempty with h0 | ⟨w₁, hw₁⟩
      · rw [h0, Finset.card_empty]
        exact Nat.zero_le _
      refine le_trans ?_ (hker w₁)
      refine Finset.card_le_card_of_injOn (fun w : W => (w : κ → ZMod 2)) (fun w hw => ?_)
        Subtype.val_injective.injOn
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
        at hw hw₁ ⊢
      refine hδ.bdry_eq_of_probe_eq hns (hf w) (hf w₁) fun σ y hy hyc => ?_
      rw [hsame w σ y hy hyc, hsame w₁ σ y hy hyc]
      set v : V := ⟨(σ, Φ.index σ y), y, hy, hyc, rfl⟩
      refine mul_right_cancel (b := f w₀ (smp v)) ?_
      have hrep : cls v (Quotient.mk cls v).out :=
        Relation.EqvGen.symm _ _ (Quotient.mk_out (s := cls) v)
      rw [hcls w w₀ (hsign hw.1) _ _ hrep, hcls w₁ w₀ (hsign hw₁.1) _ _ hrep]
      exact congrFun (hw.2.trans hw₁.2.symm) (Quotient.mk cls v)
    refine le_trans (Finset.card_le_mul_card_image_of_maps_to (f := val)
      (fun w _ => Finset.mem_univ (val w)) _ hle) (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Nat.card_eq_fintype_card]
    ring
  have := Finset.card_le_mul_card_image_of_maps_to (f := χ) (s := Finset.univ)
    (t := Finset.univ) (fun w _ => Finset.mem_univ _)
    (2 ^ (Nat.card (Quotient cls) + m)) (fun q _ => by
      rcases (Finset.univ.filter fun w : W => χ w = q).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
      · rw [h0, Finset.card_empty]
        exact Nat.zero_le _
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
        exact hw₀ ▸ hfib w₀)
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe]
    using this

end Frame

/-- **The bound on prongs.** If the deck group is generated by `S`, there are at most
`6 |S| + 24` orbits of horizontal prongs. -/
theorem card_le_of_isProngBasis (P : D.IsIrreducible) {κ : Type*} [Finite κ] {r : κ → ℝ → X}
    (hr : IsProngBasis D r) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    Nat.card κ ≤ 6 * S.card + 24 := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨Φ⟩ := exists_frame P hr
  obtain ⟨τ⟩ := exists_turns P.noSaddle Φ.basis
  obtain ⟨c, m, hc, hm, hle⟩ := Frame.card_even_le (Φ := Φ) (τ := τ) P S hS
  have hexp : Nat.card κ ≤ 1 + (c + m + S.card) := by
    refine (Nat.pow_le_pow_iff_right (le_refl 2)).1 (Frame.two_pow_le_card_even.trans
      ((Nat.mul_le_mul_left 2 hle).trans (le_of_eq ?_)))
    rw [pow_add _ 1, pow_one, pow_add _ (c + m)]
  omega

end StandardForms.CurveGraph
