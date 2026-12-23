/-
Ribbon tangles are determined by their edges.
-/
import Canon.Lemmas.RibbonTangleFunctor.EdgeMotion

/-!
# Ribbon tangles are determined by their edges

A motion of the slab that carries the edges of a ribbon tangle to those of another one, with their
colours and directions and so that the components do not lie on opposite sides of the edges, is
corrected to an isotopy of ribbon tangles.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isotopic_of_edges`
-/

open Set Function Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor

universe w

variable {Lab : Type w} {K K' : RibbonTangle Lab}

namespace IsSheetsOf

variable {S : Fin K.bands ⊕ Fin K.annuli → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The differentials of the maps are those of the components. -/
theorem fderiv_eq_surf (hS : IsSheetsOf K S) {c : Fin K.bands ⊕ Fin K.annuli} {x : ℝ × ℝ}
    (hx : x ∈ K.strip c) : fderiv ℝ (S c) x = fderiv ℝ (K.surf c) x :=
  fderiv_eq_of_eqOn ((hS.contDiff c).differentiable (by simp) x)
    ((K.contDiff_surf c).differentiable (by simp) x) (K.uniqueDiffOn_strip c) hx
    fun y hy => (hS.eqOn_sheet c hy).trans (K.surf_eq hy).symm

/-- The edges of the maps are those of the components. -/
theorem eq_edge (hS : IsSheetsOf K S) {c : Fin K.bands ⊕ Fin K.annuli} {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ K.strip c) : S c (t, 0) = K.edge c t :=
  (hS.eqOn_sheet c ht).trans (K.surf_eq ht).symm

/-- The components lie in the open slab, apart from the ends of the bands. -/
theorem mem_slab (hS : IsSheetsOf K S) {c : Fin K.bands ⊕ Fin K.annuli} {x : ℝ × ℝ}
    (hx : x ∈ K.strip c) : S c x ∈ slab ∨ c.isLeft = true ∧ (x.1 = 0 ∨ x.1 = 1) := by
  rw [hS.eqOn_sheet c hx]
  rcases c with b | j
  · refine (K.mem_Ioo _).imp_right ?_
    rintro ⟨b', e, s, h⟩
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    have h1 := congrArg Subtype.val h.2.1
    rw [projIcc_of_mem zero_le_one hx.1] at h1
    cases e
    exacts [⟨rfl, Or.inl (by simpa using h1)⟩, ⟨rfl, Or.inr (by simpa using h1)⟩]
  · refine (K.mem_Ioo _).imp_right ?_
    rintro ⟨b', e, s, h⟩
    cases h

end IsSheetsOf

/-- Vectors with a third one that is not coplanar with them are independent. -/
theorem linearIndependent_of_det3_neg {a b n : ℝ × ℝ × ℝ} (h : det3 a b n < 0) :
    LinearIndependent ℝ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h1 : det3 (x • a + y • b) b n = x * det3 a b n := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h2 : det3 a (x • a + y • b) n = y * det3 a b n := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hxy] at h1 h2
  exact ⟨(mul_eq_zero.1 (h1.symm.trans (by simp [det3]))).resolve_right h.ne,
    (mul_eq_zero.1 (h2.symm.trans (by simp [det3]))).resolve_right h.ne⟩

/-- The height of a point of the straight strip at an end of a band is its parameter, or the
distance of the parameter to `1`. -/
theorem endPiece_height (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool) (x : ℝ × ℝ) :
    (endPiece T b e x).2.2 = x.1 ∨ (endPiece T b e x).2.2 = 1 - x.1 := by
  simp only [endPiece, RibbonTangle.endStrip, RibbonTangle.endUp, RibbonTangle.endTop]
  rcases T.slot (b, e) with k | k <;> cases e <;> simp [outward, level, sub_eq_add_neg]

/-- **Ribbon tangles are determined by their edges.**  If a motion of the slab carries the edges of
`K` to those of `K'`, with the colours and directions and so that the components do not lie on
opposite sides of the edges, then `K` and `K'` are isotopic. -/
theorem isotopic_of_edges (hs : K.source = K'.source) (ht : K.target = K'.target)
    {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Manifold.IsSupportedFamily slab Θ)
    (h : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c', ∃ t' ∈ Icc (0 : ℝ) 1, FollowsEdge (Θ 1) K K' c t c' t')
    (h' : ∀ c', ∀ t' ∈ Icc (0 : ℝ) 1, ∃ c, ∃ t ∈ Icc (0 : ℝ) 1,
      Θ 1 (K.edge c t) = K'.edge c' t') : K.Isotopic K' := by
  have hF := hΘ.contDiff 1
  have hi := (hΘ.bijective 1).1
  have hd := fun p => (hΘ.bijective_fderiv 1 p).1
  obtain ⟨δ, hδ, hid⟩ := exists_eq_near_levels hΘ
  have hout : ∀ p ∉ slab, Θ 1 =ᶠ[𝓝 p] id := fun p hp => by
    have h1 : p.2.2 < δ ∨ 1 - δ < p.2.2 := by
      by_contra h1
      push Not at h1
      exact hp ⟨hδ.trans_le h1.1, by linarith [h1.2]⟩
    have h2 : IsOpen {q : ℝ × ℝ × ℝ | q.2.2 < δ ∨ 1 - δ < q.2.2} :=
      ((isOpen_Iio (a := δ)).union (isOpen_Ioi (a := 1 - δ))).preimage
        (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.2)
    filter_upwards [h2.mem_nhds h1] with q hq
    exact hid 1 q hq
  obtain ⟨eb, ea, he⟩ := exists_equiv_of_followsEdge hF.continuous hi (hΘ.mem_iff 1) h h'
  obtain ⟨S, hS⟩ := exists_isSheetsOf K
  obtain ⟨S', hS'⟩ := exists_isSheetsOf K'
  have hr : ∀ c, ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, 0 < deriv r t) ∧
      (∀ t, (t, (0 : ℝ)) ∈ K.strip c → Θ 1 (K.edge c t) = K'.edge (Sum.map eb ea c) (r t)) ∧
      (c.isLeft = true → ∃ ε > 0, ∀ t, t < ε ∨ 1 - ε < t → r t = t) ∧
      (c.isRight = true → ∀ t, r (t + 1) = r t + 1) := by
    rintro (b | j)
    · obtain ⟨r, h1, h2, h3, h4⟩ := exists_reparam_band hF hi hd hout (he (.inl b))
      exact ⟨r, h1, h2, fun t ht => h3 t ht.1, fun _ => h4, fun h => by simp at h⟩
    · obtain ⟨r, h1, h2, h3, h4⟩ := exists_reparam_annulus hF hi hd (he (.inr j))
      exact ⟨r, h1, h2, fun t _ => h4 t, fun h => by simp at h, fun _ => h3⟩
  choose r hrc hr' hre hrb hra using hr
  have hP : ∀ {K : RibbonTangle Lab} (c : Fin K.bands ⊕ Fin K.annuli),
      period c = 0 ∨ period c = 1 := fun c => by rcases c with b | j <;> simp [period]
  have hPe : ∀ c : Fin K.bands ⊕ Fin K.annuli, period (Sum.map eb ea c) = period c := fun c => by
    rcases c with b | j <;> rfl
  have hei : Injective (Sum.map eb ea) := Sum.map_injective.2 ⟨eb.injective, ea.injective⟩
  have hrI : ∀ c, c.isLeft = true → (r c 0 = 0 ∧ r c 1 = 1) ∧ MapsTo (r c) (Icc 0 1) (Icc 0 1) :=
    fun c hc => by
      obtain ⟨ε, hε, h1⟩ := hrb c hc
      have h2 := h1 0 (Or.inl hε)
      have h3 := h1 1 (Or.inr (by linarith))
      have hm := (strictMono_of_deriv_pos (hr' c)).monotone
      exact ⟨⟨h2, h3⟩, fun t ht => ⟨h2 ▸ hm ht.1, h3 ▸ hm ht.2⟩⟩
  have hstrip : ∀ c, ∀ x ∈ K.strip c, (r c x.1, x.2) ∈ K'.strip (Sum.map eb ea c) := by
    rintro (b | j) x hx
    exacts [⟨(hrI (.inl b) rfl).2 hx.1, hx.2⟩, ⟨mem_univ _, hx.2⟩]
  have hsq : ∀ c, ∀ x ∈ square, x ∈ K.strip c := fun c x hx => K.mem_strip_of_mem hx.1 hx.2
  have hM := hS.image hF hi hd
  have hM' : IsSheets period fun c x => S' (Sum.map eb ea c) (r c x.1, x.2) := by
    have := hS'.reparam hP hei hrc hr' (fun c hc => (hrI c (by
      rcases c with b | j
      exacts [rfl, by simp [period] at hc])).2) (fun c hc => hra c (by
      rcases c with b | j
      exacts [by simp [period] at hc, rfl]))
    simpa only [hPe] using this
  have hend : ∀ c, period c = 0 → ∃ ε > 0, ∀ t, t < ε ∨ 1 - ε < t → ∀ s,
      Θ 1 (S c (t, s)) = S' (Sum.map eb ea c) (r c t, s) := by
    rintro (b | j) hc
    · obtain ⟨ε₁, hε₁, h1⟩ := hS.straight
      obtain ⟨ε₂, hε₂, h2⟩ := hS'.straight
      obtain ⟨ε₃, hε₃, h3⟩ := hrb (.inl b) rfl
      have h4 : ∀ e, endPiece K' (eb b) e = endPiece K b e := fun e => by
        obtain ⟨t', ht', h5⟩ := he (.inl b) (level e) (by cases e <;> simp [level])
        obtain ⟨-, h6, h7, h8⟩ := h5.end_eq hout ht'
        rw [endPiece, endPiece, h6, h7, h8]
      have h5 : ∀ e t s, t < δ ∨ 1 - δ < t → Θ 1 (endPiece K b e (t, s)) = endPiece K b e (t, s) :=
        fun e t s ht => hid 1 _ (by
          rcases endPiece_height K b e (t, s) with h | h <;> rw [h]
          exacts [ht, ht.symm.imp (fun h => by linarith) fun h => by linarith])
      refine ⟨min (min ε₁ ε₂) (min ε₃ δ), by simp [hε₁, hε₂, hε₃, hδ], fun t ht s => ?_⟩
      have h6 := min_le_left (min ε₁ ε₂) (min ε₃ δ)
      have h7 := min_le_right (min ε₁ ε₂) (min ε₃ δ)
      rw [le_min_iff] at h6 h7
      rw [h3 t (ht.imp (fun h => h.trans_le h7.1) fun h => by linarith)]
      rcases ht with ht | ht
      · rw [(h1 b _).1 (ht.trans_le h6.1), Sum.map_inl, (h2 _ _).1 (ht.trans_le h6.2), h4]
        exact h5 _ t s (Or.inl (ht.trans_le h7.2))
      · rw [(h1 b _).2 (by simp only; linarith), Sum.map_inl, (h2 _ _).2 (by simp only; linarith),
          h4]
        exact h5 _ t s (Or.inr (by linarith))
    · simp [period] at hc
  have hedge : ∀ c t, Θ 1 (S c (t, 0)) = S' (Sum.map eb ea c) (r c t, 0) := fun c t => by
    by_cases ht : (t, (0 : ℝ)) ∈ K.strip c
    · rw [hS.eq_edge ht, hre c t ht, hS'.eq_edge (hstrip c _ ht)]
    · rcases c with b | j
      · obtain ⟨ε, hε, h1⟩ := hend (.inl b) rfl
        refine h1 t ?_ 0
        by_contra h2
        push Not at h2
        exact ht ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, le_rfl, zero_le_one⟩
      · exact absurd (K.mem_strip_inr j t) ht
  obtain ⟨Φ, hΦ, h1⟩ := hM.exists_supportedFamily_of_edges hM' hedge (fun c t ht u hu => by
      obtain ⟨t', ht', h1⟩ := he c t ht
      have h2 : (t, (0 : ℝ)) ∈ K.strip c := hsq c _ ⟨ht, le_rfl, zero_le_one⟩
      have h3 : K'.side (Sum.map eb ea c) t' = K'.side (Sum.map eb ea c) (r c t) := by
        have h4 : K'.edge (Sum.map eb ea c) t' = K'.edge (Sum.map eb ea c) (r c t) :=
          h1.edge.symm.trans (hre c t h2)
        rcases c with b | j
        · exact congrArg _ ((K'.edge_injective ht' ((hrI (.inl b) rfl).2 ht) h4).2.resolve_right
            (by simp))
        · obtain ⟨k, hk⟩ := exists_int_of_edge_eq K' h4
          have h5 := (K'.periodic_side (ea j)).int_mul k (r (.inr j) t)
          rwa [mul_one, ← hk, add_sub_cancel] at h5
      have hA : fderiv ℝ (fun x => Θ 1 (S c x)) (t, 0) =
          (fderiv ℝ (Θ 1) (K.edge c t)).comp (fderiv ℝ (K.surf c) (t, 0)) := by
        rw [← hS.fderiv_eq_surf h2, ← hS.eq_edge h2]
        exact fderiv_comp _ (hF.differentiable (by simp) _)
          ((hS.contDiff c).differentiable (by simp) _)
      have hB : fderiv ℝ (fun x : ℝ × ℝ => S' (Sum.map eb ea c) (r c x.1, x.2)) (t, 0) (0, 1) =
          K'.side (Sum.map eb ea c) (r c t) := by
        have h4 : HasFDerivAt (fun y : ℝ × ℝ => (r c y.1, y.2)) _ (t, (0 : ℝ)) :=
          (((hrc c).differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt (t, (0 : ℝ))
            (hasFDerivAt_fst (𝕜 := ℝ))).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
        have h5 := ((hS'.contDiff (Sum.map eb ea c)).differentiable (by simp)
          (r c t, 0)).hasFDerivAt.comp (t, (0 : ℝ)) h4
        rw [RibbonTangle.side, ← hS'.fderiv_eq_surf (hstrip c _ h2)]
        change fderiv ℝ (S' (Sum.map eb ea c) ∘ fun y : ℝ × ℝ => (r c y.1, y.2)) (t, 0) (0, 1) = _
        rw [h5.fderiv]
        simp
      obtain ⟨x, hx, h4⟩ := h1.velocity
      obtain ⟨n, h5, h6⟩ := h1.side
      rw [hA, hB, ← h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← RibbonTangle.deriv_edge, h4]
      refine linearIndependent_of_det3_neg (n := n) ?_
      rw [RibbonTangle.side] at h5
      generalize fderiv ℝ (Θ 1) (K.edge c t) (fderiv ℝ (K.surf c) (t, 0) (0, 1)) = a at h5
      generalize K'.side (Sum.map eb ea c) t' = b at h6
      have h7 : ∀ v : ℝ × ℝ × ℝ, det3 (x • v) (a + u • (b - a)) n =
          x * ((1 - u) * det3 v a n + u * det3 v b n) := fun v => by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]
        ring
      rw [h7]
      refine mul_neg_of_pos_of_neg hx ?_
      rcases hu.1.eq_or_lt with rfl | h8
      · simpa using h5
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) h5.le)
          (mul_neg_of_pos_of_neg h8 h6))
    hend (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.2))
    (fun c x hx => by
      have h1 : ∀ c : Fin K.bands ⊕ Fin K.annuli, c.isLeft = true → period c = 0 := fun c hc => by
        rcases c with b | j
        exacts [rfl, by simp at hc]
      have h2 : ∀ c : Fin K.bands ⊕ Fin K.annuli, (Sum.map eb ea c).isLeft = c.isLeft := fun c => by
        rcases c with b | j <;> rfl
      rcases hS.mem_slab (hsq c x hx) with h3 | h3
      · refine (hS'.mem_slab (hstrip c x (hsq c x hx))).imp
          (fun h => ⟨(hΘ.mem_iff 1 _).2 h3, h⟩) fun h => ?_
        rw [h2] at h
        have h4 := (strictMono_of_deriv_pos (hr' c)).injective
        obtain ⟨h5, h6⟩ := (hrI c h.1).1
        exact ⟨h1 c h.1, h.2.imp (fun h => h4 (h.trans h5.symm)) fun h => h4 (h.trans h6.symm)⟩
      · exact Or.inr ⟨h1 c h3.1, h3.2⟩)
  refine isotopic_of_supportedFamily hs ht (hΦ.comp hΘ) eb ea (fun c => ?_)
    (fun c => (hrc c).continuous) (fun b => (hrI (.inl b) rfl).1) (fun j => hra (.inr j) rfl)
    fun c x hx => ?_
  · obtain ⟨t', -, h2⟩ := he c 0 ⟨le_rfl, zero_le_one⟩
    exact h2.label
  · rw [← hS.eqOn_sheet c (hsq c x hx), h1 c x hx, hS'.eqOn_sheet _ (hstrip c x (hsq c x hx))]

end ComparisonTheorems.RibbonTangleFunctor

end
