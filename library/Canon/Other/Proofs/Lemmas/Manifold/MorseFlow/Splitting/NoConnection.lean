import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BranchAvoidance

/-!
# Removing the bad connections from a segment of pseudo-gradients

Two pseudo-gradients which are linear in common charts at the critical points can be changed
inside these charts so that no field of the segment between them has an orbit from a point of
index at least two to one of index at most one. The saddles of index one are treated by rising
height: the pushes for one height lie above all the orbits which the lower ones need.

## Main results

* `exists_forall_not_connected`: the changed pseudo-gradients.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}

/-- The pseudo-gradients changed in the charts so that no field of their segment connects a
critical point of index at least two to one of index at most one. -/
theorem exists_forall_not_connected (hf : IsMorseFunction (𝓡 3) f)
    {i : {p // IsCriticalPoint (𝓡 3) f p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 3) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {X₀ Y₀ : M → EuclideanSpace ℝ (Fin 3)} {L : Set M}
    (hX₀ : IsPseudoGradient f X₀) (hY₀ : IsPseudoGradient f Y₀)
    (hcX₀ : ∀ q, IsLinearChart X₀ q.1 (i q) (e q)) (hcY₀ : ∀ q, IsLinearChart Y₀ q.1 (i q) (e q))
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source)
    (hL : ∀ q, Disjoint (e q).source L) :
    ∃ X Y : M → EuclideanSpace ℝ (Fin 3), IsPseudoGradient f X ∧ IsPseudoGradient f Y ∧
      EqOn X X₀ L ∧ EqOn Y Y₀ L ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ (φ : ℝ → M → M), IsFlowOf φ (fun x => (1 - u) • X x + u • Y x) →
        ∀ (x : M) (a b : {p // IsCriticalPoint (𝓡 3) f p}), 2 ≤ i a → i b ≤ 1 →
          Tendsto (fun t => φ t x) atBot (𝓝 a.1) → ¬Tendsto (fun t => φ t x) atTop (𝓝 b.1) := by
  classical
  have : Finite {p // IsCriticalPoint (𝓡 3) f p} := hf.finite_setOf_isCriticalPoint.to_subtype
  have := Fintype.ofFinite {p // IsCriticalPoint (𝓡 3) f p}
  suffices H : ∀ S : Finset ℝ,
      ∃ (e' : {p // IsCriticalPoint (𝓡 3) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
      (X Y : M → EuclideanSpace ℝ (Fin 3)), IsPseudoGradient f X ∧ IsPseudoGradient f Y ∧
      EqOn X X₀ L ∧ EqOn Y Y₀ L ∧ (∀ q, IsLinearChart X q.1 (i q) (e' q)) ∧
      (∀ q, IsLinearChart Y q.1 (i q) (e' q)) ∧ (∀ q, (e' q).source ⊆ (e q).source) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ (φ : ℝ → M → M), IsFlowOf φ (fun x => (1 - u) • X x + u • Y x) →
        ∀ (x : M) (a b : {p // IsCriticalPoint (𝓡 3) f p}), 2 ≤ i a → i b ≤ 1 → f b.1 ∈ S →
          Tendsto (fun t => φ t x) atBot (𝓝 a.1) → ¬Tendsto (fun t => φ t x) atTop (𝓝 b.1) by
    obtain ⟨-, X, Y, hX, hY, hXL, hYL, -, -, -, hno⟩ :=
      H (Finset.univ.image fun q : {p // IsCriticalPoint (𝓡 3) f p} => f q.1)
    exact ⟨X, Y, hX, hY, hXL, hYL, fun u hu φ hφ x a b ha hb =>
      hno u hu φ hφ x a b ha hb (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩
  intro S
  induction S using Finset.induction_on_max with
  | empty => exact ⟨e, X₀, Y₀, hX₀, hY₀, fun _ _ => rfl, fun _ _ => rfl, hcX₀, hcY₀,
      fun _ => Subset.rfl, by simp⟩
  | insert v s hvs ih =>
    obtain ⟨e', X, Y, hX, hY, hXL, hYL, hcX, hcY, hsub, hno⟩ := ih
    obtain ⟨Φ, hΦs, hΦ⟩ := exists_flow_segment hX.contMDiff_field hY.contMDiff_field
    have hZ : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
        IsPseudoGradient f fun x => (1 - u) • X x + u • Y x := fun hu =>
      hX.convexComb hY hu.1 hu.2
    choose r hr hrt using fun q => exists_coordBox_subset
      ((e' q).open_target.mem_nhds ((hcX q).map_center ▸ (e' q).map_source (hcX q).mem_source))
    let Q : Set M := (fun qσ : {p // IsCriticalPoint (𝓡 3) f p} × ℝ => (e' qσ.1).symm
      ((qσ.2 * r qσ.1) • EuclideanSpace.single 2 1)) '' (univ ×ˢ {1, -1})
    have hQ : Q.Finite := (finite_univ.prod (toFinite _)).image _
    -- the height between the pushes and everything below
    let C := {q : {p // IsCriticalPoint (𝓡 3) f p} // i q = 1 ∧ f q.1 = v}
    have hax : ∀ (q : C) (σ : ℝ), σ = 1 ∨ σ = -1 →
        f ((e' q.1).symm ((σ * (r q.1 / 2)) • EuclideanSpace.single 0 1)) < v := by
      rintro ⟨q, hq1, hqv⟩ σ hσ
      have hc := hcX q
      rw [hq1] at hc
      set y : EuclideanSpace ℝ (Fin 3) := (σ * (r q / 2)) • EuclideanSpace.single 0 1
      have hy : y ∈ coordBox (r q) := fun l => by
        rcases hσ with rfl | rfl <;> fin_cases l <;>
          simp [y, abs_of_pos (half_pos (hr q)), (hr q).le]
      obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
      have hne : ¬IsCriticalPoint (𝓡 3) f ((e' q).symm y) := fun hh => by
        have h1 := (hc.eq_zero_iff ((e' q).map_target (hrt q hy))).1 (hX.eq_zero _ hh)
        have h2 := congrArg (fun z => e' q z 0) h1
        simp only [(e' q).right_inv (hrt q hy), hc.map_center] at h2
        rcases hσ with rfl | rfl <;> simp [y] at h2 <;> linarith [hr q]
      have hlim : Tendsto (fun t => φ t ((e' q).symm y)) atTop (𝓝 q.1) := by
        refine (hc.tendsto_atTop_iff hφ hX.contMDiff_field (hr q) (hrt q)).2 ⟨0, ?_⟩
        rw [hφ.map_zero, (e' q).right_inv (hrt q hy)]
        refine ⟨(e' q).map_target (hrt q hy), hy, fun l hl => ?_⟩
        fin_cases l <;> simp [y, morseSign] at hl ⊢
        norm_num at hl
      have h1 : f (φ 0 ((e' q).symm y)) < f (φ 1 ((e' q).symm y)) :=
        hX.strictMono_height hφ hf.1 hne one_pos
      rw [hφ.map_zero] at h1
      exact hqv ▸ h1.trans_le ((hX.monotone_height hφ hf.1 _).ge_of_tendsto
        ((hf.1.continuous.tendsto _).comp hlim) 1)
    have : Finite C := Subtype.finite
    have := Fintype.ofFinite C
    obtain ⟨m, hmv, hms, hm1, hm2⟩ : ∃ m < v, (∀ t ∈ s, t < m) ∧
        (∀ q : C, f ((e' q.1).symm ((1 * (r q.1 / 2)) • EuclideanSpace.single 0 1)) < m) ∧
        ∀ q : C, f ((e' q.1).symm (((-1) * (r q.1 / 2)) • EuclideanSpace.single 0 1)) < m := by
      have : ∀ {t : ℝ}, t < v → ∀ᶠ m in 𝓝[<] v, t < m := fun ht =>
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
      have h : ∀ᶠ m in 𝓝[<] v, m < v := eventually_mem_nhdsWithin
      exact (h.and (((s.eventually_all).2 fun t ht => this (hvs t ht)).and
        ((eventually_all.2 fun q => this (hax q 1 (Or.inl rfl))).and
          (eventually_all.2 fun q => this (hax q (-1) (Or.inr rfl)))))).exists
    choose P K hPs hKc hKsub hbK hKm hP0 hPX hPY hpush using fun q : C =>
      exists_push_avoiding (b := q.1.1) (e := e' q.1) hf hX hY (by simpa only [q.2.1] using hcX q.1)
        (by simpa only [q.2.1] using hcY q.1) hΦs hΦ hQ (hr q.1) (hrt q.1)
        (m := m) (fun σ hσ => by rcases hσ with rfl | rfl; exacts [hm1 q, hm2 q])
        (by rw [q.2.2]; exact hmv)
    let R : M → EuclideanSpace ℝ (Fin 3) := fun x => ∑ q, P q x
    have hRs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, R x⟩ : TangentBundle (𝓡 3) M) :=
      ContMDiff.sum_section fun q _ => hPs q
    have hone : ∀ (q : C), ∀ x ∈ (e' q.1).source, R x = P q x := fun q x hx =>
      Finset.sum_eq_single q (fun q' _ hne => hP0 q' x fun hK => (hdis q'.1 q.1
        fun h => hne (Subtype.ext h)).notMem_of_mem_left (hsub _ (hKsub q' hK)) (hsub _ hx))
        (fun h => absurd (Finset.mem_univ q) h)
    set U : Set M := (⋃ q, K q)ᶜ
    have hU : IsOpen U := (isClosed_iUnion_of_finite fun q => (hKc q).isClosed).isOpen_compl
    have hR0 : ∀ x ∈ U, R x = 0 := fun x hx =>
      Finset.sum_eq_zero fun q _ => hP0 q x fun h => hx (mem_iUnion.2 ⟨q, h⟩)
    have hcU : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∈ U := fun p hp h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      have e₁ := ((hcX q.1).eq_zero_iff (hKsub q hq)).1 (hX.eq_zero p hp)
      rw [e₁] at hq
      exact hbK q hq
    have hmU : ∀ x, f x ≤ m → x ∈ U := fun x hx h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      linarith [hKm q x hq]
    have hadd : ∀ Z, IsPseudoGradient f Z → (∀ q, IsPseudoGradient f fun x => Z x + P q x) →
        IsPseudoGradient f fun x => Z x + R x := fun Z hZ hZP => by
      refine ⟨hZ.contMDiff_field.add_section hRs, fun p hp => ?_, fun x hx => ?_⟩
      · simp [hZ.eq_zero p hp, hR0 p (hcU p hp)]
      · by_cases h : x ∈ U
        · simpa [hR0 x h] using hZ.pos x hx
        · obtain ⟨q, hq⟩ := mem_iUnion.1 (not_not.1 h)
          simpa [hone q x (hKsub q hq)] using (hZP q).pos x hx
    have hLU : L ⊆ U := fun x hx h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact (hL q.1).notMem_of_mem_left (hsub _ (hKsub q hq)) hx
    have hcongr : ∀ Z q, IsLinearChart Z q.1 (i q) (e' q) →
        IsLinearChart (fun x => Z x + R x) q.1 (i q) ((e' q).restr U) := fun Z q hc =>
      hc.congr hU (hcU _ q.2) fun x hx => by simp [hR0 x hx]
    refine ⟨fun q => (e' q).restr U, fun x => X x + R x, fun x => Y x + R x, hadd X hX hPX,
      hadd Y hY hPY, fun x hx => by simp [hR0 x (hLU hx), hXL hx],
      fun x hx => by simp [hR0 x (hLU hx), hYL hx], fun q => hcongr X q (hcX q),
      fun q => hcongr Y q (hcY q), fun q => ?_, fun u hu ψ hψ x a b ha hb hbv hta htb => ?_⟩
    · rw [(e' q).restr_source' U hU]
      exact inter_subset_left.trans (hsub q)
    -- no connection for the changed segment
    set Z : M → EuclideanSpace ℝ (Fin 3) := fun x => (1 - u) • X x + u • Y x with hZdef
    set W : M → EuclideanSpace ℝ (Fin 3) := fun x => (1 - u) • (X x + R x) + u • (Y x + R x)
    have hW : IsPseudoGradient f W := (hadd X hX hPX).convexComb (hadd Y hY hPY) hu.1 hu.2
    have hWZ : ∀ z, W z = Z z + R z := fun z => by simp only [W, hZdef]; module
    have hab : a ≠ b := fun h => by subst h; omega
    have hxa : ∀ T, ψ T x ≠ a.1 := fun T h => hab <| Subtype.ext <| by
      refine tendsto_nhds_unique (l := atTop) (f := fun t => ψ t x) ?_ htb
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
      show a.1 = ψ t x
      rw [← sub_add_cancel t T, hψ.map_add, h, hW.flow_eq_self hψ a.2]
    rcases Finset.mem_insert.1 hbv with hbv | hbs
    · obtain hb0 | hb1 : i b = 0 ∨ i b = 1 := by omega
      · have hc : IsLinearChart W b.1 0 ((e' b).restr U) :=
          hb0 ▸ (hcongr X b (hcX b)).segment (hcongr Y b (hcY b)) u
        have hxb := IsLinearZero.eq_of_tendsto_atTop (p := b.1)
          ⟨Nat.zero_le 3, (e' b).restr U, hc.mem_atlas, hc.mem_source, hc.map_center,
            hc.differential_apply⟩ hψ hW.contMDiff_field htb
        refine hab (Subtype.ext (tendsto_nhds_unique hta ?_))
        exact tendsto_const_nhds.congr fun t => by rw [hxb, hW.flow_eq_self hψ b.2]
      · have hxb : x ≠ b.1 := fun h => hab <| Subtype.ext <| tendsto_nhds_unique hta <|
          tendsto_const_nhds.congr fun t => by rw [h, hW.flow_eq_self hψ b.2]
        obtain ⟨T, hT, hav⟩ := hpush ⟨b, hb1, hbv⟩ u hu W ψ hW.contMDiff_field hψ
          (fun z hz => by rw [hWZ, hone ⟨b, hb1, hbv⟩ z hz]) x hxb htb
        set p := ψ T x
        obtain ⟨ε, hε0, hε⟩ : ∃ ε, 0 < ε ∧ f (ψ ε p) < m := by
          have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (ψ ε p) < m :=
            ((hf.1.continuous.comp (hψ.continuous.comp (continuous_id.prodMk
              continuous_const))).tendsto' 0 _ (by simp [p, hψ.map_zero])).mono_left
              nhdsWithin_le_nhds (eventually_lt_nhds hT)
          obtain ⟨ε, h0, h1⟩ := (eventually_mem_nhdsWithin.and h).exists
          exact ⟨ε, h0, h1⟩
        have hlim : Tendsto (fun t => Φ u t p) atBot (𝓝 a.1) := by
          have h : Tendsto (fun t => ψ t p) atBot (𝓝 a.1) :=
            (hta.comp (tendsto_atBot_add_const_right _ T tendsto_id)).congr fun t =>
              hψ.map_add t T x
          refine h.congr' ?_
          filter_upwards [eventually_le_atBot 0] with t ht
          refine (hψ.eqOn_of_forall_eq (hΦ u hu) (hZ hu).contMDiff_field (a := t - 1) (b := ε)
            ⟨by linarith, hε0⟩ (fun w hw => ?_) ⟨by linarith, by linarith⟩).symm
          have hlow := hW.monotone_height hψ hf.1 p hw.2.le
          show Z _ = W _
          rw [hWZ, hR0 _ (hmU _ (hlow.trans hε.le)), add_zero]
        obtain ⟨t, σ, hσ, ht⟩ := ((hcX a).segment (hcY a) u).exists_flow_eq_axis (hΦ u hu)
          (hZ hu).contMDiff_field (d := -1) (Or.inr rfl) (hr a) (hrt a) (l₀ := 2)
          (fun l hl => by
            have : (l : ℕ) < i a := by
              have h2 : (l : ℕ) ≠ 2 := fun h => hl (Fin.ext h)
              omega
            simp [morseSign, this])
          (hxa T) ((hlim.comp tendsto_neg_atTop_atBot).congr fun t => by rw [neg_one_mul]; rfl)
        refine hav _ ⟨(a, σ), ⟨mem_univ _, ?_⟩, rfl⟩ (-t) ?_
        · rcases hσ with rfl | rfl <;> simp
        · dsimp only
          rw [← ht, (hΦ u hu).neg_apply]
    · have hlow : ∀ t, ψ t x ∈ U := fun t => hmU _ <| ((hW.monotone_height hψ hf.1 x).ge_of_tendsto
        ((hf.1.continuous.tendsto _).comp htb) t).trans (hms _ hbs).le
      have heq : ∀ t, Φ u t x = ψ t x := hψ.eq_of_forall_eq (hΦ u hu) (hZ hu).contMDiff_field
        fun t => by
          show Z _ = W _
          rw [hWZ, hR0 _ (hlow t), add_zero]
      exact hno u hu (Φ u) (hΦ u hu) x a b ha hb hbs (hta.congr fun t => (heq t).symm)
        (htb.congr fun t => (heq t).symm)

end Canon
