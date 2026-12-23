import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices

/-!
# The drawings at the two ends of a birth or a death

Where a surface rests outside a disc, slices at two times run the same way there. If the later or
the earlier of two slices has besides the points of the other one circle drawn in the disc, a
drawing of the smaller one extends to a drawing of the code with one more circle.

## Main results

* `LinkCobordism.IsSliceAt.isPositiveFrame_resting`;
* `LinkCobordism.exists_drawing_addCircle`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.LinkCobordism

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ K L : Link} {T : LinkCobordism L₀ L₁} {a b c d : ℝ} {O : Set (ℝ × ℝ)}

/-- Where the surface rests over an open set, the upward vector and the velocity of a slice form a
positive frame at all the times of rest. -/
theorem IsSliceAt.isPositiveFrame_resting (hK : T.IsSliceAt c K) (hab : a < b) (hO : IsOpen O)
    (hrest : ∀ τ ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 3), (y 0, y 1) ∈ O →
      ((y, τ) ∈ T.carrier ↔ (y, a) ∈ T.carrier))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (i : Fin K.numComponents) (u : ℝ)
    (hu : K.shadow i u ∈ O) :
    T.IsPositiveFrame (K.curve i u, d) (0, 1) (deriv (K.curve i) u, 0) := by
  set x := K.curve i u
  have hmem : ∀ τ ∈ Icc a b, ∀ s, K.shadow i s ∈ O → ((K.curve i s, τ) : SpaceTime) ∈ T.carrier :=
    fun τ hτ s hs => (hrest τ hτ _ hs).2 ((hrest c hc _ hs).1 (hK.1.ge (mem_iUnion.2 ⟨i, s, rfl⟩)))
  have htan : ∀ τ ∈ Icc a b, ((0, 1) : SpaceTime) ∈ tangentSpan T.carrier (x, τ) ∧
      ((deriv (K.curve i) u, 0) : SpaceTime) ∈ tangentSpan T.carrier (x, τ) := by
    intro τ hτ
    constructor
    · have hd : HasDerivAt (fun s : ℝ => ((x, s) : SpaceTime)) (0, 1) τ :=
        (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
      have h1 : (1 : ℝ) ∈ tangentSpan (Icc a b) τ := by
        rcases lt_or_eq_of_le hτ.2 with h | h
        · have := mem_tangentConeAt_of_segment_subset (x := τ) (y := b) (s := Icc a b)
            (by rw [segment_eq_Icc hτ.2]; exact Icc_subset_Icc hτ.1 le_rfl)
          have h2 := Submodule.smul_mem _ (b - τ)⁻¹ (Submodule.subset_span this :
            b - τ ∈ tangentSpan (Icc a b) τ)
          rwa [smul_eq_mul, inv_mul_cancel₀ (sub_pos.2 h).ne'] at h2
        · subst h
          have := mem_tangentConeAt_of_segment_subset (x := τ) (y := a) (s := Icc a τ)
            (by rw [segment_symm, segment_eq_Icc hτ.1])
          have h2 := Submodule.smul_mem _ (a - τ)⁻¹ (Submodule.subset_span this :
            a - τ ∈ tangentSpan (Icc a τ) τ)
          rwa [smul_eq_mul, inv_mul_cancel₀ (sub_neg.2 hab).ne] at h2
      have := tangentSpan_le_comap hd.hasFDerivAt.hasFDerivWithinAt
        (fun σ hσ => hmem σ hσ u hu : MapsTo (fun s : ℝ => ((x, s) : SpaceTime)) (Icc a b) _) h1
      simpa [tangentSpan] using this
    · have hd := (((K.smooth i).differentiable (by simp) u).hasDerivAt).prodMk
        (hasDerivAt_const u τ)
      have hev : ∀ᶠ s in 𝓝 u, ((K.curve i s, τ) : SpaceTime) ∈ T.carrier := by
        have hc' : Continuous (K.shadow i) := by
          have := (K.smooth i).continuous
          unfold Link.shadow
          fun_prop
        filter_upwards [(hO.preimage hc').mem_nhds hu] with s hs using hmem τ hτ s hs
      have hline : HasDerivAt (fun r : ℝ => ((K.curve i (u + r), τ) : SpaceTime))
          (deriv (K.curve i) u, 0) 0 := by
        have hd' := hd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add u) (by simp)
        exact hd'.congr_deriv (by simp)
      have := mem_tangentSpan_of_eventually (S := T.carrier) hline
        ((Continuous.tendsto' (f := fun r : ℝ => u + r) (by fun_prop) 0 u (by simp)).eventually hev)
      simpa [tangentSpan, x] using this
  have hli : LinearIndependent ℝ ![((0, 1) : SpaceTime), (deriv (K.curve i) u, 0)] := by
    rw [LinearIndependent.pair_iff]
    intro r s hrs
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hrs
    simp at h1 h2
    exact ⟨h2, h1.resolve_right (K.deriv_ne_zero i u)⟩
  -- positive at the time of the slice
  have hpos : T.IsPositiveFrame (x, c) (0, 1) (deriv (K.curve i) u, 0) := by
    obtain ⟨w, hw, hwpos⟩ := hK.2 i u
    have hp := mem_carrier_of_isPositiveFrame T hwpos
    obtain ⟨h1, h2⟩ := htan c hc
    have hwS := (mem_tangentSpan_of_isPositiveFrame T hwpos).1
    obtain ⟨v₀, v₁, hli₀, heq, -⟩ := T.exists_curves hp
    have hspan : Submodule.span ℝ (range ![((0, 1) : SpaceTime), (deriv (K.curve i) u, 0)]) =
        tangentSpan T.carrier (x, c) := by
      refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
      · rintro z ⟨k, rfl⟩
        fin_cases k
        exacts [h1, h2]
      · rw [heq, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli₀,
          finrank_span_eq_card hli]
    rw [← hspan, Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hwS
    obtain ⟨α, β, rfl⟩ := hwS
    have hα : 0 < α := by simpa using hw
    exact (T.isPositiveFrame_of_combination h1 h2 (a := α) (b := β) (c := 1)
      (by simpa using hwpos)).1 (by simpa using hα)
  -- and so at all others
  have hpath : ∀ {s s' : ℝ}, s ∈ Icc a b → s' ∈ Icc a b → s ≤ s' →
      (T.IsPositiveFrame (x, s) (0, 1) (deriv (K.curve i) u, 0) ↔
        T.IsPositiveFrame (x, s') (0, 1) (deriv (K.curve i) u, 0)) := fun {s s'} hs hs' hle =>
    T.isPositiveFrame_iff_of_path (γ := fun σ => (x, σ)) (U := fun _ => (0, 1))
      (V := fun _ => (deriv (K.curve i) u, 0)) hle (by fun_prop) continuousOn_const
      continuousOn_const fun σ hσ =>
        have hσ' : σ ∈ Icc a b := ⟨hs.1.trans hσ.1, hσ.2.trans hs'.2⟩
        ⟨hmem σ hσ' u hu, (htan σ hσ').1, (htan σ hσ').2, hli⟩
  rcases le_total c d with h | h
  exacts [(hpath hc hd h).1 hpos, (hpath hd hc h).2 hpos]

variable {centre : ℝ × ℝ} {radius : ℝ}

/-- If the slice at one time misses a disc over which the slice at another has one circle, drawn in
the open disc without crossings, and nothing moves outside, then a drawing of the first gives one
of the second, of the code with a last free circle, that agrees with it outside. -/
theorem exists_drawing_addCircle (hab : a < b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (hrest : ∀ τ ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 3), (y 0, y 1) ∉ roundDisc centre radius →
      ((y, τ) ∈ T.carrier ↔ (y, a) ∈ T.carrier))
    {D : LinkDiagram} (V : D.Drawing L) (hL : T.IsSliceAt c L) (hK : T.IsSliceAt d K)
    (hgen : T.IsGenericOver d univ) (hmiss : ∀ i s, L.shadow i s ∉ roundDisc centre radius)
    (hsame : L.image \ cylinderOver (openRoundDisc centre radius) =
      K.image \ cylinderOver (openRoundDisc centre radius))
    (hcirc : IsPreconnected (K.image ∩ cylinderOver (roundDisc centre radius)))
    (hne : (K.image ∩ cylinderOver (roundDisc centre radius)).Nonempty)
    (hinside : K.image ∩ cylinderOver (roundDisc centre radius) ⊆
      cylinderOver (openRoundDisc centre radius))
    (hinj : ∀ x ∈ K.image ∩ cylinderOver (roundDisc centre radius),
      ∀ y ∈ K.image ∩ cylinderOver (roundDisc centre radius), x 0 = y 0 → x 1 = y 1 → x = y) :
    ∃ (L' : Link) (V' : D.addCircle.Drawing L'), T.IsSliceAt d L' ∧
      V.AgreesOutside V' (openRoundDisc centre radius) ∅ ∅ (fun k => k)
        (fun k => .inr (k.castSucc : Fin (D.numFreeCircles + 1))) ∧
      ∀ s, L'.shadow (V'.freeCircle (Fin.last D.numFreeCircles)).1 s ∈
        openRoundDisc centre radius := by
  set U := openRoundDisc centre radius
  set B := roundDisc centre radius
  have hUB : U ⊆ B := fun x hx => by
    simp only [U, B, openRoundDisc, roundDisc, mem_ofPred_eq] at hx ⊢
    exact hx.le
  obtain ⟨j, hj⟩ := K.exists_subset_range hcirc hne inter_subset_left
  have hjU : ∀ s, K.shadow j s ∈ U := by
    intro s
    by_contra hs
    have hcont : Continuous fun x : R3 => (x 0, x 1) := by fun_prop
    obtain ⟨z, -, hzU, hzB⟩ := (isPreconnected_range (K.smooth j).continuous)
      (cylinderOver U) (cylinderOver B)ᶜ ((isOpen_openRoundDisc _ _).preimage hcont)
      ((isCompact_roundDisc _ _).isClosed.preimage hcont).isOpen_compl
      (fun y hy => by
        by_cases h : y ∈ cylinderOver B
        · exact Or.inl (hinside ⟨mem_iUnion.2 ⟨j, hy⟩, h⟩)
        · exact Or.inr h)
      (by obtain ⟨y, hy⟩ := hne; exact ⟨y, hj hy, hinside hy⟩)
      ⟨K.curve j s, mem_range_self s, fun h => hs (hinside ⟨mem_iUnion.2 ⟨j, s, rfl⟩, h⟩)⟩
    exact hzB (hUB hzU)
  have hLK : ∀ i s, L.curve i s ∈ K.image := fun i s =>
    (hsame.subset ⟨mem_iUnion.2 ⟨i, s, rfl⟩, fun h => hmiss i s (hUB h)⟩).1
  have hsplit : ∀ y ∈ K.image, y ∈ range (K.curve j) ∨ y ∈ L.image := fun y hy => by
    by_cases h : y ∈ cylinderOver B
    · exact Or.inl (hj ⟨hy, h⟩)
    · exact Or.inr (hsame.superset ⟨hy, fun h' => h (hUB h')⟩).1
  have hdisj : ∀ i s u, L.curve i s ≠ K.curve j u := fun i s u e =>
    hmiss i s (hUB (by
      have := hjU u
      simp only [Link.shadow, ← e] at this
      exact this))
  let cur : Fin (L.numComponents + 1) → ℝ → R3 := Fin.lastCases (K.curve j) L.curve
  let L' : Link :=
    { numComponents := L.numComponents + 1
      curve := cur
      smooth := Fin.lastCases (by simpa [cur] using K.smooth j) fun i => by
        simpa [cur] using L.smooth i
      periodic := Fin.lastCases (by simpa [cur] using K.periodic j) fun i => by
        simpa [cur] using L.periodic i
      deriv_ne_zero := Fin.lastCases (by simpa [cur] using K.deriv_ne_zero j) fun i => by
        simpa [cur] using L.deriv_ne_zero i
      eq_imp := by
        intro i i' s u h
        induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;> simp [cur] at h
        · exact ⟨rfl, (K.eq_imp _ _ _ _ h).2⟩
        · exact absurd h.symm (hdisj _ _ _)
        · exact absurd h (hdisj _ _ _)
        · obtain ⟨rfl, hk⟩ := L.eq_imp _ _ _ _ h
          exact ⟨rfl, hk⟩ }
  have himg : L'.image = K.image := by
    refine subset_antisymm (iUnion_subset fun i => ?_) fun y hy => ?_
    · rintro y ⟨s, rfl⟩
      induction i using Fin.lastCases with
      | last =>
        simp only [L', cur, Fin.lastCases_last]
        exact mem_iUnion.2 ⟨j, s, rfl⟩
      | cast i => simpa [L', cur] using hLK i s
    · rcases hsplit y hy with ⟨s, rfl⟩ | hy
      · exact mem_iUnion.2 ⟨Fin.last _, s, by simp [L', cur]⟩
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨i.castSucc, s, by simp [L', cur]⟩
  have hslice : T.IsSliceAt d L' := by
    refine ⟨hK.1.trans himg.symm, fun i s => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa [L', cur] using hK.2 j s
    | cast i =>
      exact ⟨(0, 1), zero_lt_one, by
        simpa [L', cur] using hL.isPositiveFrame_resting hab
          (isCompact_roundDisc centre radius).isClosed.isOpen_compl hrest hc hd i s (hmiss i s)⟩
  have hsh : ∀ i, L'.shadow i.castSucc = L.shadow i := fun i => by
    funext s; simp [Link.shadow, L', cur]
  have hshl : L'.shadow (Fin.last _) = K.shadow j := by
    funext s; simp [Link.shadow, L', cur]
  have hnolast : ∀ s, ¬ L'.IsDoublePoint (Fin.last _, s) := by
    rintro s ⟨⟨i, u⟩, -, hne', he⟩
    rw [hshl] at he
    induction i using Fin.lastCases with
    | last =>
      rw [hshl] at he
      have hm : ∀ w, K.curve j w ∈ K.image ∩ cylinderOver B := fun w =>
        ⟨mem_iUnion.2 ⟨j, w, rfl⟩, hUB (hjU w)⟩
      obtain ⟨h0, h1⟩ := Prod.ext_iff.1 he
      exact hne' ⟨rfl, (K.eq_imp _ _ _ _ (hinj _ (hm u) _ (hm s) h0 h1)).2⟩
    | cast i =>
      rw [hsh] at he
      exact hmiss i u (he ▸ hUB (hjU s))
  have hold : ∀ (i : Fin L.numComponents) s,
      L'.IsDoublePoint (i.castSucc, s) ↔ L.IsDoublePoint (i, s) := by
    intro i s
    constructor
    · rintro ⟨⟨k, u⟩, hu, hne', he⟩
      induction k using Fin.lastCases with
      | last =>
        rw [hshl, hsh] at he
        exact absurd (he ▸ hUB (hjU u)) (hmiss i s)
      | cast k =>
        rw [hsh, hsh] at he
        exact ⟨(k, u), hu, fun h => hne' ⟨congrArg Fin.castSucc h.1, h.2⟩, he⟩
    · rintro ⟨⟨k, u⟩, hu, hne', he⟩
      exact ⟨(k.castSucc, u), hu, fun h => hne' ⟨Fin.castSucc_injective _ h.1, h.2⟩,
        by rw [hsh, hsh]; exact he⟩
  let str : Fin D.numCrossings × Bool → Fin L'.numComponents × ℝ := fun x =>
    ((V.strand x).1.castSucc, (V.strand x).2)
  have hfree : ∀ i : Fin (L.numComponents + 1), (∀ x, (str x).1 ≠ i) ↔
      i = Fin.last _ ∨ ∃ k, (V.freeCircle k).1.castSucc = i := by
    intro i
    induction i using Fin.lastCases with
    | last => exact iff_of_true (fun x => Fin.castSucc_ne_last _) (Or.inl rfl)
    | cast i =>
      constructor
      · intro h
        refine Or.inr ⟨V.freeCircle.symm ⟨i, fun x e => h x (congrArg Fin.castSucc e)⟩, by simp⟩
      · rintro (e | ⟨k, e⟩) x he
        · exact Fin.castSucc_ne_last _ e
        · exact (V.freeCircle k).2 x
            ((Fin.castSucc_injective _ he).trans (Fin.castSucc_injective _ e).symm)
  let last : Fin (D.numFreeCircles + 1) → {i : Fin L'.numComponents // ∀ x, (str x).1 ≠ i} :=
    Fin.lastCases ⟨Fin.last _, (hfree _).2 (Or.inl rfl)⟩
      fun k => ⟨(V.freeCircle k).1.castSucc, (hfree _).2 (Or.inr ⟨k, rfl⟩)⟩
  have hbij : Bijective last := by
    constructor
    · intro k k' h
      induction k using Fin.lastCases <;> induction k' using Fin.lastCases <;>
        simp [last, Subtype.ext_iff, L'] at h ⊢
      · exact absurd h.symm (Fin.castSucc_ne_last _)
      · exact V.freeCircle.injective (Subtype.ext h)
    · rintro ⟨i, hi⟩
      rcases (hfree i).1 hi with rfl | ⟨k, rfl⟩
      · exact ⟨Fin.last _, by simp [last]⟩
      · exact ⟨k.castSucc, by simp [last]⟩
  let V' : D.addCircle.Drawing L' :=
    { generic := hslice.isGeneric hgen
      strand := str
      injective := fun x y h => V.injective
        (Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
      mem_range := by
        rintro ⟨i, s⟩
        constructor
        · rintro ⟨x, hx⟩
          rw [← hx]
          exact ⟨((V.mem_range _).1 ⟨x, rfl⟩).1, (hold _ _).2 ((V.mem_range _).1 ⟨x, rfl⟩).2⟩
        · rintro ⟨hs, hdp⟩
          induction i using Fin.lastCases with
          | last => exact absurd hdp (hnolast s)
          | cast i =>
            obtain ⟨x, hx⟩ := (V.mem_range (i, s)).2 ⟨hs, (hold i s).1 hdp⟩
            exact ⟨x, by simp only [str, hx]⟩
      meets := fun k => by
        show L'.shadow (str _).1 _ = L'.shadow (str _).1 _
        simp only [str, hsh]
        exact V.meets k
      higher := fun k => by
        show L'.curve (str _).1 _ 2 < L'.curve (str _).1 _ 2
        simp only [str, L', cur, Fin.lastCases_castSucc]
        exact V.higher k
      positive := fun k => by
        show D.isPositive k = true ↔ 0 < Link.planeCross (deriv (L'.shadow (str _).1) _)
          (deriv (L'.shadow (str _).1) _)
        simp only [str, hsh]
        exact V.positive k
      next := fun k β => by
        obtain ⟨k', β', he, h1, δ, hδ, hδ1, hk, hno⟩ := V.next k β
        exact ⟨k', β', he, congrArg Fin.castSucc h1, δ, hδ, hδ1, hk,
          fun u hu hdp => hno u hu ((hold _ _).1 hdp)⟩
      free := by
        show D.numFreeCircles + 1 = _
        rw [← Nat.card_fin (D.numFreeCircles + 1)]
        exact Nat.card_congr (Equiv.ofBijective last hbij)
      freeCircle := Equiv.ofBijective last hbij }
  have hlast : (V'.freeCircle (Fin.last D.numFreeCircles)).1 = Fin.last _ := by
    show (last (Fin.last _)).1 = _
    simp [last]
  refine ⟨L', V', hslice, ⟨fun k _ => ?_, fun k hk => absurd hk (Finset.notMem_empty k),
    fun k hk => absurd hk (Finset.notMem_empty k), fun k => ?_, by rw [himg, hsame]⟩,
    fun s => by rw [hlast, hshl]; exact hjU s⟩
  · refine ⟨Finset.notMem_empty _, fun h => ?_, ?_⟩
    · exact hmiss _ _ ((closure_minimal hUB (isCompact_roundDisc centre radius).isClosed) h)
    · show L'.shadow (str _).1 _ = _
      simp only [str, hsh]
      rfl
  · refine ⟨((V.freeCircle k).1, 0), ((V.freeCircle k).1.castSucc, 0), rfl, ?_,
      fun h => hmiss _ _ (hUB h), by simp [L', cur]⟩
    show _ = (last k.castSucc).1
    simp [last]

end Canon.LinkCobordism
