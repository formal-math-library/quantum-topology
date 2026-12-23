import Canon.Lemmas.Links3.Proofs.Tangle.SlabBand
import Canon.Lemmas.Tangle.FramedJunction
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFramedPoints

/-!
# Homotopies of bands in the slab as isotopies of framed tangles

Two framed bands in the slab are compared by a smooth family of bands. The official framed tangles
in a box are compared by an isotopy with fixed end points, up to the parametrisation. For bands that
are straight near their ends the two comparisons agree, up to the numbering of the closed
components: the official isotopies may change it, the families of bands do not.

## Main results

* `Published3.Links.Slab.exists_slabHomotopic_iff`: homotopies of straight bands are isotopies of
  framed tangles.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped ContDiff

namespace Published3.Links.Slab

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {R : ℝ} {S S' : FramedTangleB a l}
  {p q : (Fin a ⊕ Fin l → ℝ → Space) × (Fin a ⊕ Fin l → ℝ → Space)}

/-- The curves or the field of a band with the circles renumbered. -/
def permuteCircles (τ : Equiv.Perm (Fin l)) (γ : Fin a ⊕ Fin l → ℝ → Space) (c : Fin a ⊕ Fin l) :
    ℝ → Space :=
  γ (c.map id τ)

/-- A band in a box with the circles renumbered is the same framed tangle. -/
theorem IsBandOf.isReparam {γ W : Fin a ⊕ Fin l → ℝ → Space} {τ : Equiv.Perm (Fin l)}
    (h : IsBandOf R (permuteCircles τ γ) (permuteCircles τ W) S) (h' : IsBandOf R γ W S') :
    S.IsReparam S' := by
  refine ⟨Equiv.refl _, τ, fun _ t => t, fun _ t => t, .of_forall
    (h.width_eq.trans h'.width_eq.symm) (h.height_eq.trans h'.height_eq.symm)
    (fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t ht => ?_⟩)
    fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t => ?_⟩,
    fun i t ht => ?_, fun j t => ?_⟩
  · exact (h'.curve_eq (.inl i) t ht).trans (h.curve_eq (.inl i) t ht).symm
  · exact (h'.curve_eq (.inr (τ j)) t (mem_univ t)).trans (h.curve_eq (.inr j) t (mem_univ t)).symm
  · exact (h'.frame_eq (.inl i) t ht).trans (h.frame_eq (.inl i) t ht).symm
  · exact (h'.frame_eq (.inr (τ j)) t (mem_univ t)).trans (h.frame_eq (.inr j) t (mem_univ t)).symm

/-- A smooth family of straight bands at the times of the unit interval lies in one box. -/
theorem exists_bound {F : Fin a ⊕ Fin l → ℝ × ℝ → Space} (hF : ∀ c, ContDiff ℝ ∞ (F c))
    (hper : ∀ u j, Periodic (fun t => F (.inr j) (u, t)) 1) :
    ∃ R > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ t ∈ slabTimes c,
      |F c (u, t) 0| < R ∧ |F c (u, t) 1| < R := by
  have hb : Bornology.IsBounded (⋃ c, F c '' Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (Bornology.isBounded_iUnion).2 fun c =>
      ((isCompact_Icc.prod isCompact_Icc).image (hF c).continuous).isBounded
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨max R 0 + 1, by positivity, fun u hu c t ht => ?_⟩
  obtain ⟨t', ht', he⟩ : ∃ t' ∈ Icc (0 : ℝ) 1, F c (u, t') = F c (u, t) := by
    rcases c with i | j
    · exact ⟨t, ht, rfl⟩
    · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      have := (hper u j).sub_zsmul_eq ⌊t⌋ (x := t)
      rwa [zsmul_one, Int.self_sub_floor] at this
  have h : ∀ i, |F c (u, t) i| < max R 0 + 1 := fun i =>
    ((PiLp.norm_apply_le _ i).trans
      (he ▸ hR _ (mem_iUnion.2 ⟨c, (u, t'), ⟨hu, ht'⟩, rfl⟩))).trans_lt
        ((le_max_left R 0).trans_lt (lt_add_one _))
  exact ⟨h 0, h 1⟩

/-- Homotopic straight bands are isotopic in some box. -/
theorem exists_fixedEndIsotopic {τ : Equiv.Perm (Fin l)} (hp : IsStraightBand e p.1 p.2)
    (hq : IsStraightBand e q.1 q.2)
    (h : SlabHomotopic e p (permuteCircles τ q.1, permuteCircles τ q.2)) :
    ∃ (R : ℝ) (S S' : FramedTangleB a l), IsBandOf R p.1 p.2 S ∧ IsBandOf R q.1 q.2 S' ∧
      S.FixedEndIsotopic S' := by
  obtain ⟨F, G, hF, h01⟩ := h
  obtain ⟨F', G', hF', hG', ⟨η, hη, hst⟩, hb, hh⟩ := hF.exists_straightened
  obtain ⟨R, hR, hlt⟩ := exists_bound hF' fun u => (hb u).periodic
  have h0 := (hh 0 (by simp)).2 (hp.straightNear.congr (fun c t ht => (h01 c t ht).1.1)
    fun c t ht => (h01 c t ht).1.2)
  have hq' : IsStraightNear e (permuteCircles τ q.1) (permuteCircles τ q.2) := hq.straightNear
  have h1 := (hh 1 (by simp)).2 (hq'.congr (fun c t ht => (h01 c t ht).2.1)
    fun c t ht => (h01 c t ht).2.2)
  have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => (Real.smoothTransition x.1, x.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  obtain ⟨T, ⟨hT, hTf⟩, hTe⟩ := exists_isIsotopy (R := R)
    (F := fun c x => F' c (Real.smoothTransition x.1, x.2))
    (G := fun c x => G' c (Real.smoothTransition x.1, x.2))
    ⟨fun c => ((hF' c).comp hσ).contDiffOn, fun c => ((hG' c).comp hσ).contDiffOn,
      fun u => (hb (Real.smoothTransition u)).toIsSlabBand⟩
    fun u => fitsBox_of_lt (hb (Real.smoothTransition u)) hR
      (hlt _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩)
  have hq1 : ∀ c, ∀ t ∈ slabTimes c, |q.1 c t 0| < R ∧ |q.1 c t 1| < R := fun c t ht => by
    have key : ∀ c', ∀ t ∈ slabTimes c', |permuteCircles τ q.1 c' t 0| < R ∧
        |permuteCircles τ q.1 c' t 1| < R := fun c' t ht => by
      have he : F' c' (1, t) = permuteCircles τ q.1 c' t := (h1 c' t ht).1.trans (h01 c' t ht).2.1
      exact he ▸ hlt 1 ⟨zero_le_one, le_rfl⟩ c' t ht
    rcases c with i | j
    · exact key (.inl i) t ht
    · simpa [permuteCircles] using key (.inr (τ.symm j)) t ht
  have hS' := isBandOf_ofBand hq.toIsSlabBand (fitsBox_of_lt hq hR hq1) hq.contDiff
    hq.contDiff_field
  refine ⟨R, T 0, _, (hTe 0).congr (fun c t ht => ?_) fun c t ht => ?_, hS', T, hT, hTf, .refl _,
    ((hTe 1).congr (fun c t ht => ?_) fun c t ht => ?_ :
      IsBandOf R (permuteCircles τ q.1) (permuteCircles τ q.2) (T 1)).isReparam hS'⟩
  · simp only [Real.smoothTransition.zero, (h0 c t ht).1, (h01 c t ht).1.1]
  · simp only [Real.smoothTransition.zero, (h0 c t ht).2, (h01 c t ht).1.2]
  · simp only [Real.smoothTransition.one, (h1 c t ht).1, (h01 c t ht).2.1]
  · simp only [Real.smoothTransition.one, (h1 c t ht).2, (h01 c t ht).2.2]

/-- Framed tangles with straight ends have vertical ends with the blackboard framing. -/
theorem vertical_blackboard (h : StandardEnds.IsStraightNearEnds S) :
    S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    obtain ⟨ε, hε, h⟩ := StandardEnds.eventually_ends_iff.1 (h i) <;>
    refine ⟨ε, hε, fun t ht => ?_⟩
  · rcases (h t ht).1 with h1 | h1 <;> rw [h1] <;> exact ⟨rfl, rfl⟩
  · exact (h t ht).2

/-- Isotopic framed tangles in a box belong to homotopic straight bands. -/
theorem exists_slabHomotopic (hp : IsStraightBand e p.1 p.2) (hq : IsStraightBand e q.1 q.2)
    (hS : IsBandOf R p.1 p.2 S) (hS' : IsBandOf R q.1 q.2 S') (h : S.FixedEndIsotopic S') :
    ∃ τ : Equiv.Perm (Fin l), SlabHomotopic e p (permuteCircles τ q.1, permuteCircles τ q.2) := by
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  obtain ⟨hst, hend⟩ := (exists_isStraightBand_iff hS.width_eq hS.height_eq).1 ⟨_, _, hp, hS⟩
  obtain ⟨hst', hend'⟩ := (exists_isStraightBand_iff hS'.width_eq hS'.height_eq).1 ⟨_, _, hq, hS'⟩
  obtain ⟨hv, hb⟩ := vertical_blackboard hst
  obtain ⟨hv', hb'⟩ := vertical_blackboard hst'
  obtain ⟨hw, hh, H, V, ρ, hρ, hH, hV, off, img, nt, z, fin⟩ :=
    FramedTangleB.IsInnerIsotopic.of_fixedEndIsotopic h hv hv' hb hb'
  have hB : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox S.width S.height) H := by
    refine hH.of_fixed_off (fun u x hx => (off u x hx).1) ?_
    rw [TangleB.interior_closedBox]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  -- the ambient isotopy
  let F : Fin a ⊕ Fin l → ℝ × ℝ → Space := fun c x => slabMap R (H x.1 (S.curve c x.2))
  let G : Fin a ⊕ Fin l → ℝ × ℝ → Space := fun c x =>
    slabVector R (fderiv ℝ (H x.1) (S.curve c x.2) (frame S c x.2))
  have hface : ∀ u (x : ℝ × ℝ × ℝ), x.2.2 < ρ ∨ S.height - ρ < x.2.2 → H u x = x ∧ V (u, x) = 0 :=
    fun u x hx => off u x fun ⟨_, _, h5, h6⟩ =>
      hx.elim (fun h => absurd h5 (not_lt.2 h.le)) fun h => absurd h6 (not_lt.2 h.le)
  have hnear : ∀ i (b : Fin 2), ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ),
      (S.arc i t).2.2 < ρ ∨ S.height - ρ < (S.arc i t).2.2 := fun i b => by
    have hz : Continuous fun t => (S.arc i t).2.2 := (S.arc_contDiff i).continuous.snd.snd
    have hbz := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (hend i b)
    rcases hk : e (i, b) with k | k <;> simp [hk, boxMap, tangleBoundaryPoint] at hbz
    · exact (hz.continuousAt.eventually_lt continuousAt_const (by simpa [hbz] using hρ)).mono
        fun _ => .inl
    · exact (continuousAt_const.eventually_lt hz.continuousAt
        (by simpa [hbz, hS.height_eq] using hρ)).mono fun _ => .inr
  have hFend : ∀ u i (b : Fin 2), F (.inl i) (u, ((b : ℕ) : ℝ)) = tangleBoundaryPoint (e (i, b)) :=
    fun u i b => by
      show slabMap R (H u (S.arc i ((b : ℕ) : ℝ))) = _
      rw [(hface u _ (hnear i b).self_of_nhds).1, hend, slabMap_boxMap hS.pos]
  have hFtr : ∀ u i (b : Fin 2),
      derivWithin (fun t => F (.inl i) (u, t)) (Icc 0 1) ((b : ℕ) : ℝ) 2 ≠ 0 := fun u i b => by
    have hFp : ∀ t, ((S.arc i t).2.2 < ρ ∨ S.height - ρ < (S.arc i t).2.2) → t ∈ Icc (0 : ℝ) 1 →
        F (.inl i) (u, t) = p.1 (.inl i) t := fun t ht htI =>
      (congrArg (slabMap R) (hface u _ ht).1).trans (hS.eqOn_curve (.inl i) htI).symm
    have he : (fun t => F (.inl i) (u, t)) =ᶠ[𝓝[Icc 0 1] ((b : ℕ) : ℝ)] p.1 (.inl i) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hnear i b)] with t htI ht
      exact hFp t ht htI
    rw [he.derivWithin_eq (hFp _ (hnear i b).self_of_nhds (hbI b))]
    exact fun h0 => (hp.transverse i b).ne' (by rw [h0, mul_zero, mul_zero])
  have h₁ : IsSlabFamily e F G := by
    refine isSlabFamily_of_isSmoothFamily (R := R) (T := fun u => S.stageImage H hB u)
      ⟨⟨fun _ => rfl, fun _ => rfl,
        fun i => hH.1.comp (contDiff_fst.prodMk ((S.arc_contDiff i).comp contDiff_snd)),
        fun j => hH.1.comp (contDiff_fst.prodMk ((S.circle_contDiff j).comp contDiff_snd))⟩,
        fun i => FramedTangleB.contDiff_fderiv_stage hH.1 contDiff_fst
          ((S.arc_contDiff i).comp contDiff_snd) ((S.arcFrame_contDiff i).comp contDiff_snd),
        fun j => FramedTangleB.contDiff_fderiv_stage hH.1 contDiff_fst
          ((S.circle_contDiff j).comp contDiff_snd) ((S.circleFrame_contDiff j).comp contDiff_snd)⟩
      (fun u => ⟨hS.width_eq, hS.height_eq, fun c t _ => ?_, fun c t _ => ?_⟩) hFend hFtr
    · rcases c with i | j <;> exact (boxMap_slabMap hS.pos _).symm
    · rcases c with i | j <;> exact (boxVector_slabVector hS.pos _).symm
  have hH0 : H 0 = id := funext hH.2.1
  have hF0 : ∀ c, ∀ t ∈ slabTimes c, F c (0, t) = p.1 c t := fun c t ht => by
    simp only [F, hH0, id, ← hS.eqOn_curve c ht]
  have hG0 : ∀ c, ∀ t ∈ slabTimes c, G c (0, t) = p.2 c t := fun c t ht => by
    simp only [G, hH0, fderiv_id, ContinuousLinearMap.id_apply, ← hS.eqOn_frame c ht]
  have h₁' : SlabHomotopic e p (fun c t => F c (1, t), fun c t => G c (1, t)) :=
    ⟨F, G, h₁, fun c t ht => ⟨⟨hF0 c t ht, hG0 c t ht⟩, rfl, rfl⟩⟩
  -- the deformation of the framing
  let P := S.stageImage H hB 1
  have hPc : P.orientedCarrier = S'.orientedCarrier :=
    (TangleB.orientedCarrier_stageImage S.toTangleB H hB 1).trans img
  have hPf : P.framing = TangleB.pushPair (H 1) '' S.framing :=
    FramedTangleB.framing_stageImage S H hB 1
  rw [← hPc, ← hPf] at nt
  rw [← hPf] at z fin
  let G' : Fin a ⊕ Fin l → ℝ × ℝ → Space := fun c x =>
    slabVector R (frame P c x.2 + V (x.1, P.curve c x.2))
  have key : ∀ s, ∃ T : FramedTangleB a l,
      IsBandOf R (fun c t => F c (1, t)) (fun c t => G' c (s, t)) T ∧
        T.orientedCarrier = P.orientedCarrier ∧
        T.framing = (fun q' => (q'.1, q'.2 + V (s, q'.1))) '' P.framing := fun s => by
    obtain ⟨T, hT, -, hTf⟩ := P.exists_fixedEndIsotopic_add_field
      (V := fun x => V (s * x.1, x.2)) (hV.comp (by fun_prop)) (fun s' => nt (s * s'))
      (fun s' x hx => (hface _ x (hx.imp (fun h : x.2.2 = 0 => h.trans_lt hρ)
        fun h : x.2.2 = S.height => by linarith)).2)
      (fun q' hq' => by rw [mul_zero]; exact z q' hq')
    simp only [mul_one] at hTf
    have hTc : ∀ c, T.curve c = P.curve c := fun c => by rw [hT]
    refine ⟨T, ⟨?_, ?_, fun c t _ => ?_, fun c t ht => ?_⟩, by rw [hT], hTf⟩
    · rw [hT]
      exact hS.width_eq
    · rw [hT]
      exact hS.height_eq
    · rw [hTc]
      rcases c with i | j <;> exact (boxMap_slabMap hS.pos _).symm
    · have hmem : (P.curve c t, frame T c t) ∈ T.framing := by
        rw [← hTc]
        rcases c with i | j
        exacts [T.mem_framing_arc i ht, T.mem_framing_circle j t]
      rw [hTf] at hmem
      obtain ⟨⟨x, v⟩, hx, he⟩ := hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hv : v = frame P c t := by
        rcases c with i | j
        exacts [P.eq_arcFrame_of_mem_framing ht hx, P.eq_circleFrame_of_mem_framing hx rfl]
      simp only [G', boxVector_slabVector hS.pos, ← he, hv]
  have h₂ : IsSlabFamily e (fun c x => F c (1, x.2)) G' :=
    ⟨fun c => (h₁.smooth c).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        fun x hx => ⟨mem_univ _, hx.2⟩,
      fun c => (contDiff_slabVector.comp (((contDiff_frame P c).comp contDiff_snd).add
        (hV.comp (contDiff_fst.prodMk ((contDiff_curve P c).comp contDiff_snd))))).contDiffOn,
      fun s => (key s).choose_spec.1.isSlabBand (hFend 1) (hFtr 1)⟩
  have h₂' : SlabHomotopic e (fun c t => F c (1, t), fun c t => G c (1, t))
      (fun c t => F c (1, t), fun c t => G' c (1, t)) :=
    ⟨_, _, h₂, fun c t ht => ⟨⟨rfl, by
      have hmem : (P.curve c t, frame P c t) ∈ P.framing := by
        rcases c with i | j
        exacts [P.mem_framing_arc i ht, P.mem_framing_circle j t]
      simp only [G', z _ hmem, add_zero]
      rcases c with i | j <;> rfl⟩, rfl, rfl⟩⟩
  -- the change of parameters
  obtain ⟨T, hT, hTc, hTf⟩ := key 1
  obtain ⟨σ, τ, φ, ψ, hvia, hA, hC⟩ := FramedTangleB.isReparam_of_orientedCarrier_eq_of_framing_eq
    (hT.width_eq.trans hS'.width_eq.symm) (hT.height_eq.trans hS'.height_eq.symm)
    (hTc.trans hPc) (hTf.trans fin)
  have hσ : ∀ i, σ i = i := fun i => by
    have h1 := (hvia.arc_eq i ⟨le_rfl, zero_le_one⟩).trans (congrArg (T.arc i) (hvia.arc_zero i))
    have h2 := hT.curve_eq (.inl i) _ (hbI 0)
    have h3 := hend' (σ i) 0
    rw [hFend] at h2
    simp only [Fin.val_zero, Nat.cast_zero] at h2 h3
    have h4 := e.injective (tangleBoundaryPoint_injective
      (boxMap_injective hS.pos (h3.symm.trans (h1.trans h2))))
    exact congrArg Prod.fst h4
  obtain rfl : σ = Equiv.refl _ := Equiv.ext hσ
  have hΦ : IsSlabParam (Sum.elim φ ψ) :=
    { contDiff := fun c => by
        rcases c with i | j
        exacts [(hvia.arc_diffeo i).contDiff, (hvia.circle_diffeo j).contDiff]
      deriv_pos := fun c => by
        rcases c with i | j
        exacts [(hvia.arc_diffeo i).deriv_pos, (hvia.circle_diffeo j).deriv_pos]
      fix_end := fun i b => by fin_cases b <;> simp [hvia.arc_zero, hvia.arc_one]
      map_add_one := hvia.circle_add_one }
  refine ⟨τ, h₁'.trans (h₂'.trans ((SlabHomotopic.comp_param (h₂.band 1) hΦ).symm.trans
    (.of_eqOn ((h₂.band 1).comp_param hΦ) (fun c t ht => ?_) fun c t ht => ?_)))⟩
  · refine Eq.trans ?_ (hT.eqOn_curve c (hΦ.mapsTo c ht)).symm
    rcases c with i | j
    · exact (hS'.eqOn_curve (.inl i) ht).trans (congrArg (slabMap R) (hvia.arc_eq i ht))
    · exact (hS'.eqOn_curve (.inr (τ j)) ht).trans (congrArg (slabMap R) (hvia.circle_eq j t))
  · refine Eq.trans ?_ (hT.eqOn_frame c (hΦ.mapsTo c ht)).symm
    rcases c with i | j
    · exact (hS'.eqOn_frame (.inl i) ht).trans (congrArg (slabVector R) (hA i t ht))
    · exact (hS'.eqOn_frame (.inr (τ j)) ht).trans (congrArg (slabVector R) (hC j t))

/-- **Homotopies and isotopies.** Two straight bands with the same numbering of their ends are
homotopic, up to the numbering of their circles, exactly when their framed tangles in some box are
isotopic with fixed end points in the official sense. -/
theorem exists_slabHomotopic_iff (hp : IsStraightBand e p.1 p.2) (hq : IsStraightBand e q.1 q.2) :
    (∃ τ : Equiv.Perm (Fin l),
        SlabHomotopic e p (permuteCircles τ q.1, permuteCircles τ q.2)) ↔
      ∃ (R : ℝ) (S S' : FramedTangleB a l), IsBandOf R p.1 p.2 S ∧ IsBandOf R q.1 q.2 S' ∧
        S.FixedEndIsotopic S' :=
  ⟨fun ⟨_, h⟩ => exists_fixedEndIsotopic hp hq h,
    fun ⟨_, _, _, hS, hS', h⟩ => exists_slabHomotopic hp hq hS hS' h⟩

end Published3.Links.Slab
