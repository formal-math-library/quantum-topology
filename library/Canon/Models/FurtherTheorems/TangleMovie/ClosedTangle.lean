/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Cobordism.Sanity
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Closing
import Canon.Lemmas.Tangle.ClosedLink

/-!
# Tangle cobordisms without end points as link cobordisms

Tangles without end points are links.  The cobordisms between two of them are the link cobordisms
that stay in the box.

## Main definitions

* `FurtherTheorems.TangleMovieClosed.boxLink`: the link of a tangle without end points.

## Main results

* `FurtherTheorems.TangleMovieClosed.exists_ofTangleCobordism`: every cobordism of tangles is one of
  links.
* `FurtherTheorems.TangleMovieClosed.exists_toTangleCobordism`: every cobordism of links in the box is
  one of tangles.
* `FurtherTheorems.TangleMovieClosed.isotopicB`: isotopic cobordisms of tangles are isotopic ones of
  links.
-/

open Set Knot FurtherTheorems.TangleMovie FurtherTheorems.TangleCobordism
open scoped ContDiff Manifold

namespace FurtherTheorems.TangleMovieClosed

variable {l l' : ℕ} {T : TangleB 0 l} {T₀ : TangleB 0 l} {T₁ : TangleB 0 l'}

/-- The link of the circles of a tangle, in Euclidean space. -/
noncomputable def boxLink (T : TangleB 0 l) : Link 𝓘(ℝ, R3) R3 l :=
  T.circleLink.map diagramEquiv diagramEquiv.contDiff.contMDiff diagramEquiv.injective fun x => by
    rw [mfderiv_eq_fderiv, diagramEquiv.fderiv]
    exact diagramEquiv.injective

theorem boxLink_apply (T : TangleB 0 l) (j : Fin l) (s : ℝ) :
    boxLink T j s = diagramEquiv (T.circle j (s / (2 * Real.pi))) := rfl

theorem mem_carrier_boxLink_iff {x : R3} :
    x ∈ (boxLink T).carrier ↔ diagramEquiv.symm x ∈ longCarrier T := by
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨j, s, rfl⟩
    exact mem_iUnion.2 ⟨.inr j, s / (2 * Real.pi), (diagramEquiv.symm_apply_apply _).symm⟩
  · intro h
    obtain ⟨i | j, s, hs⟩ := mem_iUnion.1 h
    · exact i.elim0
    · refine ⟨j, s * (2 * Real.pi), ?_⟩
      rw [boxLink_apply, mul_div_cancel_right₀ _ (by positivity), ← diagramEquiv.eq_symm_apply]
      exact hs

theorem deriv_boxLink (T : TangleB 0 l) (j : Fin l) (s : ℝ) :
    deriv (boxLink T j) s =
      (1 / (2 * Real.pi)) • diagramEquiv (deriv (T.circle j) (s / (2 * Real.pi))) := by
  have h1 := ((T.circle_contDiff j).differentiable (by simp) (s / (2 * Real.pi))).hasDerivAt.scomp s
    ((hasDerivAt_id s).div_const (2 * Real.pi))
  exact (diagramEquiv.hasFDerivAt.comp_hasDerivAt s h1).deriv.trans (map_smul diagramEquiv _ _)

/-- While a surface shows a tangle without end points it is the cylinder over its link. -/
theorem agreeOn_push_of_isLevel {w h : ℝ} {A : Surface ((ℝ × ℝ × ℝ) × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) (hA : ∀ t ∈ I, IsLevel w h A.1 A.2 T t) :
    AgreeOn (Prod.snd ⁻¹' I) (push timeEquiv A) (cylinderOver (boxLink T)) := by
  refine agreeOn_cylinder (hI.preimage continuous_snd) (fun q hq => ?_) fun j s t ht => ?_
  · rw [mem_carrier_boxLink_iff, mem_push_iff]
    exact (hA q.2 hq).2.2.2.1 _
  · rw [deriv_boxLink, wedge_smul_prodMk]
    refine mul_pos (by positivity) ?_
    have h1 := (hA t ht).2.2.2.2 (.inr j) (s / (2 * Real.pi))
    rw [← wedge_push_timeEquiv] at h1
    exact h1

/-- While the image of a surface is the cylinder over the link of a tangle without end points, it
shows the tangle. -/
theorem isLevel_of_agreeOn_push {w h : ℝ} {A : Surface ((ℝ × ℝ × ℝ) × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) (hw : T.width = w) (hh : T.height = h)
    (hA : AgreeOn (Prod.snd ⁻¹' I) (push timeEquiv A) (cylinderOver (boxLink T))) :
    ∀ t ∈ I, IsLevel w h A.1 A.2 T t := by
  refine fun t ht => ⟨hw, hh, ⟨1, one_pos, fun i => i.elim0⟩, fun x => ?_, ?_⟩
  · have h1 := hA.mem_iff (diagramEquiv x, t) ht
    rw [mem_push_iff] at h1
    refine Iff.trans ?_ (h1.trans (mem_carrier_boxLink_iff.trans
      (by rw [diagramEquiv.symm_apply_apply])))
    exact iff_of_eq (congrArg (· ∈ A.1) (timeEquiv.symm_apply_apply (x, t)).symm)
  · rintro (i | j) s
    · exact i.elim0
    · have h1 := hA.wedge_pos (hI.preimage continuous_snd) j (s * (2 * Real.pi)) t ht
      rw [deriv_boxLink, boxLink_apply, mul_div_cancel_right₀ _ (by positivity),
        wedge_smul_prodMk] at h1
      have h2 := pos_of_mul_pos_right h1 (by positivity)
      rw [← wedge_push_timeEquiv]
      exact h2

/-- The surface of a tangle cobordism without end points is compact at the times between `0` and
`1`. -/
theorem isCompact_push (S : TangleMovie.TangleCobordism T₀ T₁) :
    IsCompact ((push timeEquiv (S.carrier, S.coframe)).1 ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  obtain ⟨K, -, hK, h⟩ := S.side'
  refine (((hK.image diagramEquiv.continuous).union (boxLink T₀).isCompact_carrier).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
      ((timeEquiv.toHomeomorph.isClosedMap _ S.isClosed').inter
        (isClosed_Icc.preimage continuous_snd)) fun p hp => ⟨?_, hp.2⟩
  by_cases h1 : diagramEquiv.symm p.1 ∈ K
  · exact Or.inl ⟨_, h1, diagramEquiv.apply_symm_apply p.1⟩
  · exact Or.inr (mem_carrier_boxLink_iff.2 ((h _ h1 p.2).1 ((mem_push_iff timeEquiv).1 hp.1)))

/-- The surface of a cobordism of tangles without end points is that of a cobordism of links. -/
theorem exists_ofTangleCobordism (S : TangleMovie.TangleCobordism T₀ T₁) :
    ∃ X : LinkCobordism (boxLink T₀) (boxLink T₁),
      AgreeOn univ (ofCobordism X) (push timeEquiv (S.carrier, S.coframe)) := by
  obtain ⟨δ, hδ, h⟩ := S.bottom'
  obtain ⟨δ', hδ', h'⟩ := S.top'
  refine exists_linkCobordism (fun p hp => exists_chart_push timeEquiv S.exists_chart' hp)
    (isCompact_push S) (lt_min hδ hδ') ?_ ?_
  · exact agreeOn_push_of_isLevel isOpen_Iio fun t ht => h t (lt_of_lt_of_le ht (min_le_left _ _))
  · exact agreeOn_push_of_isLevel isOpen_Ioi fun t ht =>
      h' t (lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) _) ht)

/-- A cobordism of links that stays in the box is one of tangles without end points. -/
theorem exists_toTangleCobordism (hw : T₁.width = T₀.width) (hh : T₁.height = T₀.height)
    (X : LinkCobordism (boxLink T₀) (boxLink T₁))
    (hX : ∀ p ∈ X.carrier, diagramEquiv.symm p.1 ∈ TangleB.openBox T₀.width T₀.height) :
    ∃ S : TangleMovie.TangleCobordism T₀ T₁,
      push timeEquiv (S.carrier, S.coframe) = ofCobordism X := by
  have hpush : push timeEquiv (push timeEquiv.symm (ofCobordism X)) = ofCobordism X :=
    push_symm_push timeEquiv.symm _
  have hmem : ∀ x t, (x, t) ∈ (push timeEquiv.symm (ofCobordism X)).1 ↔
      (diagramEquiv x, t) ∈ X.carrier := fun x t => mem_push_iff timeEquiv.symm
  obtain ⟨ε, hε, h0⟩ := exists_agreeOn_bottom X
  obtain ⟨ε', hε', h1⟩ := exists_agreeOn_top X
  rw [← hpush] at h0 h1
  have hS := X.isCompact_surface
  exact ⟨{
    carrier := (push timeEquiv.symm (ofCobordism X)).1
    coframe := (push timeEquiv.symm (ofCobordism X)).2
    isClosed' := timeEquiv.symm.toHomeomorph.isClosedMap _ X.isClosed_carrier
    exists_chart' := fun p hp => exists_chart_push timeEquiv.symm X.exists_chart' hp
    side' := by
      refine ⟨diagramEquiv.symm '' (Prod.fst '' X.surface), ?_,
        (hS.image continuous_fst).image diagramEquiv.symm.continuous, fun x hx t => ?_⟩
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact hX p hp.1
      have h2 : ∀ t ∈ Icc (0 : ℝ) 1, (diagramEquiv x, t) ∉ X.carrier := fun t ht h =>
        hx ⟨_, ⟨_, ⟨h, ht⟩, rfl⟩, diagramEquiv.symm_apply_apply x⟩
      have h3 := (X.mem_carrier_iff_of_nonpos le_rfl _).not.1 (h2 0 (by simp))
      have h4 := (X.mem_carrier_iff_of_one_le le_rfl _).not.1 (h2 1 (by simp))
      refine iff_of_false ((hmem x t).not.2 ?_) fun h =>
        h3 (mem_carrier_boxLink_iff.2 (by rwa [diagramEquiv.symm_apply_apply]))
      rcases le_total t 0 with ht | ht
      · exact (X.mem_carrier_iff_of_nonpos ht _).not.2 h3
      rcases le_total 1 t with ht' | ht'
      exacts [(X.mem_carrier_iff_of_one_le ht' _).not.2 h4, h2 t ⟨ht, ht'⟩]
    bottom' := ⟨ε, hε, isLevel_of_agreeOn_push isOpen_Iio rfl rfl h0⟩
    top' := ⟨ε', hε', isLevel_of_agreeOn_push isOpen_Ioi hw hh h1⟩ }, hpush⟩

/-- Isotopic cobordisms of tangles without end points are isotopic cobordisms of links. -/
theorem isotopicB {S S' : TangleMovie.TangleCobordism T₀ T₁} (h : S.IsotopicB S')
    {X X' : LinkCobordism (boxLink T₀) (boxLink T₁)}
    (hX : AgreeOn univ (ofCobordism X) (push timeEquiv (S.carrier, S.coframe)))
    (hX' : AgreeOn univ (ofCobordism X') (push timeEquiv (S'.carrier, S'.coframe))) :
    X.IsotopicB X' := by
  obtain ⟨ψ, hψ, h0, hfix, himg, hch⟩ := h
  let Ψ (u : ℝ) : (R3 × ℝ) ≃ₘ⟮𝓘(ℝ, R3 × ℝ), 𝓘(ℝ, R3 × ℝ)⟯ (R3 × ℝ) :=
    (timeEquiv.symm.trans (ψ u)).trans timeEquiv
  have h1 : AgreeOn univ (push (Ψ 1) (ofCobordism X))
      (push ((ψ 1).trans timeEquiv) (S.carrier, S.coframe)) :=
    hX.symm.push_of_eqOn fun p _ =>
      congrArg (fun p => timeEquiv (ψ 1 p)) (timeEquiv.symm_apply_apply p)
  have h2 : AgreeOn univ (push timeEquiv (S'.carrier, S'.coframe))
      (push ((ψ 1).trans timeEquiv) (S.carrier, S.coframe)) :=
    (agreeOn_push_of_isotopy himg hch).push_of_eqOn fun _ _ => rfl
  have h3 := h1.trans (h2.symm.trans hX'.symm)
  refine ⟨Ψ, timeEquiv.contMDiff.contDiff.comp (hψ.comp (contDiff_fst.prodMk
    (timeEquiv.symm.contMDiff.contDiff.comp contDiff_snd))), fun q => ?_, fun u q hq => ?_,
      Set.ext fun q => h3.mem_iff q (mem_univ q), fun V φ hφ =>
        (h3.chart_iff V _ (mapsTo_univ _ _)).1 (isPositiveChart_push (Ψ 1) hφ)⟩
  · exact (congrArg timeEquiv (h0 _)).trans (timeEquiv.apply_symm_apply q)
  · refine (congrArg timeEquiv (hfix u _ ?_)).trans (timeEquiv.apply_symm_apply q)
    rintro ⟨-, h4, h5⟩
    exact hq.elim (not_le.2 h4) (not_le.2 h5)

/-- Cobordisms of links with the same oriented surface are isotopic. -/
theorem isotopicB_of_agreeOn {m n : ℕ} {L₀ : Link 𝓘(ℝ, R3) R3 m} {L₁ : Link 𝓘(ℝ, R3) R3 n}
    {X X' : LinkCobordism L₀ L₁} (h : AgreeOn univ (ofCobordism X) (ofCobordism X')) :
    X.IsotopicB X' :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    (image_id _).trans (Set.ext fun p => h.mem_iff p (mem_univ p)),
    fun V φ hφ => (h.chart_iff V φ (mapsTo_univ _ _)).1 hφ⟩

end FurtherTheorems.TangleMovieClosed
