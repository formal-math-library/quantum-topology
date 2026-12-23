/-
Comparing two spaces of handles over one glueing along a motion.
-/
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleCharts
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.GlueingMotion

/-!
# Two spaces of handles

The points inside the space of a handle are the points below the top and those of the open discs
at the top.  A motion along the glueing map which carries the discs of one handle space to those
of another gives a homeomorphism of the spaces, the motion being made between the heights `1/8`
and `1/4`; it is regular at every interior point.

## Main definitions

* `FarTopology.ConformalBlocks.Skein.timeProfile`: the time of the motion at a height.

## Main results

* `FarTopology.ConformalBlocks.IsHandleMap.cases_of_isInteriorPoint`: interior points.
* `FarTopology.ConformalBlocks.IsHandleMap.exists_comparison`: the homeomorphism.
* `FarTopology.ConformalBlocks.IsHandleMap.comparison_inCollar`: it keeps the incoming collar.
-/

open BordismB BordismB.MarkedSurface Filter Function Manifold Metric Set
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W W' : BordismB S.surface S'.surface}
  {P Q P' Q' : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}
  {j' : ℝ → S.surface.carrier → W'.carrier} {H : ℝ → S.surface.carrier → S.surface.carrier}

/-- The time of a motion at a height: `0` up to `1/8` and `1` from `1/4`. -/
def timeProfile (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * t - 1)

/-- The time is smooth. -/
theorem contDiff_timeProfile : ContDiff ℝ ∞ timeProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- Low heights have time `0`. -/
theorem timeProfile_of_le {t : ℝ} (h : t ≤ 1 / 8) : timeProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- High heights have time `1`. -/
theorem timeProfile_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : timeProfile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

end FarTopology.ConformalBlocks.Skein

namespace FarTopology.ConformalBlocks.IsHandleMap

open FarTopology.ConformalBlocks.Skein

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W W' : BordismB S.surface S'.surface}
  {P Q P' Q' : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}
  {j' : ℝ → S.surface.carrier → W'.carrier} {H : ℝ → S.surface.carrier → S.surface.carrier}

/-- Every component of the space of a handle meets the incoming end. -/
theorem exists_inEnd_mem_connectedComponent (hj : IsHandleMap G W P Q j) (w : W.carrier) :
    ∃ x, W.inEnd x ∈ connectedComponent w := by
  obtain ⟨-, hjc, hjs, -, -, -, ⟨ε, hε, hin⟩, -, -⟩ := hj
  obtain ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩ := hjs (mem_univ w)
  refine ⟨x, ?_⟩
  have hc : IsPreconnected ((fun s => j s x) '' Icc 0 t) :=
    isPreconnected_Icc.image _ (hjc.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩)
  refine hc.subset_connectedComponent ⟨t, right_mem_Icc.2 ht.1, rfl⟩ ⟨0, left_mem_Icc.2 ht.1, ?_⟩
  exact hin 0 ⟨le_rfl, hε⟩ x

/-- The top over the open discs and the open layer hold every interior point. -/
theorem cases_of_isInteriorPoint (hj : IsHandleMap G W P Q j) {w : W.carrier}
    (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    (∃ t ∈ Ioo (0 : ℝ) 1, ∃ x, j t x = w) ∨ ∃ z ∈ ball (0 : ℂ) 1, j 1 (P z) = w := by
  obtain ⟨⟨hP, hQ, hd, -⟩, hjc, hjs, hiff, -, -, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩, hopen⟩ := hj
  have hbd : ∀ v, v ∈ range W.inEnd ∪ range W.outEnd → ¬(𝓡∂ (2 + 1)).IsInteriorPoint v := by
    intro v hv
    refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 ?_
    show v ∈ (𝓡∂ (2 + 1)).boundary W.carrier
    rw [← W.range_boundaryMap]
    simpa [BordismB.boundaryMap, BordismB.inEnd, BordismB.outEnd] using hv
  obtain ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩ := hjs (mem_univ w)
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    exact absurd hw (hbd _ (Or.inl ⟨x, (hin 0 ⟨le_rfl, hε⟩ x).symm⟩))
  rcases ht.2.lt_or_eq with h1 | h1
  · exact Or.inl ⟨t, ⟨h0, h1⟩, x, rfl⟩
  subst h1
  by_cases hxP : x ∈ P '' ball 0 1
  · obtain ⟨z, hz, rfl⟩ := hxP
    exact Or.inr ⟨z, hz, rfl⟩
  by_cases hxQ : x ∈ Q '' ball 0 1
  · obtain ⟨z, hz, rfl⟩ := hxQ
    have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa using hz
    refine Or.inr ⟨_, hz', ((hiff 1 ht 1 ht _ _).2 (Or.inr ⟨rfl, rfl, _,
      ball_subset_closedBall hz', Or.inl ⟨rfl, ?_⟩⟩))⟩
    rw [Complex.conj_conj]
  refine absurd hw (hbd _ (Or.inr ?_))
  have hsurj : ∀ a, a ≠ (p : S.surface.carrier) → a ≠ q →
      ∃ y ∉ range G.seam, G.collapse y = a := fun a hp hq => by
    obtain ⟨y, hy, e⟩ := G.bijOn_collapse.surjOn (a := a) (by simp [hp, hq])
    exact ⟨y, hy, e⟩
  -- the points of the larger discs outside the unit discs
  have hring : ∀ (R : ℂ → S.surface.carrier) (r : S.points), IsMarkedDisc S r R →
      (∀ y ∉ range G.seam, ∀ z ∈ ball (0 : ℂ) 2, z ≠ 0 → G.collapse y = R z →
        W.outEnd y = j 1 (R (openDisc z))) →
      (∀ z, z ≠ 0 → R z ≠ p ∧ R z ≠ q) → ∀ v : ℂ, 1 ≤ ‖v‖ → ‖v‖ < 2 →
      j 1 (R v) ∈ range W.outEnd := by
    intro R r hR hR' hne
    have key : ∀ v : ℂ, 1 < ‖v‖ → ‖v‖ < 2 → j 1 (R v) ∈ range W.outEnd := by
      intro v hv hv2
      set z : ℂ := (2 * (‖v‖ - 1) / ‖v‖) • v with hz
      have hv0 : 0 < ‖v‖ := zero_lt_one.trans hv
      have hnz : ‖z‖ = 2 * (‖v‖ - 1) := by
        rw [hz, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le)]
        field_simp
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hnz]; linarith)
      obtain ⟨y, hy, e⟩ := hsurj (R z) (hne z hz0).1 (hne z hz0).2
      refine ⟨y, (hR' y hy z (mem_ball_zero_iff.2 (by rw [hnz]; linarith)) hz0 e).trans ?_⟩
      congr 2
      show ((1 + ‖z‖ / 2) / ‖z‖ : ℝ) • z = v
      rw [hnz, hz, smul_smul]
      have : (1 + 2 * (‖v‖ - 1) / 2) / (2 * (‖v‖ - 1)) * (2 * (‖v‖ - 1) / ‖v‖) = 1 := by
        have : ‖v‖ - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [this, one_smul]
    intro v hv hv2
    rcases hv.lt_or_eq with h | h
    · exact key v h hv2
    have hcl : IsClosed (range W.outEnd) := (isCompact_range W.outEnd.continuous).isClosed
    have hcont : Continuous fun s : ℝ => j 1 (R (s • v)) :=
      hjc.comp_continuous (continuous_const.prodMk
        (hR.continuous.comp (continuous_id.smul continuous_const)))
        fun s => ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
    have hlim : Tendsto (fun s : ℝ => j 1 (R (s • v))) (𝓝[>] 1) (𝓝 (j 1 (R v))) := by
      have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
      simpa using this
    refine hcl.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds one_lt_two)]
      with s hs hs'
    refine key _ ?_ ?_ <;> rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs.le), ← h,
      mul_one]
    exacts [hs, hs']
  have hout1 : ∀ {R : ℂ → S.surface.carrier} {z : ℂ}, x = R z → x ∉ R '' ball 0 1 → 1 ≤ ‖z‖ :=
    fun {R z} e h => le_of_not_gt fun hlt => h ⟨z, mem_ball_zero_iff.2 hlt, e.symm⟩
  by_cases hxP2 : x ∈ P '' ball 0 2
  · obtain ⟨z, hz, e⟩ := hxP2
    rw [← e]
    refine hring P p hP (fun y hy w hw hw0 h => (hopen y hy w hw hw0).1 h) (fun w hw0 => ⟨?_, ?_⟩) z
      (hout1 e.symm hxP) (mem_ball_zero_iff.1 hz)
    · rw [← hP.1]; exact fun h => hw0 (hP.2.2.1 h)
    · rw [← hQ.1]; exact fun h => Set.disjoint_left.1 hd (mem_range_self w) (h ▸ mem_range_self 0)
  by_cases hxQ2 : x ∈ Q '' ball 0 2
  · obtain ⟨z, hz, e⟩ := hxQ2
    rw [← e]
    refine hring Q q hQ (fun y hy w hw hw0 h => (hopen y hy w hw hw0).2 h) (fun w hw0 => ⟨?_, ?_⟩) z
      (hout1 e.symm hxQ) (mem_ball_zero_iff.1 hz)
    · rw [← hP.1]; exact fun h => Set.disjoint_right.1 hd (mem_range_self w) (h ▸ mem_range_self 0)
    · rw [← hQ.1]; exact fun h => hw0 (hQ.2.2.1 h)
  obtain ⟨y, hy, e⟩ := hsurj x (fun h => hxP ⟨0, mem_ball_self one_pos, hP.1.trans h.symm⟩)
    fun h => hxQ ⟨0, mem_ball_self one_pos, hQ.1.trans h.symm⟩
  refine ⟨y, ?_⟩
  show W.outCollar (halfLineMk 0, y) = j 1 x
  rw [hout 0 ⟨le_rfl, hε'⟩ y hy (by rw [e]; exact fun h => h.elim hxP2 hxQ2), sub_zero, e]

/-- The map of one handle space to another along a motion. -/
theorem exists_comparisonMap (hj : IsHandleMap G W P Q j) (hj' : IsHandleMap G W' P' Q' j')
    (hH : IsGlueingMotion c H)
    (hH1 : ∀ z ∈ closedBall (0 : ℂ) 1, H 1 (P z) = P' z ∧ H 1 (Q z) = Q' z) :
    ∃ F : C(W.carrier, W'.carrier),
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (j t x) = j' t (H (timeProfile t) x) := by
  obtain ⟨-, hjc, hjs, hiff, -, -, -, -, -⟩ := hj
  obtain ⟨-, hjc', -, hiff', -, -, -, -, -⟩ := hj'
  set K : Set (ℝ × S.surface.carrier) := Icc 0 1 ×ˢ univ
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_univ)
  have hsurj : Surjective fun v : K => uncurry j v := fun w => by
    obtain ⟨v, hv, rfl⟩ := hjs (mem_univ w)
    exact ⟨⟨v, hv⟩, rfl⟩
  have hquot : Topology.IsQuotientMap fun v : K => uncurry j v :=
    (hjc.domRestrict.isClosedMap).isQuotientMap hjc.domRestrict hsurj
  set f : K → W'.carrier := fun v => j' v.1.1 (H (timeProfile v.1.1) v.1.2) with hf
  have hfc : Continuous f :=
    hjc'.comp_continuous ((continuous_fst.comp continuous_subtype_val).prodMk
      (hH.contMDiff.continuous.comp ((contDiff_timeProfile.continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)))) fun v => ⟨v.2.1, mem_univ _⟩
  have hwell : ∀ v v' : K, uncurry j v = uncurry j v' → f v = f v' := by
    rintro ⟨⟨t, x⟩, ht, hx⟩ ⟨⟨t', x'⟩, ht', hx'⟩ he
    rcases (hiff t ht t' ht' x x').1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, z, hz, e⟩
    · rfl
    · have hz' : starRingEnd ℂ z ∈ closedBall (0 : ℂ) 1 := by simpa using hz
      show j' 1 (H (timeProfile 1) x) = j' 1 (H (timeProfile 1) x')
      rw [timeProfile_of_ge (by norm_num)]
      refine (hiff' 1 ht 1 ht _ _).2 (Or.inr ⟨rfl, rfl, z, hz, ?_⟩)
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨(hH1 z hz).1, (hH1 _ hz').2⟩
      · exact Or.inr ⟨(hH1 z hz).1, (hH1 _ hz').2⟩
  refine ⟨⟨fun w => f (surjInv hsurj w), hquot.continuous_iff.2 ?_⟩, fun t ht x => ?_⟩
  · rw [show ((fun w => f (surjInv hsurj w)) ∘ fun v : K => uncurry j v) = f from
      funext fun v => hwell _ _ (surjInv_eq hsurj _)]
    exact hfc
  · exact hwell _ ⟨(t, x), ht, mem_univ _⟩ (surjInv_eq hsurj (j t x))

/-- **Two spaces of handles of one glueing are homeomorphic along a motion**, by a map which is
regular at the interior points. -/
theorem exists_comparison (hj : IsHandleMap G W P Q j) (hj' : IsHandleMap G W' P' Q' j')
    (hH : IsGlueingMotion c H)
    (hH1 : ∀ z ∈ closedBall (0 : ℂ) 1, H 1 (P z) = P' z ∧ H 1 (Q z) = Q' z) :
    ∃ F : W.carrier ≃ₜ W'.carrier,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (j t x) = j' t (H (timeProfile t) x)) ∧
      ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F w := by
  obtain ⟨K, hK, hinv⟩ := hH.exists_symm
  obtain ⟨F, hF⟩ := exists_comparisonMap hj hj' hH hH1
  obtain ⟨F', hF'⟩ := exists_comparisonMap hj' hj hK fun z hz => by
    rw [← (hH1 z hz).1, ← (hH1 z hz).2, (hinv 1 _).1, (hinv 1 _).1]
    exact ⟨rfl, rfl⟩
  have h₁ : ∀ w, F' (F w) = w := fun w => by
    obtain ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩ := hj.2.2.1 (mem_univ w)
    show F' (F (j t x)) = j t x
    rw [hF t ht, hF' t ht, (hinv _ _).1]
  have h₂ : ∀ w, F (F' w) = w := fun w => by
    obtain ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩ := hj'.2.2.1 (mem_univ w)
    show F (F' (j' t x)) = j' t x
    rw [hF' t ht, hF t ht, (hinv _ _).2]
  refine ⟨⟨⟨F, F', h₁, h₂⟩, F.continuous, F'.continuous⟩, hF, fun w hw => ?_⟩
  rcases hj.cases_of_isInteriorPoint hw with ⟨t, ht, x, rfl⟩ | ⟨z, hz, rfl⟩
  · let D : (ℝ × S.surface.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
        (ℝ × S.surface.carrier) :=
      { toFun := fun a => (a.1, H (timeProfile a.1) a.2)
        invFun := fun a => (a.1, K (timeProfile a.1) a.2)
        left_inv := fun a => Prod.ext rfl (hinv _ _).1
        right_inv := fun a => Prod.ext rfl (hinv _ _).2
        contMDiff_toFun := contMDiff_fst.prodMk (hH.contMDiff.comp
          ((contDiff_timeProfile.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
        contMDiff_invFun := contMDiff_fst.prodMk (hK.contMDiff.comp
          ((contDiff_timeProfile.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) }
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := uncurry j) (w := (t, x))
      (j' := uncurry j' ∘ D) (hj.2.2.2.2.1 t ht x)
      ((D.isLocalDiffeomorph (t, x)).comp (K := 𝓡∂ (2 + 1)) (P := W'.carrier)
        (hj'.2.2.2.2.1 t ht _)) ?_
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show (t, x).1 ∈ Ioo (0 : ℝ) 1 from ht)] with a ha
    exact hF a.1 (Ioo_subset_Icc_self ha) a.2
  · have hv : ((1 : ℝ), z) ∈ Ioo (0 : ℝ) 2 ×ˢ ball (0 : ℂ) 1 := ⟨⟨one_pos, one_lt_two⟩, hz⟩
    have hw : arcMap j P Q ((1 : ℝ), z) = j 1 (P z) := if_pos le_rfl
    rw [← hw]
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := arcMap j P Q)
      (j' := arcMap j' P' Q') (hj.2.2.2.2.2.1 _ hv) (hj'.2.2.2.2.2.1 _ hv) ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds
      (show ((1 : ℝ), z) ∈ Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ ball (0 : ℂ) 1 from
        ⟨⟨by norm_num, by norm_num⟩, hz⟩)] with a ha
    have hb : a.2 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall ha.2
    have hb' : starRingEnd ℂ a.2 ∈ closedBall (0 : ℂ) 1 := by simpa using hb
    show F (arcMap j P Q a) = arcMap j' P' Q' a
    unfold arcMap
    split
    · rw [hF _ ⟨by linarith [ha.1.1], by assumption⟩, timeProfile_of_ge (by linarith [ha.1.1]),
        (hH1 _ hb).1]
    · rw [hF _ ⟨by linarith [ha.1.2], by linarith [ha.1.1]⟩,
        timeProfile_of_ge (by linarith [ha.1.2]), (hH1 _ hb').2]

/-- **A comparison keeps the incoming end**: along a motion it is the identity on a collar of
it. -/
theorem comparison_inCollar (hj : IsHandleMap G W P Q j) (hj' : IsHandleMap G W' P' Q' j')
    (hH : IsGlueingMotion c H) {F : W.carrier → W'.carrier}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (j t x) = j' t (H (timeProfile t) x)) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Ico 0 ε, ∀ x,
      F (W.inCollar (halfLineMk t, x)) = W'.inCollar (halfLineMk t, x) := by
  obtain ⟨-, -, -, -, -, -, ⟨ε, hε, hin⟩, -, -⟩ := hj
  obtain ⟨-, -, -, -, -, -, ⟨ε', hε', hin'⟩, -, -⟩ := hj'
  refine ⟨min (min ε ε') (1 / 8), lt_min (lt_min hε hε') (by norm_num), fun t ht x => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (lt_min_iff.1 ht.2).imp_left lt_min_iff.1
  rw [← hin t ⟨ht.1, h₁⟩, ← hin' t ⟨ht.1, h₂⟩, hF t ⟨ht.1, by linarith⟩,
    timeProfile_of_le h₃.le, hH.zero]

end FarTopology.ConformalBlocks.IsHandleMap

end
