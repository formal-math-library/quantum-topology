/-
The Lagrangian subspaces across the space of a handle.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Components
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapClasses
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.DiscFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan

/-!
# The Lagrangian subspaces across a handle

The space of a handle maps to the surface with the two points of the glueing identified, by
forgetting the height and shrinking the two discs.  On the ends this is the natural map and the
collapse followed by it.  So the space carries the real span of the Lagrangian subgroup of
either surface to that of the other.

## Main definitions

* `FarTopology.ConformalBlocks.shrinkDiscs`: the homotopy which shrinks two discs to points.

## Main results

* `FarTopology.ConformalBlocks.IsHandleMap.exists_pinch`: the map to the pinched surface.
* `FarTopology.ConformalBlocks.IsHandleMap.pushLagrangian_eq`,
  `FarTopology.ConformalBlocks.IsHandleMap.pullLagrangian_eq`: the carried subspaces.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Function Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The factor which shrinks the unit disc to its centre and fixes everything from the radius `2`
on; it is inverse to opening the puncture. -/
def shrinkFactor (w : ℂ) : ℝ :=
  max 0 (min 1 (2 - 2 / max ‖w‖ 1))

/-- The factor is continuous. -/
theorem continuous_shrinkFactor : Continuous shrinkFactor := by
  unfold shrinkFactor
  refine continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_const.div (continuous_norm.max continuous_const) fun w => ?_)))
  exact ne_of_gt (lt_of_lt_of_le one_pos (le_max_right _ _))

/-- The unit disc goes to the centre. -/
theorem shrinkFactor_of_le {w : ℂ} (h : ‖w‖ ≤ 1) : shrinkFactor w = 0 := by
  simp [shrinkFactor, max_eq_right h]

/-- Far points stay. -/
theorem shrinkFactor_of_two_le {w : ℂ} (h : 2 ≤ ‖w‖) : shrinkFactor w = 1 := by
  have hw : (0 : ℝ) < ‖w‖ := by linarith
  have h2 : 2 / ‖w‖ ≤ 1 := (div_le_one hw).2 h
  rw [shrinkFactor, max_eq_left (show (1 : ℝ) ≤ ‖w‖ by linarith), min_eq_left (by linarith),
    max_eq_right zero_le_one]

/-- The factor undoes the opening of the puncture. -/
theorem shrinkFactor_smul_openDisc {z : ℂ} (hz : z ∈ ball (0 : ℂ) 2) (h0 : z ≠ 0) :
    shrinkFactor (openDisc z) • openDisc z = z := by
  rw [mem_ball_zero_iff] at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have ho : ‖openDisc z‖ = 1 + ‖z‖ / 2 := by
    rw [openDisc, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  have hg : shrinkFactor (openDisc z) = ‖z‖ / (1 + ‖z‖ / 2) := by
    rw [shrinkFactor, ho, max_eq_left (show (1 : ℝ) ≤ 1 + ‖z‖ / 2 by linarith)]
    have e : 2 - 2 / (1 + ‖z‖ / 2) = ‖z‖ / (1 + ‖z‖ / 2) := by field_simp; ring
    rw [e, min_eq_right ((div_le_one (by linarith)).2 (by linarith)),
      max_eq_right (by positivity)]
  rw [hg, openDisc, smul_smul]
  have e : ‖z‖ / (1 + ‖z‖ / 2) * ((1 + ‖z‖ / 2) / ‖z‖) = 1 := by field_simp
  rw [e, one_smul]

variable {X : Type} (P Q : ℂ → X)

open Classical in
/-- The homotopy from the identity to the map which shrinks the discs `P` and `Q`. -/
def shrinkDiscs (v : I × X) : X :=
  if v.2 ∈ range P then
    P (((1 - (v.1 : ℝ)) + v.1 * shrinkFactor (invFun P v.2)) • invFun P v.2)
  else if v.2 ∈ range Q then
    Q (((1 - (v.1 : ℝ)) + v.1 * shrinkFactor (invFun Q v.2)) • invFun Q v.2)
  else v.2

variable {P Q}

theorem shrinkDiscs_left (hP : Injective P) (s : I) (z : ℂ) :
    shrinkDiscs P Q (s, P z) = P (((1 - (s : ℝ)) + s * shrinkFactor z) • z) := by
  rw [shrinkDiscs, if_pos ⟨z, rfl⟩, leftInverse_invFun hP z]

theorem shrinkDiscs_right (hQ : Injective Q) (hd : Disjoint (range P) (range Q)) (s : I) (z : ℂ) :
    shrinkDiscs P Q (s, Q z) = Q (((1 - (s : ℝ)) + s * shrinkFactor z) • z) := by
  rw [shrinkDiscs, if_neg (disjoint_right.1 hd ⟨z, rfl⟩), if_pos ⟨z, rfl⟩,
    leftInverse_invFun hQ z]

/-- Points outside the discs of radius `2` stay. -/
theorem shrinkDiscs_of_far (hP : Injective P) (hQ : Injective Q) (s : I) {x : X}
    (hx : x ∉ P '' ball 0 2 ∪ Q '' ball 0 2) : shrinkDiscs P Q (s, x) = x := by
  have key : ∀ {R : ℂ → X}, x ∉ R '' ball 0 2 → ∀ z, R z = x →
      ((1 - (s : ℝ)) + s * shrinkFactor z) • z = z := fun {R} h z hz => by
    have h2 : 2 ≤ ‖z‖ := not_lt.1 fun h' => h ⟨z, mem_ball_zero_iff.2 h', hz⟩
    rw [shrinkFactor_of_two_le h2, mul_one, sub_add_cancel, one_smul]
  unfold shrinkDiscs
  split_ifs with h1 h2
  · obtain ⟨z, rfl⟩ := h1
    rw [leftInverse_invFun hP z, key (fun h => hx (Or.inl h)) z rfl]
  · obtain ⟨z, rfl⟩ := h2
    rw [leftInverse_invFun hQ z, key (fun h => hx (Or.inr h)) z rfl]
  · rfl

/-- The homotopy starts at the identity. -/
theorem shrinkDiscs_zero (hP : Injective P) (hQ : Injective Q) (x : X) :
    shrinkDiscs P Q ((0 : I), x) = x := by
  unfold shrinkDiscs
  split_ifs with h1 h2
  · obtain ⟨z, rfl⟩ := h1
    simp [leftInverse_invFun hP z]
  · obtain ⟨z, rfl⟩ := h2
    simp [leftInverse_invFun hQ z]
  · rfl

variable [TopologicalSpace X] [T2Space X]

/-- The homotopy is continuous for two disjoint open embeddings of the plane. -/
theorem continuous_shrinkDiscs (hP : IsOpenEmbedding P) (hQ : IsOpenEmbedding Q)
    (hd : Disjoint (range P) (range Q)) : Continuous (shrinkDiscs P Q) := by
  have key : ∀ {R : ℂ → X}, IsOpenEmbedding R → Continuous (fun v : I × ℂ =>
      R (((1 - (v.1 : ℝ)) + v.1 * shrinkFactor v.2) • v.2)) := fun {R} hR =>
    hR.continuous.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_shrinkFactor.comp continuous_snd))).smul continuous_snd)
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
  have near : ∀ {R : ℂ → X}, IsOpenEmbedding R → (∀ (t : I) z, shrinkDiscs P Q (t, R z) =
      R (((1 - (t : ℝ)) + t * shrinkFactor z) • z)) → x ∈ range R →
      ContinuousAt (shrinkDiscs P Q) (s, x) := by
    intro R hR hval hx
    obtain ⟨z, rfl⟩ := hx
    have hmap := ((Homeomorph.refl I).isOpenEmbedding.prodMap hR).map_nhds_eq (s, z)
    show Tendsto _ (𝓝 (Prod.map id R (s, z))) _
    rw [show 𝓝 (Prod.map id R (s, z)) = Filter.map (Prod.map id R) (𝓝 (s, z)) from hmap.symm,
      tendsto_map'_iff]
    show Tendsto _ _ (𝓝 (shrinkDiscs P Q (s, R z)))
    rw [hval s z]
    exact ((key hR).tendsto (s, z)).congr fun v => (hval v.1 v.2).symm
  by_cases h1 : x ∈ range P
  · exact near hP (shrinkDiscs_left hP.injective) h1
  by_cases h2 : x ∈ range Q
  · exact near hQ (shrinkDiscs_right hQ.injective hd) h2
  · have hc : IsClosed (P '' closedBall 0 2 ∪ Q '' closedBall 0 2) :=
      (((isCompact_closedBall (0 : ℂ) 2).image hP.continuous).union
        ((isCompact_closedBall (0 : ℂ) 2).image hQ.continuous)).isClosed
    have hx : x ∉ P '' closedBall 0 2 ∪ Q '' closedBall 0 2 := fun h =>
      h.elim (fun h => h1 (image_subset_range _ _ h)) fun h => h2 (image_subset_range _ _ h)
    have hev : ∀ᶠ v in 𝓝 (s, x), v.2 = shrinkDiscs P Q v := by
      filter_upwards [(continuous_snd.tendsto (s, x)).eventually (hc.isOpen_compl.mem_nhds hx)]
        with v hv
      exact (shrinkDiscs_of_far hP.injective hQ.injective v.1 fun h => hv
        (h.imp (image_mono ball_subset_closedBall ·) (image_mono ball_subset_closedBall ·))).symm
    exact ContinuousAt.congr continuous_snd.continuousAt hev

namespace IsHandleMap

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W : BordismB S.surface S'.surface}
  {P Q : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}

/-- **The space of a handle maps to the pinched surface**, as the natural map up to homotopy on
the incoming end and as the collapse followed by it on the outgoing one. -/
theorem exists_pinch (h : IsHandleMap G W P Q j) :
    ∃ ρ : C(W.carrier, Pinch (p : S.surface.carrier) q),
      (ρ.comp W.inEnd).Homotopic (pinchMap (p : S.surface.carrier) q) ∧
        ∀ y, ρ (W.outEnd y) = pinchMap (p : S.surface.carrier) q (G.collapse y) := by
  obtain ⟨⟨hP, hQ, hd, -⟩, hjc, hjs, hiff, -, -, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩, hopen⟩ := h
  set n := pinchMap (p : S.surface.carrier) (q : S.surface.carrier) with hn
  have hshc : Continuous (shrinkDiscs P Q) :=
    continuous_shrinkDiscs hP.isOpenEmbedding hQ.isOpenEmbedding hd
  set sh : C(S.surface.carrier, S.surface.carrier) :=
    ⟨fun x => shrinkDiscs P Q (1, x), hshc.comp (continuous_const.prodMk continuous_id)⟩ with hshdef
  have hshP : ∀ z, sh (P z) = P (shrinkFactor z • z) := fun z => by
    simp [hshdef, shrinkDiscs_left hP.2.2.1]
  have hshQ : ∀ z, sh (Q z) = Q (shrinkFactor z • z) := fun z => by
    simp [hshdef, shrinkDiscs_right hQ.2.2.1 hd]
  -- the space is a quotient of the cylinder
  set K : Set (ℝ × S.surface.carrier) := Icc 0 1 ×ˢ univ
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_univ)
  have hsurj : Surjective fun v : K => uncurry j v := fun w => by
    obtain ⟨v, hv, rfl⟩ := hjs (mem_univ w)
    exact ⟨⟨v, hv⟩, rfl⟩
  have hquot : IsQuotientMap fun v : K => uncurry j v :=
    (hjc.domRestrict.isClosedMap).isQuotientMap hjc.domRestrict hsurj
  have hwell : ∀ v v' : K, uncurry j v = uncurry j v' → n (sh v.1.2) = n (sh v'.1.2) := by
    rintro ⟨⟨t, x⟩, ht, _⟩ ⟨⟨t', x'⟩, ht', _⟩ he
    rcases (hiff t ht t' ht' x x').1 he with ⟨-, e'⟩ | ⟨-, -, z, hz, e'⟩
    · exact congrArg (fun x => n (sh x)) e'
    · have h1 : shrinkFactor z = 0 := shrinkFactor_of_le (mem_closedBall_zero_iff.1 hz)
      have h2 : shrinkFactor (starRingEnd ℂ z) = 0 :=
        shrinkFactor_of_le (by simpa using mem_closedBall_zero_iff.1 hz)
      have hpq : n (sh (P z)) = n (sh (Q (starRingEnd ℂ z))) := by
        rw [hshP, hshQ, h1, h2, zero_smul, zero_smul, hP.1, hQ.1]
        exact pinchMap_left_eq_right _ _
      rcases e' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact (congrArg (fun x => n (sh x)) e₁).trans
          (hpq.trans (congrArg (fun x => n (sh x)) e₂.symm))
      · exact (congrArg (fun x => n (sh x)) e₂).trans
          (hpq.symm.trans (congrArg (fun x => n (sh x)) e₁.symm))
  let ρf : W.carrier → Pinch (p : S.surface.carrier) q :=
    fun w => n (sh (surjInv hsurj w).1.2)
  have hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρf (j t x) = n (sh x) := fun t ht x =>
    hwell _ ⟨(t, x), ht, mem_univ _⟩ (surjInv_eq hsurj (j t x))
  let ρ : C(W.carrier, Pinch (p : S.surface.carrier) q) := ⟨ρf, hquot.continuous_iff.2 <| by
    rw [show ρf ∘ (fun v : K => uncurry j v) = fun v : K => n (sh v.1.2) from
      funext fun v => hρ _ v.2.1 _]
    exact (n.comp sh).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  refine ⟨ρ, ?_, ?_⟩
  · have e : ρ.comp W.inEnd = n.comp sh := ContinuousMap.ext fun x => by
      show ρf (W.inCollar (Manifold.halfLineMk 0, x)) = n (sh x)
      rw [← hin 0 ⟨le_rfl, hε⟩ x, hρ 0 h01.1]
    rw [e]
    have H : (ContinuousMap.id S.surface.carrier).Homotopic sh :=
      ⟨⟨⟨shrinkDiscs P Q, hshc⟩, fun x => shrinkDiscs_zero hP.2.2.1 hQ.2.2.1 x, fun x => rfl⟩⟩
    have H' := (ContinuousMap.Homotopic.refl n).comp H
    rw [ContinuousMap.comp_id] at H'
    exact H'.symm
  · have hcomp : Continuous fun y => ρ (W.outEnd y) := ρ.continuous.comp W.outEnd.continuous
    -- off the seam, then everywhere
    have hoff : ∀ y ∈ (range G.seam)ᶜ, ρ (W.outEnd y) = n (G.collapse y) := by
      intro y hy
      by_cases hfar : G.collapse y ∈ P '' ball 0 2 ∪ Q '' ball 0 2
      · rcases hfar with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
        · have hz0 : z ≠ 0 := fun h0 => hy ((G.mem_range_seam_iff y).2 (by
            rw [← hzy, h0, hP.1]))
          rw [(hopen y hy z hz hz0).1 hzy.symm]
          show ρf (j 1 _) = _
          rw [hρ 1 h01.2, hshP, shrinkFactor_smul_openDisc hz hz0, hzy]
        · have hz0 : z ≠ 0 := fun h0 => G.collapse_ne_right y (by rw [← hzy, h0, hQ.1])
          rw [(hopen y hy z hz hz0).2 hzy.symm]
          show ρf (j 1 _) = _
          rw [hρ 1 h01.2, hshQ, shrinkFactor_smul_openDisc hz hz0, hzy]
      · show ρf (W.outCollar (Manifold.halfLineMk 0, y)) = _
        rw [hout 0 ⟨le_rfl, hε'⟩ y hy hfar, sub_zero, hρ 1 h01.2]
        show n (shrinkDiscs P Q (1, G.collapse y)) = _
        rw [shrinkDiscs_of_far hP.2.2.1 hQ.2.2.1 1 hfar]
    intro y
    have := CurveGlueing.t2Space_pinch (p : S.surface.carrier) q
    exact congrFun (Continuous.ext_on G.dense_compl_range_seam hcomp G.continuous_pinch hoff) y

/-- The classes of the pinched surface on the space of a handle, read at the two ends. -/
theorem exists_class (h : IsHandleMap G W P Q j)
    (b : singularCohomologyB ℤ (Pinch (p : S.surface.carrier) q) ℤ 1) :
    ∃ w : singularCohomologyB ℝ W.carrier ℝ 1,
      singularCohomologyB.map ℝ ℝ 1 W.inEnd w = intClassMap S.surface.carrier 1
          (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b) ∧
      singularCohomologyB.map ℝ ℝ 1 W.outEnd w = intClassMap S'.surface.carrier 1
          (singularCohomologyB.map ℤ ℤ 1
            (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
              C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) b) := by
  obtain ⟨ρ, hin, hout⟩ := h.exists_pinch
  refine ⟨singularCohomologyB.map ℝ ℝ 1 ρ (intClassMap _ 1 b), ?_, ?_⟩
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hin, map_intClassMap]
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show ρ.comp W.outEnd = (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y),
        G.continuous_pinch⟩ : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) from
        ContinuousMap.ext hout, map_intClassMap]

/-- **A handle carries the span of the Lagrangian subgroup forwards** to that of the glued
surface. -/
theorem pushLagrangian_eq (h : IsHandleMap G W P Q j) :
    W.pushLagrangian (Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian)) =
      Submodule.span ℝ (intClassMap S'.surface.carrier 1 '' S'.lagrangian) := by
  obtain ⟨β, hβ, hL⟩ := isLagrangianB_span_intClassMap S
  obtain ⟨β', hβ', hL'⟩ := isLagrangianB_span_intClassMap S'
  refine le_antisymm (hL'.2 _ ?_ (isLagrangianB_pushLagrangian W hβ hβ' hL).1) ?_ <;>
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [G.lagrangian_eq] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    obtain ⟨w, hw, hw'⟩ := h.exists_class b
    refine ⟨w, ?_, hw'⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [hw]
    exact Submodule.subset_span ⟨_, hb, rfl⟩

/-- **A handle carries the span of the glued Lagrangian subgroup backwards** to that of the
surface. -/
theorem pullLagrangian_eq (h : IsHandleMap G W P Q j) :
    W.pullLagrangian (Submodule.span ℝ (intClassMap S'.surface.carrier 1 '' S'.lagrangian)) =
      Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian) := by
  obtain ⟨β, hβ, hL⟩ := isLagrangianB_span_intClassMap S
  obtain ⟨β', hβ', hL'⟩ := isLagrangianB_span_intClassMap S'
  refine le_antisymm (hL.2 _ ?_ (isLagrangianB_pullLagrangian W hβ hβ' hL').1) ?_ <;>
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := exists_map_pinchMap_eq G.isGlueingMap.1 a
    obtain ⟨w, hw, hw'⟩ := h.exists_class b
    refine ⟨w, ?_, by rw [hw, hb]⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [hw']
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [G.lagrangian_eq]
    exact ⟨b, show singularCohomologyB.map ℤ ℤ 1 _ b ∈ S.lagrangian by rw [hb]; exact ha, rfl⟩

end IsHandleMap

end FarTopology.ConformalBlocks

end
