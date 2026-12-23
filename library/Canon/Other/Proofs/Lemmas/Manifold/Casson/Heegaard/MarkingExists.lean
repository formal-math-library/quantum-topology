import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Other.Proofs.Lemmas.Manifold.Double.SheetChart
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Glue
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Group
import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CrossingParameter
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.SplittingSurface
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcOrbit
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleCrossing
import Canon.Other.Proofs.Manifold.Casson.Heegaard

/-!
# Every Heegaard splitting has a marking

The boundary of a handlebody is the surface of the rounded handlebody, so the standard loops of
that surface give standard generators of the splitting surface. The two curves of the first handle
cross once, and collars of the two handlebodies at their crossing make a chart of the manifold in
which they are axes. If that chart reverses orientation, its second axis is reversed and the
generators are reflected.

## Main results

* `Canon.CassonHeegaard.nonempty_heegaardMarking`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.CassonHeegaard

open HandlebodyProfile RegularFunction CharacterVariety CharacterVariety.HandlebodyDensity

variable {M : Type*} [TopologicalSpace M] {g : ℕ}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Along the axis `i` the map `φ` runs as the curve `c`, in the same direction. -/
def AlongAxis (φ : EuclideanSpace ℝ (Fin 3) → M) (i : Fin 3) (c : ℝ → M) : Prop :=
  ∀ᶠ r : ℝ in 𝓝 0, ∃ s, φ (EuclideanSpace.single i s) = c r ∧ (0 < r → 0 < s) ∧ (r < 0 → s < 0)

/-- At the crossing of two transverse curves of the surface there is a chart of the manifold with
the handlebodies as half spaces, the first curve along the first axis and the second curve, run
backwards, along the second. -/
theorem exists_crossingEmbedding {U V : Set M} {hU hV : EuclideanSpace ℝ (Fin 3) → M}
    {ψU : Surface g ≃ₜ ↥(U ∩ V)} (PU : IsSideParametrisation U V hU ψU)
    {ψV : Surface g ≃ₜ ↥(V ∩ U)} (PV : IsSideParametrisation V U hV ψV)
    {γ η : SimpleClosedCurve (𝓡 2) (Surface g)} (h0 : γ 0 = η 0) (ht : γ.IsTransverse η) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding φ ∧
      φ ⁻¹' U = {v | v 2 ≤ 0} ∧ φ ⁻¹' V = {v | 0 ≤ v 2} ∧ φ 0 = hU (incl (γ 0)) ∧
      AlongAxis φ 0 (fun r => hU (incl (γ r))) ∧
      AlongAxis φ 1 (fun r => hU (incl (η (-r)))) := by
  set x := γ 0 with hx
  -- the curves in the chart at their meeting
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun r => proj x (incl (γ r)) with hcdef
  set d : ℝ → EuclideanSpace ℝ (Fin 2) := fun r => proj x (incl (η (-r))) with hddef
  have hsm : ∀ δ : SimpleClosedCurve (𝓡 2) (Surface g),
      ContDiff ℝ 1 fun r => proj x (incl (δ r)) := fun δ =>
    (((proj x).contDiff.contMDiff.comp (contMDiff_incl.comp δ.contMDiff_toFun)).contDiff).of_le
      (by simp)
  have hvel : ∀ δ : SimpleClosedCurve (𝓡 2) (Surface g), δ 0 = x →
      HasDerivAt (fun r => proj x (incl (δ r))) (δ.velocity 0) 0 := fun δ hδ => by
    have h := ((δ.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt (x := (0 : ℝ))).2
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, chartAt_self_eq,
      modelWithCornersSelf_coe, range_id] at h
    have h' : HasFDerivAt (fun r => proj x (incl (δ r)))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) δ.toFun 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (0 : ℝ) := by
      rw [show (fun r => proj x (incl (δ r))) = fun r => chartAt (EuclideanSpace ℝ (Fin 2))
        (δ 0) (δ r) by rw [hδ]; rfl]
      exact h.hasFDerivAt univ_mem
    have key : ∀ (f : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)),
        HasFDerivAt f L 0 → HasDerivAt f (L 1) 0 := fun f L hL => hL.hasDerivAt
    exact key _ _ h'
  have hspan : Submodule.span ℝ {deriv c 0, deriv d 0} = ⊤ := by
    have hd : HasDerivAt d (-η.velocity 0) 0 := by
      have := (show HasDerivAt (fun r => proj x (incl (η r))) (η.velocity 0) (-(0 : ℝ)) by
        rw [neg_zero]; exact hvel η h0.symm).scomp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).neg)
      simpa [hddef, Function.comp_def] using this
    rw [(hvel γ rfl).deriv, hd.deriv, eq_top_iff, ← ht 0 0 h0, Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.mem_span_pair.2 ⟨0, -1, by simp⟩
  obtain ⟨F, hF0, hFx, hFax⟩ := exists_crossingParameter (hsm γ)
    ((hsm η).comp contDiff_neg)
    (by simpa using congrArg (fun y => proj x (incl y)) h0) hspan
  set chx := chartAt (EuclideanSpace ℝ (Fin 2)) x with hchx
  set D := F.source ∩ F ⁻¹' chx.target
  have hDo : IsOpen D := F.isOpen_inter_preimage chx.open_target
  have hD : D ∈ 𝓝 0 := hDo.mem_nhds ⟨hF0, by
    show F 0 ∈ chx.target
    rw [hFx]; exact chx.map_source (mem_chart_source _ x)⟩
  set Y : EuclideanSpace ℝ (Fin 2) → Surface g := fun v => chx.symm (F v)
  set G : Surface g → Surface g := fun y => ψV.symm ⟨(ψU y : M), (ψU y).2.2, (ψU y).2.1⟩
  have hG : Continuous G :=
    ψV.symm.continuous.comp ((continuous_subtype_val.comp ψU.continuous).subtype_mk _)
  set Z : EuclideanSpace ℝ (Fin 2) → Surface g := fun v => G (Y v)
  have hY : ContinuousOn Y D :=
    chx.continuousOn_symm.comp (F.continuousOn.mono inter_subset_left) fun v hv => hv.2
  have hYi : InjOn Y D := fun v hv w hw e => F.injOn hv.1 hw.1 (chx.symm.injOn hv.2 hw.2 e)
  have hZ : ContinuousOn Z D := hG.comp_continuousOn hY
  have hZi : InjOn Z D := fun v hv w hw e => hYi hv hw (ψU.injective (Subtype.ext (by
    have := congrArg Subtype.val (ψV.symm.injective e); exact this)))
  obtain ⟨W, A, hW, hAc, hAi, hAU, hA0⟩ := exists_sideMap (f := regular g) (S := U) (T := V)
    PU.continuousOn PU.injOn (fun q hq => PU.image_eq.subset (mem_image_of_mem hU hq)) PU.mem_iff
    hD hY hYi (ε := -1) (by norm_num)
  obtain ⟨W', B, hW', hBc, hBi, hBV, hB0⟩ := exists_sideMap (f := regular g) (S := V) (T := U)
    PV.continuousOn PV.injOn (fun q hq => PV.image_eq.subset (mem_image_of_mem hV hq)) PV.mem_iff
    hD hZ hZi (ε := 1) (by norm_num)
  simp only [neg_one_mul, neg_nonneg] at hAc hAi hAU
  simp only [one_mul] at hBc hBi hBV
  obtain ⟨φ, hφ, hφU, hφV, hφ0, hφax⟩ := exists_openEmbedding_of_halves
    (W := W ∩ W') (inter_mem hW hW') (hAc.mono (by gcongr; exact inter_subset_left))
    (hAi.mono (by gcongr; exact inter_subset_left))
    (hBc.mono (by gcongr; exact inter_subset_right))
    (hBi.mono (by gcongr; exact inter_subset_right))
    (fun v hv => hAU v hv.1) (fun v hv => hBV v hv.2) fun v hv hv0 => by
      rw [hA0 v hv.1 hv0, hB0 v hv.2 hv0, PV.apply_incl, PU.apply_incl]
      simp [Z, G]
  -- on the axes
  have hx0 : Y 0 = x := by
    show chx.symm (F 0) = x
    rw [hFx]; exact chx.left_inv (mem_chart_source _ x)
  have hbase : φ 0 = hU (incl x) := by
    rw [hφ0, hA0 0 (mem_of_mem_nhds hW) (by simp)]
    rw [show (!₂[(0 : EuclideanSpace ℝ (Fin 3)) 0, (0 : EuclideanSpace ℝ (Fin 3)) 1] :
      EuclideanSpace ℝ (Fin 2)) = 0 by ext i; fin_cases i <;> simp, hx0]
  have hax : ∀ (i : Fin 3) (j : Fin 2) (δ : ℝ → Surface g), i ≠ 2 →
      (∀ r, (!₂[(EuclideanSpace.single i r : EuclideanSpace ℝ (Fin 3)) 0,
        (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) =
          EuclideanSpace.single j r) →
      Continuous δ → δ 0 = x → (∀ r, F (EuclideanSpace.single j r) = proj x (incl (δ r))) →
      AlongAxis φ i (fun r => hU (incl (δ r))) := by
    intro i j δ hi hij hδ hδ0 hFδ
    have hev : ∀ᶠ r : ℝ in 𝓝 0, δ r ∈ chx.source :=
      hδ.continuousAt.preimage_mem_nhds (chx.open_source.mem_nhds (hδ0 ▸ mem_chart_source _ x))
    have hWr : ∀ᶠ r : ℝ in 𝓝 0, (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin 3)) ∈ W :=
      (((PiLp.continuous_toLp 2 _).comp (continuous_single (A := fun _ : Fin 3 => ℝ) i)).tendsto'
        0 0 (by simp)).eventually hW
    filter_upwards [hφax i hi, hev, hWr] with r ⟨s, hs, hsg⟩ hr hrW
    refine ⟨s, ?_, hsg⟩
    rw [hs, hA0 _ hrW (by simp [hi.symm]), hij]
    show hU (incl (chx.symm (F (EuclideanSpace.single j r)))) = _
    rw [hFδ]
    exact congrArg (fun y => hU (incl y)) (chx.left_inv hr)
  refine ⟨φ, hφ, hφU, hφV, hbase, hax 0 0 γ (by decide) (fun r => ?_)
    γ.contMDiff_toFun.continuous rfl fun r => (hFax r).1,
    hax 1 1 (fun r => η (-r)) (by decide) (fun r => ?_)
      (η.contMDiff_toFun.continuous.comp continuous_neg) (by simp [h0]) fun r => (hFax r).2⟩ <;>
    ext k <;> fin_cases k <;> simp

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A loop that follows a periodic curve leaves and returns along the axis. -/
theorem AlongAxis.eventually_loop {φ : EuclideanSpace ℝ (Fin 3) → M} {i : Fin 3} {c : ℝ → M}
    (h : AlongAxis φ i c) (hc : Function.Periodic c 1) :
    ∀ᶠ t : I in 𝓝[≠] 0, (∃ s > 0, c t = φ (EuclideanSpace.single i s)) ∧
      ∃ s < 0, c (σ t : ℝ) = φ (EuclideanSpace.single i s) := by
  have h1 : ∀ᶠ t : I in 𝓝 0, ∃ s, φ (EuclideanSpace.single i s) = c t ∧
      (0 < (t : ℝ) → 0 < s) ∧ ((t : ℝ) < 0 → s < 0) :=
    (continuous_subtype_val.tendsto' 0 0 (by simp)).eventually h
  have h2 : ∀ᶠ t : I in 𝓝 0, ∃ s, φ (EuclideanSpace.single i s) = c (-(t : ℝ)) ∧
      (0 < -(t : ℝ) → 0 < s) ∧ (-(t : ℝ) < 0 → s < 0) :=
    ((continuous_subtype_val.neg).tendsto' 0 0 (by simp)).eventually h
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
    with t ⟨s, hs, hsp, _⟩ ⟨s', hs', _, hsn⟩ ht
  have ht' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm)
  refine ⟨⟨s, hsp ht', hs.symm⟩, s', hsn (neg_lt_zero.2 ht'), ?_⟩
  rw [hs', unitInterval.coe_symm_eq, show 1 - (t : ℝ) = -(t : ℝ) + 1 by ring, hc]

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- A chart in which two curves are axes, or the one with the second axis turned round, preserves
orientation. -/
theorem exists_positive_chart [ConnectedSpace M] (o : ManifoldOrientation (𝓡 3) M) {U V : Set M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOpenEmbedding φ)
    (hU : φ ⁻¹' U = {v | v 2 ≤ 0}) (hV : φ ⁻¹' V = {v | 0 ≤ v 2}) {c d : ℝ → M}
    (hc : AlongAxis φ 0 c) (hd : AlongAxis φ 1 d) :
    ∃ φ', IsOpenEmbedding φ' ∧ IsTopologicallyOrientationPreserving (standardOrientation 3) o φ' ∧
      φ' ⁻¹' U = {v | v 2 ≤ 0} ∧ φ' ⁻¹' V = {v | 0 ≤ v 2} ∧ φ' 0 = φ 0 ∧
      AlongAxis φ' 0 c ∧ (AlongAxis φ' 1 d ∨ AlongAxis φ' 1 fun r => d (-r)) := by
  rcases isTopologicallyOrientationPreserving_or_neg o hφ with h | h
  · exact ⟨φ, hφ, h, hU, hV, rfl, hc, .inl hd⟩
  set F := coordScale 1 (-1)
  have hFF : ∀ v, F (F v) = v := fun v => by
    ext l
    by_cases hl : l = 1 <;> simp [F, coordScale_apply, hl]
  let Fh : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    ⟨⟨F, F, hFF, hFF⟩, F.continuous, F.continuous⟩
  have hF2 : ∀ v, F v 2 = v 2 := fun v => by simp [F, coordScale_apply]
  have hF : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (-standardOrientation 3) F 0 := by
    have hd : differential (𝓡 3) (𝓡 3) F 0 = F := by
      show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F 0 = F
      rw [mfderiv_eq_fderiv]
      exact F.fderiv
    refine PreservesOrientationAt.isTopologicallyOrientationPreservingAt ?_ F.continuous
      F.differentiableAt.mdifferentiableAt (by rw [hd]; exact Fh.bijective)
    show PreservesOrientation (differential (𝓡 3) (𝓡 3) F 0).toLinearMap (euclideanOrientation 3)
      (-euclideanOrientation 3)
    rw [hd]
    exact preservesOrientation_euclidean_of_det.2 (by simp [F, det_coordScale])
  have hat : IsTopologicallyOrientationPreservingAt (standardOrientation 3) o (φ ∘ F) 0 :=
    (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
      F.continuous.continuousOn
      Fh.injective.injOn isOpen_univ (mem_univ _) hφ.continuous.continuousOn hφ.injective.injOn
      hF).2 (h.at _)
  have hsingle : ∀ (i : Fin 3) (s : ℝ), F (EuclideanSpace.single i s) =
      EuclideanSpace.single i (if i = 1 then -s else s) := fun i s => by
    ext l
    rw [coordScale_apply]
    by_cases hl : l = i
    · subst hl; by_cases hi : l = 1 <;> simp [hi]
    · by_cases hl1 : l = 1
      · subst hl1; simp [hl]
      · simp [hl, hl1]
  refine ⟨φ ∘ F, hφ.comp Fh.isOpenEmbedding,
    isTopologicallyOrientationPreserving_of_at (hφ.continuous.comp F.continuous)
      (hφ.injective.comp Fh.injective) hat, ?_, ?_, by simp, ?_, .inr ?_⟩
  · rw [preimage_comp, hU]; ext v; simp [hF2]
  · rw [preimage_comp, hV]; ext v; simp [hF2]
  · filter_upwards [hc] with r ⟨s, hs, hsg⟩
    exact ⟨s, by simpa [hsingle] using hs, hsg⟩
  · filter_upwards [(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hd]
      with r ⟨s, hs, hs1, hs2⟩
    exact ⟨-s, by simpa [hsingle] using hs, fun hr => neg_pos.2 (hs2 (neg_lt_zero.2 hr)),
      fun hr => neg_lt_zero.2 (hs1 (neg_pos.2 hr))⟩

/-- Every Heegaard splitting of an oriented three-manifold has a marking. -/
theorem nonempty_heegaardMarking (o : ManifoldOrientation (𝓡 3) M) {U V : Set M}
    (h : IsHeegaardSplitting g U V) : Nonempty (HeegaardMarking o g U V) := by
  obtain ⟨hU, ψ, PU⟩ :=
    h.isHandlebody_left.exists_isSideParametrisation h.inter_eq_boundary_left
  obtain ⟨hV, ψV, PV⟩ := h.isHandlebody_right.exists_isSideParametrisation
    (h.inter_eq_boundary_right.trans (inter_comm U V))
  have hψ : ∀ y, (ψ y : M) = hU (incl y) := fun y => (PU.apply_incl y).symm
  have hbij : ∀ y : Surface g,
      Function.Bijective (FundamentalGroup.map (ψ : C(Surface g, ↥(U ∩ V))) y) := fun y =>
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv ψ.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _
  have hgen := StandardSurface.isStandardSurfaceGenerators_loops g
  rcases g.eq_zero_or_pos with hg | hg
  · obtain ⟨eU⟩ := h.isHandlebody_left.nonempty_mulEquiv_freeGroup
      (Set.inclusion inter_subset_left (ψ (StandardSurface.base g)))
    obtain ⟨eV⟩ := h.isHandlebody_right.nonempty_mulEquiv_freeGroup
      (Set.inclusion inter_subset_right (ψ (StandardSurface.base g)))
    exact ⟨⟨h, ψ (StandardSurface.base g), _, _, hgen.map (hbij _),
      fun i => absurd i.2 (by omega), eU, eV⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨γ, η, -, h0, htr, hmeet, -, c, la, lb, hla, hlb, -, hs, hx⟩ :=
    StandardSurface.exists_handleCurves hg
  have hconn : ConnectedSpace M := connectedSpace_iff_univ.2 <| by
    have hsub : ∀ {S : Set M}, IsHandlebody (n + 1) S → IsConnected S := fun {S} hS =>
      isConnected_iff_connectedSpace.2 hS.connectedSpace
    exact h.union_eq_univ ▸ (hsub h.isHandlebody_left).union
      ⟨(ψ (StandardSurface.base _) : M), (ψ _).2⟩ (hsub h.isHandlebody_right)
  obtain ⟨φ, hφ, hφU, hφV, hφ0, hφa, hφb⟩ :=
    exists_crossingEmbedding PU PV h0 htr
  obtain ⟨φ', hφ', hpos, hU', hV', h00, ha, hb⟩ := exists_positive_chart o hφ hφU hφV hφa hφb
  rw [hφ0, ← hψ] at h00
  set f : FundamentalGroup (Surface (n + 1)) (StandardSurface.base (n + 1)) →*
      FundamentalGroup ↥(U ∩ V) (ψ (γ 0)) :=
    (FundamentalGroup.map (ψ : C(Surface (n + 1), ↥(U ∩ V))) (γ 0)).comp
      (FundamentalGroup.fundamentalGroupMulEquivOfPath c).toMonoidHom with hf
  have hab := hgen.map (f := f) ((hbij _).comp (MulEquiv.bijective _))
  have hcl : ∀ l : Path (γ 0) (γ 0),
      f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map ψ.continuous)) := fun l => by
    have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm)) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) := by
      show _ = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (c.symm.symm.trans (l.trans c.symm)))
      rw [Path.symm_symm]
      exact congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.transAssoc c l c.symm⟩)
    rw [hf, MonoidHom.comp_apply, e, equivOfPath_symm]
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    rfl
  set la' := la.map ψ.continuous
  set lb' := lb.map ψ.continuous
  have hA : f ((StandardSurface.loops (n + 1)).standard (n + 1) (0, 0)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk la') := by
    rw [show (StandardSurface.loops (n + 1)).standard (n + 1) (0, 0) =
        (StandardSurface.loops (n + 1)).s 0 by
      simp only [Tuple.standard, Fin.val_zero, prefixProd_zero, if_true, one_mul, inv_one, mul_one],
      ← hs, hcl]
  have hB : f ((StandardSurface.loops (n + 1)).standard (n + 1) (0, 1)) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lb'))⁻¹ := by
    rw [show (StandardSurface.loops (n + 1)).standard (n + 1) (0, 1) =
        ((StandardSurface.loops (n + 1)).x 0)⁻¹⁻¹ by
      simp only [Tuple.standard, Fin.val_zero, prefixProd_zero, if_false, one_ne_zero, one_mul,
        inv_one, mul_one, inv_inv], map_inv, ← hx, hcl]
  -- the loops are simple and meet once
  have hunit : ∀ {t u : I}, t ≠ 1 → u ≠ 1 → ∀ m : ℤ, (u : ℝ) = t + m → t = u :=
    fun {t u} ht hu m hm => by
    have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht (Subtype.ext e)
    have hu' : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun e => hu (Subtype.ext e)
    have h1 : m < 1 := by
      exact_mod_cast show (m : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith [t.2.1]
    have h2 : -1 < m := by
      exact_mod_cast show ((-1 : ℤ) : ℝ) < m by push_cast; linarith [u.2.1]
    obtain rfl : m = 0 := by omega
    exact Subtype.ext (by simp [hm])
  have hinj : ∀ {δ : SimpleClosedCurve (𝓡 2) (Surface (n + 1))} {y : Surface (n + 1)}
      (p : Path y y), (∀ t : I, p t = δ t) →
      InjOn (p.map ψ.continuous) {t | t ≠ 1} := fun {δ y} p hp t ht u hu e => by
    obtain ⟨m, hm⟩ := δ.injective_mod t u (by rw [← hp, ← hp]; exact ψ.injective e)
    exact hunit ht hu m hm
  have hinj' : InjOn lb'.symm {t | t ≠ 1} := fun t ht u hu e => by
    obtain ⟨m, hm⟩ := η.injective_mod (σ t : I) (σ u : I)
      (by rw [← hlb, ← hlb]; exact ψ.injective e)
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq] at hm
    exact (hunit hu ht m (by linarith)).symm
  have hrange : range la' ∩ range lb' = {ψ (γ 0)} := by
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, la'.source⟩, 0, lb'.source⟩)
    rintro _ ⟨⟨t, rfl⟩, u, hu⟩
    have e : γ (t : ℝ) = η (u : ℝ) := by rw [← hla, ← hlb]; exact (ψ.injective hu).symm
    obtain ⟨m, hm⟩ := hmeet t u e
    have hper := γ.periodic.int_mul m 0
    simp only [zero_add, mul_one] at hper
    show ψ (la t) = ψ (γ 0)
    rw [hla, hm, hper]
  have hpa : ∀ t : I, ((la' t : ↥(U ∩ V)) : M) = hU (incl (γ t)) := fun t => by
    rw [← hla, ← hψ]; rfl
  have hpb : ∀ t : I, ((lb' t : ↥(U ∩ V)) : M) = hU (incl (η t)) := fun t => by
    rw [← hlb, ← hψ]; rfl
  have hperγ : Function.Periodic (fun r => hU (incl (γ r))) 1 := fun r => by
    simp only [γ.periodic r]
  have hperη : Function.Periodic (fun r => hU (incl (η r))) 1 := fun r => by
    simp only [η.periodic r]
  obtain ⟨eU⟩ := h.isHandlebody_left.nonempty_mulEquiv_freeGroup
    (Set.inclusion inter_subset_left (ψ (γ 0)))
  obtain ⟨eV⟩ := h.isHandlebody_right.nonempty_mulEquiv_freeGroup
    (Set.inclusion inter_subset_right (ψ (γ 0)))
  have hea := ha.eventually_loop hperγ
  rcases hb with hb | hb
  · refine ⟨⟨h, ψ (γ 0), _, _, hab, fun i hi => ?_, eU, eV⟩⟩
    obtain rfl : i = 0 := Fin.ext hi
    refine ⟨φ', la', lb'.symm, hφ', hpos, hU', hV', h00, hA.symm, ?_, hinj la hla, hinj',
      by rw [Path.symm_range]; exact hrange, ?_⟩
    · rw [Function.comp_apply, hB]; rfl
    have hpb' : ∀ t : I, ((lb'.symm t : ↥(U ∩ V)) : M) = hU (incl (η (-(t : ℝ)))) := fun t => by
      refine (hpb (σ t)).trans ?_
      rw [unitInterval.coe_symm_eq, sub_eq_neg_add]
      exact hperη _
    have hperη' : Function.Periodic (fun r => hU (incl (η (-r)))) 1 := fun r => by
      show hU (incl (η (-(r + 1)))) = hU (incl (η (-r)))
      rw [show -r = -(r + 1) + 1 by ring]
      exact (hperη _).symm
    filter_upwards [hea, hb.eventually_loop hperη'] with t ⟨t1, t2⟩ ⟨t3, t4⟩
    simp only [hpa, hpb']
    exact ⟨t1, t2, t3, t4⟩
  · refine ⟨⟨h, ψ (γ 0), _, _, hab.reflect, fun i hi => ?_, eU, eV⟩⟩
    obtain rfl : i = 0 := Fin.ext hi
    simp only [neg_neg] at hb
    refine ⟨φ', la', lb', hφ', hpos, hU', hV', h00, hA.symm, ?_, hinj la hla, hinj lb hlb,
      hrange, ?_⟩
    · simp only [Fin.cases_zero, Function.comp_apply, hB, inv_inv]
    filter_upwards [hea, hb.eventually_loop hperη] with t ⟨t1, t2⟩ ⟨t3, t4⟩
    simp only [hpa, hpb]
    exact ⟨t1, t2, t3, t4⟩

end Canon.CassonHeegaard

end
