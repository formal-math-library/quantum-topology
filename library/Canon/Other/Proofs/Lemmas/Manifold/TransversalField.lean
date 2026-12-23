import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Fields on one side of an embedded hypersurface

Along a compact hypersurface with a continuous transversal vector, the vectors with positive
transversal component form an open convex condition. So there is a compactly supported field that
satisfies it at every point and agrees near finitely many of them with given local fields.

## Main results

* `Canon.eventually_exists_pos_component`;
* `Canon.exists_transversalField`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {T : Type*} [TopologicalSpace T] [ChartedSpace E₀ T] [IsManifold 𝓘(ℝ, E₀) ∞ T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ E] in
/-- A continuous field with positive transversal component at a point has it at nearby points. -/
theorem eventually_exists_pos_component {e : T → X} (he : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ e)
    {n : T → E} (hn : Continuous fun y ↦
      (⟨e y, (show TangentSpace 𝓘(ℝ, E) (e y) from n y)⟩ : TangentBundle 𝓘(ℝ, E) X))
    {w : T → E} {y₀ : T} (hw : ContinuousAt (fun y ↦
      (⟨e y, (show TangentSpace 𝓘(ℝ, E) (e y) from w y)⟩ : TangentBundle 𝓘(ℝ, E) X)) y₀)
    (hbij : Bijective fun q : E₀ × ℝ ↦
      (show E₀ →L[ℝ] E from mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y₀) q.1 + q.2 • n y₀)
    (hpos : ∃ (u : E₀) (a : ℝ), 0 < a ∧
      w y₀ = (show E₀ →L[ℝ] E from mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y₀) u + a • n y₀) :
    ∀ᶠ y in 𝓝 y₀, ∃ (u : E₀) (a : ℝ), 0 < a ∧
      w y = (show E₀ →L[ℝ] E from mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y) u + a • n y := by
  set eT := trivializationAt E₀ (TangentSpace 𝓘(ℝ, E₀)) y₀
  set eX := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (e y₀)
  have hT₀ : y₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hX₀ : e y₀ ∈ eX.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  let A : T → E₀ →L[ℝ] E := inTangentCoordinates 𝓘(ℝ, E₀) 𝓘(ℝ, E) id e
    (fun y ↦ mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y) y₀
  have hA : ContinuousAt A y₀ :=
    ((he.contMDiffAt (x := y₀)).mfderiv_const (m := ∞) le_rfl).continuousAt
  let coord : T → E → E := fun y v ↦ eX.continuousLinearMapAt ℝ (e y) v
  have hcoord : ∀ v : T → E, ContinuousAt (fun y ↦
      (⟨e y, (show TangentSpace 𝓘(ℝ, E) (e y) from v y)⟩ : TangentBundle 𝓘(ℝ, E) X)) y₀ →
      ContinuousAt (fun y ↦ coord y (v y)) y₀ := fun v hv ↦ by
    have h2 : ContinuousAt (fun y ↦
        (eX (⟨e y, (show TangentSpace 𝓘(ℝ, E) (e y) from v y)⟩ : TangentBundle 𝓘(ℝ, E) X)).2) y₀ :=
      (continuous_snd.continuousAt.comp (eX.continuousAt (eX.mem_source.2 hX₀))).comp hv
    refine h2.congr ?_
    filter_upwards [he.continuous.continuousAt.preimage_mem_nhds
      (eX.open_baseSet.mem_nhds hX₀)] with y hy
    exact (congrFun (eX.coe_linearMapAt_of_mem hy) _).symm
  let P : T → E₀ × ℝ →L[ℝ] E := fun y ↦ (A y).comp (ContinuousLinearMap.fst ℝ E₀ ℝ) +
    (ContinuousLinearMap.snd ℝ E₀ ℝ).smulRight (coord y (n y))
  have hP : ContinuousAt P y₀ :=
    (hA.clm_comp continuousAt_const).add
      (((ContinuousLinearMap.smulRightL ℝ (E₀ × ℝ) E
        (ContinuousLinearMap.snd ℝ E₀ ℝ)).continuous.continuousAt).comp (hcoord n hn.continuousAt))
  let De : T → E₀ →L[ℝ] E := fun y ↦ mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y
  let base : E₀ × ℝ →L[ℝ] E := (De y₀).comp (ContinuousLinearMap.fst ℝ E₀ ℝ) +
      (ContinuousLinearMap.snd ℝ E₀ ℝ).smulRight (n y₀)
  let LT : E₀ ≃L[ℝ] E₀ := eT.continuousLinearEquivAt ℝ y₀ hT₀
  let LX : E ≃L[ℝ] E := eX.continuousLinearEquivAt ℝ (e y₀) hX₀
  let Q : (E₀ × ℝ) ≃L[ℝ] E :=
    ((LT.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
      (LinearEquiv.ofBijective base.toLinearMap hbij).toContinuousLinearEquiv).trans LX
  have hLX : ∀ v : E, LX v = coord y₀ v := fun v ↦
    congrFun (eX.coe_continuousLinearEquivAt_eq (R := ℝ) hX₀) v
  have hLT : ∀ v : E₀, LT.symm v = eT.symmL ℝ y₀ v := fun v ↦
    congrFun (congrArg DFunLike.coe (eT.symm_continuousLinearEquivAt_eq' (R := ℝ) hT₀)) v
  have hQv : ∀ q, Q q = coord y₀ (De y₀ (LT.symm q.1) + q.2 • n y₀) := fun q ↦ hLX _
  have hPv : ∀ y q, P y q = coord y (De y (eT.symmL ℝ y q.1) + q.2 • n y) := fun y q ↦ by
    show A y q.1 + q.2 • coord y (n y) =
      (show E →L[ℝ] E from eX.continuousLinearMapAt ℝ (e y)) _
    rw [map_add, map_smul]
    rfl
  have hQ : P y₀ = (Q : E₀ × ℝ →L[ℝ] E) := ContinuousLinearMap.ext fun q ↦ by
    rw [hPv]
    refine Eq.trans ?_ (hQv q).symm
    rw [hLT]
  have hinv : (P y₀).IsInvertible := ⟨Q, hQ.symm⟩
  have hopen : ∀ᶠ y in 𝓝 y₀, (P y).IsInvertible :=
    hP.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨Q, hQ.symm⟩)
  let sol : T → E₀ × ℝ := fun y ↦ (P y).inverse (coord y (w y))
  have hsol : ContinuousAt sol y₀ :=
    ((hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hP).clm_apply (hcoord w hw)
  obtain ⟨u, a, ha, hu⟩ := hpos
  have hsol₀ : 0 < (sol y₀).2 := by
    have hval : Q (LT u, a) = coord y₀ (w y₀) := by
      rw [hQv, hu]
      show coord y₀ (De y₀ (LT.symm (LT u)) + a • n y₀) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    show 0 < ((P y₀).inverse (coord y₀ (w y₀))).2
    rw [hQ, ContinuousLinearMap.inverse_equiv, ← hval]
    simpa using ha
  filter_upwards [hopen, (continuous_snd.continuousAt.comp hsol).eventually_const_lt hsol₀,
    he.continuous.continuousAt.preimage_mem_nhds (eX.open_baseSet.mem_nhds hX₀)] with y hy hpy hyX
  refine ⟨eT.symmL ℝ y (sol y).1, (sol y).2, hpy, ?_⟩
  have h : P y (sol y) = coord y (w y) := hy.self_apply_inverse _
  refine (eX.continuousLinearEquivAt ℝ (e y) hyX).injective ?_
  rw [eX.coe_continuousLinearEquivAt_eq (R := ℝ) hyX]
  exact h.symm.trans (hPv y (sol y))

/-- There is a compactly supported field with positive transversal component along a compact
hypersurface that agrees with given such fields near finitely many of its points. -/
theorem exists_transversalField [CompactSpace T] [T2Space X] {e : T → X}
    (he : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ e) (hei : Injective e)
    {n : T → E} (hn : Continuous fun y ↦
      (⟨e y, (show TangentSpace 𝓘(ℝ, E) (e y) from n y)⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hbij : ∀ y, Bijective fun q : E₀ × ℝ ↦
      (show E₀ →L[ℝ] E from mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y) q.1 + q.2 • n y)
    {ι : Type*} [Finite ι] {p : ι → T} (hp : Injective p) {W : ι → Set X}
    {Y : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x} (hW : ∀ i, IsOpen (W i))
    (hpW : ∀ i, e (p i) ∈ W i)
    (hY : ∀ i, CMDiff[W i] ∞ (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (hpos : ∀ i, ∃ (u : E₀) (a : ℝ), 0 < a ∧
      (Y i (e (p i)) : E) = (show E₀ →L[ℝ] E from mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e (p i)) u + a • n (p i)) :
    ∃ V : (x : X) → TangentSpace 𝓘(ℝ, E) x,
      CMDiff ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, V x = 0) ∧
      (∀ y, ∃ (u : E₀) (a : ℝ), 0 < a ∧
        (V (e y) : E) = (show E₀ →L[ℝ] E from mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y) u + a • n y) ∧
      ∀ i, ∀ᶠ x in 𝓝 (e (p i)), V x = Y i x := by
  classical
  have hemb : IsClosedEmbedding e := he.continuous.isClosedEmbedding hei
  -- about each point an open set with a field positive along the hypersurface there
  have hloc : ∀ y : T, ∃ (U : Set X) (Z : (x : X) → TangentSpace 𝓘(ℝ, E) x), IsOpen U ∧
      e y ∈ U ∧ CMDiff[U] ∞ (fun x ↦ (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
      (∀ y', e y' ∈ U → ∃ (u : E₀) (a : ℝ), 0 < a ∧
        (Z (e y') : E) = (show E₀ →L[ℝ] E from mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y') u + a • n y') ∧
      (∀ i, p i = y → ∀ x, Z x = Y i x) ∧ ∀ i, e (p i) ∈ U → p i = y := by
    intro y
    obtain ⟨U₀, Z, hU₀, hyU₀, hZ, hZy, hZi⟩ : ∃ (U₀ : Set X)
        (Z : (x : X) → TangentSpace 𝓘(ℝ, E) x), IsOpen U₀ ∧ e y ∈ U₀ ∧
        CMDiff[U₀] ∞ (fun x ↦ (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
        (∃ (u : E₀) (a : ℝ), 0 < a ∧
          (Z (e y) : E) = (show E₀ →L[ℝ] E from mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y) u + a • n y) ∧
        ∀ i, p i = y → ∀ x, Z x = Y i x := by
      by_cases h : ∃ i, p i = y
      · obtain ⟨i, rfl⟩ := h
        exact ⟨W i, Y i, hW i, hpW i, hY i, hpos i, fun j hj x ↦ by rw [hp hj]⟩
      · set eX := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (e y)
        have hy : e y ∈ eX.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
        refine ⟨eX.baseSet, fun x ↦ eX.symmL ℝ x (eX.continuousLinearMapAt ℝ (e y) (n y)),
          eX.open_baseSet, hy, ?_, ⟨0, 1, one_pos, ?_⟩, fun i hi ↦ (h ⟨i, hi⟩).elim⟩
        · rw [eX.contMDiffOn_section_iff eX.open_baseSet Subset.rfl]
          refine contMDiffOn_const (c := eX.continuousLinearMapAt ℝ (e y) (n y)) |>.congr
            fun x hx ↦ ?_
          rw [eX.symmL_apply hx]
          exact congrArg Prod.snd (eX.apply_mk_symm hx _)
        · show (show E from eX.symmL ℝ (e y) _) = _
          rw [map_zero, zero_add, one_smul]
          exact eX.symmL_continuousLinearMapAt hy _
    have hev := eventually_exists_pos_component he hn (y₀ := y)
      (w := fun y' ↦ Z (e y')) ((hZ.continuousOn.continuousAt (hU₀.mem_nhds hyU₀)).comp
        he.continuous.continuousAt) (hbij y) hZy
    obtain ⟨O, hO, hOy⟩ := (hemb.isInducing.nhds_eq_comap y ▸ hev : ∀ᶠ y' in comap e (𝓝 (e y)), _)
    obtain ⟨O', hO'O, hO', heO'⟩ := mem_nhds_iff.1 hO
    set F : Set X := e '' (range p \ {y})
    have hF : IsClosed F := (((finite_range p).sdiff).image e).isClosed
    refine ⟨(U₀ ∩ O') \ F, Z, (hU₀.inter hO').sdiff hF, ⟨⟨hyU₀, heO'⟩, ?_⟩,
      hZ.mono fun x hx ↦ hx.1.1, fun y' hy' ↦ hOy (hO'O hy'.1.2), hZi,
      fun i hi ↦ by_contra fun hne ↦ hi.2 ⟨p i, ⟨mem_range_self i, hne⟩, rfl⟩⟩
    rintro ⟨y', ⟨-, hne⟩, hye⟩
    exact hne (hei hye)
  choose U Z hU hyU hZ hZpos hZi hZp using hloc
  have hb : ∀ y, ∃ χ : SmoothBumpFunction 𝓘(ℝ, E) (e y), tsupport χ ⊆ U y := fun y ↦ by
    obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (e y)).mem_iff.1
      ((hU y).mem_nhds (hyU y))
    exact ⟨χ, hχ.2⟩
  choose χ hχ using hb
  obtain ⟨s₀, hs₀⟩ := (isCompact_univ (X := T)).elim_nhds_subcover
    (fun y ↦ e ⁻¹' {x | 0 < χ y x}) fun y _ ↦ he.continuous.continuousAt.preimage_mem_nhds
      ((χ y).continuous.continuousAt.eventually_const_lt
        (by rw [SmoothBumpFunction.eq_one]; exact one_pos))
  have : Fintype ι := Fintype.ofFinite ι
  set s : Finset T := s₀ ∪ Finset.univ.image p
  have hpj : ∀ i, ∀ y ∈ s, e (p i) ∈ tsupport (χ y) → y = p i := fun i y _ h ↦
    (hZp y i (hχ y h)).symm
  let V : (x : X) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ ∑ y ∈ s, χ y x • Z y x
  refine ⟨V, ContMDiff.sum_section fun y _ ↦
      ContMDiffOn.smul_section_of_tsupport (χ y).contMDiff.contMDiffOn (hU y) (hχ y) (hZ y),
    ⟨⋃ y ∈ s, tsupport (χ y), s.isCompact_biUnion fun y _ ↦ (χ y).hasCompactSupport,
      fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (mem_biUnion hy h)]
        exact zero_smul ℝ _⟩, fun y ↦ ?_, fun i ↦ ?_⟩
  · -- the positive components add up
    have hterm : ∀ y' ∈ s, ∃ (u : E₀) (a : ℝ), 0 ≤ a ∧ (0 < χ y' (e y) → 0 < a) ∧
        (χ y' (e y) • (Z y' (e y) : E)) =
          (show E₀ →L[ℝ] E from mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y) u + a • n y := fun y' _ ↦ by
      by_cases h : e y ∈ tsupport (χ y')
      · obtain ⟨u, a, ha, hu⟩ := hZpos y' y (hχ y' h)
        refine ⟨χ y' (e y) • u, χ y' (e y) * a, mul_nonneg (χ y').nonneg ha.le,
          fun h' ↦ mul_pos h' ha, ?_⟩
        show χ y' (e y) • (show E from Z y' (e y)) = _
        erw [hu]
        rw [smul_add, smul_smul, map_smul]
      · refine ⟨0, 0, le_rfl, fun h' ↦ ?_, ?_⟩
        · rw [image_eq_zero_of_notMem_tsupport h] at h'
          exact (lt_irrefl _ h').elim
        · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, zero_smul, map_zero, add_zero]
          rfl
    choose! u a ha ha' hu using hterm
    refine ⟨∑ y' ∈ s, u y', ∑ y' ∈ s, a y', ?_, ?_⟩
    · obtain ⟨y', hy', hpos'⟩ := mem_iUnion₂.1 (hs₀.2 (mem_univ y))
      exact Finset.sum_pos' ha ⟨y', Finset.mem_union_left _ hy',
        ha' y' (Finset.mem_union_left _ hy') hpos'⟩
    · show ((∑ y' ∈ s, χ y' (e y) • Z y' (e y) : TangentSpace 𝓘(ℝ, E) (e y)) : E) = _
      rw [map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hu
  · have hzero : ∀ᶠ x in 𝓝 (e (p i)), ∀ y ∈ s, y ≠ p i → χ y x = 0 := by
      rw [Finset.eventually_all]
      intro y hy
      by_cases hyi : y = p i
      · exact Eventually.of_forall fun x h ↦ (h hyi).elim
      · filter_upwards [(isClosed_tsupport (χ y)).isOpen_compl.mem_nhds
          fun h ↦ hyi (hpj i y hy h)] with x hx _
        exact image_eq_zero_of_notMem_tsupport hx
    filter_upwards [hzero, (χ (p i)).eventuallyEq_one] with x hx hone
    show (∑ y ∈ s, χ y x • Z y x : TangentSpace 𝓘(ℝ, E) x) = Y i x
    rw [Finset.sum_eq_single (p i) (fun y hy hne ↦ by
        rw [hx y hy hne]; exact zero_smul ℝ _)
      fun h ↦ (h (Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))).elim,
      show χ (p i) x = 1 from hone, hZi (p i) i rfl x]
    exact one_smul ℝ _

end Canon

end
