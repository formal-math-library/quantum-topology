/-
Lifts exist over small simplices.
-/
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Lift
import Canon.Lemmas.StableMappingClass.Recon.Structures.SimplexSquash
import Canon.Lemmas.StableMappingClass.Recon.Structures.StructureLift

/-!
# Existence of lifts

A family of framed curves over a simplex in one framed chart, whose base lies in the base of a
trivialisation, has for every small radius, after the squash of the simplex, a lift for the
squashed discs: the coordinates of the field along the family are coordinates at the sections, and
the family of diffeomorphisms reading them as discs is a patch.

## Main results

* `StableMappingClass.Recon.exists_isLift`: the lifts.
-/

open Set Filter Topology Function Metric HigherBord StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint simplexPoint_val)

variable {g n d : ℕ} {K : Set (FramedModuli g n)}

/-- The coordinate of a field along a family is one function of the scalars at the marks and the
point of the total space. -/
theorem MarkCoordinates.exists_reading (μ : MarkCoordinates d K) {B : BallFamilyData g n d}
    (v : Framing B) (j : Fin n) :
    ∃ ζ : (Fin n → ℂ) × B.total → ℂ, ∀ (b : BallBase d) (t : Fin n → ℂˣ) (y : (B.curve b).carrier),
      ζ ((fun i => (t i : ℂ)), B.incl b y) = μ.coord ((v.scale t).framedCurve b) j y := by
  have h : ∀ q : (Fin n → ℂ) × B.total, ∃ z : ℂ, ∀ (b : BallBase d) (t : Fin n → ℂˣ)
      (y : (B.curve b).carrier), q = ((fun i => (t i : ℂ)), B.incl b y) →
        μ.coord ((v.scale t).framedCurve b) j y = z := fun q => by
    by_cases hq : ∃ (b : BallBase d) (t : Fin n → ℂˣ) (y : (B.curve b).carrier),
        q = ((fun i => (t i : ℂ)), B.incl b y)
    · obtain ⟨b, t, y, rfl⟩ := hq
      refine ⟨μ.coord ((v.scale t).framedCurve b) j y, fun b' t' y' he => ?_⟩
      obtain ⟨ht, hy⟩ := Prod.mk.inj he
      obtain rfl : b' = b := Subtype.ext
        ((B.proj_incl b' y').symm.trans ((congrArg B.proj hy).symm.trans (B.proj_incl b y)))
      obtain rfl : t' = t := funext fun i => Units.ext (congrFun ht i).symm
      obtain rfl : y' = y := ((B.isFibre_incl b').2.1 hy).symm
      rfl
    · exact ⟨0, fun b t y he => absurd ⟨b, t, y, he⟩ hq⟩
  choose ζ hζ using h
  exact ⟨ζ, fun b t y => (hζ _ b t y rfl).symm⟩

/-- A coordinate of a field is holomorphic to first order at the mark, taking the vector to `1`. -/
theorem MarkCoordinates.curveDeriv_coord (μ : MarkCoordinates d K) {X : FramedCurve g n}
    (hX : FramedModuli.mk X ∈ K) (j : Fin n) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (μ.coord X j) (X.curve.mark j) ∧
      curveDeriv (μ.coord X j) (X.curve.mark j) (X.vector j) = 1 := by
  obtain ⟨hc, hd⟩ := μ.hasMFDerivAt X hX j
  set a := (X.vector j)⁻¹
  have hd' : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) (X.curve.mark j) (μ.coord X j))
      (ContinuousLinearMap.mul ℝ ℂ a) (extChartAt 𝓘(ℂ) (X.curve.mark j) (X.curve.mark j)) := by
    exact hd.hasFDerivAt (by simp)
  have he : (ContinuousLinearMap.mul ℂ ℂ a).restrictScalars ℝ = ContinuousLinearMap.mul ℝ ℂ a :=
    rfl
  have hC := hasFDerivAt_of_restrictScalars ℝ hd' he
  have h : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (μ.coord X j) (X.curve.mark j)
      (ContinuousLinearMap.mul ℂ ℂ a) := ⟨hc, hC.hasFDerivWithinAt⟩
  refine ⟨h.mdifferentiableAt, ?_⟩
  rw [curveDeriv, h.mfderiv]
  exact inv_mul_cancel₀ (X.vector_ne j)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] (o' : Manifold.Orientation (𝓡 2) X)
  (κ : QuantumRep.Capping S X n) {l : ℕ} (μ : MarkCoordinates d K) {g₀ : MetricField X}

/-- **Lifts exist**: over a simplex in one framed chart and one trivialisation, for every small
radius. -/
theorem exists_isLift (hX : Surface.IsOfType X g 0 0)
    (hg₀ : IsMetricFamilyOn (univ : Set (Fin (l + 1) → ℝ)) fun _ => g₀)
    {B : BallFamilyData g n d} {v : Framing B} (hv : v.IsHolomorphic)
    {W : Set (BallBase d × (Fin n → ℂˣ))} (hW : IsOpen W)
    (hemb : IsOpenEmbedding (W.domRestrict fun q => q.2 • v.classMap q.1))
    {b₀ : BallBase d} (T : FibreTrivialisation B b₀) {U : Set (Fin (l + 1) → ℝ)} (hU : IsOpen U)
    (hUs : stdSimplex ℝ (Fin (l + 1)) ⊆ U) {c : (Fin (l + 1) → ℝ) → BallBase d}
    {t : (Fin (l + 1) → ℝ) → Fin n → ℂˣ} (hc : ContDiffOn ℝ ∞ (fun p => (c p : Fin d → ℂ)) U)
    (ht : ContDiffOn ℝ ∞ (fun p i => (t p i : ℂ)) U) (hcT : ∀ p ∈ U, (c p : Fin d → ℂ) ∈ T.base)
    (hcW : ∀ p ∈ stdSimplex ℝ (Fin (l + 1)), (c p, t p) ∈ W)
    (hcK : ∀ p ∈ stdSimplex ℝ (Fin (l + 1)), t p • v.classMap (c p) ∈ K) :
    ∃ r₀ > (0 : ℝ), ∀ r, 0 < r → r < r₀ → ∃ γ : X → ExtSimplex l → PlaneForm,
      IsLift o' κ μ (fun j z => discModel o' (κ.disc j) (discSquash r z)) g₀
        (fun s => t (simplexSquash s.1) • v.classMap (c (simplexSquash s.1))) γ := by
  -- the coordinates along the family
  choose ζ hζ using μ.exists_reading v
  choose Wl ζl hWl hmWl hζls hζl using fun (j : Fin n) (p : stdSimplex ℝ (Fin (l + 1))) =>
    μ.smooth B v hv (c p) (t p) (hcK p p.2) j
  let Wj : Fin n → Set ((Fin n → ℂ) × B.total) := fun j =>
    (⋃ p, Wl j p) ∩ {q | ∀ i, q.1 i ≠ 0}
  have hWj : ∀ j, IsOpen (Wj j) := fun j => by
    refine (isOpen_iUnion (hWl j)).inter ?_
    rw [show {q : (Fin n → ℂ) × B.total | ∀ i, q.1 i ≠ 0} = ⋂ i, {q | q.1 i ≠ 0} by ext; simp]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne.preimage ((continuous_apply i).comp continuous_fst)
  -- on the local domains it is the given reading, and the point is in the domain
  have hrep : ∀ j, ∀ q ∈ Wj j, ∀ p, q ∈ Wl j p → ζ j q = ζl j p q := fun j q hq p hp => by
    obtain ⟨y, hy⟩ :=
      (B.isFibre_incl ⟨B.proj q.2, B.range_proj (mem_range_self _)⟩).2.2.2.1.superset
      (show q.2 ∈ B.proj ⁻¹' {B.proj q.2} from rfl)
    have e : q = ((fun i => ((Units.mk0 (q.1 i) (hq.2 i) : ℂˣ) : ℂ)),
        B.incl ⟨B.proj q.2, B.range_proj (mem_range_self _)⟩ y) := Prod.ext rfl hy.symm
    rw [e, hζ]
    exact (hζl j p _ _ _ (e ▸ hp)).2
  have hζs : ∀ j, ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞ (ζ j)
      (Wj j) := fun j q hq => by
    obtain ⟨p, hp⟩ := mem_iUnion.1 hq.1
    refine (((hζls j p).contMDiffAt ((hWl j p).mem_nhds hp)).congr_of_eventuallyEq ?_)
      |>.contMDiffWithinAt
    filter_upwards [(hWj j).mem_nhds hq, (hWl j p).mem_nhds hp] with q' hq' hp'
    exact hrep j q' hq' p hp'
  have htm : ContMDiffOn (𝓘(ℝ, Fin (l + 1) → ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ))
      (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) ∞
      (fun q : (Fin (l + 1) → ℝ) × B.total => ((fun i => (t q.1 i : ℂ)), q.2)) (U ×ˢ univ) :=
    (ht.contMDiffOn.comp contMDiff_fst.contMDiffOn fun q hq => hq.1).prodMk
      contMDiff_snd.contMDiffOn
  let Wξ : Fin n → Set ((Fin (l + 1) → ℝ) × B.total) := fun j =>
    U ×ˢ univ ∩ (fun q => ((fun i => (t q.1 i : ℂ)), q.2)) ⁻¹' Wj j
  obtain ⟨r₀, hr₀, hlift⟩ := exists_isStructureLift (o := o') hX T κ.contMDiff_disc
    κ.injective_disc κ.bijective_mfderiv_disc κ.disjoint hg₀ hU (isCompact_stdSimplex ℝ _)
    (convex_stdSimplex ℝ _) ⟨_, single_mem_stdSimplex ℝ (0 : Fin (l + 1))⟩ hUs hc
    (fun p hp => hcT p hp) (W := Wξ)
    (ξ := fun j q => ζ j ((fun i => (t q.1 i : ℂ)), q.2))
    (fun j => htm.continuousOn.isOpen_inter_preimage (hU.prod isOpen_univ) (hWj j))
    (fun j => (hζs j).comp (htm.mono inter_subset_left) fun q hq => hq.2)
    (fun j p hp => ⟨⟨hUs hp, trivial⟩, mem_iUnion.2 ⟨⟨p, hp⟩, by
      rw [← (B.isFibre_incl (c p)).2.2.2.2 j]
      exact hmWl j ⟨p, hp⟩⟩, fun i => (t p i).ne_zero⟩)
    (fun j p hp => by
      rw [← (B.isFibre_incl (c p)).2.2.2.2 j, hζ]
      exact μ.coord_mark ((v.scale (t p)).framedCurve (c p)) (hcK p hp) j)
    (v := fun p j => t p j * v.vector (c p) j) (fun j p hp => by
      rw [show (fun y => ζ j ((fun i => (t p i : ℂ)), B.incl (c p) y)) =
        μ.coord ((v.scale (t p)).framedCurve (c p)) j from funext (hζ j (c p) (t p))]
      exact μ.curveDeriv_coord (X := (v.scale (t p)).framedCurve (c p)) (hcK p hp) j)
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  obtain ⟨U', η, η', γ, -, hS⟩ := hlift r hr hrr
  have hq : ∀ p : Fin (l + 1) → ℝ, simplexSquash p ∈ U' := fun p =>
    hS.subset (simplexSquash_mem p)
  have hamb : ∀ p : Fin (l + 1) → ℝ, simplexSquash (simplexPoint p).1 = simplexSquash p := fun p =>
    funext fun i => by simp [simplexSquash, simplexPoint_val]
  refine ⟨fun x s => γ (simplexSquash s.1) x, ⟨?_, fun x s => hS.formDet_eq _ (hq _) x⟩,
    fun p => ?_⟩
  · have h := hS.isMetricFamilyOn.comp_param (V := univ) contDiff_simplexSquash.contDiffOn
      (fun p _ => hq p)
    have e : ambientFamily (fun x (s : ExtSimplex l) => γ (simplexSquash s.1) x) =
        fun p => γ (simplexSquash p) := by
      funext p x
      simp only [ambientFamily, hamb]
    rw [e]
    exact h
  · obtain ⟨V, hV, hcV, hinv⟩ := hS.exists_contMDiffOn_inverse
    have hcs : Continuous fun p : Fin (l + 1) → ℝ => (c (simplexSquash p) : Fin d → ℂ) :=
      hc.continuousOn.comp_continuous contDiff_simplexSquash.continuous
        fun p => hUs (simplexSquash_mem p)
    refine ⟨{ params := univ, family := B, framing := v, chart := W
              base := fun p => c (simplexSquash p)
              factor := fun p => t (simplexSquash p)
              map := fun q => η (simplexSquash q.1, q.2)
              inv := fun q => η' (simplexSquash q.1, q.2)
              domain := univ ×ˢ (B.proj ⁻¹' V)
              isOpen_params := isOpen_univ
              isHolomorphic := hv
              isOpen_chart := hW
              isOpenEmbedding := hemb
              continuousOn_base := (hcs.subtype_mk _).continuousOn
              continuousOn_factor := ?_
              mem_chart := fun p _ => hcW _ (simplexSquash_mem p)
              contMDiffOn_map := hS.contMDiffOn.comp ((contDiff_simplexSquash.contMDiff.comp
                contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun q _ => ⟨hq _, trivial⟩
              isOpen_domain := isOpen_univ.prod
                (hV.preimage B.mdifferentiable_proj.continuous)
              contMDiffOn_inv := hinv.comp ((contDiff_simplexSquash.contMDiff.comp
                contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun q hq' => ⟨hq _, hq'.2⟩
              class_eq := fun p _ => ?_
              fibre := fun p _ => ?_ }, mem_univ p⟩
    · refine (continuous_pi fun i => Units.continuous_iff.2 ⟨?_, ?_⟩).continuousOn
      · exact ((continuous_apply i).comp_continuousOn ht.continuousOn).comp_continuous
          contDiff_simplexSquash.continuous fun p => hUs (simplexSquash_mem p)
      · refine (((continuous_apply i).comp_continuousOn ht.continuousOn).comp_continuous
          contDiff_simplexSquash.continuous fun p => hUs (simplexSquash_mem p)).inv₀
            (fun p => (t _ i).ne_zero) |>.congr fun p => ?_
        simp
    · simp only [hamb]
    · obtain ⟨E, hE, -⟩ := hS.exists_biholomorph _ (hq p)
      let f : X ≃ₜ (B.curve (c (simplexSquash p))).carrier :=
        (toIsothermal o' (hS.isMetricFamilyOn.isMetric (hq p))).trans
          ⟨E.toEquiv, E.mdifferentiable_toFun.continuous, E.mdifferentiable_invFun.continuous⟩
      have hf : ∀ x, B.incl (c (simplexSquash p)) (f x) = η (simplexSquash p, x) := hE
      have hη : ContMDiff (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (B.incl (c (simplexSquash p)) ∘ f) := by
        rw [show B.incl (c (simplexSquash p)) ∘ f = fun x => η (simplexSquash p, x) from funext hf]
        exact contMDiffOn_univ.1 (hS.contMDiffOn.comp
          (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x _ => ⟨hq p, trivial⟩)
      have hsymm : ⇑f.symm = fun y => η' (simplexSquash p, B.incl (c (simplexSquash p)) y) :=
        funext fun y => by
          obtain ⟨x, rfl⟩ := f.surjective y
          rw [f.symm_apply_apply, hf, hS.left_inv _ (hq p)]
      refine ⟨f, ⟨contMDiff_fibreLift hη, ?_, fun x => ?_, fun j z hz => ?_⟩, fun x =>
        ⟨hf x, ⟨trivial, ?_⟩, hS.left_inv _ (hq p) x⟩⟩
      · refine ContMDiff.congr ?_ fun y => congrFun hsymm y
        exact contMDiffOn_univ.1 (hinv.comp (contMDiff_const.prodMk (contMDiffOn_univ.1
          (contMDiffOn_real_of_mdifferentiableOn isOpen_univ
            (B.isFibre_incl _).1.mdifferentiableOn))).contMDiffOn fun y _ => ⟨hq p, by
              change B.proj (B.incl _ y) ∈ V
              rw [show B.proj (B.incl (c (simplexSquash p)) y) = (c (simplexSquash p) : Fin d → ℂ)
                from B.proj_incl _ y]
              exact hcV (hq p)⟩)
      · rw [show (fun x => γ (simplexSquash (simplexPoint p).1) x) = γ (simplexSquash p) by
          rw [hamb]]
        obtain ⟨-, hx, hch⟩ := isIsothermalChart_chartAt (o := o')
          (hg := hS.isMetricFamilyOn.isMetric (hq p)) x
        refine IsIsothermalAt.chart_comp (R := IsothermalSurface o' _)
          (f := toIsothermal o' (hS.isMetricFamilyOn.isMetric (hq p))) (hch.isIsothermalAt x hx)
          (toIsothermal o' _).continuous.continuousAt (E.mdifferentiable_toFun _) fun h0 => ?_
        replace h0 : curveDeriv E.toFun (toIsothermal o' _ x) = 0 := h0
        have hc' := curveDeriv_comp (x := toIsothermal o' _ x) E.mdifferentiable_invFun
          E.mdifferentiable_toFun
        rw [show (E.invFun ∘ E.toFun : _ → _) = id from funext E.toEquiv.symm_apply_apply,
          curveDeriv_id, h0, ContinuousLinearMap.comp_zero] at hc'
        exact one_ne_zero (DFunLike.congr_fun hc' 1)
      · obtain ⟨hmem, heq⟩ := hS.coord_eq j _ (simplexSquash_mem p) z hz
        rw [← hf] at hmem heq
        obtain ⟨p', hp'⟩ := mem_iUnion.1 hmem.2.1
        exact ⟨(hζl j p' (c (simplexSquash p)) (t (simplexSquash p)) _ hp').1,
          (hζ j _ _ _).symm.trans heq⟩
      · change B.proj (η (simplexSquash p, x)) ∈ V
        rw [hS.proj_apply _ (hq p)]
        exact hcV (hq p)

end StableMappingClass.Recon
