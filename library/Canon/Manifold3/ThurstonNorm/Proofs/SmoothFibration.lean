/-
Forward maps to the circle are smooth fibre bundles.
-/
import Canon.Lemmas.CircleFibration.ForwardCone
import Canon.Manifold3.SmoothlyFibred
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood

/-!
# Forward maps are smooth fibrations

A fibre of a smooth map to the circle of a compact 3-manifold with boundary, regular also on the
boundary, carries a smooth structure in which the inclusion is smooth and through which smooth
maps into the manifold with values in the fibre factor smoothly.  The map and a retraction onto
the fibre are then a smooth local product over a short arc.  So the class of a map that turns
forward along a field tangent to the boundary is smoothly fibred.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_smoothAtlas`
* `Circle.exists_smooth_trivialization_of_regular`
* `Manifold3.isSmoothlyFibred_of_forward`
-/

open scoped Topology Manifold ContDiff
open Set Bundle

namespace Canon

/-- The plane coordinates of the half-space are smooth. -/
private theorem contMDiff_planeCoordinates :
    ContMDiff (𝓡∂ 3) (𝓡∂ 2) ∞ planeCoordinates := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> exact contDiff_euclidean.1 contDiff_id _
  refine ((𝓡∂ 2).contMDiffOn_symm.comp_contMDiff (h.contMDiff.comp (𝓡∂ 3).contMDiff)
    fun q => ?_).congr fun q => ?_
  · exact ⟨planeCoordinates q, rfl⟩
  · exact ((𝓡∂ 2).left_inv (planeCoordinates q)).symm

/-- The inclusion of the level half-plane is smooth. -/
private theorem contMDiff_levelInclusion :
    ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ levelInclusion := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_euclidean.1 contDiff_id _
    · exact contDiff_euclidean.1 contDiff_id _
    · exact contDiff_const
  refine ((𝓡∂ 3).contMDiffOn_symm.comp_contMDiff (h.contMDiff.comp (𝓡∂ 2).contMDiff)
    fun q => ?_).congr fun q => ?_
  · exact ⟨levelInclusion q, rfl⟩
  · exact ((𝓡∂ 3).left_inv (levelInclusion q)).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **The smooth structure of a surface.**  A smooth two-sided surface is a smooth manifold with
boundary such that the inclusion is smooth and a map into the surface is smooth on an open set as
soon as it is smooth into the manifold. -/
theorem IsSmoothTwoSidedSurface.exists_smoothAtlas {S : Set M} (hS : IsSmoothTwoSidedSurface S) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) S), IsManifold (𝓡∂ 2) ∞ S ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ (Subtype.val : S → M) ∧
      ∀ (prj : M → S) (O : Set M), IsOpen O →
        ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (fun x => (prj x : M)) O →
          ContMDiffOn (𝓡∂ 3) (𝓡∂ 2) ∞ prj O := by
  obtain ⟨-, U, f, hU, hf, hSeq, hreg⟩ := id hS
  choose e he hxe heU hef using fun x : S =>
    exists_levelChart hU hf (hSeq.le x.2).1 (hreg x x.2)
  have hiff : ∀ (x : S), ∀ y ∈ (e x).source, y ∈ S ↔ ((e x) y).val 2 = 0 := fun x y hy => by
    rw [hef x y hy, hSeq]
    exact and_iff_right (heU x hy)
  choose c hcs hc using fun x : S => exists_halfPlaneChart x (e x) (hiff x)
  let cs : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := range c
      chartAt := c
      mem_chart_source := fun x => hcs x ▸ hxe x
      chart_mem_atlas := fun x => mem_range_self x }
  -- a chart of the surface is inverted by the chart of space over it
  have hsymm : ∀ (a : S) (w : EuclideanHalfSpace 2), w ∈ (c a).target →
      levelInclusion w ∈ (e a).target ∧
        ((c a).symm w : M) = (e a).symm (levelInclusion w) := fun a w hw => by
    set y := (c a).symm w
    have hy : y ∈ (c a).source := (c a).map_target hw
    have hye : (y : M) ∈ (e a).source := by rw [hcs] at hy; exact hy
    have h1 : levelInclusion w = e a y := by
      rw [← (c a).right_inv hw, hc a y hy]
      exact levelInclusion_planeCoordinates ((hiff a _ hye).1 y.2)
    exact ⟨h1 ▸ (e a).map_source hye, by rw [h1, (e a).left_inv hye]⟩
  have hM : IsManifold (𝓡∂ 2) ∞ S := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have hmdiff : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ((c a).symm ≫ₕ c b)
        ((c a).symm ≫ₕ c b).source := by
      have hb : ∀ w ∈ ((c a).symm ≫ₕ c b).source,
          (e a).symm (levelInclusion w) ∈ (e b).source := fun w hw => by
        rw [← (hsymm a w hw.1).2]
        have := hw.2
        rw [mem_preimage, hcs] at this
        exact this
      refine (contMDiff_planeCoordinates.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas (he b)).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas (he a)).comp contMDiff_levelInclusion.contMDiffOn
            fun w hw => (hsymm a w hw.1).1) hb)).congr fun w hw => ?_
      refine (hc b _ hw.2).trans ?_
      show planeCoordinates (e b ((c a).symm w : M)) = _
      rw [(hsymm a w hw.1).2]
      rfl
    exact (contMDiffOn_iff_contDiffOn.1 <| (𝓡∂ 2).contMDiff.comp_contMDiffOn <|
      hmdiff.comp ((𝓡∂ 2).contMDiffOn_symm.mono inter_subset_right) fun w hw => hw.1)
  refine ⟨cs, hM, fun s => ?_, fun prj O hO hpr x hx => ?_⟩
  · have hmax : c s ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S :=
      IsManifold.subset_maximalAtlas (mem_range_self s)
    have hopen : (c s).source ∈ 𝓝 s := (c s).open_source.mem_nhds (hcs s ▸ hxe s)
    refine (((contMDiffOn_symm_of_mem_maximalAtlas (he s)).comp
      (contMDiff_levelInclusion.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hmax))
      fun y hy => (hsymm s _ ((c s).map_source hy)).1).congr fun y hy => ?_).contMDiffAt hopen
    exact (congrArg Subtype.val ((c s).left_inv hy)).symm.trans
      (hsymm s _ ((c s).map_source hy)).2
  · have hprc : ContinuousOn prj O :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.2 hpr.continuousOn
    set a := prj x
    have hmax : c a ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S :=
      IsManifold.subset_maximalAtlas (mem_range_self a)
    have hpra : (c a).source ∈ 𝓝 a := (c a).open_source.mem_nhds (hcs a ▸ hxe a)
    have hnear : O ∩ prj ⁻¹' (c a).source ∈ 𝓝 x :=
      Filter.inter_mem (hO.mem_nhds hx)
        ((hprc.continuousAt (hO.mem_nhds hx)).preimage_mem_nhds hpra)
    have hval : ∀ y ∈ O ∩ prj ⁻¹' (c a).source, (prj y : M) ∈ (e a).source := fun y hy => by
      have := hy.2
      rw [mem_preimage, hcs] at this
      exact this
    have hplane : ContMDiffOn (𝓡∂ 3) (𝓡∂ 2) ∞ (fun y => c a (prj y))
        (O ∩ prj ⁻¹' (c a).source) :=
      (contMDiff_planeCoordinates.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas (he a)).comp
        (hpr.mono inter_subset_left) hval)).congr fun y hy => hc a _ hy.2
    refine (ContMDiffOn.contMDiffAt (((contMDiffOn_symm_of_mem_maximalAtlas hmax).comp hplane
      fun y hy => (c a).map_source hy.2).congr fun y hy => ((c a).left_inv hy.2).symm)
      hnear).contMDiffWithinAt

end Canon

namespace Circle

attribute [local instance] finrank_real_complex_fact'

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **The smooth product over a short arc.**  Over some arc around a value over which it is
regular, boundary included, and which it takes, a smooth map to the circle of a compact
3-manifold with boundary is the projection of a product with a smooth surface, smoothly in both
directions. -/
theorem exists_smooth_trivialization_of_regular {g : N → Circle}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (b : Circle)
    (hne : (g ⁻¹' {b}).Nonempty)
    (hreg : ∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) g x X ≠ 0) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) ∞ F) (e : Trivialization F g), b ∈ e.baseSet ∧
      ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source ∧
      ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target := by
  have hgc : Continuous g := continuous_induced_rng.2 hg.continuous
  have hgs : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ g :=
    ContMDiff.codRestrict_sphere (n := 1) hg fun x => (g x).2
  have hhs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => ((g y * b⁻¹ : Circle) : ℂ) :=
    contMDiff_mul hg contMDiff_const
  set S : Set N := g ⁻¹' {b}
  set U : Set N := {x | 0 < ((g x * b⁻¹ : Circle) : ℂ).re}
  set f : N → ℝ := fun x => ((g x * b⁻¹ : Circle) : ℂ).im
  have hU : IsOpen U := isOpen_lt continuous_const (contMDiff_re hhs).continuous
  have hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U := (contMDiff_im hhs).contMDiffOn
  -- a point of the right half circle is known by its imaginary part
  have hker : ∀ {z w : Circle}, 0 < ((z * b⁻¹ : Circle) : ℂ).re →
      0 < ((w * b⁻¹ : Circle) : ℂ).re →
      ((z * b⁻¹ : Circle) : ℂ).im = ((w * b⁻¹ : Circle) : ℂ).im → z = w := fun {z w} h1 h2 h => by
    have e1 := normSq_coe (z * b⁻¹)
    have e2 := normSq_coe (w * b⁻¹)
    rw [Complex.normSq_apply] at e1 e2
    rw [h] at e1
    exact mul_right_cancel (Circle.ext (Complex.ext (by nlinarith) h) : z * b⁻¹ = w * b⁻¹)
  have hSeq : S = {x ∈ U | f x = 0} := by
    ext x
    refine ⟨fun hx => ?_, fun ⟨h1, h2⟩ => hker h1 ?_ ?_⟩
    · have h1 : g x * b⁻¹ = 1 := by rw [show g x = b from hx, mul_inv_cancel]
      refine ⟨show 0 < ((g x * b⁻¹ : Circle) : ℂ).re from ?_,
        show ((g x * b⁻¹ : Circle) : ℂ).im = 0 from ?_⟩ <;> rw [h1] <;> simp
    · rw [mul_inv_cancel]
      simp
    · rw [mul_inv_cancel, Circle.coe_one, Complex.one_im]
      exact h2
  have hreg' : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary N → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := fun x hx => by
    obtain ⟨X, hX0, hX⟩ := hreg x hx
    refine ⟨X, hX0, fun h0 => hX ?_⟩
    have h1 : g x * b⁻¹ = 1 := by rw [show g x = b from hx, mul_inv_cancel]
    have h2 : angularSpeed (𝓡∂ 3) (fun y => g y * b⁻¹) x X = angularSpeed (𝓡∂ 3) g x X := by
      rw [angularSpeed_mul (hg.of_le (by simp)) contMDiff_const, angularSpeed_const, add_zero]
    have h0' : realDifferential (𝓡∂ 3) (fun y => ((g y * b⁻¹ : Circle) : ℂ).im) x X = 0 := h0
    rw [← h2, angularSpeed]
    simp only [h1, Circle.coe_one, Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero]
    exact h0'
  have hS : Canon.IsSmoothTwoSidedSurface S :=
    ⟨isClosed_singleton.preimage hgc, U, f, hU, hf, hSeq, hreg'⟩
  have hSc : IsCompact S := (isClosed_singleton.preimage hgc).isCompact
  have : SigmaCompactSpace N := inferInstance
  obtain ⟨r, D, hr, hSD⟩ := hS.exists_retraction hSc
  obtain ⟨ε, c, hε, hc, hcU, hScr, hrc, -, -⟩ :=
    Canon.exists_productNeighbourhood_of_retraction hSc hU hf hSeq hreg' hr hSD
  choose le hlc lc hlc' hsc hcsub hrsrc hlS hcoord using fun s : S =>
    Canon.exists_normalChart hU hf hSeq hr s.2 (hSD s.2) (hreg' s s.2)
  -- the arc
  set O : Set N := range c ∩ ⋃ s : S, (lc s).source
  have hO : IsOpen O := hc.isOpen_range.inter (isOpen_iUnion fun s => (lc s).open_source)
  have hSO : S ⊆ O := fun x hx => ⟨hScr hx, mem_iUnion.2 ⟨⟨x, hx⟩, hsc _⟩⟩
  set q : Circle → ℂ := fun z => ((z * b⁻¹ : Circle) : ℂ) with hq
  have hqc : Continuous q := continuous_subtype_val.comp (continuous_id.mul continuous_const)
  set V : Set Circle := ({z | 0 < (q z).re} ∩ {z | |(q z).im| < ε}) ∩ (g '' Oᶜ)ᶜ
  have hV : IsOpen V :=
    ((isOpen_lt continuous_const (Complex.continuous_re.comp hqc)).inter
      (isOpen_lt (Complex.continuous_im.comp hqc).abs continuous_const)).inter
      (hO.isClosed_compl.isCompact.image hgc).isClosed.isOpen_compl
  have hqb : q b = 1 := by simp only [q, mul_inv_cancel, Circle.coe_one]
  have hbV : b ∈ V := ⟨⟨by simp [hqb], by simp [hqb, hε]⟩, fun ⟨x, hx, hxb⟩ => hx (hSO hxb)⟩
  have hVO : ∀ {x}, g x ∈ V → x ∈ O := fun {x} hx => by_contra fun h => hx.2 ⟨x, h, rfl⟩
  obtain ⟨cs, hM, hincl, hlift⟩ := hS.exists_smoothAtlas
  obtain ⟨s₀, hs₀⟩ := hne
  classical
  let prj : N → S := fun x => if hx : r x ∈ S then ⟨r x, hx⟩ else ⟨s₀, hs₀⟩
  have hpr : ∀ {x}, x ∈ range c → (prj x : N) = r x := by
    rintro _ ⟨⟨s, t⟩, rfl⟩
    simp [prj, (hrc s t).1]
  let τ : Circle → Ioo (-1 : ℝ) 1 := fun z =>
    if h : (q z).im / ε ∈ Ioo (-1 : ℝ) 1 then ⟨(q z).im / ε, h⟩ else ⟨0, by simp⟩
  have hτ : ∀ {z}, z ∈ V → (τ z : ℝ) = (q z).im / ε := fun {z} hz => by
    have h : (q z).im / ε ∈ Ioo (-1 : ℝ) 1 := by
      have := abs_lt.1 (show |(q z).im| < ε from hz.1.2)
      exact ⟨by rw [lt_div_iff₀ hε]; linarith, by rw [div_lt_iff₀ hε]; linarith⟩
    simp only [τ, dif_pos h]
  have hback : ∀ {z : Circle} (s : S), z ∈ V → g (c (s, τ z)) = z := fun {z} s hz => by
    refine hker (hcU (mem_range_self (s, τ z))).1 hz.1.1 ?_
    show f (c (s, τ z)) = (q z).im
    rw [(hrc s (τ z)).2, hτ hz, mul_div_cancel₀ _ hε.ne']
  have hτc : ContinuousOn τ V := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (((Complex.continuous_im.comp hqc).div_const ε).continuousOn.congr fun z hz => hτ hz)
  have hsrc : IsOpen (g ⁻¹' V) := hV.preimage hgc
  have hprs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 2) ∞ prj (g ⁻¹' V) := by
    refine hlift prj _ hsrc ?_
    exact ((hr.smooth.mono fun x hx => (hcU (hVO hx).1).2).congr fun x hx => hpr (hVO hx).1)
  let e : Trivialization S g :=
    { toFun := fun x => (g x, prj x)
      invFun := fun p => c (p.2, τ p.1)
      source := g ⁻¹' V
      target := V ×ˢ univ
      map_source' := fun x hx => ⟨hx, mem_univ _⟩
      map_target' := fun p hp => show g _ ∈ V from (hback p.2 hp.1).symm ▸ hp.1
      left_inv' := fun x hx => by
        obtain ⟨⟨s, t⟩, rfl⟩ := (hVO hx).1
        show c (prj (c (s, t)), τ (g (c (s, t)))) = c (s, t)
        congr 1
        refine Prod.ext (Subtype.ext ((hpr (mem_range_self _)).trans (hrc s t).1)) (Subtype.ext ?_)
        rw [hτ hx]
        show f (c (s, t)) / ε = t
        rw [(hrc s t).2, mul_div_cancel_left₀ _ hε.ne']
      right_inv' := fun p hp => Prod.ext (hback p.2 hp.1)
        (Subtype.ext ((hpr (mem_range_self _)).trans (hrc _ _).1))
      open_source := hsrc
      open_target := hV.prod isOpen_univ
      continuousOn_toFun := hgc.continuousOn.prodMk hprs.continuousOn
      continuousOn_invFun := hc.continuous.comp_continuousOn
        (continuous_snd.continuousOn.prodMk (hτc.comp continuous_fst.continuousOn fun p hp => hp.1))
      baseSet := V
      open_baseSet := hV
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  refine ⟨S, inferInstance, cs, hM, e, hbV, hgs.contMDiffOn.prodMk hprs, fun p hp => ?_⟩
  -- the inverse, read in a normal chart
  obtain ⟨z₀, s₁⟩ := p
  have hy : c (s₁, τ z₀) ∈ g ⁻¹' V := e.toOpenPartialHomeomorph.map_target hp
  obtain ⟨s, hs⟩ := mem_iUnion.1 (hVO hy).2
  let v : Circle × S → EuclideanSpace ℝ (Fin 3) := fun p =>
    Canon.coordProj 2 (le s p.2).val + (q p.1).im • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  set W : Set (Circle × S) := e.target ∩ (fun p => c (p.2, τ p.1)) ⁻¹' (lc s).source
  have hW : IsOpen W := e.toOpenPartialHomeomorph.symm.continuousOn.isOpen_inter_preimage
    e.open_target (lc s).open_source
  have hval : ∀ p ∈ W, (lc s (c (p.2, τ p.1))).val = v p ∧ (p.2 : N) ∈ (le s).source :=
    fun p hp => by
      obtain ⟨hp1, hp2⟩ := hp
      have hr2 : r (c (p.2, τ p.1)) = p.2 := (hrc _ _).1
      refine ⟨?_, hr2 ▸ hrsrc s hp2⟩
      rw [hcoord s _ hp2, hr2, (hrc _ _).2, hτ (show p.1 ∈ V from hp1.1),
        mul_div_cancel₀ _ hε.ne']
  have hqs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ q :=
    contMDiff_mul (contMDiff_coe_sphere (n := 1)) contMDiff_const
  have hv : ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ v W := by
    refine ContMDiffOn.add ?_ ?_
    · exact (Canon.coordProj 2).contMDiff.comp_contMDiffOn ((𝓡∂ 3).contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas (hlc s)).comp
          (hincl.comp contMDiff_snd).contMDiffOn fun p hp => (hval p hp).2))
    · exact (((ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).contMDiff.comp
          (Complex.imCLM.contMDiff.comp (hqs.comp contMDiff_fst))).congr
            fun p => by simp [Complex.imCLM_apply]).contMDiffOn
  have hinv : ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞
      (fun p => c (p.2, τ p.1)) W := by
    refine ((contMDiffOn_symm_of_mem_maximalAtlas (hlc' s)).comp
      ((𝓡∂ 3).contMDiffOn_symm.comp hv fun p hp => ⟨_, (hval p hp).1⟩) fun p hp => ?_).congr
      fun p hp => ?_
    · show (𝓡∂ 3).symm (v p) ∈ (lc s).target
      rw [← (hval p hp).1, show (𝓡∂ 3).symm (lc s (c (p.2, τ p.1))).val = _ from
        (𝓡∂ 3).left_inv _]
      exact (lc s).map_source hp.2
    · show _ = (lc s).symm ((𝓡∂ 3).symm (v p))
      rw [← (hval p hp).1, show (𝓡∂ 3).symm (lc s (c (p.2, τ p.1))).val = _ from
        (𝓡∂ 3).left_inv _, (lc s).left_inv hp.2]
  exact (hinv.contMDiffAt (hW.mem_nhds ⟨hp, hs⟩)).contMDiffWithinAt

end Circle

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **Forward maps are smooth fibrations.**  A class induced by a smooth map that turns forward
at every point, along a vector tangent to the boundary at boundary points, is smoothly fibred. -/
theorem isSmoothlyFibred_of_forward {x₀ : N} (g : C(N, Circle))
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    (hpos : ∀ x, ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ 0 < Circle.angularSpeed (𝓡∂ 3) g x X)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) :
    IsSmoothlyFibred φ := by
  obtain ⟨v, hv, htan, hv0⟩ := Circle.exists_field_angularSpeed_pos hg hpos
  -- the map is onto: its values form a clopen part of the circle
  have hsurj : Function.Surjective g := by
    have hopen : IsOpen (range g) := isOpen_iff_mem_nhds.2 fun z ⟨x, hx⟩ => by
      obtain ⟨e, he⟩ := Circle.exists_trivialization_of_angularSpeed_pos hg hv htan hv0 z
      refine Filter.mem_of_superset (e.open_baseSet.mem_nhds he) fun w hw =>
        ⟨_, e.proj_symm_apply (x := (w, (e x).2)) (e.mem_target.2 hw)⟩
    exact range_eq_univ.1 (IsClopen.eq_univ ⟨(isCompact_range g.continuous).isClosed, hopen⟩
      ⟨g x₀, mem_range_self x₀⟩)
  refine ⟨g, fun b => Circle.exists_smooth_trivialization_of_regular hg b (hsurj b)
    fun x _ => ?_, hφ⟩
  exact ⟨v x, htan x, (hv0 x).ne'⟩

end Manifold3
