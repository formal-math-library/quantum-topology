/-
Bicollared tori made smooth.
-/
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Bicollared tori made smooth

A topological collar of a torus in a smooth 3-manifold becomes, after an isotopy of the
manifold supported in the collar, a smooth collar: the straightening of handles makes the collar
regular on a compact part, and a change of height squeezes the whole line into that part.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_isotopic_smooth_collar`,
  `NormalSurfaces.TorusUniqueness.exists_smooth_collar`: the smooth collar.
* `NormalSurfaces.TorusUniqueness.isLocalDiffeomorphAt_height`: a change of height.
* `NormalSurfaces.TorusUniqueness.isSmoothEmbedding_level`: a level of a smooth collar is a
  smooth embedding.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

set_option quotPrecheck false in
set_option quotPrecheck false in
/-- A strictly increasing smooth height with values in `(-3, 3)` that fixes the middle. -/
private def squeeze (t : ℝ) : ℝ := 2 * Real.arctan t

private theorem strictMono_squeeze : StrictMono squeeze :=
  Real.arctan_strictMono.const_mul two_pos

private theorem squeeze_mem (t : ℝ) : squeeze t ∈ Icc (-4 : ℝ) 4 := by
  have := Real.neg_pi_div_two_lt_arctan t
  have := Real.arctan_lt_pi_div_two t
  have := Real.pi_le_four
  constructor <;> simp only [squeeze] <;> linarith

private theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  contDiff_const.mul Real.contDiff_arctan

private theorem deriv_squeeze_ne_zero (t : ℝ) : deriv squeeze t ≠ 0 := by
  rw [show deriv squeeze t = 2 * (1 / (1 + t ^ 2)) from
    ((Real.hasDerivAt_arctan t).const_mul 2).deriv]
  positivity

/-- A change of height with nowhere vanishing derivative is a local diffeomorphism of the
product. -/
theorem isLocalDiffeomorphAt_height {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, deriv h t ≠ 0) (p : (Circle × Circle) × ℝ) :
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map id h) p := by
  refine ((Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph p.1).prodMap
    (Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      hh.contMDiff.contMDiffOn (mem_univ p.2) ?_)
  rw [mfderiv_eq_fderiv]
  have hL : (fderiv ℝ h p.2 : ℝ → ℝ) = fun c => deriv h p.2 * c := funext fun c => by
    rw [show c = c • (1 : ℝ) by simp, map_smul, fderiv_apply_one_eq_deriv]
    simp [mul_comm]
  have hb : Bijective (fderiv ℝ h p.2 : ℝ → ℝ) :=
    hL ▸ (Equiv.mulLeft₀ _ (hd p.2)).bijective
  exact hb

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **A bicollared torus made smooth by an isotopy.** A topological collar of a torus becomes,
after the end of an isotopy of the identity supported in a compact part of the collar, a smooth
collar in that compact part with the same middle. -/
theorem exists_isotopic_smooth_collar {d : (Circle × Circle) × ℝ → N} (hd : IsOpenEmbedding d) :
    ∃ (Ψ : N ≃ₜ N) (e : (Circle × Circle) × ℝ → N) (K : Set N), IsCompact K ∧ K ⊆ range d ∧
      Canon.IsIsotopicToIdRel Kᶜ Ψ ∧ EqOn Ψ id Kᶜ ∧ IsOpenEmbedding e ∧
          (∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p) ∧
      range e ⊆ K ∧ ∀ k, e (k, 0) = Ψ (d (k, 0)) := by
  obtain ⟨X, _, _, _, _, κ, hκd, hκo, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) (E' := EuclideanSpace ℝ (Fin 3))
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]))
  have hκs : Surjective κ := range_eq_univ.1
    (hκr.trans ModelWithCorners.interior_eq_univ)
  let κe : X ≃ₜ (Circle × Circle) × ℝ := (IsHomeomorph.mk hκo.continuous hκo.isOpenMap
    ⟨hκo.injective, hκs⟩).homeomorph κ
  let U : TopologicalSpace.Opens N := ⟨range d, hd.isOpen_range⟩
  let g : X ≃ₜ U := κe.trans hd.isEmbedding.toHomeomorph
  obtain ⟨φ, hφ, ⟨S, hS, hSU, hφS⟩, hφr⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular g
    (C := κe ⁻¹' (univ ×ˢ Icc (-4 : ℝ) 4))
    (κe.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc))
    (K := ∅) isClosed_empty (empty_subset _)
    (U := κe ⁻¹' (univ ×ˢ Ioo (-5 : ℝ) 5))
    ((isOpen_univ.prod isOpen_Ioo).preimage κe.continuous)
    (preimage_mono (prod_mono_right fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  let j : X → N := fun x => (g x : N)
  have hj : IsOpenEmbedding j := U.isOpen.isOpenEmbedding_subtypeVal.comp g.isOpenEmbedding
  let B : Set X := κe ⁻¹' (univ ×ˢ Icc (-5 : ℝ) 5)
  have hB : IsCompact B := κe.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)
  obtain ⟨Ψ, hiso, hΨ, hΨout⟩ := hφ.exists_extend hj hB fun x hx => .inl fun h =>
    hx (preimage_mono (prod_mono_right Ioo_subset_Icc_self) h)
  have hSB : S ⊆ B := fun x hx =>
    ⟨mem_univ _, Ioo_subset_Icc_self ((hSU hx).1 : κe x ∈ univ ×ˢ Ioo (-5 : ℝ) 5).2⟩
  let e : (Circle × Circle) × ℝ → N := fun p => j (φ (κe.symm (p.1, squeeze p.2)))
  have heB : ∀ p : (Circle × Circle) × ℝ, φ (κe.symm (p.1, squeeze p.2)) ∈ B := fun p => by
    by_cases h : φ (κe.symm (p.1, squeeze p.2)) ∈ S
    · exact hSB h
    · have h' : φ (φ (κe.symm (p.1, squeeze p.2))) = φ (κe.symm (p.1, squeeze p.2)) := hφS h
      rw [φ.injective h']
      show κe (κe.symm _) ∈ univ ×ˢ Icc (-5 : ℝ) 5
      rw [κe.apply_symm_apply]
      exact ⟨trivial, ⟨by linarith [(squeeze_mem p.2).1], by linarith [(squeeze_mem p.2).2]⟩⟩
  have hed : ∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p := fun p => by
    have hinv : IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ κe.symm
        (p.1, squeeze p.2) := by
      refine (hκd (κe.symm (p.1, squeeze p.2))).of_comp (K := (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)))
        (g := (κe.symm : (Circle × Circle) × ℝ → X)) κe.symm.continuous.continuousAt ?_
      exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
        ((Diffeomorph.refl (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)
            ∞).isLocalDiffeomorph _)
        (Eventually.of_forall fun q => κe.apply_symm_apply q)
    exact (((isLocalDiffeomorphAt_height contDiff_squeeze deriv_squeeze_ne_zero p).comp
      (K := 𝓡 3) (P := X) hinv).comp
      (K := 𝓡 3) (P := U) (hφr (.inl (show κe (κe.symm (p.1, squeeze p.2)) ∈
        univ ×ˢ Icc (-4 : ℝ) 4 by
          rw [κe.apply_symm_apply]; exact ⟨trivial, squeeze_mem p.2⟩)))).comp
      (K := 𝓡 3) (P := N) (U.isLocalDiffeomorph_val _)
  refine ⟨Ψ, e, j '' B, hB.image hj.continuous, ?_, hiso.mono fun y hy => .inl hy,
    fun y hy => hΨout y hy, ?_, hed, range_subset_iff.2 fun p => ⟨_, heB p, rfl⟩, fun k => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact (g x).2
  · refine .of_continuous_injective_isOpenMap (IsLocalDiffeomorph.contMDiff hed).continuous
      (fun p q hpq => ?_) (IsLocalDiffeomorph.isLocalHomeomorph hed).isOpenMap
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (κe.symm.injective (φ.injective (hj.injective hpq)))
    exact Prod.ext h1 (strictMono_squeeze.injective h2)
  · have hd0 : j (κe.symm (k, 0)) = d (k, 0) := by
      show d (κe (κe.symm (k, 0))) = _
      rw [κe.apply_symm_apply]
    rw [← hd0, hΨ]
    simp [e, squeeze]

/-- **A bicollared torus made smooth.** A topological collar of a torus becomes, after a
homeomorphism supported in a compact part of the collar, a smooth collar in that compact part
with the same middle. -/
theorem exists_smooth_collar {d : (Circle × Circle) × ℝ → N} (hd : IsOpenEmbedding d) :
    ∃ (Ψ : N ≃ₜ N) (e : (Circle × Circle) × ℝ → N) (K : Set N), IsCompact K ∧ K ⊆ range d ∧
      EqOn Ψ id Kᶜ ∧ IsOpenEmbedding e ∧
          (∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p) ∧
      range e ⊆ K ∧ ∀ k, e (k, 0) = Ψ (d (k, 0)) := by
  obtain ⟨Ψ, e, K, hK, hKd, -, h⟩ := exists_isotopic_smooth_collar hd
  exact ⟨Ψ, e, K, hK, hKd, h⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Coordinates of the space from those of the torus and the height. -/
private def spaceCoords :
    ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 ![v.1.1 0, v.1.2 0, v.2]
      invFun := fun w => ((WithLp.toLp 2 fun _ => w 0, WithLp.toLp 2 fun _ => w 1), w 2)
      map_add' := fun v v' => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp
      left_inv := fun v => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · ext i; rw [Subsingleton.elim i 0]; simp
        · ext i; rw [Subsingleton.elim i 0]; simp
        · simp
      right_inv := fun w => by ext i; fin_cases i <;> simp }

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The exponential chart of the half space is smooth. -/
private theorem contMDiff_expChart :
    ContMDiff (𝓡 3) (𝓡∂ 3) ∞ (EuclideanHalfSpace.expChart 3) := fun x => by
  refine (contMDiffAt_iff).2 ⟨((EuclideanHalfSpace.expChart 3).continuousOn.continuousAt
    ((EuclideanHalfSpace.expChart 3).open_source.mem_nhds (by simp))), ?_⟩
  simpa [Function.comp_def, chartAt_self_eq] using
    (EuclideanHalfSpace.contDiffOn_expChart 3 ∞) _ (mem_range_self x)

/-- The logarithmic chart of the open half space is smooth. -/
private theorem contMDiffAt_expChart_symm {z : EuclideanHalfSpace 3} (hpos : 0 < z.1 0) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ (EuclideanHalfSpace.expChart 3).symm z := by
  refine contMDiffAt_iff.2 ⟨(EuclideanHalfSpace.expChart 3).continuousAt_symm hpos, ?_⟩
  have hmem : (𝓡∂ 3) z ∈
      (𝓡∂ 3).symm ⁻¹' (EuclideanHalfSpace.expChart 3).target ∩ range (𝓡∂ 3) := by
    refine ⟨?_, mem_range_self z⟩
    rw [mem_preimage, (𝓡∂ 3).left_inv]
    exact hpos
  have h := ((EuclideanHalfSpace.contDiffOn_expChart_symm 3 ∞) _ hmem).mono_of_mem_nhdsWithin
    (t := range (𝓡∂ 3)) (inter_mem (nhdsWithin_le_nhds
      (((EuclideanHalfSpace.expChart 3).open_target.preimage
        (𝓡∂ 3).continuous_symm).mem_nhds hmem.1)) self_mem_nhdsWithin)
  simpa [Function.comp_def, chartAt_self_eq] using h

/-- The coordinates of the space are smooth on the product of the models. -/
private theorem contMDiff_spaceCoords :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun v : ModelProd (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) × ℝ => spaceCoords v) ∧
    ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (M' := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) × ℝ)
      spaceCoords.symm := by
  have h1 := spaceCoords.contDiff (n := ∞) |>.contMDiff
  have h2 := spaceCoords.symm.contDiff (n := ∞) |>.contMDiff
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1 h2
  exact ⟨h1, h2⟩

/-- **A level of a smooth collar is a smooth embedding.** -/
theorem isSmoothEmbedding_level {f : (Circle × Circle) × ℝ → M} (hf : IsOpenEmbedding f)
    (hfd : ∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f p) :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) ∞ fun k => f (k, 0) := by
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun k => ?_⟩,
    hf.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))⟩
  let c : OpenPartialHomeomorph (Circle × Circle)
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) := chartAt _ k
  have hc : c ∈ IsManifold.maximalAtlas ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle) :=
      IsManifold.chart_mem_maximalAtlas k
  -- the chart of the torus, with positive first coordinate
  let r : OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
    (Manifold.expCoordinate 0).prod (OpenPartialHomeomorph.refl _)
  let φ := c ≫ₕ r
  have hexp := Manifold.expCoordinate_mem_maximalAtlas 0
  have hr : ContMDiffOn ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ r r.source := by
    have h := (contMDiffOn_of_mem_maximalAtlas hexp).prodMap
      (contMDiffOn_id (I := 𝓡 1) (M := EuclideanSpace ℝ (Fin 1)) (s := univ) (n := ∞))
    rwa [chartedSpaceSelf_prod] at h
  have hr' : ContMDiffOn ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ r.symm r.target := by
    have h := (contMDiffOn_symm_of_mem_maximalAtlas hexp).prodMap
      (contMDiffOn_id (I := 𝓡 1) (M := EuclideanSpace ℝ (Fin 1)) (s := univ) (n := ∞))
    rwa [chartedSpaceSelf_prod] at h
  have hφ : φ ∈ IsManifold.maximalAtlas ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle) :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn φ
      (hr.comp ((contMDiffOn_of_mem_maximalAtlas hc).mono fun y hy => hy.1) fun y hy => hy.2)
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).comp (hr'.mono fun y hy => hy.1)
        fun y hy => hy.2)
  -- the chart of the manifold
  have : Nonempty ((Circle × Circle) × ℝ) := ⟨(k, 0)⟩
  let G : OpenPartialHomeomorph M (EuclideanHalfSpace 3) :=
    ((hf.toOpenPartialHomeomorph f).symm ≫ₕ c.prod (OpenPartialHomeomorph.refl ℝ)) ≫ₕ
      (spaceCoords.toHomeomorph.toOpenPartialHomeomorph ≫ₕ EuclideanHalfSpace.expChart 3)
  have hinv : ∀ p, (hf.toOpenPartialHomeomorph f).symm (f p) = p :=
    fun p => hf.toOpenPartialHomeomorph_left_inv f
  have hG : ∀ p, G (f p) = EuclideanHalfSpace.expChart 3 (spaceCoords (c p.1, p.2)) := fun p => by
    simp [G, hinv]
  have hGs : ∀ p, p.1 ∈ c.source → f p ∈ G.source := fun p hp => by simp [G, hinv, hp]
  have hGm : G ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · intro y hy
      obtain ⟨p, rfl⟩ : y ∈ range f := by simpa [G] using hy.1.1
      refine ContMDiffAt.contMDiffWithinAt ((hfd p).contMDiffAt_comp_iff_o.1 ?_)
      have hp : p.1 ∈ c.source := by simpa [G, hinv] using hy.1.2
      rw [show G ∘ f = fun q => EuclideanHalfSpace.expChart 3 (spaceCoords (c q.1, q.2)) from
        funext hG]
      exact (contMDiff_expChart _).comp p ((contMDiff_spaceCoords.1 _).comp p
        ((((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
          (c.open_source.mem_nhds hp)).comp p contMDiffAt_fst).prodMk contMDiffAt_snd))
    · intro z hz
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hpos : 0 < z.1 0 := hz.1.1
      set v : ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) × ℝ :=
        spaceCoords.symm ((EuclideanHalfSpace.expChart 3).symm z)
      have hv : v.1 ∈ c.target := by
        simpa [G, v] using hz.2
      have hsymm : ∀ w, G.symm w = f (c.symm (spaceCoords.symm
          ((EuclideanHalfSpace.expChart 3).symm w)).1,
          (spaceCoords.symm ((EuclideanHalfSpace.expChart 3).symm w)).2) := fun w => by
        simp [G]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hsymm)
      have hcs : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ModelProd (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)) × ℝ => (c.symm q.1, q.2)) v :=
        (((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
          (c.open_target.mem_nhds hv)).comp v contMDiffAt_fst).prodMk contMDiffAt_snd
      exact (hfd _).contMDiffAt.comp z
          (ContMDiffAt.comp z (I' := (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))) hcs
        ((contMDiff_spaceCoords.2 _).comp z (contMDiffAt_expChart_symm hpos)))
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (hf.continuous.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt)
    spaceCoords φ G ?_ (hGs (k, 0) (mem_chart_source _ k)) hφ hGm fun u hu => ?_
  · simp [φ, r, c, Manifold.expCoordinate]
  · rw [OpenPartialHomeomorph.extend_target] at hu
    have h1 : u ∈ φ.target := by simpa using hu.1
    have hu' : 0 < u.1 0 ∧ r.symm u ∈ c.target := ⟨h1.1.1, h1.2⟩
    have hr0 : (r.symm u).1 0 = Real.log (u.1 0) ∧ (r.symm u).2 = u.2 := ⟨by
      show (WithLp.toLp 2 (Fin.cons (Real.log (u.1 0)) (Fin.tail u.1.ofLp)) :
        EuclideanSpace ℝ (Fin 1)) 0 = _
      simp, rfl⟩
    show (G (f (c.symm (r.symm u), 0))).1 = spaceCoords (u, 0)
    rw [hG, c.right_inv hu'.2, EuclideanHalfSpace.expChart_apply]
    ext i
    fin_cases i <;> simp [spaceCoords, hr0, Real.exp_log hu'.1]

end NormalSurfaces.TorusUniqueness

end
