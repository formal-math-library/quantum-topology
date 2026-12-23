/-
A germ of diffeomorphism of a collar as the quotient of two diffeotopic diffeomorphisms.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Manifold.CollarGermRel

/-!
# Germs of collar diffeomorphisms and isotopies

A germ `g` of diffeomorphism along the end of a collar `[0, ∞) × N` is, near the end, the level
map `p ↦ (p.1, (g p).2)` followed by the inverse of a height map `(s, y) ↦ (A (s, y), y)`.  Both
maps are joined to the identity by diffeotopies fixing the end and the far part of the collar:
the first by shrinking the height at which `g` is evaluated, the second by convex combinations of
heights.  Carried into a manifold by a collar they give diffeotopies of the manifold.

## Main definitions

* `StableMappingClass.IsCollarIsotopy Φ R`: a smooth path of diffeomorphisms of the collar from
  the identity, fixing the end and the points of height at least `R`.

## Main results

* `StableMappingClass.exists_isCollarIsotopy_eq_germ`: the two diffeotopies of a germ.
* `StableMappingClass.contMDiff_uncurry_collarMap`: diffeotopies of the collar give smooth
  families of maps of the manifold.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]

/-- A smooth path of diffeomorphisms of the collar `[0, ∞) × N`, starting at the identity, of
which every stage fixes the end and the points of height at least `R`. -/
structure IsCollarIsotopy
    (Φ : ℝ → (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)) (R : ℝ) : Prop where
  /-- The path is smooth in time and point together. -/
  contMDiff : ContMDiff (𝓘(ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod J) ∞
    (fun p : ℝ × (EuclideanHalfSpace 1 × N) => Φ p.1 p.2)
  /-- It starts at the identity. -/
  zero : ∀ q, Φ 0 q = q
  /-- Every stage fixes the end. -/
  fix_end : ∀ t x, Φ t (halfLineMk 0, x) = (halfLineMk 0, x)
  /-- Every stage fixes the far part. -/
  fix_far : ∀ t (q : EuclideanHalfSpace 1 × N), R ≤ halfLineCoord q.1 → Φ t q = q

/-- The coordinate of the half line of a map into the collar with given height. -/
theorem halfLineCoord_mk_comp {α : Type*} {B : α → ℝ} (hB : ∀ a, 0 ≤ B a) :
    (fun a => halfLineCoord (halfLineMk (B a))) = B :=
  funext fun a => halfLineCoord_mk_of_nonneg (hB a)

/-- A nonnegative function on the half line which vanishes at `0` has nonnegative derivative
there in the inward direction. -/
theorem mfderiv_single_nonneg {β : EuclideanHalfSpace 1 → ℝ}
    (hβ : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) β (halfLineMk 0)) (h0 : β (halfLineMk 0) = 0)
    (hnn : ∀ p, 0 ≤ β p) :
    (0 : ℝ) ≤ mfderiv (𝓡∂ 1) 𝓘(ℝ) β (halfLineMk 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ) β (halfLineMk 0) with hD
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) with hL
  have hL1 : L 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := equivOfUnique_symm_eq_single 1
  have hpt : extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) = L 0 := by
    simp only [extChartAt, chartAt_self_eq, mfld_simps, map_zero]
    ext i
    rw [Subsingleton.elim i 0]
    exact halfLineCoord_mk_of_nonneg le_rfl
  have h1 := hβ.hasMFDerivAt.2
  rw [hpt] at h1
  have h2 : HasDerivWithinAt
      (writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ) (halfLineMk 0) β ∘ L) (D (L 1)) (Ici 0) 0 := by
    refine HasFDerivWithinAt.hasDerivWithinAt
      (h1.comp (0 : ℝ) L.hasFDerivWithinAt fun s hs => ⟨halfLineMk s, ?_⟩)
    ext i
    rw [Subsingleton.elim i 0]
    show halfLineCoord (halfLineMk s) = (L s) 0
    rw [halfLineCoord_mk_of_nonneg hs]
    simp [hL]
  have h3 : ∀ s : ℝ, 0 ≤ writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ) (halfLineMk 0) β (L s) := fun s => by
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    exact hnn _
  have h4 : writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ) (halfLineMk 0) β (L 0) = 0 := by
    rw [← hpt]
    simp only [writtenInExtChartAt, comp_apply, extChartAt_to_inv]
    simpa [extChartAt, chartAt_self_eq] using h0
  rw [← hL1]
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h2.Ioi_of_Ici) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  refine div_nonneg ?_ (by simp only [mem_Ioi] at hs; linarith)
  simp only [comp_apply]
  rw [h4, sub_zero]
  exact h3 s

/-- At the end the differential of the map with height `B` is injective exactly when the inward
derivative of the height is not zero. -/
theorem injective_mfderiv_prodMk_halfLineMk_iff {B : EuclideanHalfSpace 1 × N → ℝ}
    (hB : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ B) (hnn : ∀ q, 0 ≤ B q) (y : N) :
    Injective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
        (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (B q), q.2)) (halfLineMk 0, y)) ↔
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => B (p, y)) (halfLineMk 0)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ (0 : ℝ) := by
  set p₀ : EuclideanHalfSpace 1 × N := (halfLineMk 0, y) with hp₀
  set Ψ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (B q), q.2) with hΨ
  have hΨd : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Ψ p₀ :=
    (((contMDiff_halfLineMk_comp hB hnn).prodMk contMDiff_snd) p₀).mdifferentiableAt (by simp)
  have hBd : MDifferentiableAt ((𝓡∂ 1).prod J) 𝓘(ℝ) B p₀ := (hB p₀).mdifferentiableAt (by simp)
  set D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F :=
    mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Ψ p₀ with hD
  set DB : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ) B p₀ with hDB
  have hfst : ∀ v, (D v).1 0 = DB v := by
    have h1 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ) (fun q => halfLineCoord (Ψ q).1) p₀
        (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ _ F)).comp D) :=
      ((hasMFDerivAt_halfLineCoord (Ψ p₀).1).comp _ (hasMFDerivAt_fst (Ψ p₀))).comp _
        hΨd.hasMFDerivAt
    rw [show (fun q => halfLineCoord (Ψ q).1) = B from halfLineCoord_mk_comp hnn] at h1
    exact fun v => (congrArg (fun L : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ => L v) h1.mfderiv).symm
  have hsnd : ∀ v, (D v).2 = v.2 := mfderiv_apply_snd_of_snd_eq hΨd fun _ => rfl
  have hcurve : ∀ w, mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => B (p, y))
      (halfLineMk 0) w = DB (w, 0) := by
    intro w
    have h1 : HasMFDerivAt (𝓡∂ 1) ((𝓡∂ 1).prod J) (fun p => ((p, y) : EuclideanHalfSpace 1 × N))
        (halfLineMk 0) ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod 0) :=
      (hasMFDerivAt_id (halfLineMk 0)).prodMk (hasMFDerivAt_const y (halfLineMk 0))
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L w)
      (HasMFDerivAt.comp (f := fun p : EuclideanHalfSpace 1 => ((p, y) : EuclideanHalfSpace 1 × N))
        (halfLineMk 0) hBd.hasMFDerivAt h1).mfderiv
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  suffices key : Injective D ↔ DB (e, 0) ≠ 0 from
    key.trans (Iff.of_eq (congrArg (fun r : ℝ => r ≠ 0) (hcurve e).symm))
  constructor
  · intro hinj h
    have h1 : D (e, 0) = 0 := by
      refine Prod.ext ?_ (hsnd _)
      ext i
      rw [Subsingleton.elim i 0]
      exact (hfst _).trans h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) × F => v.1 0)
      ((injective_iff_map_eq_zero D).1 hinj _ h1)
    simp [he] at h2
  · intro hne
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hv2 : v.2 = 0 := by rw [← hsnd v, hv]; rfl
    have hv1 : v = (v.1 0) • ((e, 0) : EuclideanSpace ℝ (Fin 1) × F) := by
      refine Prod.ext ?_ (by simp [hv2])
      ext i
      rw [Subsingleton.elim i 0]
      simp [he]
    have h1 : (v.1 0) * DB (e, 0) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hv1, ← hfst v, hv]
      rfl
    rw [hv1, (mul_eq_zero.1 h1).resolve_right hne, zero_smul]

/-- The step in time, on time and point together, is smooth. -/
theorem contMDiff_step_fst {α : Type*} [TopologicalSpace α] {Hα : Type*} [TopologicalSpace Hα]
    {Eα : Type*} [NormedAddCommGroup Eα] [NormedSpace ℝ Eα] {Iα : ModelWithCorners ℝ Eα Hα}
    [ChartedSpace Hα α] :
    ContMDiff (𝓘(ℝ).prod Iα) 𝓘(ℝ) ∞ (fun p : ℝ × α => SmoothReparam.step 0 1 p.1) :=
  (SmoothReparam.contDiff_step 0 1).contMDiff.comp contMDiff_fst

variable [IsManifold J ∞ N] [FiniteDimensional ℝ F] [CompactSpace N] [T2Space N]

/-- A germ of diffeomorphism along the end of a collar is, near the end, the end of a diffeotopy
followed by the inverse of the end of another. -/
theorem exists_isCollarIsotopy_eq_germ
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) :
    ∃ (Φ Ψ : ℝ → (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
        (EuclideanHalfSpace 1 × N)) (ε R : ℝ), 0 < ε ∧ IsCollarIsotopy Φ R ∧
      IsCollarIsotopy Ψ R ∧
      ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Ψ 1 (g p) = Φ 1 p := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by
    have := hhg _ (hU0 y)
    rwa [hg0 y] at this
  obtain ⟨δV, hδV, hVmem, hVbij, -⟩ := exists_strip_deriv_pos hV hV0 hh hfix
  obtain ⟨δ, hδ, hmemU, hslice⟩ :=
    exists_strip_slice_bijective hU hV hU0 hV0 hhg hgh hg hh hg0
  obtain ⟨A, εA, RA, hεA, hAsm, hAnn, hAnear, hAfar, hAd⟩ :=
    exists_height_interpolation hV hV0 hh hfix
  have hA0 : ∀ y : N, A (halfLineMk 0, y) = 0 := fun y => by
    rw [hAnear _ (by rw [hzero]; exact hεA), hfix y, hzero]
  have hcoord : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) :=
    contMDiff_halfLineCoord.comp contMDiff_fst
  -- the inward derivative of the height is positive
  have hApos : ∀ y : N, (0 : ℝ) < mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => A (p, y))
      (halfLineMk 0) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    intro y
    refine lt_of_le_of_ne (mfderiv_single_nonneg
      (((hAsm _).comp _ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp))
      (hA0 y) fun p => hAnn _) (Ne.symm ?_)
    refine (injective_mfderiv_prodMk_halfLineMk_iff hAsm hAnn y).1 ?_
    have hopen : IsOpen {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 < εA} :=
      isOpen_lt hcoord.continuous continuous_const
    have hev : (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (A q), q.2)) =ᶠ[𝓝 (halfLineMk 0, y)]
        fun p => ((h p).1, p.2) := by
      filter_upwards [hopen.mem_nhds (show halfLineCoord ((halfLineMk 0, y) :
        EuclideanHalfSpace 1 × N).1 < εA by rwa [hzero])] with p hp
      simp only [hAnear p hp, halfLineMk_coord]
    rw [hev.mfderiv_eq]
    exact (hVbij _ (by rwa [hzero])).1
  -- the height at time `t`
  set B : ℝ → EuclideanHalfSpace 1 × N → ℝ :=
    fun t q => (1 - SmoothReparam.step 0 1 t) * halfLineCoord q.1 +
      SmoothReparam.step 0 1 t * A q with hB
  have hσ : ∀ t, 0 ≤ SmoothReparam.step 0 1 t ∧ SmoothReparam.step 0 1 t ≤ 1 := fun t =>
    ⟨SmoothReparam.step_nonneg _ _ _, SmoothReparam.step_le_one _ _ _⟩
  have hBnn : ∀ t q, 0 ≤ B t q := fun t q => add_nonneg
    (mul_nonneg (sub_nonneg.2 (hσ t).2) (halfLineCoord_nonneg _))
    (mul_nonneg (hσ t).1 (hAnn q))
  have hB0 : ∀ t y, B t (halfLineMk 0, y) = 0 := fun t y => by
    simp only [hB, hA0, hzero, mul_zero, add_zero]
  have hBfar : ∀ t (q : EuclideanHalfSpace 1 × N), RA ≤ halfLineCoord q.1 →
      B t q = halfLineCoord q.1 := fun t q hq => by
    simp only [hB, hAfar q hq]
    ring
  have hBsm : ∀ t, ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ (B t) := fun t =>
    (contMDiff_const.mul hcoord).add (contMDiff_const.mul hAsm)
  have hBd : ∀ t y s, 0 < s → 0 < deriv (fun s' => B t (halfLineMk s', y)) s := by
    intro t y s hs
    have hAd' := (differentiableAt_of_deriv_ne_zero (hAd y s hs).ne').hasDerivAt
    have hev : (fun s' => B t (halfLineMk s', y)) =ᶠ[𝓝 s]
        fun s' => (1 - SmoothReparam.step 0 1 t) * s' +
          SmoothReparam.step 0 1 t * A (halfLineMk s', y) := by
      filter_upwards [lt_mem_nhds hs] with s' hs'
      simp only [hB, halfLineCoord_mk_of_nonneg hs'.le]
    have hsum : HasDerivAt (fun s' => (1 - SmoothReparam.step 0 1 t) * s' +
          SmoothReparam.step 0 1 t * A (halfLineMk s', y))
        ((1 - SmoothReparam.step 0 1 t) * 1 +
          SmoothReparam.step 0 1 t * deriv (fun s' => A (halfLineMk s', y)) s) s :=
      ((hasDerivAt_id s).const_mul _).add (hAd'.const_mul _)
    rw [hev.deriv_eq, hsum.deriv]
    rcases (hσ t).1.eq_or_lt with hz | hz
    · rw [← hz]; simp
    · have := mul_pos hz (hAd y s hs)
      nlinarith [(hσ t).2]
  set E : ℝ → EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun t q => (halfLineMk (B t q), q.2) with hE
  have hEj : ContMDiff (𝓘(ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod J) ∞
      (fun p : ℝ × (EuclideanHalfSpace 1 × N) => E p.1 p.2) :=
    (contMDiff_halfLineMk_comp
      (((contMDiff_const.sub contMDiff_step_fst).mul (hcoord.comp contMDiff_snd)).add
        (contMDiff_step_fst.mul (hAsm.comp contMDiff_snd)))
      fun p => hBnn p.1 p.2).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hEfar : ∀ t (q : EuclideanHalfSpace 1 × N), RA ≤ halfLineCoord q.1 → E t q = q :=
    fun t q hq => by simp only [hE, hBfar t q hq, halfLineMk_coord]
  have hEsm : ∀ t, ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (E t) := fun t =>
    (contMDiff_halfLineMk_comp (hBsm t) (hBnn t)).prodMk contMDiff_snd
  have hEd : ∀ t q, Bijective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (E t) q) := by
    intro t q
    refine bijective_mfderiv_of_injective ?_
    have hqeq : ((halfLineMk (halfLineCoord q.1), q.2) : EuclideanHalfSpace 1 × N) = q :=
      Prod.ext (halfLineMk_coord q.1) rfl
    rw [← hqeq]
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with hz | hpos
    · rw [← hz]
      refine (injective_mfderiv_prodMk_halfLineMk_iff (hBsm t) (hBnn t) q.2).2 ?_
      have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => A (p, q.2))
          (halfLineMk 0) :=
        ((hAsm _).comp _ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
      set Q : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => A (p, q.2)) (halfLineMk 0) with hQ
      have hQd : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => A (p, q.2))
          (halfLineMk 0) Q := h1.hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => B t (p, q.2))
          (halfLineMk 0) ((1 - SmoothReparam.step 0 1 t) •
            (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) +
          SmoothReparam.step 0 1 t • Q) :=
        ((hasMFDerivAt_halfLineCoord (halfLineMk 0)).const_smul (1 - SmoothReparam.step 0 1 t)).add
          (hQd.const_smul (SmoothReparam.step 0 1 t))
      rw [h2.mfderiv]
      show (1 - SmoothReparam.step 0 1 t) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 +
        SmoothReparam.step 0 1 t * Q (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ (0 : ℝ)
      refine ne_of_gt ?_
      rw [PiLp.single_apply, if_pos rfl, mul_one]
      rcases (hσ t).1.eq_or_lt with hs | hs
      · rw [← hs]; simp
      · have hQpos : (0 : ℝ) <
            SmoothReparam.step 0 1 t * Q (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
          mul_pos hs (hApos q.2)
        linarith [(hσ t).2]
    · exact (injective_mfderiv_iff_deriv_ne_zero (J := J) (Ψ := E t) hpos q.2
        ((hEsm t _).mdifferentiableAt (by simp)) (fun _ => rfl)).2 (by
        have hfun : (fun s' => halfLineCoord (E t (halfLineMk s', q.2)).1) =
            fun s' => B t (halfLineMk s', q.2) :=
          funext fun s' => halfLineCoord_mk_of_nonneg (hBnn _ _)
        rw [hfun]
        exact (hBd t q.2 _ hpos).ne')
  choose Ψ hΨ using fun t => exists_diffeomorph_eq_of_isClosedMap (hEsm t)
    (bijective_prodMk_halfLineMk (hBsm t).continuous (hBnn t) (hB0 t) (hBfar t) (hBd t))
    (isClosedMap_of_eq_self_of_le (hEsm t).continuous (hEfar t)) (hEd t)
  -- the level map at time `t`
  have hη : δ / 3 < δ / 2 := by linarith
  set τ : ℝ → ℝ := fun s => s * (1 - SmoothReparam.step (δ / 3) (δ / 2) s) with hτ
  have hτnn : ∀ s, 0 ≤ s → 0 ≤ τ s := fun s hs =>
    mul_nonneg hs (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
  have hτnear : ∀ s, s ≤ δ / 3 → τ s = s := fun s hs => by
    simp only [hτ, SmoothReparam.step_of_le hη hs, sub_zero, mul_one]
  have hτfar : ∀ s, δ / 2 ≤ s → τ s = 0 := fun s hs => by
    simp only [hτ, SmoothReparam.step_of_ge hη hs, sub_self, mul_zero]
  have hτlt : ∀ s, 0 ≤ s → τ s < δ := by
    intro s hs
    rcases le_or_gt (δ / 2) s with h1 | h1
    · rw [hτfar s h1]
      exact hδ
    · have h2 : τ s ≤ s * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (SmoothReparam.step_nonneg _ _ _)) hs
      linarith
  have hστ : ∀ t s, 0 ≤ s →
      0 ≤ SmoothReparam.step 0 1 t * τ s ∧ SmoothReparam.step 0 1 t * τ s < δ := fun t s hs =>
    ⟨mul_nonneg (hσ t).1 (hτnn s hs),
      (mul_le_of_le_one_left (hτnn s hs) (hσ t).2).trans_lt (hτlt s hs)⟩
  set κ : ℝ → EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun t q => (halfLineMk (SmoothReparam.step 0 1 t * τ (halfLineCoord q.1)), q.2) with hκdef
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_id.mul (contDiff_const.sub (SmoothReparam.contDiff_step _ _))
  have hκj : ContMDiff (𝓘(ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod J) ∞
      (fun p : ℝ × (EuclideanHalfSpace 1 × N) => κ p.1 p.2) :=
    (contMDiff_halfLineMk_comp
      (contMDiff_step_fst.mul ((hτsm.contMDiff.comp hcoord).comp contMDiff_snd))
      fun p => (hστ p.1 _ (halfLineCoord_nonneg _)).1).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hκU : ∀ t q, κ t q ∈ U := fun t q => hmemU _ (by
    simp only [hκdef]
    rw [halfLineCoord_mk_of_nonneg (hστ t _ (halfLineCoord_nonneg _)).1]
    exact (hστ t _ (halfLineCoord_nonneg _)).2)
  set P : ℝ → EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun t q => (q.1, (g (κ t q)).2) with hP
  have hPj : ContMDiff (𝓘(ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod J) ∞
      (fun p : ℝ × (EuclideanHalfSpace 1 × N) => P p.1 p.2) := fun p =>
    (contMDiffAt_fst.comp p contMDiffAt_snd).prodMk (contMDiffAt_snd.comp p
      (ContMDiffAt.comp (g := g) p (hg _ (hκU _ _)).contMDiffAt (hκj p)))
  have hPsm : ∀ t, ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (P t) := fun t =>
    hPj.comp (contMDiff_const.prodMk contMDiff_id)
  have hsl : ∀ t (a : EuclideanHalfSpace 1),
      Bijective
          (fun x : N => (g (halfLineMk (SmoothReparam.step 0 1 t * τ (halfLineCoord a)), x)).2) ∧
        ∀ x : N, Injective (mfderiv J J
          (fun x' : N =>
            (g (halfLineMk (SmoothReparam.step 0 1 t * τ (halfLineCoord a)), x')).2) x) :=
    fun t a => hslice _ (hστ t _ (halfLineCoord_nonneg _)).1 (hστ t _ (halfLineCoord_nonneg _)).2
  have hPfar : ∀ t (q : EuclideanHalfSpace 1 × N), δ / 2 ≤ halfLineCoord q.1 → P t q = q :=
    fun t q hq => by simp only [hP, hκdef, hτfar _ hq, mul_zero, hg0]
  choose Φ hΦ using fun t => exists_diffeomorph_eq_of_isClosedMap (hPsm t)
    (by
      constructor
      · intro q q' hqq'
        obtain ⟨h1, h2⟩ := Prod.mk.inj hqq'
        have h1' : q.1 = q'.1 := h1
        simp only [hκdef, ← h1'] at h2
        exact Prod.ext h1' ((hsl t q.1).1.1 h2)
      · rintro ⟨a, y⟩
        obtain ⟨x, hx⟩ := (hsl t a).1.2 y
        exact ⟨(a, x), Prod.ext rfl hx⟩)
    (isClosedMap_of_eq_self_of_le (hPsm t).continuous (hPfar t))
    (fun q => bijective_mfderiv_of_injective
      ((injective_mfderiv_iff_of_fst_eq ((hPsm t q).mdifferentiableAt (by simp))
        (fun _ => rfl)).2 ((hsl t q.1).2 q.2)))
  -- near the end
  have hgcont : ContinuousOn g U := fun p hp =>
    (hg p hp).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨ε, hε, hO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < εA})
    (hgcont.isOpen_inter_preimage hU (isOpen_lt hcoord.continuous continuous_const))
    (fun x => ⟨hU0 x, by
      rw [mem_preimage, hg0 x]
      change halfLineCoord (halfLineMk 0) < εA
      rwa [hzero]⟩)
  refine ⟨Φ, Ψ, min ε (δ / 3), max RA (δ / 2), lt_min hε (by linarith),
    ⟨hPj.congr fun p => congrFun (hΦ p.1) p.2, fun q => ?_, fun t x => ?_, fun t q hq => ?_⟩,
    ⟨hEj.congr fun p => congrFun (hΨ p.1) p.2, fun q => ?_, fun t x => ?_, fun t q hq => ?_⟩,
    fun p hp => ?_⟩
  · rw [hΦ]
    simp only [hP, hκdef, SmoothReparam.step_of_le zero_lt_one le_rfl, zero_mul, hg0]
  · rw [hΦ]
    simp only [hP, hκdef, hzero, hτnear 0 (by linarith), mul_zero, hg0]
  · rw [hΦ]
    exact hPfar t q ((le_max_right _ _).trans hq)
  · rw [hΨ]
    simp only [hE, hB, SmoothReparam.step_of_le zero_lt_one le_rfl, sub_zero, one_mul, zero_mul,
      add_zero, halfLineMk_coord]
  · rw [hΨ]
    simp only [hE, hB0]
  · rw [hΨ]
    exact hEfar t q ((le_max_left _ _).trans hq)
  · obtain ⟨hpU, hgp⟩ := hO p (lt_of_lt_of_le hp (min_le_left _ _))
    rw [hΨ, hΦ]
    simp only [hE, hB, hP, hκdef, SmoothReparam.step_of_ge zero_lt_one le_rfl, sub_self, zero_mul,
      zero_add, one_mul]
    rw [hAnear _ hgp, hhg p hpU, hτnear _ (lt_of_lt_of_le hp (min_le_right _ _)).le,
      halfLineMk_coord]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [T2Space X]

omit [IsManifold J ∞ N] [FiniteDimensional ℝ F] [T2Space N] in
/-- A diffeotopy of the collar which fixes the far part induces a smooth family of maps of the
manifold. -/
theorem contMDiff_uncurry_collarMap {c : EuclideanHalfSpace 1 × N → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    {Φ : ℝ → (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)} {R : ℝ} (hΦ : IsCollarIsotopy Φ R) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × X => collarMap c (Φ p.1) p.2) := by
  rintro ⟨t, w⟩
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h1 : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod ((𝓡∂ 1).prod J)) ∞
        (fun p : ℝ × X => (p.1, hq.localInverse p.2)) (t, c q) :=
      contMDiffAt_fst.prodMk (hq.localInverse_contMDiffAt.comp (t, c q) contMDiffAt_snd)
    refine (hc.contMDiff.contMDiffAt.comp (t, c q)
      (hΦ.contMDiff.contMDiffAt.comp (t, c q) h1)).congr_of_eventuallyEq ?_
    filter_upwards [(hq.localInverse.open_source.preimage continuous_snd).mem_nhds
      (x := (t, c q)) hq.localInverse_mem_source] with p hp
    have h4 : c (hq.localInverse p.2) = p.2 := hq.localInverse_right_inv hp
    conv_lhs => rw [← h4]
    rw [collarMap_apply hinj]
    rfl
  · have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) :=
      isClosed_image_halfLineCoord_le hc.contMDiff.continuous R
    have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds (x := (t, w)) hw'] with p hp
    exact collarMap_of_notMem_image hinj (hΦ.fix_far p.1) hp

end StableMappingClass
