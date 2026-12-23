/-
Cores in the zero section of an `I`-bundle over a surface.
-/
import Canon.Lemmas.Skein.Fibred.Vertical
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Manifold.IntervalBundle

/-!
# Cores in the zero section

Let `p : M → F` be a smooth `I`-bundle over a surface with zero section `s`, the total space `M`
being an oriented three-manifold.  A system of cores which lies in the zero section has regular
shadows without crossings.  Every system of cores with regular shadows without crossings can be
pushed into the zero section along the fibres, and a system of cores in the zero section can be
moved by an isotopy of the surface; in both cases the framed links on the cores span the same
submodule of the skein module.

The statements are made for a smooth map `p` with a smooth section `s`, both preserving interior
points (`Skein.Fibred.IsSectioned`): the projection and the zero section of a smooth `I`-bundle,
or the first projection of a thickened surface with its section at the height `0`.  The image of
`s` is called the zero section throughout.

## Main results

* `Manifold.IsIBundleWithZeroSection.contMDiff_proj`, `contMDiff_section`,
  `isInteriorPoint_proj`, `isInteriorPoint_section`: the projection and the zero section of a
  smooth `I`-bundle are smooth and preserve interior points.
* `Skein.Fibred.IsSectioned`: a smooth map with a smooth section, both preserving interior
  points; the lemmas below use nothing else of the `I`-bundle.
* `Skein.Fibred.IsFibreChart.contMDiff_symm`: the inverse of the base chart of a fibre chart of
  a smooth map is smooth.
* `Skein.Fibred.isRegularOver_of_zeroSection`: cores in the zero section have regular shadows
  without crossings.
* `Skein.Fibred.coreSpan_eq_coreSpan_zeroSection`: pushing simple cores into the zero section.
* `Skein.Fibred.coreSpan_eq_of_isotopy`: moving cores in the zero section by an isotopy of the
  surface.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {p : M → F} {s : F → M}

namespace Manifold.IsIBundleWithZeroSection

/-- The zero section is a section of the projection. -/
theorem proj_section (h : IsIBundleWithZeroSection I J p s) (y : F) : p (s y) = y := by
  obtain ⟨e, hb, -, -, hs⟩ := h y
  exact (hs y hb).1

/-- The projection of a smooth `I`-bundle with zero section is smooth. -/
theorem contMDiff_proj (h : IsIBundleWithZeroSection I J p s) : ContMDiff I J ∞ p := by
  intro x
  obtain ⟨e, hb, he, -, -⟩ := h (p x)
  have hx : x ∈ e.source := by rw [e.source_eq]; exact hb
  have h1 : ContMDiffAt I (J.prod (𝓡∂ 1)) ∞ e x :=
    (he x hx).contMDiffAt (e.open_source.mem_nhds hx)
  have h2 : ContMDiffAt I J ∞ (fun y => (e y).1) x := contMDiffAt_fst.comp x h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact (e.coe_fst hy).symm

/-- The zero section of a smooth `I`-bundle with zero section is smooth. -/
theorem contMDiff_section (h : IsIBundleWithZeroSection I J p s) : ContMDiff J I ∞ s := by
  intro y
  obtain ⟨e, hb, -, he, hs⟩ := h y
  have h1 := e.contMDiffOn_section_of_level (J := J) he unitInterval.half (s := s)
    fun z hz => ⟨(hs z hz).1, Subtype.ext (hs z hz).2⟩
  exact (h1 y hb).contMDiffAt (e.open_baseSet.mem_nhds hb)

/-- The projection of a smooth `I`-bundle maps interior points to interior points. -/
theorem isInteriorPoint_proj (h : IsIBundleWithZeroSection I J p s) {x : M}
    (hx : I.IsInteriorPoint x) : J.IsInteriorPoint (p x) := by
  obtain ⟨T, hb, hT, hTs, -⟩ := h (p x)
  exact ((Skein.Fibred.isInteriorPoint_iff_of_trivialization hT hTs (T.mem_source.2 hb)).1 hx).1

/-- The zero section of a smooth `I`-bundle maps interior points to interior points. -/
theorem isInteriorPoint_section (h : IsIBundleWithZeroSection I J p s) {y : F}
    (hy : J.IsInteriorPoint y) : I.IsInteriorPoint (s y) := by
  obtain ⟨T, hb, hT, hTs, hs⟩ := h y
  have hsrc : s y ∈ T.source := T.mem_source.2 (by rw [h.proj_section y]; exact hb)
  refine (Skein.Fibred.isInteriorPoint_iff_of_trivialization hT hTs hsrc).2 ⟨?_, ?_⟩
  · rw [h.proj_section y]
    exact hy
  · rw [(hs y hb).2]
    constructor <;> norm_num

end Manifold.IsIBundleWithZeroSection

namespace Skein.Fibred

/-- The pair `(p, s)` is a **smooth map with a smooth section**: `p : M → F` and `s : F → M` are
smooth, `s` is a section of `p`, and both carry interior points to interior points.  The
projection and the zero section of a smooth `I`-bundle form such a pair, and so do the first
projection of a thickened surface `F × ℝ` and its section at the height `0`. -/
structure IsSectioned (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (p : M → F)
    (s : F → M) : Prop where
  /-- The section is a section of the projection. -/
  proj_section : ∀ y, p (s y) = y
  /-- The projection is smooth. -/
  contMDiff_proj : ContMDiff I J ∞ p
  /-- The section is smooth. -/
  contMDiff_section : ContMDiff J I ∞ s
  /-- The projection maps interior points to interior points. -/
  isInteriorPoint_proj : ∀ {x : M}, I.IsInteriorPoint x → J.IsInteriorPoint (p x)
  /-- The section maps interior points to interior points. -/
  isInteriorPoint_section : ∀ {y : F}, J.IsInteriorPoint y → I.IsInteriorPoint (s y)

/-- The projection and the zero section of a smooth `I`-bundle form a smooth map with a smooth
section. -/
theorem _root_.Manifold.IsIBundleWithZeroSection.isSectioned
    (h : Manifold.IsIBundleWithZeroSection I J p s) : IsSectioned I J p s :=
  ⟨h.proj_section, h.contMDiff_proj, h.contMDiff_section, fun hx => h.isInteriorPoint_proj hx,
    fun hy => h.isInteriorPoint_section hy⟩

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-! ### The base chart of a fibre chart of a smooth map -/

/-- The inverse of the base chart of a fibre chart of a smooth map is smooth. -/
theorem IsFibreChart.contMDiff_symm (h : IsFibreChart o p e ψ) (hp : ContMDiff I J ∞ p) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm := by
  have h1 : (e.symm : EuclideanSpace ℝ (Fin 2) → F) =
      fun v => p (ψ (planeLift v + heightLift 0)) := by
    funext v
    rw [h.proj, shadow_planeLift_add_heightLift]
  rw [h1]
  have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => planeLift v + heightLift 0 :=
    planeLift.contDiff.add contDiff_const
  exact hp.comp (h.contMDiff.comp h2.contMDiff)

/-- The domain of the base chart of a fibre chart of a smooth map with a smooth section, both
preserving interior points, consists of interior points of
the surface. -/
theorem IsFibreChart.isInteriorPoint_of_mem_source (h : IsFibreChart o p e ψ)
    (hps : IsSectioned I J p s) {y : F} (hy : y ∈ e.source) :
    J.IsInteriorPoint y := by
  have h1 : p (ψ (planeLift (e y) + heightLift 0)) = y := by
    rw [h.proj, shadow_planeLift_add_heightLift, e.left_inv hy]
  rw [← h1]
  exact hps.isInteriorPoint_proj (h.isInteriorPoint _)

/-! ### Cores in the zero section -/

/-- **Cores in the zero section are simple.**  A system of cores which lies in the zero section
of a smooth map with a smooth section has regular shadows without crossings: the projection maps
the zero section diffeomorphically onto the surface. -/
theorem isRegularOver_of_zeroSection (hps : IsSectioned I J p s)
    (o : Manifold.Orientation I M) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hcs : ∀ i t, c i t = s (p (c i t))) :
    IsRegularOver o p c Set.univ ∧ crossingSet p c = ∅ := by
  have hinj : ∀ i j t t', p (c i t) = p (c j t') → i = j ∧ ∃ k : ℤ, t' = t + k := by
    intro i j t t' h
    refine hc.2.2.2.1 i j t t' ?_
    rw [hcs i t, hcs j t', h]
  refine ⟨⟨fun e ψ h i t _ hsrc h0 => ?_,
    fun e ψ h i j t t' _ _ hij hne => absurd (hinj i j t t' hij) hne,
    fun i j k t t' t'' _ hij _ => Or.inl (hinj i j t t' hij)⟩, ?_⟩
  · -- the velocity of the shadow does not vanish
    have hr : c i t ∈ range ψ := h.mem_range (c i t) (hc.2.2.2.2 i t) hsrc
    obtain ⟨hΓ, -⟩ := h.deriv_chart_shadow (hc.1 i).contMDiffAt hr
    have hpc : Continuous fun t => p (c i t) := (hps.contMDiff_proj.comp (hc.1 i)).continuous
    have hev : ∀ᶠ t' in 𝓝 t, p (c i t') ∈ e.source :=
      hpc.continuousAt.eventually (e.open_source.mem_nhds hsrc)
    have hevr : ∀ᶠ t' in 𝓝 t, c i t' ∈ range ψ := by
      filter_upwards [hev] with t' ht'
      exact h.mem_range (c i t') (hc.2.2.2.2 i t') ht'
    have hγeq : (fun t => e (p (c i t))) =ᶠ[𝓝 t]
        fun t => Reidemeister.shadowL (fibreInv ψ (c i t)) := by
      filter_upwards [hevr] with t' ht'
      exact h.chart_proj_fibreInv ht'
    have hγd : DifferentiableAt ℝ (fun t => e (p (c i t))) t := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hγeq
      exact Reidemeister.shadowL.differentiableAt.comp t (hΓ.differentiableAt (by simp))
    have hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ fun v => s (e.symm v) :=
      hps.contMDiff_section.comp (h.contMDiff_symm hps.contMDiff_proj)
    have hceq : c i =ᶠ[𝓝 t] (fun v => s (e.symm v)) ∘ fun t => e (p (c i t)) := by
      filter_upwards [hev] with t' ht'
      show c i t' = s (e.symm (e (p (c i t'))))
      rw [e.left_inv ht', ← hcs i t']
    have hcomp : mfderiv 𝓘(ℝ, ℝ) I ((fun v => s (e.symm v)) ∘ fun t => e (p (c i t))) t =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun v => s (e.symm v))
          (e (p (c i t)))).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => e (p (c i t))) t) :=
      mfderiv_comp t (hW.mdifferentiable (by simp) _) hγd.mdifferentiableAt
    have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => e (p (c i t))) t
        (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [mfderiv_eq_fderiv]
      exact h0
    have h5 : mfderiv 𝓘(ℝ, ℝ) I (c i) t (1 : ℝ) = 0 := by
      rw [hceq.mfderiv_eq, hcomp]
      exact (congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun v => s (e.symm v))
        (e (p (c i t)))) h4).trans (map_zero _)
    have h6 : (1 : ℝ) = 0 := hc.2.2.1 i t (h5.trans (map_zero _).symm)
    exact one_ne_zero h6
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨i, j, t, t', h1, h2, hne⟩
    exact hne (hinj i j t t' (h1.trans h2.symm))

/-- **Pushing simple cores into the zero section.**  Let `p : M → F` be a fibred smooth
map with a smooth section `s`, the zero section, and let `c` be a core system whose shadows are
regular and have no crossings.  Then the curves `s ∘ p ∘ c i` form a core system, and the framed
links on it span the same submodule of the skein module as the framed links with cores `c`. -/
theorem coreSpan_eq_coreSpan_zeroSection [T2Space M]
    (hps : IsSectioned I J p s) (hp : IsFibred o p) (R : Type*)
    [CommRing R] (A : Rˣ) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) (h0 : crossingSet p c = ∅) :
    IsCoreSystem I (fun i t => s (p (c i t))) ∧
      coreSpan o R A c = coreSpan o R A fun i t => s (p (c i t)) := by
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => s (p (c i t)) := fun i =>
    hps.contMDiff_section.comp (hps.contMDiff_proj.comp (hc.1 i))
  have hper : ∀ i t, s (p (c i (t + 1))) = s (p (c i t)) := fun i t => by rw [hc.2.1 i t]
  have hint : ∀ i t, I.IsInteriorPoint (s (p (c i t))) := fun i t =>
    hps.isInteriorPoint_section (hps.isInteriorPoint_proj (hc.2.2.2.2 i t))
  have hproj : ∀ i t, p (s (p (c i t))) = p (c i t) := fun i t => hps.proj_section _
  exact ⟨isCoreSystem_of_proj_eq hp hreg h0 hsm hper hint hproj,
    coreSpan_eq_of_proj_eq hp R A hc hreg h0 hsm hper hint hproj⟩

/-! ### Isotopies of the surface -/

/-- **Moving cores in the zero section by an isotopy of the surface.**  Let `c` be a core system
in the zero section of a smooth map `p : M → F` with a smooth section `s`, and let an isotopy
of the surface be given: a diffeomorphism `Φ` of `ℝ × F` which preserves the first coordinate,
the time, and is the identity at the time `0`.  Then the curves `s ∘ Φ₁ ∘ p ∘ c i`, where
`Φ₁ y = (Φ (1, y)).2` is the map of the isotopy at the time `1`, form a core system, and the
framed links on it span the same submodule of the skein module as the framed links with
cores `c`. -/
theorem coreSpan_eq_of_isotopy [T2Space M] (hps : IsSectioned I J p s)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hcs : ∀ i t, c i t = s (p (c i t)))
    (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod J, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × F)) (hΦ1 : ∀ x, (Φ x).1 = x.1)
    (hΦ0 : ∀ y, Φ (0, y) = (0, y)) :
    IsCoreSystem I (fun i t => s (Φ (1, p (c i t))).2) ∧
      coreSpan o R A c = coreSpan o R A fun i t => s (Φ (1, p (c i t))).2 := by
  have hpsm := hps.contMDiff_proj
  have hssm := hps.contMDiff_section
  -- the map of the surface at the time `u` is inverted by the inverse isotopy
  have hsymm : ∀ u y, (Φ.symm (u, (Φ (u, y)).2)).2 = y := by
    intro u y
    have h1 : (u, (Φ (u, y)).2) = Φ (u, y) := Prod.ext (hΦ1 (u, y)).symm rfl
    rw [h1, Φ.symm_apply_apply]
  -- the family of cores
  have hback : ∀ u i t, s (Φ.symm (u, p (s (Φ (u, p (c i t))).2))).2 = c i t := by
    intro u i t
    rw [hps.proj_section, hsymm u, ← hcs i t]
  have hBsm : ∀ u : ℝ, ContMDiff I I ∞ fun x => s (Φ.symm (u, p x)).2 := by
    intro u
    have h1 : ContMDiff I (𝓘(ℝ, ℝ).prod J) ∞ fun x => ((u, p x) : ℝ × F) :=
      contMDiff_const.prodMk hpsm
    exact hssm.comp (contMDiff_snd.comp (Φ.symm.contMDiff.comp h1))
  have hcore : ∀ u : ℝ, IsCoreSystem I fun i t => s (Φ (u, p (c i t))).2 := by
    intro u
    have hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => s (Φ (u, p (c i t))).2 := by
      intro i
      have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ∞ fun t => ((u, p (c i t)) : ℝ × F) :=
        contMDiff_const.prodMk (hpsm.comp (hc.1 i))
      exact hssm.comp (contMDiff_snd.comp (Φ.contMDiff.comp h1))
    refine ⟨hCsm, fun i t => ?_, fun i t => ?_, fun i j t t' h => ?_, fun i t => ?_⟩
    · show s (Φ (u, p (c i (t + 1)))).2 = s (Φ (u, p (c i t))).2
      rw [hc.2.1 i t]
    · have h1 : c i = (fun x => s (Φ.symm (u, p x)).2) ∘ fun t => s (Φ (u, p (c i t))).2 := by
        funext t
        exact (hback u i t).symm
      have h2 : mfderiv 𝓘(ℝ, ℝ) I
          ((fun x => s (Φ.symm (u, p x)).2) ∘ fun t => s (Φ (u, p (c i t))).2) t =
          (mfderiv I I (fun x => s (Φ.symm (u, p x)).2) (s (Φ (u, p (c i t))).2)).comp
            (mfderiv 𝓘(ℝ, ℝ) I (fun t => s (Φ (u, p (c i t))).2) t) :=
        mfderiv_comp t ((hBsm u).mdifferentiable (by simp) _)
          ((hCsm i).mdifferentiable (by simp) t)
      have h3 := hc.2.2.1 i t
      rw [h1, h2] at h3
      exact Function.Injective.of_comp h3
    · refine hc.2.2.2.1 i j t t' ?_
      rw [← hback u i t, ← hback u j t']
      exact congrArg (fun x => s (Φ.symm (u, p x)).2) h
    · refine hps.isInteriorPoint_section ?_
      have h1 : J.IsInteriorPoint (p (c i t)) := hps.isInteriorPoint_proj (hc.2.2.2.2 i t)
      have h2 : ((u, p (c i t)) : ℝ × F) ∈ (𝓘(ℝ, ℝ).prod J).interior (ℝ × F) := by
        rw [ModelWithCorners.interior_prod]
        exact ⟨BoundarylessManifold.isInteriorPoint, h1⟩
      have h3 : Φ (u, p (c i t)) ∈ (𝓘(ℝ, ℝ).prod J).interior (ℝ × F) := by
        rw [← Φ.preimage_interior (by simp)] at h2
        exact h2
      rw [ModelWithCorners.interior_prod] at h3
      exact h3.2
  have hfam : IsCoreFamily I fun u i t => s (Φ (u, p (c i t))).2 := by
    refine ⟨fun i => ?_, fun u _ => hcore u⟩
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod J) ∞
        fun q : ℝ × ℝ => ((q.1, p (c i q.2)) : ℝ × F) :=
      contDiff_fst.contMDiff.prodMk ((hpsm.comp (hc.1 i)).comp contDiff_snd.contMDiff)
    exact hssm.comp (contMDiff_snd.comp (Φ.contMDiff.comp h1))
  have h0 : (fun i t => s (Φ (0, p (c i t))).2) = c := by
    funext i t
    rw [hΦ0, ← hcs i t]
  have hspan := coreSpan_eq_of_isCoreFamily o R A hfam
  rw [h0] at hspan
  exact ⟨hcore 1, hspan⟩

end Skein.Fibred
