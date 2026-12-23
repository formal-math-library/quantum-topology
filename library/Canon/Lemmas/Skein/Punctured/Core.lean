/-
Cores and vertical bands over lifted curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Cover
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.Vertical
import Canon.Lemmas.Skein.Fibred.ZeroSection

/-!
# Cores and vertical bands over lifted curves of the once-punctured torus

A system of lifted curves `γ` of the plane (`Skein.Punctured.IsPMulti`) covers a system of
disjoint smooth simple closed curves of the once-punctured torus.  This file places these curves
in the thickened punctured torus, at any smooth periodic heights, and shows that the framed
links with these cores span the line of the class of the system in the skein algebra.

## Main results

* `Skein.Fibred.isRegularOver_of_injective_mfderiv`: a core system whose shadows under a smooth
  map are immersed curves, disjoint and injective up to the period, has regular shadows without
  crossings.
* `Skein.Punctured.isCoreSystem_liftCore`: the curves over a system of lifted curves form a core
  system of the thickened punctured torus.
* `Skein.Punctured.exists_framedLink_pSet`: the vertical band over a system of lifted curves is
  a framed link.
* `Skein.Punctured.coreSpan_liftCore`: the framed links with cores over a system of lifted
  curves span the line of the class of the system.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {p : M → F}

/-- **Cores over embedded curves are simple.**  Let `p : M → F` be a smooth map to a surface and
let `c` be a core system whose shadows `p ∘ c i` are immersed curves of `F` which meet only on
the same curve at parameters differing by an integer.  Then the shadows of `c` are regular and
have no crossings. -/
theorem isRegularOver_of_injective_mfderiv (hp : ContMDiff I J ∞ p)
    (o : Manifold.Orientation I M) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (himm : ∀ i t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) J (fun t => p (c i t)) t))
    (hinj : ∀ i j t t', p (c i t) = p (c j t') → i = j ∧ ∃ k : ℤ, t' = t + k) :
    IsRegularOver o p c Set.univ ∧ crossingSet p c = ∅ := by
  refine ⟨⟨fun e ψ h i t _ hsrc h0 => ?_,
    fun e ψ h i j t t' _ _ hij hne => absurd (hinj i j t t' hij) hne,
    fun i j k t t' t'' _ hij _ => Or.inl (hinj i j t t' hij)⟩, ?_⟩
  · -- the velocity of the shadow does not vanish
    have hr : c i t ∈ Set.range ψ := h.mem_range (c i t) (hc.2.2.2.2 i t) hsrc
    obtain ⟨hΓ, -⟩ := h.deriv_chart_shadow (hc.1 i).contMDiffAt hr
    have hpc : Continuous fun t => p (c i t) := (hp.comp (hc.1 i)).continuous
    have hev : ∀ᶠ t' in 𝓝 t, p (c i t') ∈ e.source :=
      hpc.continuousAt.eventually (e.open_source.mem_nhds hsrc)
    have hevr : ∀ᶠ t' in 𝓝 t, c i t' ∈ Set.range ψ := by
      filter_upwards [hev] with t' ht'
      exact h.mem_range (c i t') (hc.2.2.2.2 i t') ht'
    have hγeq : (fun t => e (p (c i t))) =ᶠ[𝓝 t]
        fun t => Reidemeister.shadowL (fibreInv ψ (c i t)) := by
      filter_upwards [hevr] with t' ht'
      exact h.chart_proj_fibreInv ht'
    have hγd : DifferentiableAt ℝ (fun t => e (p (c i t))) t := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hγeq
      exact Reidemeister.shadowL.differentiableAt.comp t (hΓ.differentiableAt (by simp))
    have hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm := h.contMDiff_symm hp
    have hceq : (fun t => p (c i t)) =ᶠ[𝓝 t] e.symm ∘ fun t => e (p (c i t)) := by
      filter_upwards [hev] with t' ht'
      exact (e.left_inv ht').symm
    have hcomp : mfderiv 𝓘(ℝ, ℝ) J (e.symm ∘ fun t => e (p (c i t))) t =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e (p (c i t)))).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => e (p (c i t))) t) :=
      mfderiv_comp t (hW.mdifferentiable (by simp) _) hγd.mdifferentiableAt
    have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => e (p (c i t))) t
        (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [mfderiv_eq_fderiv]
      exact h0
    have h5 : mfderiv 𝓘(ℝ, ℝ) J (fun t => p (c i t)) t (1 : ℝ) = 0 := by
      rw [hceq.mfderiv_eq, hcomp]
      exact (congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm
        (e (p (c i t)))) h4).trans (map_zero _)
    have h6 : (1 : ℝ) = 0 := himm i t (h5.trans (map_zero _).symm)
    exact one_ne_zero h6
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨i, j, t, t', h1, h2, hne⟩
    exact hne (hinj i j t t' (h1.trans h2.symm))

end Skein.Fibred

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The curve of the punctured torus covered by a lifted curve is smooth. -/
theorem IsPLoop.contMDiff_proj {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun s => proj (c s) :=
  contMDiff_proj_comp hc.1.contMDiff hc.2.2.2.1

/-- The curve of the punctured torus covered by a lifted curve has period `1`. -/
theorem IsPLoop.proj_add_one {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (s : ℝ) :
    proj (c (s + 1)) = proj (c s) := by
  rw [proj_eq_proj_iff (hc.2.2.2.1 _) (hc.2.2.2.1 _), hc.2.1 s, add_sub_cancel_left]
  exact ⟨w, rfl⟩

/-- The curve of the punctured torus covered by a lifted curve is immersed. -/
theorem IsPLoop.injective_mfderiv_proj {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (s : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (c s)) s) :=
  (injective_mfderiv_proj_comp_iff hc.1 hc.2.2.2.1 s).2 (hc.2.2.1 s)

/-- Two points of the curves covered by a system of lifted curves coincide only on the same
curve, at parameters differing by an integer. -/
theorem IsPMulti.proj_eq_imp {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ) {i j : Fin n}
    {s s' : ℝ} (h : proj (γ i s) = proj (γ j s')) : i = j ∧ ∃ k : ℤ, s' = s + k := by
  obtain ⟨w, hw⟩ := hγ.1 i
  obtain ⟨w', hw'⟩ := hγ.1 j
  have hl : γ i s - γ j s' ∈ lattice := (proj_eq_proj_iff (hw.2.2.2.1 s) (hw'.2.2.2.1 s')).1 h
  have hij : i = j := hγ.2 i j s s' hl
  subst hij
  exact ⟨rfl, hw.2.2.2.2 s s' hl⟩

/-- The vertical bands of heights between `-1` and `1` over the curves covered by a system of
lifted curves form a family of bands of the thickened punctured torus. -/
theorem isBandFamily_verticalBand_proj {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun i => verticalBand (fun s => proj (γ i s)) (fun _ => (0 : ℝ)) 1 := by
  choose w hw using hγ.1
  refine isBandFamily_verticalBand_const (m := fun _ => (0 : ℝ)) (r := fun _ => (1 : ℝ))
    (fun _ => one_pos) (fun i => (hw i).contMDiff_proj) (fun i s => (hw i).proj_add_one s)
    (fun i t h0 => ?_) (fun i t t' h => (hγ.proj_eq_imp h).2)
    (fun i j hij ⟨t, t', h⟩ => absurd (hγ.proj_eq_imp h).1 hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  have h1 := (hw i).injective_mfderiv_proj t
  rw [h0] at h1
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (h1 rfl)

/-- The vertical bands of heights between `-1` and `1` over the curves covered by a system of
lifted curves sweep out the set over these curves at the heights between `-1` and `1`. -/
theorem bandSet_verticalBand_proj {n : ℕ} (γ : Fin n → ℝ → ℝ × ℝ) :
    bandSet (fun i => verticalBand (fun s => proj (γ i s)) (fun _ => (0 : ℝ)) 1) =
      pSet γ ×ˢ Icc (-1 : ℝ) 1 := by
  rw [bandSet_verticalBand_const_const (fun i s => proj (γ i s)) 0 one_pos, zero_sub, zero_add]
  rfl

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The curves over a system of lifted curves, at smooth periodic heights, form a core system of
the thickened punctured torus. -/
theorem isCoreSystem_liftCore {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ)
    {z : Fin n → ℝ → ℝ} (hz : ∀ i, ContDiff ℝ ∞ (z i)) (hzp : ∀ i s, z i (s + 1) = z i s) :
    Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun i => liftCore (γ i) (z i) := by
  choose w hw using hγ.1
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (liftCore (γ i) (z i)) := fun i => (hw i).contMDiff_proj.prodMk (hz i).contMDiff
  refine ⟨hsm, fun i s => ?_, fun i s => ?_, fun i j s s' h => hγ.proj_eq_imp (congrArg Prod.fst h),
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  · show (proj (γ i (s + 1)), z i (s + 1)) = (proj (γ i s), z i s)
    rw [(hw i).proj_add_one s, hzp i s]
  · have h1 := (hw i).injective_mfderiv_proj s
    have h2 : (fun s => proj (γ i s)) = Prod.fst ∘ liftCore (γ i) (z i) := rfl
    rw [h2, mfderiv_comp s mdifferentiableAt_fst ((hsm i).mdifferentiable (by simp) s)] at h1
    exact Function.Injective.of_comp h1

/-- The vertical band over a system of lifted curves is a framed link. -/
theorem exists_framedLink_pSet {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ) :
    ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ),
      (L : Set (Surface.puncturedTorus × ℝ)) = pSet γ ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨⟨_, n, _, isBandFamily_verticalBand_proj hγ, (bandSet_verticalBand_proj γ).symm⟩, rfl⟩

/-- The framed links whose cores lie over a system of lifted curves, at any smooth periodic
heights, span the line of the class of the system. -/
theorem coreSpan_liftCore {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ)
    {z : Fin n → ℝ → ℝ} (hz : ∀ i, ContDiff ℝ ∞ (z i)) (hzp : ∀ i s, z i (s + 1) = z i s) :
    Fibred.coreSpan (thickenedOrientation o') R A (fun i => liftCore (γ i) (z i)) =
      Submodule.span R {pClass o' R A γ} := by
  choose w hw using hγ.1
  have hc := isCoreSystem_liftCore hγ hz hzp
  have hE2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp
  have hE3 : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by
    simp
  obtain ⟨hreg, h0⟩ := Fibred.isRegularOver_of_injective_mfderiv
    (p := (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)) contMDiff_fst
    (thickenedOrientation o') hc (fun i t => (hw i).injective_mfderiv_proj t)
    (fun i j t t' h => hγ.proj_eq_imp h)
  obtain ⟨-, hspan⟩ := Fibred.coreSpan_eq_coreSpan_level (Fibred.isFibred_fst hE2 o') R A hc
    hreg h0
  rw [hspan]
  have hb := isBandFamily_verticalBand_proj hγ
  have hset := bandSet_verticalBand_proj γ
  have hL : (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (pSet γ ×ˢ Icc (-1 : ℝ) 1) :
      Set (Surface.puncturedTorus × ℝ)) =
      bandSet (fun i => verticalBand (fun s => proj (γ i s)) (fun _ => (0 : ℝ)) 1) := by
    rw [FramedLink.ofSet, dif_pos ⟨n, _, hb, hset.symm⟩]
    exact hset.symm
  rw [pClass_eq_mk_ofSet]
  exact Fibred.coreSpan_eq_span_singleton (thickenedOrientation o') hE3 R A hb
    (fun i s => by simp [liftCore]) hL

end Skein.Punctured
