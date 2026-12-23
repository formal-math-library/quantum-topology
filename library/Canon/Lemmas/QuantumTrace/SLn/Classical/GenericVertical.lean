/-
Vertically framed knots over generic curves.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalWebs
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.ImmersedPosition

/-!
# General position of vertically framed knots

The projection of a vertically framed knot is any immersed closed curve of the interior whose
double points are told apart by the heights.  General position through immersed shadows moves it
to a generically immersed curve, and the heights follow: the knot is isotopic, through vertically
framed knots, to one over a generic curve freely homotopic to its projection.

## Main results

* `Skein.Fibred.IsFibreChart.exists_injective_deriv_fst`: the velocity of a curve of the surface
  read in the base chart of a fibre chart of the thickened surface.
* `Skein.FramedWeb.IsVerticalKnot.exists_generic_isotopic`: general position.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **Velocities in the base of a fibre chart of the thickened surface.**  At an interior point
of the domain of the base chart, the velocity of a curve read in the chart is the image of its
velocity under an injective linear map. -/
theorem IsFibreChart.exists_injective_deriv_fst
    (h : IsFibreChart (thickenedOrientation o) (Prod.fst : S × ℝ → S) e ψ) {y : S}
    (hy : y ∈ e.source) (hyi : I.IsInteriorPoint y) :
    ∃ L : E →L[ℝ] EuclideanSpace ℝ (Fin 2), Injective L ∧ ∀ (γ : ℝ → S) (s : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ s → γ s = y →
        deriv (fun t => e (γ t)) s = L (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) := by
  have hint : (y, (0 : ℝ)) ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨hyi, BoundarylessManifold.isInteriorPoint⟩
  have hr : (y, (0 : ℝ)) ∈ range ψ := h.mem_range _ hint hy
  have hincl : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ fun z : S => (z, (0 : ℝ)) :=
    contMDiff_id.prodMk contMDiff_const
  have hev : e =ᶠ[𝓝 y] fun z => Reidemeister.shadowL (fibreInv ψ (z, (0 : ℝ))) := by
    filter_upwards [(hincl.continuous.continuousAt.preimage_mem_nhds
      (h.isOpen_range.mem_nhds hr))] with z hz
    exact h.chart_proj_fibreInv hz
  have he : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact ((Reidemeister.shadowL.contDiff.contMDiff.contMDiffAt.comp y
      ((h.contMDiffAt_fibreInv hr).comp y hincl.contMDiffAt)).mdifferentiableAt (by simp))
  have hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ e.symm :=
    h.contMDiff_symm contMDiff_fst
  refine ⟨mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y, ?_, fun γ s hγ hs => ?_⟩
  · have hev' : e.symm ∘ e =ᶠ[𝓝 y] id := by
      filter_upwards [e.open_source.mem_nhds hy] with z hz using e.left_inv hz
    have h1 := mfderiv_comp y (hW.mdifferentiable (by simp) (e y)) he
    rw [hev'.mfderiv_eq, mfderiv_id] at h1
    intro v w hvw
    have hv := congr($h1 v)
    have hw := congr($h1 w)
    exact hv.trans ((congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I e.symm (e y)) hvw).trans
      hw.symm)
  · subst hs
    have h1 := mfderiv_comp s he hγ
    rw [mfderiv_eq_fderiv] at h1
    exact (fderiv_apply_one_eq_deriv (f := e ∘ γ)).symm.trans congr($h1 (1 : ℝ))

end Skein.Fibred

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}

/-- **General position of vertically framed knots.**  A vertically framed knot over a closed
curve is isotopic to a vertically framed knot over a generically immersed closed curve freely
homotopic to the first one. -/
theorem FramedWeb.IsVerticalKnot.exists_generic_isotopic [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : FramedWeb I S n}
    {α : C(AddCircle (1 : ℝ), S)} (hW : W.IsVerticalKnot α) :
    ∃ (W' : FramedWeb I S n) (α' : C(AddCircle (1 : ℝ), S)), W'.IsVerticalKnot α' ∧
      Surface.IsGenericLoop I α' ∧ α.Homotopic α' ∧ W.Isotopic W' := by
  have hcirc : ∀ {s t : ℝ}, (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) ↔
      ∃ k : ℤ, t = s + k := by
    intro s t
    rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact exists_congr fun k => by rw [zsmul_one, eq_sub_iff_add_eq', eq_comm]
  obtain ⟨hγ, hreg, hint, h, hh, hhp, hsep, hfr, hv, hst⟩ := hW.exists_heights
  set γ₀ : ℝ → S := fun t => α (t : AddCircle (1 : ℝ)) with hγ₀
  have hp := Fibred.isFibred_fst hE o
  set p : S × ℝ → S := Prod.fst
  -- the core
  set c : Fin 1 → ℝ → S × ℝ := fun _ s => (γ₀ s, h s) with hc'
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun s => (γ₀ s, h s) :=
    hγ.prodMk hh.contMDiff
  have hline : ∀ f : ℝ →L[ℝ] E, f ≠ 0 → Injective f := fun f hf v w hvw =>
    by_contra fun hne => hf (ContinuousLinearMap.ext_ring ((smul_eq_zero.1
      ((f.map_smul (v - w) 1).symm.trans (by rw [smul_eq_mul, mul_one, map_sub, hvw, sub_self]))
      ).resolve_left (sub_ne_zero.2 hne)))
  have hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s => (γ₀ s, h s)) s) := by
    intro s v w hvw
    have h1 := mfderiv_comp s (g := Prod.fst) (mdifferentiableAt_fst (x := (γ₀ s, h s)))
      (hsm.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
        (fun s => (γ₀ s, h s)) s)
    rw [mfderiv_fst, show (Prod.fst ∘ fun s => (γ₀ s, h s)) = γ₀ from rfl] at h1
    have h2 : mfderiv 𝓘(ℝ, ℝ) I γ₀ s v = mfderiv 𝓘(ℝ, ℝ) I γ₀ s w :=
      congr($h1 v).trans ((congrArg Prod.fst hvw).trans congr($h1 w).symm)
    exact hline _ (hreg s) h2
  have hint' : ∀ s, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (γ₀ s, h s) := fun s => by
    show (γ₀ s, h s) ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ)
    rw [ModelWithCorners.interior_prod]
    exact ⟨hint s, BoundarylessManifold.isInteriorPoint⟩
  have hc : Fibred.IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c :=
    ⟨fun _ => hsm, fun _ s => Prod.ext (by simp [hc', hγ₀]) (hhp s), fun _ => hinj,
      fun i j s s' e => ⟨Subsingleton.elim _ _,
        hsep s s' (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2⟩, fun _ => hint'⟩
  -- its shadow is immersed
  have himm : Fibred.HasImmersedShadows (thickenedOrientation o) p c := by
    refine Fibred.hasImmersedShadows_of_exists hc fun i s => ?_
    obtain ⟨e, ψ, he, hes⟩ := hp _ (hint' s)
    obtain ⟨L, hL, hL'⟩ := he.exists_injective_deriv_fst hes (hint s)
    refine ⟨e, ψ, he, hes, fun h0 => hreg s (ContinuousLinearMap.ext_ring (hL ?_))⟩
    exact ((hL' γ₀ s (hγ.mdifferentiableAt (by simp)) rfl).symm.trans h0).trans (map_zero L).symm
  obtain ⟨C, hC, hC0, hreg1, hCimm⟩ := Fibred.exists_isCoreFamily_hasImmersedShadows hp hc himm
  -- slowed down, so that the parameters stay in the unit interval
  set D : ℝ → Fin 1 → ℝ → S × ℝ := fun u => C (Fibred.step u) with hD'
  have hDc : ∀ u, Fibred.IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (D u) :=
    fun u => hC.2 _ (Fibred.step_mem_Icc u)
  have hDs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ => D q.1 0 q.2 :=
    (hC.comp Fibred.contDiff_step fun u _ => Fibred.step_mem_Icc u).1 0
  have hD0 : D 0 = c := by simp only [hD', Fibred.step_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 4),
    hC0]
  have hD1 : D 1 = C 1 := by simp only [hD', Fibred.step_eq_one (by norm_num : (3 : ℝ) / 4 ≤ 1)]
  set γ : ℝ → ℝ → S := fun u t => (D u 0 t).1 with hγ'
  set η : ℝ → ℝ → ℝ := fun u t => (D u 0 t).2 with hη'
  have hγs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => γ q.1 q.2 := contMDiff_fst.comp hDs
  have hηs : ContDiff ℝ ∞ fun q : ℝ × ℝ => η q.1 q.2 :=
    contMDiff_iff_contDiff.1 (contMDiff_snd.comp hDs)
  have hγp : ∀ u, Periodic (γ u) 1 := fun u t => congrArg Prod.fst ((hDc u).2.1 0 t)
  have hηp : ∀ u, Periodic (η u) 1 := fun u t => congrArg Prod.snd ((hDc u).2.1 0 t)
  have hγu : ∀ u, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ u) := fun u =>
    hγs.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hγi : ∀ u t, γ u t ∈ I.interior S := fun u t => by
    have h1 : D u 0 t ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := (hDc u).2.2.2.2 0 t
    rw [ModelWithCorners.interior_prod] at h1
    exact h1.1
  have hγreg : ∀ u t, mfderiv 𝓘(ℝ, ℝ) I (γ u) t ≠ 0 := fun u t h0 => by
    obtain ⟨e, ψ, he, hes⟩ := hp _ ((hDc u).2.2.2.2 0 t)
    obtain ⟨L, -, hL'⟩ := he.exists_injective_deriv_fst hes (hγi u t)
    refine hCimm _ (Fibred.step_mem_Icc u) e ψ he 0 t hes ?_
    refine (hL' (γ u) t ((hγu u).mdifferentiableAt (by simp)) rfl).trans ?_
    rw [h0]
    exact map_zero L
  have hsepu : ∀ u s s', γ u s = γ u s' → η u s = η u s' → ∃ k : ℤ, s' = s + k :=
    fun u s s' e1 e2 => ((hDc u).2.2.2.1 0 0 s s' (Prod.ext e1 e2)).2
  -- the generic end
  have hq : IsOpenQuotientMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  let Γ : C(AddCircle (1 : ℝ), S) :=
    ⟨(hγp 1).lift, hq.isQuotientMap.continuous_iff.2 (hγu 1).continuous⟩
  have hΓ : ∀ t : ℝ, Γ (t : AddCircle (1 : ℝ)) = γ 1 t := fun t => (hγp 1).lift_coe t
  have hΓf : (fun t : ℝ => Γ (t : AddCircle (1 : ℝ))) = γ 1 := funext hΓ
  have hW'p := isWebParam_verticalCurve (n := n) (hγu 1)
    (hηs.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (η 1)) (hγp 1) (hηp 1)
    (hγreg 1) (hγi 1) (hsepu 1)
  obtain ⟨W', hW'f, hW'v, hW's⟩ := exists_framedWeb_verticalCurve hW'p
  refine ⟨W', Γ, FramedWeb.isVerticalKnot_of_verticalCurve (fun t => (hΓ t).symm) hW'p hW'f hW'v
    hW's, ?_, ?_, Relation.EqvGen.rel _ _ (FramedWeb.deformation_of_verticalFamily hγs hηs hγp
      hηp (fun u _ => hγreg u) (fun u _ => hγi u) (fun u _ => hsepu u) ?_ hv hst hW'f hW'v hW's)⟩
  · rw [← hD1] at hreg1
    refine ⟨by rw [hΓf]; exact hγu 1, fun t h0 => ?_, ?_, ?_⟩
    · rw [Surface.loopVelocity, hΓf] at h0
      exact hγreg 1 t (ContinuousLinearMap.ext_ring h0)
    · intro a b d
      induction a using QuotientAddGroup.induction_on with | H a => ?_
      induction b using QuotientAddGroup.induction_on with | H b => ?_
      induction d using QuotientAddGroup.induction_on with | H d => ?_
      intro e1 e2
      simp only [hΓ] at e1 e2
      rcases hreg1.2.2 0 0 0 a b d (mem_univ _) e1 e2 with ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨-, hk⟩
      · exact Or.inl (hcirc.2 hk)
      · exact Or.inr (Or.inl (hcirc.2 hk))
      · exact Or.inr (Or.inr (hcirc.2 hk))
    · intro s t hst' e1
      simp only [hΓ] at e1
      obtain ⟨e, ψ, he, hes⟩ := hp _ ((hDc 1).2.2.2.2 0 s)
      obtain ⟨L, -, hL'⟩ := he.exists_injective_deriv_fst hes (hγi 1 s)
      have hli := hreg1.2.1 e ψ he 0 0 s t (mem_univ _) hes e1
        fun hk => hst' (hcirc.2 hk.2)
      rw [Surface.loopVelocity, Surface.loopVelocity, hΓf]
      refine LinearIndependent.of_comp L.toLinearMap ?_
      convert hli using 1
      funext i
      fin_cases i
      · exact (hL' (γ 1) s ((hγu 1).mdifferentiableAt (by simp)) rfl).symm
      · exact (hL' (γ 1) t ((hγu 1).mdifferentiableAt (by simp)) e1.symm).symm
  · refine ⟨⟨⟨fun q => (hγp (q.1 : ℝ)).lift q.2, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
    · refine ((IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff).2 ?_
      exact hγs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · induction x using QuotientAddGroup.induction_on with | H t => ?_
      show (D 0 0 t).1 = α (t : AddCircle (1 : ℝ))
      rw [hD0]
    · rfl
  · have e0 : γ 0 = γ₀ := funext fun t => by simp only [hγ', hD0, hc']
    have e1 : η 0 = h := funext fun t => by simp only [hη', hD0, hc']
    rw [e0, e1]
    exact hfr

end Skein
