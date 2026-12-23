/-
The scalars of a holomorphic change of framed families are holomorphic.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.StableMappingClass.Recon.Framed.Fields

/-!
# Scalars between holomorphic framings

When isomorphisms carry the vectors of one holomorphic framing to multiples of those of another
and are the restrictions of a holomorphic map of the total spaces, the multiples are derivatives
of that map along the fibres at the marks, in charts in which the framings are constant; so they
are holomorphic in the parameter.

## Main results

* `StableMappingClass.Recon.differentiableOn_transitionScalar`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d d' : ℕ} {B : BallFamilyData g n d} {B' : BallFamilyData g n d'}

/-- The differential of a map of fibres read in fibred charts. -/
theorem IsFramedIso.scalar_eq {v : Framing B} {v' : Framing B'} {q t : Fin n → ℂˣ}
    {b : BallBase d} {b' : BallBase d'} {L : B.total → B'.total}
    {e : RiemannSurface.Biholomorph (B.curve b).carrier (B'.curve b').carrier}
    (he : IsFramedIso ((v.scale q).framedCurve b) ((v'.scale t).framedCurve b') e)
    (hL : ∀ z, B'.incl b' (e.toEquiv z) = L (B.incl b z))
    {Φ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))} (hΦ : IsFibredChartAt B Φ)
    {Φ' : OpenPartialHomeomorph B'.total (ℂ × (Fin d' → ℂ))} (hΦ' : IsFibredChartAt B' Φ')
    (j : Fin n) (hs : B.incl b ((B.curve b).mark j) ∈ Φ.source)
    (hs' : B'.incl b' ((B'.curve b').mark j) ∈ Φ'.source)
    (h1 : mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b) ((B.curve b).mark j)
      (v.vector b j) = ((1 : ℂ), (0 : Fin d → ℂ)))
    (h1' : mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d' → ℂ)) (Φ' ∘ B'.incl b') ((B'.curve b').mark j)
      (v'.vector b' j) = ((1 : ℂ), (0 : Fin d' → ℂ)))
    (hG : DifferentiableAt ℂ (Φ' ∘ L ∘ Φ.symm) (Φ (B.incl b ((B.curve b).mark j)))) :
    (t j : ℂ) = q j * (fderiv ℂ (Φ' ∘ L ∘ Φ.symm) (Φ (B.incl b ((B.curve b).mark j)))
      ((1 : ℂ), (0 : Fin d → ℂ))).1 := by
  set m := (B.curve b).mark j
  have hm : e.toEquiv m = (B'.curve b').mark j := (he.1.2 j).symm
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b) m :=
    ((hΦ.mdifferentiableOn _ hs).mdifferentiableAt (Φ.open_source.mem_nhds hs)).comp m
      ((B.isFibre_incl b).1 m)
  have hd' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d' → ℂ)) (Φ' ∘ B'.incl b')
      ((B'.curve b').mark j) :=
    ((hΦ'.mdifferentiableOn _ hs').mdifferentiableAt (Φ'.open_source.mem_nhds hs')).comp _
      ((B'.isFibre_incl b').1 _)
  have hev : (Φ' ∘ B'.incl b') ∘ e.toEquiv =ᶠ[𝓝 m] (Φ' ∘ L ∘ Φ.symm) ∘ (Φ ∘ B.incl b) :=
    ((B.isFibre_incl b).1.continuous.continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hs) |> eventuallyEq_of_mem) fun z hz => by
      simp only [comp_apply, Φ.left_inv hz, hL]
  let D : ℂ →L[ℂ] ℂ × (Fin d → ℂ) := mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b) m
  let D' : ℂ →L[ℂ] ℂ × (Fin d' → ℂ) :=
    mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d' → ℂ)) (Φ' ∘ B'.incl b') ((B'.curve b').mark j)
  have hu : curveDeriv e.toEquiv m ((q j : ℂ) * v.vector b j) = (t j : ℂ) * v'.vector b' j :=
    he.2 j
  have h2 : D' ((t j : ℂ) * v'.vector b' j) = (t j : ℂ) • ((1 : ℂ), (0 : Fin d' → ℂ)) :=
    (D'.map_smul (t j : ℂ) (v'.vector b' j)).trans (congrArg _ h1')
  have h3 : D ((q j : ℂ) * v.vector b j) = (q j : ℂ) • ((1 : ℂ), (0 : Fin d → ℂ)) :=
    (D.map_smul (q j : ℂ) (v.vector b j)).trans (congrArg _ h1)
  have key : D' (curveDeriv e.toEquiv m ((q j : ℂ) * v.vector b j)) =
      fderiv ℂ (Φ' ∘ L ∘ Φ.symm) (Φ (B.incl b m)) (D ((q j : ℂ) * v.vector b j)) := by
    refine ((mfderiv_comp_apply_of_eq m hd' (e.mdifferentiable_toFun m) hm _).symm.trans
      (DFunLike.congr_fun hev.mfderiv_eq _)).trans ?_
    refine (mfderiv_comp_apply m (f := Φ ∘ B.incl b) (g := Φ' ∘ L ∘ Φ.symm)
      hG.mdifferentiableAt hd _).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hu, h2, h3, map_smul] at key
  simpa using congrArg Prod.fst key

/-- **The scalars are holomorphic.** -/
theorem differentiableOn_transitionScalar {v : Framing B} {v' : Framing B'}
    (hv : v.IsHolomorphic) (hv' : v'.IsHolomorphic) {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {q : Fin n → ℂˣ} {φ : (Fin d → ℂ) → Fin d' → ℂ} (hφ : ContinuousOn φ U)
    {t : (Fin d → ℂ) → Fin n → ℂˣ} {L : B.total → B'.total}
    (hL : ∀ y, B.proj y ∈ U →
      MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) L y)
    (h : ∀ b : BallBase d, (b : Fin d → ℂ) ∈ U → ∃ hb : φ b ∈ ball (0 : Fin d' → ℂ) 1,
      ∃ e, IsFramedIso ((v.scale q).framedCurve b) ((v'.scale (t b)).framedCurve ⟨φ b, hb⟩) e ∧
        ∀ z, B'.incl ⟨φ b, hb⟩ (e.toEquiv z) = L (B.incl b z)) :
    DifferentiableOn ℂ (fun b j => (t b j : ℂ)) (U ∩ ball 0 1) := by
  refine differentiableOn_pi.2 fun j a ha => ?_
  set b₀ : BallBase d := ⟨a, ha.2⟩
  obtain ⟨hb₀, e₀, he₀, hL₀⟩ := h b₀ ha.1
  obtain ⟨Φ, hΦ, hs, hev⟩ := hv j b₀
  obtain ⟨Φ', hΦ', hs', hev'⟩ := hv' j ⟨φ a, hb₀⟩
  set O : Set (ℂ × (Fin d → ℂ)) := (Φ.target ∩ Φ.symm ⁻¹' (B.proj ⁻¹' U)) ∩
    (L ∘ Φ.symm) ⁻¹' Φ'.source
  have hdiff : ∀ p ∈ Φ.target ∩ Φ.symm ⁻¹' (B.proj ⁻¹' U),
      MDifferentiableAt 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d' + 1) → ℂ) (L ∘ Φ.symm) p :=
    fun p hp => (hL _ hp.2).comp p
      ((hΦ.mdifferentiableOn_symm _ hp.1).mdifferentiableAt (Φ.open_target.mem_nhds hp.1))
  have hO : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage (fun p hp => ?_)
      (Φ.isOpen_inter_preimage_symm (hU.preimage B.continuous_proj)) Φ'.open_source
    exact (hdiff p hp).continuousAt.continuousWithinAt
  have hG : DifferentiableOn ℂ (Φ' ∘ L ∘ Φ.symm) O := fun p hp =>
    (mdifferentiableAt_iff_differentiableAt.1 (((hΦ'.mdifferentiableOn _ hp.2).mdifferentiableAt
      (Φ'.open_source.mem_nhds hp.2)).comp p (hdiff p hp.1))).differentiableWithinAt
  set p : (Fin d → ℂ) → ℂ × (Fin d → ℂ) := fun b => Φ (B.sect j b)
  have hsect : ∀ b : BallBase d, B.sect j b = B.incl b ((B.curve b).mark j) := fun b =>
    ((B.isFibre_incl b).2.2.2.2 j).symm
  have hsa : B.sect j a ∈ Φ.source := by rw [hsect b₀]; exact hs
  have hsd : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.sect j) a :=
    ((B.isSection_sect j).1 a ha.2).mdifferentiableAt (isOpen_ball.mem_nhds ha.2)
  have hpd : DifferentiableAt ℂ p a := mdifferentiableAt_iff_differentiableAt.1
    (((hΦ.mdifferentiableOn _ hsa).mdifferentiableAt (Φ.open_source.mem_nhds hsa)).comp a hsd)
  have hmark : ∀ (b : BallBase d) (hb : φ b ∈ ball (0 : Fin d' → ℂ) 1)
      (e : RiemannSurface.Biholomorph (B.curve b).carrier (B'.curve ⟨φ b, hb⟩).carrier),
      IsFramedIso ((v.scale q).framedCurve b) ((v'.scale (t b)).framedCurve ⟨φ b, hb⟩) e →
      (∀ z, B'.incl ⟨φ b, hb⟩ (e.toEquiv z) = L (B.incl b z)) →
      L (B.sect j b) = B'.sect j (φ b) := fun b hb e he hLe => by
    rw [hsect b, ← hLe]
    exact (congrArg (B'.incl ⟨φ b, hb⟩) (he.1.2 j).symm).trans ((B'.isFibre_incl _).2.2.2.2 j)
  have hpO : p a ∈ O := by
    refine ⟨⟨Φ.map_source hsa, ?_⟩, ?_⟩
    · simp only [p, mem_preimage, Φ.left_inv hsa]
      rw [(B.isSection_sect j).2 a ha.2]
      exact ha.1
    · simp only [p, mem_preimage, comp_apply, Φ.left_inv hsa]
      rw [hmark b₀ hb₀ e₀ he₀ hL₀, ← (B'.isFibre_incl ⟨φ a, hb₀⟩).2.2.2.2 j]
      exact hs'
  have hD : DifferentiableAt ℂ
      (fun b => (q j : ℂ) * (fderiv ℂ (Φ' ∘ L ∘ Φ.symm) (p b) ((1 : ℂ), (0 : Fin d → ℂ))).1) a :=
    (((((differentiableOn_fderiv hO hG) _ hpO).differentiableAt (hO.mem_nhds hpO)).comp a
      hpd).clm_apply (differentiableAt_const _)).fst.const_mul _
  refine (hD.congr_of_eventuallyEq ?_).differentiableWithinAt
  rw [nhds_subtype, eventually_comap] at hev hev'
  have hval : ((⟨φ a, hb₀⟩ : BallBase d') : Fin d' → ℂ) = φ a := rfl
  rw [hval] at hev'
  filter_upwards [hev, ((hφ.continuousAt (hU.mem_nhds ha.1)).eventually hev'),
    hU.eventually_mem ha.1, isOpen_ball.eventually_mem ha.2,
    hsd.continuousAt.eventually_mem (Φ.open_source.mem_nhds hsa),
    hpd.continuousAt.eventually_mem (hO.mem_nhds hpO)] with b hb1 hb1' hbU hbb hbs hbO
  obtain ⟨hb', e, he, hLe⟩ := h ⟨b, hbb⟩ hbU
  have hs₂ : B'.incl ⟨φ b, hb'⟩ ((B'.curve ⟨φ b, hb'⟩).mark j) ∈ Φ'.source := by
    rw [(B'.isFibre_incl _).2.2.2.2 j, ← hmark ⟨b, hbb⟩ hb' e he hLe]
    have h2 := hbO.2
    simp only [p, mem_preimage, comp_apply, Φ.left_inv hbs] at h2
    exact h2
  have hpb : p b = Φ (B.incl ⟨b, hbb⟩ ((B.curve ⟨b, hbb⟩).mark j)) :=
    congrArg Φ (hsect ⟨b, hbb⟩)
  rw [hpb]
  exact he.scalar_eq hLe hΦ hΦ' j (hsect ⟨b, hbb⟩ ▸ hbs) hs₂ (hb1 _ rfl) (hb1' _ rfl)
    (hpb ▸ (hG _ hbO).differentiableAt (hO.mem_nhds hbO))

end StableMappingClass.Recon
