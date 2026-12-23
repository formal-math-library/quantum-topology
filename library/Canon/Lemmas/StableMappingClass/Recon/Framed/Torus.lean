/-
Forgetting the vectors of framed curves is a torus quotient.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Atlas
import Canon.Lemmas.StableMappingClass.Recon.Framed.Chart
import Canon.Lemmas.StableMappingClass.Recon.Framed.TorusSlice
import Canon.Lemmas.StableMappingClass.Recon.Gysin.TorusQuotient

/-!
# The torus quotient of framed curves

The orbits of the torus are the fibres of forgetting the vectors.  At a framed curve the
stabiliser is finite, like the automorphisms of the curve, it moves the parameters of a framed
chart holomorphically, and scalars between nearby curves of the chart converge, so there is a
linear slice.

## Main results

* `StableMappingClass.Recon.FramedModuli.finite_stabilizer`.
* `StableMappingClass.Recon.exists_subseq_tendsto_scalar`.
* `StableMappingClass.Recon.isTorusQuotient_forget`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d d' : ℕ}

/-- **Framed curves have finite stabilisers.** -/
theorem FramedModuli.finite_stabilizer (hg : 2 < 2 * g + n) (x : FramedModuli g n) :
    Finite (MulAction.stabilizer (Fin n → ℂˣ) x) := by
  induction x using Quotient.inductionOn with | h X => ?_
  have := finite_automorphisms hg X.curve
  have h : ∀ t : MulAction.stabilizer (Fin n → ℂˣ) (FramedModuli.mk X),
      ∃ e, IsFramedIso (FramedModuli.scale t.1 X) X e := fun t => FramedModuli.mk_eq_mk_iff.1 t.2
  choose e he using h
  refine Finite.of_injective
    (fun t => (⟨(e t).toEquiv, e t, (he t).1, rfl⟩ : automorphisms X.curve)) fun t t' htt => ?_
  refine Subtype.ext (funext fun j => Units.ext (mul_right_cancel₀ (X.vector_ne j) ?_))
  have h₁ : curveDeriv (e t).toEquiv (X.curve.mark j) ((t.1 j : ℂ) * X.vector j) = X.vector j :=
    (he t).2 j
  have h₂ : curveDeriv (e t').toEquiv (X.curve.mark j) ((t'.1 j : ℂ) * X.vector j) = X.vector j :=
    (he t').2 j
  rw [← show (e t).toEquiv = (e t').toEquiv from congrArg Subtype.val htt] at h₂
  by_contra hne
  refine curveDeriv_biholomorph_ne_zero (e t) (X.curve.mark j) (sub_ne_zero.2 hne) ?_
  exact ((curveDeriv (e t).toEquiv (X.curve.mark j)).map_sub _ _).trans
    (sub_eq_zero.2 (h₁.trans h₂.symm))

/-- **Scalars between converging framed curves converge** along a subsequence. -/
theorem exists_subseq_tendsto_scalar {B : BallFamilyData g n d} {B' : BallFamilyData g n d'}
    (v : Framing B) (v' : Framing B') {b : ℕ → BallBase d} {b' : ℕ → BallBase d'}
    {b₀ : BallBase d} {b₀' : BallBase d'} {t : ℕ → Fin n → ℂˣ} (hb : Tendsto b atTop (𝓝 b₀))
    (hb' : Tendsto b' atTop (𝓝 b₀')) (h : ∀ k, t k • v.classMap (b k) = v'.classMap (b' k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : Fin n → ℂˣ, Tendsto (t ∘ φ) atTop (𝓝 τ) ∧
      τ • v.classMap b₀ = v'.classMap b₀' := by
  choose e he using fun k => FramedModuli.mk_eq_mk_iff.1 (h k)
  obtain ⟨φ, hφ, γ, hγ, hl⟩ := B.exists_subseq_tendsToMap B' hb hb' e fun k => (he k).1
  have hbφ := hb.comp hφ.tendsto_atTop
  have hbφ' := hb'.comp hφ.tendsto_atTop
  set ρ : Fin n → ℂ := fun j =>
    curveDeriv γ.toEquiv ((B.curve b₀).mark j) (v.vector b₀ j) / v'.vector b₀' j
  have hρ : ∀ j, ρ j ≠ 0 := fun j =>
    div_ne_zero (curveDeriv_biholomorph_ne_zero γ _ (v.vector_ne b₀ j)) (v'.vector_ne b₀' j)
  have hmul : ∀ (c : BallBase d') (j : Fin n) (a : ℂ),
      (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl c) ((B'.curve c).mark j)
        (a * v'.vector c j) : Fin (d' + 1) → ℂ) =
      a • (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl c) ((B'.curve c).mark j)
        (v'.vector c j) : Fin (d' + 1) → ℂ) := fun c j a =>
    (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl c) ((B'.curve c).mark j)).map_smul a
      (v'.vector c j)
  have hlim : ∀ j, Tendsto (fun k => ((t (φ k) j : ℂ))⁻¹) atTop (𝓝 (ρ j)) := fun j => by
    have h2 := hl.tendsto_curveDeriv (x := fun k => (B.curve (b (φ k))).mark j)
      (v := fun k => v.vector (b (φ k)) j) (fun k => (e (φ k)).mdifferentiable_toFun)
      γ.mdifferentiable_toFun hbφ hbφ' (((v.continuous_vector j).tendsto b₀).comp hbφ)
    have h3 : Tendsto (fun k => tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl (b' (φ k)))
        ⟨(B'.curve (b' (φ k))).mark j, (t (φ k) j : ℂ)⁻¹ * v'.vector (b' (φ k)) j⟩) atTop
        (𝓝 (tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl b₀')
          ⟨(B'.curve b₀').mark j, ρ j * v'.vector b₀' j⟩)) := by
      have hlim : (⟨γ.toEquiv ((B.curve b₀).mark j), curveDeriv γ.toEquiv _ (v.vector b₀ j)⟩ :
          TangentBundle 𝓘(ℂ) (B'.curve b₀').carrier) =
          ⟨(B'.curve b₀').mark j, ρ j * v'.vector b₀' j⟩ :=
        Bundle.TotalSpace.ext (hγ.2 j).symm
          (heq_of_eq (div_mul_cancel₀ _ (v'.vector_ne b₀' j)).symm)
      rw [← hlim]
      refine h2.congr fun k => congrArg _ (Bundle.TotalSpace.ext ((he (φ k)).1.2 j).symm ?_)
      refine heq_of_eq ?_
      have h4 : curveDeriv (e (φ k)).toEquiv ((B.curve (b (φ k))).mark j)
          ((t (φ k) j : ℂ) • v.vector (b (φ k)) j) = v'.vector (b' (φ k)) j := (he (φ k)).2 j
      rw [map_smul, smul_eq_mul] at h4
      rw [← h4, inv_mul_cancel_left₀ (t (φ k) j).ne_zero]
      rfl
    simp only [tangentMap, hmul] at h3
    refine tendsto_of_smul_tangent (M := B'.total) ?_
      (((v'.continuous_vector j).tendsto b₀').comp hbφ') h3
    exact fun hz => v'.vector_ne b₀' j
      ((B'.isFibre_incl b₀').2.2.1 _ (hz.trans (map_zero _).symm))
  set τ : Fin n → ℂˣ := fun j => (Units.mk0 (ρ j) (hρ j))⁻¹
  refine ⟨φ, hφ, τ, tendsto_pi_nhds.2 fun j => Units.isEmbedding_val₀.tendsto_nhds_iff.2 ?_, ?_⟩
  · have h5 := (hlim j).inv₀ (hρ j)
    simp only [inv_inv] at h5
    simpa [τ, comp_def] using h5
  · refine FramedModuli.mk_eq_mk_iff.2 ⟨γ, hγ, fun j => ?_⟩
    change curveDeriv γ.toEquiv ((B.curve b₀).mark j) ((τ j : ℂ) • v.vector b₀ j) = v'.vector b₀' j
    rw [map_smul, smul_eq_mul, ← div_mul_cancel₀
      (curveDeriv γ.toEquiv ((B.curve b₀).mark j) (v.vector b₀ j)) (v'.vector_ne b₀' j)]
    change ((τ j : ℂ) * (ρ j * v'.vector b₀' j)) = _
    simp [τ, hρ j]

open scoped Classical in
/-- A parameter as a point of the ball, the centre when it lies outside. -/
def toBallBase (a : Fin d → ℂ) : BallBase d :=
  if h : a ∈ ball (0 : Fin d → ℂ) 1 then ⟨a, h⟩ else ballCentre d

/-- On the ball it is the parameter. -/
theorem toBallBase_coe (b : BallBase d) : toBallBase (b : Fin d → ℂ) = b :=
  dif_pos b.2

/-- It is continuous on the ball. -/
theorem continuousOn_toBallBase : ContinuousOn (toBallBase (d := d)) (ball 0 1) :=
  continuousOn_iff_continuous_domRestrict.2
    (continuous_id.congr fun b => (toBallBase_coe b).symm)

/-- **A framed chart gives a linear slice** of the torus at its centre. -/
theorem exists_framedTorusSlice (hn : 0 < n) (hg : 2 < 2 * g + n) (x : FramedModuli g n) :
    ∃ (act : MulAction.stabilizer (Fin n → ℂˣ) x →*
        ((Fin (3 * g + n - 3) → ℂ) ≃L[ℂ] (Fin (3 * g + n - 3) → ℂ)))
      (S : Set (Fin (3 * g + n - 3) → ℂ)), IsOpen S ∧ (∀ γ, ∀ v ∈ S, act γ v ∈ S) ∧
        ∃ s : C(↥S, FramedModuli g n), x ∈ range s ∧
          IsOpenMap (fun a : (Fin n → ℂˣ) × ↥S => a.1 • s a.2) ∧
          ∀ (t : Fin n → ℂˣ) (b b' : ↥S), t • s b = s b' ↔
            ∃ γ, act γ b.1 = b'.1 ∧ (γ : Fin n → ℂˣ) = t := by
  have hS' := hasRigidSlices_succ (g := g) hn hg
  obtain ⟨B, v, -, hv, -, hx, W, hW, hWc, hemb⟩ := exists_framedChart hn hg (hasRigidSlices hg) x
  subst hx
  set K : (Fin (3 * g + n - 3) → ℂ) → FramedModuli g n := fun a => v.classMap (toBallBase a)
  have hK : ∀ b : BallBase (3 * g + n - 3), K b = v.classMap b := fun b =>
    congrArg v.classMap (toBallBase_coe b)
  have hK0 : K 0 = v.classMap (ballCentre _) := hK (ballCentre _)
  have hincl : IsOpenEmbedding (fun q : BallBase (3 * g + n - 3) × (Fin n → ℂˣ) =>
      ((q.1 : Fin (3 * g + n - 3) → ℂ), q.2)) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  set Ω := (fun q : BallBase (3 * g + n - 3) × (Fin n → ℂˣ) =>
      ((q.1 : Fin (3 * g + n - 3) → ℂ), q.2)) '' W
  have hval : ∀ q : BallBase (3 * g + n - 3) × (Fin n → ℂˣ),
      q.2 • K q.1 = q.2 • v.classMap q.1 := fun q => by rw [hK]
  rw [← hK0]
  have : Finite (MulAction.stabilizer (Fin n → ℂˣ) (K 0)) := FramedModuli.finite_stabilizer hg _
  refine exists_torusSlice (Ω := Ω) (hincl.isOpenMap _ hW) ⟨_, hWc, rfl⟩ ?_ ?_ ?_ ?_ ?_
  · refine ((v.continuous_smul_classMap.comp_continuousOn
      ((continuousOn_toBallBase.comp continuousOn_fst fun q hq => hq).prodMk continuousOn_snd)).mono
        ?_)
    rintro _ ⟨q, -, rfl⟩
    exact q.1.2
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
    have h' := hemb.injective (a₁ := ⟨q, hq⟩) (a₂ := ⟨q', hq'⟩)
      ((hval q).symm.trans (h.trans (hval q')))
    rw [show q = q' from congrArg Subtype.val h']
  · intro O hOΩ hO
    convert hemb.isOpenMap _ (hO.preimage (hincl.continuous.comp continuous_subtype_val)) using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hOΩ hp
      exact ⟨⟨q, hq⟩, hp, (hval q).symm⟩
    · rintro ⟨⟨q, hq⟩, hqO, rfl⟩
      exact ⟨_, hqO, hval q⟩
  · intro γ hγ
    obtain ⟨U, hU, φ, L, t, hφ, ht, -, hval'⟩ := exists_transition hn hg hS' v v hW hemb
      (q := (ballCentre _, γ)) (q' := (ballCentre _, 1)) hWc (by
        change γ • v.classMap _ = (1 : Fin n → ℂˣ) • v.classMap _
        rw [one_smul, ← hK0]
        exact hγ)
    refine ⟨U ∩ ball 0 1, inter_mem hU (ball_mem_nhds 0 one_pos), φ, t, hφ.mono inter_subset_left,
      ht.mono inter_subset_left, fun a ha => ?_⟩
    obtain ⟨hb, hmem, e, he, -⟩ := hval' ⟨a, ha.2⟩ ha.1
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    rw [hK ⟨a, ha.2⟩, hK ⟨φ a, hb⟩]
    exact FramedModuli.mk_eq_mk_iff.2 ⟨e, he⟩
  · intro a a' t ha ha' h
    have hc : ∀ u : ℕ → Fin (3 * g + n - 3) → ℂ, Tendsto u atTop (𝓝 0) →
        Tendsto (fun k => toBallBase (u k)) atTop (𝓝 (toBallBase 0)) := fun u hu =>
      (continuousOn_toBallBase.continuousAt (ball_mem_nhds 0 one_pos)).tendsto.comp hu
    obtain ⟨φ, hφ, τ, hτ, hτK⟩ := exists_subseq_tendsto_scalar v v (hc a ha) (hc a' ha') h
    exact ⟨φ, hφ, τ, hτK, hτ⟩

/-- **Forgetting the vectors is a torus quotient** over the smooth curves. -/
theorem isTorusQuotient_forget (hn : 0 < n) (hg : 2 < 2 * g + n)
    (p : C(FramedModuli g n, {x : StableNodalCurve.Moduli g n //
      ∃ C, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x}))
    (hp : ∀ a, (p a).1 = a.forget) : IsTorusQuotient (ι := Fin n) p where
  isOpenMap O hO := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨a, haO, rfl⟩
    obtain ⟨B, v, C, -, hB, ha⟩ := exists_framedSlice (hasRigidSlices hg) a
    have hV : v.classMap ⁻¹' O ∈ 𝓝 (ballCentre (3 * g + n - 3)) :=
      (hO.preimage (FramedModuli.continuous_classMap v)).mem_nhds (by rwa [mem_preimage, ha])
    have hC : StableNodalCurve.Moduli.mk C = (p a).1 := by
      rw [hp, ← ha]
      exact (mk_eq_mk_iff.2 hB.centre).symm
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hC ▸ hB.nhds _ hV)) ?_
    rintro y ⟨b, hb, hby⟩
    exact ⟨v.classMap b, hb, Subtype.ext ((hp _).trans hby)⟩
  surjective := by
    rintro ⟨_, C, hC, rfl⟩
    exact ⟨FramedModuli.mk ⟨C, hC, fun _ => 1, fun _ => one_ne_zero⟩, Subtype.ext (hp _)⟩
  eq_iff a b := by
    refine ⟨fun h => FramedModuli.exists_smul_eq_of_forget_eq ?_, ?_⟩
    · rw [← hp, ← hp, h]
    · rintro ⟨t, rfl⟩
      exact Subtype.ext (by rw [hp, hp, FramedModuli.forget_smul])
  exists_slice y := by
    obtain ⟨_, C, hC, rfl⟩ := y
    set a : FramedModuli g n := FramedModuli.mk ⟨C, hC, fun _ => 1, fun _ => one_ne_zero⟩
    have := FramedModuli.finite_stabilizer hg a
    obtain ⟨act, S, hS, hinv, s, ⟨v, hv⟩, hopen, hfib⟩ := exists_framedTorusSlice hn hg a
    exact ⟨_, MulAction.stabilizer (Fin n → ℂˣ) a, inferInstance, inferInstance, act,
      (MulAction.stabilizer (Fin n → ℂˣ) a).subtype, S, hS, hinv, s,
      ⟨v, Subtype.ext ((hp _).trans (congrArg FramedModuli.forget hv))⟩, hopen, hfib⟩

end StableMappingClass.Recon
