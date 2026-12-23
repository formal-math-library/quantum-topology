/-
Readings of a chart along holomorphically framed families.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Transition
import Canon.Lemmas.StableMappingClass.Recon.Framed.TransitionScalar
import Canon.Lemmas.StableMappingClass.Recon.Structures.MarkChart

/-!
# Readings along families

Round a framed curve with class in a chart, a holomorphically framed family goes over to the chart
by a holomorphic change of parameters and scalars, covered by a holomorphic map of total spaces.
So the weight and the reading of the chart are smooth in the scalars and the point of the total
space.

## Main definitions

* `StableMappingClass.Recon.MarkChart.ReadsBy`: smooth formulas for weight and reading.

## Main results

* `StableMappingClass.Recon.MarkChart.exists_readsBy`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

namespace MarkChart

/-- On `Ω` the weight and the reading of the chart on the curves of the framed family are the
smooth functions `F` and `G` of the scalars and the point, and `η` carries the point to the
isomorphic curve of the chart. -/
structure ReadsBy (a : MarkChart g n d) {B : BallFamilyData g n d} (v : Framing B) (j : Fin n)
    (Ω : Set ((Fin n → ℂ) × B.total)) (F : (Fin n → ℂ) × B.total → ℝ)
    (G : (Fin n → ℂ) × B.total → ℂ) (η : B.total → a.family.total) : Prop where
  isOpen : IsOpen Ω
  contMDiffOn_weight :
    ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℝ) ∞ F Ω
  contMDiffOn_reading :
    ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞ G Ω
  continuousOn_point : ContinuousOn (fun p => η p.2) Ω
  formula : ∀ (b : BallBase d) (t : Fin n → ℂˣ) (y : (B.curve b).carrier),
    ((fun i => (t i : ℂ)), B.incl b y) ∈ Ω → ∃ q ∈ a.params,
      ∃ e, IsFramedIso ((v.scale t).framedCurve b) ((a.framing.scale q.2).framedCurve q.1) e ∧
        a.family.incl q.1 (e.toEquiv y) = η (B.incl b y) ∧
        a.weight (t • v.classMap b) = F ((fun i => (t i : ℂ)), B.incl b y) ∧
        a.reading ((v.scale t).framedCurve b) j y = G ((fun i => (t i : ℂ)), B.incl b y)

/-- **Weight and reading are smooth along holomorphically framed families** round a curve with
class in the chart. -/
theorem exists_readsBy (hn : 0 < n) (hg : 2 < 2 * g + n) (hS : HasRigidSlices g (n + 1) (d + 1))
    (a : MarkChart g n d) {B : BallFamilyData g n d} {v : Framing B} (hv : v.IsHolomorphic)
    {b₀ : BallBase d} {t₀ : Fin n → ℂˣ} {q₀ : BallBase d × (Fin n → ℂˣ)} (hq₀ : q₀ ∈ a.params)
    (h : t₀ • v.classMap b₀ = a.classAt q₀) (j : Fin n) :
    ∃ Ω F G η, a.ReadsBy v j Ω F G η ∧
      ((fun i => (t₀ i : ℂ)), B.incl b₀ ((B.curve b₀).mark j)) ∈ Ω := by
  classical
  obtain ⟨U, hU, φ, L, τ, hφ, -, hL, hT⟩ := exists_transition hn hg hS v a.framing
    a.isOpen_params a.isOpenEmbedding (q := (b₀, t₀)) hq₀ h
  -- an open set of parameters
  set U' : Set (Fin d → ℂ) := interior U ∩ ball 0 1
  have hU' : IsOpen U' := isOpen_interior.inter isOpen_ball
  have hb₀U : (b₀ : Fin d → ℂ) ∈ U' := ⟨mem_interior_iff_mem_nhds.2 hU, b₀.2⟩
  have hsub : U' ⊆ U := inter_subset_left.trans interior_subset
  have hφ' : DifferentiableOn ℂ φ U' := hφ.mono hsub
  have hτ : DifferentiableOn ℂ (fun b i => (τ b i : ℂ)) U' :=
    (differentiableOn_transitionScalar hv a.isHolomorphic hU' (q := t₀) (t := τ) hφ'.continuousOn
      (fun y hy => hL y (hsub hy))
      fun b hb => by
        obtain ⟨hb', -, e, he⟩ := hT b (hsub hb)
        exact ⟨hb', e, he⟩).mono (subset_inter Subset.rfl inter_subset_right)
  -- the parameters and scalars of the chart, and the two points read
  set V₀ : Set B.total := B.proj ⁻¹' U'
  have hV₀ : IsOpen V₀ := hU'.preimage B.continuous_proj
  set P : (Fin n → ℂ) × B.total → (Fin d → ℂ) × (Fin n → ℂ) := fun p =>
    (φ (B.proj p.2), fun i => τ (B.proj p.2) i * p.1 i / t₀ i)
  have hsnd : ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ))
      𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (Prod.snd : (Fin n → ℂ) × B.total → B.total) (univ ×ˢ V₀) :=
    contMDiff_snd.contMDiffOn
  have hproj : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) B.proj V₀ :=
    B.mdifferentiable_proj.mdifferentiableOn
  have hφp : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (φ ∘ B.proj) V₀ :=
    hφ'.mdifferentiableOn.comp hproj fun _ h => h
  have hτp : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin n → ℂ)
      ((fun b i => (τ b i : ℂ)) ∘ B.proj) V₀ :=
    hτ.mdifferentiableOn.comp hproj fun _ h => h
  have hdiv : ContDiff ℝ ∞ fun p : (Fin n → ℂ) × (Fin n → ℂ) =>
      fun i => p.1 i * p.2 i / (t₀ i : ℂ) :=
    contDiff_pi.2 fun i => (((contDiff_apply ℝ ℂ i).comp contDiff_fst).mul
      ((contDiff_apply ℝ ℂ i).comp contDiff_snd)).div_const _
  have hP : ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ))
      𝓘(ℝ, (Fin d → ℂ) × (Fin n → ℂ)) ∞ P (univ ×ˢ V₀) :=
    ((contMDiffOn_real_of_mdifferentiableOn hV₀ hφp).comp hsnd fun _ h => h.2).prodMk_space
      (hdiv.contMDiff.comp_contMDiffOn
        (((contMDiffOn_real_of_mdifferentiableOn hV₀ hτp).comp hsnd fun _ h => h.2).prodMk_space
          contMDiff_fst.contMDiffOn))
  set Ω : Set ((Fin n → ℂ) × B.total) :=
    (univ ×ˢ V₀ ∩ P ⁻¹' (framedParams '' a.params)) ∩
      (fun p => L p.2) ⁻¹' (a.fibred j).source
  have hLV : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) L V₀ :=
    fun y hy => (hL y (hsub hy)).mdifferentiableWithinAt
  have hΩ₁ : IsOpen (univ ×ˢ V₀ ∩ P ⁻¹' (framedParams '' a.params)) :=
    hP.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hV₀)
      ((isOpenEmbedding_params _ _).isOpenMap _ a.isOpen_params)
  have hLc : ContinuousOn (fun p : (Fin n → ℂ) × B.total => L p.2) (univ ×ˢ V₀) :=
    hLV.continuousOn.comp continuous_snd.continuousOn fun _ h => h.2
  have hΩ : IsOpen Ω := (hLc.mono inter_subset_left).isOpen_inter_preimage hΩ₁
    (a.fibred j).open_source
  -- the point of the chart at a parameter in `Ω`
  have key : ∀ (b : BallBase d) (t : Fin n → ℂˣ) (y : (B.curve b).carrier),
      (b : Fin d → ℂ) ∈ U' → P ((fun i => (t i : ℂ)), B.incl b y) ∈ framedParams '' a.params →
      ∃ q ∈ a.params, framedParams q = P ((fun i => (t i : ℂ)), B.incl b y) ∧
        ∃ e, IsFramedIso ((v.scale t).framedCurve b) ((a.framing.scale q.2).framedCurve q.1) e ∧
          ∀ z, a.family.incl q.1 (e.toEquiv z) = L (B.incl b z) := by
    intro b t y hb ⟨q, hq, hqP⟩
    obtain ⟨hb', -, e, he, hLe⟩ := hT b (hsub hb)
    obtain rfl : q = (⟨φ b, hb'⟩, τ b * (t / t₀)) :=
      (isOpenEmbedding_params _ _).injective (hqP.trans (Prod.ext
        (show φ (B.proj (B.incl b y)) = φ b by rw [B.proj_incl])
        (funext fun i => show τ (B.proj (B.incl b y)) i * (t i : ℂ) / t₀ i = _ by
          rw [B.proj_incl]
          simp [framedParams, mul_div_assoc, Units.val_div_eq_div_val])))
    exact ⟨_, hq, hqP, e, he.rescale t, hLe⟩
  have hmem₀ : ((fun i => (t₀ i : ℂ)), B.incl b₀ ((B.curve b₀).mark j)) ∈ Ω := by
    obtain ⟨hb', hq, e, he, hLe⟩ := hT b₀ (hsub hb₀U)
    have hP₀ : P ((fun i => (t₀ i : ℂ)), B.incl b₀ ((B.curve b₀).mark j)) =
        framedParams (⟨φ b₀, hb'⟩, τ b₀) := by
      refine Prod.ext ?_ (funext fun i => ?_)
      · change φ (B.proj _) = φ b₀
        rw [B.proj_incl]
      · change τ (B.proj _) i * (t₀ i : ℂ) / t₀ i = τ b₀ i
        rw [B.proj_incl, mul_div_cancel_right₀ _ (t₀ i).ne_zero]
    refine ⟨⟨⟨trivial, ?_⟩, _, hq, hP₀.symm⟩, ?_⟩
    · change B.proj _ ∈ U'
      rw [B.proj_incl]
      exact hb₀U
    · change L (B.incl b₀ ((B.curve b₀).mark j)) ∈ (a.fibred j).source
      have hm : e.toEquiv ((B.curve b₀).mark j) = (a.family.curve ⟨φ b₀, hb'⟩).mark j :=
        (he.1.2 j).symm
      refine Eq.subst (motive := (· ∈ (a.fibred j).source)) ?_ (a.mark_mem j _ hq)
      exact (congrArg (a.family.incl _) hm.symm).trans (hLe ((B.curve b₀).mark j))
  -- the reading
  set sec : (Fin n → ℂ) × B.total → a.family.total := fun p =>
    a.family.sect j (φ (B.proj p.2))
  set G : (Fin n → ℂ) × B.total → ℂ := fun p =>
    ((a.fibred j (L p.2)).1 - (a.fibred j (sec p)).1) / (P p).2 j
  have hsec : ∀ p ∈ Ω, φ (B.proj p.2) ∈ ball (0 : Fin d → ℂ) 1 ∧ sec p ∈ (a.fibred j).source ∧
      (P p).2 j ≠ 0 := fun p ⟨⟨_, q, hq, hqP⟩, _⟩ => by
    have h1 : (q.1 : Fin d → ℂ) = φ (B.proj p.2) := congrArg Prod.fst hqP
    refine ⟨h1 ▸ q.1.2, ?_,
      fun h0 => (q.2 j).ne_zero ((congrFun (congrArg Prod.snd hqP) j).trans h0)⟩
    change a.family.sect j (φ (B.proj p.2)) ∈ _
    rw [← h1, ← (a.family.isFibre_incl q.1).2.2.2.2 j]
    exact a.mark_mem j q hq
  have hfst : ContMDiff 𝓘(ℝ, ℂ × (Fin d → ℂ)) 𝓘(ℝ, ℂ) ∞ (Prod.fst : ℂ × (Fin d → ℂ) → ℂ) :=
    contDiff_fst.contMDiff
  have hΦ : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) ∞ (Prod.fst ∘ a.fibred j)
      (a.fibred j).source :=
    hfst.comp_contMDiffOn (contMDiffOn_real_of_mdifferentiableOn (a.fibred j).open_source
      (a.isFibredChartAt j).mdifferentiableOn)
  have hin : Ω ⊆ univ ×ˢ V₀ := fun p hp => hp.1.1
  have hGs : ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞ G Ω := by
    have h1 := hΦ.comp (((contMDiffOn_real_of_mdifferentiableOn hV₀ hLV).comp hsnd
      fun _ h => h.2).mono hin) fun p hp => hp.2
    have h2 := hΦ.comp (((contMDiffOn_real_of_mdifferentiableOn isOpen_ball
      (a.family.isSection_sect j).1).comp
        (((contMDiffOn_real_of_mdifferentiableOn hV₀ hφp).comp hsnd fun _ h => h.2).mono hin)
        fun p hp => (hsec p hp).1)) fun p hp => (hsec p hp).2.1
    have h3 : ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p => (P p).2 j) Ω :=
      ((contDiff_apply ℝ ℂ j).comp contDiff_snd).contMDiff.comp_contMDiffOn (hP.mono hin)
    have hquot : ContDiffOn ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => (p.1.1 - p.1.2) / p.2) {p | p.2 ≠ 0} := by
      simp only [div_eq_mul_inv]
      exact (contDiff_fst.fst.sub contDiff_fst.snd).contDiffOn.mul
        (contDiff_snd.contDiffOn.inv fun _ h => h)
    exact hquot.contMDiffOn.comp ((h1.prodMk_space h2).prodMk_space h3)
      fun p hp => (hsec p hp).2.2
  refine ⟨Ω, fun p => a.bump (P p), G, L, ⟨hΩ, a.contDiff_bump.contMDiff.comp_contMDiffOn
    (hP.mono hin), hGs, hLc.mono hin, fun b t y hy => ?_⟩, hmem₀⟩
  have hb : (b : Fin d → ℂ) ∈ U' := by
    have := hy.1.1.2
    rwa [mem_preimage, B.proj_incl] at this
  obtain ⟨q, hq, hqP, e, he, hLe⟩ := key b t y hb hy.1.2
  refine ⟨q, hq, e, he, hLe y, ?_, ?_⟩
  · rw [show t • v.classMap b = a.classAt q from FramedModuli.mk_eq_mk_iff.2 ⟨e, he⟩,
      a.weight_classAt hq, hqP]
  · refine (reading_eq hn hg hq he j y).trans ?_
    have h1 : (q.1 : Fin d → ℂ) = φ (B.proj (B.incl b y)) := congrArg Prod.fst hqP
    have h2 : (q.2 j : ℂ) = (P ((fun i => (t i : ℂ)), B.incl b y)).2 j :=
      congrFun (congrArg Prod.snd hqP) j
    simp only [readAt, G, sec]
    rw [(a.family.isFibre_incl q.1).2.2.2.2 j, h1, h2]
    exact congrArg (fun w => ((a.fibred j w).1 - _) / _) (hLe y)

end MarkChart

end StableMappingClass.Recon
