/-
Coherent orientations of the Cauchy-Riemann operators with diagonal ends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue
import Canon.Lemmas.Links5.CommonEndGluing
import Canon.Lemmas.Links5.SplicingSign

/-!
# Coherent orientations with diagonal ends

A coherent orientation of the model operators with diagonal ends is the same as a system of
orientations of the normal forms that is multiplicative under gluing and invariant under
translations, under turns of all coordinates and under splicing in spheres.  Such systems exist.

## Main results

* `Links5.isCoherentOrientation_iff`: the comparison.
* `Links5.exists_isCoherentOrientation`: coherent orientations exist.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ} {a b : Fin d → ℝ} {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operator depends only on the potential on the strip. -/
theorem modelOperator_congr (h : EqOn S S' strip) :
    (modelOperator S : (ℝ × ℝ → Fin d → ℂ) → _) = modelOperator S' := by
  refine funext fun ξ => funext fun p => ?_
  by_cases hp : p ∈ strip
  · simp only [fieldOperator, if_pos hp, h hp]
  · simp only [fieldOperator, if_neg hp]

/-- An orientation depends only on the potential on the strip and on the equations on sections. -/
theorem isModelSign_congr (ha : IsGeneric a) (hb : IsGeneric b)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (h : IsModelSign a b sgn)
    (hS : IsPotential a b S) (hS' : IsPotential a b S') (he : EqOn S S' strip) {m n : ℕ}
    {ψ : Fin m → ℝ × ℝ → Fin d → ℂ} {Q Q' : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ}
    {M : Matrix (Fin n) (Fin m) ℝ} (hQ : ∀ u ∈ stripSections d, Q u = Q' u)
    (hf : IsModelFraming (⟨m, n, ψ, Q, M⟩ : StripBorder d) S)
    (hf' : IsModelFraming (⟨m, n, ψ, Q', M⟩ : StripBorder d) S') :
    sgn S' ⟨m, n, ψ, Q', M⟩ = sgn S ⟨m, n, ψ, Q, M⟩ := by
  have hM := stripModel d
  have hop := modelOperator_congr he
  have hg : IsModelFraming (⟨m, n, ψ, Q, M⟩ : StripBorder d) S' := by
    show Border.IsFraming _ (modelOperator S') _ _ _
    rw [← hop]
    exact hf
  have hrel : modelRelSign S' (⟨m, n, ψ, Q, M⟩ : StripBorder d) ⟨m, n, ψ, Q', M⟩ = 1 :=
    relSign_eq_one_of_eqOn (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (hM.realises a b _ ha hb hS').isLinearMap hQ hg hf'
  rw [h.mul_relSign _ _ _ hS' hg hf', hrel, mul_one]
  let P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ => if τ = 0 then S else S'
  have hP : ∀ τ, EqOn (P τ) S strip := fun τ p hp => by
    simp only [P]
    split_ifs
    · rfl
    · exact (he hp).symm
  have h0 : P 0 = S := if_pos rfl
  have h1 : P 1 = S' := if_neg one_ne_zero
  have hself : modelRelSign S (⟨m, n, ψ, Q, M⟩ : StripBorder d) ⟨m, n, ψ, Q, M⟩ = 1 :=
    relSign_eq_one_of_eqOn (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (hM.realises a b _ ha hb hS).isLinearMap (fun _ _ => rfl) hf hf
  have hσ := hM.transportSign_const ha hb hS (f := ⟨m, n, ψ, Q, M⟩) (g := ⟨m, n, ψ, Q, M⟩) hf
  rw [hself, show (fun _ : ℝ => (modelOperator S : (ℝ × ℝ → Fin d → ℂ) → _)) =
    fun τ => modelOperator (P τ) from funext fun τ => (modelOperator_congr (hP τ)).symm] at hσ
  have := h.transport P _ _ 1 (fun τ _ => by simp only [P]; split_ifs; exacts [hS, hS'])
    (fun τ₀ _ ε hε => Eventually.of_forall fun τ p hp => by
      rw [hP τ hp, hP τ₀ hp, sub_self, norm_zero]; exact hε.le) (by rwa [h0]) (by rwa [h1]) hσ
  rwa [h0, h1, one_mul] at this

/-- A full turn carries the operator to the rotated one. -/
theorem modelOperator_turnTrivialisation (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (m : Fin d → ℤ)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) :
    modelOperator (rotatePotential (halfSpeed m) S)
        (Published5.turnSection (turnTrivialisation (halfSpeed m)) ξ) =
      Published5.turnSection (turnTrivialisation (halfSpeed m)) (modelOperator S ξ) := by
  rw [turnSection_turnTrivialisation,
    modelOperator_rotate S _ (rotateSection_mem (halfSpeed_half m) hξ), rotateSection_add,
    neg_add_cancel, rotateSection_zero]

/-- A coherent orientation is a system of orientations of the normal forms that is multiplicative
under gluing and invariant under translations, turns of all coordinates and splicings. -/
theorem isSignSystem_of_isCoherentOrientation
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : Published5.IsCoherentOrientation (diagonalEnds d) sgn) :
    IsSignSystem (fun _ _ => sgn) ∧ IsTurnInvariant (fun _ _ => sgn) ∧
      IsSplicingInvariant fun _ _ => sgn := by
  have hends : ∀ {a b S}, IsGeneric a → IsGeneric b → IsPotential a b S →
      Published5.HasEnds (diagonalEnds d) S (fun _ => diagI a) fun _ => diagI b :=
    fun ha hb hS => hasEnds_iff.2 ⟨_, _, ha, hb, hS, rfl, rfl⟩
  have hall : IsTurnInvariant fun _ _ => sgn := fun a b ha hb S f m hS hf => by
    have := h.turn S _ _ _ _ _ (turnTrivialisation (halfSpeed (m + m))) f (hends ha hb hS)
      (hends (isGeneric_add ha (halfSpeed_half _)) (isGeneric_add hb (halfSpeed_half _))
        (isPotential_rotate hS (halfSpeed (m + m)))) (isTrivialisation_turn m)
      (fun ξ hξ => modelOperator_turnTrivialisation S (m + m) hξ) hf
    rwa [turnSection_turnTrivialisation, turnSection_turnTrivialisation_symm] at this
  refine ⟨⟨fun a b ha hb => ⟨fun S f hS hf => h.eq_one_or S _ _ f (hends ha hb hS) hf,
      fun S f g hS hf hg => h.mul_relSign S _ _ f g (hends ha hb hS) hf hg,
      fun S f g σ hS hc hf hg hσ => h.transport S _ _ f g σ ((isDeformation_iff ha hb).2 ⟨hS, hc⟩)
        hf hg hσ⟩,
    fun a b ha hb S f t hS hf => h.translate S _ _ f t (hends ha hb hS) hf,
    fun a b ha hb S f k hS hf => ?_,
    fun a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf' => ?_⟩, hall,
    fun a b a' b' ha hb ha' hb' B B' M q v f Q hB hB' => h.sphere B _ _ B' _ _ M q v f Q
      (hends ha hb hB) (hends ha' hb' hB')⟩
  · obtain ⟨m, -, e₂, e₃, e₄⟩ := exists_halfSpeed_eq_turn (d := d) k
    rw [e₂, e₃, e₄]
    exact hall a b ha hb S f m hS hf
  · obtain ⟨s, hs⟩ := exists_isSignSystem d
    obtain ⟨T₀, hT₀⟩ := hs.glue a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf'
    obtain ⟨T₁, hT₁⟩ := h.glue S S' _ _ _ f f' R (hends ha hb hS) (hends hb hc hS')
      (fun s _ t ht => ⟨(hR s t).2 ht, (hR' s (-t)).1 (neg_le_neg ht)⟩) hf hf'
    refine ⟨max T₀ T₁, fun T hT => ⟨(hT₀ T ((le_max_left _ _).trans hT)).1, ?_⟩⟩
    have := hT₁ T ((le_max_right _ _).trans hT)
    rwa [gluingSign_eq_pow fun hd => IsFraming.even_of_dim_zero hd
      ((stripModel d).realises b c _ hb hc hS').isLinearMap hf'] at this

/-- A border with other equations that agree on sections and are forms is a framing as well. -/
theorem isModelFraming_congr {m n : ℕ} {ψ : Fin m → ℝ × ℝ → Fin d → ℂ}
    {Q Q' : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (hf : IsModelFraming (⟨m, n, ψ, Q, M⟩ : StripBorder d) S)
    (hQ : ∀ u ∈ stripSections d, Q u = Q' u) (hQ' : ∀ i, (fun u => Q' u i) ∈ stripForms d) :
    IsModelFraming (⟨m, n, ψ, Q', M⟩ : StripBorder d) S := by
  obtain ⟨hψ, -, hadd, hsmul, hsol⟩ := hf
  refine ⟨hψ, hQ', fun u hu v hv => ?_, fun c u hu => ?_, fun g hg y => ?_⟩
  · have := hadd u hu v hv
    show Q' (u + v) = Q' u + Q' v
    rw [← hQ u hu, ← hQ v hv, ← hQ _ ((sectionSubmodule d).add_mem hu hv)]
    exact this
  · have := hsmul c u hu
    show Q' (c • u) = c • Q' u
    rw [← hQ u hu, ← hQ _ ((sectionSubmodule d).smul_mem c hu)]
    exact this
  · refine (existsUnique_congr fun x => and_congr_right fun hx => ?_).1 (hsol g hg y)
    show Border.extend _ ψ Q M x = _ ↔ Border.extend _ ψ Q' M x = _
    rw [Border.extend, Border.extend, hQ _ hx]

/-- A system of orientations of the normal forms that is multiplicative under gluing and invariant
under translations, turns of all coordinates and splicings is a coherent orientation. -/
theorem isCoherentOrientation_of_isSignSystem
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : IsSignSystem fun _ _ => sgn) (hall : IsTurnInvariant fun _ _ => sgn)
    (hsph : IsSplicingInvariant fun _ _ => sgn) :
    Published5.IsCoherentOrientation (diagonalEnds d) sgn := by
  refine ⟨fun B b c f hB hf => ?_, fun B b c f g hB hf hg => ?_, fun B b c f g σ hB hf hg hσ => ?_,
    fun B b c B' b' c' u f hB hB' hu h hf => ?_, fun B b c f r hB hf => ?_,
    fun B B' b c e f f' R hB hB' hR hf hf' => ?_, fun B b c B' b' c' M q v f Q hB hB' => ?_⟩
  · obtain ⟨a, a', ha, ha', hB, -, -⟩ := hasEnds_iff.1 hB
    exact (hs.isModelSign a a' ha ha').eq_one_or B f hB hf
  · obtain ⟨a, a', ha, ha', hB, -, -⟩ := hasEnds_iff.1 hB
    exact (hs.isModelSign a a' ha ha').mul_relSign B f g hB hf hg
  · obtain ⟨a, a', ha, ha', -, rfl, rfl⟩ := hasEnds_iff.1 (hB.1 0 ⟨le_rfl, zero_le_one⟩)
    obtain ⟨h1, h2⟩ := (isDeformation_iff ha ha').1 hB
    exact (hs.isModelSign a a' ha ha').transport B f g σ h1 h2 hf hg hσ
  · obtain ⟨a, a', ha, ha', hB, -, -⟩ := hasEnds_iff.1 hB
    obtain ⟨e, e', he, he', hB', -, -⟩ := hasEnds_iff.1 hB'
    obtain ⟨m, rfl, rfl, hU, hE⟩ := exists_eq_turn hB hB' hu h
    set φ := halfSpeed (m + m)
    have hout : ∀ {ξ : ℝ × ℝ → Fin d → ℂ}, ξ ∈ stripTargets d →
        Published5.turnSection u ξ = rotateSection φ ξ := fun {ξ} hξ => funext fun p => by
      by_cases hp : p ∈ strip
      · exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L (ξ p)) (hU p.1 hp.1)
      · show u p.1 (ξ p) = TR.endRotation (-φ) p.1 (ξ p)
        rw [hξ.1 p hp, map_zero, map_zero]
    have hback : ∀ {ξ : ℝ × ℝ → Fin d → ℂ}, ξ ∈ stripTargets d → rotateSection (-φ) ξ =
        Published5.turnSection (fun s => (u s).symm) ξ := fun {ξ} hξ => funext fun p => by
      show TR.endRotation (- -φ) p.1 (ξ p) = (u p.1).symm (ξ p)
      by_cases hp : p ∈ strip
      · rw [neg_neg, ContinuousLinearEquiv.eq_symm_apply]
        refine (congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L (TR.endRotation φ p.1 (ξ p)))
          (hU p.1 hp.1)).trans ?_
        exact endRotation_neg_comp φ p.1 (ξ p)
      · rw [hξ.1 p hp, map_zero, map_zero]
    have hr := isModelFraming_rotate ha ha' hB hf (halfSpeed_half (m + m))
    refine Eq.trans ?_ (hall a a' ha ha' B f m hB hf)
    obtain ⟨μ, ν, ψ, Q, M⟩ := f
    have hQ' : ∀ i, (fun ξ => Q (Published5.turnSection (fun s => (u s).symm) ξ) i) ∈
        stripForms d := fun i => by
      obtain ⟨p, ℓ, hp, he⟩ := hf.2.1 i
      exact ⟨p, ℓ.comp (((u p.1).symm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ), hp,
        funext fun ξ => congrFun he _⟩
    have hg := isModelFraming_congr hr (fun ξ hξ => congrArg Q (hback hξ.1)) hQ'
    have hψ : (fun j => Published5.turnSection u (ψ j)) = fun j => rotateSection φ (ψ j) :=
      funext fun j => hout (hf.1 j)
    show sgn B' (⟨μ, ν, fun j => Published5.turnSection u (ψ j),
      fun ξ => Q (Published5.turnSection (fun s => (u s).symm) ξ), M⟩ : StripBorder d) = _
    rw [hψ]
    refine isModelSign_congr he he' (hs.isModelSign _ _ he he') (isPotential_rotate hB φ) hB'
      hE.symm (fun ξ hξ => congrArg Q (hback hξ.1)) hr ?_
    show Border.IsFraming _ (modelOperator B') _ _ _
    rw [modelOperator_congr hE]
    exact hg
  · obtain ⟨a, a', ha, ha', hB, -, -⟩ := hasEnds_iff.1 hB
    exact hs.translate a a' ha ha' B f r hB hf
  · obtain ⟨a, a', ha, ha', hP, rfl, rfl⟩ := hasEnds_iff.1 hB
    obtain ⟨a₁, e, -, he, hP', h, rfl⟩ := hasEnds_iff.1 hB'
    obtain rfl := diagI_injective (congrFun h 0)
    obtain ⟨T₀, hT₀⟩ := isSignSystem_glue hs ha ha' he hP hP' hR hf hf'
    refine ⟨T₀, fun T hT => ?_⟩
    rw [gluingSign_eq_pow fun hd => IsFraming.even_of_dim_zero hd
      ((stripModel d).realises _ _ _ ha' he hP').isLinearMap hf']
    exact (hT₀ T hT).2
  · obtain ⟨a, a', ha, ha', hP, -, -⟩ := hasEnds_iff.1 hB
    obtain ⟨e, e', he, he', hP', -, -⟩ := hasEnds_iff.1 hB'
    exact hsph a a' e e' ha ha' he he' B B' M q v f Q hP hP'

/-- **Coherent orientations with diagonal ends** are the systems of orientations of the normal forms
that are multiplicative under gluing and invariant under translations, under turns of all
coordinates and under splicing in spheres. -/
theorem isCoherentOrientation_iff
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} :
    Published5.IsCoherentOrientation (diagonalEnds d) sgn ↔
      IsSignSystem (fun _ _ => sgn) ∧ IsTurnInvariant (fun _ _ => sgn) ∧
        IsSplicingInvariant fun _ _ => sgn :=
  ⟨isSignSystem_of_isCoherentOrientation,
    fun h => isCoherentOrientation_of_isSignSystem h.1 h.2.1 h.2.2⟩

/-- **Coherent orientations exist** for the ends `i diag a` with no `a k` a multiple of `π`. -/
theorem exists_isCoherentOrientation (d : ℕ) :
    ∃ sgn, Published5.IsCoherentOrientation (diagonalEnds d) sgn := by
  classical
  obtain ⟨s, hs, hall, hsph⟩ := exists_isSignSystem_splicing d
  let sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ := fun S f =>
    if h : ∃ x : (Fin d → ℝ) × (Fin d → ℝ), IsPotential x.1 x.2 S then
      s h.choose.1 h.choose.2 S f else 1
  have hsgn : ∀ {a b S}, IsPotential a b S → sgn S = s a b S := fun {a b S} hS => funext fun f => by
    have h : ∃ x : (Fin d → ℝ) × (Fin d → ℝ), IsPotential x.1 x.2 S := ⟨(a, b), hS⟩
    obtain ⟨e₁, e₂⟩ := isPotential_unique h.choose_spec hS
    simp only [sgn, dif_pos h, e₁, e₂]
  refine ⟨sgn, isCoherentOrientation_of_isSignSystem ⟨fun a b ha hb => ?_,
    fun a b ha hb S f t hS hf => ?_, fun a b ha hb S f k hS hf => ?_,
    fun a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf' => ?_⟩ (fun a b ha hb S f m hS hf => ?_)
    fun a b a' b' ha hb ha' hb' B B' M q v f Q hB hB' => ?_⟩
  · have h := hs.isModelSign a b ha hb
    refine ⟨fun S f hS hf => ?_, fun S f g hS hf hg => ?_, fun S f g σ hS hc hf hg hσ => ?_⟩
    · rw [hsgn hS]
      exact h.eq_one_or S f hS hf
    · rw [hsgn hS]
      exact h.mul_relSign S f g hS hf hg
    · rw [hsgn (hS 0 ⟨le_rfl, zero_le_one⟩), hsgn (hS 1 ⟨zero_le_one, le_rfl⟩)]
      exact h.transport S f g σ hS hc hf hg hσ
  · rw [hsgn hS, hsgn (hS.translate t)]
    exact hs.translate a b ha hb S f t hS hf
  · rw [hsgn hS, hsgn (hS.turn k)]
    exact hs.turn a b ha hb S f k hS hf
  · obtain ⟨T₀, hT₀⟩ := hs.glue a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf'
    refine ⟨max T₀ (|R| + 1), fun T hT => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hT
    rw [hsgn hS, hsgn hS', hsgn (hS.glue hR hS' hR' (by linarith : |R| < T))]
    exact hT₀ T hT.1
  · show sgn _ _ = sgn S f
    rw [hsgn hS, hsgn (isPotential_rotate hS _)]
    exact hall a b ha hb S f m hS hf
  · beta_reduce
    rw [hsgn hB, hsgn hB']
    exact hsph a b a' b' ha hb ha' hb' B B' M q v f Q hB hB'

end Links5
