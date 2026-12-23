/-
Ambient isotopy of links with arcs, relative to the end points, implies isotopy.
-/
import Canon.Lemmas.Links3.ProperLink.Isotopy
import Canon.Lemmas.Clasper.ArcReparam

/-!
# Ambient isotopy implies isotopy

Two links of a pattern are equivalent in the sense of `Clasper.Link.Equivalent` when an ambient
isotopy relative to the end points carries one onto the other up to changes of parameter of the
components.  The ambient isotopy moves the link through links, and the changes of parameter are
joined to the identity through changes of parameter, so that equivalent links are isotopic
(`Published3.ProperLink.isotopic_of_equivalent`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published3.ProperLink

/-! ### Changes of parameter of the interval -/

/-- A smooth function on the line that restricts to an increasing change of parameter of the
interval `[0, 1]` with positive speed. -/
structure IsParamChange (g : ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- It fixes the left end. -/
  zero : g 0 = 0
  /-- It fixes the right end. -/
  one : g 1 = 1
  /-- It has positive derivative on the interval. -/
  deriv_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv g t

namespace IsParamChange

variable {g : ℝ → ℝ}

/-- A change of parameter is strictly increasing on the interval. -/
theorem strictMonoOn (hg : IsParamChange g) : StrictMonoOn g (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg.contDiff.continuous.continuousOn fun t ht =>
    hg.deriv_pos t (interior_subset ht)

/-- A change of parameter maps the interval to itself. -/
theorem mem_Icc (hg : IsParamChange g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ∈ Icc (0 : ℝ) 1 :=
  ⟨hg.zero ▸ hg.strictMonoOn.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
    hg.one ▸ hg.strictMonoOn.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩

/-- The map of the interval given by a change of parameter. -/
def toIcc (hg : IsParamChange g) (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 := ⟨g t, hg.mem_Icc t.2⟩

/-- The map of the interval given by a change of parameter is smooth. -/
theorem contMDiff_toIcc (hg : IsParamChange g) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ hg.toIcc :=
  contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨(hg.contDiff.continuous.comp continuous_subtype_val).subtype_mk _,
      hg.contDiff.contMDiff.comp contMDiff_subtypeVal_Icc⟩

/-- The identity is a change of parameter. -/
theorem id : IsParamChange fun t : ℝ => t :=
  ⟨contDiff_id, rfl, rfl, fun t _ => by simp⟩

/-- Convex combinations of changes of parameter are changes of parameter. -/
theorem convex {g' : ℝ → ℝ} (hg : IsParamChange g) (hg' : IsParamChange g') {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : IsParamChange fun t => (1 - s) * g t + s * g' t where
  contDiff := (contDiff_const.mul hg.contDiff).add (contDiff_const.mul hg'.contDiff)
  zero := by rw [hg.zero, hg'.zero]; ring
  one := by rw [hg.one, hg'.one]; ring
  deriv_pos t ht := by
    have hd : HasDerivAt (fun t => (1 - s) * g t + s * g' t)
        ((1 - s) * deriv g t + s * deriv g' t) t :=
      ((hg.contDiff.differentiable (by simp) t).hasDerivAt.const_mul _).add
        ((hg'.contDiff.differentiable (by simp) t).hasDerivAt.const_mul _)
    rw [hd.deriv]
    have hp := hg.deriv_pos t ht
    have hp' := hg'.deriv_pos t ht
    rcases h1.lt_or_eq with h | h
    · have := mul_nonneg h0 hp'.le
      have := mul_pos (sub_pos.2 h) hp
      linarith
    · rw [h]
      linarith

/-- A diffeomorphism of the interval that fixes `0` is the restriction of a change of
parameter. -/
theorem exists_eq_of_diffeomorph {φ : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1}
    (h0 : φ (0 : unitInterval) = (0 : unitInterval)) :
    ∃ g : ℝ → ℝ, IsParamChange g ∧ ∀ t : Icc (0 : ℝ) 1, g t = φ t := by
  have hsm : ContDiffOn ℝ ∞ (fun t : ℝ => (φ (projIcc 0 1 zero_le_one t) : ℝ)) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_subtypeVal_Icc.comp φ.contMDiff).comp_contMDiffOn
      (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)))
  obtain ⟨g, hg, hgφ⟩ := Clasper.exists_contDiff_eqOn_Icc zero_lt_one hsm
  have heq : ∀ t : Icc (0 : ℝ) 1, (φ t : ℝ) = g t := fun t => by
    rw [hgφ t.2]
    simp only [projIcc_val]
  have hg0 : g 0 = 0 := by
    have h := heq (0 : unitInterval)
    rw [h0] at h
    exact h.symm
  have hg1 : g 1 = 1 := by
    have h := heq (1 : unitInterval)
    rw [Clasper.diffeomorph_Icc_apply_one h0] at h
    exact h.symm
  have hinj : InjOn g (Icc 0 1) := fun s hs t ht hst => by
    have h1 : φ ⟨s, hs⟩ = φ ⟨t, ht⟩ := Subtype.ext (by rw [heq, heq]; exact hst)
    exact congrArg Subtype.val (φ.injective h1)
  have hmono : StrictMonoOn g (Icc 0 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hg0, hg1]; exact zero_le_one)
      hg.continuous.continuousOn hinj
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  refine ⟨g, ⟨hg, hg0, hg1, fun t ht => lt_of_le_of_ne ?_ fun h => ?_⟩, fun t => (heq t).symm⟩
  · rw [← (hdiff t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact hmono.monotoneOn.derivWithin_nonneg
  · have h1 : mfderiv (𝓡∂ 1) (𝓡∂ 1) φ ⟨t, ht⟩ = 0 :=
      Clasper.mfderiv_Icc_eq_zero_of_deriv_eq_zero (φ.contMDiff.mdifferentiableAt (by simp)) heq
        (hdiff t) h.symm
    have h3 : Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) φ ⟨t, ht⟩) :=
      (φ.mfderivToContinuousLinearEquiv (by simp) ⟨t, ht⟩).injective
    have h4 := mfderiv_subtypeVal_Icc_one (⟨t, ht⟩ : Icc (0 : ℝ) 1)
    have h5 : (1 : TangentSpace (𝓡∂ 1) (⟨t, ht⟩ : Icc (0 : ℝ) 1)) = 0 := h3 (by rw [h1]; rfl)
    rw [h5, map_zero] at h4
    exact zero_ne_one (α := ℝ) h4

end IsParamChange

/-! ### Moved links -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- The differential of an arc followed by a change of parameter does not vanish where the
differentials of both do not vanish. -/
theorem mfderiv_comp_toIcc_ne_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {α : Icc (0 : ℝ) 1 → N} {g : ℝ → ℝ}
    (hg : IsParamChange g) {t : Icc (0 : ℝ) 1} (hα : MDifferentiableAt (𝓡∂ 1) J α (hg.toIcc t))
    (hne : mfderiv (𝓡∂ 1) J α (hg.toIcc t) ≠ 0) :
    mfderiv (𝓡∂ 1) J (fun s => α (hg.toIcc s)) t ≠ 0 := by
  have hgd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) hg.toIcc t :=
    hg.contMDiff_toIcc.mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡∂ 1) J (fun s => α (hg.toIcc s)) t =
      (mfderiv (𝓡∂ 1) J α (hg.toIcc t)).comp (mfderiv (𝓡∂ 1) (𝓡∂ 1) hg.toIcc t) :=
    mfderiv_comp t hα hgd
  have hone : (1 : TangentSpace (𝓡∂ 1) (hg.toIcc t)) ≠ 0 := by
    intro h'
    have h2 := mfderiv_subtypeVal_Icc_one (hg.toIcc t)
    rw [h', map_zero] at h2
    exact (zero_ne_one : (0 : ℝ) ≠ 1) h2
  have hfin : Module.finrank ℝ (TangentSpace (𝓡∂ 1) (hg.toIcc t)) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hfin hone
    (mfderiv (𝓡∂ 1) (𝓡∂ 1) hg.toIcc t (1 : TangentSpace (𝓡∂ 1) t))
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (hg.toIcc t) :=
      contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) (by simp)
    have h1 := mfderiv_comp t hval hgd
    have h2 := Clasper.mfderiv_comp_subtypeVal_Icc_one t (hg.contDiff.differentiable (by simp) t)
    have e : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ hg.toIcc = fun s : Icc (0 : ℝ) 1 => g s := rfl
    rw [← e, h1] at h2
    have h3 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (hg.toIcc t)
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) hg.toIcc t (1 : TangentSpace (𝓡∂ 1) t)) = deriv g t := h2
    rw [← hr, zero_smul, map_zero] at h3
    exact (hg.deriv_pos t t.2).ne h3
  intro h0
  apply hne
  refine Clasper.eq_zero_of_apply_one_Icc_eq_zero (F := TangentSpace J (α (hg.toIcc t))) _ _ ?_
  have h1 : (mfderiv (𝓡∂ 1) J α (hg.toIcc t))
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) hg.toIcc t (1 : TangentSpace (𝓡∂ 1) t)) = 0 := by
    have h2 := congrArg (fun A => A (1 : TangentSpace (𝓡∂ 1) t)) (hcomp.symm.trans h0)
    exact h2
  rw [← hr, map_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left hr0

/-- The link `γ` moved by a diffeomorphism `ψ` of the manifold that fixes the end points, after
changes of parameter `g i` of its arcs and with new parameters `L'` of its circles. -/
def moved (γ : Clasper.Link I M P c) (ψ : M ≃ₘ⟮I, I⟯ M) (hψ : ∀ e, ψ (P e) = P e)
    {g : Fin a → ℝ → ℝ} (hg : ∀ i, IsParamChange (g i)) (L' : Knot.Link I M c)
    (hL' : ∀ j s, ∃ s', L' j s = ψ (γ.toFun j s')) : Clasper.Link I M P c where
  toLink := L'
  arc i t := ψ (γ.arc i ((hg i).toIcc t))
  arc_zero' i := by
    have h : (hg i).toIcc (0 : unitInterval) = (0 : unitInterval) := Subtype.ext (hg i).zero
    rw [h, γ.arc_zero, hψ]
  arc_one' i := by
    have h : (hg i).toIcc (1 : unitInterval) = (1 : unitInterval) := Subtype.ext (hg i).one
    rw [h, γ.arc_one, hψ]
  arc_contMDiff' i := ψ.contMDiff.comp ((γ.arc_contMDiff i).comp (hg i).contMDiff_toIcc)
  arc_mfderiv_ne_zero' i t := by
    refine mfderiv_comp_toIcc_ne_zero (α := fun s => ψ (γ.arc i s)) (hg i)
      ((ψ.contMDiff.comp (γ.arc_contMDiff i)).mdifferentiableAt (by simp)) fun h0 => ?_
    have h1 := mfderiv_comp ((hg i).toIcc t) (ψ.mdifferentiable (by simp) _)
      ((γ.arc_contMDiff i).mdifferentiableAt (by simp) (x := (hg i).toIcc t))
    apply γ.arc_mfderiv_ne_zero i ((hg i).toIcc t)
    ext v
    apply (ψ.mfderivToContinuousLinearEquiv (by simp) (γ.arc i ((hg i).toIcc t))).injective
    have h2 := congrArg (fun A => A v) (h1.symm.trans h0)
    exact h2.trans (map_zero _).symm
  arc_injective' i i' t t' h := by
    obtain ⟨rfl, h1⟩ := γ.arc_injective (ψ.injective h)
    exact ⟨rfl, Subtype.ext ((hg i).strictMonoOn.injOn t.2 t'.2 (congrArg Subtype.val h1))⟩
  arc_ne_circle' i t j s h := by
    obtain ⟨s', hs'⟩ := hL' j s
    exact γ.arc_ne_circle i _ j s' (ψ.injective (h.trans hs'))
  arc_mem_boundary_iff' i t := by
    have hmono := (hg i).strictMonoOn.injOn
    rw [← mem_preimage (f := ψ), ψ.preimage_boundary (by simp), γ.arc_mem_boundary_iff]
    refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
    · exact hmono t.2 (left_mem_Icc.2 zero_le_one) (h.trans (hg i).zero.symm)
    · exact (congrArg (g i) h).trans (hg i).zero
    · exact hmono t.2 (right_mem_Icc.2 zero_le_one) (h.trans (hg i).one.symm)
    · exact (congrArg (g i) h).trans (hg i).one
  arc_transverse' i t ht := by
    have ht' : (((hg i).toIcc t : Icc (0 : ℝ) 1) : ℝ) = 0 ∨
        (((hg i).toIcc t : Icc (0 : ℝ) 1) : ℝ) = 1 :=
      ht.imp (fun h => (congrArg (g i) h).trans (hg i).zero)
        fun h => (congrArg (g i) h).trans (hg i).one
    obtain ⟨f, hf, hfb, hfd⟩ := γ.arc_transverse' i ((hg i).toIcc t) ht'
    refine ⟨fun x => f (ψ.symm x), hf.comp ψ.symm.contMDiff, fun x hx => hfb _ ?_, ?_⟩
    · rwa [← mem_preimage (f := ψ.symm), ψ.symm.preimage_boundary (by simp)]
    · have key : ∀ F : Icc (0 : ℝ) 1 → ℝ, F = (fun s => f (γ.arc i ((hg i).toIcc s))) →
          mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) F t ≠ 0 := by
        rintro _ rfl
        exact mfderiv_comp_toIcc_ne_zero (α := fun s => f (γ.arc i s)) (hg i)
          ((hf.comp (γ.arc_contMDiff i)).mdifferentiableAt (by simp)) hfd
      exact key _ (funext fun s => congrArg f (ψ.symm_apply_apply _))
  circle_mem_interior' j s := by
    obtain ⟨s', hs'⟩ := hL' j s
    rw [hs', ← ModelWithCorners.compl_boundary, mem_compl_iff, ← mem_preimage (f := ψ),
      ψ.preimage_boundary (by simp), ← mem_compl_iff, ModelWithCorners.compl_boundary]
    exact γ.circle_mem_interior j s'

/-- Links related by an ambient isotopy relative to the end points are isotopic: the ambient
isotopy moves the link through links of the pattern, while the changes of parameter of its
components are joined to the identity. -/
theorem isotopic_of_equivalent {γ γ' : Clasper.Link I M P c} (h : γ.Equivalent γ') :
    Isotopic γ γ' := by
  obtain ⟨ψ, hψ, hψ0, hfix, harc, hcirc⟩ := h
  have harc' : ∀ i, ∃ g : ℝ → ℝ, IsParamChange g ∧
      ∀ (hg : IsParamChange g) (t : Icc (0 : ℝ) 1), γ'.arc i t = ψ 1 (γ.arc i (hg.toIcc t)) := by
    intro i
    obtain ⟨φ, hφ0, hφ⟩ := harc i
    obtain ⟨g, hg, hgφ⟩ := IsParamChange.exists_eq_of_diffeomorph hφ0
    refine ⟨g, hg, fun hg t => ?_⟩
    rw [hφ]
    exact congrArg (fun x => ψ 1 (γ.arc i x)) (Subtype.ext (hgφ t).symm)
  choose g hg hgarc using harc'
  choose φ hφper hφ using hcirc
  have hφd : ∀ j, ContDiff ℝ ∞ (φ j) := fun j => contMDiff_iff_contDiff.1 (φ j).contMDiff
  have := γ.isManifold
  have := γ.t2Space
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- the changes of parameter at the time `u`
  have hρ : ∀ (u : ℝ) (i : Fin a), IsParamChange fun t =>
      (1 - Real.smoothTransition u) * t + Real.smoothTransition u * g i t := fun u i =>
    IsParamChange.id.convex (hg i) (Real.smoothTransition.nonneg u)
      (Real.smoothTransition.le_one u)
  have hχ : ∀ (u : ℝ) (j : Fin c), ContDiff ℝ ∞ fun t : ℝ =>
      (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ j t := fun u j =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφd j))
  have hχpos : ∀ (u : ℝ) (j : Fin c) (t : ℝ), 0 < deriv (fun t : ℝ =>
      (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ j t) t := by
    intro u j t
    have hd : HasDerivAt (fun t : ℝ =>
        (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ j t)
        ((1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * deriv (φ j) t) t :=
      ((hasDerivAt_id t).const_mul _).add
        ((((hφd j).differentiable (by simp)).differentiableAt).hasDerivAt.const_mul _)
    rw [hd.deriv]
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have hp := Clasper.deriv_pos_of_diffeomorph_of_add_two_pi (φ j) (hφper j) t
    rcases h1.lt_or_eq with h | h
    · have : 0 ≤ Real.smoothTransition u * deriv (φ j) t := mul_nonneg h0 hp.le
      linarith
    · rw [h]
      linarith
  have hχper : ∀ (u : ℝ) (j : Fin c) (t : ℝ),
      (1 - Real.smoothTransition u) * (t + 2 * Real.pi) +
        Real.smoothTransition u * φ j (t + 2 * Real.pi) =
      (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ j t + 2 * Real.pi := by
    intro u j t
    rw [hφper]
    ring
  have hψd : ∀ u x, Function.Injective (mfderiv I I (ψ u) x) := fun u x =>
    ((ψ u).mfderivToContinuousLinearEquiv (by simp) x).injective
  refine ⟨fun u => moved γ (ψ u) (hfix u) (hρ u)
    ((γ.toLink.reparam _ (hχ u) (hχpos u) (hχper u)).map (ψ u) (ψ u).contMDiff (ψ u).injective
      (hψd u)) fun j s => ⟨_, rfl⟩, ⟨fun i => ?_, fun j => ?_⟩, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓡∂ 1) ∞ fun p : ℝ × Icc (0 : ℝ) 1 =>
        (hρ p.1 i).toIcc p.2 := by
      have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Icc (0 : ℝ) 1 =>
          (1 - Real.smoothTransition p.1) * (p.2 : ℝ) + Real.smoothTransition p.1 * g i p.2 := by
        have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
            (1 - Real.smoothTransition q.1) * q.2 + Real.smoothTransition q.1 * g i q.2 :=
          ((contDiff_const.sub (hst.comp contDiff_fst)).mul contDiff_snd).add
            ((hst.comp contDiff_fst).mul ((hg i).contDiff.comp contDiff_snd))
        exact hc.contMDiff.comp
          (contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
      exact contMDiff_iff_comp_subtypeVal_Icc.2 ⟨hs.continuous.subtype_mk _, hs⟩
    exact hψ.comp (contMDiff_fst.prodMk ((γ.arc_contMDiff i).comp h1))
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ =>
        (1 - Real.smoothTransition p.1) * p.2 + Real.smoothTransition p.1 * φ j p.2 := by
      have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          (1 - Real.smoothTransition q.1) * q.2 + Real.smoothTransition q.1 * φ j q.2 :=
        ((contDiff_const.sub (hst.comp contDiff_fst)).mul contDiff_snd).add
          ((hst.comp contDiff_fst).mul ((hφd j).comp contDiff_snd))
      exact hc.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
    exact hψ.comp (contMDiff_fst.prodMk ((γ.toLink.contMDiff j).comp h1))
  · refine Clasper.Link.ext (fun i t => ?_) fun j s => ?_
    · change ψ 0 (γ.arc i ((hρ 0 i).toIcc t)) = γ.arc i t
      have h1 : (hρ 0 i).toIcc t = t := Subtype.ext (by
        change (1 - Real.smoothTransition 0) * (t : ℝ) + Real.smoothTransition 0 * g i t = t
        simp [Real.smoothTransition.zero])
      rw [h1, hψ0]
      rfl
    · change ψ 0 (γ.toFun j ((1 - Real.smoothTransition 0) * s + Real.smoothTransition 0 * φ j s)) =
        γ.toFun j s
      rw [hψ0]
      simp [Real.smoothTransition.zero]
  · refine Clasper.Link.ext (fun i t => ?_) fun j s => ?_
    · change ψ 1 (γ.arc i ((hρ 1 i).toIcc t)) = γ'.arc i t
      have h1 : (hρ 1 i).toIcc t = (hg i).toIcc t := Subtype.ext (by
        change (1 - Real.smoothTransition 1) * (t : ℝ) + Real.smoothTransition 1 * g i t = g i t
        simp [Real.smoothTransition.one])
      rw [h1, hgarc i (hg i)]
    · change ψ 1 (γ.toFun j ((1 - Real.smoothTransition 1) * s + Real.smoothTransition 1 * φ j s)) =
        γ'.toFun j s
      rw [hφ]
      simp [Real.smoothTransition.one]

end Published3.ProperLink
