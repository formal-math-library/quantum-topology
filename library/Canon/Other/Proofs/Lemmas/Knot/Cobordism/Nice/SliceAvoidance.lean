import Canon.Other.Proofs.Lemmas.Analysis.JetAvoidance
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.OfFine
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.GeneralPosition

/-!
# Horizontal displacements in general position

A weighted polynomial displacement of space-time that keeps the times moves the pictures of a
moving link of slices. For few coefficients one of the degenerations excluded by general position
occurs at an inner time where the weight does not vanish.

## Main results

* `LinkCobordism.IsSliceFamily.dimH_setOf_not_isNondegenerate_lt`.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped ContDiff

namespace Canon

open SurfaceJet

/-- A weighted polynomial vector field with no component along the time. -/
def horizontalField (w : SpaceTime → ℝ) {n : ℕ} (α : JetCoefficients SpaceTime n)
    (p : SpaceTime) : SpaceTime :=
  (w p • (polyField α p).1, 0)

/-- The horizontal fields depend smoothly on coefficients and point. -/
theorem contDiff_horizontalField {w : SpaceTime → ℝ} (hw : ContDiff ℝ ∞ w) (n : ℕ) :
    ContDiff ℝ ∞ fun q : JetCoefficients SpaceTime n × SpaceTime => horizontalField w q.1 q.2 :=
  ((hw.comp contDiff_snd).smul (contDiff_polyField (E := SpaceTime) n).fst).prodMk contDiff_const

/-- The jet of a moving plane curve at a point is read off the jet of the translated germ. -/
theorem planeJet_eq_surfaceJet {f : ℝ × ℝ → ℝ × ℝ} (z : ℝ × ℝ) :
    planeJet f z = fun s => surfaceJet (fun y => f (z + y)) (![0, 1, 3, 6, 2, 4] s) := by
  have hp : ∀ g : ℝ × ℝ → ℝ × ℝ,
      partialParam (fun y => g (z + y)) = fun y => partialParam g (z + y) := fun g => by
    funext y
    simp [partialParam, fderiv_comp_add_left]
  have ht : ∀ g : ℝ × ℝ → ℝ × ℝ,
      partialTime (fun y => g (z + y)) = fun y => partialTime g (z + y) := fun g => by
    funext y
    simp [partialTime, fderiv_comp_add_left]
  funext s
  fin_cases s <;> simp [planeJet, surfaceJet, hp, ht]

namespace LinkCobordism.IsSliceFamily

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {F : CurveFamily}

open CurveFamily in
/-- Few coefficients give equations that outnumber the unknowns a solution. -/
theorem dimH_setOf_not_avoids_lt (hF : T.IsSliceFamily a b F) {w : SpaceTime → ℝ}
    (hw : ContDiff ℝ ∞ w) (hne : ∀ p ∈ T.carrier, p.2 ∈ Ioo a b → w p ≠ 0) {N k q n : ℕ}
    {E : Equations k q n} (hk : k ≤ N) (hE : ∀ r J, ContDiff ℝ 1 fun μ => E μ r J)
    (hsurj : ∀ μ (y : Fin n → ℝ × ℝ), ∃ J, ∀ r, E μ r J = y r) (hdim : 1 + k + q < 2 * n) :
    dimH {α : JetCoefficients SpaceTime N | ¬ Avoids (fun i z =>
      shadowPoint (F.spaceTimePoint a b i z + horizontalField w α (F.spaceTimePoint a b i z))) E} <
      finrank ℝ (JetCoefficients SpaceTime N) := by
  let X := ℝ × (Fin k → ℝ) × (Fin q → ℝ)
  let P : (Fin k → Fin F.numComponents) → Fin k → X → SpaceTime := fun i l x =>
    F.spaceTimePoint a b (i l) (x.1, x.2.1 l)
  let U : (Fin k → Fin F.numComponents) → Set X := fun i =>
    {x | x.1 ∈ Ioo (0 : ℝ) 1} ∩ ⋂ l, ⋂ l', {x | l < l' → P i l x ≠ P i l' x}
  let f : (Fin k → Fin F.numComponents) → Fin k → X × ℝ × ℝ → SpaceTime := fun i l x =>
    F.spaceTimePoint a b (i l) ((x.1.1, x.1.2.1 l) + x.2)
  have hpair : ∀ l, ContDiff ℝ ∞ fun x : X => (x.1, x.2.1 l) := fun l =>
    contDiff_fst.prodMk ((contDiff_apply ℝ ℝ l).comp contDiff_snd.fst)
  have hP : ∀ i l, Continuous (P i l) := fun i l =>
    (F.contDiff_spaceTimePoint a b (i l)).continuous.comp (hpair l).continuous
  have hU : ∀ i, IsOpen (U i) := fun i => by
    refine (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun l' => ?_)
    by_cases hl : l < l'
    · simpa only [hl, true_implies] using isOpen_ne_fun (hP i l) (hP i l')
    · simp [hl]
  let σ : Fin 6 → Fin 7 := ![0, 1, 3, 6, 2, 4]
  let read : (Fin k → Fin 7 → SpaceTime) →L[ℝ] Jets k :=
    ContinuousLinearMap.pi fun l => ContinuousLinearMap.pi fun s =>
      shadowCLM.comp ((ContinuousLinearMap.proj (σ s)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin 7 → SpaceTime) l))
  have hread : Surjective read := fun J => by
    let lift : ℝ × ℝ → SpaceTime := fun v => (!₂[v.1, v.2, 0], 0)
    refine ⟨fun l j => lift (J l (![0, 1, 4, 2, 5, 0, 3] j)), ?_⟩
    funext l s
    fin_cases s <;> simp [read, σ, lift, shadowPoint]
  let L : X → (Fin k → Fin 7 → SpaceTime) →L[ℝ] Fin n → ℝ × ℝ := fun x =>
    (ContinuousLinearMap.pi (E x.2.2)).comp read
  have hL : ContDiff ℝ 1 L := contDiff_clm_apply_iff.2 fun J => contDiff_pi.2 fun r =>
    (hE r (read J)).comp (contDiff_snd.comp contDiff_snd)
  have hlt : ∀ i, dimH {α : JetCoefficients SpaceTime N | ∃ x ∈ U i,
      L x (fun l => surfaceJet fun y => f i l (x, y) + w (f i l (x, y)) •
        polyField α (f i l (x, y))) + (0 : Fin n → ℝ × ℝ) = 0} <
      finrank ℝ (JetCoefficients SpaceTime N) := fun i => by
    refine dimH_setOf_exists_surfaceJet_lt (E := SpaceTime) (L := L) hk (hU i) (O := fun _ => univ)
      (fun _ => isOpen_univ)
      (fun _ _ _ => mem_univ _) (f := f i) (fun l => ?_) (fun x hx l => ?_) (fun x hx => ?_)
      (w := fun q => w q.2) (hw.comp contDiff_snd) (fun x hx l => ?_) hL.contDiffOn
      (fun x _ y => ?_) (b := fun _ => 0) contDiffOn_const ?_
    · exact ((F.contDiff_spaceTimePoint a b (i l)).comp
        (((hpair l).comp contDiff_fst).add contDiff_snd)).contDiffOn
    · simpa [f, fderiv_comp_add_left] using
        F.injective_fderiv_spaceTimePoint hF.1 (i l) (Ioo_subset_Icc_self hx.1) (x.2.1 l)
    · have hne' : ∀ l l', l < l' → P i l x ≠ P i l' x := fun l l' =>
        mem_iInter.1 (mem_iInter.1 hx.2 l) l'
      intro l l' h
      simp only [f, add_zero] at h
      exact le_antisymm (le_of_not_gt fun hlt => hne' l' l hlt h.symm)
        (le_of_not_gt fun hlt => hne' l l' hlt h)
    · simp only [f, add_zero]
      refine hne _ ?_ ?_
      · exact (hF.2 _ (Ioo_subset_Icc_self hx.1)).1.ge (mem_iUnion.2 ⟨i l, x.2.1 l, rfl⟩)
      · rw [F.snd_spaceTimePoint]
        constructor <;> nlinarith [hx.1.1, hx.1.2, hF.1]
    · obtain ⟨J, hJ⟩ := hsurj x.2.2 y
      obtain ⟨J', rfl⟩ := hread J
      exact ⟨J', funext hJ⟩
    · simp only [X, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self,
        smul_eq_mul]
      omega
  rcases isEmpty_or_nonempty (Fin k → Fin F.numComponents) with hempty | hnonempty
  · refine lt_of_le_of_lt (dimH_mono (t := (∅ : Set (JetCoefficients SpaceTime N))) ?_) ?_
    · intro α hα
      simp only [Avoids, not_forall, Set.mem_ofPred_eq] at hα
      obtain ⟨-, -, pts, -⟩ := hα
      exact isEmptyElim fun l => (pts l).1
    · rw [dimH_empty]
      exact_mod_cast finrank_jetCoefficients_pos (E := SpaceTime) N
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => dimH {α : JetCoefficients SpaceTime N |
    ∃ x ∈ U i, L x (fun l => surfaceJet fun y => f i l (x, y) + w (f i l (x, y)) •
      polyField α (f i l (x, y))) + (0 : Fin n → ℝ × ℝ) = 0}
  refine lt_of_le_of_lt ?_ (hlt i₀)
  refine le_trans (dimH_mono fun α hα => ?_) ((dimH_iUnion _).trans_le (iSup_le hi₀))
  simp only [Avoids, not_forall, Set.mem_ofPred_eq] at hα
  obtain ⟨τ, hτ, pts, hpts, μ, hμ⟩ := hα
  refine mem_iUnion.2 ⟨fun l => (pts l).1, (τ, fun l => (pts l).2, μ),
    ⟨hτ, mem_iInter.2 fun l => mem_iInter.2 fun l' hl h => hpts l l' hl ?_⟩, funext fun r => ?_⟩
  · exact (F.link (Ioo_subset_Icc_self hτ)).eq_imp _ _ _ _ (congrArg Prod.fst h)
  · simp only [add_zero, Pi.zero_apply]
    refine Eq.trans ?_ (not_not.1 fun hr => hμ ⟨r, hr⟩)
    refine congrArg (E μ r) (funext fun l => ?_)
    have hg : ContDiff ℝ ∞ fun y => F.spaceTimePoint a b (pts l).1 ((τ, (pts l).2) + y) :=
      (F.contDiff_spaceTimePoint a b _).comp (contDiff_const.add contDiff_id)
    rw [planeJet_eq_surfaceJet]
    funext s
    refine (congrFun (surfaceJet_clm shadowCLM
      ((hg.add ((hw.comp hg).smul ((contDiff_polyField (E := SpaceTime) N).comp
        (contDiff_const.prodMk hg)))).contDiffAt (x := 0))) _).symm.trans ?_
    refine congrFun (congrArg surfaceJet (funext fun y => ?_)) _
    simp [shadowPoint, horizontalField]

open CurveFamily in
/-- Few coefficients give the moved pictures one of the excluded degenerations at a time where
the weight does not vanish. -/
theorem dimH_setOf_not_isNondegenerate_lt (hF : T.IsSliceFamily a b F) {w : SpaceTime → ℝ}
    (hw : ContDiff ℝ ∞ w) (hne : ∀ p ∈ T.carrier, p.2 ∈ Ioo a b → w p ≠ 0) {N : ℕ} (hN : 6 ≤ N) :
    dimH {α : JetCoefficients SpaceTime N | ¬ IsNondegenerate fun i z =>
      shadowPoint (F.spaceTimePoint a b i z + horizontalField w α (F.spaceTimePoint a b i z))} <
      finrank ℝ (JetCoefficients SpaceTime N) := by
  let g : JetCoefficients SpaceTime N → Fin F.numComponents → ℝ × ℝ → ℝ × ℝ := fun α i z =>
    shadowPoint (F.spaceTimePoint a b i z + horizontalField w α (F.spaceTimePoint a b i z))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    forall_degenerations (P := fun E => dimH {α | ¬ Avoids (g α) E} <
        finrank ℝ (JetCoefficients SpaceTime N))
      fun _ _ _ _ _ h₁ h₂ h₃ h₄ => hF.dimH_setOf_not_avoids_lt hw hne (h₁.trans hN) h₄ h₃ h₂
  refine lt_of_le_of_lt (dimH_mono (fun α hα => ?_)) (((dimH_union _ _).trans_lt
    (max_lt h1 ((dimH_union _ _).trans_lt (max_lt h2 ((dimH_union _ _).trans_lt
    (max_lt h3 ((dimH_union _ _).trans_lt (max_lt h4 ((dimH_union _ _).trans_lt
    (max_lt h5 ((dimH_union _ _).trans_lt (max_lt h6 ((dimH_union _ _).trans_lt
    (max_lt h7 ((dimH_union _ _).trans_lt (max_lt h8 ((dimH_union _ _).trans_lt
    (max_lt h9 ((dimH_union _ _).trans_lt (max_lt h10 ((dimH_union _ _).trans_lt
    (max_lt h11 ((dimH_union _ _).trans_lt (max_lt h12 ((dimH_union _ _).trans_lt
    (max_lt h13 ((dimH_union _ _).trans_lt (max_lt h14 h15)))))))))))))))))))))))))))))
  by_contra hno
  simp only [mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := hno
  exact hα ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

end LinkCobordism.IsSliceFamily

end Canon
