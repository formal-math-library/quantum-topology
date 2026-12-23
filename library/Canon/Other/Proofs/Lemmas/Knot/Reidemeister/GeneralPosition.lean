import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Degenerations
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Jets

/-!
# General position of a moving link

The excluded degenerations each pose more equations on the jets than the time and the points have
freedom, so almost every small perturbation avoids all of them. A moving link that is generic at
both ends can therefore be replaced by one in general position with the same ends.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped ContDiff

namespace Canon

namespace CurveFamily

variable (F : CurveFamily) {k q n : ℕ} {m : ℕ}

lemma isClosed_setOf_sameParam {X : Type*} [TopologicalSpace X] {m : ℕ} (i j : Fin m)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | SameParam (i, f x) (j, g x)} := by
  by_cases h : i = j
  · have : {x | SameParam (i, f x) (j, g x)} = (fun x => g x - f x) ⁻¹' range ((↑) : ℤ → ℝ) := by
      ext x
      simp only [SameParam, h, true_and, Set.mem_ofPred_eq, mem_preimage, mem_range]
      exact exists_congr fun m => ⟨fun e => by linarith, fun e => by linarith⟩
    rw [this]
    exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (hg.sub hf)
  · simp [SameParam, h]

/-- Few perturbations fail to avoid given equations that outnumber the unknowns. -/
theorem dimH_setOf_not_avoids {f : Fin m → ℝ × ℝ → ℝ × ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    [Nonempty (Fin m)] {E : Equations k q n} (hk₀ : 0 < k)
    (hk : k ≤ 6) (hE : ∀ r J, ContDiff ℝ 1 fun μ => E μ r J)
    (hsurj : ∀ μ (y : Fin n → ℝ × ℝ), ∃ J, ∀ r, E μ r J = y r) (hdim : 1 + k + q < 2 * n) :
    dimH {p : PerturbCoefficients m | ¬ Avoids (perturbPlane f p) E} < finrank ℝ (PerturbCoefficients m) := by
  let X := ℝ × (Fin k → ℝ) × (Fin q → ℝ)
  let U : (Fin k → Fin m) → Set X := fun i =>
    {x | x.1 ∈ Ioo (0 : ℝ) 1} ∩
      ⋂ l, ⋂ l', {x | l < l' → ¬ SameParam (i l, x.2.1 l) (i l', x.2.1 l')}
  have hU : ∀ i, IsOpen (U i) := fun i => by
    refine (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun l' => ?_)
    by_cases hl : l < l'
    · simp only [hl, true_implies]
      exact (isClosed_setOf_sameParam (i l) (i l') (f := fun x : X => x.2.1 l)
        (g := fun x : X => x.2.1 l') (by fun_prop) (by fun_prop)).isOpen_compl
    · simp [hl]
  have hne : ∀ i, ∀ x ∈ U i, ∀ l l', l ≠ l' → ¬ SameParam (i l, x.2.1 l) (i l', x.2.1 l') :=
    fun i x hx l l' h hs => h.lt_or_gt.elim (fun h => mem_iInter.1 (mem_iInter.1 hx.2 l) l' h hs)
      (fun h => mem_iInter.1 (mem_iInter.1 hx.2 l') l h hs.symm)
  let L : X → Jets k →L[ℝ] Fin n → ℝ × ℝ := fun x => ContinuousLinearMap.pi (E x.2.2)
  have hL : ContDiff ℝ 1 L := contDiff_clm_apply_iff.2 fun J => contDiff_pi.2 fun r =>
    (hE r J).comp (contDiff_snd.comp contDiff_snd)
  have hlt : ∀ i, dimH {p : PerturbCoefficients m | ∃ x ∈ U i,
      L x (fun l => planeJet (perturbPlane f p (i l)) (x.1, x.2.1 l)) = 0} <
        finrank ℝ (PerturbCoefficients m) := fun i => by
    refine dimH_setOf_exists_planeJet_lt hf hk₀ hk i (hU i) contDiff_fst.contDiffOn
      (contDiff_fst.comp contDiff_snd).contDiffOn (fun x hx => hx.1) (hne i) hL.contDiffOn
      (fun x _ y => ?_) ?_
    · obtain ⟨J, hJ⟩ := hsurj x.2.2 y
      exact ⟨J, funext hJ⟩
    · simp only [X, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self,
        smul_eq_mul]
      omega
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => dimH {p : PerturbCoefficients m | ∃ x ∈ U i,
    L x (fun l => planeJet (perturbPlane f p (i l)) (x.1, x.2.1 l)) = 0}
  refine lt_of_le_of_lt ?_ (hlt i₀)
  refine le_trans (dimH_mono fun p hp => ?_) ((dimH_iUnion _).trans_le (iSup_le hi₀))
  simp only [Avoids, not_forall, Set.mem_ofPred_eq] at hp
  obtain ⟨τ, hτ, pts, hpts, μ, hμ⟩ := hp
  exact mem_iUnion.2 ⟨fun l => (pts l).1, (τ, fun l => (pts l).2, μ),
    ⟨hτ, mem_iInter.2 fun l => mem_iInter.2 fun l' => hpts l l'⟩,
    funext fun r => not_not.1 fun hr => hμ ⟨r, hr⟩⟩

/-- A property of systems of equations on jets that holds whenever they are onto, depend smoothly
on the further unknowns and outnumber the time, the points and those unknowns holds for all the
excluded degenerations. -/
theorem forall_degenerations {P : ∀ {k q n : ℕ}, Equations k q n → Prop}
    (h : ∀ (k q n : ℕ) (E : Equations k q n), 0 < k → k ≤ 6 → 1 + k + q < 2 * n →
      (∀ μ (y : Fin n → ℝ × ℝ), ∃ J, ∀ r, E μ r J = y r) →
      (∀ r J, ContDiff ℝ 1 fun μ => E μ r J) → P E) :
    P CurveFamily.flatCusp ∧ P degenerateCusp ∧ P slowCusp ∧ P cuspOnBranch ∧ P twoCusps ∧
      P cuspWithTangency ∧ P cuspWithTriple ∧ P osculation ∧ P slowTangency ∧ P tangencyOnBranch ∧
      P twoTangencies ∧ P tangencyWithTriple ∧ P CurveFamily.quadruplePoint ∧ P twoTriples ∧
      P slowTriple := by
  have h1 := h 1 0 2 CurveFamily.flatCusp (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![0, y 0, y 1, 0, 0, 0]], by simp [Fin.forall_fin_two, flatCusp]⟩)
    (fun r J => by fin_cases r <;> simp [flatCusp] <;> fun_prop)
  have h2 := h 1 1 2 degenerateCusp (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![0, y 0, 0, y 1, 0, 0]], by simp [Fin.forall_fin_two, degenerateCusp]⟩)
    (fun r J => by fin_cases r <;> simp [degenerateCusp] <;> fun_prop)
  have h3 := h 1 1 2 slowCusp (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![0, y 0, 0, 0, 0, y 1]], by simp [Fin.forall_fin_two, slowCusp]⟩)
    (fun r J => by fin_cases r <;> simp [slowCusp] <;> fun_prop)
  have h4 := h 2 0 2 cuspOnBranch (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![0, y 0, 0, 0, 0, 0], ![y 1, 0, 0, 0, 0, 0]],
      by simp [Fin.forall_fin_two, cuspOnBranch]⟩)
    (fun r J => by fin_cases r <;> simp [cuspOnBranch] <;> fun_prop)
  have h5 := h 2 0 2 twoCusps (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![0, y 0, 0, 0, 0, 0], ![0, y 1, 0, 0, 0, 0]],
      by simp [Fin.forall_fin_two, twoCusps]⟩)
    (fun r J => by fin_cases r <;> simp [twoCusps] <;> fun_prop)
  have h6 := h 3 1 3 cuspWithTangency (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![0, y 0, 0, 0, 0, 0], ![y 1, y 2, 0, 0, 0, 0], 0],
      by simp [Fin.forall_fin_succ, cuspWithTangency]⟩)
    (fun r J => by fin_cases r <;> simp [cuspWithTangency] <;> fun_prop)
  have h7 := h 4 0 3 cuspWithTriple (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![0, y 0, 0, 0, 0, 0], 0, ![y 1, 0, 0, 0, 0, 0], ![y 2, 0, 0, 0, 0, 0]],
      by simp [Fin.forall_fin_succ, cuspWithTriple]⟩)
    (fun r J => by fin_cases r <;> simp [cuspWithTriple] <;> fun_prop)
  have h8 := h 2 2 3 osculation (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![y 0, y 1, y 2, 0, 0, 0], 0], by simp [Fin.forall_fin_succ, osculation]⟩)
    (fun r J => by fin_cases r <;> simp [osculation] <;> fun_prop)
  have h9 := h 2 2 3 slowTangency (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![y 0, y 1, 0, 0, y 2, 0], 0], by simp [Fin.forall_fin_succ, slowTangency]⟩)
    (fun r J => by fin_cases r <;> simp [slowTangency] <;> fun_prop)
  have h10 := h 3 1 3 tangencyOnBranch (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![y 0, y 1, 0, 0, 0, 0], 0, ![y 2, 0, 0, 0, 0, 0]],
      by simp [Fin.forall_fin_succ, tangencyOnBranch]⟩)
    (fun r J => by fin_cases r <;> simp [tangencyOnBranch] <;> fun_prop)
  have h11 := h 4 2 4 twoTangencies (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![y 0, y 1, 0, 0, 0, 0], 0, ![y 2, y 3, 0, 0, 0, 0], 0],
      by simp [Fin.forall_fin_succ, twoTangencies]⟩)
    (fun r J => by fin_cases r <;> simp [twoTangencies] <;> fun_prop)
  have h12 := h 5 1 4 tangencyWithTriple (by simp) (by simp) (by simp)
    (fun μ y => ⟨![![y 0, y 1, 0, 0, 0, 0], 0, 0, ![y 2, 0, 0, 0, 0, 0], ![y 3, 0, 0, 0, 0, 0]],
      by simp [Fin.forall_fin_succ, tangencyWithTriple]⟩)
    (fun r J => by fin_cases r <;> simp [tangencyWithTriple] <;> fun_prop)
  have h13 := h 4 0 3 CurveFamily.quadruplePoint (by simp) (by simp) (by simp)
    (fun μ y => ⟨![0, ![y 0, 0, 0, 0, 0, 0], ![y 1, 0, 0, 0, 0, 0], ![y 2, 0, 0, 0, 0, 0]],
      by simp [Fin.forall_fin_succ, quadruplePoint]⟩)
    (fun r J => by fin_cases r <;> simp [quadruplePoint] <;> fun_prop)
  have h14 := h 6 0 4 twoTriples (by simp) (by simp) (by simp)
    (fun μ y => ⟨![0, ![y 0, 0, 0, 0, 0, 0], ![y 1, 0, 0, 0, 0, 0], 0, ![y 2, 0, 0, 0, 0, 0],
      ![y 3, 0, 0, 0, 0, 0]], by simp [Fin.forall_fin_succ, twoTriples]⟩)
    (fun r J => by fin_cases r <;> simp [twoTriples] <;> fun_prop)
  have h15 := h 3 3 4 slowTriple (by simp) (by simp) (by simp)
    (fun μ y => ⟨![0, ![y 0, 0, 0, 0, y 2, 0], ![y 1, 0, 0, 0, y 3, 0]],
      by simp [Fin.forall_fin_succ, slowTriple]⟩)
    (fun r J => by fin_cases r <;> simp [slowTriple] <;> fun_prop)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- Few perturbations have one of the excluded degenerations. -/
theorem dimH_setOf_not_isNondegenerate {f : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) [Nonempty (Fin m)] :
    dimH {p : PerturbCoefficients m | ¬ IsNondegenerate (perturbPlane f p)} <
      finrank ℝ (PerturbCoefficients m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    forall_degenerations (P := fun E => dimH {p : PerturbCoefficients m |
        ¬ Avoids (perturbPlane f p) E} < finrank ℝ (PerturbCoefficients m))
      fun _ _ _ _ h₀ h₁ h₂ h₃ h₄ => dimH_setOf_not_avoids hf h₀ h₁ h₄ h₃ h₂
  refine lt_of_le_of_lt (dimH_mono (fun p hp => ?_)) (((dimH_union _ _).trans_lt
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
  exact hp ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

/-- A moving link that is generic at both ends has perturbations in general position with any
property of all small perturbations. -/
theorem exists_perturb_isInGeneralPosition {P : F.Coefficients → Prop} (hP : ∀ᶠ p in 𝓝 0, P p)
    (h₀ : (F.link ⟨le_rfl, zero_le_one⟩).IsGeneric)
    (h₁ : (F.link ⟨zero_le_one, le_rfl⟩).IsGeneric) :
    ∃ (p : F.Coefficients) (h : F.IsAdmissible p), P p ∧ (F.perturb p h).IsInGeneralPosition := by
  have hev := F.eventually_isAdmissible.and hP
  obtain ⟨p, ⟨hadm, hp⟩, hnd⟩ : ∃ p, (F.IsAdmissible p ∧ P p) ∧
      IsNondegenerate (F.perturbedPlane p) := by
    rcases isEmpty_or_nonempty (Fin F.numComponents) with _ | _
    · refine ⟨0, hev.self_of_nhds, ?_⟩
      constructor <;> exact fun _ _ pts => isEmptyElim (pts 0).1
    · obtain ⟨p, hp, hp'⟩ := (dense_compl_of_dimH_lt_finrank
        (dimH_setOf_not_isNondegenerate F.contDiff_plane)).inter_open_nonempty _
        isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2 hev⟩
      exact ⟨p, interior_subset (s := {p | F.IsAdmissible p ∧ P p}) hp, not_not.1 hp'⟩
  refine ⟨p, hadm, hp, fun τ hτ => ?_⟩
  rcases eq_or_ne τ 0 with rfl | hτ₀
  · exact Or.inl (F.link_perturb_zero p hadm ▸ h₀)
  rcases eq_or_ne τ 1 with rfl | hτ₁
  · exact Or.inl (F.link_perturb_one p hadm ▸ h₁)
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1.lt_of_ne hτ₀.symm, hτ.2.lt_of_ne hτ₁⟩
  exact (IsNondegenerate.isGeneric_or_event (G := F.perturb p hadm) hnd hτ').imp id
    fun h => ⟨hτ', h⟩

/-- A moving link that is generic at both ends can be replaced by one in general position with
the same ends. -/
theorem exists_isInGeneralPosition (h₀ : (F.link ⟨le_rfl, zero_le_one⟩).IsGeneric)
    (h₁ : (F.link ⟨zero_le_one, le_rfl⟩).IsGeneric) :
    ∃ G : CurveFamily, G.IsInGeneralPosition ∧
      G.link ⟨le_rfl, zero_le_one⟩ = F.link ⟨le_rfl, zero_le_one⟩ ∧
      G.link ⟨zero_le_one, le_rfl⟩ = F.link ⟨zero_le_one, le_rfl⟩ :=
  let ⟨p, hadm, _, hG⟩ := F.exists_perturb_isInGeneralPosition
    (P := fun _ => True) (Filter.Eventually.of_forall fun _ => trivial) h₀ h₁
  ⟨F.perturb p hadm, hG, F.link_perturb_zero p hadm, F.link_perturb_one p hadm⟩

end CurveFamily

end Canon
