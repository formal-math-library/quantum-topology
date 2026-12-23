import Canon.Lemmas.Soergel.Yified.Lefschetz.Algebra
import Canon.Lemmas.Soergel.Yified.TautologicalEquiv
import Canon.Lemmas.Soergel.Yified.RelationEquiv

/-!
# The Lefschetz property depends only on the braid

Twisted actions on two models of one braid give isomorphic homologies for labelled strands, by one
isomorphism that intertwines the second tautological operators of all class data. The maps are
lifted with one variable `y` for every strand, the variables are identified by the chain rule, and
the quadratic part of the operator is moved across the lift up to homotopy.

## Main results

* `Soergel.exists_quadraticPart_homotopy`.
* `Soergel.TwistedAction.exists_classEquiv_of_htpyEquiv`.
* `Soergel.isLefschetz_rouquierAction_of_mk_eq`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k]

/-- A map that intertwines anticommuting homotopies up to homotopy intertwines a quadratic form
in them up to homotopy and the terms in the commutators. -/
theorem exists_quadraticPart_homotopy {κ : Type} [Fintype κ] {V W : Type} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {D : Module.End k V} {E : Module.End k W}
    {f : V →ₗ[k] W} {P : κ → V →ₗ[k] W} {ξ s : κ → Module.End k V}
    {ξ' s' : κ → Module.End k W} (hs : ∀ b, D * ξ b + ξ b * D = s b)
    (hs' : ∀ a, E * ξ' a + ξ' a * E = s' a)
    (hP : ∀ a, ξ' a ∘ₗ f + E ∘ₗ P a = P a ∘ₗ D + f ∘ₗ ξ a)
    (hPs : ∀ a b, P a ∘ₗ s b = s' b ∘ₗ P a) (A : κ → κ → k) :
    ∃ H : V →ₗ[k] W, quadraticPart ξ' A ∘ₗ f - f ∘ₗ quadraticPart ξ A +
        ∑ j, ∑ a, (A a j - A j a) • (s' a ∘ₗ P j) = E ∘ₗ H + H ∘ₗ D := by
  refine ⟨∑ a, ∑ b, A a b • (ξ' a ∘ₗ P b - P a ∘ₗ ξ b), LinearMap.ext fun t => ?_⟩
  have e1 : ∀ a v, ξ' a (f v) = P a (D v) + f (ξ a v) - E (P a v) := fun a v =>
    eq_sub_of_add_eq (LinearMap.congr_fun (hP a) v)
  have e2 : ∀ a w, ξ' a (E w) = s' a w - E (ξ' a w) := fun a w =>
    eq_sub_of_add_eq' (LinearMap.congr_fun (hs' a) w)
  have e3 : ∀ b v, D (ξ b v) = s b v - ξ b (D v) := fun b v =>
    eq_sub_of_add_eq (LinearMap.congr_fun (hs b) v)
  have e4 : ∀ a b v, P a (s b v) = s' b (P a v) := fun a b v => LinearMap.congr_fun (hPs a b) v
  have key : ∀ a b, ξ' a (ξ' b (f t)) - f (ξ a (ξ b t)) + s' a (P b t) - s' b (P a t) =
      E (ξ' a (P b t) - P a (ξ b t)) + (ξ' a (P b (D t)) - P a (ξ b (D t))) := fun a b => by
    rw [e1 b, map_sub, map_add, e1 a, e2, e3, map_sub, map_sub, e4]
    abel
  have e5 : ∑ j, ∑ a, (A a j - A j a) • s' a (P j t) =
      ∑ a, ∑ b, A a b • (s' a (P b t) - s' b (P a t)) := by
    simp only [sub_smul, smul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun j a => A a j • s' a (P j t))]
  simp only [quadraticPart, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum, map_smul, e5]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← smul_sub, ← smul_add]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg _ ((add_sub _ _ _).trans (key a b))

namespace TwistedAction

open BimoduleComplex

variable {n : ℕ} {M N : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {β : Braid.BraidGroup n}

/-- Twisted actions on two models of one braid give isomorphic homologies for labelled strands,
compatibly with the second tautological operators of all class data. -/
theorem exists_classEquiv_of_htpyEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistedAction M σ) (T' : TwistedAction N σ) (lab : Fin n → ι)
    (hM : IsHomBounded M) (hN : IsHomBounded N) (hβM : HtpyEquiv (rouquierBraid k n β) M)
    (hβN : HtpyEquiv (rouquierBraid k n β) N) :
    ∃ e : T.LabelledHomology lab ≃ₗ[k] T'.LabelledHomology lab,
      (∀ a j b : ℤ, (T.labelledPiece lab a j b).map e.toLinearMap =
        T'.labelledPiece lab a j b) ∧
      ∀ G A (h : IsClassDatum σ lab G A),
        e.toLinearMap ∘ₗ T.labelledClassAct h = T'.labelledClassAct h ∘ₗ e.toLinearMap := by
  obtain ⟨d⟩ := hβM.symm.trans hβN
  have hMN := negHomTrivial_of_htpyEquiv β hβM hβN
  obtain ⟨Φ, hΦ, Ψ, hΨ, H, hH, H', hH', -, hΦD, hΨE, hΨΦ, hΦΨ⟩ :=
    exists_yHtpyEquiv hM hN hMN (negHomTrivial_of_htpyEquiv β hβN hβM)
      (negHomTrivial_of_htpyEquiv β hβM hβM) (negHomTrivial_of_htpyEquiv β hβN hβN) d
      (T.isYLift_strictLift Finset.univ (id : Fin n → Fin n))
      (T'.isYLift_strictLift Finset.univ (id : Fin n → Fin n))
  have hD := (T.isYLift_strictLift Finset.univ (id : Fin n → Fin n)).mem
  have hE := (T'.isYLift_strictLift Finset.univ (id : Fin n → Fin n)).mem
  have hF := yPairCollapse_mem lab hΦ
  have hG := yPairCollapse_mem lab hΨ
  have cΦD := congrArg (yPairCollapse lab) hΦD
  rw [yPairCollapse_yComp lab hE hΦ, yPairCollapse_yComp lab hΦ hD, yPairCollapse_strictLift,
    yPairCollapse_strictLift] at cΦD
  have cΨE := congrArg (yPairCollapse lab) hΨE
  rw [yPairCollapse_yComp lab hD hΨ, yPairCollapse_yComp lab hΨ hE, yPairCollapse_strictLift,
    yPairCollapse_strictLift] at cΨE
  have cΨΦ := congrArg (yPairCollapse lab) hΨΦ
  rw [map_sub, map_add, yPairCollapse_yComp lab hD hH, yPairCollapse_yComp lab hH hD,
    yPairCollapse_yComp lab hΨ hΦ, yPairCollapse_yId, yPairCollapse_strictLift] at cΨΦ
  have cΦΨ := congrArg (yPairCollapse lab) hΦΨ
  rw [map_sub, map_add, yPairCollapse_yComp lab hE hH', yPairCollapse_yComp lab hH' hE,
    yPairCollapse_yComp lab hΦ hΨ, yPairCollapse_yId, yPairCollapse_strictLift] at cΦΨ
  have hf := congrArg Prod.snd cΦD
  have hg := congrArg Prod.snd cΨE
  let e : T.LabelledHomology lab ≃ₗ[k] T'.LabelledHomology lab :=
    OperatorHomology.mapEquiv (yPairCollapse lab Φ).2 (yPairCollapse lab Ψ).2 hf hg _ _
      (congrArg Prod.snd cΨΦ) _ _ (congrArg Prod.snd cΦΨ)
  refine ⟨e, fun a j b => le_antisymm (yHomologyPiece_map_le hF hf a j b) fun z hz => ?_,
    fun G A h => ?_⟩
  · exact ⟨OperatorHomology.map _ hg z, yHomologyPiece_map_le hG hg a j b ⟨z, hz, rfl⟩,
      e.apply_symm_apply z⟩
  set f := (yPairCollapse lab Φ).2 with hfdef
  set P := fun i => (yPairCollapse lab (yDeriv i Φ)).2 with hPdef
  have hnat : ∀ (g : biHom M N) (v : Fin n → k), hochschildHom Finset.univ M N g ∘ₗ
      Fintype.linearCombination k (hochschildX M Finset.univ) v =
      Fintype.linearCombination k (hochschildX N Finset.univ) v ∘ₗ
        hochschildHom Finset.univ M N g := fun g v => LinearMap.ext fun w => by
    have hw : ∀ i, hochschildHom Finset.univ M N g (hochschildX M Finset.univ i w) =
        hochschildX N Finset.univ i (hochschildHom Finset.univ M N g w) := fun i =>
      LinearMap.congr_fun (hochschildHom_hochschildX g i) w
    simp [Fintype.linearCombination_apply, hw]
  have hxP : ∀ (i : Fin n) (v : Fin n → k), P i ∘ₗ scalarEnd ι
      (Fintype.linearCombination k (hochschildX M Finset.univ) v) = scalarEnd ι
      (Fintype.linearCombination k (hochschildX N Finset.univ) v) ∘ₗ P i := fun i v =>
    yMaps_snd_natural (yPairCollapse_mem lab (yDeriv_mem i hΦ)) _ _ fun g => hnat g v
  have hxf : ∀ v : Fin n → k, f ∘ₗ scalarEnd ι
      (Fintype.linearCombination k (hochschildX M Finset.univ) v) = scalarEnd ι
      (Fintype.linearCombination k (hochschildX N Finset.univ) v) ∘ₗ f := fun v =>
    yMaps_snd_natural hF _ _ fun g => hnat g v
  have hP : ∀ i, scalarEnd ι (T'.hochschildXi Finset.univ i) ∘ₗ f + T'.labelledD lab ∘ₗ P i =
      P i ∘ₗ T.labelledD lab + f ∘ₗ scalarEnd ι (T.hochschildXi Finset.univ i) := by
    intro i
    have hmem' := yScalar_mem (S := Finset.univ) (ι := Fin n)
      (f := ⟨T'.ξ i, T'.xi_mem_biCentralizer i⟩) (T'.hasBidegree_ξ i)
    have hmem := yScalar_mem (S := Finset.univ) (ι := Fin n)
      (f := ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) (T.hasBidegree_ξ i)
    have := congrArg (fun x => (yPairCollapse lab (yDeriv i x)).2) hΦD
    simp only [yDeriv_yComp, yDeriv_strictLift, map_add, Prod.snd_add,
      yPairCollapse_yComp lab hmem' hΦ, yPairCollapse_yComp lab hΦ hmem,
      yPairCollapse_yComp lab hE (yDeriv_mem i hΦ),
      yPairCollapse_yComp lab (yDeriv_mem i hΦ) hD, yPairCollapse_yScalar,
      yPairCollapse_strictLift] at this
    simpa [yScalar_eq, yComp, f, P, hochschildXi, strictLift] using this
  obtain ⟨K, hK, hKeq⟩ := exists_tautological_homotopy hM hN hMN T T' hΦ hΦD 2
  have hKeq' : ∑ i, scalarEnd ι (Fintype.linearCombination k (hochschildX N Finset.univ)
        (Pi.single i 1 + Pi.single (σ i) 1)) ∘ₗ P i +
      (scalarEnd ι (T'.hochschildU Finset.univ 2) ∘ₗ f -
        f ∘ₗ scalarEnd ι (T.hochschildU Finset.univ 2)) =
      T'.labelledD lab ∘ₗ (yPairCollapse lab K).2 +
        (yPairCollapse lab K).2 ∘ₗ T.labelledD lab := by
    have hu' := yScalar_mem (S := Finset.univ) (ι := Fin n)
      (f := ⟨T'.u 2, T'.u_mem_biCentralizer 2⟩) (T'.hasBidegree_u 2)
    have hu := yScalar_mem (S := Finset.univ) (ι := Fin n)
      (f := ⟨T.u 2, T.u_mem_biCentralizer 2⟩) (T.hasBidegree_u 2)
    have hh : ∀ i, yScalar Finset.univ (Fin n) (tautologicalCoeff N σ 2 i) ∈
        yMaps Finset.univ (Fin n) N N (2 * ((2 : ℕ) : ℤ) - 2) 0 0 := fun i => yScalar_mem (by
      rw [coe_tautologicalCoeff]
      exact hasBidegree_hTwo (hasBidegree_xl i) (hasBidegree_xr (σ i)) 2)
    have hcoeff : ∀ i, N.hochschildEnd Finset.univ (tautologicalCoeff N σ 2 i) =
        Fintype.linearCombination k (hochschildX N Finset.univ)
          (Pi.single i 1 + Pi.single (σ i) 1) := fun i => by
      rw [T'.hochschildEnd_tautologicalCoeff (r := i) (Finset.erase_subset _ _), hTwo_two, map_add,
        Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single, one_smul,
        one_smul, add_comm]
    have := congrArg (fun x => (yPairCollapse lab x).2) hKeq
    simp only [map_add, map_sum, map_sub, Prod.snd_add, Prod.snd_sum, Prod.snd_sub,
      fun i => yPairCollapse_yComp lab (hh i) (yDeriv_mem i hΦ),
      yPairCollapse_yComp lab hu' hΦ, yPairCollapse_yComp lab hΦ hu,
      yPairCollapse_yComp lab hE hK, yPairCollapse_yComp lab hK hD, yPairCollapse_yScalar,
      yPairCollapse_strictLift] at this
    simpa [yScalar_eq, yComp, f, P, hochschildU, hcoeff, strictLift] using this
  have hanti : ∀ {L : BimoduleComplex k n} (U : TwistedAction L σ) (i : Fin n),
      U.labelledD lab * scalarEnd ι (U.hochschildXi Finset.univ i) +
        scalarEnd ι (U.hochschildXi Finset.univ i) * U.labelledD lab =
      scalarEnd ι (Fintype.linearCombination k (hochschildX L Finset.univ) (stepForm σ i)) :=
    fun {L} U i => by
      have hU := U.isTwistedAction_hochschild Finset.univ (r := i) (Finset.erase_subset _ _)
      rw [linearCombination_stepForm]
      exact extensionDifferential_scalarEnd_anticomm lab (hU.d_ξ i)
        fun j => add_eq_zero_iff_eq_neg.mpr (hU.ξ_ξ j i)
  obtain ⟨H₁, hH₁⟩ := exists_quadraticPart_homotopy (f := f) (P := P)
    (hanti T) (hanti T') hP (fun a b => hxP a _) A
  have hq : ∀ {L : BimoduleComplex k n} (U : TwistedAction L σ),
      quadraticPart (fun i => scalarEnd ι (U.hochschildXi Finset.univ i)) A =
        scalarEnd ι (quadraticPart (U.hochschildXi Finset.univ) A) := fun U => by
    simp only [quadraticPart, map_sum, map_smul, map_mul]
  rw [hq, hq] at hH₁
  -- the derivatives of the collapsed lift
  have hc : ∀ c, derivComm c f = ∑ i, if lab i = c then P i else 0 := fun c => by
    have := congrArg Prod.snd (sum_yPairCollapse_yDeriv_label lab c hΦ)
    simp only [Prod.snd_sum, apply_ite Prod.snd, Prod.snd_zero, LinearMap.prodMap_apply] at this
    exact this.symm
  have hLa : ∀ j, scalarEnd ι (Fintype.linearCombination k (hochschildX N Finset.univ)
        (G (lab j))) ∘ₗ P j =
      scalarEnd ι (Fintype.linearCombination k (hochschildX N Finset.univ)
        (Pi.single j 1 + Pi.single (σ j) 1)) ∘ₗ P j +
      ∑ a, (A a j - A j a) • (scalarEnd ι (Fintype.linearCombination k
        (hochschildX N Finset.univ) (stepForm σ a)) ∘ₗ P j) := fun j => by
    rw [← h j, map_add _ (Pi.single j 1 + Pi.single (σ j) 1), map_add, LinearMap.add_comp,
      map_sum, map_sum]
    refine congrArg _ (LinearMap.ext fun t => ?_)
    simp [map_smul]
  have hmain : T'.labelledClass G A ∘ₗ f - f ∘ₗ T.labelledClass G A =
      T'.labelledD lab ∘ₗ ((yPairCollapse lab K).2 + H₁) +
        ((yPairCollapse lab K).2 + H₁) ∘ₗ T.labelledD lab := by
    rw [LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, ← hKeq', ← hH₁]
    have hder : ∑ c, (coeffDeriv _ c * scalarEnd ι
          (Fintype.linearCombination k (hochschildX N Finset.univ) (G c))) ∘ₗ f -
        ∑ c, f ∘ₗ (coeffDeriv _ c * scalarEnd ι
          (Fintype.linearCombination k (hochschildX M Finset.univ) (G c))) =
        ∑ j, scalarEnd ι (Fintype.linearCombination k (hochschildX N Finset.univ)
          (G (lab j))) ∘ₗ P j := by
      rw [← Finset.sum_sub_distrib]
      have he : ∀ c, (coeffDeriv _ c * scalarEnd ι
          (Fintype.linearCombination k (hochschildX N Finset.univ) (G c))) ∘ₗ f -
          f ∘ₗ (coeffDeriv _ c * scalarEnd ι
            (Fintype.linearCombination k (hochschildX M Finset.univ) (G c))) =
          scalarEnd ι (Fintype.linearCombination k (hochschildX N Finset.univ) (G c)) ∘ₗ
            derivComm c f := fun c => by
        refine LinearMap.ext fun t => ?_
        simp only [derivComm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
          LinearMap.comp_apply, Module.End.mul_apply, map_sub]
        refine congrArg₂ (· - ·) (LinearMap.congr_fun (commute_coeffEnd_scalarEnd _ _).eq _) ?_
        exact (congrArg f (LinearMap.congr_fun (commute_coeffEnd_scalarEnd _ _).eq t)).trans
          (LinearMap.congr_fun (hxf (G c)) _)
      rw [Finset.sum_congr rfl fun c _ => he c]
      have hcs : ∀ c (g : Module.End k (MvPolynomial ι k ⊗[k] N.HochschildTotal Finset.univ)),
          g ∘ₗ derivComm c f = ∑ i, g ∘ₗ (if lab i = c then P i else 0) := fun c g =>
        LinearMap.ext fun t => by simp [hc]
      simp only [hcs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.sum_eq_single (lab j)
        (fun c _ hne => by rw [if_neg hne.symm, LinearMap.comp_zero])
        (fun hh => absurd (Finset.mem_univ _) hh)).trans (by rw [if_pos rfl])
    simp only [hLa, Finset.sum_add_distrib] at hder
    refine LinearMap.ext fun t => ?_
    have hder' := LinearMap.congr_fun hder t
    simp only [classOperator, extensionClass, id_eq, map_add, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum] at hder' ⊢
    linear_combination (norm := abel) hder'
  exact (OperatorHomology.map_comp_act_of_homotopy f hf (T.commute_labelledD_labelledClass h)
    (T'.commute_labelledD_labelledClass h) _ _ hmain).symm

end TwistedAction

/-- **The Lefschetz property of a word depends only on its braid.** -/
theorem isLefschetz_rouquierAction_of_mk_eq {n : ℕ} (w w' : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    (h : (rouquierAction k n w).IsLefschetz) : (rouquierAction k n w').IsLefschetz := by
  intro ι _ lab hsur hlab G A hA
  classical
  have hσ : (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ =
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w')))⁻¹ := by rw [hw]
  obtain ⟨e, hp, hF⟩ := ((rouquierAction k n w).cast hσ).exists_classEquiv_of_htpyEquiv
    (rouquierAction k n w') lab (isHomBounded_rouquierEH w) (isHomBounded_rouquierEH w')
    (htpyEquiv_rouquierBraid_of_mk_eq hw) (htpyEquiv_rouquierBraid_mk k n w')
  exact ((TwistedAction.isLefschetz_cast_iff _ hσ).mpr h ι lab hsur hlab G A hA).congr e (hF G A hA) hp

end Soergel
