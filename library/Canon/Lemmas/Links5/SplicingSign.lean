/-
Splicing a sphere into the trivial bundle over the strip, between operators with diagonal ends.
-/
import Canon.Lemmas.Links5.ModelTurn
import Canon.Lemmas.Links5.TurnFieldSign

/-!
# Spheres spliced into the trivial bundle

A field of complex linear maps that splices a sphere of first Chern number one into the trivial
bundle over the strip, and carries an operator with diagonal ends to another one, is a turn field
followed by an insertion of one zero.  A system of orientations invariant under turns is therefore
changed by a character of the difference of the numbers of turns at the two ends, and it becomes
invariant under splicings when the orientations are twisted by this character.

## Main definitions

* `Links5.IsSplicingInvariant sgn`: the orientations `sgn` are invariant under splicings.

## Main results

* `Links5.isInsertion_of_isSplicing`: the insertion that a splicing gives.
* `Links5.exists_splicingCharacter`: the signs of splicings are a character.
* `Links5.exists_isSignSystem_splicing`: invariant systems of orientations exist.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ} {a b a' b' : Fin d → ℝ} {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {M : ℝ × ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {q : ℝ × ℝ} {v : (Fin d → ℂ) →L[ℂ] ℂ}

/-- The complex linear maps `M` as real linear maps. -/
abbrev realMaps (M : ℝ × ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (M p).restrictScalars ℝ

/-- A field of complex linear maps is smooth as one of real linear maps. -/
theorem contDiffOn_realMaps (hM : ContDiffOn ℝ ∞ M strip) : ContDiffOn ℝ ∞ (realMaps M) strip :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ).contDiff.comp_contDiffOn hM

/-- Its derivatives are the same. -/
theorem fderivWithin_realMaps (hM : ContDiffOn ℝ ∞ M strip) {p : ℝ × ℝ} (hp : p ∈ strip)
    (z : ℝ × ℝ) (w : Fin d → ℂ) :
    fderivWithin ℝ (realMaps M) strip p z w = fderivWithin ℝ M strip p z w := by
  have h := (ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ
    ℝ).hasFDerivAt.comp_hasFDerivWithinAt p
      ((hM p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [show fderivWithin ℝ (realMaps M) strip p = _ from h.fderivWithin (uniqueDiffOn_strip p hp)]
  rfl

/-- A splicing that carries one operator to another satisfies a pointwise equation. -/
theorem intertwines_of_isSplicing (h : Published5.IsSplicing M q v) (hB : IsPotential a b B)
    (hB' : IsPotential a' b' B')
    (hD : ∀ ξ ∈ stripSections d, modelOperator B' (fun p => M p (ξ p)) =
      fun p => M p (modelOperator B ξ p)) : Intertwines B B' (realMaps M) :=
  intertwines_of_operator_comp hB.contDiffOn.continuousOn hB'.contDiffOn.continuousOn
    (contDiffOn_realMaps h.1)
    (fun p _ => commute_mulI_iff.2 fun w => (M p).map_smul Complex.I w) hD

/-- **A splicing at an end** between diagonal ends turns the coordinates at constant speeds. -/
theorem exists_turn_of_isSplicing (h : Published5.IsSplicing M q v)
    (hI : Intertwines B B' (realMaps M)) {e e' : Fin d → ℝ} {σ : ℤˣ}
    (he : ConvergesAtEnd B (fun _ => diagI e) σ) (he' : ConvergesAtEnd B' (fun _ => diagI e') σ) :
    ∃ m : Fin d → ℤ, e' = e + halfSpeed (m + m) ∧
      EndLimit (realMaps M) (TR.endRotation (-halfSpeed (m + m))) σ := by
  obtain ⟨R, hR⟩ := h.2.2.1
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  let U : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => realMaps M (s, ((σ : ℤ) : ℝ) * R)
  have hUM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, realMaps M (s, ((σ : ℤ) : ℝ) * t) = U s :=
    fun s hs t ht => by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa [U, realMaps] using congrArg _ (hR s hs t ht).1
      · simpa [U, realMaps] using congrArg _ (hR s hs t ht).2
  have hU : DifferentiableOn ℝ U (Icc 0 1) :=
    ((contDiffOn_realMaps h.1).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun s hs => ⟨hs, mem_univ _⟩).differentiableOn (by simp)
  have key : ∀ s ∈ Icc (0 : ℝ) 1,
      derivWithin U (Icc 0 1) s + (diagI e').comp (U s) = (U s).comp (diagI e) := fun s hs => by
    have h1 := ((continuous_id.clm_comp (continuous_const (y := U s))).tendsto _).comp
      (tendsto_of_convergesAtEnd he' hs)
    have h2 := (((continuous_const (y := U s)).clm_comp continuous_id).tendsto _).comp
      (tendsto_of_convergesAtEnd he hs)
    refine tendsto_nhds_unique (h1.const_add (derivWithin U (Icc 0 1) s)) (h2.congr' ?_)
    filter_upwards [eventually_gt_atTop R] with t ht
    have hp : ((s, ((σ : ℤ) : ℝ) * t) : ℝ × ℝ) ∈ strip := ⟨hs, mem_univ _⟩
    have hev : realMaps M =ᶠ[𝓝[strip] (s, ((σ : ℤ) : ℝ) * t)] fun p => U p.1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((continuous_const.mul continuous_snd).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (show R < ((σ : ℤ) : ℝ) * ((s, ((σ : ℤ) : ℝ) * t) : ℝ × ℝ).2 by
            rwa [← mul_assoc, hσ, one_mul])))] with p hp hpR
      have := hUM p.1 hp.1 (((σ : ℤ) : ℝ) * p.2) (le_of_lt hpR)
      rwa [← mul_assoc, hσ, one_mul] at this
    have hd := fderivWithin_fst hU hp
    have := hI.eq _ hp
    rw [dbarField, hev.fderivWithin_eq (hUM s hs t ht.le), hd.1, hd.2, mul_zero, add_zero,
      hUM s hs t ht.le] at this
    exact this.symm
  obtain ⟨m, hm, hUm⟩ := exists_eq_turn_of_deriv hU
    (show realMaps M (0, _) = 1 by rw [realMaps, (h.2.1 _).1]; rfl)
    (show realMaps M (1, _) = 1 by rw [realMaps, (h.2.1 _).2]; rfl) key
  refine ⟨m, hm, (EndLimit.of_fst (TR.contDiff_endRotation _).contDiffOn σ).congr (T₀ := R)
    fun p hp hpR => ?_⟩
  have := hUM p.1 hp.1 _ hpR
  rw [← mul_assoc, hσ, one_mul] at this
  exact this.trans (hUm p.1 hp.1)

/-- **A splicing followed by a turn field** that undoes its turns, but for one of the first
coordinate, is an insertion of one zero. -/
theorem isInsertion_of_isSplicing {m n : Fin d → ℤ} {P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : Published5.IsSplicing M q v) (hI : Intertwines B B' (realMaps M)) (hB : IsPotential a b B)
    (hB' : IsPotential (a + halfSpeed (m + m)) (b + halfSpeed (n + n)) B')
    (hl : EndLimit (realMaps M) (TR.endRotation (-halfSpeed (m + m))) (-1))
    (hr : EndLimit (realMaps M) (TR.endRotation (-halfSpeed (n + n))) 1)
    (hP : IsTurnField (-m) (unitTurn d - n) P) :
    IsInsertion a b B (changePotential P B') (fun p => P p * realMaps M p) (fun _ : Fin 1 => q)
      fun _ => (v.restrictScalars ℝ).comp (Ring.inverse (P q)) := by
  obtain ⟨hM, hid, -, hmem, hbij, hv, hv₀, w, hw, hw₁, hw₂⟩ := h
  have hq : q ∈ strip := ⟨Ioo_subset_Icc_self hmem.1, mem_univ _⟩
  have hs : ∀ k l : Fin d → ℤ, halfSpeed (k + k) + halfSpeed (l - k + (l - k)) =
      halfSpeed (l + l) := fun k l => by
    rw [← halfSpeed_add]
    exact congrArg halfSpeed (by abel)
  have h0 : halfSpeed ((0 : Fin d → ℤ) + 0) = 0 := funext fun k => by simp [halfSpeed]
  have hrot : ∀ (k l : Fin d → ℤ) (s : ℝ), TR.endRotation (-halfSpeed (l - k + (l - k))) s *
      TR.endRotation (-halfSpeed (k + k)) s = TR.endRotation (-halfSpeed (l + l)) s := fun k l s =>
    by rw [← endRotation_add, ← neg_add, add_comm (halfSpeed _), hs]
  have hu := hP.isUnit q hq
  have hinv : ∀ w, Ring.inverse (P q) (P q w) = w := fun w =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) w
  have hinv' : ∀ w, P q (Ring.inverse (P q) w) = w := fun w =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) w
  exact
    { potential := hB
      potential' := by
        have := hP.isPotential hB'
        rwa [← zero_sub m, add_assoc, add_assoc, hs, hs, h0, add_zero, ← one_smul ℤ (unitTurn d),
          ← shiftEnd_eq_turn] at this
      contDiffOn := hP.contDiffOn.mul hI.contDiffOn
      map_smul_I := fun p hp => commute_mulI_iff.1 ((hP.commute p hp).mul_left (hI.commute p hp))
      edges := fun t => by
        have e : ∀ c : ℝ, c = 0 ∨ c = 1 → M (c, t) = .id ℂ _ →
            P (c, t) * realMaps M (c, t) = ContinuousLinearMap.id ℝ _ := fun c hc hM => by
          rw [hP.edge _ ⟨by rcases hc with rfl | rfl <;> simp, mem_univ _⟩ hc, realMaps, hM,
            one_mul]
          rfl
        exact ⟨e 0 (Or.inl rfl) (hid t).1, e 1 (Or.inr rfl) (hid t).2⟩
      left := ((hP.left.mul hl).congr_limit fun s _ => by
        rw [← zero_sub m, hrot, h0, neg_zero]
        exact ContinuousLinearMap.ext fun v => (endRotation_zero_speed s v).symm).convergesAtEnd
      right := ((hP.right.mul hr).congr_limit fun s _ => by
        rw [hrot]
        congr 1
        funext k
        simp only [shiftEnd, halfSpeed, unitTurn, Pi.neg_apply, Pi.add_apply, Pi.zero_apply]
        split_ifs <;> push_cast <;> ring).convergesAtEnd
      injective := Function.injective_of_subsingleton _
      interior := fun _ => hmem
      bijective := fun p hp hn => (ContinuousLinearMap.isUnit_iff_bijective.1 (hP.isUnit p hp)).comp
        (hbij p hp fun e => hn ⟨0, e.symm⟩)
      surjective := fun _ => hv.comp
        (ContinuousLinearMap.isUnit_iff_bijective.1 hu.ringInverse).2
      eq_zero_iff := fun _ w => by
        show v (Ring.inverse (P q) w) = 0 ↔ _
        rw [hv₀]
        exact ⟨fun ⟨x, hx⟩ => ⟨x, (congrArg (P q) hx).trans (hinv' w)⟩,
          fun ⟨x, hx⟩ => ⟨x, (hinv _).symm.trans (congrArg _ hx)⟩⟩
      simpleZero := fun _ => by
        have e : ∀ z : ℝ × ℝ, v (Ring.inverse (P q)
            (fderivWithin ℝ (fun p => P p * realMaps M p) strip q z w)) =
              v (fderivWithin ℝ M strip q z w) := fun z => by
          rw [fderivWithin_fun_mul' (uniqueDiffOn_strip q hq)
            ((hP.contDiffOn q hq).differentiableWithinAt (by simp))
            ((hI.contDiffOn q hq).differentiableWithinAt (by simp))]
          show v (Ring.inverse (P q) (P q (fderivWithin ℝ (realMaps M) strip q z w) +
            fderivWithin ℝ P strip q z (M q w))) = _
          rw [hw, map_zero, add_zero, hinv, fderivWithin_realMaps hM hq]
        exact ⟨w, (congrArg (P q) hw).trans (map_zero _), fun h0 => hw₁ ((e _).symm.trans h0),
          (e _).trans (hw₂.trans (congrArg _ (e _).symm))⟩
      apply_smul_I := fun _ w => by
        show v (Ring.inverse (P q) (Complex.I • w)) = Complex.I * v (Ring.inverse (P q) w)
        rw [commute_mulI_iff.1 (commute_inverse (hP.commute q hq) hu), map_smul, smul_eq_mul]
      operator_comp := fun ξ hξ => (hI.comp (intertwines_changePotential hP.contDiffOn hP.commute
        hP.isUnit)).operator_comp (hξ.1.2.1.differentiableOn (by simp)) }

/-- The border of a sphere carried along by a field. -/
theorem moveBorder_sphereSumBorder {k : ℕ} (f : StripBorder d)
    (P N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ)
    (p : Fin k → ℝ × ℝ) (w : Fin k → (Fin d → ℂ) →L[ℝ] ℂ) :
    moveBorder P (StripRep.sphereSumBorder f N Q p w) =
      StripRep.sphereSumBorder f (fun x => P x * N x)
        (fun u => Q (fieldMul (fun x => Ring.inverse (P x)) u)) p
        fun i => (w i).comp (Ring.inverse (P (p i))) := by
  have e : ∀ j : Fin (0 * 2), False := fun j => absurd j.isLt (by simp)
  have h : moveBorder P (cokernelBorder p w) =
      cokernelBorder p fun i => (w i).comp (Ring.inverse (P (p i))) :=
    Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext
      (funext fun j => (e j).elim) (Prod.ext (funext fun u => funext fun i => rfl) rfl)))))
  obtain ⟨_, _, _, _, _⟩ := f
  exact (transport_append _ _ _ _).trans (congrArg _ h)

/-- One sign serves all insertions of one zero. -/
theorem exists_isUnitInsertionSign [NeZero d] {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (hs : IsSignSystem sgn) :
    ∃ η : ℤˣ, ∀ a b, IsGeneric a → IsGeneric b →
      IsUnitInsertionSign a b (sgn a b) (sgn a (shiftEnd 1 b)) η := by
  choose! e he hspec using fun (a : Fin d → ℝ) (ha : IsGeneric a) (b : Fin d → ℝ)
    (hb : IsGeneric b) => exists_sign_insertion ha hb (hs.isModelSign a b ha hb)
      (hs.isModelSign a _ ha (hb.shiftEnd 1))
  have ho : IsGeneric fun _ : Fin d => Real.pi / 2 := isGeneric_halfPi
  obtain ⟨η, hη⟩ := Int.isUnit_iff.2 (he _ ho _ ho)
  refine ⟨η, fun a b ha hb => ?_⟩
  rw [hη, ← eq_of_right hs ho ho hb (hspec _ ho _ ho) (hspec _ ho b hb),
    ← eq_of_left hs ho hb ha (hspec _ ho b hb) (hspec a ha b hb)]
  exact hspec a ha b hb

/-- **The sign of a splicing** is a character of the difference of the numbers of turns at the two
ends, for orientations invariant under turns. -/
theorem exists_splicingCharacter {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (hs : IsSignSystem sgn)
    (hall : IsTurnInvariant sgn) :
    ∃ χ : AddChar (Fin d → ℤ) ℤˣ, ∀ a b a' b', IsGeneric a → IsGeneric b →
      ∀ B B' M q v (f : StripBorder d) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ),
        IsPotential a b B → IsPotential a' b' B' → Published5.IsSplicing M q v →
        (∀ ξ ∈ stripSections d, modelOperator B' (fun p => M p (ξ p)) =
          fun p => M p (modelOperator B ξ p)) →
        (∀ ξ ∈ stripSections d, Q (fun p => M p (ξ p)) = f.Q ξ) → IsModelFraming f B →
        IsModelFraming (StripRep.sphereSumBorder f (realMaps M) Q (fun _ : Fin 1 => q)
          fun _ => v.restrictScalars ℝ) B' →
        ∃ m n : Fin d → ℤ, a' = a + halfSpeed (m + m) ∧ b' = b + halfSpeed (n + n) ∧
          sgn a' b' B' (StripRep.sphereSumBorder f (realMaps M) Q (fun _ : Fin 1 => q)
            fun _ => v.restrictScalars ℝ) = χ (n - m) * sgn a b B f := by
  rcases d.eq_zero_or_pos with rfl | hd
  · refine ⟨1, fun _ _ _ _ _ _ _ _ _ _ v _ _ _ _ h => ?_⟩
    obtain ⟨w, hw⟩ := h.2.2.2.2.2.1 1
    rw [Subsingleton.elim w 0, map_zero] at hw
    exact absurd hw zero_ne_one
  have := NeZero.mk hd.ne'
  obtain ⟨δ, hδ⟩ := exists_turnCharacter hs hall
  obtain ⟨η, hη⟩ := exists_isUnitInsertionSign hs
  refine ⟨⟨fun l => (η * δ (unitTurn d)) ^ (∑ k, l k) * δ l, by simp, fun l l' => ?_⟩,
    fun a b a' b' ha hb B B' M q v f Q hB hB' h hD hQ hf hg => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, zpow_add, AddChar.map_add_eq_mul]
    exact mul_mul_mul_comm _ _ _ _
  have hI := intertwines_of_isSplicing h hB hB' hD
  obtain ⟨m, rfl, hl⟩ := exists_turn_of_isSplicing h hI hB.left hB'.left
  obtain ⟨n, rfl, hr⟩ := exists_turn_of_isSplicing h hI hB.right hB'.right
  have ha' := isGeneric_turn ha m
  have hb' := isGeneric_turn hb n
  refine ⟨m, n, rfl, rfl, ?_⟩
  set g := StripRep.sphereSumBorder f (realMaps M) Q (fun _ : Fin 1 => q)
    fun _ => v.restrictScalars ℝ
  have hsum : ∑ k, (n - m) k = 1 := by
    have e := hf.index_eq ha hb hB
    have e' := hg.index_eq ha' hb' hB'
    have hl : g.m = f.m + 0 * 2 ∧ g.n = f.n + 1 * 2 := append_level _ _
    rw [sum_floor_turn, sum_floor_turn, hl.1, hl.2] at e'
    push_cast at e'
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    linarith
  obtain ⟨P, -, hP, -⟩ := exists_isTurnField (m := -m) (n := unitTurn d - n) (by
    simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      sum_unitTurn] at hsum ⊢
    linarith)
  -- the turn field carries the border to that of an insertion
  have e := moveBorder_sphereSumBorder f P (realMaps M) Q (fun _ : Fin 1 => q)
    fun _ => v.restrictScalars ℝ
  have hg' := hP.isModelFraming ha' hb' hB' hg
  have h₁ := hδ (-m) (unitTurn d - n) _ _ ha' hb' (by
    simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      sum_unitTurn] at hsum ⊢
    linarith) P hP B' g hB' hg
  have hins := isInsertion_of_isSplicing h hI hB hB' hl hr hP
  have h₂ := hη a b ha hb _ _ _ _ _ hins f (fun u => Q (fieldMul (fun x => Ring.inverse (P x)) u))
    (fun ξ hξ => (congrArg Q (funext fun p => ?_)).trans (hQ ξ hξ)) hf (e ▸ hg')
  · obtain ⟨ea, eb⟩ := isPotential_unique (hP.isPotential hB') hins.potential'
    rw [ea, eb, Nat.cast_one, e, h₂, show unitTurn d - n - -m = unitTurn d - (n - m) by abel,
      AddChar.map_sub_eq_div, Int.units_div_eq_mul, Units.val_mul] at h₁
    show _ = (((η * δ (unitTurn d)) ^ (∑ k, (n - m) k) * δ (n - m) : ℤˣ) : ℤ) * _
    have hu : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [hsum, zpow_one, Units.val_mul, Units.val_mul]
    linear_combination (-(δ (unitTurn d) : ℤ) * δ (n - m)) * h₁ -
      sgn (a + halfSpeed (m + m)) (b + halfSpeed (n + n)) B' g *
        ((δ (n - m) : ℤ) ^ 2 * hu (δ (unitTurn d)) + hu (δ (n - m)))
  · show Ring.inverse (P p) (P p (M p (ξ p))) = M p (ξ p)
    by_cases hp : p ∈ strip
    · exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hP.isUnit p hp)) _
    · rw [hξ.1.1 p hp, map_zero, map_zero, map_zero]

/-- Splicing in a sphere keeps the orientations `sgn` of the normal forms. -/
def IsSplicingInvariant (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) : Prop :=
  ∀ a b a' b', IsGeneric a → IsGeneric b → IsGeneric a' → IsGeneric b' →
    ∀ B B' M q v (f : StripBorder d) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ),
      IsPotential a b B → IsPotential a' b' B' → Published5.IsSplicing M q v →
      (∀ ξ ∈ stripSections d, modelOperator B' (fun p => M p (ξ p)) =
        fun p => M p (modelOperator B ξ p)) →
      (∀ ξ ∈ stripSections d, Q (fun p => M p (ξ p)) = f.Q ξ) → IsModelFraming f B →
      IsModelFraming (StripRep.sphereSumBorder f (realMaps M) Q (fun _ : Fin 1 => q)
        fun _ => v.restrictScalars ℝ) B' →
      sgn a' b' B' (StripRep.sphereSumBorder f (realMaps M) Q (fun _ : Fin 1 => q)
        fun _ => v.restrictScalars ℝ) = sgn a b B f

/-- **Sign systems invariant under turns and splicings exist.** -/
theorem exists_isSignSystem_splicing (d : ℕ) :
    ∃ sgn, IsSignSystem (d := d) sgn ∧ IsTurnInvariant sgn ∧ IsSplicingInvariant sgn := by
  obtain ⟨s, hs, hall⟩ := exists_isSignSystem_turn d
  obtain ⟨χ, hχ⟩ := exists_splicingCharacter hs hall
  let τ : (Fin d → ℝ) → ℤˣ := fun a => χ fun k => ⌊a k / (2 * Real.pi)⌋
  have hτ : ∀ a m, τ (a + halfSpeed (m + m)) = τ a * χ m := fun a m => by
    rw [← AddChar.map_add_eq_mul]
    refine congrArg χ (funext fun k => ?_)
    show ⌊(a + halfSpeed (m + m)) k / (2 * Real.pi)⌋ = ⌊a k / (2 * Real.pi)⌋ + m k
    rw [← Int.floor_add_intCast]
    congr 1
    simp only [halfSpeed, Pi.add_apply]
    push_cast
    field_simp
    ring
  have hu : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hτ2 : ∀ a b m, (τ (a + halfSpeed (m + m)) : ℤ) * τ (b + halfSpeed (m + m)) = τ a * τ b :=
    fun a b m => by
      rw [hτ, hτ, Units.val_mul, Units.val_mul]
      linear_combination (τ a * τ b : ℤ) * hu (χ m)
  refine ⟨fun a b S f => τ a * τ b * s a b S f, hs.twist (τ := fun a => τ a)
    (fun a => Int.isUnit_iff.1 (τ a).isUnit) (fun a b k => ?_), fun a b ha hb S f m hS hf => ?_,
    fun a b a' b' ha hb _ _ B B' M q v f Q hB hB' h hD hQ hf hg => ?_⟩
  · rw [shiftEnd_eq_turn, shiftEnd_eq_turn, hτ2]
  · beta_reduce
    rw [hτ2, hall a b ha hb S f m hS hf]
  · obtain ⟨m, n, rfl, rfl, e⟩ := hχ a b a' b' ha hb B B' M q v f Q hB hB' h hD hQ hf hg
    beta_reduce
    rw [e, hτ, hτ, AddChar.map_sub_eq_div, Int.units_div_eq_mul]
    push_cast
    linear_combination (τ a * τ b * s a b B f : ℤ) * ((χ n : ℤ) ^ 2 * hu (χ m) + hu (χ n))

end Links5
