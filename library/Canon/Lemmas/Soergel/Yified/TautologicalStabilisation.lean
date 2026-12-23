import Canon.Lemmas.Soergel.Yified.BasepointChange
import Canon.Lemmas.Soergel.Yified.CrossingModel
import Canon.Lemmas.Soergel.Yified.ExtendAction
import Canon.Lemmas.Soergel.Yified.Stabilisation
import Canon.Lemmas.Soergel.Yified.TautologicalStabilisedModel

/-!
# Stabilisation and the tautological operators

A word with a strand added and a crossing of the last two strands is related to the word as
`Soergel.TautologicalRel` demands: on the models of the crossing the classes for the base point
after the last two strands are the componentwise classes of the old word, and these are carried
by the retraction of the model.

## Main results

* `Soergel.tautologicalRel_stabilisation`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex TwistedAction

variable {k : Type} [CommRing k] {m : ℕ}

/-- When a point is inserted into a permutation after `a`, the new one is a single cycle exactly
if the old one is. -/
theorem sameCycle_of_inserted {τ : Equiv.Perm (Fin (m + 1))} {σ : Equiv.Perm (Fin (m + 1 + 1))}
    (hσ : ∀ i, i ≠ Fin.last m → σ i.castSucc = (τ i).castSucc)
    (hσa : σ (Fin.last m).castSucc = Fin.last (m + 1))
    (hσb : σ (Fin.last (m + 1)) = (τ (Fin.last m)).castSucc) :
    ((∀ i, τ.SameCycle (τ (Fin.last m)) i) →
      ∀ i, σ.SameCycle (τ (Fin.last m)).castSucc i) ∧
    ∀ r, (∀ i, σ.SameCycle r i) → ∀ i, τ.SameCycle (τ (Fin.last m)) i := by
  have step : ∀ i, σ.SameCycle i.castSucc (τ i).castSucc := fun i => by
    by_cases hi : i = Fin.last m
    · subst hi
      exact ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, hσa, hσb]⟩
    · exact ⟨1, by rw [zpow_one, hσ i hi]⟩
  let p : Fin (m + 1 + 1) → Fin (m + 1) := Fin.lastCases (Fin.last m) id
  have hp : ∀ j, τ.SameCycle (p j) (p (σ j)) := fun j => by
    induction j using Fin.lastCases with
    | last => exact ⟨1, by simp [p, hσb]⟩
    | cast i =>
      by_cases hi : i = Fin.last m
      · subst hi
        exact ⟨0, by simp [p, hσa]⟩
      · exact ⟨1, by simp [p, hσ i hi]⟩
  refine ⟨fun h => ?_, fun r h i => ?_⟩
  · have hcast : ∀ i : Fin (m + 1), σ.SameCycle (τ (Fin.last m)).castSucc i.castSucc := fun i => by
      obtain ⟨t, rfl⟩ := (h i).exists_nat_pow_eq
      clear h
      induction t with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (step _)
    intro i
    induction i using Fin.lastCases with
    | last => exact (hcast (Fin.last m)).trans ⟨1, by rw [zpow_one, hσa]⟩
    | cast i => exact hcast i
  · have hrel : ∀ t j, τ.SameCycle (p j) (p ((σ ^ t) j)) := fun t j => by
      induction t with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (hp _)
    obtain ⟨t, ht⟩ := ((h (τ (Fin.last m)).castSucc).symm.trans (h i.castSucc)).exists_nat_pow_eq
    simpa [p, ht] using hrel t (τ (Fin.last m)).castSucc

/-- The permutation of a stabilised word inserts the new strand after the last one. -/
theorem stabilisedWord_perm (b : Bool) (w : List (Fin (m + 1 - 1) × Bool)) :
    let σ := (Braid.BraidGroup.toPerm (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))⁻¹
    let σ' := (Braid.BraidGroup.toPerm (m + 1 + 1) (Braid.BraidGroup.mk (m + 1 + 1)
      (FreeGroup.mk (stabilisedWord m b w))))⁻¹
    (∀ i, i ≠ Fin.last m → σ' i.castSucc = (σ i).castSucc) ∧
      σ' (Fin.last m).castSucc = Fin.last (m + 1) ∧
      σ' (Fin.last (m + 1)) = (σ (Fin.last m)).castSucc := by
  simp only [← Braid.strandPerm_eq_toPerm_inv]
  exact strandPerm_stabilisedWord b w

/-- Composed with the transposition of the last two strands, the permutation of a stabilised word
extends that of the word and fixes the new strand. -/
theorem stabilisedWord_perm_mul_swap (b : Bool) (w : List (Fin (m + 1 - 1) × Bool)) :
    let σ := (Braid.BraidGroup.toPerm (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))⁻¹
    let σ' := (Braid.BraidGroup.toPerm (m + 1 + 1) (Braid.BraidGroup.mk (m + 1 + 1)
      (FreeGroup.mk (stabilisedWord m b w))))⁻¹
    let s := Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))
    (∀ i, (σ' * s) i.castSucc = (σ i).castSucc) ∧
      (σ' * s) (Fin.last (m + 1)) = Fin.last (m + 1) := by
  intro σ σ' s
  obtain ⟨h0, ha, hb⟩ := stabilisedWord_perm b w
  refine ⟨fun i => ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply]
    by_cases hi : i = Fin.last m
    · rw [hi, Equiv.swap_apply_left, hb]
    · rw [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne hi)
        (Fin.castSucc_lt_last i).ne, h0 i hi]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, ha]

namespace TwistedAction

variable {n : ℕ} {X : BimoduleComplex k n} {ρ : Equiv.Perm (Fin n)}

/-- The homotopies on the model of a positive crossing: on the lower strand of the crossing the
map back, when that of `X` on the upper strand is zero; on the upper one its negative plus that
of `X` on the lower; elsewhere those of `X`. -/
theorem posCrossing_ξ (T : TwistedAction X ρ) (i : Fin (n - 1)) (h0 : T.ξ (hi n i) = 0) :
    (T.posCrossing i).ξ (lo n i) = Fp.crossingBack (lo n i) (hi n i) X ∧
      (T.posCrossing i).ξ (hi n i) = -Fp.crossingBack (lo n i) (hi n i) X +
        Fp.operator (lo n i) (hi n i) (T.ξ (lo n i)) (-1) ∧
      ∀ p, p ≠ lo n i → p ≠ hi n i →
        (T.posCrossing i).ξ p = Fp.operator (lo n i) (hi n i) (T.ξ p) (-1) := by
  simp only [posCrossing, swapXi, if_true]
  refine ⟨?_, ?_, fun p hl hh => ?_⟩
  · rw [Equiv.swap_apply_left, h0, Fp.operator_zero, add_zero]
  · rw [if_neg (lo_ne_hi n i).symm, Equiv.swap_apply_right]
  · rw [if_neg hl, if_neg hh, Equiv.swap_apply_of_ne_of_ne hl hh, zero_add]

/-- The homotopies on the model of a negative crossing, likewise. -/
theorem negCrossing_ξ (T : TwistedAction X ρ) (i : Fin (n - 1)) (h0 : T.ξ (hi n i) = 0) :
    (T.negCrossing i).ξ (lo n i) = Fm.crossingBack (lo n i) (hi n i) X ∧
      (T.negCrossing i).ξ (hi n i) = -Fm.crossingBack (lo n i) (hi n i) X +
        Fm.operator (lo n i) (hi n i) (T.ξ (lo n i)) (-1) ∧
      ∀ p, p ≠ lo n i → p ≠ hi n i →
        (T.negCrossing i).ξ p = Fm.operator (lo n i) (hi n i) (T.ξ p) (-1) := by
  simp only [negCrossing, swapXi, if_true]
  refine ⟨?_, ?_, fun p hl hh => ?_⟩
  · rw [Equiv.swap_apply_left, h0, Fm.operator_zero, add_zero]
  · rw [if_neg (lo_ne_hi n i).symm, Equiv.swap_apply_right]
  · rw [if_neg hl, if_neg hh, Equiv.swap_apply_of_ne_of_ne hl hh, zero_add]

variable {M : BimoduleComplex k (m + 1)} {τ : Equiv.Perm (Fin (m + 1))}
  {π : Equiv.Perm (Fin (m + 1 + 1))}

/-- The permutation of the model of a crossing of the last two strands inserts the new strand. -/
theorem mul_swap_apply (hπ : ∀ q, π q.castSucc = (τ q).castSucc)
    (hlast : π (Fin.last (m + 1)) = Fin.last (m + 1)) :
    let s := Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))
    (∀ q, q ≠ Fin.last m → (π * s) q.castSucc = (τ q).castSucc) ∧
      (π * s) (Fin.last m).castSucc = Fin.last (m + 1) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      ((Fin.castSucc_injective _).ne hq) (Fin.castSucc_lt_last q).ne, hπ]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hlast]

/-- Removing the strand of a positive crossing from the extended action of a single cycle shifts
the tridegree by `(1, 0, -1)` and respects the tautological operators. -/
theorem exists_tautologicalEquiv_posCrossing (T : TwistedAction M τ)
    (hπ : ∀ q, π q.castSucc = (τ q).castSucc) (hlast : π (Fin.last (m + 1)) = Fin.last (m + 1))
    (hτ : ∀ j, τ.SameCycle (τ (Fin.last m)) j) :
    let i : Fin (m + 1 + 1 - 1) := ⟨m, Nat.lt_succ_self m⟩
    let T' := (T.extend π hπ hlast).posCrossing i
    ∀ hσ : ∀ j, (π * Equiv.swap (lo _ i) (hi _ i)).SameCycle (τ (Fin.last m)).castSucc j,
    ∃ e : T'.YifiedHomology ≃ₗ[k] T.YifiedHomology,
      (∀ a j b : ℤ, (T'.homologyPiece a j b).map e.toLinearMap =
        T.homologyPiece (a + 1) (j + 0) (b + -1)) ∧
      e.toLinearMap ∘ₗ T'.xAct (τ (Fin.last m)).castSucc =
        T.xAct (τ (Fin.last m)) ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T'.yAct (Quotient.mk _ (τ (Fin.last m)).castSucc) =
        T.yAct (Quotient.mk _ (τ (Fin.last m))) ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T'.thetaAct (τ (Fin.last m)).castSucc =
        T.thetaAct (τ (Fin.last m)) ∘ₗ e.toLinearMap ∧
      ∀ l : ℕ, e.toLinearMap ∘ₗ
          T'.tautologicalHomology (fun _ => (τ (Fin.last m)).castSucc)
              (mk_eq_of_forall_sameCycle hσ) l =
        T.tautologicalHomology (fun _ => τ (Fin.last m)) (mk_eq_of_forall_sameCycle hτ) l ∘ₗ
            e.toLinearMap := by
  intro i T' hσ
  set r := τ (Fin.last m)
  have hz := extend_ξ_last T π hπ hlast
  obtain ⟨hξl, hξh, hξo⟩ := (T.extend π hπ hlast).posCrossing_ξ i hz
  let β : M.posModel.biCentralizer :=
    ⟨T'.ξ (Fin.last m).castSucc, T'.xi_mem_biCentralizer _⟩
  have h0 : ∀ q, q ≠ Fin.last m → T'.ξ q.castSucc = (T.posModelXi q).1 := fun q hq =>
    (hξo _ ((Fin.castSucc_injective _).ne hq) (Fin.castSucc_lt_last q).ne).trans
      (congrArg (Fp.operator _ _ · (-1)) (extend_ξ_castSucc T π hπ hlast q))
  have hb : T'.ξ (Fin.last (m + 1)) = -β.1 + (T.posModelXi (Fin.last m)).1 :=
    hξh.trans (congrArg₂ (· + ·) (congrArg Neg.neg hξl.symm)
      (congrArg (Fp.operator _ _ · (-1)) (extend_ξ_castSucc T π hπ hlast (Fin.last m))))
  let lab := fun q => Quotient.mk (Equiv.Perm.SameCycle.setoid τ) q
  obtain ⟨e, hp, hn⟩ := T.exists_homologyEquiv_posModelD lab
  refine exists_tautologicalEquiv_of_model T T' hτ hσ h0 (β := β) rfl hb M.posRetract e hp hn
    (M.posRetract_comp_hochschildX_castSucc r) (M.posRetract_comp_hochschildWedge_castSucc r)
    fun l => ?_
  obtain ⟨hs0, hsa⟩ := mul_swap_apply hπ hlast
  rw [hochschildClass_stabilised T T' hs0 hsa hτ
    ((Fp.operatorHom _ _ M.extend).comp M.extendEnd)
    (fun g hg => Fp.operator_mem_biCentralizer (M.extend_mapRange_mem_biCentralizer ⟨g, hg⟩) 1)
    (fun q => ?_) (fun p q => ?_) (Subtype.ext (T'.isTwistedAction.ξ_sq _)) h0 rfl hb l ?_]
  · refine (M.posRetract_comp_posOperator (T.correctedHomotopy r l) 1).trans ?_
    rw [one_smul, hochschildEnd_correctedHomotopy]
    rfl
  · refine ((T.extend π hπ hlast).posCrossing_u i hz l).trans ?_
    refine congrArg₂ (· - ·) rfl (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) hξl.symm
      (congrArg (Fp.operator _ _ · (-1)) (extend_ξ_castSucc T π hπ hlast (Fin.last m)))))
    exact congrArg (fun p => hThree l _ _ ((Fp _ _ M.extend).xr p : Module.End k _))
      (hπ (Fin.last m))
  · refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
      simp [Fp.operatorHom_apply, Fp.p0_operator, Fp.p1_operator, Fp.p2_operator, Fp.p0_xr,
        Fp.p1_xr, Fp.p2_xr] <;>
      rfl
  · change Fp.operatorHom _ _ M.extend (M.extendEnd _) =
      Fp.operator _ _ (M.extendEnd _) (-1) * Fp.operator _ _ (M.extendEnd _) (-1)
    rw [Fp.operator_mul, neg_mul_neg, one_mul, ← map_mul, Fp.operatorHom_apply]

/-- Removing the strand of a negative crossing from the extended action of a single cycle shifts
the tridegree by `(3, -1, 0)` and respects the tautological operators. -/
theorem exists_tautologicalEquiv_negCrossing (T : TwistedAction M τ)
    (hπ : ∀ q, π q.castSucc = (τ q).castSucc) (hlast : π (Fin.last (m + 1)) = Fin.last (m + 1))
    (hτ : ∀ j, τ.SameCycle (τ (Fin.last m)) j) :
    let i : Fin (m + 1 + 1 - 1) := ⟨m, Nat.lt_succ_self m⟩
    let T' := (T.extend π hπ hlast).negCrossing i
    ∀ hσ : ∀ j, (π * Equiv.swap (lo _ i) (hi _ i)).SameCycle (τ (Fin.last m)).castSucc j,
    ∃ e : T'.YifiedHomology ≃ₗ[k] T.YifiedHomology,
      (∀ a j b : ℤ, (T'.homologyPiece a j b).map e.toLinearMap =
        T.homologyPiece (a + 3) (j + -1) (b + 0)) ∧
      e.toLinearMap ∘ₗ T'.xAct (τ (Fin.last m)).castSucc =
        T.xAct (τ (Fin.last m)) ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T'.yAct (Quotient.mk _ (τ (Fin.last m)).castSucc) =
        T.yAct (Quotient.mk _ (τ (Fin.last m))) ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T'.thetaAct (τ (Fin.last m)).castSucc =
        T.thetaAct (τ (Fin.last m)) ∘ₗ e.toLinearMap ∧
      ∀ l : ℕ, e.toLinearMap ∘ₗ
          T'.tautologicalHomology (fun _ => (τ (Fin.last m)).castSucc)
              (mk_eq_of_forall_sameCycle hσ) l =
        T.tautologicalHomology (fun _ => τ (Fin.last m)) (mk_eq_of_forall_sameCycle hτ) l ∘ₗ
            e.toLinearMap := by
  intro i T' hσ
  set r := τ (Fin.last m)
  have hz := extend_ξ_last T π hπ hlast
  obtain ⟨hξl, hξh, hξo⟩ := (T.extend π hπ hlast).negCrossing_ξ i hz
  let β : M.negModel.biCentralizer :=
    ⟨T'.ξ (Fin.last m).castSucc, T'.xi_mem_biCentralizer _⟩
  have h0 : ∀ q, q ≠ Fin.last m → T'.ξ q.castSucc = (T.negModelXi q).1 := fun q hq =>
    (hξo _ ((Fin.castSucc_injective _).ne hq) (Fin.castSucc_lt_last q).ne).trans
      (congrArg (Fm.operator _ _ · (-1)) (extend_ξ_castSucc T π hπ hlast q))
  have hb : T'.ξ (Fin.last (m + 1)) = -β.1 + (T.negModelXi (Fin.last m)).1 :=
    hξh.trans (congrArg₂ (· + ·) (congrArg Neg.neg hξl.symm)
      (congrArg (Fm.operator _ _ · (-1)) (extend_ξ_castSucc T π hπ hlast (Fin.last m))))
  let lab := fun q => Quotient.mk (Equiv.Perm.SameCycle.setoid τ) q
  obtain ⟨e, hp, hn⟩ := T.exists_homologyEquiv_negModelD lab
  refine exists_tautologicalEquiv_of_model T T' hτ hσ h0 (β := β) rfl hb M.negRetract e hp hn
    (M.negRetract_comp_hochschildX_castSucc r) (M.negRetract_comp_hochschildWedge_castSucc r)
    fun l => ?_
  obtain ⟨hs0, hsa⟩ := mul_swap_apply hπ hlast
  rw [hochschildClass_stabilised T T' hs0 hsa hτ
    ((Fm.operatorHom _ _ M.extend).comp M.extendEnd)
    (fun g hg => Fm.operator_mem_biCentralizer (M.extend_mapRange_mem_biCentralizer ⟨g, hg⟩) 1)
    (fun q => ?_) (fun p q => ?_) (Subtype.ext (T'.isTwistedAction.ξ_sq _)) h0 rfl hb l ?_]
  · refine (M.negRetract_comp_negOperator (T.correctedHomotopy r l) 1).trans ?_
    rw [hochschildEnd_correctedHomotopy]
    rfl
  · refine ((T.extend π hπ hlast).negCrossing_u i hz l).trans ?_
    refine congrArg₂ (· - ·) rfl (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) hξl.symm
      (congrArg (Fm.operator _ _ · (-1)) (extend_ξ_castSucc T π hπ hlast (Fin.last m)))))
    exact congrArg (fun p => hThree l _ _ ((Fm _ _ M.extend).xr p : Module.End k _))
      (hπ (Fin.last m))
  · refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
      simp [Fm.operatorHom_apply, Fm.p0_operator, Fm.p1_operator, Fm.p2_operator, Fm.p0_xr,
        Fm.p1_xr, Fm.p2_xr] <;>
      rfl
  · change Fm.operatorHom _ _ M.extend (M.extendEnd _) =
      Fm.operator _ _ (M.extendEnd _) (-1) * Fm.operator _ _ (M.extendEnd _) (-1)
    rw [Fm.operator_mul, neg_mul_neg, one_mul, ← map_mul, Fm.operatorHom_apply]

end TwistedAction

/-- For a single cycle the y-ified homology of a stabilised word is, up to a shift, that of the
word compatibly with the tautological operators for matching base points. -/
theorem exists_tautologicalEquiv_stabilisedWord (b : Bool) (w : List (Fin (m + 1 - 1) × Bool)) :
    let σ := (Braid.BraidGroup.toPerm (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))⁻¹
    let σ' := (Braid.BraidGroup.toPerm (m + 1 + 1) (Braid.BraidGroup.mk (m + 1 + 1)
      (FreeGroup.mk (stabilisedWord m b w))))⁻¹
    let T := rouquierAction k (m + 1) w
    let T' := rouquierAction k (m + 1 + 1) (stabilisedWord m b w)
    let r := σ (Fin.last m)
    ∀ (hσ : ∀ i, σ.SameCycle r i) (hσ' : ∀ i, σ'.SameCycle r.castSucc i),
    ∃ e : T'.YifiedHomology ≃ₗ[k] T.YifiedHomology,
      (∀ a j c : ℤ, (T'.homologyPiece a j c).map e.toLinearMap = T.homologyPiece
        (a + if b then 1 else 3) (j + if b then 0 else -1) (c + if b then -1 else 0)) ∧
      e.toLinearMap ∘ₗ T'.xAct r.castSucc = T.xAct r ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T'.yAct (Quotient.mk _ r.castSucc) =
        T.yAct (Quotient.mk _ r) ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T'.thetaAct r.castSucc = T.thetaAct r ∘ₗ e.toLinearMap ∧
      ∀ l : ℕ, e.toLinearMap ∘ₗ
          T'.tautologicalHomology (fun _ => r.castSucc) (mk_eq_of_forall_sameCycle hσ') l =
        T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l ∘ₗ e.toLinearMap := by
  intro σ σ' T T' r hσ hσ'
  obtain ⟨hπ, hlast⟩ := stabilisedWord_perm_mul_swap b w
  let s := Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))
  have h : σ' = σ' * s * s := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hc : ∀ i, (σ' * s * s).SameCycle r.castSucc i := fun i => h ▸ hσ' i
  have hM := isHomBounded_rouquierEH (k := k) w
  cases b with
  | true =>
    have he := htpyEquiv_positiveEH_tensor_of (k := k)
      (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)) (htpyEquiv_rouquierEH_map_extend k (m + 1) w)
    obtain ⟨e₁, hp₁, hy₁, hn₁, hl₁⟩ := exists_tautologicalEquiv_word (stabilisedWord m true w)
      ((T.extend _ hπ hlast).posCrossing ⟨m, Nat.lt_succ_self m⟩) h (hM.extend.fp _ _) he
      r.castSucc hσ' hc
    obtain ⟨e₂, hp₂, hx₂, hy₂, hθ₂, hl₂⟩ :=
      T.exists_tautologicalEquiv_posCrossing hπ hlast hσ hc
    exact ⟨e₁.trans e₂, fun a j c => (map_trans_of_map (hp₁ a j c) (hp₂ a j c)).trans (by simp),
      intertwine_trans k _ _ (hn₁ _).1 hx₂, intertwine_trans k _ _ hy₁ hy₂,
      intertwine_trans k _ _ (hn₁ _).2 hθ₂, fun l => intertwine_trans k _ _ (hl₁ l) (hl₂ l)⟩
  | false =>
    have he := htpyEquiv_negativeEH_tensor_of (k := k)
      (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)) (htpyEquiv_rouquierEH_map_extend k (m + 1) w)
    obtain ⟨e₁, hp₁, hy₁, hn₁, hl₁⟩ := exists_tautologicalEquiv_word (stabilisedWord m false w)
      ((T.extend _ hπ hlast).negCrossing ⟨m, Nat.lt_succ_self m⟩) h (hM.extend.fm _ _) he
      r.castSucc hσ' hc
    obtain ⟨e₂, hp₂, hx₂, hy₂, hθ₂, hl₂⟩ :=
      T.exists_tautologicalEquiv_negCrossing hπ hlast hσ hc
    exact ⟨e₁.trans e₂, fun a j c => (map_trans_of_map (hp₁ a j c) (hp₂ a j c)).trans (by simp),
      intertwine_trans k _ _ (hn₁ _).1 hx₂, intertwine_trans k _ _ hy₁ hy₂,
      intertwine_trans k _ _ (hn₁ _).2 hθ₂, fun l => intertwine_trans k _ _ (hl₁ l) (hl₂ l)⟩

/-- Stabilisation preserves the relation that the tautological operators respect. -/
theorem tautologicalRel_stabilisation (k : Type) [CommRing k] {ι : Type} (n : ℕ) (hn : 0 < n)
    (w : List (Fin (n - 1) × Bool)) (e : Bool) (lab : Fin n → ι) (lab' : Fin (n + 1) → ι) :
    TautologicalRel k (⟨n + 1, ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2), lab'⟩ :
        (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) ⟨n, w, lab⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h0, ha, hb⟩ := stabilisedWord_perm e w
  obtain ⟨hcast, hold⟩ := sameCycle_of_inserted h0 ha hb
  refine ⟨⟨fun ⟨r, h⟩ => ⟨_, hold r h⟩, fun ⟨r, h⟩ => ⟨_, hcast fun i => ?_⟩⟩,
    fun r hr r' hr' => ?_⟩
  · exact (h _).symm.trans (h i)
  obtain ⟨g, hp, hx, hy, hθ, hl⟩ :=
    exists_tautologicalEquiv_stabilisedWord (k := k) e w (hold r hr) (hcast (hold r hr))
  refine ⟨_, _, _, g, isMarkovShift_stabilisation w _ (fun i => ⟨i.val, by omega⟩) e lab lab', hp,
    ?_, ?_, ?_, fun l => ?_⟩
  · rw [← xAct_eq_of_sameCycle _ (hr _), ← xAct_eq_of_sameCycle _ (hr' _)]
    exact hx
  · rw [← yAct_eq_of_sameCycle _ (hr _), ← yAct_eq_of_sameCycle _ (hr' _)]
    exact hy
  · rw [← thetaAct_rouquierAction_eq _ hr, ← thetaAct_rouquierAction_eq _ hr']
    exact hθ
  · have h₁ := (rouquierAction k (m + 1 + 1) (stabilisedWord m e w))
      |>.tautologicalHomology_eq_of_sameCycle hr (hcast (hold r hr)) l
    have h₂ := (rouquierAction k (m + 1) w).tautologicalHomology_eq_of_sameCycle
      hr' (hold r hr) l
    exact (congrArg (g.toLinearMap ∘ₗ ·) h₁).trans
      ((hl l).trans (congrArg (· ∘ₗ g.toLinearMap) h₂.symm))

end Soergel
