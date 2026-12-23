/-
The values of the pictures of the positive braids in the bent cube.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorBendLanes
import Canon.Lemmas.Skein.SLnCounit.InteriorNestedTurns

/-!
# The braids in the bent cube

The pictures of the positive braids in the bent cube are diagrams with all ends on the bottom,
whose values have the entries of the braids followed by nested caps. So their sum with the
coefficients of the relation of a sink next to a source has the entries of two sinks.

## Main results

* `Skein.SLnCounit.exists_braidBend_diagrams`: the diagrams and their sum.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ) (σ : Equiv.Perm (Fin n))

/-- The picture of a positive braid in the ball is the figure of its lanes. -/
theorem ballCubeFigure_braid :
    ballCubeFigure v (WebPicture.braid σ) =
      (((braidLanes σ).points (colour v : VectorCat R n v)).figure).1 :=
  Eq.trans (congrArg _ (Fin.rev_surjective.iUnion_comp fun i : Fin n =>
      WebPicture.strand (WebPicture.strandPos n i) (WebPicture.strandPos n (σ i))
        (((i : ℝ) + 1) / n)).symm) (ballCubeFigure_strands v _ _ _ _ _ _)

/-- The lanes of a positive braid are ordered at both ends. -/
theorem strictMono_braidLanes :
    StrictMono (fun p => ((braidLanes σ).pos p 0).2) ∧
      StrictMono fun q => ((braidLanes σ).pos (revConjInv σ q) 1).2 := by
  constructor <;> intro p q h <;> have := strictMono_strandPos (Fin.rev_lt_rev.2 h)
  · simp only [braidLanes_pos_zero]
    linarith
  · simp only [braidLanes_pos_one, revConjInv, Equiv.Perm.mul_apply, Fin.revPerm_apply,
      Fin.rev_rev, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    linarith

/-- The ranks of the lanes below the turns differ. -/
theorem injective_lowerRank : Function.Injective (lowerRank n) := by
  have hle : ∀ p : Fin n, braidHeight p ≤ 1 := fun p => by
    rw [braidHeight, div_le_one (Nat.cast_pos.2 p.pos)]
    exact_mod_cast (Fin.rev p).isLt
  intro p q h
  induction p using Fin.addCases with
  | left a =>
    induction q using Fin.addCases with
    | left b =>
      simp only [lowerRank, Fin.append_left] at h
      rw [strictAnti_braidHeight.injective h]
    | right b =>
      simp only [lowerRank, Fin.append_left, Fin.append_right] at h
      linarith [hle a, (Nat.cast_nonneg b.val : (0 : ℝ) ≤ (b.val : ℝ))]
  | right a =>
    induction q using Fin.addCases with
    | left b =>
      simp only [lowerRank, Fin.append_left, Fin.append_right] at h
      linarith [hle b, (Nat.cast_nonneg a.val : (0 : ℝ) ≤ (a.val : ℝ))]
    | right b =>
      simp only [lowerRank, Fin.append_right, add_left_inj, Nat.cast_inj] at h
      rw [Fin.ext h]

/-- **The value of the lanes below the turns**: the braid beside straight strands. -/
theorem sameEntries_lowerLanes :
    SameEntries (lanesVal (R := R) (n := n) v (lowerLanes σ) (lowerLetter n))
      (lanesVal (R := R) (n := n) v (braidLanes σ) (fun _ => false) ⊗ₘ
        𝟙 (⟨genPow true n⟩ : VectorCat R n v)) := by
  set E : Equiv.Perm (Fin (n + n)) :=
    finSumFinEquiv.permCongr ((revConjInv σ).sumCongr (Equiv.refl (Fin n))) with hE
  have hEl : ∀ p, E (Fin.castAdd n p) = Fin.castAdd n (revConjInv σ p) := fun p => by
    simp [hE, Equiv.permCongr_apply]
  have hEr : ∀ q, E (Fin.natAdd n q) = Fin.natAdd n q := fun q => by
    simp only [hE, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, finSumFinEquiv_apply_right]
  have hmono : ∀ (t : ℝ) (P : Fin (n + n) → Fin (n + n)) (e : Fin n → Fin n),
      (∀ p, P (Fin.castAdd n p) = Fin.castAdd n (e p)) →
      (∀ q, P (Fin.natAdd n q) = Fin.natAdd n q) →
      StrictMono (fun p => ((braidLanes σ).pos (e p) t).2) →
      StrictMono fun i => ((lowerLanes σ).pos (P i) t).2 := by
    intro t P e hl hr he i j hij
    obtain ⟨hs0, hs1⟩ := farScale_mem
    induction i using Fin.addCases with
    | left p =>
      induction j using Fin.addCases with
      | left p' =>
        simp only [hl, lowerLanes_pos_left, bandPlace]
        nlinarith [he (show p < p' from hij)]
      | right q =>
        simp only [hl, hr, lowerLanes_pos_left, lowerLanes_pos_right]
        linarith [(bandPlace_mem ((braidLanes σ).pos_mem (e p) t).2).2,
          (horsePlace_true_mem q).1]
    | right q =>
      induction j using Fin.addCases with
      | left p =>
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right q' =>
        have := strictMono_farPos n
          (show q < q' from Fin.lt_def.2 (Nat.lt_of_add_lt_add_left (Fin.lt_def.1 hij)))
        simp only [hr, lowerLanes_pos_right, horsePlace, if_true]
        linarith
  obtain ⟨h0, h1⟩ := strictMono_braidLanes σ
  have hbraid : Realises v (lowerLetter n) (lowerRank n)
      (List.ofFn fun p : Fin n => Fin.castAdd n p)
      (List.ofFn fun p : Fin n => Fin.castAdd n (revConjInv σ p))
      (lanesVal (R := R) (n := n) v (braidLanes σ) fun _ => false) := by
    refine ⟨n, braidLanes σ, Fin.castAdd n, revConjInv σ, rfl, rfl, h0, h1, ?_, ?_⟩
    · rw [show lowerRank n ∘ Fin.castAdd n = braidHeight from
        funext fun p => by simp [lowerRank]]
      exact layered_pictureLanes _ _ _ _ _ _ _ fun _ _ _ _ => Iff.rfl
    · rw [show lowerLetter n ∘ Fin.castAdd n = fun _ => false from
        funext fun p => by simp [lowerLetter]]
      exact SameEntries.refl _
  have hrest := Realises.id (v := v) (lowerLetter n) (lowerRank n)
    (List.ofFn fun q : Fin n => Fin.natAdd n q) (X := (⟨genPow true n⟩ : VectorCat R n v))
    ((strandCount_genPow true n).trans (List.length_ofFn).symm)
  have hall : Realises v (lowerLetter n) (lowerRank n)
      ((List.ofFn fun p : Fin n => Fin.castAdd n p) ++ List.ofFn fun q : Fin n => Fin.natAdd n q)
      ((List.ofFn fun p : Fin n => Fin.castAdd n (revConjInv σ p)) ++
        List.ofFn fun q : Fin n => Fin.natAdd n q)
      (lanesVal (R := R) (n := n) v (lowerLanes σ) (lowerLetter n)) := by
    refine ⟨n + n, lowerLanes σ, id, E, ?_, ?_, hmono 0 id id (fun _ => rfl) (fun _ => rfl) h0,
      hmono 1 E _ hEl hEr h1, layered_lowerLanes σ, SameEntries.refl _⟩
    · rw [← List.ofFn_fin_append]
      refine congrArg List.ofFn (funext fun i => ?_)
      induction i using Fin.addCases with
      | left p => simp only [Fin.append_left, id_eq]
      | right q => simp only [Fin.append_right, id_eq]
    · rw [← List.ofFn_fin_append]
      refine congrArg List.ofFn (funext fun i => ?_)
      induction i using Fin.addCases with
      | left p => simp only [Fin.append_left, Function.comp_apply, id_eq, hEl]
      | right q => simp only [Fin.append_right, Function.comp_apply, id_eq, hEr]
  refine hall.sameEntries (hbraid.tensorHom hrest) ?_
  rw [← List.ofFn_fin_append, List.map_ofFn, List.nodup_ofFn]
  refine injective_lowerRank.comp ?_
  rw [show Fin.append (fun p : Fin n => Fin.castAdd n p) (fun q : Fin n => Fin.natAdd n q) = id
    from funext fun i => by
      induction i using Fin.addCases with
      | left p => simp only [Fin.append_left, id_eq]
      | right q => simp only [Fin.append_right, id_eq]]
  exact Function.injective_id

/-- The entries of the lanes below the turns. -/
theorem entry_lowerLanes {F : Diagram (horseBoundary (R := R) n v) (horseBoundary n v)}
    (hF : F.figure = (strandTracks v (lowerLanes σ) (lowerLetter n)).figure)
    (g h m k : Fin n → Fin n) :
    entry (F.presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
        (isCentred_horseBoundary n v)) (List.ofFn g ++ List.ofFn h) (List.ofFn m ++ List.ofFn k) =
      if h = k then entry (lanesVal (R := R) (n := n) v (braidLanes σ) fun _ => false)
        (List.ofFn g) (List.ofFn m) else 0 := by
  obtain ⟨h0, h1⟩ := pts_horseBoundary_lanes (R := R) σ v
  rw [((sameEntries_lanesVal _ _ _ _ h0 h1 hF).trans (sameEntries_lowerLanes v σ)).2.2,
    entry_tensorHom _ _ (List.length_ofFn.trans (strandCount_strandTracks _ _ _).symm)
      (List.length_ofFn.trans (strandCount_strandTracks _ _ _).symm), entry_id]
  have hlen : (List.ofFn h).length = strandCount (⟨genPow true n⟩ : VectorCat R n v).word :=
    List.length_ofFn.trans (strandCount_genPow true n).symm
  by_cases hk : h = k
  · rw [if_pos hk, if_pos ⟨hlen, by rw [hk]⟩, mul_one]
  · rw [if_neg hk, if_neg fun e => hk (List.ofFn_injective e.2), mul_zero]

/-- The objects below the turns have two rows of strands. -/
theorem strandCount_horseBoundary :
    strandCount (horseBoundary (R := R) n v).evalObj.word = n + n := by
  obtain ⟨F, hF⟩ := (strandTracks (R := R) (n := n) v (lowerLanes (1 : Equiv.Perm (Fin n)))
    (lowerLetter n)).exists_diagram _ _ (pts_horseBoundary_lanes 1 v).1
      (pts_horseBoundary_lanes 1 v).2
  exact (sameEntries_lanesVal (v := v) _ _ (isCentred_horseBoundary n v)
    (isCentred_horseBoundary n v) (pts_horseBoundary_lanes 1 v).1
      (pts_horseBoundary_lanes 1 v).2 hF).1.trans (strandCount_strandTracks _ _ _)

/-- The nested turns as a diagram on the places of the bottom, with their entries. -/
theorem exists_bendTurns :
    ∃ U : Diagram (horseBoundary (R := R) n v) (∅ : Boundary (VectorCat R n v)),
      U.strandFigure = (⋃ p, (curveFigure (fun s => ((1 / 2 : ℝ),
        turnCurve (1 / 12) (bendStart n p) (1 - bendStart n p) (bendTop n p)
          (2 * bendTop n p * s))) (fun _ => (1, 0, 0)) 1 (colour v : VectorCat R n v)).1) ∧
      U.couponFigure = ∅ ∧ ∀ m k : Fin n → Fin n,
        entry (U.presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
          Boundary.isCentred_empty) (List.ofFn m ++ List.ofFn k) [] =
          ∏ p, capMat v (m p, k p.rev) PUnit.unit := by
  have key : ∀ {X : Boundary (VectorCat R n v)} (hX : X.IsCentred),
      turnBoundary v (isNestedTurns_bend n) = X →
      ∃ U : Diagram X (∅ : Boundary (VectorCat R n v)),
        U.strandFigure = (⋃ p, (curveFigure (fun s => ((1 / 2 : ℝ),
          turnCurve (1 / 12) (bendStart n p) (1 - bendStart n p) (bendTop n p)
            (2 * bendTop n p * s))) (fun _ => (1, 0, 0)) 1 (colour v : VectorCat R n v)).1) ∧
        U.couponFigure = ∅ ∧ ∀ m k : Fin n → Fin n,
          entry (U.presentedVal (VectorCat.isRibbon_twist v) hX Boundary.isCentred_empty)
            (List.ofFn m ++ List.ofFn k) [] = ∏ p, capMat v (m p, k p.rev) PUnit.unit := by
    rintro X hX rfl
    exact exists_nestedTurns v (isNestedTurns_bend n)
  exact key _ (turnBoundary_bend v)

/-- **A bent braid**: a diagram with the figure of the picture and the entries of the braid
followed by nested caps. -/
theorem exists_braidBend :
    ∃ D : Diagram (horseBoundary (R := R) n v) (∅ : Boundary (VectorCat R n v)),
      D.strandFigure = (⋃ i, (curveFigure (braidEdge n σ i) (fun _ => (1, 0, 0)) 1
        (colour v : VectorCat R n v)).1) ∧
      D.couponFigure = ∅ ∧ ∀ g h : Fin n → Fin n,
        entry (D.presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
          Boundary.isCentred_empty) (List.ofFn g ++ List.ofFn h) [] =
          ∑ m : Fin n → Fin n, entry (lanesVal (R := R) (n := n) v (braidLanes σ) fun _ => false)
            (List.ofFn g) (List.ofFn m) * ∏ p, capMat v (m p, h p.rev) PUnit.unit := by
  obtain ⟨D, hD⟩ := exists_bentStage σ 0 v
  obtain ⟨H, hH⟩ := exists_bentStage σ 1 v
  obtain ⟨U, hU, hU', hUe⟩ := exists_bendTurns (n := n) v
  obtain ⟨F, hF, hS⟩ := exists_bend_isStack σ v hH hU hU'
  obtain ⟨hf, hf'⟩ := figure_of_braidBendShape σ v hD
  refine ⟨D, by simpa only [braidBendEdge_zero] using hf, hf', fun g h => ?_⟩
  rw [presentedVal_bentStage σ v hD hH, entry_presentedVal_isStack hS
    (isCentred_horseBoundary n v) (isCentred_horseBoundary n v) Boundary.isCentred_empty]
  refine (sum_stateList (strandCount_horseBoundary v) fun l =>
    entry (F.presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
      (isCentred_horseBoundary n v)) (List.ofFn g ++ List.ofFn h) l *
    entry (U.presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
      Boundary.isCentred_empty) l []).trans ?_
  rw [← (Fin.appendEquiv n n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, List.ofFn_fin_append]
  rw [Finset.sum_eq_single h]
  · simp [entry_lowerLanes v σ hF, hUe]
  · intro k _ hk
    simp [entry_lowerLanes v σ hF, Ne.symm hk]
  · simp

/-- **The pictures of the positive braids in the bent cube**: they are diagrams with all ends on
the bottom, and the sum of their entries with the coefficients of the relation of a sink next to a
source is the product of the weights of two sinks. -/
theorem exists_braidBend_diagrams :
    ∃ D : Equiv.Perm (Fin n) →
        Diagram (horseBoundary (R := R) n v) (∅ : Boundary (VectorCat R n v)),
      (∀ σ, (D σ).strandFigure = (⋃ i, (curveFigure (braidEdge n σ i) (fun _ => (1, 0, 0)) 1
          (colour v : VectorCat R n v)).1) ∧ (D σ).couponFigure = ∅) ∧
      ∀ g h : Fin n → Fin n,
        ∑ σ : Equiv.Perm (Fin n), ((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
            (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) *
            entry ((D σ).presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
              Boundary.isCentred_empty) (List.ofFn g ++ List.ofFn h) [] =
          vertexOut v g * vertexOut v h := by
  choose D hD hD' hDe using fun σ : Equiv.Perm (Fin n) => exists_braidBend (R := R) v σ
  refine ⟨D, fun σ => ⟨hD σ, hD' σ⟩, fun g h => ?_⟩
  obtain ⟨X, hX, hXp, e, E, hE, hsum⟩ :=
    exists_braid_diagrams (n := n) v (VectorCat.isRibbon_twist v)
  have hval : ∀ σ a b, entry (lanesVal (R := R) (n := n) v (braidLanes σ) fun _ => false) a b =
      entry ((E σ).presentedVal (VectorCat.isRibbon_twist v) hX hX) a b := fun σ a b => by
    have hpts : ∀ (t : ℝ) (f : Fin n → Fin n), Function.Surjective f →
        (∀ p, (braidLanes σ).pos p t = (1 / 2, (3 - WebPicture.strandPos n (f p)) / 6)) →
        X.pts = ((strandTracks (R := R) (n := n) v (braidLanes σ) fun _ => false).boundary t).pts :=
      fun t f hf hp => hXp.trans (hf.range_comp _ |>.symm.trans
        (congrArg range (funext fun p => Prod.ext (hp p).symm rfl)))
    have hfig : (E σ).figure =
        (strandTracks (R := R) (n := n) v (braidLanes σ) fun _ => false).figure :=
      Prod.ext ((hE σ).1.trans (ballCubeFigure_braid v σ)) ((hE σ).2.trans (by
        simp [MovingPoints.figure]))
    exact ((sameEntries_lanesVal _ _ hX hX
      (hpts 0 Fin.rev Fin.rev_surjective (braidLanes_pos_zero σ))
      (hpts 1 (σ ∘ Fin.rev) (σ.surjective.comp Fin.rev_surjective) (braidLanes_pos_one σ))
      hfig).2.2 a b).symm
  simp only [hDe, hval, Finset.mul_sum]
  rw [Finset.sum_comm, ← sum_entry_vertexPair_capMat v e g h, ← hsum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← entryLinear_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, smul_eq_mul, entryLinear_apply]
  ring

end Skein.SLnCounit

end
