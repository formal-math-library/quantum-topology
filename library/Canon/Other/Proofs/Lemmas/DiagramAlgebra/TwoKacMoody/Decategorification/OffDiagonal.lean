import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.LabelSwap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.SigmaSlides
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.StrandPowerClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.Straightening

/-!
# Divided powers of different colours commute

For `i ≠ j` the comparison 2-arrow `E i F j → F j E i` of a 2-Kac–Moody algebra is invertible of
degree zero and the dots and crossings of both colours slide through it, so the idempotents of the
divided powers pass its powers and the classes of `E i ^ (a)` and `F j ^ (b)` commute.

## Main statements

* `Canon.TwoKacMoody.mul_of_dividedSummand_pos_neg_comm`: the classes commute.
* `Canon.twoKacMoodyDividedFamily_value_pos_neg_comm`,
  `Canon.gradedTwoKacMoodyFamily_value_pos_neg_comm`: the same for the values of divided letters.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe u

namespace TwoKacMoody

open Generator SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I : Type u} {X k Γ : Type*} [AddCommGroup X] [CommRing k] [AddCommGroup Γ]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C X}
  {deg : X → TwoKacMoody.Generator I → Γ} {Q : I → I → MvPolynomial (Fin 2) k}

/-- Degrees under which the comparison of two colours and its inverse have degree zero. -/
def IsSigmaGrading (R : GeneralizedRootDatum C X) (deg : X → Generator I → Γ) : Prop :=
  ∀ ⦃i j : I⦄, i ≠ j → ∀ lam, deg lam (crossInv i j) = 0 ∧
    deg (lam + R.root i - R.root j) (unit j) + deg (lam - R.root j) (cross j i) +
      deg lam (counit j) = 0

lemma isSigmaGrading_zero : IsSigmaGrading R fun _ _ => (0 : Γ) := fun _ _ _ _ =>
  ⟨rfl, by simp⟩

lemma isSigmaGrading_degree [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I}
    (R : RootDatum D X) : IsSigmaGrading R.toGeneralized (Generator.degree R) := fun i j _ lam => by
  refine ⟨rfl, ?_⟩
  show (D.d j : ℤ) * (1 + R.coroot j (lam + R.root i - R.root j)) + -D.dot j i +
    D.d j * (1 - R.coroot j lam) = 0
  rw [map_sub, map_add, R.coroot_root, R.coroot_root, D.a_self, CartanDatum.dot]
  ring

variable (hdeg : IsBalanced R deg) (hσ : IsSigmaGrading R deg) {i j : I} (hij : i ≠ j)

variable (Q) in
/-- The comparison of two colours and its inverse. -/
def sigmaSwap : (presentation R deg Q).LabelSwap (pos i) (neg j) where
  hom := sigma k R deg i j
  inv := (quiver R deg).slice k [] (crossInv i j) []
  hom_mem lam := by
    refine mul_mem_homogeneousDiagrams (y := [neg j, pos i, pos j, neg j])
      (mul_mem_homogeneousDiagrams (y := [neg j, pos j, pos i, neg j])
        (slice_mem_homogeneous _ _ _ _ _ _ rfl rfl rfl)
        (slice_mem_homogeneous _ _ _ _ _ _ rfl rfl rfl) rfl)
      (slice_mem_homogeneous _ _ _ _ _ _ rfl rfl rfl) ?_
    simpa [GeneralizedRootDatum.seqWeight, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      using (hσ hij lam).2
  inv_mem lam := slice_mem_homogeneous _ _ _ _ _ _ rfl rfl (hσ hij _).1
  hom_inv lam := Congr.of_relation_sub (Relation.sigmaInv lam hij)
  inv_hom lam := Congr.of_relation_sub (Relation.invSigma lam hij)

/-- A dot among upward strands of colour `i` passes the comparison. -/
lemma strandDot_mem_leftPassing (hdeg : IsBalanced R deg) (a b p : ℕ) :
    strandDot k R deg i a p ∈ (sigmaSwap Q hσ hij).leftPassing a b := by
  unfold strandDot
  split_ifs with hp
  · have h1 : dotAt k R deg [] i [] ∈ (sigmaSwap Q hσ hij).leftPassing 1 1 :=
      ⟨slice_mem_diagrams_of_eq _ _ _ rfl rfl, fun lam => by
        simpa [LabelSwap.powers, LabelSwap.single, sigmaSwap, dotAt, quiver_whisker_slice] using
          dot_mul_sigma (Q := Q) hdeg hij lam⟩
    have h := LabelSwap.whisker_mem_leftPassing _ (LabelSwap.mem_leftPassing_of_one _ h1 b) p
      (a - 1 - p)
    rw [show p + (1 + (a - 1 - p)) = a by omega] at h
    simpa [dotAt, quiver_whisker_slice] using h
  · exact zero_mem _

/-- A crossing among upward strands of colour `i` passes the comparison. -/
lemma strandCrossing_mem_leftPassing (hdeg : IsBalanced R deg) (a b p : ℕ) :
    strandCrossing k R deg i a p ∈ (sigmaSwap Q hσ hij).leftPassing a b := by
  unfold strandCrossing
  split_ifs with hp
  · have h1 : (quiver R deg).slice k [] (cross i i) [] ∈ (sigmaSwap Q hσ hij).leftPassing 2 1 :=
      ⟨slice_mem_diagrams_of_eq _ _ _ rfl rfl, fun lam => by
        simpa [LabelSwap.powers, LabelSwap.single, sigmaSwap, quiver_whisker_slice,
          List.replicate_succ] using cross_mul_sigma (Q := Q) hdeg i j lam⟩
    have h := LabelSwap.whisker_mem_leftPassing _ (LabelSwap.mem_leftPassing_of_one _ h1 b) p
      (a - 2 - p)
    rw [show p + (2 + (a - 2 - p)) = a by omega] at h
    simpa [quiver_whisker_slice] using h
  · exact zero_mem _

/-- The idempotent of the divided power of upward strands passes the comparison. -/
lemma dividedIdempotentPos_mem_leftPassing (hdeg : IsBalanced R deg) (a b : ℕ) :
    dividedIdempotentPos k R deg i a ∈ (sigmaSwap Q hσ hij).leftPassing a b := by
  let P := (sigmaSwap Q hσ hij).leftPassing a b
  let D : ℕ → P := fun p => ⟨_, strandDot_mem_leftPassing hσ hij hdeg a b p⟩
  let T : ℕ → P := fun p => ⟨_, strandCrossing_mem_leftPassing hσ hij hdeg a b p⟩
  have e₁ : (staircase D a).1 = staircase (strandDot k R deg i a) a := map_staircase P.subtype D a
  have e₂ : (longestWord T a).1 = longestWord (strandCrossing k R deg i a) a :=
    map_longestWord P.subtype T a
  have h := (staircase D a * longestWord T a).2
  rwa [Subring.coe_mul, e₁, e₂] at h

lemma dualPath_replicate (c : ℕ) :
    (strandDuals (k := k) (Q := Q) hdeg).dualPath (List.replicate c j) =
      List.replicate c (neg j) := by
  simp [strandDuals, StrandDuals.dualPath, List.map_replicate]

lemma mem_diagrams_letters {c : ℕ} {f : (quiver R deg).DiagramAlgebra k}
    (hf : f ∈ (quiver R deg).diagrams k (List.replicate c (pos j)) (List.replicate c (pos j))) :
    f ∈ (quiver R deg).diagrams k
      ((List.replicate c j).map (strandDuals (k := k) (Q := Q) hdeg).letter)
      ((List.replicate c j).map (strandDuals (k := k) (Q := Q) hdeg).letter) := by
  simpa [strandDuals, List.map_replicate] using hf

lemma mate_replicate_mem {c : ℕ} {f : (quiver R deg).DiagramAlgebra k}
    (hf : f ∈ (quiver R deg).diagrams k (List.replicate c (pos j)) (List.replicate c (pos j))) :
    (strandDuals (k := k) (Q := Q) hdeg).mate (List.replicate c j) (List.replicate c j) f ∈
      (quiver R deg).diagrams k (List.replicate c (neg j)) (List.replicate c (neg j)) := by
  have h := StrandDuals.mate_mem (strandDuals (k := k) (Q := Q) hdeg)
    (mem_diagrams_letters (Q := Q) hdeg hf)
  rwa [dualPath_replicate] at h

/-- The endomorphisms of upward strands whose mates pass the comparison. -/
def matePassing (a b : ℕ) : Subring ((quiver R deg).DiagramAlgebra k) where
  carrier := {f | f ∈ (quiver R deg).diagrams k (List.replicate b (pos j))
      (List.replicate b (pos j)) ∧
    (strandDuals (k := k) (Q := Q) hdeg).mate (List.replicate b j) (List.replicate b j) f ∈
      (sigmaSwap Q hσ hij).rightPassing a b}
  one_mem' := ⟨one_mem_diagrams _, by
    refine LabelSwap.mem_rightPassing_of_congr (sigmaSwap Q hσ hij) (one_mem _)
      (mate_replicate_mem (Q := Q) hdeg (one_mem_diagrams _)) fun lam => ?_
    have h := (StrandDuals.mate_one (strandDuals (k := k) (Q := Q) hdeg)
      (List.replicate b j) lam).symm
    rwa [dualPath_replicate] at h⟩
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨neg_mem hx.1, by rw [map_neg]; exact neg_mem hx.2⟩
  mul_mem' {x y} hx hy := by
    refine ⟨mul_mem_diagrams hx.1 hy.1, LabelSwap.mem_rightPassing_of_congr
      (sigmaSwap Q hσ hij) (mul_mem hy.2 hx.2)
      (mate_replicate_mem (Q := Q) hdeg (mul_mem_diagrams hx.1 hy.1)) fun lam => ?_⟩
    have h := StrandDuals.mate_mul (lam := lam) (strandDuals (k := k) (Q := Q) hdeg)
      (mem_diagrams_letters (Q := Q) hdeg hx.1)
      (mem_diagrams_letters (Q := Q) hdeg hy.1)
    rwa [dualPath_replicate] at h

variable (b : ℕ)

/-- An endomorphism of adjacent upward strands whose mate passes has one among more of them. -/
lemma whisker_mem_matePassing {a c : ℕ} {g : (quiver R deg).DiagramAlgebra k}
    (hg : g ∈ matePassing (Q := Q) hdeg hσ hij a c) (u v : ℕ) :
    (quiver R deg).whisker k (List.replicate u (pos j)) (List.replicate v (pos j)) g ∈
      matePassing (Q := Q) hdeg hσ hij a (u + (c + v)) := by
  set D := strandDuals (k := k) (Q := Q) hdeg
  have hw : ∀ n : ℕ, D.dualPath (List.replicate n j) = List.replicate n (neg j) := fun n => by
    simp [D, strandDuals, StrandDuals.dualPath, List.map_replicate]
  have hl : ∀ n : ℕ, (List.replicate n j).map D.letter = List.replicate n (pos j) := fun n => by
    simp [D, strandDuals, List.map_replicate]
  have hgd : g ∈ (quiver R deg).diagrams k ((List.replicate c j).map D.letter)
      ((List.replicate c j).map D.letter) := (hl c).symm ▸ hg.1
  have hm : (quiver R deg).whisker k (List.replicate u (pos j)) (List.replicate v (pos j)) g ∈
      (quiver R deg).diagrams k (List.replicate (u + (c + v)) (pos j))
        (List.replicate (u + (c + v)) (pos j)) :=
    whisker_mem_diagrams_of_eq (S := presentation R deg Q) hg.1 _ _
      (by simp [List.replicate_append_replicate, add_assoc])
      (by simp [List.replicate_append_replicate, add_assoc])
  refine ⟨hm, LabelSwap.mem_rightPassing_of_congr _
    (show _ ∈ (sigmaSwap Q hσ hij).rightPassing a (u + (c + v)) from
      show u + (c + v) = v + (c + u) by omega ▸ LabelSwap.whisker_mem_rightPassing _ hg.2 v u)
    (hw (u + (c + v)) ▸ D.mate_mem ((hl (u + (c + v))).symm ▸ hm)) fun lam => ?_⟩
  have h := (D.mate_whisker (lam := lam) (List.replicate u j) (List.replicate v j) hgd).symm
  simpa [List.replicate_append_replicate, add_assoc, hw, hl, D] using h

/-- The mate of a dot among upward strands of colour `j` passes the comparison. -/
lemma strandDot_mem_matePassing (a p : ℕ) :
    strandDot k R deg j b p ∈ matePassing (Q := Q) hdeg hσ hij a b := by
  unfold strandDot
  split_ifs with hp
  · have hd : (strandDuals (k := k) (Q := Q) hdeg).mate [j] [j]
        ((quiver R deg).slice k [] (dot j) []) ∈ (quiver R deg).diagrams k [neg j] [neg j] :=
      StrandDuals.mate_mem (x := [j]) (y := [j]) _ (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
    have h1 : dotAt k R deg [] j [] ∈ matePassing (Q := Q) hdeg hσ hij a 1 :=
      ⟨slice_mem_diagrams_of_eq _ _ _ rfl rfl, LabelSwap.mem_rightPassing_of_one _
        (c := 1) ⟨hd, fun lam => by
          simpa [LabelSwap.powers, LabelSwap.single, sigmaSwap, dotAt] using
            mateDot_mul_sigma (Q := Q) hdeg hij lam⟩ a⟩
    have h := whisker_mem_matePassing hdeg hσ hij h1 p (b - 1 - p)
    rw [show p + (1 + (b - 1 - p)) = b by omega] at h
    simpa [dotAt, quiver_whisker_slice] using h
  · exact zero_mem _

/-- The mate of a crossing among upward strands of colour `j` passes the comparison. -/
lemma strandCrossing_mem_matePassing (a p : ℕ) :
    strandCrossing k R deg j b p ∈ matePassing (Q := Q) hdeg hσ hij a b := by
  unfold strandCrossing
  split_ifs with hp
  · have hd : (strandDuals (k := k) (Q := Q) hdeg).mate [j, j] [j, j]
        ((quiver R deg).slice k [] (cross j j) []) ∈
          (quiver R deg).diagrams k [neg j, neg j] [neg j, neg j] :=
      StrandDuals.mate_mem (x := [j, j]) (y := [j, j]) _ (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
    have h1 : (quiver R deg).slice k [] (cross j j) [] ∈
        matePassing (Q := Q) hdeg hσ hij a 2 :=
      ⟨slice_mem_diagrams_of_eq _ _ _ rfl rfl, LabelSwap.mem_rightPassing_of_one _
        (c := 2) ⟨hd, fun lam => by
          simpa [LabelSwap.powers, LabelSwap.single, sigmaSwap, List.replicate_succ] using
            mateCross_mul_sigma (Q := Q) hdeg i j lam⟩ a⟩
    have h := whisker_mem_matePassing hdeg hσ hij h1 p (b - 2 - p)
    rw [show p + (2 + (b - 2 - p)) = b by omega] at h
    simpa [quiver_whisker_slice] using h
  · exact zero_mem _

include hdeg in
/-- The idempotent of the divided power of downward strands passes the comparison. -/
lemma dividedIdempotent_neg_mem_rightPassing (a : ℕ) :
    dividedIdempotent k R deg Q (neg j) b ∈ (sigmaSwap Q hσ hij).rightPassing a b := by
  let P := matePassing (Q := Q) hdeg hσ hij a b
  let D : ℕ → P := fun p => ⟨_, strandDot_mem_matePassing hdeg hσ hij b a p⟩
  let T : ℕ → P := fun p => ⟨_, strandCrossing_mem_matePassing hdeg hσ hij b a p⟩
  have e₁ : (staircase D b).1 = staircase (strandDot k R deg j b) b := map_staircase P.subtype D b
  have e₂ : (longestWord T b).1 = longestWord (strandCrossing k R deg j b) b :=
    map_longestWord P.subtype T b
  have h := (longestWord T b * staircase D b).2.2
  rw [Subring.coe_mul, e₁, e₂, strandDuals_mate_replicate] at h
  exact h

include hdeg hσ hij in
/-- For different colours the classes of an upward and a downward divided power commute. -/
theorem mul_of_dividedSummand_pos_neg_comm (hQ : ∀ i, Q i i = 0) (a : ℕ) (s t : Γ)
    {lam ν ν' mu : X}
    (hP : ν + (quiver R deg).pathWeight (List.replicate a (pos i)) = mu)
    (hN : lam + (quiver R deg).pathWeight (List.replicate b (neg j)) = ν)
    (hP' : lam + (quiver R deg).pathWeight (List.replicate a (pos i)) = ν')
    (hN' : ν' + (quiver R deg).pathWeight (List.replicate b (neg j)) = mu) :
    TwoPresentation.K0.mul (presentation R deg Q) lam ν mu
        (TwoPresentation.K0.of (dividedSummand hdeg hQ (pos i) a s hP))
        (TwoPresentation.K0.of (dividedSummand hdeg hQ (neg j) b t hN)) =
      TwoPresentation.K0.mul (presentation R deg Q) lam ν' mu
        (TwoPresentation.K0.of (dividedSummand hdeg hQ (neg j) b t hN'))
        (TwoPresentation.K0.of (dividedSummand hdeg hQ (pos i) a s hP')) :=
  (sigmaSwap Q hσ hij).mul_of_pathSummand_comm a b s t
    (e := dividedIdempotent k R deg Q (pos i) a) (f := dividedIdempotent k R deg Q (neg j) b)
    (dividedIdempotentPos_mem_leftPassing hσ hij hdeg a b)
    (dividedIdempotent_neg_mem_rightPassing (Q := Q) hdeg hσ hij b a) hP hN hP' hN'
    (fun μ => dividedIdempotent_mem hdeg μ (pos i) a)
    (fun μ => dividedIdempotent_mem hdeg μ (neg j) b)
    (fun μ => isIdempotent_dividedIdempotent hdeg μ (pos i) a hQ)
    (fun μ => isIdempotent_dividedIdempotent hdeg μ (neg j) b hQ)

end TwoKacMoody

open TwoKacMoody SignedIndex

variable {I : Type u} {X k : Type*} [AddCommGroup X] [CommRing k] {i j : I}

/-- For different colours the values of an upward and a downward divided letter commute. -/
theorem twoKacMoodyDividedFamily_value_pos_neg_comm {C : GeneralizedCartanMatrix I}
    (R : GeneralizedRootDatum C X) (P : TwoKacMoodyParameters C k) (hij : i ≠ j) (lam mu : X)
    (a b : ℕ) (h : lam + R.lettersWeight [(pos i, a), (neg j, b)] = mu) :
    (twoKacMoodyDividedFamily R P).value lam mu [(pos i, a), (neg j, b)] =
      (twoKacMoodyDividedFamily R P).value lam mu [(neg j, b), (pos i, a)] := by
  have h₁ : lam + R.seqWeight (List.replicate b (neg j)) +
      R.seqWeight (List.replicate a (pos i)) = mu := by
    rw [← h]; simp [GeneralizedRootDatum.lettersWeight]; abel
  have h₂ : lam + R.seqWeight (List.replicate a (pos i)) +
      R.seqWeight (List.replicate b (neg j)) = mu := by
    rw [← h₁]; abel
  rw [twoKacMoodyDividedFamily_value_pair R P _ _ a b rfl h₁,
    twoKacMoodyDividedFamily_value_pair R P _ _ b a rfl h₂]
  exact mul_of_dividedSummand_pos_neg_comm _ isSigmaGrading_zero hij b P.Q_self a 0 0 _ _ _ _

/-- For different colours the graded values of an upward and a downward divided letter commute. -/
theorem gradedTwoKacMoodyFamily_value_pos_neg_comm [Module.Free ℤ X] [Module.Finite ℤ X]
    {D : CartanDatum I} (R : RootDatum D X) (P : KLRParameters D k) (hij : i ≠ j) (lam mu : X)
    (a b : ℕ) (h : lam + R.lettersWeight [(pos i, a), (neg j, b)] = mu) :
    (gradedTwoKacMoodyFamily R P).value lam mu [(pos i, a), (neg j, b)] =
      (gradedTwoKacMoodyFamily R P).value lam mu [(neg j, b), (pos i, a)] := by
  have h₁ : lam + R.seqWeight (List.replicate b (neg j)) +
      R.seqWeight (List.replicate a (pos i)) = mu := by
    rw [← h]; simp [RootDatum.lettersWeight]; abel
  have h₂ : lam + R.seqWeight (List.replicate a (pos i)) +
      R.seqWeight (List.replicate b (neg j)) = mu := by
    rw [← h₁]; abel
  rw [gradedTwoKacMoodyFamily_value_pair (R := R) (P := P) _ _ a b rfl h₁,
    gradedTwoKacMoodyFamily_value_pair (R := R) (P := P) _ _ b a rfl h₂]
  exact mul_of_dividedSummand_pos_neg_comm (isBalanced_degree R) (isSigmaGrading_degree R) hij b
    P.Q_self a _ _ _ _ _ _

end Canon

end
