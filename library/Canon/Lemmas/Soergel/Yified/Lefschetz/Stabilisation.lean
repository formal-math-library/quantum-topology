import Canon.Lemmas.Soergel.Yified.CrossingModel
import Canon.Lemmas.Soergel.Yified.ExtendAction
import Canon.Lemmas.Soergel.Yified.Stabilisation
import Canon.Lemmas.Soergel.Yified.Lefschetz.Algebra
import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassUniqueness
import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassEquiv

/-!
# The Lefschetz property of a stabilised word

A class datum of a stabilised word gives one of the old word, and this gives back a class datum of
the stabilised word whose operator acts on the model of the crossing as the operator of the old
word on the coefficients. The retraction of the model therefore carries the second tautological
operator of the stabilised word to that of the old one, the weight shifting by one.

## Main results

* `Soergel.exists_isClassDatum_stabilised`: the two class data.
* `Soergel.classOperator_stabilised`: their operators.
* `Soergel.isLefschetz_rouquierAction_stabilisation`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

/-! ### Class data of a stabilised permutation -/

section Datum

variable {k : Type} [CommRing k] {m : ℕ}

/-- The strand of the old word that a strand of the stabilised word continues. -/
def mergedStrand : Fin (m + 1 + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) id

theorem mergedStrand_castSucc (l : Fin (m + 1)) : mergedStrand l.castSucc = l :=
  Fin.lastCases_castSucc l

theorem mergedStrand_last : mergedStrand (Fin.last (m + 1)) = Fin.last m :=
  Fin.lastCases_last

/-- The matrix of a class datum of a stabilised word: that of the old word read through
`Soergel.mergedStrand`, and one for the two last strands. -/
def stabilisedMatrix (A : Fin (m + 1) → Fin (m + 1) → k) (i j : Fin (m + 1 + 1)) : k :=
  A (mergedStrand i) (mergedStrand j) +
    if i = (Fin.last m).castSucc ∧ j = Fin.last (m + 1) then 1 else 0

/-- A sum over the strands of the stabilised word, with the last two terms together. -/
theorem sum_eq_sum_add_last {R : Type*} [AddCommMonoid R] (f : Fin (m + 1 + 1) → R) :
    ∑ i, f i = (∑ l : Fin m, f l.castSucc.castSucc) +
      (f (Fin.last m).castSucc + f (Fin.last (m + 1))) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]

/-- A sum linear in a family on the strands of the stabilised word, of which the values on the
two last strands add up to that of the old last strand. -/
theorem sum_mergedStrand {R R' : Type*} [AddCommMonoid R] [AddCommMonoid R']
    (g : Fin (m + 1) → R →+ R') {ξ' : Fin (m + 1 + 1) → R} {η : Fin (m + 1) → R}
    (h1 : ∀ l, l ≠ Fin.last m → ξ' l.castSucc = η l)
    (h2 : ξ' (Fin.last m).castSucc + ξ' (Fin.last (m + 1)) = η (Fin.last m)) :
    ∑ i, g (mergedStrand i) (ξ' i) = ∑ l, g l (η l) := by
  rw [sum_eq_sum_add_last, Fin.sum_univ_castSucc (n := m), mergedStrand_castSucc,
    mergedStrand_last, ← map_add, h2]
  refine congrArg (· + _) (Finset.sum_congr rfl fun l _ => ?_)
  rw [mergedStrand_castSucc, h1 _ (Fin.castSucc_lt_last l).ne]

variable {σ : Equiv.Perm (Fin (m + 1))} {σ' : Equiv.Perm (Fin (m + 1 + 1))} {ι : Type}

/-- A class datum of a stabilised permutation gives one of the old permutation, and this one
gives a class datum of the stabilised permutation with the forms free of the new variable. -/
theorem exists_isClassDatum_stabilised
    (hp : ∀ i, i ≠ Fin.last m → σ' i.castSucc = (σ i).castSucc)
    (hpa : σ' (Fin.last m).castSucc = Fin.last (m + 1))
    (hpb : σ' (Fin.last (m + 1)) = (σ (Fin.last m)).castSucc) {lab' : Fin (m + 1 + 1) → ι}
    (h2 : lab' (Fin.last (m + 1)) = lab' (Fin.last m).castSucc) {G' : ι → Fin (m + 1 + 1) → k}
    {A' : Fin (m + 1 + 1) → Fin (m + 1 + 1) → k} (h : IsClassDatum σ' lab' G' A') :
    ∃ (G : ι → Fin (m + 1) → k) (A : Fin (m + 1) → Fin (m + 1) → k),
      IsClassDatum σ (fun i => lab' i.castSucc) G A ∧
        IsClassDatum σ' lab' (fun c => Fin.snoc (G c) 0) (stabilisedMatrix A) := by
  classical
  let P : (Fin (m + 1 + 1) → k) →ₗ[k] (Fin (m + 1) → k) :=
    Fintype.linearCombination k fun i => Pi.single (mergedStrand i) 1
  let Q : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1 + 1) → k) :=
    Fintype.linearCombination k fun l => Pi.single l.castSucc 1
  have hP : ∀ i, P (Pi.single i 1) = Pi.single (mergedStrand i) 1 := fun i => by
    simp [P, Fintype.linearCombination_apply_single]
  have hQ : ∀ l, Q (Pi.single l 1) = Pi.single l.castSucc 1 := fun l => by
    simp [Q, Fintype.linearCombination_apply_single]
  have hQs : ∀ g : Fin (m + 1) → k, Q g = Fin.snoc g 0 := fun g => funext fun i => by
    induction i using Fin.lastCases with
    | last => simp [Q, Fintype.linearCombination_apply,
        fun l : Fin (m + 1) => (Fin.castSucc_ne_last l).symm]
    | cast i => simp [Q, Fintype.linearCombination_apply, Pi.single_apply]
  let s : Fin (m + 1) → Fin (m + 1 + 1) := fun j =>
    if j = Fin.last m then Fin.last (m + 1) else j.castSucc
  have hπs : ∀ j, mergedStrand (s j) = j := fun j => by
    simp only [s]
    split_ifs with hj
    · rw [mergedStrand_last, hj]
    · exact mergedStrand_castSucc j
  have hσs : ∀ j, mergedStrand (σ' (s j)) = σ j := fun j => by
    simp only [s]
    split_ifs with hj
    · rw [hpb, mergedStrand_castSucc, hj]
    · rw [hp j hj, mergedStrand_castSucc]
  have hlabs : ∀ j, lab' (s j) = lab' j.castSucc := fun j => by
    simp only [s]
    split_ifs with hj
    · rw [h2, hj]
    · rfl
  let A : Fin (m + 1) → Fin (m + 1) → k := fun i j => A' (s i) (s j)
  let G : ι → Fin (m + 1) → k := fun c => P (G' c)
  have hPs : ∀ i, P (stepForm σ' i) =
      Pi.single (mergedStrand i) 1 - Pi.single (mergedStrand (σ' i)) 1 := fun i => by
    rw [stepForm, map_sub, hP, hP]
  have hA : IsClassDatum σ (fun i => lab' i.castSucc) G A := fun j => by
    refine Eq.trans ?_ (congrArg P ((h (s j)).trans (congrArg G' (hlabs j))))
    rw [map_add, map_add, hP, hP, hπs, hσs, map_sum, sum_eq_sum_add_last,
      Fin.sum_univ_castSucc (n := m)]
    simp only [map_smul, hPs, mergedStrand_castSucc, mergedStrand_last, hpa, sub_self, smul_zero,
      zero_add, hp _ (Fin.castSucc_lt_last _).ne, hpb]
    refine congrArg _ (congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) ?_)
    · simp only [A, s, if_neg (Fin.castSucc_lt_last l).ne]
      rfl
    · simp only [A, s, if_true]
      rfl
  refine ⟨G, A, hA, fun j' => ?_⟩
  have hlab : lab' j' = lab' (mergedStrand j').castSucc := by
    induction j' using Fin.lastCases with
    | last => rw [mergedStrand_last, h2]
    | cast l => rw [mergedStrand_castSucc]
  have hQA : ∑ i, (A (mergedStrand i) (mergedStrand j') - A (mergedStrand j') (mergedStrand i)) •
      stepForm σ' i = Q (G (lab' j')) - Pi.single (mergedStrand j').castSucc 1 -
        Pi.single (σ (mergedStrand j')).castSucc 1 := by
    rw [hlab, ← hA (mergedStrand j'), map_add, map_add, hQ, hQ, map_sum]
    simp only [map_smul]
    rw [sum_eq_sum_add_last, Fin.sum_univ_castSucc (n := m)]
    simp only [mergedStrand_castSucc, mergedStrand_last, ← smul_add, stepForm, map_sub, hQ,
      hpa, hpb, sub_add_sub_cancel, hp _ (Fin.castSucc_lt_last _).ne]
    abel
  have hdelta : ∑ i, ((if i = (Fin.last m).castSucc ∧ j' = Fin.last (m + 1) then (1 : k) else 0) -
      (if j' = (Fin.last m).castSucc ∧ i = Fin.last (m + 1) then 1 else 0)) •
        (stepForm σ' i : Fin (m + 1 + 1) → k) =
      (if j' = Fin.last (m + 1) then stepForm σ' (Fin.last m).castSucc else 0) -
        (if j' = (Fin.last m).castSucc then stepForm σ' (Fin.last (m + 1)) else 0) := by
    simp [sub_smul, ite_smul, ite_and]
  simp only [stabilisedMatrix, add_sub_add_comm, add_smul, Finset.sum_add_distrib]
  rw [hQA, hdelta, ← hQs]
  induction j' using Fin.lastCases with
  | last =>
    simp only [mergedStrand_last, stepForm, hpa, hpb, if_true,
      if_neg (Fin.castSucc_ne_last (Fin.last m)).symm, sub_zero]
    abel
  | cast l =>
    rcases eq_or_ne l (Fin.last m) with rfl | hl
    · simp only [mergedStrand_castSucc, stepForm, hpa, hpb, if_true,
        if_neg (Fin.castSucc_ne_last (Fin.last m))]
      abel
    · simp only [mergedStrand_castSucc, hp l hl, Fin.castSucc_inj, hl, if_false,
        Fin.castSucc_ne_last, sub_zero]
      abel

variable {V : Type} [AddCommGroup V] [Module k V] {ξ' : Fin (m + 1 + 1) → Module.End k V}
  {η : Fin (m + 1) → Module.End k V}

/-- With one label on the last two strands the differential of the stabilised word is that of
the merged homotopies. -/
theorem extensionDifferential_stabilised {lab' : Fin (m + 1 + 1) → ι}
    (h2l : lab' (Fin.last (m + 1)) = lab' (Fin.last m).castSucc) (d : Module.End k V)
    (h1 : ∀ l, l ≠ Fin.last m → ξ' l.castSucc = η l)
    (h2 : ξ' (Fin.last m).castSucc + ξ' (Fin.last (m + 1)) = η (Fin.last m)) :
    extensionDifferential lab' d ξ' = extensionDifferential (fun i => lab' i.castSucc) d η := by
  refine congrArg (scalarEnd ι d + ·) (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (sum_mergedStrand (fun l => (AddMonoidHom.mulLeft (coeffMulX V (lab' l.castSucc))).comp
      (scalarEnd (k := k) (V := V) ι).toLinearMap.toAddMonoidHom) h1 h2))
  induction i using Fin.lastCases with
  | last => rw [mergedStrand_last, h2l]; rfl
  | cast l => rw [mergedStrand_castSucc]; rfl

/-- The operator of the lifted class datum is that of the merged homotopies. -/
theorem classOperator_stabilised [Fintype ι] (x' : Fin (m + 1 + 1) → Module.End k V)
    {u' u : Module.End k V} (h1 : ∀ l, l ≠ Fin.last m → ξ' l.castSucc = η l)
    (h2 : ξ' (Fin.last m).castSucc + ξ' (Fin.last (m + 1)) = η (Fin.last m))
    (hu : u' + ξ' (Fin.last m).castSucc * ξ' (Fin.last (m + 1)) = u)
    (G : ι → Fin (m + 1) → k) (A : Fin (m + 1) → Fin (m + 1) → k) :
    classOperator x' ξ' u' (fun c => Fin.snoc (G c) 0) (stabilisedMatrix A) =
      classOperator (fun i => x' i.castSucc) η u G A := by
  have hG : ∀ c, Fintype.linearCombination k x' (Fin.snoc (G c) 0) =
      Fintype.linearCombination k (fun i => x' i.castSucc) (G c) := fun c => by
    simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc (n := m + 1)]
  have hq : quadraticPart ξ' (stabilisedMatrix A) =
      quadraticPart η A + ξ' (Fin.last m).castSucc * ξ' (Fin.last (m + 1)) := by
    simp only [quadraticPart, stabilisedMatrix, add_smul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (by simp [ite_smul, ite_and])
    have hS : ∀ p, ∑ j, A p (mergedStrand j) • ξ' j = ∑ l, A p l • η l := fun p =>
      sum_mergedStrand (fun l => DistribSMul.toAddMonoidHom (Module.End k V) (A p l)) h1 h2
    have hin : ∀ p i, ∑ j, A p (mergedStrand j) • (ξ' i * ξ' j) = ξ' i * ∑ l, A p l • η l :=
      fun p i => by
        rw [← hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm
    simp only [hin]
    refine (sum_mergedStrand (fun l => AddMonoidHom.mulRight (∑ l', A l l' • η l')) h1 h2).trans ?_
    simp [Finset.mul_sum]
  simp only [classOperator, hG, hq, ← hu]
  congr 1
  abel

end Datum

/-! ### The operators on the models -/

section Operator

variable {k : Type} [CommRing k] {κ : Type} [Fintype κ]

/-- Negating the homotopies does not change the quadratic form. -/
theorem quadraticPart_neg {R : Type*} [Ring R] [Algebra k R] (ξ : κ → R) (A : κ → κ → k) :
    quadraticPart (fun i => -ξ i) A = quadraticPart ξ A := by
  simp [quadraticPart]

end Operator

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {m : ℕ} {M : BimoduleComplex k (m + 1)}
  {σ : Equiv.Perm (Fin (m + 1))}

theorem posRetract_comp_posModelXi (T : TwistedAction M σ) (i : Fin (m + 1)) :
    M.posRetract ∘ₗ M.posModel.hochschildEnd Finset.univ (T.posModelXi i) =
      (-T.hochschildXi Finset.univ i) ∘ₗ M.posRetract := by
  rw [hochschildEnd_posModelXi, posRetract_comp_posOperator, neg_one_smul, LinearMap.neg_comp]
  rfl

theorem negRetract_comp_negModelXi (T : TwistedAction M σ) (i : Fin (m + 1)) :
    M.negRetract ∘ₗ M.negModel.hochschildEnd Finset.univ (T.negModelXi i) =
      T.hochschildXi Finset.univ i ∘ₗ M.negRetract := by
  rw [hochschildEnd_negModelXi, negRetract_comp_negOperator]
  rfl

end TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {m : ℕ} {M : BimoduleComplex k (m + 1)}
  {σ : Equiv.Perm (Fin (m + 1))} {σ' : Equiv.Perm (Fin (m + 1 + 1))}

/-- A twisted action of the stabilised permutation on the model of a crossing whose homotopies
merge to componentwise ones computes the operator of the old action. -/
theorem exists_labelledClassEquiv_of_merged (T : TwistedAction M σ)
    {Z : BimoduleComplex k (m + 1 + 1)} (T' : TwistedAction Z σ')
    {η : Fin (m + 1) → Z.biCentralizer} {u : Z.biCentralizer}
    (h1 : ∀ l, l ≠ Fin.last m → T'.ξ l.castSucc = (η l).1)
    (h2 : T'.ξ (Fin.last m).castSucc + T'.ξ (Fin.last (m + 1)) = (η (Fin.last m)).1)
    (hu : T'.u 2 + T'.ξ (Fin.last m).castSucc * T'.ξ (Fin.last (m + 1)) = u.1)
    {R : Z.HochschildTotal Finset.univ →ₗ[k] M.HochschildTotal Finset.univ}
    (hx : ∀ q : Fin (m + 1), R ∘ₗ TwistedAction.hochschildX Z Finset.univ q.castSucc =
      TwistedAction.hochschildX M Finset.univ q ∘ₗ R)
    {ξR : Fin (m + 1) → Module.End k (M.HochschildTotal Finset.univ)}
    (hξ : ∀ q, R ∘ₗ Z.hochschildEnd Finset.univ (η q) = ξR q ∘ₗ R)
    (hξR : ∀ A : Fin (m + 1) → Fin (m + 1) → k,
      quadraticPart ξR A = quadraticPart (T.hochschildXi Finset.univ) A)
    (hU : R ∘ₗ Z.hochschildEnd Finset.univ u = T.hochschildU Finset.univ 2 ∘ₗ R)
    {ι : Type} [Fintype ι] {lab' : Fin (m + 1 + 1) → ι}
    (h2l : lab' (Fin.last (m + 1)) = lab' (Fin.last m).castSucc) {lab : Fin (m + 1) → ι}
    (hl : ∀ i, lab' i.castSucc = lab i) {da dj db : ℤ}
    (hR : ∃ e : OperatorHomology (Z.familyD lab η) ≃ₗ[k]
        T.LabelledHomology lab,
      (∀ a j b : ℤ, (yHomologyPiece (Z.familyD lab η) a j b).map
          e.toLinearMap = T.labelledPiece lab (a + da) (j + dj) (b + db)) ∧
        ∀ (P : Module.End k (MvPolynomial ι k ⊗[k] Z.HochschildTotal Finset.univ))
          (P' : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ)),
          LinearMap.lTensor (MvPolynomial ι k) R ∘ₗ P =
              P' ∘ₗ LinearMap.lTensor (MvPolynomial ι k) R →
          ∀ (h : Commute (Z.familyD lab η) P)
            (h' : Commute (T.labelledD lab) P'),
            e.toLinearMap ∘ₗ OperatorHomology.act _ h =
              OperatorHomology.act _ h' ∘ₗ e.toLinearMap)
    {G : ι → Fin (m + 1) → k} {A : Fin (m + 1) → Fin (m + 1) → k}
    (hA : IsClassDatum σ lab G A)
    (hA' : IsClassDatum σ' lab' (fun c => Fin.snoc (G c) 0) (stabilisedMatrix A)) :
    ∃ e : T'.LabelledHomology lab' ≃ₗ[k] T.LabelledHomology lab,
      (∀ a j b : ℤ, (T'.labelledPiece lab' a j b).map e.toLinearMap =
        T.labelledPiece lab (a + da) (j + dj) (b + db)) ∧
      e.toLinearMap ∘ₗ T'.labelledClassAct hA' = T.labelledClassAct hA ∘ₗ e.toLinearMap := by
  let H := Z.hochschildEnd (Finset.univ : Finset (Fin (m + 1 + 1)))
  have h1' : ∀ l, l ≠ Fin.last m → T'.hochschildXi Finset.univ l.castSucc = H (η l) :=
    fun l hl => congrArg H (Subtype.ext (h1 l hl))
  have h2' : T'.hochschildXi Finset.univ (Fin.last m).castSucc +
      T'.hochschildXi Finset.univ (Fin.last (m + 1)) = H (η (Fin.last m)) :=
    (map_add H _ _).symm.trans (congrArg H (Subtype.ext h2))
  have hu' : T'.hochschildU Finset.univ 2 + T'.hochschildXi Finset.univ (Fin.last m).castSucc *
      T'.hochschildXi Finset.univ (Fin.last (m + 1)) = H u := by
    rw [TwistedAction.hochschildU, TwistedAction.hochschildXi, TwistedAction.hochschildXi,
      ← map_mul, ← map_add]
    exact congrArg H (Subtype.ext hu)
  have hP : LinearMap.lTensor (MvPolynomial ι k) R ∘ₗ
      T'.labelledClass (fun c => Fin.snoc (G c) 0) (stabilisedMatrix A) =
        T.labelledClass G A ∘ₗ LinearMap.lTensor (MvPolynomial ι k) R := by
    have hx' : ∀ q z, R (TwistedAction.hochschildX Z Finset.univ q.castSucc z) =
        TwistedAction.hochschildX M Finset.univ q (R z) := fun q => LinearMap.congr_fun (hx q)
    have hξ' : ∀ q z, R (H (η q) z) = ξR q (R z) := fun q => LinearMap.congr_fun (hξ q)
    have hU' : ∀ z, R (H u z) = T.hochschildU Finset.univ 2 (R z) := LinearMap.congr_fun hU
    rw [TwistedAction.labelledClass, classOperator_stabilised _ h1' h2' hu',
      lTensor_comp_classOperator (x' := TwistedAction.hochschildX M Finset.univ) (ξ' := ξR)
        (u' := T.hochschildU Finset.univ 2) (G' := G) (A' := A)
        (fun c => LinearMap.ext fun z => by simp [Fintype.linearCombination_apply, hx'])
        (LinearMap.ext fun z => by simp [quadraticPart, hξ', hU'])]
    simp only [TwistedAction.labelledClass, classOperator, hξR]
  have hD : T'.labelledD lab' = Z.familyD lab η :=
    (extensionDifferential_stabilised h2l _ h1' h2').trans <| by rw [funext hl]
  have key : ∀ (D : Module.End k (MvPolynomial ι k ⊗[k] Z.HochschildTotal Finset.univ))
      (_ : D = Z.familyD lab η)
      (hc : Commute D (T'.labelledClass (fun c => Fin.snoc (G c) 0) (stabilisedMatrix A))),
      ∃ e : OperatorHomology D ≃ₗ[k] T.LabelledHomology lab,
        (∀ a j b : ℤ, (yHomologyPiece D a j b).map e.toLinearMap =
          T.labelledPiece lab (a + da) (j + dj) (b + db)) ∧
        e.toLinearMap ∘ₗ OperatorHomology.act _ hc = T.labelledClassAct hA ∘ₗ e.toLinearMap := by
    rintro D rfl hc
    obtain ⟨e, hp, hn⟩ := hR
    exact ⟨e, hp, hn _ _ hP hc (T.commute_labelledD_labelledClass hA)⟩
  exact key _ hD (T'.commute_labelledD_labelledClass hA')

/-- A stabilised word has a model with a twisted action whose labelled homology, with the weight
shifted by one, is that of the old word, the operators of the class data corresponding. -/
theorem exists_stabilisedModel (w : List (Fin (m + 1 - 1) × Bool)) (e : Bool) :
    ∃ (Z : BimoduleComplex k (m + 1 + 1)) (T' : TwistedAction Z
        (Braid.BraidGroup.toPerm (m + 1 + 1)
          (Braid.BraidGroup.mk (m + 1 + 1) (FreeGroup.mk (stabilisedWord m e w))))⁻¹),
      IsHomBounded Z ∧ HtpyEquiv (rouquierBraid k (m + 1 + 1)
        (Braid.BraidGroup.mk (m + 1 + 1) (FreeGroup.mk (stabilisedWord m e w)))) Z ∧
      ∀ (ι : Type) [Fintype ι] (lab' : Fin (m + 1 + 1) → ι),
        lab' (Fin.last (m + 1)) = lab' (Fin.last m).castSucc →
        ∀ (G : ι → Fin (m + 1) → k) (A : Fin (m + 1) → Fin (m + 1) → k)
          (hA : IsClassDatum _ (fun i => lab' i.castSucc) G A)
          (hA' : IsClassDatum _ lab' (fun c => Fin.snoc (G c) 0) (stabilisedMatrix A)),
        ∃ da dj db : ℤ, da + 2 * dj = 1 ∧ ∃ f : T'.LabelledHomology lab' ≃ₗ[k]
            (rouquierAction k (m + 1) w).LabelledHomology (fun i => lab' i.castSucc),
          (∀ a j b : ℤ, (T'.labelledPiece lab' a j b).map f.toLinearMap =
            (rouquierAction k (m + 1) w).labelledPiece (fun i => lab' i.castSucc)
              (a + da) (j + dj) (b + db)) ∧
          f.toLinearMap ∘ₗ T'.labelledClassAct hA' =
            (rouquierAction k (m + 1) w).labelledClassAct hA ∘ₗ f.toLinearMap := by
  let T := rouquierAction k (m + 1) w
  obtain ⟨hp, hpa, hpb⟩ := strandPerm_stabilisedWord e w
  simp only [Braid.strandPerm_eq_toPerm_inv] at hp hpa hpb
  set σ' := (Braid.BraidGroup.toPerm (m + 1 + 1)
    (Braid.BraidGroup.mk (m + 1 + 1) (FreeGroup.mk (stabilisedWord m e w))))⁻¹
  let i : Fin (m + 1 + 1 - 1) := Fin.last m
  let τ : Equiv.Perm (Fin (m + 1 + 1)) := σ' * Equiv.swap (lo (m + 1 + 1) i) (hi (m + 1 + 1) i)
  have ha : lo (m + 1 + 1) i = (Fin.last m).castSucc := rfl
  have hb : hi (m + 1 + 1) i = Fin.last (m + 1) := rfl
  have hτl : τ (Fin.last (m + 1)) = Fin.last (m + 1) := by
    simp only [τ, ha, hb, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hpa]
  have hτ : ∀ l : Fin (m + 1), τ l.castSucc = ((Braid.BraidGroup.toPerm (m + 1)
      (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))⁻¹ l).castSucc := fun l => by
    rcases eq_or_ne l (Fin.last m) with rfl | hl
    · simp only [τ, ha, hb, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hpb]
    · simp only [τ, ha, hb, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne hl)
        (Fin.castSucc_ne_last l), hp l hl]
  have hσ : τ * Equiv.swap (lo (m + 1 + 1) i) (hi (m + 1 + 1) i) = σ' := by
    simp only [τ, mul_assoc, Equiv.swap_mul_self, mul_one]
  let X := T.extend τ hτ hτl
  have hne : ∀ l, l ≠ Fin.last m → Equiv.swap (lo (m + 1 + 1) i) (hi (m + 1 + 1) i) l.castSucc =
      l.castSucc := fun l hl => by
    rw [ha, hb, Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne hl)
      (Fin.castSucc_ne_last l)]
  have hX0 : X.ξ (hi (m + 1 + 1) i) = 0 := T.extend_ξ_last τ hτ hτl
  have hXa : X.ξ (lo (m + 1 + 1) i) = T.extendXi (Fin.last m) :=
    T.extend_ξ_castSucc τ hτ hτl (Fin.last m)
  have hne' : lo (m + 1 + 1) i ≠ hi (m + 1 + 1) i := lo_ne_hi _ i
  cases e with
  | true =>
    refine ⟨_, (X.posCrossing i).cast hσ, (isHomBounded_rouquierEH w).extend.fp _ _,
      (htpyEquiv_rouquierBraid_mk k _ _).trans
        (htpyEquiv_positiveEH_tensor_of _ (htpyEquiv_rouquierEH_map_extend k (m + 1) w)),
      fun ι _ lab' h2l G A hA hA' => ⟨1, 0, -1, by norm_num, ?_⟩⟩
    refine exists_labelledClassEquiv_of_merged T ((X.posCrossing i).cast hσ)
      (η := T.posModelXi) (u := (rouquierEH k (m + 1) w).posOperator
        ⟨T.u 2, T.u_mem_biCentralizer 2⟩ 1)
      (fun l hl => ?_) ?_ ?_ (rouquierEH k (m + 1) w).posRetract_comp_hochschildX_castSucc
      T.posRetract_comp_posModelXi (fun A => quadraticPart_neg _ A) ?_ h2l (fun _ => rfl)
      (T.exists_homologyEquiv_posModelD _) hA hA'
    · change swapXi _ _ (Fp.crossingBack _ _ _) l.castSucc + Fp.operator _ _ (X.ξ _) (-1) = _
      rw [hne l hl, swapXi, if_neg (ha ▸ (Fin.castSucc_injective _).ne hl),
        if_neg (hb ▸ Fin.castSucc_ne_last l), zero_add, show X.ξ l.castSucc = T.extendXi l from
          T.extend_ξ_castSucc τ hτ hτl l]
      rfl
    · change (X.posCrossing i).ξ (lo (m + 1 + 1) i) + (X.posCrossing i).ξ (hi (m + 1 + 1) i) = _
      simp only [TwistedAction.posCrossing, swapXi, if_true, if_neg hne'.symm,
        Equiv.swap_apply_left, Equiv.swap_apply_right, hX0, hXa, Fp.operator_zero,
        add_zero, add_neg_cancel_left]
      rfl
    · change (X.posCrossing i).u 2 + (X.posCrossing i).ξ (lo (m + 1 + 1) i) *
        (X.posCrossing i).ξ (hi (m + 1 + 1) i) = _
      have hβ : Fp.crossingBack (lo (m + 1 + 1) i) (hi (m + 1 + 1) i)
          (rouquierEH k (m + 1) w).extend * Fp.crossingBack _ _ _ = 0 := by
        have := (Fp.isTwistedAction_crossing (X := (rouquierEH k (m + 1) w).extend) hne').ξ_sq
          (lo (m + 1 + 1) i)
        simpa only [swapXi, if_true] using this
      rw [X.posCrossing_u i hX0, hThree_two, one_mul]
      simp only [TwistedAction.posCrossing, swapXi, if_true, if_neg hne'.symm,
        Equiv.swap_apply_left, Equiv.swap_apply_right, hX0, hXa, Fp.operator_zero,
        add_zero, mul_add, mul_neg, hβ, neg_zero, zero_add, sub_add_cancel]
      rfl
    · exact ((rouquierEH k (m + 1) w).posRetract_comp_posOperator _ _).trans (one_smul k _)
  | false =>
    refine ⟨_, (X.negCrossing i).cast hσ, (isHomBounded_rouquierEH w).extend.fm _ _,
      (htpyEquiv_rouquierBraid_mk k _ _).trans
        (htpyEquiv_negativeEH_tensor_of _ (htpyEquiv_rouquierEH_map_extend k (m + 1) w)),
      fun ι _ lab' h2l G A hA hA' => ⟨3, -1, 0, by norm_num, ?_⟩⟩
    refine exists_labelledClassEquiv_of_merged T ((X.negCrossing i).cast hσ)
      (η := T.negModelXi) (u := (rouquierEH k (m + 1) w).negOperator
        ⟨T.u 2, T.u_mem_biCentralizer 2⟩ 1)
      (fun l hl => ?_) ?_ ?_ (rouquierEH k (m + 1) w).negRetract_comp_hochschildX_castSucc
      T.negRetract_comp_negModelXi (fun _ => rfl) ?_ h2l (fun _ => rfl)
      (T.exists_homologyEquiv_negModelD _) hA hA'
    · change swapXi _ _ (Fm.crossingBack _ _ _) l.castSucc + Fm.operator _ _ (X.ξ _) (-1) = _
      rw [hne l hl, swapXi, if_neg (ha ▸ (Fin.castSucc_injective _).ne hl),
        if_neg (hb ▸ Fin.castSucc_ne_last l), zero_add, show X.ξ l.castSucc = T.extendXi l from
          T.extend_ξ_castSucc τ hτ hτl l]
      rfl
    · change (X.negCrossing i).ξ (lo (m + 1 + 1) i) + (X.negCrossing i).ξ (hi (m + 1 + 1) i) = _
      simp only [TwistedAction.negCrossing, swapXi, if_true, if_neg hne'.symm,
        Equiv.swap_apply_left, Equiv.swap_apply_right, hX0, hXa, Fm.operator_zero,
        add_zero, add_neg_cancel_left]
      rfl
    · change (X.negCrossing i).u 2 + (X.negCrossing i).ξ (lo (m + 1 + 1) i) *
        (X.negCrossing i).ξ (hi (m + 1 + 1) i) = _
      have hβ : Fm.crossingBack (lo (m + 1 + 1) i) (hi (m + 1 + 1) i)
          (rouquierEH k (m + 1) w).extend * Fm.crossingBack _ _ _ = 0 := by
        have := (Fm.isTwistedAction_crossing (X := (rouquierEH k (m + 1) w).extend) hne').ξ_sq
          (lo (m + 1 + 1) i)
        simpa only [swapXi, if_true] using this
      rw [X.negCrossing_u i hX0, hThree_two, one_mul]
      simp only [TwistedAction.negCrossing, swapXi, if_true, if_neg hne'.symm,
        Equiv.swap_apply_left, Equiv.swap_apply_right, hX0, hXa, Fm.operator_zero,
        add_zero, mul_add, mul_neg, hβ, neg_zero, zero_add, sub_add_cancel]
      rfl
    · exact (rouquierEH k (m + 1) w).negRetract_comp_negOperator _ _

/-- **Stabilisation preserves the Lefschetz property.** -/
theorem isLefschetz_rouquierAction_stabilisation {k : Type} [Field k] [CharZero k] (n : ℕ)
    (hn : 0 < n) (w : List (Fin (n - 1) × Bool)) (e : Bool)
    (h : (rouquierAction k n w).IsLefschetz) :
    (rouquierAction k (n + 1) (((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
      w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))).IsLefschetz := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro ι _ lab' hsur hlab G' A' hA'
  classical
  obtain ⟨Z, T', hZb, hZ, hmodel⟩ := exists_stabilisedModel (k := k) w e
  obtain ⟨hp, hpa, hpb⟩ := strandPerm_stabilisedWord e w
  simp only [Braid.strandPerm_eq_toPerm_inv] at hp hpa hpb
  let σ := (Braid.BraidGroup.toPerm (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))⁻¹
  let σ' := (Braid.BraidGroup.toPerm (m + 1 + 1)
    (Braid.BraidGroup.mk (m + 1 + 1) (FreeGroup.mk (stabilisedWord m e w))))⁻¹
  have h2l : lab' (Fin.last (m + 1)) = lab' (Fin.last m).castSucc :=
    ((hlab _ _).2 ⟨1, by rw [zpow_one]; exact hpa⟩).symm
  obtain ⟨G, A, hA, hA''⟩ := exists_isClassDatum_stabilised hp hpa hpb h2l hA'
  obtain ⟨da, dj, db, hw, f, hfp, hfc⟩ := hmodel ι lab' h2l G A hA hA''
  have hlab0 : ∀ i, lab' (σ i).castSucc = lab' i.castSucc := fun i => by
    rcases eq_or_ne i (Fin.last m) with rfl | hi
    · exact (congrArg lab' hpb.symm).trans (((hlab _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans h2l)
    · exact (congrArg lab' (hp i hi).symm).trans ((hlab _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  have hsur₀ : Function.Surjective fun i : Fin (m + 1) => lab' i.castSucc := fun c => by
    obtain ⟨i, rfl⟩ := hsur c
    induction i using Fin.lastCases with
    | last => exact ⟨Fin.last m, h2l.symm⟩
    | cast l => exact ⟨l, rfl⟩
  have hlab₀ : ∀ i j : Fin (m + 1), lab' i.castSucc = lab' j.castSucc ↔ σ.SameCycle i j := by
    refine fun i j => ⟨fun hij => ?_, fun hij => ?_⟩
    · have hstep : ∀ p, σ.SameCycle (mergedStrand p) (mergedStrand (σ' p)) := fun p => by
        induction p using Fin.lastCases with
        | last =>
          rw [mergedStrand_last, hpb, mergedStrand_castSucc]
          exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
        | cast l =>
          rcases eq_or_ne l (Fin.last m) with rfl | hl
          · rw [mergedStrand_castSucc, hpa, mergedStrand_last]
          · rw [hp l hl, mergedStrand_castSucc, mergedStrand_castSucc]
            exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
      have hpow : ∀ (t : ℕ) p, σ.SameCycle (mergedStrand p) (mergedStrand ((σ' ^ t) p)) :=
        fun t p => by
          induction t with
          | zero => exact Equiv.Perm.SameCycle.refl _ _
          | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (hstep _)
      obtain ⟨t, ht⟩ := ((hlab _ _).1 hij).exists_nat_pow_eq
      have := hpow t i.castSucc
      rwa [ht, mergedStrand_castSucc, mergedStrand_castSucc] at this
    · obtain ⟨t, rfl⟩ := hij.exists_nat_pow_eq
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hlab0]
        exact ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
  let T₁ := rouquierAction k (m + 1 + 1) (stabilisedWord m e w)
  obtain ⟨e₁, hp₁, hc₁⟩ := T₁.exists_classEquiv_of_htpyEquiv T' lab'
    (isHomBounded_rouquierEH _) hZb (htpyEquiv_rouquierBraid_mk k _ _) hZ
  have h' := T₁.isTwistedAction_hochschild (Finset.univ) (r := Fin.last (m + 1))
    (Finset.erase_subset _ _)
  obtain ⟨H, hH⟩ := exists_classOperator_homotopy hsur hlab h'.ξ_ξ h'.d_ξ
    (T₁.hochschildU Finset.univ 2) hA'' hA'
  have hact : T₁.labelledClassAct hA' = T₁.labelledClassAct hA'' :=
    OperatorHomology.act_eq_of_homotopy _ _ H H hH
  have hL := (h ι _ hsur₀ hlab₀ G A hA).shift da dj db
  rw [show ((Fintype.card ι : ℤ) - ((m + 1 : ℕ) : ℤ)) - da - 2 * dj =
    (Fintype.card ι : ℤ) - ((m + 1 + 1 : ℕ) : ℤ) by push_cast; linarith] at hL
  change IsLefschetz (T₁.labelledClassAct hA') (T₁.labelledPiece lab') _
  rw [hact]
  refine hL.congr (e₁.trans f).symm ?_ fun a j b => ?_
  · refine LinearMap.ext fun z => (e₁.trans f).injective ?_
    have e1 := LinearMap.congr_fun (hc₁ _ _ hA'') (e₁.symm (f.symm z))
    have e2 := LinearMap.congr_fun hfc (f.symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at e1 e2
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.trans_apply, LinearEquiv.trans_symm, e1, e2]
  · rw [← Submodule.comap_equiv_eq_map_symm, ← hfp, ← hp₁, ← Submodule.map_comp]
    exact Submodule.comap_map_eq_of_injective (e₁.trans f).injective _

end Soergel
