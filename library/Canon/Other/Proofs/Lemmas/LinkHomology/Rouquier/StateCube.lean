import Canon.Other.Proofs.Lemmas.LinkHomology.ComplexDecomposition
import Canon.Other.Proofs.LinkHomology.Soergel.Rouquier

/-!
# The Rouquier complex of a word as a cube of states

A state of a word chooses at each letter `B` or `R`. The Rouquier complex of the word is the sum of
the bimodules of its states, and its differential has the multiplications and units at one letter
as its entries, with the sign of the Koszul rule.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ}

section Crossing

variable (m : Fin (n - 1)) {X : CochainComplex (GradedBimodule k n) ℤ} {S : Type}
  {height : S → ℤ} {obj : S → GradedBimodule k n}

/-- The bimodule of a state with one more crossing in front: `B ⊗` it if the state has `B` there,
else it with the shift `{c}`. -/
abbrev crossingObj (c : ℤ) (obj : S → GradedBimodule k n) : Bool × S → GradedBimodule k n
  | (true, s) => (obj s).soergelTensor m
  | (false, s) => (obj s).shift c

/-- The height of a state with one more crossing in front, `R` adding `c`. -/
abbrev crossingHeight (c : ℤ) (height : S → ℤ) : Bool × S → ℤ
  | (true, s) => height s
  | (false, s) => height s + c

/-- The inclusions of the states into `F(σ_m) ⊗ X`. -/
def positiveIncl [Fintype S] (P : StateDecomposition X height obj) :
    ∀ (s : Bool × S) (l : ℤ), crossingHeight 1 height s = l →
      (crossingObj m (-1) obj s ⟶ (tensorPositiveCrossing m X).X l)
  | (true, s), l, h => prodLift (soergelTensorMap m (P.incl s l h)) 0
  | (false, s), l, h => prodLift 0 (shiftMap (P.incl s (l - 1) (eq_sub_of_add_eq h)) (-1))

/-- The projections of `F(σ_m) ⊗ X` to the states. -/
def positiveProj [Fintype S] (P : StateDecomposition X height obj) :
    ∀ (s : Bool × S) (l : ℤ), crossingHeight 1 height s = l →
      ((tensorPositiveCrossing m X).X l ⟶ crossingObj m (-1) obj s)
  | (true, s), l, h => fst _ _ ≫ soergelTensorMap m (P.proj s l h)
  | (false, s), l, h => snd _ _ ≫ shiftMap (P.proj s (l - 1) (eq_sub_of_add_eq h)) (-1)

/-- The inclusions of the states into `F(σ_m⁻¹) ⊗ X`. -/
def negativeIncl [Fintype S] (P : StateDecomposition X height obj) :
    ∀ (s : Bool × S) (l : ℤ), crossingHeight (-1) height s = l →
      (crossingObj m 1 obj s ⟶ (tensorNegativeCrossing m X).X l)
  | (true, s), l, h => prodLift 0 (soergelTensorMap m (P.incl s l h))
  | (false, s), l, h =>
    prodLift (shiftMap (P.incl s (l + 1) (by simp [crossingHeight] at h; omega)) 1) 0

/-- The projections of `F(σ_m⁻¹) ⊗ X` to the states. -/
def negativeProj [Fintype S] (P : StateDecomposition X height obj) :
    ∀ (s : Bool × S) (l : ℤ), crossingHeight (-1) height s = l →
      ((tensorNegativeCrossing m X).X l ⟶ crossingObj m 1 obj s)
  | (true, s), l, h => snd _ _ ≫ soergelTensorMap m (P.proj s l h)
  | (false, s), l, h =>
    fst _ _ ≫ shiftMap (P.proj s (l + 1) (by simp [crossingHeight] at h; omega)) 1

theorem soergelTensorMap_comp {M N L : GradedBimodule k n} (f : M ⟶ N) (g : N ⟶ L) :
    soergelTensorMap m (f ≫ g) = soergelTensorMap m f ≫ soergelTensorMap m g :=
  (soergelTensorFunctor k n m).map_comp f g

theorem soergelTensorMap_id (M : GradedBimodule k n) :
    soergelTensorMap m (𝟙 M) = 𝟙 (M.soergelTensor m) :=
  (soergelTensorFunctor k n m).map_id M

theorem soergelTensorMap_zero (M N : GradedBimodule k n) :
    soergelTensorMap m (0 : M ⟶ N) = 0 :=
  (soergelTensorFunctor k n m).map_zero M N

theorem soergelTensorMap_sum {ι : Type*} {M N : GradedBimodule k n} (s : Finset ι)
    (f : ι → (M ⟶ N)) :
    soergelTensorMap m (∑ i ∈ s, f i) = ∑ i ∈ s, soergelTensorMap m (f i) :=
  (soergelTensorFunctor k n m).map_sum _ _

theorem shiftMap_sum {ι : Type*} {M N : GradedBimodule k n} (s : Finset ι) (f : ι → (M ⟶ N))
    (c : ℤ) : shiftMap (∑ i ∈ s, f i) c = ∑ i ∈ s, shiftMap (f i) c :=
  (shiftFunctor c).map_sum _ _

/-- Decomposing a sum over the states with one more crossing by that crossing. -/
theorem sum_crossing_states {A : Type*} [AddCommMonoid A] [Fintype S] (c l : ℤ)
    (f : {s : Bool × S // crossingHeight c height s = l} → A) :
    ∑ s, f s = (∑ s : {s : S // height s = l}, f ⟨(true, s.1), s.2⟩) +
      ∑ s : {s : S // height s = l - c}, f ⟨(false, s.1), by
        simp [crossingHeight, s.2]⟩ := by
  let e : {s : S // height s = l} ⊕ {s : S // height s = l - c} ≃
      {s : Bool × S // crossingHeight c height s = l} :=
    { toFun := Sum.elim (fun s ↦ ⟨(true, s.1), s.2⟩)
        fun s ↦ ⟨(false, s.1), by simp [crossingHeight, s.2]⟩
      invFun := fun x ↦ match x with
        | ⟨(true, s), h⟩ => .inl ⟨s, h⟩
        | ⟨(false, s), h⟩ => .inr ⟨s, eq_sub_of_add_eq h⟩
      left_inv := by rintro (⟨s, hs⟩ | ⟨s, hs⟩) <;> rfl
      right_inv := by rintro ⟨⟨_ | _, s⟩, h⟩ <;> rfl }
  rw [← e.sum_comp f, Fintype.sum_sum_type]
  rfl

/-- Resolutions of the identities of two bimodules give one of the identity of their sum. -/
theorem prod_total {ι κ : Type*} [Fintype ι] [Fintype κ] {A B : GradedBimodule k n}
    {C : ι → GradedBimodule k n} {D : κ → GradedBimodule k n} (p : ∀ i, A ⟶ C i)
    (q : ∀ i, C i ⟶ A) (p' : ∀ j, B ⟶ D j) (q' : ∀ j, D j ⟶ B) (h : ∑ i, p i ≫ q i = 𝟙 A)
    (h' : ∑ j, p' j ≫ q' j = 𝟙 B) :
    ∑ i, (fst A B ≫ p i) ≫ prodLift (q i) 0 + ∑ j, (snd A B ≫ p' j) ≫ prodLift 0 (q' j) =
      𝟙 (A.prod B) := by
  refine prod_hom_ext ?_ ?_ <;>
    simp [Preadditive.add_comp, Preadditive.sum_comp, ← Preadditive.comp_sum, h, h']

section Lift

variable {W A B A' B' E : GradedBimodule k n} (p : W ⟶ A) (q : W ⟶ B)

/-- An entry of a map of sums into the first summand. -/
theorem lift_fst_proj (F : A ⟶ A') (G : A.prod B ⟶ B') (r : A' ⟶ E) :
    prodLift p q ≫ prodLift (fst A B ≫ F) G ≫ fst A' B' ≫ r = p ≫ F ≫ r := by
  simp

/-- An entry of a map of sums into the first summand, with a sign. -/
theorem lift_neg_fst_proj (F : A ⟶ A') (G : A.prod B ⟶ B') (r : A' ⟶ E) :
    prodLift p q ≫ prodLift (-(fst A B ≫ F)) G ≫ fst A' B' ≫ r = -(p ≫ F ≫ r) := by
  simp

/-- An entry of a difference into the second summand. -/
theorem lift_sub_snd_proj (F : A.prod B ⟶ A') (G : A ⟶ B') (H : B ⟶ B') (r : B' ⟶ E) :
    prodLift p q ≫ prodLift F (fst A B ≫ G - snd A B ≫ H) ≫ snd A' B' ≫ r =
      p ≫ G ≫ r - q ≫ H ≫ r := by
  simp

/-- An entry of a sum into the second summand. -/
theorem lift_add_snd_proj (F : A.prod B ⟶ A') (G : A ⟶ B') (H : B ⟶ B') (r : B' ⟶ E) :
    prodLift p q ≫ prodLift F (fst A B ≫ G + snd A B ≫ H) ≫ snd A' B' ≫ r =
      p ≫ G ≫ r + q ≫ H ≫ r := by
  simp

end Lift

/-- `F(σ_m) ⊗ X` decomposed by the states of `X` and of the crossing. -/
def positiveDecomposition [Fintype S] (P : StateDecomposition X height obj) :
    StateDecomposition (tensorPositiveCrossing m X) (crossingHeight 1 height)
      (crossingObj m (-1) obj) where
  incl := positiveIncl m P
  proj := positiveProj m P
  incl_proj_self := by
    rintro ⟨_ | _, s⟩ l h <;> simp only [positiveIncl, positiveProj]
    · refine (prodLift_snd_assoc _ _ _).trans ((shiftMap_comp _ _ _).symm.trans ?_)
      rw [P.incl_proj_self]
      rfl
    · refine (prodLift_fst_assoc _ _ _).trans ((soergelTensorMap_comp m _ _).symm.trans ?_)
      rw [P.incl_proj_self, soergelTensorMap_id]
  incl_proj_ne := by
    rintro ⟨_ | _, s⟩ ⟨_ | _, t⟩ l h h' hst <;> simp only [positiveIncl, positiveProj]
    · refine (prodLift_snd_assoc _ _ _).trans ((shiftMap_comp _ _ _).symm.trans ?_)
      rw [P.incl_proj_ne s t _ _ _ fun e ↦ hst (by rw [e]), shiftMap_zero]
    · exact (prodLift_fst_assoc _ _ _).trans Limits.zero_comp
    · exact (prodLift_snd_assoc _ _ _).trans Limits.zero_comp
    · refine (prodLift_fst_assoc _ _ _).trans ((soergelTensorMap_comp m _ _).symm.trans ?_)
      rw [P.incl_proj_ne s t _ _ _ fun e ↦ hst (by rw [e]), soergelTensorMap_zero]
  total l := by
    refine (sum_crossing_states 1 l _).trans ?_
    exact prod_total (fun s : {s : S // height s = l} ↦ soergelTensorMap m (P.proj s.1 l s.2))
      (fun s ↦ soergelTensorMap m (P.incl s.1 l s.2))
      (fun s : {s : S // height s = l - 1} ↦ shiftMap (P.proj s.1 (l - 1) s.2) (-1))
      (fun s ↦ shiftMap (P.incl s.1 (l - 1) s.2) (-1))
      (by simp only [← soergelTensorMap_comp, ← soergelTensorMap_sum, P.total l,
        soergelTensorMap_id])
      (by simp only [← shiftMap_comp, ← shiftMap_sum, P.total (l - 1)]; rfl)

/-- `F(σ_m⁻¹) ⊗ X` decomposed by the states of `X` and of the crossing. -/
def negativeDecomposition [Fintype S] (P : StateDecomposition X height obj) :
    StateDecomposition (tensorNegativeCrossing m X) (crossingHeight (-1) height)
      (crossingObj m 1 obj) where
  incl := negativeIncl m P
  proj := negativeProj m P
  incl_proj_self := by
    rintro ⟨_ | _, s⟩ l h <;> simp only [negativeIncl, negativeProj]
    · refine (prodLift_fst_assoc _ _ _).trans ((shiftMap_comp _ _ _).symm.trans ?_)
      rw [P.incl_proj_self]
      rfl
    · refine (prodLift_snd_assoc _ _ _).trans ((soergelTensorMap_comp m _ _).symm.trans ?_)
      rw [P.incl_proj_self, soergelTensorMap_id]
  incl_proj_ne := by
    rintro ⟨_ | _, s⟩ ⟨_ | _, t⟩ l h h' hst <;> simp only [negativeIncl, negativeProj]
    · refine (prodLift_fst_assoc _ _ _).trans ((shiftMap_comp _ _ _).symm.trans ?_)
      rw [P.incl_proj_ne s t _ _ _ fun e ↦ hst (by rw [e]), shiftMap_zero]
    · exact (prodLift_snd_assoc _ _ _).trans Limits.zero_comp
    · exact (prodLift_fst_assoc _ _ _).trans Limits.zero_comp
    · refine (prodLift_snd_assoc _ _ _).trans ((soergelTensorMap_comp m _ _).symm.trans ?_)
      rw [P.incl_proj_ne s t _ _ _ fun e ↦ hst (by rw [e]), soergelTensorMap_zero]
  total l := by
    refine (sum_crossing_states (-1) l _).trans ((add_comm _ _).trans ?_)
    have h' : ∀ s : {s : S // height s = l - -1}, height s.1 = l + 1 := fun s ↦ by
      have := s.2; omega
    exact prod_total (fun s : {s : S // height s = l - -1} ↦ shiftMap (P.proj s.1 (l + 1) (h' s)) 1)
      (fun s ↦ shiftMap (P.incl s.1 (l + 1) (h' s)) 1)
      (fun s : {s : S // height s = l} ↦ soergelTensorMap m (P.proj s.1 l s.2))
      (fun s ↦ soergelTensorMap m (P.incl s.1 l s.2))
      (by
        simp only [← shiftMap_comp, ← shiftMap_sum]
        refine (congrArg (shiftMap · 1) ?_).trans ((shiftFunctor 1).map_id (X.X (l + 1)))
        exact ((Equiv.subtypeEquivRight fun s ↦ by omega :
          {s : S // height s = l - -1} ≃ {s : S // height s = l + 1}).sum_comp
            fun s ↦ P.proj s.1 (l + 1) s.2 ≫ P.incl s.1 (l + 1) s.2).trans (P.total (l + 1)))
      (by simp only [← soergelTensorMap_comp, ← soergelTensorMap_sum, P.total l,
        soergelTensorMap_id])

variable [DecidableEq S]

/-- The entries of the differential of `F(σ_m) ⊗ X` from those of `X`. -/
def positiveEntry (e : ∀ s t : S, obj s ⟶ obj t) :
    ∀ s t : Bool × S, crossingObj m (-1) obj s ⟶ crossingObj m (-1) obj t
  | (true, s), (true, t) => soergelTensorMap m (e s t)
  | (true, s), (false, t) =>
    soergelMul (obj s) m ≫ shiftMap (if h : s = t then eqToHom (congrArg obj h) else 0) (-1)
  | (false, _), (true, _) => 0
  | (false, s), (false, t) => -shiftMap (e s t) (-1)

/-- The entries of the differential of `F(σ_m⁻¹) ⊗ X` from those of `X`. -/
def negativeEntry (e : ∀ s t : S, obj s ⟶ obj t) :
    ∀ s t : Bool × S, crossingObj m 1 obj s ⟶ crossingObj m 1 obj t
  | (true, s), (true, t) => soergelTensorMap m (e s t)
  | (true, _), (false, _) => 0
  | (false, s), (true, t) =>
    shiftMap (if h : s = t then eqToHom (congrArg obj h) else 0) 1 ≫ soergelUnitMap (obj t) m
  | (false, s), (false, t) => -shiftMap (e s t) 1

variable [Fintype S] (P : StateDecomposition X height obj) {e : ∀ s t : S, obj s ⟶ obj t}
  (he : ∀ s t l h h', P.entry s t l h h' = e s t)

include he

omit [DecidableEq S] in
theorem entry_eq {s t : S} {l l' : ℤ} (h : height s = l) (h' : height t = l')
    (hl : l + 1 = l') : P.incl s l h ≫ X.d l l' ≫ P.proj t l' h' = e s t := by
  subst hl
  exact he s t l h h'

/-- The entries of the differential of `F(σ_m) ⊗ X`. -/
theorem positiveDecomposition_entry : ∀ (s t : Bool × S) (l : ℤ)
    (h : crossingHeight 1 height s = l) (h' : crossingHeight 1 height t = l + 1),
    (positiveDecomposition m P).entry s t l h h' = positiveEntry m e s t := by
  rintro ⟨x, s⟩ ⟨y, t⟩ l h h'
  cases x <;> cases y <;>
    simp only [StateDecomposition.entry, positiveDecomposition, positiveIncl, positiveProj,
      positiveEntry, tensorPositiveCrossing, CochainComplex.of_d]
  · refine (lift_sub_snd_proj _ _ _ _ _ _).trans ?_
    rw [Limits.zero_comp, zero_sub, ← shiftMap_comp, ← shiftMap_comp]
    exact congrArg (fun f ↦ -shiftMap f (-1)) (entry_eq P he _ _ (by omega))
  · exact (lift_fst_proj _ _ _ _ _).trans Limits.zero_comp
  · refine (lift_sub_snd_proj _ _ _ _ _ _).trans ?_
    rw [Limits.zero_comp, sub_zero, Category.assoc, ← Category.assoc (soergelTensorMap m _),
      soergelMul_naturality, Category.assoc, ← shiftMap_comp, ← shiftMap_comp,
      P.incl_XIsoOfEq_proj]
  · refine (lift_fst_proj _ _ _ _ _).trans ?_
    rw [← soergelTensorMap_comp, ← soergelTensorMap_comp]
    exact congrArg _ (entry_eq P he _ _ rfl)

/-- The entries of the differential of `F(σ_m⁻¹) ⊗ X`. -/
theorem negativeDecomposition_entry : ∀ (s t : Bool × S) (l : ℤ)
    (h : crossingHeight (-1) height s = l) (h' : crossingHeight (-1) height t = l + 1),
    (negativeDecomposition m P).entry s t l h h' = negativeEntry m e s t := by
  rintro ⟨x, s⟩ ⟨y, t⟩ l h h'
  cases x <;> cases y <;>
    simp only [StateDecomposition.entry, negativeDecomposition, negativeIncl, negativeProj,
      negativeEntry, tensorNegativeCrossing, CochainComplex.of_d]
  · refine (lift_neg_fst_proj _ _ _ _ _).trans ?_
    rw [← shiftMap_comp, ← shiftMap_comp]
    exact congrArg (fun f ↦ -shiftMap f 1) (entry_eq P he _ _ rfl)
  · refine (lift_add_snd_proj _ _ _ _ _ _).trans ?_
    rw [Limits.zero_comp, add_zero, ← Category.assoc, soergelUnitMap_naturality, Category.assoc,
      ← soergelTensorMap_comp]
    have key := P.incl_XIsoOfEq_proj s t (rfl : l + 1 = l + 1)
      (by simp [crossingHeight] at h; omega) h'
    rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp] at key
    rw [key]
    split
    · next hst =>
      subst hst
      rw [eqToHom_refl, soergelTensorMap_id, Category.comp_id]
      exact (Category.id_comp _).symm
    · rw [soergelTensorMap_zero, shiftMap_zero, Limits.comp_zero, Limits.zero_comp]
  · refine (lift_neg_fst_proj _ _ _ _ _).trans ?_
    rw [Limits.zero_comp, neg_zero]
  · refine (lift_add_snd_proj _ _ _ _ _ _).trans ?_
    rw [Limits.zero_comp, zero_add, ← soergelTensorMap_comp, ← soergelTensorMap_comp]
    exact congrArg _ (entry_eq P he _ _ rfl)

end Crossing

/-- The states of a word: `B` (`true`) or `R` at each letter. -/
def BraidState : BraidWord n → Type
  | [] => PUnit
  | _ :: w => Bool × BraidState w

/-- The states of a word are finitely many. -/
def braidStateFintype : ∀ w : BraidWord n, Fintype (BraidState w)
  | [] => inferInstanceAs (Fintype PUnit)
  | _ :: w => @instFintypeProd Bool (BraidState w) inferInstance (braidStateFintype w)

instance (w : BraidWord n) : Fintype (BraidState w) := braidStateFintype w

/-- Equality of states is decidable. -/
def braidStateDecidableEq : ∀ w : BraidWord n, DecidableEq (BraidState w)
  | [] => inferInstanceAs (DecidableEq PUnit)
  | _ :: w => @instDecidableEqProd Bool (BraidState w) inferInstance (braidStateDecidableEq w)

instance (w : BraidWord n) : DecidableEq (BraidState w) := braidStateDecidableEq w

variable (k) in
/-- The bimodule of a state: `B_m` or `R{∓1}` for each letter, tensored over `R`. -/
def stateObj : ∀ w : BraidWord n, BraidState w → GradedBimodule k n
  | [] => fun _ ↦ unit k n
  | (m, true) :: w => crossingObj m (-1) (stateObj w)
  | (m, false) :: w => crossingObj m 1 (stateObj w)

/-- The cohomological degree of a state. -/
def stateHeight : ∀ w : BraidWord n, BraidState w → ℤ
  | [] => fun _ ↦ 0
  | (_, true) :: w => crossingHeight 1 (stateHeight w)
  | (_, false) :: w => crossingHeight (-1) (stateHeight w)

variable (k) in
/-- The differential between two states: multiplication or the unit map where one letter changes,
negated once for each earlier letter at `R`, and zero otherwise. -/
def stateEntry : ∀ (w : BraidWord n) (s t : BraidState w), stateObj k w s ⟶ stateObj k w t
  | [] => fun _ _ ↦ 0
  | (m, true) :: w => positiveEntry m (stateEntry w)
  | (m, false) :: w => negativeEntry m (stateEntry w)

variable (k n) in
/-- The complex of the empty word, decomposed by its one state. -/
def nilDecomposition : StateDecomposition (rouquierComplex (n := n) k [])
    (stateHeight (n := n) []) (stateObj k []) where
  incl _ l h := (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (unit k n) l h.symm).inv
  proj _ l h := (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (unit k n) l h.symm).hom
  incl_proj_self _ _ _ := Iso.inv_hom_id _
  incl_proj_ne _ _ _ _ _ h := (h rfl).elim
  total l := by
    by_cases hl : l = 0
    · subst hl
      refine (Finset.sum_eq_single (⟨PUnit.unit, rfl⟩ :
        {s : BraidState ([] : BraidWord n) // stateHeight [] s = 0})
        (fun b _ hb ↦ (hb (Subtype.ext rfl)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      exact Iso.hom_inv_id _
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hl).eq_of_src _ _

/-- The Rouquier complex of a word, decomposed by its states. -/
def rouquierDecomposition : ∀ w : BraidWord n,
    StateDecomposition (rouquierComplex k w) (stateHeight w) (stateObj k w)
  | [] => nilDecomposition k n
  | (m, true) :: w => positiveDecomposition m (rouquierDecomposition w)
  | (m, false) :: w => negativeDecomposition m (rouquierDecomposition w)

/-- The differential of the Rouquier complex has the entries `stateEntry`. -/
theorem rouquierDecomposition_entry : ∀ (w : BraidWord n) (s t : BraidState w) (l : ℤ)
    (h : stateHeight w s = l) (h' : stateHeight w t = l + 1),
    (rouquierDecomposition (k := k) w).entry s t l h h' = stateEntry k w s t
  | [], _, _, l, h, h' => by
    have e := h.symm.trans h'
    simp at e
  | (m, true) :: w, s, t, l, h, h' =>
    positiveDecomposition_entry m _ (rouquierDecomposition_entry w) s t l h h'
  | (m, false) :: w, s, t, l, h, h' =>
    negativeDecomposition_entry m _ (rouquierDecomposition_entry w) s t l h h'

end Canon.Lemmas.LinkHomology
