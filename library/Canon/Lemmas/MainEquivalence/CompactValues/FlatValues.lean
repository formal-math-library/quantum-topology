import Canon.Lemmas.MainEquivalence.CompactValues.FlatObjects

/-!
# Functors with the same values at flat objects

Let the maps from a compact object to the value of an exact functor at a generator be the same, as a
module over the endomorphisms of the generator, as those for another functor.  Then this is so at
each object that is flat over the generator.

## Main results

* `MainEquivalence.exists_addEquiv_of_flatObjects`
* `MainEquivalence.exists_addEquiv_shift_of_flatObjects`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace MainEquivalence

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
  [HasCoproducts.{w} T] [LocallySmall.{w} T] {O N : T}
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  {D' : Type*} [Category* D'] [Preadditive D'] (hO : factorsFiniteSums.{w} T O)
  (hgen : ∀ X, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hN : flatObjects (finiteCoordinates O) N O)
  {H : T ⥤ D} [H.CommShift ℤ] [H.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] {P : D} (hP : factorsFiniteSums.{w} D P)
  {H' : T ⥤ D'} {P' : D'}

include hO hgen hN hP

/-- Relations between sums of maps to the value at a flat object are those of the generator. -/
theorem sum_comp_map_eq_zero [H'.Additive] (θ : (P ⟶ H.obj O) →+ (P' ⟶ H'.obj O))
    (hθ : ∀ m (a : O ⟶ O), θ (m ≫ H.map a) = θ m ≫ H'.map a) {κ : Type} [Fintype κ]
    (m : κ → (P ⟶ H.obj O)) (c : κ → (O ⟶ N)) (h : ∑ i, m i ≫ H.map (c i) = 0) :
    ∑ i, θ (m i) ≫ H'.map (c i) = 0 := by
  obtain ⟨μ, _, A, y, hA, hy⟩ := exists_relations_of_sum_eq_zero hO hgen hN H hP m c h
  simp only [← hA, H'.map_sum, H'.map_comp, Preadditive.comp_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [← Category.assoc, ← hθ, ← Preadditive.sum_comp, ← map_sum, hy, map_zero, zero_comp]

variable [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D'] [HasCoproducts.{w} D'] [H'.CommShift ℤ] [H'.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H'] (hP' : factorsFiniteSums.{w} D' P')

include hP'

/-- **Values at flat objects.** If two exact functors have the same maps from compact objects to
their values at the generator, this is so at each flat object. -/
theorem exists_addEquiv_of_flatObjects (θ : (P ⟶ H.obj O) ≃+ (P' ⟶ H'.obj O))
    (hθ : ∀ m (a : O ⟶ O), θ (m ≫ H.map a) = θ m ≫ H'.map a) :
    ∃ Θ : (P ⟶ H.obj N) ≃+ (P' ⟶ H'.obj N), (∀ m (c : O ⟶ N),
      Θ (m ≫ H.map c) = θ m ≫ H'.map c) ∧ ∀ x (d : N ⟶ N), Θ (x ≫ H.map d) = Θ x ≫ H'.map d := by
  choose κ _ m c hmc using exists_sum_comp_map_eq hO hgen hN H hP
  let Θ (x : P ⟶ H.obj N) : P' ⟶ H'.obj N := ∑ i, θ (m x i) ≫ H'.map (c x i)
  have key {μ : Type} [Fintype μ] (n : μ → (P ⟶ H.obj O)) (d : μ → (O ⟶ N)) :
      Θ (∑ i, n i ≫ H.map (d i)) = ∑ i, θ (n i) ≫ H'.map (d i) := by
    set x := ∑ i, n i ≫ H.map (d i) with hx
    have h := sum_comp_map_eq_zero hO hgen hN hP (H' := H') θ.toAddMonoidHom hθ
      (Sum.elim (m x) fun i => -n i) (Sum.elim (c x) d) (by simp [hmc, ← hx])
    simpa [Θ, add_neg_eq_zero] using h
  let Θ' : (P ⟶ H.obj N) →+ (P' ⟶ H'.obj N) := .mk' Θ fun x y => by
    have h := key (Sum.elim (m x) (m y)) (Sum.elim (c x) (c y))
    simpa [hmc, Θ] using h
  have hθ' (n : P' ⟶ H'.obj O) (a : O ⟶ O) :
      θ.symm (n ≫ H'.map a) = θ.symm n ≫ H.map a := by
    rw [AddEquiv.symm_apply_eq, hθ, θ.apply_symm_apply]
  refine ⟨.ofBijective Θ' ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩,
    fun n d => ?_, fun x d => ?_⟩
  · have h := sum_comp_map_eq_zero hO hgen hN hP' (H' := H) θ.symm.toAddMonoidHom hθ' _ (c x) hx
    simpa [hmc] using h
  · obtain ⟨μ, _, n, d, rfl⟩ := exists_sum_comp_map_eq hO hgen hN H' hP' z
    exact ⟨_, (key (fun i => θ.symm (n i)) d).trans (by simp)⟩
  · exact (congrArg Θ (by simp)).trans ((key (fun _ : Unit => n) fun _ => d).trans (by simp))
  · refine Eq.trans (congrArg Θ ?_) ((key (m x) fun i => c x i ≫ d).trans ?_)
    · conv_lhs => rw [← hmc x]
      simp [Preadditive.sum_comp]
    · exact Eq.trans (by simp) (Preadditive.sum_comp ..).symm

/-- Maps out of a shift are maps to the opposite shift. -/
def shiftHomEquiv {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] (n : ℤ) (X Y : C) : (X⟦-n⟧ ⟶ Y) ≃+ (X ⟶ Y⟦n⟧) :=
  have : (shiftEquiv C n).symm.functor.Additive := inferInstanceAs (shiftFunctor C (-n)).Additive
  (shiftEquiv C n).symm.toAdjunction.homAddEquiv X Y

omit hO hgen hN hP hP' in
/-- `shiftHomEquiv` is natural. -/
theorem shiftHomEquiv_comp {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {n : ℤ} {X Y Y' : C} (f : X⟦-n⟧ ⟶ Y) (g : Y ⟶ Y') :
    shiftHomEquiv n X Y' (f ≫ g) = shiftHomEquiv n X Y f ≫ g⟦n⟧' :=
  (shiftEquiv C n).symm.toAdjunction.homEquiv_naturality_right f g

/-- **Values at flat objects**, in any degree. -/
theorem exists_addEquiv_shift_of_flatObjects {n : ℤ}
    (θ : (P ⟶ (H.obj O)⟦n⟧) ≃+ (P' ⟶ (H'.obj O)⟦n⟧))
    (hθ : ∀ x (a : O ⟶ O), θ (x ≫ (H.map a)⟦n⟧' ) = θ x ≫ (H'.map a)⟦n⟧' ) :
    ∃ Θ : (P ⟶ (H.obj N)⟦n⟧) ≃+ (P' ⟶ (H'.obj N)⟦n⟧),
      ∀ x (d : N ⟶ N), Θ (x ≫ (H.map d)⟦n⟧' ) = Θ x ≫ (H'.map d)⟦n⟧' := by
  obtain ⟨Θ, -, hΘ⟩ := exists_addEquiv_of_flatObjects hO hgen hN (H := H)
    ((factorsFiniteSums.{w} D).le_shift (-n) _ hP) (H' := H')
    ((factorsFiniteSums.{w} D').le_shift (-n) _ hP')
    ((shiftHomEquiv n _ _).trans (θ.trans (shiftHomEquiv n _ _).symm)) fun m a => by
      simp only [AddEquiv.trans_apply, shiftHomEquiv_comp, hθ, AddEquiv.symm_apply_eq,
        AddEquiv.apply_symm_apply]
  refine ⟨(shiftHomEquiv n _ _).symm.trans (Θ.trans (shiftHomEquiv n _ _)), fun x d => ?_⟩
  obtain ⟨x, rfl⟩ := (shiftHomEquiv n _ _).surjective x
  simp only [AddEquiv.trans_apply, ← shiftHomEquiv_comp, AddEquiv.symm_apply_apply, hΘ]

end MainEquivalence

end
