import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClassOperators
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedEndomorphisms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.UniversalElement
import Canon.Soergel.Basic

/-!
# The model of the empty word

If the endomorphisms of all degrees of an object form a polynomial ring in classes of degree two,
the shifts of the object with these classes as operators are a model of the polynomial ring as a
bimodule over itself.
-/

universe w

open CategoryTheory Limits MvPolynomial

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Soergel

attribute [local instance] endGRing endGAlgebra

section Grading

variable {k : Type} [CommRing k] {n : ℕ} {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k] {A : C}
  (Φ : MvPolynomial (Fin n) k ≃ₐ[k] DirectSum ℤ fun s => ShiftedHom A A s)
  {x : Fin n → ShiftedHom A A (2 : ℤ)} (hx : ∀ i, Φ (X i) = DirectSum.of _ 2 (x i))

include hx in
theorem exists_monomial_eq_of (d : Fin n →₀ ℕ) (c : k) : ∃ (s : ℤ) (a : ShiftedHom A A s),
    monomial d c ∈ polyPiece k n s ∧ Φ (monomial d c) = DirectSum.of _ s a := by
  refine induction_on_monomial (motive := fun p => ∃ (s : ℤ) (a : ShiftedHom A A s),
    p ∈ polyPiece k n s ∧ Φ p = DirectSum.of _ s a) (fun c => ?_) (fun p i hp => ?_) d c
  · refine ⟨0, c • ShiftedHom.mk₀ 0 rfl (𝟙 A), isWeightedHomogeneous_C _ c, ?_⟩
    refine (Φ.commutes c).trans ?_
    rw [← ShiftedHom.mk₀_smul]
    rfl
  · obtain ⟨s, a, hs, ha⟩ := hp
    refine ⟨s + 2, (x i).comp a rfl, IsWeightedHomogeneous.mul hs (isWeightedHomogeneous_X k _ i),
      ?_⟩
    rw [map_mul, ha, hx, DirectSum.of_mul_of]
    rfl

include hx in
/-- The components of an endomorphism are the homogeneous components of the polynomial. -/
theorem of_apply_eq (p : MvPolynomial (Fin n) k) (s : ℤ) :
    DirectSum.of _ s (Φ p s) = Φ (weightedHomogeneousComponent (fun _ => (2 : ℤ)) s p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    obtain ⟨t, a, ht, ha⟩ := exists_monomial_eq_of Φ hx d c
    by_cases h : s = t
    · subst h
      rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same ht, ha, DirectSum.of_eq_same]
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_ne s ht h, ha,
        DirectSum.of_eq_of_ne _ _ _ h, map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, DirectSum.add_apply, map_add, hp, hq, map_add]

include hx in
theorem symm_of_mem (s : ℤ) (a : ShiftedHom A A s) :
    Φ.symm (DirectSum.of _ s a) ∈ polyPiece k n s := by
  have h := of_apply_eq Φ hx (Φ.symm (DirectSum.of _ s a)) s
  rw [AlgEquiv.apply_symm_apply, DirectSum.of_eq_same] at h
  rw [h, AlgEquiv.symm_apply_apply]
  exact weightedHomogeneousComponent_mem _ _ _

end Grading

theorem bijective_between {C : Type*} [Category* C] [HasShift C ℤ] {A B : C} {m s s' : ℤ}
    (h : s + m = s') : Function.Bijective fun a : ShiftedHom A B m => between a h :=
  ((Iso.homToEquiv ((shiftFunctorAdd' C m s s' (by rw [add_comm, h])).symm.app B)).bijective).comp
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C s)).map_bijective _ _)

section Elements

variable {k : Type} [CommRing k] {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k] {A : C}

variable {H : C ⥤ ModuleCat.{w} k} [H.Additive] [H.Linear k] {r : ℤ} (u : H.obj (A⟦r⟧))

/-- The element of a functor that an endomorphism of an object and an element for a shift of the
object give. -/
def elementMap (s : ℤ) : ShiftedHom A A s →ₗ[k] H.obj (A⟦s + r⟧) where
  toFun a := (H.map (between a (add_comm r s))).hom u
  map_add' a b := by simp [between_add]
  map_smul' c a := by simp [between]

theorem elementMap_comp {m s s' : ℤ} (a : ShiftedHom A A s) (b : ShiftedHom A A m)
    (h : m + s = s') (h' : s + r + m = s' + r) :
    (H.map (between b h')).hom (elementMap u s a) = elementMap u s' (a.comp b h) := by
  change (H.map _).hom ((H.map _).hom u) = (H.map _).hom u
  rw [← ModuleCat.comp_apply, ← H.map_comp, between_comp a b h]

end Elements

section Model

variable {k : Type} [CommRing k] {n : ℕ} {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Linear k C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] {A : C}
  (Φ : MvPolynomial (Fin n) k ≃ₐ[k] DirectSum ℤ fun s => ShiftedHom A A s) (K : ClassFamily A n)
  (hl : ∀ i, Φ (X i) = DirectSum.of _ 2 (K.xl i)) (hr : K.xr = K.xl) {r : ℤ}
  {H : C ⥤ ModuleCat.{w} k} [H.Additive] [H.Linear k] (hH : HasUniversalElement H (A⟦r⟧))

include hl hr hH in
/-- **The model of the empty word.** -/
theorem nonempty_model_regular : Nonempty (OuterComplex.Model
    ((K.operators r).outer (HomologicalComplex.single C (.up ℤ) 0 ⋙ H.mapHomologicalComplex _))
      (regular k n) 0) := by
  obtain ⟨u, hu⟩ := hH
  let ε (s : ℤ) : ShiftedHom A A s ≃ₗ[k] H.obj (A⟦s + r⟧) :=
    LinearEquiv.ofBijective (elementMap u s) ((hu _).comp (bijective_between _))
  let θ (s c : ℤ) (hc : c = 0) :
      H.obj (((HomologicalComplex.single C (.up ℤ) 0).obj (A⟦s + r⟧)).X c) ≃ₗ[k] ShiftedHom A A s :=
    (H.mapIso (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 (A⟦s + r⟧) c hc)).toLinearEquiv ≪≫ₗ
      (ε s).symm
  let emb (s c : ℤ) : H.obj (((HomologicalComplex.single C (.up ℤ) 0).obj (A⟦s + r⟧)).X c) →ₗ[k]
      MvPolynomial (Fin n) k :=
    if hc : c = 0 then Φ.symm.toLinearMap ∘ₗ DirectSum.lof k ℤ _ s ∘ₗ (θ s c hc).toLinearMap else 0
  have hemb (s : ℤ) (m) : emb s 0 m = Φ.symm (DirectSum.of _ s (θ s 0 rfl m)) := by
    simp only [emb, dif_pos]
    rfl
  have hz {c : ℤ} (hc : c ≠ 0) (s : ℤ) :
      Subsingleton (H.obj (((HomologicalComplex.single C (.up ℤ) 0).obj (A⟦s + r⟧)).X c)) :=
    ModuleCat.subsingleton_of_isZero
      (H.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hc))
  have h₁ (s c : ℤ) : Function.Injective (emb s c) := by
    by_cases hc : c = 0
    · subst hc
      intro m m' h
      rw [hemb, hemb] at h
      exact (θ s 0 rfl).injective (DirectSum.of_injective s (Φ.symm.injective h))
    · have := hz hc s
      exact Function.injective_of_subsingleton _
  have h₂ (s c : ℤ) : LinearMap.range (emb s c) = if c = 0 then polyPiece k n (s + 0) else ⊥ := by
    by_cases hc : c = 0
    · subst hc
      ext f
      rw [if_pos rfl, add_zero]
      constructor
      · rintro ⟨m, rfl⟩
        rw [hemb]
        exact symm_of_mem Φ hl s _
      · intro hf
        refine ⟨(θ s 0 rfl).symm (Φ f s), ?_⟩
        rw [hemb, LinearEquiv.apply_symm_apply, of_apply_eq Φ hl, AlgEquiv.symm_apply_apply]
        exact IsWeightedHomogeneous.weightedHomogeneousComponent_same hf
    · have := hz hc s
      rw [if_neg hc, LinearMap.range_eq_bot]
      exact Subsingleton.elim _ _
  have h₃ (q : Fin n) {x : ShiftedHom A A (2 : ℤ)} (hx : x = K.xl q) (c : ℤ) {s s' : ℤ}
      (h : s + 2 = s') (m : H.obj (((HomologicalComplex.single C (.up ℤ) 0).obj (A⟦s + r⟧)).X c)) :
      emb s' c ((H.map (((HomologicalComplex.single C (.up ℤ) 0).map
        (between x (show s + r + 2 = s' + r by lia))).f c)).hom m) = X q * emb s c m := by
    by_cases hc : c = 0
    · subst hc
      rw [hemb, hemb, ← Φ.symm_apply_apply (X q), hl, ← map_mul,
        ← directSum_of_comp (show 2 + s = s' by lia), hx]
      congr 2
      refine (LinearEquiv.symm_apply_eq (ε s')).2 ?_
      obtain ⟨a, rfl⟩ := (θ s 0 rfl).symm.surjective m
      rw [LinearEquiv.apply_symm_apply]
      refine Eq.trans ?_ (elementMap_comp u a (K.xl q) (by lia) (by lia))
      let e (t : ℤ) := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (A⟦t + r⟧)
      change (H.map (e s').hom).hom ((H.map _).hom ((H.map (e s).inv).hom (elementMap u s a))) = _
      rw [HomologicalComplex.single_map_f_self, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
        ← H.map_comp, ← H.map_comp]
      congr 3
      simp [e]
    · have := hz hc s
      rw [Subsingleton.elim m 0, map_zero, map_zero, map_zero, mul_zero]
  refine ⟨⟨emb, h₁, h₂, fun q => h₃ q rfl, fun q => h₃ q (congrFun hr q), fun s c c' h m => ?_⟩⟩
  have h₄ : H.map (((HomologicalComplex.single C (.up ℤ) 0).obj (A⟦s + r⟧)).d c c') = 0 := by
    rw [HomologicalComplex.single_obj_d, H.map_zero]
  refine (congrArg (emb s c') (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₄) m)).trans ?_
  exact map_zero _

end Model

end StatementNotions.WebsterWilliamson
