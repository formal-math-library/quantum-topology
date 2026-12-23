/-
Morphisms of open surfaces without outgoing intervals determine all morphisms up to homology.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Duality

/-!
# Moving outgoing intervals to the source

The pairing of an interval with its opposite moves an outgoing interval to the source, and the
copairing moves it back. So the functor of a system of discs is a quasi-isomorphism on complexes of
morphisms when it is one on the complexes of morphisms without outgoing intervals.

## Main results

* `StatementNotions.OpenModuli.Universal.DiscSystem.isQuasiFullyFaithful_functor`: the reduction.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension TheoryCalabiYau GComplex

namespace DiscSystem

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [Field K] [CharZero K] {d : ℤ}
  (D : DiscSystem S K d)

/-- The union with no intervals, in the category of chains. -/
def unionNil (X : Open K d L) :
    (baseObj X : ChainCategory S K d) ⟶ tensorObj (baseObj X) (sequence []) :=
  D.value (eqToHom (tensor_openObject_nil X).symm)

theorem unionNil_comp {X Y : Open K d L} (φ : (baseObj X : ChainCategory S K d) ⟶ baseObj Y) :
    D.unionNil X ≫ tensorHom φ (𝟙 (sequence [])) = φ ≫ D.unionNil Y := by
  have key : ∀ (U : Open K d L) (h : ∀ X : Open K d L, tensorObj X U = X), U = emptyObject →
      D.functor.map (eqToHom (h X).symm) ≫ tensorHom φ (𝟙 (baseObj U)) =
        φ ≫ D.functor.map (eqToHom (h Y).symm) := by
    rintro U h rfl
    rw [eqToHom_map, eqToHom_map]
    exact tensor_unit_comp (R := K) φ
  exact key _ tensor_openObject_nil openObject_nil

theorem value_associator_inv (X Y Z : Open K d L) : D.value (associator X Y Z).inv =
    (associator (baseObj X) (baseObj Y) (baseObj Z)).inv :=
  value_relabelHom (X := tensorObj X (tensorObj Y Z)) (Y := tensorObj (tensorObj X Y) Z)
    (BoundaryIso.assoc X.obj.boundary Y.obj.boundary Z.obj.boundary).symm

theorem closed_value {X Y : Open K d L} {f : X ⟶ Y} {n : ℤ}
    (hf : f ∈ homDeg X Y n ∧ ChainDGCategory.d X Y f = 0) : D.value f ∈ homDeg _ _ n ∧
      ChainDGCategory.d _ _ (D.value f) = 0 :=
  ⟨value_mem hf.1, by rw [← value_d, hf.2, value_zero]⟩

variable (p q : L)

/-- The copairing, in the category of chains. -/
def copairing : (sequence [] : ChainCategory S K d) ⟶
    tensorObj (sequence [(q, p)]) (sequence [(p, q)]) :=
  D.value (copair p q)

theorem closed_copairing : D.copairing p q ∈ homDeg _ _ (-d) ∧
    ChainDGCategory.d _ _ (D.copairing p q) = 0 :=
  D.closed_value (X := openObject []) (Y := tensorObj (openObject [(q, p)]) (openObject [(p, q)]))
    (closed_copair p q)

/-- The copairing beside an object, in the category of chains. -/
def coevaluation (X : Open K d L) : (baseObj X : ChainCategory S K d) ⟶
    tensorObj (tensorObj (baseObj X) (sequence [(q, p)])) (sequence [(p, q)]) :=
  D.value (copairBeside p q X)

/-- The last interval paired with its opposite, in the category of chains. -/
def evaluation (b : List (L × L)) : tensorObj (sequence (b ++ [(p, q)]) : ChainCategory S K d)
    (sequence [(q, p)]) ⟶ sequence b :=
  D.value (pairLast b p q)

theorem value_zigzag (b : List (L × L)) :
    D.unionNil (openObject (b ++ [(p, q)])) ≫
      tensorHom (𝟙 (sequence (b ++ [(p, q)]))) (D.copairing p q) ≫
        (associator (sequence (b ++ [(p, q)])) (sequence [(q, p)]) (sequence [(p, q)])).inv ≫
          tensorHom (D.evaluation p q b) (𝟙 (sequence [(p, q)])) ≫ join b [(p, q)] =
            𝟙 (sequence (b ++ [(p, q)])) := by
  have h := congrArg D.value (zigzag_tensor (K := K) (d := d) b p q)
  simp only [value_comp, value_tensorHom, value_id, value_associator_inv, value_appendHom] at h
  exact h

theorem coevaluation_eq (X : Open K d L) : D.coevaluation p q X =
    D.unionNil X ≫ tensorHom (𝟙 (baseObj X)) (D.copairing p q) ≫
        (associator (baseObj X) (sequence [(q, p)]) (sequence [(p, q)])).inv := by
  have h : D.value (copairBeside p q X) = D.value (eqToHom (tensor_openObject_nil X).symm ≫
    tensorHom (𝟙 X) (copair p q) ≫ (associator X _ _).inv) := rfl
  simp only [value_comp, value_tensorHom, value_id, value_associator_inv] at h
  exact h

theorem unbend_bend_value (X : Open K d L) (b : List (L × L)) {m : ℤ}
    {φ : (baseObj X : ChainCategory S K d) ⟶ sequence (b ++ [(p, q)])} (hφ : φ ∈ homDeg _ _ m) :
    unbend (D.coevaluation p q X) (join b [(p, q)]) (bend (baseObj X) (D.evaluation p q b) φ) =
      (m * d).negOnePow • φ := by
  have h := unbend_bend (D.unionNil_comp (Y := openObject (b ++ [(p, q)])) φ)
    (D.closed_copairing p q).1 (D.value_zigzag p q b) hφ (D.coevaluation_eq p q X)
  rwa [mul_neg, Int.negOnePow_neg] at h

theorem closed_evaluation (b : List (L × L)) : D.evaluation p q b ∈ homDeg _ _ d ∧
    ChainDGCategory.d _ _ (D.evaluation p q b) = 0 :=
  D.closed_value (X := tensorObj (openObject (b ++ [(p, q)])) (openObject [(q, p)]))
    (Y := openObject b) (closed_pairLast p q b)

theorem d_coevaluation (X : Open K d L) :
    ChainDGCategory.d _ _ (D.coevaluation p q X) = 0 :=
  (value_d (copairBeside p q X)).symm.trans
    ((congrArg D.value (d_copairBeside p q X)).trans value_zero)

theorem value_bend (X : Open K d L) (b : List (L × L)) (φ : X ⟶ openObject (b ++ [(p, q)])) :
    D.value (bend X (pairLast b p q) φ) =
      bend (baseObj X) (D.evaluation p q b) (D.value φ) := by
  have h : D.value (bend X (pairLast b p q) φ) =
    D.value (tensorHom φ (𝟙 (openObject [(q, p)])) ≫ pairLast b p q) := rfl
  simp only [value_comp, value_tensorHom, value_id] at h
  exact h

theorem value_unbend (X : Open K d L) (b : List (L × L))
    (ψ : tensorObj X (openObject [(q, p)]) ⟶ openObject b) :
    D.value (unbend (copairBeside p q X) (appendHom b [(p, q)]) ψ) =
      unbend (D.coevaluation p q X) (join b [(p, q)]) (D.value ψ) := by
  have h : D.value (unbend (copairBeside p q X) (appendHom b [(p, q)]) ψ) =
    D.value (copairBeside p q X ≫ tensorHom ψ (𝟙 (openObject [(p, q)])) ≫
      appendHom b [(p, q)]) := rfl
  simp only [value_comp, value_tensorHom, value_id, value_appendHom] at h
  exact h

theorem d_bend_evaluation (X : Open K d L) (b : List (L × L))
    (φ : (baseObj X : ChainCategory S K d) ⟶ sequence (b ++ [(p, q)])) :
    ChainDGCategory.d _ _ (bend (baseObj X) (D.evaluation p q b) φ) =
      koszul K d • bend (baseObj X) (D.evaluation p q b) (ChainDGCategory.d _ _ φ) := by
  rw [← negOnePow_smul]
  exact d_bend (D.closed_evaluation p q b).1 (D.closed_evaluation p q b).2 φ

theorem d_unbend_coevaluation (X : Open K d L) (b : List (L × L))
    (ψ : tensorObj (baseObj X) (sequence [(q, p)]) ⟶ sequence b) :
    unbend (D.coevaluation p q X) (join b [(p, q)]) (ChainDGCategory.d _ _ ψ) =
      ChainDGCategory.d _ _ (unbend (D.coevaluation p q X) (join b [(p, q)]) ψ) :=
  (d_unbend (D.d_coevaluation p q X) ⟨join_mem, d_strips
    (X := tensorObj (sequence b) (sequence [(p, q)])) (Y := sequence _) _⟩ ψ).symm

/-- An outgoing interval may be moved to the source. -/
theorem isHomologyIso_append (X : Open K d L) (b : List (L × L))
    {g : (X ⟶ openObject (b ++ [(p, q)])) →ₗ[K]
      ((baseObj X : ChainCategory S K d) ⟶ sequence (b ++ [(p, q)]))} (hg : ∀ φ, g φ = D.value φ)
    {g' : (tensorObj X (openObject [(q, p)]) ⟶ openObject b) →ₗ[K]
      ((tensorObj (baseObj X) (sequence [(q, p)]) : ChainCategory S K d) ⟶ sequence b)}
    (hg' : ∀ φ, g' φ = D.value φ)
    (h : IsHomologyIso (ChainDGCategory.d _ _) (ChainDGCategory.d _ _) g') :
    IsHomologyIso (ChainDGCategory.d _ _) (ChainDGCategory.d _ _) g := by
  refine isHomologyIso_of_retract_sign (C := homComplex X (openObject (b ++ [(p, q)])))
    (D := homComplex (baseObj X : ChainCategory S K d) (sequence (b ++ [(p, q)])))
    ?_ ?_ d (bend X (pairLast b p q)) (unbend (copairBeside p q X) (appendHom b [(p, q)]))
    (bend (baseObj X) (D.evaluation p q b)) (unbend (D.coevaluation p q X) (join b [(p, q)]))
    ?_ ?_ (D.d_bend_evaluation p q X b) (D.d_unbend_coevaluation p q X b) ?_ ?_ ?_ ?_ h
  · refine LinearMap.ext fun φ => (hg _).trans ((value_d φ).trans ?_)
    exact congrArg (ChainDGCategory.d (baseObj X) (sequence (b ++ [(p, q)]))) (hg φ).symm
  · intro m φ hφ
    rw [hg]
    exact value_mem (X := X) (Y := openObject (b ++ [(p, q)])) hφ
  · intro φ
    rw [← negOnePow_smul]
    exact d_bend (closed_pairLast p q b).1 (closed_pairLast p q b).2 φ
  · exact fun ψ => (d_unbend (d_copairBeside p q X) (closedDegZero_appendHom b [(p, q)]) ψ).symm
  · intro m φ hφ
    rw [← negOnePow_smul]
    exact unbend_bend_open p q X b hφ
  · intro m φ hφ
    rw [← negOnePow_smul]
    exact D.unbend_bend_value p q X b hφ
  · exact fun φ => (hg' _).trans ((D.value_bend p q X b φ).trans (congrArg _ (hg φ).symm))
  · exact fun ψ => (hg _).trans ((D.value_unbend p q X b ψ).trans (congrArg _ (hg' ψ).symm))

/-- The functor of a system of discs is a quasi-isomorphism on complexes of morphisms when it is one
on the complexes of morphisms without outgoing intervals. -/
theorem isQuasiFullyFaithful_functor
    (h : ∀ a : List (L × L), IsHomologyIso (ChainDGCategory.d (openObject a) (openObject []))
      (ChainDGCategory.d (D.functor.obj (openObject a)) (D.functor.obj (openObject [])))
      (mapLinear D.functor (openObject a) (openObject []))) :
    IsQuasiFullyFaithful D.functor := by
  have key : ∀ (b : List (L × L)) (X : Open K d L),
      IsHomologyIso (ChainDGCategory.d X (openObject b))
        (ChainDGCategory.d (D.functor.obj X) (D.functor.obj (openObject b)))
          (mapLinear D.functor X (openObject b)) := fun b => by
    induction b using List.reverseRecOn with
    | nil =>
      intro X
      obtain ⟨a, rfl⟩ := exists_eq_openObject X
      exact h a
    | append_singleton b p hb =>
      exact fun X => D.isHomologyIso_append p.1 p.2 X b (fun _ => rfl) (fun _ => rfl)
        (hb (tensorObj X (openObject [(p.2, p.1)])))
  intro X Y
  obtain ⟨b, rfl⟩ := exists_eq_openObject Y
  exact key b X

end DiscSystem

end StatementNotions.OpenModuli.Universal

end
