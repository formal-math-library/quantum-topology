/-
Symmetric monoidal functors among the maps of ∞-operads.
-/
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone

/-!
# Symmetric monoidal functors among the maps of ∞-operads

The algebras of one symmetric monoidal ∞-category in another one, as ∞-operads, are its right-lax
symmetric monoidal functors. The symmetric monoidal functors are the algebras that keep all
coCartesian edges, a full simplicial subset; it can be a proper one.

* `SharedLemmasB.funTensor_eq_inf`: the functors are the algebras that keep coCartesian edges.
* `SharedLemmasB.isOperadMap_iff_isNonUnitalRightLaxFunctor`: the algebras are the lax functors.
* `SharedLemmasB.exists_funTensor_ne_operadAlgebras`: the two simplicial sets can differ.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory InfinityCat

namespace SharedLemmasB

variable {O P : SSet.{u}} (p : O ⟶ NFin.{u}) (q : P ⟶ NFin.{u})

/-- A map over the pointed finite sets keeps the inert edges of the base. -/
theorem isInertEdge_app {F : O ⟶ P} (hF : F ≫ q = p) (e : O _⦋1⦌) :
    NFin.IsInertEdge (q.app _ (F.app _ e)) ↔ NFin.IsInertEdge (p.app _ e) := by
  rw [← hF]
  rfl

/-- A symmetric monoidal functor is a map of ∞-operads that keeps all coCartesian edges. -/
theorem isSymMonFunctor_iff_isOperadMap (F : O ⟶ P) :
    IsSymMonFunctor p q F ↔ IsOperadMap p q F ∧
      ∀ e : O _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e) :=
  ⟨fun h => ⟨⟨h.1, fun e he => ⟨(isInertEdge_app p q h.1 e).2 he.1, h.2 e he.2⟩⟩, h.2⟩,
    fun h => ⟨h.1.1, h.2⟩⟩

/-- The symmetric monoidal functors are the algebras that keep all coCartesian edges. -/
theorem funTensor_eq_inf : FunTensor p q = operadAlgebras p q ⊓
    fullSubcomplex ((ihom O).obj P) {x | ∀ e : O _⦋1⦌, IsCoCartesianEdge p e →
      IsCoCartesianEdge q (((homVertexEquiv O P).symm x).app _ e)} := by
  ext n x
  refine ⟨fun h => ⟨⟨h.1, fun v => ?_⟩, fun v => ?_⟩, fun h => ⟨h.1.1, fun v => ?_⟩⟩
  · exact ((isSymMonFunctor_iff_isOperadMap p q _).1 (h.2 v)).1
  · exact ((isSymMonFunctor_iff_isOperadMap p q _).1 (h.2 v)).2
  · exact (isSymMonFunctor_iff_isOperadMap p q _).2 ⟨h.1.2 v, h.2 v⟩

/-- Between symmetric monoidal ∞-categories the maps of ∞-operads are the right-lax functors. -/
theorem isOperadMap_iff_isNonUnitalRightLaxFunctor (C D : SymmetricMonoidalInfinityCategory.{u})
    (F : C.total ⟶ D.total) :
    IsOperadMap C.proj D.proj F ↔ C.IsNonUnitalRightLaxFunctor D F :=
  ⟨fun h => ⟨h.1, fun e he hi => (h.2 e ⟨hi, he⟩).2⟩,
    fun h => ⟨h.1, fun e he => ⟨(isInertEdge_app _ _ h.1 e).2 he.1, h.2 e he.2 he.1⟩⟩⟩

/-- The two simplicial sets can differ: for the natural numbers with their maximum the constant
map with value one does not keep the unit. -/
theorem exists_funTensor_ne_operadAlgebras :
    ∃ (O P : SSet.{0}) (p : O ⟶ NFin.{0}) (q : P ⟶ NFin.{0}),
      FunTensor p q ≠ operadAlgebras p q := by
  refine ⟨_, _, JoinFam.proj ℕ, JoinFam.proj ℕ, fun h => ?_⟩
  let φ : ℕ →o ℕ := OrderHom.const ℕ 1
  have hF : IsOperadMap (JoinFam.proj ℕ) (JoinFam.proj ℕ) (nerveMap (JoinFam.mapMonotone φ)) :=
    ⟨JoinFam.nerveMap_mapMonotone_comp_proj φ, fun e he =>
      ⟨he.1, JoinFam.isCoCartesianEdge_nerveMap_mapMonotone φ e he.2 he.1⟩⟩
  have hx : homVertexEquiv _ _ (nerveMap (JoinFam.mapMonotone φ)) ∈
      (operadAlgebras (JoinFam.proj ℕ) (JoinFam.proj ℕ)).obj (op ⦋0⦌) := by
    refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff]
      exact congrArg (homVertexEquiv _ _) hF.1
    · rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  rw [← h] at hx
  have h' := (vertex_mem_fullSubcomplex_iff _).1 hx.2
  rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h'
  exact absurd ((JoinFam.isSymMonFunctor_nerveMap_mapMonotone_iff φ).1 h').1 (by decide)

end SharedLemmasB
