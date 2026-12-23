import Canon.Lemmas.PointedMorita.EuclideanAlgebras
import Canon.Lemmas.PointedMorita.Proofs.OneCopy

/-!
# Constructible factorization algebras on one copy of `ℝⁿ`

The Morita category of factorization algebras has constructible factorization algebras on several
copies of `ℝⁿ`.  Those on one copy are the constructible factorization algebras on `ℝⁿ`.

## Main results

* `FactorizationHomology.Stratification.isConstructible_iff_isEuclideanConstructible`
* `HigherCat.PointedPresentation.mem_pointedRowAlgebras_iff`: the same with values in the pointed
  objects of a row.
-/

universe u

open CategoryTheory SSet Simplicial Opposite TopologicalSpace InfinityCat HigherCat

noncomputable section

namespace FactorizationHomology.Stratification

/-- An open subset of one copy of `ℝⁿ`, as an open subset of `ℝⁿ`. -/
def ofOneCopy (n : ℕ) : Opens (Copies.{u} n (1 : ℕ)) →o Opens (ULift.{u} (Fin n → ℝ)) where
  toFun U := ⟨{x | ((0 : Fin 1), x) ∈ U}, U.isOpen.preimage (Continuous.prodMk_right _)⟩
  monotone' _ _ h _ hx := h hx

theorem isPreimageMap_ofOneCopy (n : ℕ) : IsPreimageMap (ofOneCopy.{u} n) :=
  .of_rel (R := fun x p => p = ((0 : Fin 1), x)) (fun _ _ _ h h' => h.trans h'.symm)
    fun _ _ => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => by rwa [e] at h⟩

@[reassoc]
theorem nerveMap_ofOneCopy_comp (n : ℕ) :
    nerveMap (OpenFam.mapOpens (ofOneCopy.{u} n) (isPreimageMap_ofOneCopy n).disjoint) ≫
      nerveMap (oneCopy n) = 𝟙 _ := by
  have h : (copies Set.univ).comp (ofOneCopy.{u} n) = OrderHom.id := by
    refine OrderHom.ext _ _ (funext fun U => Opens.ext (Set.ext fun ⟨i, x⟩ => ?_))
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
  exact (nerveMap_mapOpens_congr h (fun _ _ h => (isPreimageMap_copies _).disjoint _ _
    ((isPreimageMap_ofOneCopy n).disjoint _ _ h)) fun _ _ h => h).trans rfl

@[reassoc]
theorem nerveMap_oneCopy_comp (n : ℕ) :
    nerveMap (oneCopy.{u} n) ≫
      nerveMap (OpenFam.mapOpens (ofOneCopy.{u} n) (isPreimageMap_ofOneCopy n).disjoint) = 𝟙 _ := by
  have h : (ofOneCopy.{u} n).comp (copies Set.univ) = OrderHom.id :=
    OrderHom.ext _ _ (funext fun U => Opens.ext (Set.ext fun x =>
      ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩))
  exact (nerveMap_mapOpens_congr h (fun _ _ h => (isPreimageMap_ofOneCopy n).disjoint _ _
    ((isPreimageMap_copies _).disjoint _ _ h)) fun _ _ h => h).trans rfl

variable {n m : ℕ} {X : Stratification n m} {𝒯 : Set (Set (Fin n))}

/-- **A factorization algebra on one copy of `ℝⁿ` is constructible** if and only if it is so on
`ℝⁿ`. -/
theorem isConstructible_iff_isEuclideanConstructible {C : SymmetricMonoidalInfinityCategory.{u}}
    {A : nerve (OpenFam (Copies.{u} n (1 : ℕ))) ⟶ C.total} :
    X.IsConstructible 𝒯 C A ↔ X.IsEuclideanConstructible 𝒯 C (nerveMap (oneCopy n) ≫ A) := by
  constructor
  · exact fun hA => ⟨hA.1.comp_mapOpens (isPreimageMap_copies _), fun U W h hU hW hUW =>
      (isInvertibleEdge_restrict_iff _ h).2 (hA.2 _ U W h hU hW hUW)⟩
  · intro hA
    have hA' := hA.1.comp_mapOpens (isPreimageMap_ofOneCopy n)
    rw [nerveMap_ofOneCopy_comp_assoc] at hA'
    refine ⟨hA', fun a U W h hU hW hUW => isInvertibleEdge_copies hA' h a fun i _ => ?_⟩
    have hi : {i} = (Set.univ : Set (Fin 1)) := Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    have := (isInvertibleEdge_restrict_iff _ h).1 (hA.2 U W h hU hW hUW)
    rw [← hi] at this
    exact this

end FactorizationHomology.Stratification

namespace HigherCat.PointedPresentation

open FactorizationHomology FactorizationHomology.Stratification

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)
  {𝒯 : Set (Set (Fin n))} {X : Stratification n m}

/-- A map on one copy of `ℝⁿ`, with values in the pointed objects of a row, is a constructible
factorization algebra if and only if it is one on `ℝⁿ`. -/
theorem mem_pointedRowAlgebras_iff
    {A : (opens n m).obj (op (((1 : ℕ) : SegalGamma), X)) ⟶
      (rowIndex n m ⋙ P.pointedRows).obj (((1 : ℕ) : SegalGamma), X)} :
    A ∈ P.pointedRowAlgebras 𝒯 (((1 : ℕ) : SegalGamma), X) ↔ nerveMap (oneCopy n) ≫ A ∈
      P.euclideanAlgebras 𝒯 X ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)) := by
  constructor
  · rintro ⟨A', hA', e⟩
    exact ⟨_, isConstructible_iff_isEuclideanConstructible.1 hA',
      congrArg (nerveMap (oneCopy n) ≫ ·) e⟩
  · rintro ⟨A', hA', e⟩
    refine ⟨_ ≫ A', isConstructible_iff_isEuclideanConstructible.2 ?_,
      (congrArg (nerveMap (OpenFam.mapOpens (ofOneCopy n)
        (isPreimageMap_ofOneCopy n).disjoint) ≫ ·) e).trans ?_⟩
    · rw [nerveMap_oneCopy_comp_assoc]
      exact hA'
    · exact congrArg (· ≫ P.forget.app _) (nerveMap_ofOneCopy_comp_assoc n A)

end HigherCat.PointedPresentation
