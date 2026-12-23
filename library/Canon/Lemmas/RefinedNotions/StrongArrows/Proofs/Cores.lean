import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalRows
import Canon.Lemmas.RefinedNotions.StrongArrows.Evaluation

/-!
# Diagrams of maps of algebras with strong values

The equivalences between diagrams of shape `K` of maps of algebras in a row have maps in this row as
values at the vertices of `K`. Up to weak equivalence it makes no difference to ask that these
values come from the row at `(0, …, 0)`.

## Main results

* `RefinedNotions.isWeakEquivalence_coreMap_of_vertices`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HomotopicalAlgebra
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.modelCategoryQuillen InfinityCat HigherCat HigherCat.Bridge

namespace RefinedNotions

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} (k : SegalGamma) (I : Fin n → SimplexCategory)
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hmono : ∀ (l : Fin m → SimplexCategory) (c : NFin.{u} _⦋0⦌) (j : ℕ),
    IsHomotopyPullback (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c))))
  {l : Fin m → SimplexCategory} {K A : SSet.{u}}

include hmono

/-- Diagrams of algebras of the row at `(0, …, 0)` form a homotopy monomorphism into those of a
row. -/
theorem isHomotopyPullback_diag_coreMap_ihom_rowAlgShift (J : SSet.{u}) :
    IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom J).map (rowAlgShift k I hπ hdeg (toZero l))))
      (SSet.coreMap ((ihom J).map (rowAlgShift k I hπ hdeg (toZero l)))) := by
  have := fun l => quasicategory_valueHom hπ (k := k) (I := I) (l := l)
  have := fun l => quasicategory_rowAlg (n := n) hπ k I l
  have := fun (Q : SSet.{u}) [Quasicategory Q] =>
    SSet.kanComplex_core_of_quasicategory ((ihom J).obj Q)
  refine isHomotopyPullback_diag_of_comp
    (isHomotopyPullback_diag_coreMap_rowAlgValue hπ (l := l) J) ?_
  rw [← SSet.coreMap_comp, ← CategoryTheory.Functor.map_comp, rowAlgShift_value,
    CategoryTheory.Functor.map_comp, SSet.coreMap_comp]
  exact isHomotopyPullback_diag_comp (isHomotopyPullback_diag_coreMap_rowAlgValue hπ J)
    (isHomotopyPullback_diag_coreMap_valueMap k I hπ hdeg hmono l J)

/-- Diagrams of maps of algebras in a row are equivalent, up to their equivalences, to those with
values in the algebras of the row at `(0, …, 0)`. -/
theorem isWeakEquivalence_coreMap_of_vertices
    {a : A ⟶ (ihom (vertexPart K : SSet.{u})).obj (rowAlg π n k I (zeroIndex m) : SSet.{u})}
    {b : A ⟶ (ihom K).obj (rowAlg π n k I l : SSet.{u})}
    (sq : IsPullback a b ((ihom _).map (rowAlgShift k I hπ hdeg (toZero l)))
      ((MonoidalClosed.pre (vertexPart K).ι).app _)) :
    HigherCat.IsWeakEquivalence (SSet.coreMap b) := by
  have := fun l => quasicategory_rowAlg (n := n) hπ k I l
  have := fun (J Q : SSet.{u}) [Quasicategory Q] =>
    SSet.kanComplex_core_of_quasicategory ((ihom J).obj Q)
  have := fibration_coreMap_pre (X := (rowAlg π n k I l : SSet.{u})) (vertexPart K).ι
  have hw : HigherCat.IsWeakEquivalence (SSet.coreMap ((ihom (vertexPart K : SSet.{u})).map
      (rowAlgShift k I hπ hdeg (toZero l)))) := by
    refine isWeakEquivalence_of_diag
      (isHomotopyPullback_diag_coreMap_ihom_rowAlgShift k I hπ hdeg hmono _) fun c => ?_
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    let f := yonedaEquiv.symm x.1
    choose z hz using fun v : K _⦋0⦌ => exists_eq_rowAlgShift_toZero k I hπ hdeg
      (yonedaEquiv (f ≫ evalVertex _ (vertexIn v)))
    have hf : vertexFamily (fun v => yonedaEquiv.symm (z v)) ≫ (ihom _).map _ = f :=
      vertexPart_hom_ext fun v => by
        rw [Category.assoc, map_evalVertex, ← Category.assoc, vertexFamily_evalVertex]
        exact yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hz])
    refine ⟨SSet.π₀.mk ⟨yonedaEquiv (vertexFamily fun v => yonedaEquiv.symm (z v)),
      Canon.vertex_mem_core _⟩, congrArg SSet.π₀.mk (Subtype.ext ?_)⟩
    exact (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv hf).trans
      (Equiv.apply_symm_apply _ _))
  obtain ⟨g, h₁, h₂⟩ := hw.exists_homotopyInverse
  exact isWeakEquivalence_of_isPullback_of_homotopyInverse g h₁ h₂
    (isPullback_coreMap_of_isPullback sq).flip

end RefinedNotions
