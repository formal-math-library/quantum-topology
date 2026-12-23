import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.Points
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.Proofs.CompositeAlgebraBar
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyDiagrams

/-!
# The unit algebra maps to every algebra

A section of a coCartesian fibration over a category with an initial object receives a map from the
section that pushes its first value forward.  For algebras this is the map from the unit algebra.

## Main results

* `InfinityCat.exists_coCartesianSection_homotopy`
* `Supplements.PointedMorita.exists_unitAlgebra`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open HigherCat HigherCat.Bridge InfinityCat ComparisonTheorems.CompositeAlgebra

noncomputable section

namespace InfinityCat

/-- Every section receives a map from one that sends all edges to coCartesian ones. -/
theorem exists_coCartesianSection_homotopy {J : Type u} [Category.{0} J] {x₀ : J}
    (hx : IsInitial x₀) {C S : SSet.{u}} [Quasicategory S] {p : C ⟶ S}
    (hp : IsCoCartesianFibration p)
    (A : nerve J ⟶ C) : ∃ (U : nerve J ⟶ C) (g : nerve J ⊗ Δ[1] ⟶ C), g ≫ p = fst _ _ ≫ A ≫ p ∧
      ι₀ ≫ g = U ∧ ι₁ ≫ g = A ∧ ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e) := by
  let α : (Functor.const J).obj x₀ ⟶ 𝟭 J := { app := fun x => hx.to x }
  let g₀ : nerve J ⊗ Δ[1] ⟶ C := nerveHomotopy α ≫ A
  obtain ⟨d, hdp, hd₀, hd⟩ :=
    hp.exists_coCartesian_homotopy (ι₀ ≫ g₀) (g₀ ≫ p) (Category.assoc _ _ _).symm
  have hd' : IsCoCartesianEdge ((ihom (nerve J)).map p)
      (SSet.yonedaEquiv (MonoidalClosed.curry d)) :=
    isCoCartesianEdge_ihom_map hp.1 _ fun k => by rw [ev_app_yonedaEquiv_curry]; exact hd k
  obtain ⟨x, hx₂, hx₁, hxp⟩ := hd'.exists_two_simplex
    (SSet.yonedaEquiv (MonoidalClosed.curry g₀))
    (by
      rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, whiskerLeft_δ_eq_fst_ι 1 0 (by decide),
        Category.assoc, Category.assoc]
      exact congrArg (fun φ => SSet.yonedaEquiv (MonoidalClosed.curry (fst _ Δ[0] ≫ φ))) hd₀.symm)
    (SSet.yonedaEquiv (MonoidalClosed.curry (nerve J ◁ stdSimplex.σ (1 : Fin 2) ≫ g₀ ≫ p)))
    (by rw [δ_yonedaEquiv_curry, ihom_map_yonedaEquiv_curry, ← Category.assoc,
      whiskerLeft_δ_two_σ_one, Category.id_comp, hdp])
    (by rw [δ_yonedaEquiv_curry, ihom_map_yonedaEquiv_curry, ← Category.assoc,
      whiskerLeft_δ_one_σ_one, Category.id_comp])
  obtain ⟨G, rfl⟩ := exists_eq_yonedaEquiv_curry x
  rw [δ_yonedaEquiv_curry] at hx₂ hx₁
  rw [ihom_map_yonedaEquiv_curry] at hxp
  have h₁ := yonedaEquiv_curry_injective hx₁
  have h₂ := yonedaEquiv_curry_injective hx₂
  have hA : ι₁ ≫ g₀ = A := by
    rw [← Category.assoc, ι₁_nerveHomotopy]
    exact Category.id_comp A
  refine ⟨ι₁ ≫ d, nerve J ◁ stdSimplex.δ 0 ≫ G, ?_, ?_, ?_, fun e => ?_⟩
  · rw [Category.assoc, yonedaEquiv_curry_injective hxp, ← Category.assoc,
      whiskerLeft_δ_zero_σ_one, Category.assoc, ← Category.assoc ι₁, hA]
  · rw [← Category.assoc, ι₀_whiskerLeft_δ_zero, Category.assoc, h₂]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ_zero, Category.assoc, h₁, hA]
  · refine isCoCartesianEdge_app_end hp.1 d e ?_ hd
    have : Quasicategory C := have := hp.1; quasicategory_of_innerFibration p
    let v : C _⦋0⦌ := A.app (op ⦋0⦌) (nerveEquiv.symm x₀)
    have h₀ : ι₀ ≫ g₀ = SSet.const v := by
      rw [← Category.assoc, ι₀_nerveHomotopy]
      exact (congrArg (· ≫ A) (nerveMap_const x₀)).trans (SSet.const_comp _ _)
    rw [hd₀, h₀]
    refine (congrArg (IsCoCartesianEdge p) ?_).mp
      (isCoCartesianEdge_of_isInvertibleEdge hp.1 (Edge.id v)
        ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id v)))
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => C.map g.op v) (Subsingleton.elim _ _)

end InfinityCat

namespace Supplements.PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (P : PointedMorita q w 1)
  (h : IsPointing q w)

/-- **The unit algebra** maps to every algebra: a diagram of coCartesian edges. -/
theorem exists_unitAlgebra (s : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ _⦋0⦌) :
    ∃ v : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ _⦋1⦌,
      (lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌).δ 0 v = s ∧ ∀ e, IsCoCartesianEdge q
        ((P.diagram h le_rfl ((lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌).δ 1 v)).app (op ⦋1⦌) e) := by
  let p := deltaPower.proj q 1 (1 : ℕ)
  let I : Fin 1 → SimplexCategory := (lastShape 1).obj ⦋0⦌
  obtain ⟨hp, hg⟩ := ComparisonTheorems.TCPresentation.hasGoodRelativeTensorProducts_deltaPower_one
    h.isSymmetricMonoidal h.hasGoodRelativeTensorProducts
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  let φ : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ ≅
      (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) := (P.familyIso h le_rfl).app (op ⦋0⦌)
  let A : NDelta.over.{u} I ⟶ (deltaPower q 1 (1 : ℕ) : SSet.{u}) :=
    (homVertexEquiv _ _).symm (φ.hom.app _ s).1
  have hA : DeltaAlg.IsComposite p I A := (vertex_mem_fullSubcomplex_iff _).1 (φ.hom.app _ s).2.2
  obtain ⟨U, g, hgp, hU, hA₁, hc⟩ := exists_coCartesianSection_homotopy
    (J := (Over (DeltaN.of.{u} I))ᵒᵖ) (initialOpOfTerminal Over.mkIdTerminal)
      hp.isCoCartesianFibration A
  have hAp : A ≫ p = NDelta.overProj.{u} I := hA.2.2.1.1
  have hUp : U ≫ p = NDelta.overProj.{u} I := by
    rw [← hU, Category.assoc, hgp, ι₀_fst_assoc, hAp]
  have hUc : DeltaAlg.IsComposite p I U :=
    ComparisonTheorems.TCPresentation.isComposite_of_le_one hp hg (fun i => Nat.zero_le 1)
      ⟨hUp, fun e _ _ => hc e⟩
  let G : Δ[1] ⟶ (ihom (NDelta.over.{u} I)).obj (deltaPower q 1 (1 : ℕ) : SSet.{u}) :=
    MonoidalClosed.curry g
  have hG (k : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (homVertexEquiv _ _).symm (G.app _ k) = lift (𝟙 _) (SSet.const k) ≫ g := by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have hG₀ : (homVertexEquiv _ _).symm (G.app _ (stdSimplex.obj₀Equiv.symm 0)) = U :=
    (hG _).trans hU
  have hG₁ : (homVertexEquiv _ _).symm (G.app _ (stdSimplex.obj₀Equiv.symm 1)) = A :=
    (hG _).trans hA₁
  have hr : SSet.Subcomplex.range G ≤ predAlg p (DeltaAlg.IsComposite p) I := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex G fun k => ?_)
    · rw [← MonoidalClosed.curry_natural_right, hgp, hAp, curry_fst_comp]
      rfl
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      change DeltaAlg.IsComposite p I ((homVertexEquiv _ _).symm _)
      fin_cases i
      · exact hG₀ ▸ hUc
      · exact hG₁ ▸ hA
  let x : (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) _⦋1⦌ :=
    SSet.yonedaEquiv (SSet.Subcomplex.lift G hr)
  have hx₀ : (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}).δ 0 x = φ.hom.app _ s := by
    refine Subtype.ext ((homVertexEquiv _ _).symm.injective (Eq.trans ?_ hG₁))
    exact congrArg (fun y => (homVertexEquiv _ _).symm y) (δ_zero_yonedaEquiv G)
  have hx₁ : (homVertexEquiv _ _).symm ((predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}).δ 1 x).1 =
      U := (congrArg (fun y => (homVertexEquiv _ _).symm y) (δ_one_yonedaEquiv G)).trans hG₀
  have hφ (y : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ _⦋0⦌) : P.diagram h le_rfl y =
      (homVertexEquiv _ _).symm (φ.hom.app _ y).1 ≫ powerValue q 1 := rfl
  have hφ' (y : (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) _⦋0⦌) :
      φ.hom.app _ (φ.inv.app _ y) = y := congrArg (fun f => f.app (op ⦋0⦌) y) φ.inv_hom_id
  clear_value φ
  refine ⟨φ.inv.app _ x, ?_, fun e => ?_⟩
  · rw [← δ_naturality_apply, hx₀]
    exact congrArg (fun f => f.app (op ⦋0⦌) s) φ.hom_inv_id
  · rw [← δ_naturality_apply, hφ, hφ', hx₁]
    exact (isCoCartesianEdge_powerValue_iff h.isSymmetricMonoidal.isCoCartesianFibration _).2 (hc e)

end Supplements.PointedMorita

end
