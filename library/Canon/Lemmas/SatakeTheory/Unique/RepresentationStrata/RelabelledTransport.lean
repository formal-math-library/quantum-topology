import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.RelabelledLifts
import Canon.Lemmas.SatakeTheory.Unique.RepresentationStrata.BackwardTransport

/-!
# Transport of representations along relabellings

Along a map of operations whose labels reach those of the whole the points of the spaces on which
representations live lift back, so their transport is a weak equivalence of the fibres over a tuple
and the restricted one.

## Main results

* `SatakeTheory.liftsBack_representationPoints`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral SSet
  SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory

/-- The minimum of two vertices of the interval is the first one, or the start and below it. -/
theorem minMap_vertex (a b : (Δ[1] : SSet.{u}) _⦋0⦌) :
    minMap.app _ (a, b) = a ∨ minMap.app _ (a, b) = stdSimplex.obj₀Equiv.symm 0 ∧
      a = stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  have h : minMap.app (op ⦋0⦌) ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :
      (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = stdSimplex.obj₀Equiv.symm (min i j) :=
    SSet.stdSimplex.ext _ _ fun _ => rfl
  rw [h]
  fin_cases i <;> fin_cases j <;> simp

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K : SSet.{u + 1}}

/-- Points of the spaces of representations lift back along an edge of tuples over one algebra that
relabels. -/
theorem liftsBack_of_isTupleRelabelling (W : Prestack k) {e : Δ[1] ⟶ (operationTuples X).left}
    {b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (hb : e ≫ (operationTuples X).hom ≫ snd _ _ = SSet.const b)
    {φ : nerveEquiv ((e ≫ tupleChains X).app _ (stdSimplex.obj₀Equiv.symm 0)) ⟶
      nerveEquiv ((e ≫ tupleChains X).app _ (stdSimplex.obj₀Equiv.symm 1))}
    (hφ : IsTupleRelabelling φ) : LiftsBack (representationPoints X W).hom e := by
  intro C m w A hw hA
  refine exists_lift_of_isTupleRelabelling W (γ := m ≫ e) ?_ ?_ ?_ A ?_ w hw
  · rw [ι₁_comp_assoc, reassoc_of% show ι₁ ≫ minMap = _ from lift_minMap_one (𝟙 Δ[1])]
  · simp only [Category.assoc, hb, SSet.comp_const]
  · intro v
    have key : ∀ a b : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
        a = b ∨ a = stdSimplex.obj₀Equiv.symm 0 ∧ b = stdSimplex.obj₀Equiv.symm 1 →
        ∃ ψ : nerveEquiv ((e ≫ tupleChains X).app _ a) ⟶ nerveEquiv ((e ≫ tupleChains X).app _ b),
          IsTupleRelabelling ψ := by
      rintro a b (rfl | ⟨rfl, rfl⟩)
      · exact ⟨𝟙 _, .of_eqToHom rfl⟩
      · exact ⟨φ, hφ⟩
    exact key _ _ (minMap_vertex (m.app _ v.1) v.2)
  · rw [← comp_whiskerRight_assoc, hA, const_whiskerRight_interval, reassoc_of% lift_zero_minMap,
      reassoc_of% hA, ← Category.assoc, SSet.comp_const]

/-- Along a path of tuples over one relabelling and constant algebras each tuple relabels. -/
theorem isTupleRelabelling_tupleMorphism {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : IsRelabelling f) {t : K ⊗ Δ[1] ⟶ (operationTuples X).left} {b : K ⟶ animatedAlgebras k}
    (ht : t ≫ (operationTuples X).hom ≫ fst _ _ =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hb : t ≫ operationTuples.toAlgebras X = fst _ _ ≫ b) (y : K _⦋0⦌) :
    IsTupleRelabelling (tupleMorphism (vertexEdge y) t) where
  relabelling := by
    have hop : (t ≫ tupleChains X) ≫ tupleOperations X =
        snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
      rw [Category.assoc, tupleChains_operations, ht]
    have hc := homEquiv_map_congr (vertexEdge y) hop
    have h₁ : nerve.homEquiv ((vertexEdge y).map ((t ≫ tupleChains X) ≫ tupleOperations X)) =
        (tupleMorphism (vertexEdge y) t).1.1 :=
      homEquiv_map_operationNerveMap (CategoryOfElements.π (operationTupleFunctor X) ⋙
        CategoryTheory.Prod.fst FactorisationOperation.{u + 1} (CommAlgCat.{u} k))
        ((vertexEdge y).map (t ≫ tupleChains X))
    have h₂ := isRelabelling_homEquiv f hf ((vertexEdge y).map
      (snd K Δ[1] ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge))
      (show (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = _ by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
        rfl)
    rw [h₁] at hc
    have aux : ∀ {a a' b b' : FactorisationOperation.{u + 1}} (g : a ⟶ b) (h : a' ⟶ b')
        (p : b = b') (q : a = a'), g ≫ eqToHom p = eqToHom q ≫ h → IsRelabelling h →
        IsRelabelling g := by
      rintro a _ b _ g h rfl rfl hg hh
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at hg
      rwa [hg]
    exact aux _ _ _ _ hc h₂
  algebra := by
    have hb₁ : (ι₁ ≫ t) ≫ operationTuples.toAlgebras X = b := by
      rw [Category.assoc, hb, ι₁_fst_assoc]
    obtain ⟨e₀, e₁, he⟩ := tupleMorphism_snd (β := t) (β' := fst K Δ[1] ≫ ι₁ ≫ t)
      (hb.trans ((congrArg (fst K Δ[1] ≫ ·) hb₁).symm.trans (Category.assoc _ _ _).symm)) y
    obtain ⟨e', he'⟩ := tupleMorphism_fst_eq (ι₁ ≫ t) y
    obtain ⟨e'', he''⟩ := (IsTupleRelabelling.of_eqToHom e').algebra
    rw [he', he'', eqToHom_trans, comp_eqToHom_iff, eqToHom_trans] at he
    exact ⟨_, he⟩

/-- **Points of the spaces of representations lift back** along a path of tuples over a map of
operations whose labels reach those of the whole and constant algebras. -/
theorem liftsBack_representationPoints (W : Prestack k) {ρ σ : FactorisationOperation.{u + 1}}
    {f : ρ ⟶ σ} (hf : IsRelabelling f) {t : K ⊗ Δ[1] ⟶ (operationTuples X).left}
    {b : K ⟶ animatedAlgebras k}
    (ht : t ≫ (operationTuples X).hom ≫ fst _ _ =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hb : t ≫ operationTuples.toAlgebras X = fst _ _ ≫ b) (y : K _⦋0⦌) :
    LiftsBack (representationPoints X W).hom (lift (SSet.const y) (𝟙 _) ≫ t) := by
  have hb' : (lift (SSet.const y) (𝟙 _) ≫ t) ≫ (operationTuples X).hom ≫ snd _ _ =
      SSet.const (b.app _ y) := by
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) hb).trans ?_
    rw [lift_fst_assoc, SSet.const_comp]
  have hy (i : Fin 2) : (lift (SSet.const y) (𝟙 Δ[1])).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i))).app (op ⦋0⦌) y :=
    Prod.ext (SSet.const_app_vertex y (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u + 1}) _⦋0⦌))
      (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) y).symm
  have h₀ := congrArg (fun z => nerveEquiv ((t ≫ tupleChains X).app _ z)) (hy 0)
  have h₁ := congrArg (fun z => nerveEquiv ((t ≫ tupleChains X).app _ z)) (hy 1)
  exact liftsBack_of_isTupleRelabelling W hb' (((IsTupleRelabelling.of_eqToHom h₀).comp
    (isTupleRelabelling_tupleMorphism hf ht hb y)).comp (.of_eqToHom h₁.symm))

end SatakeTheory

end
