import Canon.Lemmas.LanglandsTheory.Tori.DiscParameters
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscQuotientChange
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.CompletePoints

/-!
# Points of a smooth algebra on the disc around a tuple

The functions on the disc around a tuple of points of a curve are complete along the graphs, and
modulo their powers finite projective over the base.  So the points of a smooth algebra in the
functions on these discs, over all changes of the base that keep the tuple, are the points over the
base of an algebra that contracts to a smooth one.

## Main results

* `SatakeTheory.exists_discPoints`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor functionsFunctor_baseHom)
open scoped TensorProduct

namespace SatakeTheory

/-- A relation that is a bijection is an equivalence. -/
theorem exists_equiv_of_existsUnique {α β : Sort*} {r : α → β → Prop} (h : ∀ a, ∃! b, r a b)
    (h' : ∀ b, ∃! a, r a b) : ∃ e : α ≃ β, ∀ a b, r a b ↔ e a = b := by
  choose e he hu using h
  have hb : Function.Bijective e := ⟨fun a a' haa => (h' (e a')).unique (haa ▸ he a) (he a'),
    fun b => (h' b).exists.imp fun a ha => (hu a b ha).symm⟩
  exact ⟨.ofBijective e hb, fun a b => ⟨fun hab => (hu a b hab).symm, fun hab => hab ▸ he a⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Modulo the powers of the ideal of the graphs functions change by extension of scalars. -/
theorem bijective_quotientLift_functions {D D' : PuncturedDiscData X} (f : D ⟶ D')
    (hD : D.punctured = ∅) (hD' : D'.punctured = ∅)
    (hf : ∀ p ∈ D.points, testHom f.map ≫ p ∈ D'.points) (n : ℕ) :
    letI := f.map.hom.toRingHom.toAlgebra
    Function.Bijective (quotientLift (R := D'.algebra) (graphsFunctionsIdeal D) D'.baseHom
      (functionsFunctor.map f).hom.toRingHom (fun a => (functionsFunctor_baseHom f a).symm) n) := by
  let _ := f.map.hom.toRingHom.toAlgebra
  obtain ⟨θ, hθ, hθe⟩ := exists_quotient_change_functions f hD hD' hf n
  refine (congrArg Function.Bijective (funext fun z => ?_)).mpr hθ
  induction z with
  | zero => rw [map_zero, map_zero]
  | tmul b s =>
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact (hθe b s).symm
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- **Points of a smooth algebra on the disc around a tuple** are corepresented, over the base of
the tuple, by an algebra that contracts to a smooth one. -/
theorem exists_discPoints (D : PuncturedDiscData X) (hD : D.punctured = ∅) (H : Type u) [CommRing H]
    [Algebra k H] [Algebra.Smooth k H] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra D.algebra B)
      (_ : IsScalarTower k D.algebra B), ContractsToSmooth D.algebra B ∧
      ∃ κ : ∀ {D' : PuncturedDiscData X} (f : D ⟶ D'), D'.punctured = ∅ →
          (∀ p ∈ D.points, testHom f.map ≫ p ∈ D'.points) →
          {β : B →ₐ[k] D'.algebra // ∀ r, β (algebraMap D.algebra B r) = f.map.hom r} ≃
            (H →ₐ[k] functionsFunctor.obj D'),
        ∀ {D' D'' : PuncturedDiscData X} (f : D ⟶ D') (g : D' ⟶ D'') (h' h'' hp' hp'')
          (β : {β : B →ₐ[k] D'.algebra // ∀ r, β (algebraMap D.algebra B r) = f.map.hom r}),
          κ (f ≫ g) h'' hp'' ⟨g.map.hom.comp β.1, fun r => congrArg g.map.hom (β.2 r)⟩ =
            (functionsFunctor.map g).hom.comp (κ f h' hp' β) := by
  have hI := isMonogenicOfDegree_graphs hD
  let I := graphsFunctionsIdeal D
  obtain ⟨B, _, _, hc, υ, hυ⟩ := exists_completePoints (k := k) (A := D.algebra) I H
    hI.finite_quotient hI.projective_quotient
  let _ : Algebra k B := ((algebraMap D.algebra B).comp (algebraMap k D.algebra)).toAlgebra
  have : IsScalarTower k D.algebra B := .of_algebraMap_eq' rfl
  refine ⟨B, _, ‹_›, _, this, hc, ?_⟩
  let P {D' : PuncturedDiscData X} (f : D ⟶ D') : Type u :=
    {β : B →ₐ[k] D'.algebra // ∀ r, β (algebraMap D.algebra B r) = f.map.hom r}
  have hq {D' : PuncturedDiscData X} (f : D ⟶ D') (β : P f) (r : D.algebra) :
      D'.baseHom.comp β.1.toRingHom (algebraMap D.algebra B r) =
        (functionsFunctor.map f).hom.toRingHom (algebraMap D.algebra (functionsFunctor.obj D) r) :=
    (congrArg D'.baseHom (β.2 r)).trans (functionsFunctor_baseHom f r).symm
  let r {D' : PuncturedDiscData X} (f : D ⟶ D') (β : P f) (ψ : H →ₐ[k] functionsFunctor.obj D') :
      Prop := ∀ m x, Ideal.Quotient.mk _ (ψ x) = quotientLift I _ _ (hq f β) (2 ^ m) (υ m x)
  have key (D' : PuncturedDiscData X) (f : D ⟶ D') (hD' : D'.punctured = ∅)
      (hf : ∀ p ∈ D.points, testHom f.map ≫ p ∈ D'.points) :
      ∃ e : P f ≃ (H →ₐ[k] functionsFunctor.obj D'), ∀ β ψ, r f β ψ ↔ e β = ψ := by
    have := LanglandsTheory.isAdicComplete_graphsFunctionsIdeal hD'
    obtain ⟨c, hc⟩ := exists_pow_graphsFunctionsIdeal_le f hf
    obtain ⟨h₁, h₂⟩ := hυ (φ := (functionsFunctor.map f).hom.toRingHom)
      (fun c => (congrArg (functionsFunctor.map f).hom (LanglandsTheory.baseHom_algebraMap c)).trans
        ((functionsFunctor.map f).hom.commutes c))
      (isAdicComplete_of_le (map_graphsFunctionsIdeal_le f) hc)
    refine exists_equiv_of_existsUnique (fun β => h₁ (hq f β)) fun ψ => ?_
    let _ := f.map.hom.toRingHom.toAlgebra
    have : IsScalarTower k D.algebra D'.algebra := .of_algebraMap_eq fun c =>
      (f.map.hom.commutes c).symm
    obtain ⟨β, hβ, hu⟩ := h₂ (p := D'.baseHom) (fun a => (functionsFunctor_baseHom f a).symm)
      (bijective_quotientLift_functions f hD hD' hf) ψ
    exact ⟨⟨β.restrictScalars k, β.commutes⟩, hβ, fun β' hβ' => Subtype.ext (AlgHom.ext fun b =>
      AlgHom.congr_fun (hu { β'.1 with commutes' := β'.2 } hβ') b)⟩
  choose κ hκ using key
  refine ⟨fun {D'} f h' hp' => κ D' f h' hp', fun {D' D''} f g h' h'' hp' hp'' β =>
    (hκ D'' (f ≫ g) h'' hp'' _ _).1 fun m x => ?_⟩
  let ρ := (functionsFunctor.map g).hom.toRingHom
  have hφ (s : functionsFunctor.obj D) : ρ ((functionsFunctor.map f).hom s) =
      (functionsFunctor.map (f ≫ g)).hom s := by
    rw [functionsFunctor.map_comp, CommAlgCat.hom_comp]
    rfl
  have h := (congrArg (Ideal.quotientMap _ ρ (map_pow_le_comap I hφ (2 ^ m)))
    ((hκ D' f h' hp' β _).2 rfl m x)).trans (quotientMap_quotientLift I (hq f β)
      (hq (f ≫ g) ⟨g.map.hom.comp β.1, fun r => congrArg g.map.hom (β.2 r)⟩)
      (fun b => functionsFunctor_baseHom g (β.1 b)) hφ (2 ^ m) (υ m x))
  rwa [Ideal.quotientMap_mk] at h

end SatakeTheory

end
