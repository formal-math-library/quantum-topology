/-
The isomorphisms of two families of local systems are finite if they extend over formal arcs.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.MainEquivalence.Separated.FiniteOfArcs

/-!
# Finiteness of the coproduct of two families of local systems

Let `σ` and `τ` be families of local systems over algebras of finite type over an algebraically
closed field `k` of characteristic zero.  Their coproduct `υ` consists of the isomorphisms between
members of the two families.  It is finite over the product of the two bases as soon as
isomorphisms over `k⸨X⸩` between inverse images of `σ` and `τ` over `k⟦X⟧` extend.

## Main results

* `ClassicalLanglands.LocalSystemPoint.exists_lift_equiv`: inverse images of a family
* `ClassicalLanglands.LocalSystemPoint.finite_of_extends`: the criterion
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped PowerSeries LaurentSeries TensorProduct

namespace ClassicalLanglands.LocalSystemPoint

section Lift

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- Inverse images along a map of algebras, with an identification of their algebra. -/
theorem exists_lift_equiv (A : LocalSystemPoint X G) {S : Type u} [CommRing S] [Algebra k S]
    (f : A.toBunPoint.algebra →ₐ[k] S) :
    ∃ (B : LocalSystemPoint X G) (e : B.toBunPoint.algebra ≃ₐ[k] S) (m : A ⟶ B),
      ∀ a, e (m.toBunHom.map.hom a) = f a := by
  obtain ⟨⟨⟨S', P⟩, c⟩, m, hm⟩ := A.exists_lift (CommAlgCat.ofHom f)
  obtain rfl : S' = CommAlgCat.of k S :=
    IsHomLift.codomain_eq (toAlgebra X G) (CommAlgCat.ofHom f) m
  refine ⟨_, .refl, m, fun a => ?_⟩
  exact congrArg (fun g : A.toBunPoint.algebra ⟶ CommAlgCat.of k S => g.hom a)
    ((IsHomLift.fac (toAlgebra X G) (CommAlgCat.ofHom f) m).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- A map between two inverse images of a family covers each map of algebras that is compatible
with the maps from the family. -/
theorem exists_comp_eq {A B C : LocalSystemPoint X G} (m : A ⟶ B) (n : A ⟶ C) {S T : Type u}
    [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] (e : B.toBunPoint.algebra ≃ₐ[k] S)
    (e' : C.toBunPoint.algebra ≃ₐ[k] T) (φ : S →ₐ[k] T)
    (h : ∀ a, e' (n.toBunHom.map.hom a) = φ (e (m.toBunHom.map.hom a))) :
    ∃ χ : B ⟶ C, (∀ b, e' (χ.toBunHom.map.hom b) = φ (e b)) ∧ m ≫ χ = n := by
  obtain ⟨χ, ⟨hχ, hm⟩, -⟩ := existsUnique_factor m n
    (CommAlgCat.ofHom (e'.symm.toAlgHom.comp (φ.comp e.toAlgHom)))
    (CommAlgCat.hom_ext (AlgHom.ext fun a => (e'.symm_apply_eq.mpr (h a).symm)))
  refine ⟨χ, fun b => ?_, hm⟩
  replace hχ : χ.toBunHom.map.hom = e'.symm.toAlgHom.comp (φ.comp e.toAlgHom) :=
    congrArg CommAlgCat.Hom.hom hχ
  rw [hχ]
  exact e'.apply_symm_apply _

end Lift

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {σ τ υ : LocalSystemPoint X G} [Algebra.FiniteType k σ.toBunPoint.algebra]
  [Algebra.FiniteType k τ.toBunPoint.algebra] [Algebra.FiniteType k υ.toBunPoint.algebra]

/-- **The isomorphisms between the members of two families of local systems are finite** over the
product of the bases if isomorphisms over punctured formal arcs extend. -/
theorem finite_of_extends (a : σ ⟶ υ) (b : τ ⟶ υ)
    (h : ∀ ⦃y : LocalSystemPoint X G⦄ (f : σ ⟶ y) (g : τ ⟶ y), ∃! t : υ ⟶ y, a ≫ t = f ∧ b ≫ t = g)
    (hext : ∀ ⦃σ' τ' ρ : LocalSystemPoint X G⦄ (e : σ'.toBunPoint.algebra ≃ₐ[k] k⟦X⟧)
      (e' : τ'.toBunPoint.algebra ≃ₐ[k] k⟦X⟧) (e'' : ρ.toBunPoint.algebra ≃ₐ[k] k⸨X⸩)
      (m : σ' ⟶ ρ) (n : τ' ⟶ ρ),
      (∀ x, e'' (m.toBunHom.map.hom x) = algebraMap k⟦X⟧ k⸨X⸩ (e x)) →
      (∀ x, e'' (n.toBunHom.map.hom x) = algebraMap k⟦X⟧ k⸨X⸩ (e' x)) →
        (σ ⟶ σ') → ∃ i : τ' ⟶ σ', i ≫ m = n) :
    (Algebra.TensorProduct.productMap a.toBunHom.map.hom b.toBunHom.map.hom).Finite := by
  let π := Algebra.TensorProduct.productMap a.toBunHom.map.hom b.toBunHom.map.hom
  let _ : Algebra (σ.toBunPoint.algebra ⊗[k] τ.toBunPoint.algebra) υ.toBunPoint.algebra :=
    π.toRingHom.toAlgebra
  have : IsScalarTower k (σ.toBunPoint.algebra ⊗[k] τ.toBunPoint.algebra) υ.toBunPoint.algebra :=
    .of_algebraMap_eq' π.comp_algebraMap.symm
  have : Algebra.FiniteType (σ.toBunPoint.algebra ⊗[k] τ.toBunPoint.algebra)
    υ.toBunPoint.algebra := .of_restrictScalars_finiteType k _ _
  have : Algebra.FiniteType k (σ.toBunPoint.algebra ⊗[k] τ.toBunPoint.algebra) :=
    Algebra.FiniteType.trans (S := σ.toBunPoint.algebra) inferInstance inferInstance
  refine MainEquivalence.finite_of_arcs k fun f g hfg => ?_
  obtain ⟨σ', e, m, hm⟩ := σ.exists_lift_equiv (f.comp Algebra.TensorProduct.includeLeft)
  obtain ⟨τ', e', n, hn⟩ := τ.exists_lift_equiv (f.comp Algebra.TensorProduct.includeRight)
  obtain ⟨ρ, e'', l, hl⟩ := υ.exists_lift_equiv g
  obtain ⟨m', hm', hml⟩ := exists_comp_eq m (a ≫ l) e e'' (Algebra.algHom k k⟦X⟧ k⸨X⸩)
    fun x => (hl _).trans <| by
      rw [hm]
      exact (congrArg g (Algebra.TensorProduct.productMap_left_apply _ _ x).symm).trans (hfg _)
  obtain ⟨n', hn', hnl⟩ := exists_comp_eq n (b ≫ l) e' e'' (Algebra.algHom k k⟦X⟧ k⸨X⸩)
    fun x => (hl _).trans <| by
      rw [hn]
      exact (congrArg g (Algebra.TensorProduct.productMap_right_apply _ _ x).symm).trans (hfg _)
  obtain ⟨i, hi⟩ := hext e e' e'' m' n' hm' hn' m
  obtain ⟨t, ⟨hat, hbt⟩, -⟩ := h m (n ≫ i)
  have ht : t ≫ m' = l := by
    refine (h (a ≫ l) (b ≫ l)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [← Category.assoc, hat, hml]
    · rw [← Category.assoc, hbt, Category.assoc, hi, hnl]
  exact fun x => ⟨e (t.toBunHom.map.hom x), by rw [← hl, ← ht]; exact (hm' _).symm⟩

end ClassicalLanglands.LocalSystemPoint
