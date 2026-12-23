import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.MainEquivalence.ContractingChart
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Open parts at generic points

A point of a prestack over a field that comes from an algebra of finite type comes from a domain of
finite type inside the field, and so does its membership in an open part. Conversely the point lies
in an open part as soon as any inverse image of a family over such a domain does.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsOpenPart.exists_injective`: families in an open part.
* `DerivedGeometry.ClassicalPrestack.IsOpenPart.of_injective`: open parts that a family meets.
* `DerivedGeometry.exists_comp_eq_of_injective`: domains that contain a common ring.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry

/-- Maps of domains from one ring meet over a nonzero ring. -/
theorem exists_comp_eq_of_injective {k : Type u} [Field k] {R A B : CommAlgCat.{u} k} (f : R ⟶ A)
    (g : R ⟶ B) (hA : IsDomain A) (hB : IsDomain B) (hf : Function.Injective f.hom)
    (hg : Function.Injective g.hom) :
    ∃ (C : CommAlgCat.{u} k) (f' : A ⟶ C) (g' : B ⟶ C), Nontrivial C ∧ f ≫ f' = g ≫ g' := by
  let _ : Algebra R A := f.hom.toRingHom.toAlgebra
  let _ : Algebra R B := g.hom.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun x ↦ (f.hom.commutes x).symm
  have : IsScalarTower k R B := .of_algebraMap_eq fun x ↦ (g.hom.commutes x).symm
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R A B hf hg
  refine ⟨.of k (A ⊗[R] B), CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k)),
    CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight (R := R)).restrictScalars k), this, ?_⟩
  ext x
  exact (Algebra.TensorProduct.algebraMap_apply' (R := R) (A := A) (B := B) x).symm ▸ rfl

namespace ClassicalPrestack

variable {k : Type u} [Field k] {P : ClassicalPrestack k} {U : ObjectProperty P.obj}

/-- A factorisation of the map of algebras of a map of points is one of the map of points. -/
theorem exists_factor_of_map {a b : P.obj} (n : a ⟶ b) {R : CommAlgCat.{u} k} (f : P.p.obj a ⟶ R)
    (g : R ⟶ P.p.obj b) (h : f ≫ g = P.p.map n) :
    ∃ (c : P.obj) (m : a ⟶ c) (l : c ⟶ b) (e : R ≅ P.p.obj c), m ≫ l = n ∧ P.p.map m = f ≫ e.hom ∧
      P.p.map l = e.inv ≫ g := by
  obtain ⟨c, m, hm⟩ := P.exists_lift a f
  let e := eqToIso (IsHomLift.codomain_eq P.p f m).symm
  have h₁ : P.p.map m = f ≫ e.hom := (IsHomLift.fac' P.p f m).trans (Category.id_comp _)
  obtain ⟨l, ⟨hl, hl'⟩, -⟩ := P.existsUnique_factor m n (e.inv ≫ g) (by simp [h₁, h])
  exact ⟨c, m, l, e, hl', h₁, hl⟩

/-- **A point over a field in an open part** comes from a family in it over a domain of finite
type. -/
theorem IsOpenPart.exists_injective (hU : P.IsOpenPart U) {a b : P.obj} (n : a ⟶ b)
    (ha : Algebra.FiniteType k (P.p.obj a)) (hb : IsField (P.p.obj b)) (hUb : U b) :
    ∃ (c : P.obj) (_ : a ⟶ c) (m : c ⟶ b), Algebra.FiniteType k (P.p.obj c) ∧
      IsDomain (P.p.obj c) ∧ Function.Injective (P.p.map m).hom ∧ U c := by
  obtain ⟨I, hI⟩ := hU.exists_ideal a
  let f := (P.p.map n).hom
  obtain ⟨s, hs, hs₀⟩ : ∃ s ∈ I, f s ≠ 0 := by
    by_contra! h
    have := hb.nontrivial
    exact bot_ne_top (le_bot_iff.1 (Ideal.map_le_iff_le_comap.2 fun s hs ↦ h s hs) |>.symm.trans
      ((hI b n).1 hUb))
  obtain ⟨t, ht⟩ := hb.mul_inv_cancel hs₀
  let S : Subalgebra k (P.p.obj b) := f.range ⊔ Algebra.adjoin k {t}
  have hS : S.FG := (Algebra.map_top f ▸ ha.out.map f).sup ⟨{t}, by simp⟩
  obtain ⟨c, m, l, e, -, hm, hl⟩ := P.exists_factor_of_map n (R := .of k S)
    (CommAlgCat.ofHom (f.codRestrict S fun x ↦ le_sup_left (a := f.range) ⟨x, rfl⟩))
    (CommAlgCat.ofHom S.val) rfl
  have := hb.isDomain
  have hS' := (Subalgebra.fg_iff_finiteType S).1 hS
  let E := CommAlgCat.algEquivOfIso e
  have hl' : Function.Injective (P.p.map l).hom :=
    hl ▸ Subtype.val_injective.comp E.symm.injective
  refine ⟨c, m, l, hS'.of_surjective E.toAlgHom E.surjective, hl'.isDomain _, hl', (hI c m).2 ?_⟩
  refine (Ideal.eq_top_iff_one _).2 ?_
  have ht' : t ∈ S := le_sup_right (a := f.range) (Algebra.subset_adjoin rfl)
  have h₁ : (P.p.map m).hom s * E ⟨t, ht'⟩ = 1 := by
    rw [hm, ← map_one E]
    exact (map_mul E _ _).symm.trans (congrArg E (Subtype.ext ht))
  exact h₁ ▸ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hs)

/-- **An open part that a family over a domain meets** contains its points over larger fields. -/
theorem IsOpenPart.of_injective (hU : P.IsOpenPart U) {a b c : P.obj} (n : a ⟶ b) (m : a ⟶ c)
    (ha : Algebra.FiniteType k (P.p.obj a)) (hb : IsField (P.p.obj b))
    (hn : Function.Injective (P.p.map n).hom) (hc : Nontrivial (P.p.obj c)) (hUc : U c) : U b := by
  obtain ⟨I, hI⟩ := hU.exists_ideal a
  refine (hI b n).2 ((Ideal.eq_top_iff_one _).2 ?_)
  obtain ⟨s, hs, hs₀⟩ : ∃ s ∈ I, s ≠ 0 := by
    by_contra! h
    have h₁ := (hI c m).1 hUc
    rw [(Submodule.eq_bot_iff I).2 h, Ideal.map_bot] at h₁
    exact bot_ne_top h₁
  have hs₁ : (P.p.map n).hom s ≠ 0 := fun h ↦ hs₀ (hn (h.trans (map_zero _).symm))
  obtain ⟨t, ht⟩ := hb.mul_inv_cancel hs₁
  exact ht ▸ Ideal.mul_mem_right t _ (Ideal.mem_map_of_mem _ hs)

end ClassicalPrestack

end DerivedGeometry
