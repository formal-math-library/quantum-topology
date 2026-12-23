import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.BoundedPoints
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.FiniteType

/-!
# Functors that are increasing unions of closed affine parts

A functor of sets on algebras is *ind-affine* here when it is the union of an increasing sequence of
closed parts that are corepresented by algebras of finite type.  For algebras `R` and `O` of finite
type and an algebra `B` of finite type over `R ⊗ O` the points of `B` with values in `A ⊗ O` are
such a functor of `A`: the values at generators have coordinates in larger and larger finite parts
of a basis of `O`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsIndAffine`
* `SatakeTheory.CoarseFunctor.pointsAlong`, `SatakeTheory.CoarseFunctor.isIndAffine_pointsAlong`
-/

noncomputable section

universe u

open TensorProduct CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- The functor is the union of an increasing sequence of closed parts corepresented by algebras of
finite type. -/
def IsIndAffine (F : CommAlgCat.{u} k ⥤ Type u) : Prop :=
  ∃ S : ℕ → ∀ A : CommAlgCat.{u} k, Set (F.obj A),
    (∀ A, Monotone fun n => S n A) ∧ (∀ A a, ∃ n, a ∈ S n A) ∧
    (∀ n (A : CommAlgCat.{u} k) (a : F.obj A), ∃ t : Finset A, ∀ (A' : CommAlgCat.{u} k)
      (g : A ⟶ A'), F.map g a ∈ S n A' ↔ ∀ x ∈ t, g.hom x = 0) ∧
    ∀ n, ∃ (B : CommAlgCat.{u} k) (u : F.obj B), Algebra.FiniteType k B ∧ u ∈ S n B ∧
      ∀ A, ∀ a ∈ S n A, ∃! g : B ⟶ A, F.map g u = a

variable (k) (R O B : Type u) [CommRing R] [Algebra k R] [CommRing O] [Algebra k O] [CommRing B]
  [Algebra (R ⊗[k] O) B]

/-- The points of an algebra over `R ⊗ O` with values in `A ⊗ O`, for algebras `A` under `R`. -/
def pointsAlong : CommAlgCat.{u} k ⥤ Type u where
  obj A := {p : (R →ₐ[k] A) × (B →+* A ⊗[k] O) //
    ∀ a, p.2 (algebraMap _ B a) = Algebra.TensorProduct.map p.1 (AlgHom.id k O) a}
  map {A A'} g := TypeCat.ofHom fun p => ⟨(g.hom.comp p.1.1,
    (Algebra.TensorProduct.map g.hom (AlgHom.id k O)).toRingHom.comp p.1.2), fun a => by
      refine (congrArg (Algebra.TensorProduct.map g.hom (AlgHom.id k O)) (p.2 a)).trans ?_
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]⟩
  map_id A := by
    ext p x
    · rfl
    · exact DFunLike.congr_fun Algebra.TensorProduct.map_id (p.1.2 x)
  map_comp g g' := by
    ext p x
    · rfl
    · refine (DFunLike.congr_fun (Algebra.TensorProduct.map_comp g'.hom g.hom (AlgHom.id k O)
        (AlgHom.id k O)) (p.1.2 x)) 

variable {k O} in
omit [CommRing R] [Algebra k R] [CommRing B] [Algebra (R ⊗[k] O) B] in
/-- Bases of algebras of finite type are countable. -/
theorem countable_basisIndex [Algebra.FiniteType k O] {ι : Type u} (b : Module.Basis ι k O) :
    Countable ι := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType k O›
  let J : Set O := Set.range fun m : Fin n →₀ ℕ => f (MvPolynomial.monomial m 1)
  have hJ : Submodule.span k J = ⊤ := by
    have h := congrArg (Submodule.map f.toLinearMap) (MvPolynomial.basisMonomials (Fin n) k).span_eq
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 hf, ← Set.range_comp] at h
    simpa [J, Function.comp_def] using h
  exact Cardinal.mk_le_aleph0_iff.1 ((Cardinal.mk_range_eq b b.injective).symm.le.trans
    ((b.le_span hJ).trans (Set.countable_range _).le_aleph0))

/-- **The points of an algebra over `R ⊗ O` with values in `A ⊗ O` are ind-affine** in `A`. -/
theorem isIndAffine_pointsAlong [Algebra.FiniteType k R] [Algebra.FiniteType k O]
    [Algebra.FiniteType (R ⊗[k] O) B] : IsIndAffine (pointsAlong k R O B) := by
  let b := Module.Basis.ofVectorSpace k O
  have := countable_basisIndex b
  obtain ⟨e, he⟩ := exists_injective_nat (Module.Basis.ofVectorSpaceIndex k O)
  let F (n : ℕ) : Finset (Module.Basis.ofVectorSpaceIndex k O) :=
    ((Set.finite_lt_nat n).preimage he.injOn).toFinset
  have hF : ∀ n i, i ∈ F n ↔ e i < n := fun n i => by simp [F]
  obtain ⟨r, x, hx⟩ : ∃ (r : ℕ) (x : Fin r → B), Algebra.adjoin (R ⊗[k] O) (Set.range x) = ⊤ := by
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R ⊗[k] O) (A := B)
    refine ⟨_, fun i => (s.equivFin.symm i : B), ?_⟩
    rw [← hs, show (fun i => (s.equivFin.symm i : B)) = Subtype.val ∘ s.equivFin.symm from rfl,
      Set.range_comp, EquivLike.range_eq_univ, Set.image_univ, Subtype.range_coe]
  refine ⟨fun n A => {p | ∀ l, HasCoordsIn b (F n) (p.1.2 (x l))}, fun A n m hnm p hp l i hi =>
    hp l i fun h => hi ((hF m i).2 (((hF n i).1 h).trans_le hnm)), fun A p => ?_, fun n A p => ?_,
    fun n => ?_⟩
  · let c (l : Fin r) := (Algebra.TensorProduct.basis A b).repr (p.1.2 (x l))
    refine ⟨Finset.univ.sup fun l => (c l).support.sup fun i => e i + 1, fun l i hi =>
      by_contra fun h => hi ((hF _ i).2 ?_)⟩
    exact (Finset.le_sup (f := fun i => e i + 1) (Finsupp.mem_support_iff.2 h)).trans
      (Finset.le_sup (f := fun l => (c l).support.sup fun i => e i + 1) (Finset.mem_univ l))
  · obtain ⟨t, ht⟩ := exists_coords_outside b (F n) fun l => p.1.2 (x l)
    exact ⟨t, fun A' g => ht A' g.hom⟩
  · obtain ⟨W, _, _, j, e, hj, he, heF, hW⟩ := exists_boundedPointsAlgebra b x hx (F n)
    refine ⟨.of k W, ⟨⟨j, e⟩, he⟩, ?_, heF, fun A p hp => ?_⟩
    · refine RingHom.finiteType_algebraMap.1 ?_
      rw [← j.comp_algebraMap]
      exact hj.comp (RingHom.finiteType_algebraMap.2 inferInstance)
    · obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := hW A p.1.1 p.1.2 p.2 hp
      refine ⟨CommAlgCat.ofHom h, Subtype.ext (Prod.ext h₁ (RingHom.ext h₂)), fun g hg =>
        CommAlgCat.hom_ext (hu g.hom ⟨congrArg (fun q => q.1.1) hg, fun c =>
          DFunLike.congr_fun (congrArg (fun q => q.1.2) hg) c⟩)⟩

end SatakeTheory.CoarseFunctor
