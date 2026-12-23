import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedPullback
import Canon.Lemmas.LanglandsStatement.RankOne.GmOperators
import Canon.Lemmas.MainEquivalence.Coefficients.TrivialConnection
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.Scaling.LaurentDerivatives
import Canon.Lemmas.MainEquivalence.Scaling.LaurentInverseImage

/-!
# Coefficients of complexes with rotation

Let `K` be a complex of modules over the operators of an algebra `R` with `n` coordinates. A map
from `R` to its Laurent polynomials that makes `K` constant is called a rotation of `K`. If it
multiplies a function `ψ` by the variable, and the dimensions of the cohomology of `K` are small,
then the direct image to a point of the twist of `K` by the exponential of `ψ` vanishes in low
degrees. Without the rotation the bound is weaker by one.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.eq_zero_of_dimension_laurent`: the vanishing over Laurent
  polynomials.
* `SatakeTheory.CoarseFunctor.Joint.isZero_homology_directImage`: the vanishing.
-/

noncomputable section

universe w u

open CategoryTheory DerivedGeometry Limits LaurentPolynomial
open DerivedCategory (homologyFunctor singleFunctor)
open DerivedGeometry.SmoothCrystals (inverseImage twist twistInverseImage)

/-- The cohomology of a complex of modules in one degree vanishes if there are no maps to it from
the free module. -/
theorem DerivedCategory.isZero_homologyFunctor {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {X : DerivedCategory (ModuleCat.{u} R)} {i : ℤ}
    (h : ∀ f : (singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ X⟦i⟧, f = 0) :
    IsZero ((homologyFunctor (ModuleCat.{u} R) i).obj X) := by
  refine IsZero.of_iso (ModuleCat.isZero_of_iff_subsingleton.2 (subsingleton_of_forall_eq 0
    fun c => ?_)) (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso i 0 i (add_zero i)).app X).symm
  obtain ⟨g, hg, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := X⟦i⟧)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ c))
  rw [h g, Functor.map_zero, comp_zero] at hg
  exact ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) (1 : R)).trans (one_smul R c)).symm

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n))

/-- The nonzero polynomials in some coordinates. -/
def coordinateFunctions (T : Finset (Fin n)) : Submonoid R where
  carrier := {s | ∃ p : MvPolynomial (Fin n) k,
    p ≠ 0 ∧ p.vars ⊆ T ∧ MvPolynomial.aeval c.coord p = s}
  one_mem' := ⟨1, one_ne_zero, by simp, map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨p, hp, hpT, rfl⟩ ⟨q, hq, hqT, rfl⟩
    classical
    exact ⟨p * q, mul_ne_zero hp hq, (MvPolynomial.vars_mul p q).trans
      (Finset.union_subset hpT hqT), map_mul _ p q⟩

/-- The cohomology of a twisted smooth inverse image. -/
theorem nonempty_homology_exponentialTwist_iso {B : Type u} [CommRing B]
    [Algebra k B] [Algebra R B] [IsScalarTower k R B] [Algebra.Smooth R B] {g : R →ₐ[k] B}
    (hg : ∀ r, algebraMap R B r = g r) (ψ : B)
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (i : ℤ) :
    Nonempty ((homologyFunctor _ i).obj ((exponentialTwist ψ).obj ((derivedPullback g).obj K)) ≅
        (twist (k := k) ψ).obj ((inverseImage k R B).obj ((homologyFunctor _ i).obj K))) := by
  obtain rfl : g.toRingHom.toAlgebra = ‹Algebra R B› := Algebra.algebra_ext _ _ fun s => (hg s).symm
  let := g.toRingHom.toAlgebra
  have : Module.Flat R B := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := R) (S := B)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback g)
  exact ⟨((twist (k := k) ψ).mapDerivedHomologyIso i).app _ ≪≫
    (twist ψ).mapIso ((homologyFunctor _ i).mapIso (d.app K) ≪≫
      ((inverseImage k R B).mapDerivedHomologyIso i).app K)⟩

attribute [local instance] SmoothCrystals.functionsModule

/-- **The vanishing for the twist by `T ψ`** of a complex of modules that does not depend on `T`. -/
theorem eq_zero_of_dimension_laurent {g : R →ₐ[k] R[T;T⁻¹]}
    (hg : ∀ r, algebraMap R R[T;T⁻¹] r = g r) {ψ : R} {e : ℤ}
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (h₁ : ∀ (i : ℤ) (T : Finset (Fin n)), i < e + T.card →
      ∀ v : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) i).obj K,
        ∃ s ∈ coordinateFunctions c T, s • v = 0)
    (h₂ : ∀ (i : ℤ) (T : Finset (Fin n)), i ≤ e + T.card →
      ∀ v : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) i).obj K,
        ψ • v = 0 → ∃ s ∈ coordinateFunctions c T, s • v = 0) {i : ℤ} (hi : i ≤ e + n)
    (φ : (singleFunctor _ 0).obj (ModuleCat.of (differentialOperators k R[T;T⁻¹]) R[T;T⁻¹]) ⟶
      ((exponentialTwist (T 1 * algebraMap R R[T;T⁻¹] ψ)).obj ((derivedPullback g).obj K))⟦i⟧) :
    φ = 0 := by
  obtain ⟨c', hc, hc'⟩ := c.exists_laurentCoordinates
  have := CoordinateSystem.smooth_laurentPolynomial R
  let f := MvPolynomial.aeval (R := k) fun j : Fin n => c'.coord j.castSucc
  have hf (p : MvPolynomial (Fin n) k) :
      f p = algebraMap R R[T;T⁻¹] (MvPolynomial.aeval c.coord p) := by
    refine Eq.trans ?_ (MvPolynomial.aeval_algebraMap_apply _ c.coord p)
    exact congrArg (fun x => MvPolynomial.aeval x p) (funext hc)
  have hP (i : ℤ) (r : R) : c'.deriv (Fin.last n) (.single i r : R[T;T⁻¹]) =
      .single (i - 1) (i • r) := c.deriv_single hc hc' i r
  let x : MvPolynomial (Fin n) k →+* differentialOperators k R[T;T⁻¹] :=
    c'.differentialFrame.coeff.comp f.toRingHom
  have hx (p : MvPolynomial (Fin n) k) : expTwist (T 1 * algebraMap R R[T;T⁻¹] ψ) (x p) =
      mulOperator (algebraMap R R[T;T⁻¹] (MvPolynomial.aeval c.coord p)) :=
    (expTwist_mulOperator _ _).trans (congrArg _ (hf p))
  have hD : expTwist (T 1 * algebraMap R R[T;T⁻¹] ψ) (c'.derivOperator (Fin.last n)) =
      c'.derivOperator (Fin.last n) + mulOperator (algebraMap R R[T;T⁻¹] ψ) := by
    refine (expTwist_derivation _ (D := c'.deriv (Fin.last n)) fun _ => rfl).trans ?_
    have h : (T 1 * algebraMap R R[T;T⁻¹] ψ : R[T;T⁻¹]) = .single 1 ψ :=
      (AddMonoidAlgebra.single_mul_single 1 0 1 ψ).trans (by rw [add_zero, one_mul])
    exact congrArg (fun r => _ + mulOperator r) ((congrArg _ h).trans ((hP 1 ψ).trans
      (by rw [sub_self, one_smul]; rfl)))
  refine c'.differentialFrame.eq_zero_of_dimension (x := x) (l := Fin.castSucc) (s := Fin.last n)
    (ν := (1 : R[T;T⁻¹])) (e := e) (Fin.castSucc_injective n) (fun i => ?_)
    (fun j => (Fin.castSucc_lt_last j).ne) (fun j p => ?_) (fun p => ?_)
    ⟨fun r r' h => ?_, fun r => ⟨r, mul_one r⟩⟩ (fun i => (c'.deriv i).map_one_eq_zero)
    (fun i S hi v => ?_) (fun i S hi v hv => ?_) (by simpa using hi) φ
  · induction i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast i => exact Or.inr ⟨i, rfl⟩
  · refine (c'.differentialFrame.op_coeff _ _).trans ?_
    exact congrArg (fun r => _ + c'.differentialFrame.coeff r)
      (c'.deriv_aeval (Fin.castSucc_injective n) j p)
  · refine (c'.differentialFrame.op_coeff _ _).trans ?_
    have h : c'.deriv (Fin.last n) (f p) = 0 := by
      rw [hf]
      exact (hP 0 _).trans (by simp)
    exact (congrArg (fun r => _ + c'.differentialFrame.coeff r) h).trans
      ((congrArg (_ + ·) (map_zero _)).trans (add_zero _))
  · exact (mul_one r).symm.trans (h.trans (mul_one r'))
  · obtain ⟨a⟩ := nonempty_homology_exponentialTwist_iso hg (T 1 * algebraMap R R[T;T⁻¹] ψ) K i
    obtain ⟨y, hy⟩ := SmoothCrystals.exists_forall_smul_eq_zero_iff a v
    obtain ⟨_, ⟨p, hp, hpS, rfl⟩, h⟩ := SmoothCrystals.exists_smul_eq_zero_of_coefficients
      (S := coordinateFunctions c S) y fun m => h₁ i S hi _
    exact ⟨_, ⟨p, hp, hpS, rfl⟩, (hy _).2 ((congrArg (· • y) (hx p)).trans h)⟩
  · obtain ⟨a⟩ := nonempty_homology_exponentialTwist_iso hg (T 1 * algebraMap R R[T;T⁻¹] ψ) K i
    obtain ⟨y, hy⟩ := SmoothCrystals.exists_forall_smul_eq_zero_iff a v
    obtain ⟨_, ⟨p, hp, hpS, rfl⟩, h⟩ := SmoothCrystals.exists_smul_eq_zero_of_horizontal
      (S := coordinateFunctions c S) (P := c'.derivOperator (Fin.last n)) hP (ψ := ψ) (h₂ i S hi)
      ((congrArg (· • y) hD).symm.trans ((hy _).1 hv))
    exact ⟨_, ⟨p, hp, hpS, rfl⟩, (hy _).2 ((congrArg (· • y) (hx p)).trans h)⟩

/-- **The vanishing for complexes with rotation**: a map `α` from `R` to Laurent polynomials that
multiplies `ψ` by the variable makes a complex constant. -/
theorem isZero_homology_directImage {α : R →ₐ[k] R[T;T⁻¹]} {ev : R[T;T⁻¹] →ₐ[k] R}
    (hev : ev.comp α = AlgHom.id k R) {ψ : R} (hψ : α ψ = T 1 * algebraMap R R[T;T⁻¹] ψ) {e : ℤ}
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (a : (derivedPullback α).obj K ≅
      (derivedPullback (IsScalarTower.toAlgHom k R R[T;T⁻¹])).obj K)
    (h₁ : ∀ (i : ℤ) (T : Finset (Fin n)), i < e + T.card →
      ∀ v : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) i).obj K,
        ∃ s ∈ coordinateFunctions c T, s • v = 0)
    (h₂ : ∀ (i : ℤ) (T : Finset (Fin n)), i ≤ e + T.card →
      ∀ v : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) i).obj K,
        ψ • v = 0 → ∃ s ∈ coordinateFunctions c T, s • v = 0) {i : ℤ} (hi : i ≤ e + n) :
    IsZero ((homologyFunctor _ i).obj
      ((directImage (Algebra.ofId k R)).obj ((exponentialTwist ψ).obj K))) := by
  have := CoordinateSystem.smooth_laurentPolynomial R
  have : Algebra.Smooth k R[T;T⁻¹] := .comp k R R[T;T⁻¹]
  have : (derivedPullback α ⋙ derivedPullback ev).Faithful := by
    obtain ⟨b⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k R)).nonempty_id_iso
    rw [← hev] at b
    exact .of_iso (derivedPullbackComp α ev ≪≫ b).symm
  have : (derivedPullback α).Faithful := .of_comp _ (derivedPullback ev)
  obtain ⟨t⟩ := nonempty_exponentialTwist_comp_derivedPullback α ψ
  rw [hψ] at t
  let X := (exponentialTwist ψ).obj K
  let d : (derivedPullback α).obj (X⟦i⟧) ≅ ((exponentialTwist (T 1 * algebraMap R R[T;T⁻¹] ψ)).obj
      ((derivedPullback (IsScalarTower.toAlgHom k R R[T;T⁻¹])).obj K))⟦i⟧ :=
    ((derivedPullback α).commShiftIso i).app X ≪≫
      (shiftFunctor _ i).mapIso (t.app K ≪≫ (exponentialTwist _).mapIso a)
  obtain ⟨b⟩ : Nonempty ((derivedPullback α).obj ((derivedPullback (Algebra.ofId k R)).obj
      (DerivedCategory.freeObject (differentialOperators k k))) ≅
        (singleFunctor _ 0).obj (ModuleCat.of (differentialOperators k R[T;T⁻¹]) R[T;T⁻¹])) := by
    obtain ⟨b⟩ := nonempty_derivedPullback_freeObject_iso k k R[T;T⁻¹]
    obtain ⟨b'⟩ := nonempty_transfer_iso_functions k R[T;T⁻¹]
    rw [Subsingleton.elim (IsScalarTower.toAlgHom k k R[T;T⁻¹]) (α.comp (Algebra.ofId k R))] at b
    exact ⟨(derivedPullbackComp (Algebra.ofId k R) α).app _ ≪≫ b ≪≫ (singleFunctor _ 0).mapIso b'⟩
  have key (g : (derivedPullback (Algebra.ofId k R)).obj
      (DerivedCategory.freeObject (differentialOperators k k)) ⟶ X⟦i⟧) : g = 0 := by
    have h := eq_zero_of_dimension_laurent c (fun _ => rfl) h₁ h₂ hi
      (b.inv ≫ (derivedPullback α).map g ≫ d.hom)
    refine (derivedPullback α).map_injective ((cancel_epi b.inv).1 ((cancel_mono d.hom).1 ?_))
    rw [Category.assoc, h, Functor.map_zero, comp_zero, zero_comp]
  refine DerivedCategory.isZero_homologyFunctor fun f => ?_
  let adj := directImageAdjunction (Algebra.ofId k R)
  let s := ((directImage (Algebra.ofId k R)).commShiftIso i).app X
  refine (cancel_mono s.inv).1 ((adj.homEquiv _ _).symm.injective ?_)
  exact (key _).trans (key _).symm

end SatakeTheory.CoarseFunctor.Joint

end
