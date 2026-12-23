import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Sections

/-!
# Quasi-finite lifts to smooth covers

A point over a domain of finite type with finite rational fibres that lifts along a map of prestacks
over an algebra of finite type which meets the generic point, lifts over a domain of the same
dimension, with finite rational fibres.

## Main results

* `SatakeTheory.exists_finiteFibres_of_hom`: the algebras.
* `SatakeTheory.exists_quasiFinite_lift`: the points.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- **An algebra of finite type over a domain that meets the generic point** maps to a domain of the
dimension of the first with finitely many rational points over each one. -/
theorem exists_finiteFibres_of_hom {B S : CommAlgCat.{u} k} [IsDomain B] [Algebra.FiniteType k B]
    (f : B ⟶ S) (hf : f.hom.toRingHom.FiniteType) {q : PrimeSpectrum S}
    (hq : (PrimeSpectrum.comap f.hom.toRingHom q).asIdeal = ⊥) :
    ∃ (B' : CommAlgCat.{u} k) (g : S ⟶ B'), IsDomain B' ∧ Algebra.FiniteType k B' ∧
      Function.Injective (f ≫ g).hom ∧ ringKrullDim B' = ringKrullDim B ∧
      ∀ z : B ⟶ CommAlgCat.of k k, {z' : B' ⟶ CommAlgCat.of k k | (f ≫ g) ≫ z' = z}.Finite := by
  classical
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k B S := .of_algebraMap_eq fun r => (f.hom.commutes r).symm
  have : Algebra.FiniteType B S := hf
  let K := FractionRing (B : Type u)
  have : Nontrivial (K ⊗[B] S) := by
    have hinj : Function.Injective (algebraMap B q.asIdeal.ResidueField) := by
      rw [IsScalarTower.algebraMap_eq B S, injective_iff_map_eq_zero]
      intro b hb
      have : b ∈ (PrimeSpectrum.comap f.hom.toRingHom q).asIdeal :=
        (Ideal.ker_algebraMap_residueField q.asIdeal).le hb
      rwa [hq] at this
    exact (Algebra.TensorProduct.lift (IsFractionRing.liftAlgHom (K := K)
      (g := Algebra.ofId B q.asIdeal.ResidueField) hinj)
      (IsScalarTower.toAlgHom B S q.asIdeal.ResidueField)
      fun _ _ => .all _ _).toRingHom.domain_nontrivial
  obtain ⟨m, _⟩ := Ideal.exists_maximal (K ⊗[B] S)
  let L := (K ⊗[B] S) ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  have : IsScalarTower k B L := inferInstance
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
    rw [IsScalarTower.algebraMap_eq B K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective B K)
  have : Algebra.IsAlgebraic B K := IsLocalization.isAlgebraic K (nonZeroDivisors (B : Type u))
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : Algebra.IsAlgebraic B L := Algebra.IsAlgebraic.trans B K L
  let p : S →ₐ[B] L := (Ideal.Quotient.mkₐ B m).comp Algebra.TensorProduct.includeRight
  obtain ⟨g, hg⟩ : (⊤ : Subalgebra B S).FG := Algebra.FiniteType.out
  obtain ⟨S', hsub, hS, hdim, hfib⟩ :=
    LanglandsTheory.LoopFamilies.exists_finiteFibres_adjoin (k := k) (B := B) (g.image p)
  have hp : ∀ a, p a ∈ S' := fun a => by
    have : (⊤ : Subalgebra B S) ≤ S'.comap p := by
      rw [← hg, Algebra.adjoin_le_iff]
      exact fun x hx => hsub (Finset.mem_image_of_mem _ hx)
    exact this Algebra.mem_top
  have hfp : f ≫ CommAlgCat.ofHom ((p.codRestrict S' hp).restrictScalars k) =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k B S') :=
    CommAlgCat.hom_ext (AlgHom.ext fun b => Subtype.ext (p.commutes b))
  refine ⟨CommAlgCat.of k S', CommAlgCat.ofHom ((p.codRestrict S' hp).restrictScalars k),
    inferInstanceAs (IsDomain S'), hS, ?_, hdim, fun z => ?_⟩
  · rw [hfp]
    exact fun a b h => FaithfulSMul.algebraMap_injective B L (congrArg Subtype.val h)
  · rw [hfp]
    exact ((hfib z.hom).image CommAlgCat.ofHom).subset fun z' hz' =>
      ⟨z'.hom, congrArg CommAlgCat.Hom.hom hz', rfl⟩

variable {P' P : ClassicalPrestack k}

/-- Extensions with finite rational fibres keep finite rational fibres. -/
theorem hasFiniteRationalFibres_of_hom {a a' : P.obj} (m : a ⟶ a')
    (hm : ∀ z : P.p.obj a ⟶ CommAlgCat.of k k,
      {z' : P.p.obj a' ⟶ CommAlgCat.of k k | P.p.map m ≫ z' = z}.Finite)
    (ha : HasFiniteRationalFibres P a) : HasFiniteRationalFibres P a' := by
  rintro b ⟨e⟩
  have := ha b ⟨e⟩
  refine Set.finite_univ_iff.1 (Set.Finite.of_finite_fibers
    (fun f : {f : P.p.obj a' ⟶ P.p.obj b // ∃ φ : a' ⟶ b, P.p.map φ = f} =>
      (⟨P.p.map m ≫ f.1, let ⟨φ, hφ⟩ := f.2; ⟨m ≫ φ, by rw [P.p.map_comp, hφ]⟩⟩ :
        {f : P.p.obj a ⟶ P.p.obj b // ∃ φ : a ⟶ b, P.p.map φ = f}))
    (Set.toFinite _) fun f₀ _ => ?_)
  refine (((hm (f₀.1 ≫ e.hom)).preimage (f := fun f => f.1 ≫ e.hom) ?_)).subset ?_
  · exact fun f _ f' _ h => Subtype.ext ((cancel_mono e.hom).1 h)
  · rintro f ⟨-, rfl⟩
    exact (Category.assoc _ _ _).symm

variable (Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- Points whose images have finite rational fibres have them. -/
theorem hasFiniteRationalFibres_of_obj {a : P'.obj} (h : HasFiniteRationalFibres P (Φ.obj a)) :
    HasFiniteRationalFibres P' a := fun b ⟨e⟩ => by
  have := h (Φ.obj b) ⟨eqToIso (Φ.w_obj b) ≪≫ e⟩
  refine Finite.of_injective (β := {f : P.p.obj (Φ.obj a) ⟶ P.p.obj (Φ.obj b) //
    ∃ φ : Φ.obj a ⟶ Φ.obj b, P.p.map φ = f}) (fun f => ⟨eqToHom (Φ.w_obj a) ≫ f.1 ≫
      eqToHom (Φ.w_obj b).symm, let ⟨φ, hφ⟩ := f.2; ⟨Φ.map φ, ?_⟩⟩) fun f f' hf => Subtype.ext ?_
  · rw [← hφ]
    exact CategoryTheory.Functor.congr_hom Φ.w φ
  · have := congrArg (fun f => f.1) hf
    rwa [cancel_epi, cancel_mono] at this

/-- **Quasi-finite lifts**: a point over a domain of finite type that lifts over an algebra of
finite type which meets the generic point. -/
theorem exists_quasiFinite_lift {a : P.obj} (hdom : IsDomain (P.p.obj a))
    (hft : Algebra.FiniteType k (P.p.obj a)) (hfin : HasFiniteRationalFibres P a) {b : P'.obj}
    (m : a ⟶ Φ.obj b) (hm : (P.p.map m).hom.toRingHom.FiniteType)
    {q : PrimeSpectrum (P.p.obj (Φ.obj b))}
    (hq : (PrimeSpectrum.comap (P.p.map m).hom.toRingHom q).asIdeal = ⊥) :
    ∃ (a' : P'.obj) (m' : a ⟶ Φ.obj a'), IsDomain (P'.p.obj a') ∧
      Algebra.FiniteType k (P'.p.obj a') ∧ HasFiniteRationalFibres P' a' ∧
      ringKrullDim (P'.p.obj a') = ringKrullDim (P.p.obj a) ∧
      Function.Injective (P.p.map m').hom := by
  obtain ⟨B, g, hB, hB', hinj, hdim, hfib⟩ := exists_finiteFibres_of_hom (P.p.map m) hm hq
  obtain ⟨a', n, hn⟩ := P'.exists_lift b (eqToHom (Φ.w_obj b).symm ≫ g)
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ P'.p _ _ _ _ _ n hn
  have hm' : P.p.map (m ≫ Φ.map n) = (P.p.map m ≫ g) ≫ eqToHom (Φ.w_obj a').symm := by
    rw [P.p.map_comp, show P.p.map (Φ.map n) = _ from CategoryTheory.Functor.congr_hom Φ.w n,
      @IsHomLift.fac' _ _ _ _ P'.p _ _ _ _ _ n hn]
    simp
  refine ⟨a', m ≫ Φ.map n, hB, hB', hasFiniteRationalFibres_of_obj Φ
    (hasFiniteRationalFibres_of_hom (m ≫ Φ.map n) (fun z => ?_) hfin), hdim, ?_⟩
  · rw [hm']
    refine ((hfib z).preimage (f := fun z' => eqToHom (Φ.w_obj a').symm ≫ z') ?_).subset ?_
    · exact fun z' _ z'' _ h => (cancel_epi _).1 h
    · exact fun z' hz' => (Category.assoc _ _ _).symm.trans hz'
  · rw [hm']
    exact (ConcreteCategory.bijective_of_isIso (eqToHom (Φ.w_obj a').symm)).1.comp hinj

end SatakeTheory
