/-
The polynomial representations of a monoid of matrices form an abelian subcategory.
-/
import Canon.Lemmas.PolynomialRep.Basic
import Canon.RepresentationTheory.PolynomialRep.Monoidal
import Canon.TensorCat.Grothendieck
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The abelian category of polynomial representations

The property `FDRep.IsPolynomial ι` is stable under subobjects, quotients and finite products,
so Mathlib makes the full subcategory of polynomial representations abelian.

* `FDRep.IsPolynomial.finrank_eq_add`: the dimension is additive on short exact sequences of
  polynomial representations.
* `FDRep.IsPolynomial.finrankHom`: the dimension as a ring homomorphism on the Grothendieck
  ring of the polynomial representations.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject

universe u v

namespace FDRep

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- A monomorphism of representations is injective. -/
theorem hom_injective_of_mono {V W : FDRep k G} (f : V ⟶ W) [Mono f] :
    Function.Injective f.hom.hom.hom :=
  (ModuleCat.mono_iff_injective _).1
    ((Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)).map_mono f)

/-- An epimorphism of representations is surjective. -/
theorem hom_surjective_of_epi {V W : FDRep k G} (f : V ⟶ W) [Epi f] :
    Function.Surjective f.hom.hom.hom :=
  (ModuleCat.epi_iff_surjective _).1
    ((Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)).map_epi f)

/-- A morphism of representations commutes with the action of the monoid algebra. -/
theorem hom_asAlgebraHom_apply {V W : FDRep k G} (f : V ⟶ W) (r : MonoidAlgebra k G) (v : V) :
    f.hom.hom.hom (Representation.asAlgebraHom V.ρ r v) =
      Representation.asAlgebraHom W.ρ r (f.hom.hom.hom v) := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    exact PolynomialRep.fdRep_hom_apply_ρ f g v
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- The linear maps of a short exact sequence of representations are injective, surjective and
exact. -/
theorem shortExact_linear {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    Function.Injective S.f.hom.hom.hom ∧ Function.Surjective S.g.hom.hom.hom ∧
      LinearMap.ker S.g.hom.hom.hom = LinearMap.range S.f.hom.hom.hom := by
  have : PreservesFiniteLimits (Action.forget (FGModuleCat k) G ⋙
    forget₂ (FGModuleCat k) (ModuleCat k)) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (Action.forget (FGModuleCat k) G ⋙
    forget₂ (FGModuleCat k) (ModuleCat k)) := comp_preservesFiniteColimits _ _
  have h := hS.map_of_exact (Action.forget (FGModuleCat k) G ⋙
    forget₂ (FGModuleCat k) (ModuleCat k))
  exact ⟨h.moduleCat_injective_f, h.moduleCat_surjective_g,
    h.exact.moduleCat_range_eq_ker.symm⟩

/-- The dimension is additive on short exact sequences of representations. -/
theorem finrank_eq_add_of_shortExact {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    Module.finrank k S.X₂ = Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
  obtain ⟨hf, hg, hker⟩ := shortExact_linear hS
  rw [← (S.g.hom.hom.hom).finrank_range_add_finrank_ker, hker,
    LinearMap.finrank_range_of_inj hf, LinearMap.range_eq_top.2 hg, finrank_top, add_comm]

namespace IsPolynomial

variable [Infinite k] {n : Type} [Fintype n] [DecidableEq n] (ι : G →* Matrix n n k)

/-- Subobjects of polynomial representations are polynomial. -/
instance isClosedUnderSubobjects : (IsPolynomial ι).IsClosedUnderSubobjects where
  prop_of_mono {V W} f _ hW := fun v φ =>
    PolynomialRep.polyCoeff_of_injective (fun g => W.ρ g) (fun g => V.ρ g) f.hom.hom.hom
      (hom_injective_of_mono f) (fun g v => PolynomialRep.fdRep_hom_apply_ρ f g v) hW v φ

/-- Quotients of polynomial representations are polynomial. -/
instance isClosedUnderQuotients : (IsPolynomial ι).IsClosedUnderQuotients where
  prop_of_epi {V W} f _ hV := fun w φ =>
    PolynomialRep.polyCoeff_of_surjective (fun g => V.ρ g) (fun g => W.ρ g) f.hom.hom.hom
      (hom_surjective_of_epi f) (fun g v => PolynomialRep.fdRep_hom_apply_ρ f g v) hV w φ

/-- The zero representation is polynomial. -/
instance containsZero : (IsPolynomial ι).ContainsZero where
  exists_zero :=
    ⟨0, isZero_zero _, (IsPolynomial ι).prop_of_epi (0 : 𝟙_ (FDRep k G) ⟶ 0)
      (isPolynomial_unit ι)⟩

/-- The product of two polynomial representations is polynomial. -/
theorem biprod {V W : FDRep k G} (hV : IsPolynomial ι V) (hW : IsPolynomial ι W) :
    IsPolynomial ι (V ⊞ W) := by
  intro x φ
  obtain ⟨p, hp⟩ := PolynomialRep.polyFun_add
    (hV ((biprod.fst : V ⊞ W ⟶ V).hom.hom.hom x) (φ ∘ₗ (biprod.inl : V ⟶ V ⊞ W).hom.hom.hom))
    (hW ((biprod.snd : V ⊞ W ⟶ W).hom.hom.hom x) (φ ∘ₗ (biprod.inr : W ⟶ V ⊞ W).hom.hom.hom))
  refine ⟨p, fun g => ?_⟩
  have h : (V ⊞ W).ρ g x =
      (biprod.inl : V ⟶ V ⊞ W).hom.hom.hom ((biprod.fst : V ⊞ W ⟶ V).hom.hom.hom ((V ⊞ W).ρ g x)) +
      (biprod.inr : W ⟶ V ⊞ W).hom.hom.hom
        ((biprod.snd : V ⊞ W ⟶ W).hom.hom.hom ((V ⊞ W).ρ g x)) :=
    (congrArg (fun f : V ⊞ W ⟶ V ⊞ W => f.hom.hom.hom ((V ⊞ W).ρ g x))
      (biprod.total (X := V) (Y := W))).symm
  rw [h, map_add, ← hp, LinearMap.comp_apply, LinearMap.comp_apply]
  simp_rw [PolynomialRep.fdRep_hom_apply_ρ]

/-- Finite products of polynomial representations are polynomial. -/
instance isClosedUnderFiniteProducts : (IsPolynomial ι).IsClosedUnderFiniteProducts := by
  have h1 : (IsPolynomial ι).IsClosedUnderBinaryProducts :=
    ⟨fun X ⟨p⟩ => by
      have hpt : X ≅ p.diag.obj ⟨.left⟩ ⊞ p.diag.obj ⟨.right⟩ :=
        (p.isLimit.conePointUniqueUpToIso
          ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag).symm _).symm
            (BinaryBiproduct.isLimit _ _)))
      exact (IsPolynomial ι).prop_of_iso hpt.symm
        (biprod ι (p.prop_diag_obj _) (p.prop_diag_obj _))⟩
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The dimension is additive on short exact sequences of polynomial representations. -/
theorem finrank_eq_add {S : ShortComplex (IsPolynomial ι).FullSubcategory} (hS : S.ShortExact) :
    Module.finrank k S.X₂.obj =
      Module.finrank k S.X₁.obj + Module.finrank k S.X₃.obj :=
  finrank_eq_add_of_shortExact (by
    have : (IsPolynomial ι).ι.PreservesHomology :=
      { preservesKernels := fun {X Y} f => (IsPolynomial ι).preservesKernels_ι f
        preservesCokernels := fun {X Y} f => (IsPolynomial ι).preservesCokernels_ι f }
    have := (IsPolynomial ι).preservesMonomorphisms_ι_of_isNormalEpiCategory
    have := (IsPolynomial ι).preservesEpimorphisms_ι_of_isNormalMonoCategory
    have := hS.mono_f
    have := hS.epi_g
    exact hS.map (IsPolynomial ι).ι)

/-- The dimension as a multiplicative function of the isomorphism class of a polynomial
representation. -/
noncomputable def finrankSkeleton : Skeleton (IsPolynomial ι).FullSubcategory →* ℤ where
  toFun := Quotient.lift (fun V => (Module.finrank k V.obj : ℤ)) fun V W ⟨e⟩ =>
    congrArg Nat.cast
      (isoToLinearEquiv ((IsPolynomial ι).ι.mapIso e)).finrank_eq
  map_one' := by
    change ((Module.finrank k k : ℕ) : ℤ) = 1
    rw [Module.finrank_self, Nat.cast_one]
  map_mul' X Y := by
    obtain ⟨V, rfl⟩ : ∃ V, toSkeleton V = X := ⟨X.out, Quotient.out_eq X⟩
    obtain ⟨W, rfl⟩ : ∃ W, toSkeleton W = Y := ⟨Y.out, Quotient.out_eq Y⟩
    rw [← Skeleton.toSkeleton_tensorObj]
    change ((Module.finrank k (TensorProduct k V.obj W.obj) : ℕ) : ℤ) = _
    rw [Module.finrank_tensorProduct, Nat.cast_mul]
    rfl

/-- The dimension as a ring homomorphism on the Grothendieck ring of the polynomial
representations. -/
noncomputable def finrankHom :
    TensorCat.GrothendieckRing (IsPolynomial ι).FullSubcategory →+* ℤ :=
  RingQuot.lift ⟨(MonoidAlgebra.lift ℤ ℤ (Skeleton (IsPolynomial ι).FullSubcategory)
    (finrankSkeleton ι)).toRingHom, fun a b h => by
      obtain ⟨S, hS, rfl, rfl⟩ := h
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MonoidAlgebra.lift_of]
      change ((Module.finrank k S.X₂.obj : ℕ) : ℤ) = _
      rw [finrank_eq_add ι hS, Nat.cast_add]
      rfl⟩

/-- The value of the dimension homomorphism at the class of a representation. -/
theorem finrankHom_mk (V : (IsPolynomial ι).FullSubcategory) :
    finrankHom ι (TensorCat.GrothendieckRing.mk V) = Module.finrank k V.obj :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (MonoidAlgebra.lift_of _ _)

end IsPolynomial

end FDRep
