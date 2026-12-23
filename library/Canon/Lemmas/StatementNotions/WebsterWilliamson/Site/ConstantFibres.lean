import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Puncture
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Locally constant functions on fibre bundles

Let a morphism of charts have a section on the spectra, and let the fibres be irreducible. Then the
locally constant functions on the source come from the target. So a sheaf of locally constant
functions on a quotient stack is the direct image of its inverse image to a line bundle without its
zero section.

## Main results

* `WebsterWilliamson.QuotientStack.bijective_map_locallyConstantSheaf`
* `WebsterWilliamson.QuotientStack.isIso_unit_locallyConstantSheaf`
* `WebsterWilliamson.QuotientStack.Character.isIso_unit_locallyConstantSheaf`
-/

open CategoryTheory LaurentPolynomial

noncomputable section

namespace WebsterWilliamson

/-- The Laurent polynomials with coefficients in a prime ideal form a prime ideal. -/
theorem isPrime_map_laurent {A : Type*} [CommRing A] (P : Ideal A) [hP : P.IsPrime] :
    (P.map (C : A →+* A[T;T⁻¹])).IsPrime := by
  have h := IsLocalization.isPrime_of_isPrime_disjoint (.powers (Polynomial.X : Polynomial A))
    A[T;T⁻¹] (P.map Polynomial.C) inferInstance (Set.disjoint_left.2 ?_)
  · rw [Ideal.map_map] at h
    convert! h
    ext a : 1
    simp
  · rintro _ ⟨n, rfl⟩ h
    have := Ideal.mem_map_C_iff.1 h n
    rw [Polynomial.coeff_X_pow_self] at this
    exact hP.ne_top (P.eq_top_iff_one.2 this)

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
  (Z : Set (SemiInvariant T))

/-- If a morphism of charts has a section on the spectra and irreducible fibres, then the locally
constant functions come from the target. -/
theorem bijective_map_locallyConstantSheaf {p q : Chart T F} {f : p ⟶ q} (hl : p.level = q.level)
    {ρ : p.ring →+* q.ring} (hρ : ρ.comp f.algHom.toRingHom = .id _)
    (hf : ∀ P : Ideal q.ring, P.IsPrime → (P.map f.algHom.toRingHom).IsPrime) :
    Function.Bijective ((locallyConstantSheaf F M θ Z).obj.map f.op) := by
  let i := f.algHom.toRingHom
  have hi (P : PrimeSpectrum q.ring) : (P.comap ρ).comap i = P := by
    rw [← PrimeSpectrum.comap_comp_apply, hρ, PrimeSpectrum.comap_id]
  let j : C(q.locus Z, p.locus Z) :=
    ⟨fun P ↦ ⟨P.1.comap ρ, (Chart.comap_mem_locus Z).1 ((hi P.1).symm ▸ P.2)⟩,
      ((PrimeSpectrum.continuous_comap _).comp continuous_subtype_val).subtype_mk _⟩
  have hj (P : q.locus Z) : Chart.locusMap Z f (j P) = P := Subtype.ext (hi P.1)
  have h₁ : IsIso (homOfLE f.level_le) := ⟨homOfLE hl.ge, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  have h₂ : IsIso (M.map (homOfLE f.level_le).op) := inferInstance
  have h₃ : IsIso (θ ^ f.power).hom := Iso.isIso_hom _
  have h₄ : IsIso ((θ ^ f.power).hom.app (.op p.level)) := inferInstance
  have : IsIso (valueMap M θ f) := IsIso.comp_isIso
  refine ⟨fun (s s' : LocallyConstant (q.locus Z) (M.obj (.op q.level))) h ↦
    LocallyConstant.ext fun P ↦ (ConcreteCategory.bijective_of_isIso (valueMap M θ f)).1 ?_,
    fun (t : LocallyConstant (p.locus Z) (M.obj (.op p.level))) ↦
      ⟨(t.comap j).map (inv (valueMap M θ f)), LocallyConstant.ext fun P ↦ ?_⟩⟩
  · have h' := DFunLike.congr_fun (F := LocallyConstant (p.locus Z) (M.obj (.op p.level))) h (j P)
    have e : valueMap M θ f (s (Chart.locusMap Z f (j P))) =
      valueMap M θ f (s' (Chart.locusMap Z f (j P))) := h'
    rwa [hj] at e
  · refine (ConcreteCategory.congr_hom (IsIso.inv_hom_id (valueMap M θ f)) _).trans ?_
    let P₀ : PrimeSpectrum q.ring := P.1.comap i
    let Q : PrimeSpectrum p.ring := ⟨_, hf P₀.asIdeal P₀.2⟩
    have hQ : Q ∈ p.locus Z := fun c hc ↦ by
      have h : c.value q.point ∈ P₀.asIdeal := (Chart.comap_mem_locus (f := f) Z).2 P.2 c hc
      exact (Q.asIdeal.mem_iff_of_associated (Chart.associated_value c f)).1
        (Ideal.mem_map_of_mem i h)
    have key (P' : p.locus Z) (h : P'.1.comap i = P₀) : t ⟨Q, hQ⟩ = t P' := by
      refine Specializes.mem_open (s := t ⁻¹' {t P'}) ((subtype_specializes_iff _ _).2 <|
        (PrimeSpectrum.le_iff_specializes _ _).1 ?_) (t.isLocallyConstant _) rfl
      exact Ideal.map_le_iff_le_comap.2 (congrArg PrimeSpectrum.asIdeal h).ge
    exact (key _ (hi _)).symm.trans (key P rfl)

variable {S : QuotientStack k} {φ : Map S T} {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F}

/-- The locally constant functions on the target are the direct image of those on the source, if
this holds for the fibre products with charts. -/
theorem isIso_unit_locallyConstantSheaf (adj : chartMap hφ ⊣ v)
    (h : ∀ q, Function.Bijective ((locallyConstantSheaf F M θ Z).obj.map (adj.counit.app q).op)) :
    IsIso ((adjointSectionsAdjunction R adj).unit.app (locallyConstantSheaf F M θ Z)) := by
  have : IsIso ((sheafToPresheaf _ _).map
      ((adjointSectionsAdjunction R adj).unit.app (locallyConstantSheaf F M θ Z))) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun q ↦ (ConcreteCategory.isIso_iff_bijective _).2 (h q.unop)
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

namespace Character

variable (χ : Character T)

theorem counit_adjunction (q : Chart T F) : χ.adjunction.counit.app q = χ.chartProjection q :=
  (congrArg (· ≫ χ.chartProjection q) ((chartMap χ.isSmooth_projection).map_id _)).trans
    (Category.id_comp _)

/-- The locally constant functions are the direct image of those on a line bundle without its zero
section. -/
theorem isIso_unit_locallyConstantSheaf :
    IsIso ((adjointSectionsAdjunction R χ.adjunction).unit.app (locallyConstantSheaf F M θ Z)) := by
  refine QuotientStack.isIso_unit_locallyConstantSheaf M θ Z χ.adjunction fun q ↦ ?_
  rw [counit_adjunction]
  refine bijective_map_locallyConstantSheaf M θ Z (f := χ.chartProjection q) rfl
    (ρ := (χ.lift (.id k _) 1).toRingHom) (RingHom.ext fun a ↦ laurentLift_C _ _ a) fun P hP ↦ ?_
  exact isPrime_map_laurent P

end Character

end QuotientStack

end WebsterWilliamson
