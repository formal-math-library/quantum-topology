/-
Existence of Serre traces on the projective cover of the unit and on retracts.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique
import Canon.Lemmas.TensorCat.RadfordFourth.SerreTrace
import Canon.Lemmas.TensorCat.RadfordFourth.UnitSimple
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Existence of Serre traces

* `TensorCat.isSerreTrace_of_essential`: if `p : P ⟶ S` is an essential epimorphism from a
  projective object and `ι : S ⟶ I` an essential monomorphism into an injective object, every
  functional on `P ⟶ I` that is `1` at `p ≫ ι` is a Serre trace.
* `TensorCat.IsSerreTrace.exists_of_retract`: Serre traces pass to retracts.
* `TensorCat.exists_injectiveHull_unit`: the left dual of the projective cover of a simple unit
  is injective, with the unit as essential subobject.
* `TensorCat.exists_isSerreTrace_cover`: so the projective cover of the unit has a Serre trace,
  whose object has the unit as essential subobject.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

section Abelian

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- An essential epimorphism from a projective object and an essential monomorphism of the same
object into an injective one make every functional with value `1` on their composite a Serre
trace. -/
theorem isSerreTrace_of_essential {P S I : C} [Projective P] [Injective I] {p : P ⟶ S}
    {ι : S ⟶ I} (hp : ∀ {M : C} (m : M ⟶ P), m ≫ p ≠ 0 → Epi m)
    (hι : ∀ {M : C} (g : I ⟶ M), ι ≫ g ≠ 0 → Mono g) {t : (P ⟶ I) →ₗ[k] k}
    (ht : t (p ≫ ι) = 1) (hfin : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)) :
    IsSerreTrace t := by
  intro Y
  let Φ : (Y ⟶ I) →ₗ[k] Module.Dual k (P ⟶ Y) :=
    { toFun := fun g => t ∘ₗ Linear.rightComp k P g
      map_add' := fun a b => LinearMap.ext fun x => by simp
      map_smul' := fun c a => LinearMap.ext fun x => by simp }
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun g hg => by
    by_contra hg0
    have hc : ι ≫ cokernel.π g = 0 := by
      by_contra h
      have := hι (cokernel.π g) h
      exact hg0 (by rw [← cancel_mono (cokernel.π g), cokernel.condition, zero_comp])
    let u : S ⟶ Abelian.image g := kernel.lift _ ι hc
    obtain ⟨a, ha⟩ : ∃ a : P ⟶ Y, a ≫ Abelian.factorThruImage g = p ≫ u :=
      ⟨Projective.factorThru (p ≫ u) (Abelian.factorThruImage g), Projective.factorThru_comp _ _⟩
    have hag : a ≫ g = p ≫ ι := by
      calc a ≫ g = a ≫ Abelian.factorThruImage g ≫ Abelian.image.ι g := by
            rw [Abelian.image.fac]
        _ = p ≫ ι := by rw [reassoc_of% ha, kernel.lift_ι]
    have h1 : t (a ≫ g) = 0 := LinearMap.congr_fun hg a
    rw [hag, ht] at h1
    exact one_ne_zero h1
  have hΦ' : Function.Injective Φ.flip := (injective_iff_map_eq_zero _).2 fun a ha => by
    by_contra ha0
    have hk : kernel.ι a ≫ p = 0 := by
      by_contra h
      have := hp (kernel.ι a) h
      exact ha0 (by rw [← cancel_epi (kernel.ι a), kernel.condition, comp_zero])
    let q : Abelian.coimage a ⟶ S := cokernel.desc _ p hk
    obtain ⟨g, hg⟩ : ∃ g : Y ⟶ I, Abelian.factorThruCoimage a ≫ g = q ≫ ι :=
      ⟨Injective.factorThru (q ≫ ι) (Abelian.factorThruCoimage a), Injective.comp_factorThru _ _⟩
    have hag : a ≫ g = p ≫ ι := by
      calc a ≫ g = (Abelian.coimage.π a ≫ Abelian.factorThruCoimage a) ≫ g := by
            rw [Abelian.coimage.fac]
        _ = p ≫ ι := by rw [Category.assoc, hg, cokernel.π_desc_assoc]
    have h1 : t (a ≫ g) = 0 := LinearMap.congr_fun ha g
    rw [hag, ht] at h1
    exact one_ne_zero h1
  have := hfin P Y
  have := hfin Y I
  have h := LinearMap.finrank_le_finrank_of_injective hΦ'
  rw [Subspace.dual_finrank_eq] at h
  have h' := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Subspace.dual_finrank_eq] at h'
  exact ⟨hΦ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((le_antisymm h' h).trans Subspace.dual_finrank_eq.symm)).1 hΦ⟩

/-- A retract of an object with a Serre trace has a Serre trace. -/
theorem IsSerreTrace.exists_of_retract {P Z Q : C} {t : (P ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)
    (i : Q ⟶ P) (r : P ⟶ Q) (hir : i ≫ r = 𝟙 Q) :
    ∃ (Z' : C) (t' : (Q ⟶ Z') →ₗ[k] k), IsSerreTrace t' := by
  have hee : (r ≫ i) ≫ r ≫ i = r ≫ i := by rw [Category.assoc, reassoc_of% hir]
  obtain ⟨Z', j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split Z (ht.map ht (r ≫ i))
    (by rw [← ht.map_comp, hee])
  refine ⟨Z', t ∘ₗ Linear.leftComp k Z r ∘ₗ Linear.rightComp k Q j, fun Y => ⟨fun g g' h => ?_,
    fun φ => ?_⟩⟩
  · have : IsSplitMono j := IsSplitMono.mk' ⟨q, hjq⟩
    rw [← cancel_mono j]
    refine ht.hom_ext fun b => ?_
    have key : ∀ g : Y ⟶ Z', t (b ≫ g ≫ j) = t (r ≫ (i ≫ b) ≫ g ≫ j) := fun g => by
      calc t (b ≫ g ≫ j) = t ((b ≫ g ≫ j) ≫ q ≫ j) := by
            simp only [Category.assoc, reassoc_of% hjq]
        _ = t ((r ≫ i) ≫ b ≫ g ≫ j) := by rw [hqj, ht.map_spec ht]
        _ = _ := by simp only [Category.assoc]
    rw [key, key]
    have h1 := LinearMap.congr_fun h (i ≫ b)
    simpa using h1
  · refine ⟨ht.lift (φ ∘ₗ Linear.leftComp k Y i) ≫ q, LinearMap.ext fun a => ?_⟩
    have h1 := ht.map_spec ht (r ≫ i) (r ≫ a ≫ ht.lift (φ ∘ₗ Linear.leftComp k Y i))
    rw [← hqj] at h1
    have h2 := ht.lift_spec (φ ∘ₗ Linear.leftComp k Y i) (r ≫ a)
    simp only [LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply,
      Category.assoc] at h1 h2 ⊢
    rw [h1, reassoc_of% hir]
    rw [h2, reassoc_of% hir]

end Abelian

section Hull

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]

include k in
/-- In a projective cover of a simple object, a morphism that does not land in the kernel is
epi. -/
theorem epi_of_comp_cover_ne_zero {P S M : C} [Simple S] {p : P ⟶ S}
    (hp : IsUniversalProjectiveCover p) (m : M ⟶ P) (hm : m ≫ p ≠ 0) : Epi m := by
  have : Epi (m ≫ p) := epi_of_nonzero_to_simple hm
  have := hp.projective
  let s : P ⟶ M := Projective.factorThru p (m ≫ p)
  have hs : s ≫ m ≫ p = p := Projective.factorThru_comp _ _
  let e : End P := s ≫ m
  rcases hp.isUnit_or_isNilpotent k e with hu | ⟨n, hn⟩
  · have : IsIso (s ≫ m) := (isUnit_iff_isIso e).1 hu
    exact epi_of_epi s m
  · exfalso
    have hpow : ∀ j : ℕ, (e ^ j) ≫ p = p := by
      intro j
      induction j with
      | zero => exact Category.id_comp p
      | succ j ih =>
        rw [pow_succ, End.mul_def, Category.assoc, ih]
        exact (Category.assoc _ _ _).trans hs
    have h := hpow n
    rw [hn, zero_comp] at h
    exact hm (by rw [← h, comp_zero])

include k in
/-- The left dual of the projective cover of a simple unit is injective and has the unit as an
essential subobject. -/
theorem exists_injectiveHull_unit [Simple (𝟙_ C)] {P : C} {p : P ⟶ 𝟙_ C}
    (hp : IsUniversalProjectiveCover p) :
    ∃ (I : C) (_ : ExactPairing I P) (ι : 𝟙_ C ⟶ I), Injective I ∧ Mono ι ∧
      ∀ {M : C} (g : I ⟶ M), ι ≫ g ≠ 0 → Mono g := by
  let : HasLeftDual P := (IsFiniteTensorCategory.nonempty_hasLeftDual (k := k) P).some
  have := hp.projective
  have := hp.epi
  have : Projective (ᘁP) := IsFiniteTensorCategory.projective_of_exactPairing k P (ᘁP)
  have hinj : Injective (ᘁP) := IsFiniteTensorCategory.injective_of_projective k (ᘁP)
  let ι : 𝟙_ C ⟶ (ᘁP) :=
    tensorLeftHomEquiv (𝟙_ C) (ᘁP) P (𝟙_ C) ((ρ_ P).hom ≫ p) ≫ (ρ_ (ᘁP)).hom
  have hι0 : ι ≠ 0 := fun h => by
    have h1 : tensorLeftHomEquiv (𝟙_ C) (ᘁP) P (𝟙_ C) ((ρ_ P).hom ≫ p) =
        tensorLeftHomEquiv (𝟙_ C) (ᘁP) P (𝟙_ C) 0 := by
      rw [← cancel_mono (ρ_ (ᘁP)).hom]
      simpa [ι, tensorLeftHomEquiv] using h
    have h2 := (tensorLeftHomEquiv (𝟙_ C) (ᘁP) P (𝟙_ C)).injective h1
    rw [← comp_zero (f := (ρ_ P).hom), cancel_epi] at h2
    have h3 := hp.epi
    rw [h2] at h3
    exact Simple.not_isZero (𝟙_ C) (IsZero.of_epi_zero P _)
  have hιm : Mono ι := mono_of_nonzero_from_simple hι0
  have : IsArtinianObject (ᘁP) :=
    (IsFiniteAbelian.isFiniteLengthObject (k := k) (ᘁP)).isArtinianObject
  have hI0 : ¬ IsZero (ᘁP) := fun h => hι0 (h.eq_of_tgt _ _)
  have hloc : ∀ g : End (ᘁP), IsUnit g ∨ IsNilpotent g := by
    intro g
    let f : P ⟶ P := @rightAdjointMate C _ _ (ᘁP) (ᘁP) hasRightDualLeftDual
      hasRightDualLeftDual g
    have hf : (ᘁf) = g := by
      have hL := coevaluation_comp_leftAdjointMate f
      have hR : η_ (ᘁP) P ≫ (ᘁP) ◁ f = η_ (ᘁP) P ≫ g ▷ P :=
        @coevaluation_comp_rightAdjointMate C _ _ (ᘁP) (ᘁP) hasRightDualLeftDual
          hasRightDualLeftDual g
      rw [hR] at hL
      have h' := congrArg (tensorRightHomEquiv (𝟙_ C) (ᘁP) P (ᘁP)).symm hL
      rwa [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
        tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, cancel_epi] at h'
    rcases hp.isUnit_or_isNilpotent k (f : End P) with hu | ⟨n, hn⟩
    · left
      have : IsIso f := (isUnit_iff_isIso _).1 hu
      refine (isUnit_iff_isIso g).2 ?_
      rw [← hf]
      exact ⟨ᘁ(inv f), by rw [← comp_leftAdjointMate, IsIso.inv_hom_id, leftAdjointMate_id],
        by rw [← comp_leftAdjointMate, IsIso.hom_inv_id, leftAdjointMate_id]⟩
    · right
      refine ⟨n, ?_⟩
      let f' : End P := f
      have hpow : ∀ j : ℕ, g ^ j = leftAdjointMate (X := P) (Y := P) (f' ^ j) := by
        intro j
        induction j with
        | zero => exact (leftAdjointMate_id (X := P)).symm
        | succ j ih =>
          rw [pow_succ, pow_succ' f', End.mul_def, End.mul_def, ih, comp_leftAdjointMate, hf]
      rw [hpow n, show f' ^ n = 0 from hn]
      show (ᘁ(0 : P ⟶ P)) = 0
      simp [leftAdjointMate]
  obtain ⟨Y, i, hY, hi, hsoc⟩ := exists_simple_mono_forall_factor_of_injective hI0 hloc
  obtain ⟨u, hu⟩ := hsoc (𝟙_ C) ι inferInstance hιm
  have : Mono (u ≫ i) := by rw [hu]; exact hιm
  have : Mono u := mono_of_mono u i
  have hu0 : u ≠ 0 := fun h => hι0 (by rw [← hu, h, zero_comp])
  have : IsIso u := isIso_of_mono_of_nonzero hu0
  refine ⟨ᘁP, HasLeftDual.exact, ι, hinj, hιm, fun {M} g hg => ?_⟩
  refine Preadditive.mono_of_cancel_zero g fun {T} x hx => ?_
  by_contra hx0
  let Z := Abelian.image x
  have hZ : Abelian.image.ι x ≫ g = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage x), ← Category.assoc, Abelian.image.fac, hx,
      comp_zero]
  have hZ0 : ¬ IsZero Z := fun h => hx0 (by
    rw [← Abelian.image.fac x, h.eq_of_tgt (Abelian.factorThruImage x) 0, zero_comp])
  have : IsArtinianObject Z :=
    (IsFiniteAbelian.isFiniteLengthObject (k := k) Z).isArtinianObject
  obtain ⟨S, hS⟩ := exists_simple_subobject hZ0
  obtain ⟨v, hv⟩ := hsoc (S : C) (S.arrow ≫ Abelian.image.ι x) hS inferInstance
  have : Mono (v ≫ i) := by rw [hv]; infer_instance
  have : Mono v := mono_of_mono v i
  have hv0 : v ≠ 0 := fun h => by
    have hm : Mono v := inferInstance
    rw [h] at hm
    exact Simple.not_isZero (S : C) (IsZero.of_mono_zero _ Y)
  have : IsIso v := isIso_of_mono_of_nonzero hv0
  apply hg
  have hι' : ι = u ≫ inv v ≫ S.arrow ≫ Abelian.image.ι x := by
    rw [← hv, IsIso.inv_hom_id_assoc, hu]
  rw [hι']
  simp [hZ]

include k in
/-- The projective cover of a simple unit has a Serre trace, whose object is injective with the
unit as an essential subobject, and is a left dual of the cover. -/
theorem exists_isSerreTrace_cover [Simple (𝟙_ C)] {P : C} {p : P ⟶ 𝟙_ C}
    (hp : IsUniversalProjectiveCover p) :
    ∃ (I : C) (_ : ExactPairing I P) (ι : 𝟙_ C ⟶ I) (t : (P ⟶ I) →ₗ[k] k),
      IsSerreTrace t ∧ t (p ≫ ι) = 1 ∧ Injective I ∧ Mono ι ∧
      ∀ {M : C} (g : I ⟶ M), ι ≫ g ≠ 0 → Mono g := by
  obtain ⟨I, e, ι, hI, hιm, hess⟩ := exists_injectiveHull_unit k hp
  have hpι : p ≫ ι ≠ 0 := fun h => by
    have := hp.epi
    have h' : ι = 0 := by rw [← cancel_epi p, h, comp_zero]
    rw [h'] at hιm
    exact Simple.not_isZero (𝟙_ C) (IsZero.of_mono_zero _ I)
  obtain ⟨t, ht⟩ := Module.Projective.exists_dual_eq_one k hpι
  have := hp.projective
  exact ⟨I, e, ι, t, isSerreTrace_of_essential (epi_of_comp_cover_ne_zero k hp) hess ht
    (IsFiniteAbelian.finiteDimensional_hom (k := k)), ht, hI, hιm, hess⟩

end Hull

end TensorCat
