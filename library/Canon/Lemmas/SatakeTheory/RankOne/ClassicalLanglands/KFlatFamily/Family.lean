import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Vertical
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.RelativeLocalization.Large
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Exists

/-!
# The family of derived categories of quasi-coherent sheaves exists

The projection of the tuples of K-flat complexes to schemes and pointed finite sets has strongly
coCartesian lifts, the tensor products of inverse images, and these carry tuples of
quasi-isomorphisms to tuples of quasi-isomorphisms.  So the tuples can be localised over the base,
and every such localisation is a coCartesian fibration.

## Main results

* `Scheme.KFlatTuple.exists_isStronglyCocartesian`;
* `Scheme.KFlatTuple.isStableVertical_verticalQuasiIso`;
* `Scheme.exists_isDerivedQCohFamily`, `Scheme.IsDerivedQCohFamily.isCoCartesianFibration`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.RelativeLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

namespace KFlatTuple

open _root_.AlgebraicGeometry.Scheme.KFlatTuple
open _root_.AlgebraicGeometry.Scheme.ComplexMultilinearMap
  SatakeTheory.RankOne.AlgebraicGeometry.Scheme.ComplexMultilinearMap

variable {X : P.FullSubcategory} {n : ℕ}
  {K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}

/-- Every map of schemes and pointed finite sets has a strongly coCartesian lift. -/
theorem exists_isStronglyCocartesian (A : KFlatTuple P)
    {i : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}} (f : (proj.{u} (P := P)).obj A ⟶ i) :
    ∃ (B : KFlatTuple P) (φ : A ⟶ B), (proj.{u} (P := P)).IsStronglyCocartesian f φ := by
  let α : Fin A.arity → Option (Fin i.2.card) := f.2
  choose T u hT hu using fun j => exists_isUniversal f.1.unop.hom.left
    (fun a : {a : Fin A.arity // α a = some j} => (A.complex a.1).obj)
    fun a => (A.complex a.1).property
  exact ⟨⟨i.1.unop, i.2.card, fun j => ⟨T j, hT j⟩⟩, ⟨f.1.unop.hom, α, u⟩,
    isStronglyCocartesian_of_isUniversal (B := ⟨i.1.unop, i.2.card, fun j => ⟨T j, hT j⟩⟩)
      ⟨f.1.unop.hom, α, u⟩ hu⟩

/-- The values of a composite with a tuple of maps of complexes on the right. -/
theorem comp_ofHoms_app {A : KFlatTuple P} (ψ : A ⟶ ⟨X, n, K⟩) (a : ∀ k, K k ⟶ L k) (k : Fin n)
    (U : A.base.obj.left.Opens) (x : ∀ i, GradedSection (A.complex i).obj U) (m : ℤ) :
    ((ψ ≫ ofHoms a).map k).app U (fun p => x p.1) m =
      ((a k).hom.f m).app (ψ.base.left ⁻¹ᵁ U) ((ψ.map k).app U (fun p => x p.1) m) := by
  let : Unique {i : Fin n // some i = some k} := uniqueFiber k
  refine Eq.trans (congrArg₂ (fun t y => t • y)
    (congrArg Int.negOnePow (koszulExponent_eq_zero _ _ fun p q _ hlt => ?_)) rfl) ?_
  · exact (lt_irrefl _) (lt_of_lt_of_eq hlt
      ((uniqueFiber k).uniq _ |>.trans ((uniqueFiber k).uniq _).symm))
  · refine (congrArg (fun t : ℤˣ => t • _) Int.negOnePow_zero).trans ((one_smul _ _).trans ?_)
    refine congrArg (((a k).hom.f m).app (ψ.base.left ⁻¹ᵁ U)) ?_
    show GradedSection.component ((ψ.map k).out U fun p => x p.1) m = _
    by_cases h : ∑ p : {i : Fin A.arity // ψ.index i = some k}, (x p.1).1 = m
    · rw [out_eq (ψ.map k) U _ h]
      exact GradedSection.component_self _
    · exact (GradedSection.component_of_ne _ h).trans ((ψ.map k).app_eq_zero U _ m h).symm

/-- The values of a composite with a tuple of maps of complexes on the left. -/
theorem ofHoms_comp_app {B : KFlatTuple P} (χ : ∀ i, K i ⟶ L i)
    (ψ : (⟨X, n, L⟩ : KFlatTuple P) ⟶ B) (k : Fin B.arity) (U : X.obj.left.Opens)
    (x : ∀ i, GradedSection (K i).obj U) (m : ℤ) :
    ((ofHoms χ ≫ ψ).map k).app U (fun p => x p.1) m =
      (ψ.map k).app U (fun p => (x p.1).mapHom (χ p.1).hom) m := by
  refine Eq.trans (congrArg₂ (fun t y => t • y)
    (y' := (ψ.map k).app U (fun p => (x p.1).mapHom (χ p.1).hom) m)
    (congrArg Int.negOnePow (koszulExponent_eq_zero _ _ fun p q hqp hlt => ?_)) ?_) ?_
  · have h₁ := fiberEquiv_symm_fst (ofHoms χ).index ψ.index k p
    have h₂ := fiberEquiv_symm_fst (ofHoms χ).index ψ.index k q
    rw [← Subtype.coe_lt_coe, ← Option.some_injective _ h₁, ← Option.some_injective _ h₂] at hlt
    exact lt_asymm hlt hqp
  · refine congrArg (fun t => (ψ.map k).app U t m) (funext fun j => ?_)
    let : Unique {i : Fin n // some i = some j.1} := uniqueFiber j.1
    exact (out_eq (ComplexMultilinearMap.ofHom
      (K := fun a : {i : Fin n // some i = some j.1} => (K a.1).obj) (χ j.1).hom) U
        (fun a => x a.1) (by rw [Fintype.sum_unique]; rfl)).trans
      (Sigma.ext rfl (heq_of_eq (congrArg (((χ j.1).hom.f _).app U)
        (GradedSection.component_self _))))
  · exact (congrArg (fun t : ℤˣ => t • _) Int.negOnePow_zero).trans (one_smul _ _)

/-- A square of tuples commutes if it does on values. -/
theorem comp_ofHoms_eq_ofHoms_comp (χ : ∀ i, K i ⟶ L i) {Y : P.FullSubcategory} {m : ℕ}
    {T T' : Fin m → (isKFlatQuasicoherent Y.obj.left).FullSubcategory} (b : Y.obj ⟶ X.obj)
    (α : Fin n → Option (Fin m))
    (u : ∀ j, ComplexMultilinearMap b.left (fun p : {p : Fin n // α p = some j} => (K p.1).obj)
      (T j).obj)
    (u' : ∀ j, ComplexMultilinearMap b.left (fun p : {p : Fin n // α p = some j} => (L p.1).obj)
      (T' j).obj) (a : ∀ j, T j ⟶ T' j)
    (h : ∀ j U (x : ∀ i, GradedSection (K i).obj U) (q : ℤ),
      ((a j).hom.f q).app (b.left ⁻¹ᵁ U) ((u j).app U (fun p => x p.1) q) =
        (u' j).app U (fun p => (x p.1).mapHom (χ p.1).hom) q) :
    (⟨b, α, u⟩ : (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨Y, m, T⟩) ≫ ofHoms a =
      ofHoms χ ≫ (⟨b, α, u'⟩ : (⟨X, n, L⟩ : KFlatTuple P) ⟶ ⟨Y, m, T'⟩) := by
  have hl := comp_ofHoms_app (A := ⟨X, n, K⟩) (⟨b, α, u⟩ : _ ⟶ (⟨Y, m, T⟩ : KFlatTuple P)) a
  have hr := ofHoms_comp_app χ (⟨b, α, u'⟩ : _ ⟶ (⟨Y, m, T'⟩ : KFlatTuple P))
  refine KFlatTuple.Hom.ext' ((Category.id_comp _).trans (Category.comp_id _).symm)
    (funext fun p => Option.bind_fun_some _) fun k U x q => ?_
  exact (heq_of_eq (hl k U x q)).trans
    ((heq_of_eq (h k U x q)).trans (heq_of_eq (hr k U x q)).symm)

/-- A tuple of quasi-isomorphisms is carried to one by tensor products of inverse images. -/
theorem exists_transport (χ : ∀ i, K i ⟶ L i) (hχ : ∀ i, QuasiIso (χ i).hom)
    {i : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}}
    (f : (proj.{u} (P := P)).obj ⟨X, n, K⟩ ⟶ i) :
    ∃ (T T' : Fin i.2.card → (isKFlatQuasicoherent i.1.unop.obj.left).FullSubcategory)
      (ψ : (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨i.1.unop, i.2.card, T⟩)
      (ψ' : (⟨X, n, L⟩ : KFlatTuple P) ⟶ ⟨i.1.unop, i.2.card, T'⟩) (a : ∀ k, T k ⟶ T' k),
      (proj.{u} (P := P)).IsStronglyCocartesian f ψ ∧
        (proj.{u} (P := P)).IsStronglyCocartesian f ψ' ∧ (∀ k, QuasiIso (a k).hom) ∧
          ψ ≫ ofHoms a = ofHoms χ ≫ ψ' := by
  let α : Fin n → Option (Fin i.2.card) := f.2
  choose T T' u u' a hT hT' hu hu' ha hrel using fun j => exists_isUniversal_quasiIso
    f.1.unop.hom.left (fun p : {p : Fin n // α p = some j} => (K p.1).obj)
    (fun p => (L p.1).obj) (fun p => (K p.1).property) (fun p => (L p.1).property)
    (fun p => (χ p.1).hom) fun p => hχ p.1
  let T₀ : Fin i.2.card → (isKFlatQuasicoherent i.1.unop.obj.left).FullSubcategory :=
    fun j => ⟨T j, hT j⟩
  let T₁ : Fin i.2.card → (isKFlatQuasicoherent i.1.unop.obj.left).FullSubcategory :=
    fun j => ⟨T' j, hT' j⟩
  refine ⟨T₀, T₁, ⟨f.1.unop.hom, α, u⟩, ⟨f.1.unop.hom, α, u'⟩, fun k => ObjectProperty.homMk (a k),
    isStronglyCocartesian_of_isUniversal (A := ⟨X, n, K⟩) (B := ⟨i.1.unop, i.2.card, T₀⟩)
      ⟨f.1.unop.hom, α, u⟩ hu,
    isStronglyCocartesian_of_isUniversal (A := ⟨X, n, L⟩) (B := ⟨i.1.unop, i.2.card, T₁⟩)
      ⟨f.1.unop.hom, α, u'⟩ hu', ha, ?_⟩
  exact comp_ofHoms_eq_ofHoms_comp (T := T₀) (T' := T₁) χ _ α u u' _
    fun j U x q => hrel j U _ q

/-- Tuples of quasi-isomorphisms are stable under coCartesian transport. -/
theorem isStableVertical_verticalQuasiIso :
    IsStableVertical (proj.{u} (P := P)) (verticalQuasiIso P) where
  vertical _ _ _ h := isHomLift_of_verticalQuasiIso h
  iso _ _ f _ _ := verticalQuasiIso_of_isIso f
  comp _ _ _ _ _ hf hg := verticalQuasiIso_comp hf hg
  transport a a' b b' i j f φ φ' w w' hφ hφ' hw' hsq hw := by
    let p := proj.{u} (P := P)
    obtain rfl := IsHomLift.domain_eq p f φ
    obtain rfl := IsHomLift.codomain_eq p f φ
    cases hw with
    | of_quasiIso X n K L χ hχ =>
      obtain ⟨T, T', ψ, ψ', v, hψ, hψ', hv, hsq'⟩ := exists_transport χ hχ f
      let α := Functor.IsCocartesian.codomainUniqueUpToIso p f φ ψ
      let β := Functor.IsCocartesian.codomainUniqueUpToIso p f φ' ψ'
      have hα : p.IsHomLift (𝟙 (p.obj a')) α.hom :=
        by dsimp [α, Functor.IsCocartesian.codomainUniqueUpToIso]; infer_instance
      have hβ : p.IsHomLift (𝟙 (p.obj a')) β.inv :=
        by dsimp [β, Functor.IsCocartesian.codomainUniqueUpToIso]; infer_instance
      have hv' : p.IsHomLift (𝟙 (p.obj a')) (ofHoms v) := isHomLift_ofHoms v
      have hfac : φ ≫ w' = φ ≫ α.hom ≫ ofHoms v ≫ β.inv := by
        rw [hsq, ← Category.assoc φ, show φ ≫ α.hom = ψ from Functor.IsCocartesian.fac p f φ ψ,
          ← Category.assoc, hsq', Category.assoc,
          show ψ' ≫ β.inv = φ' from Functor.IsCocartesian.fac p f ψ' φ']
      have : p.IsHomLift (𝟙 (p.obj a')) (α.hom ≫ ofHoms v ≫ β.inv) := inferInstance
      obtain rfl : w' = α.hom ≫ ofHoms v ≫ β.inv :=
        Functor.IsStronglyCocartesian.ext p f φ (𝟙 (p.obj a')) hfac
      refine verticalQuasiIso_comp (verticalQuasiIso_of_isIso α.hom)
        (verticalQuasiIso_comp (.of_quasiIso _ _ _ _ v hv) ?_)
      have : p.IsHomLift (𝟙 (p.obj ⟨_, _, T'⟩)) β.inv := hβ
      exact verticalQuasiIso_of_isIso β.inv

/-- Isomorphisms of schemes and pointed finite sets lift to isomorphisms of tuples. -/
theorem exists_iso_isHomLift (A : KFlatTuple P) {i : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}}
    (α : (proj.{u} (P := P)).obj A ≅ i) :
    ∃ (B : KFlatTuple P) (φ : A ≅ B), (proj.{u} (P := P)).IsHomLift α.hom φ.hom := by
  obtain ⟨B, φ, hφ⟩ := exists_isStronglyCocartesian A α.hom
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (proj.{u} (P := P)) α.hom φ
  exact ⟨B, asIso φ, hφ.toIsHomLift⟩

end KFlatTuple

variable (P)

/-- There is a family of derived categories of quasi-coherent sheaves, and it is a coCartesian
fibration. -/
theorem exists_isDerivedQCohFamily :
    ∃ (E : SSet.{u + 1}) (L : nerve (KFlatTuple P) ⟶ E)
      (q : E ⟶ operatorBase P),
      IsDerivedQCohFamily P L q ∧ IsCoCartesianFibration.{u + 1} q := by
  obtain ⟨E, L, q, hE, hq, hLq, hL⟩ := exists_localization_over_large
    (fun A {_} f => KFlatTuple.exists_isStronglyCocartesian A f)
    (KFlatTuple.isStableVertical_verticalQuasiIso (P := P))
  exact ⟨E, L, q, ⟨hLq, (KFlatTuple.isLocalizationAt_verticalQuasiIso_iff P L).1 hL⟩, hq⟩

variable {P}

/-- Every family of derived categories of quasi-coherent sheaves is a coCartesian fibration. -/
theorem IsDerivedQCohFamily.isCoCartesianFibration {E : SSet.{u + 1}}
    {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}
    (h : IsDerivedQCohFamily P L q) : IsCoCartesianFibration.{u + 1} q := by
  obtain ⟨E₀, L₀, q₀, h₀, hq₀⟩ := exists_isDerivedQCohFamily P
  have : Quasicategory E := h.isLocalization.1
  have : Quasicategory E₀ := h₀.isLocalization.1
  exact RelativeLocalization.isCoCartesianFibration_of_isLocalizationAt.{u + 1, u}
    (p := KFlatTuple.proj.{u} (P := P)) hq₀
    (isLocalizationAt_mem_of_isLocalization h₀.isLocalization)
    (isLocalizationAt_mem_of_isLocalization h.isLocalization) h₀.comp_proj h.comp_proj
    fun A {_} α => KFlatTuple.exists_iso_isHomLift A α

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
