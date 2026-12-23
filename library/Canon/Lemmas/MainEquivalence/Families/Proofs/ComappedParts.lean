import Canon.Lemmas.MainEquivalence.Families.Proofs.ComappedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.PartReadings

/-!
# Universal readings on a part, along functors

Readings of the target of a functor are readings of its source.  Those that are universal on a part
stay so, and the source of the arrow may change by an isomorphism.

## Main result

* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversallyOn.comap`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.Operators (ofSymMon)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Universal arrows stay universal if their source changes by an isomorphism. -/
theorem isUniversalOver_of_comp_iso {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
    {P : C ⥤ D} {P' : C' ⥤ D} {R : C' ⥤ C} {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c} {x₀ x₁ : C} {y : C'}
    {θ₀ : x₀ ⟶ R.obj y} {θ₁ : x₁ ⟶ R.obj y} (i : x₀ ≅ x₁) (hi : P.IsHomLift (𝟙 a) i.hom)
    (e : i.hom ≫ θ₁ = θ₀) (h : LanglandsSpectral.IsUniversalOver P P' R φ ψ θ₀) :
    LanglandsSpectral.IsUniversalOver P P' R φ ψ θ₁ := by
  intro W g hg
  obtain ⟨f, ⟨hf, hfg⟩, hu⟩ := h (i.hom ≫ g) inferInstance
  rw [← e, Category.assoc, cancel_epi] at hfg
  exact ⟨f, ⟨hf, hfg⟩, fun f' h' => hu f' ⟨h'.1, by rw [← e, Category.assoc, h'.2]⟩⟩

namespace ImagedReadings

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {ρ : Operation π} {S T : ClassicalPrestack k}
  {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
  {t : T.toBasedCategory ⥤ᵇ
    (imagedPrestack q hlift hfac (Operation.identity ρ.tgt ρ.root)).toBasedCategory}
  {r : S.toBasedCategory ⥤ᵇ T.toBasedCategory}
  {w : j.comp (imagedAlong (toOutput ρ.hom ρ.root)) = r.comp t}
  {𝒴 𝒴' : Type*} [Category* 𝒴] [Category* 𝒴'] {P : 𝒴 ⥤ O} {R : ImagedReadings hlift hfac P}
  {P' : 𝒴' ⥤ O} {F : 𝒴' ⥤ 𝒴} {hF : ∀ {a b : 𝒴'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b},
    P'.IsHomLift f φ → P.IsHomLift f (F.map φ)} {x z : 𝒴'} {φ : x ⟶ z}

/-- **Readings that are universal on a part** stay so along functors and isomorphisms. -/
theorem ReadsUniversallyOn.comap {y : 𝒴} {e : y ≅ F.obj x} (he : P.IsHomLift (𝟙 ρ.src) e.hom)
    (h : R.ReadsUniversallyOn w (e.hom ≫ F.map φ)) : (R.comap F hF).ReadsUniversallyOn w φ := by
  intro hx hz hφ
  have hy : P.obj y = ρ.src := IsHomLift.domain_eq P (𝟙 ρ.src) e.hom
  have hx' : P.obj (F.obj x) = ρ.src := IsHomLift.codomain_eq P (𝟙 ρ.src) e.hom
  have h₁ : P.IsHomLift ρ.hom (F.map φ) := hF hφ
  have hz' : P.obj (F.obj z) = ρ.tgt := IsHomLift.codomain_eq P ρ.hom (F.map φ)
  have h₂ : P.IsHomLift ((RootTuple.operator ρ).map (𝟙 (RootTuple.inputs ρ))) e.hom := by
    rwa [CategoryTheory.Functor.map_id]
  have h₃ : P.IsHomLift ((RootTuple.operator ρ).map (𝟙 (RootTuple.inputs ρ))) e.inv := by
    rw [CategoryTheory.Functor.map_id]
    exact @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ e he
  have h₄ : P.IsHomLift ρ.hom (e.hom ≫ F.map φ) := by
    have : P.IsHomLift (𝟙 ρ.src ≫ ρ.hom) (e.hom ≫ F.map φ) := inferInstance
    rwa [Category.id_comp] at this
  let ε : (⟨RootTuple.inputs ρ, y, hy⟩ : BaseChange (RootTuple.operator ρ) P) ≅
      ⟨RootTuple.inputs ρ, F.obj x, hx'⟩ :=
    ⟨⟨𝟙 _, e.hom, h₂⟩, ⟨𝟙 _, e.inv, h₃⟩,
      BaseChange.Hom.ext (Category.comp_id _) e.hom_inv_id,
      BaseChange.Hom.ext (Category.comp_id _) e.inv_hom_id⟩
  have h₅ : (R.read ρ ⋙ restrictImaged j) ⋙ valuePositions S.deRham =
      BaseChange.toBase _ _ ⋙ RootTuple.part ρ :=
    (congrArg (R.read ρ ⋙ ·) (ofSymMon
      (isSymmetricMonoidalFunctor_pullValues (deRhamMap j))).over_eq).trans (R.read_index ρ)
  have h₆ : (valuePositions S.deRham).IsHomLift (𝟙 ((RootTuple.part ρ).obj (RootTuple.inputs ρ)))
      ((restrictImaged j).map ((R.read ρ).map ε.hom)) := by
    have := isHomLift_of_comp_eq h₅ ε.hom
    rwa [show (BaseChange.toBase _ P ⋙ RootTuple.part ρ).map ε.hom = 𝟙 _ from
      (RootTuple.part ρ).map_id _] at this
  let f : (⟨RootTuple.inputs ρ, F.obj x, hx'⟩ : BaseChange (RootTuple.operator ρ) P) ⟶
    ⟨RootTuple.output ρ, F.obj z, hz'⟩ := ⟨RootTuple.operation ρ, F.map φ, h₁⟩
  refine isUniversalOver_of_comp_iso ((R.read ρ ⋙ restrictImaged j).mapIso ε) h₆ ?_ (h hy hz' h₄)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom (R.restrict_read_output w hz'))
    (((R.read ρ ⋙ restrictImaged j).map_comp ε.hom f).symm.trans
      (congrArg (restrictImaged j).map ?_)))
  exact congrArg (R.read ρ).map (BaseChange.Hom.ext (Category.id_comp _) rfl)

end ImagedReadings

end SatakeTheory.MainEquivalence

end
