import Canon.Lemmas.SatakeTheory.Existence.Strata.Functors

/-!
# Arrows of a realisation and their restrictions

Let a category over a base have given triangulated fibres with transports.  The universal arrows out
of an object of a fibre end in its transports, so composition with one of them is bijective on the
arrows between two objects as soon as transport is bijective on the maps of the fibre.

## Main results

* `SatakeTheory.Stratification.Realisation.exists_iso_transport`: ends of universal arrows.
* `SatakeTheory.Stratification.Realisation.bijOn_comp`,
  `SatakeTheory.Stratification.Realisation.bijective_map_of_bijOn`: arrows and their restrictions.
-/

universe v v' v'' u u' u''

open CategoryTheory Limits Pretriangulated Functor

namespace SatakeTheory.Stratification.Realisation

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {𝒳 : Type u''} [Category.{v''} 𝒳] {S : Stratification 𝒯} {P : 𝒳 ⥤ O} (M : S.Realisation P)
  {X Y : O}

/-- The objects of a fibre lie over its base. -/
theorem obj_incl (A : 𝒯 X) : P.obj ((M.incl X).obj A) = X :=
  have := M.isHomLift (𝟙 A)
  IsHomLift.domain_eq P (𝟙 X) ((M.incl X).map (𝟙 A))

/-- The end of a universal arrow is the transport. -/
theorem exists_iso_transport {y z : 𝒳} {B : 𝒯 X} {β : y ≅ (M.incl X).obj B}
    (hβ : P.IsHomLift (𝟙 X) β.hom) {f : X ⟶ Y} {ρ : y ⟶ z} (hρ : P.IsStronglyCocartesian f ρ) :
    ∃ θ : z ≅ (M.incl Y).obj ((S.transport f).obj B), P.IsHomLift (𝟙 Y) θ.hom ∧
      ρ ≫ θ.hom = β.hom ≫ (M.push f).app B := by
  obtain ⟨C, γ, hγ⟩ := M.exists_iso z (IsHomLift.codomain_eq P f ρ)
  have hC : P.IsStronglyCocartesian f (ρ ≫ γ.hom) := by
    have := IsStronglyCocartesian.of_isIso P (𝟙 Y) γ.hom
    simpa using (inferInstance : P.IsStronglyCocartesian (f ≫ 𝟙 Y) (ρ ≫ γ.hom))
  obtain ⟨i, hi⟩ := M.exists_iso_of_isStronglyCocartesian _ hC _
    (M.isStronglyCocartesian_comp_push hβ f)
  have := M.isHomLift i.hom
  exact ⟨γ ≪≫ (M.incl Y).mapIso i, inferInstanceAs (P.IsHomLift (𝟙 Y) (γ.hom ≫ (M.incl Y).map _)),
    (Category.assoc _ _ _).symm.trans hi⟩

include M in
/-- Transport along an identity is faithful. -/
theorem map_id_injective {A B : 𝒯 X} : Function.Injective
    ((S.transport (𝟙 X)).map : (A ⟶ B) → ((S.transport (𝟙 X)).obj A ⟶ _)) := fun φ ψ h => by
  have := M.isStronglyCocartesian (𝟙 X) B
  have := IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 X) ((M.push (𝟙 X)).app B)
  refine (M.existsUnique_map _ (M.isHomLift ψ)).unique ((cancel_mono ((M.push (𝟙 X)).app B)).1 ?_)
    rfl
  exact ((M.push (𝟙 X)).naturality φ).trans ((congrArg (_ ≫ (M.incl X).map ·) h).trans
    ((M.push (𝟙 X)).naturality ψ).symm)

/-- **Arrows and their restrictions.**  When transport is bijective on the maps between two objects
of a fibre, composition with a universal arrow is so on the arrows. -/
theorem bijOn_comp {x y z : 𝒳} {A B : 𝒯 X} {α : x ≅ (M.incl X).obj A}
    (hα : P.IsHomLift (𝟙 X) α.hom) {β : y ≅ (M.incl X).obj B} (hβ : P.IsHomLift (𝟙 X) β.hom)
    {f : X ⟶ Y} {ρ : y ⟶ z} (hρ : P.IsStronglyCocartesian f ρ)
    (h : Function.Bijective ((S.transport f).map : (A ⟶ B) → ((S.transport f).obj A ⟶ _))) :
    Set.BijOn (fun u : x ⟶ y => u ≫ ρ) {u | P.IsHomLift (𝟙 X) u} {u | P.IsHomLift f u} := by
  have hA := M.isStronglyCocartesian_comp_push hα f
  obtain ⟨θ, hθ, e⟩ := M.exists_iso_transport hβ hρ
  -- arrows of the fibre and their transports
  have key {φ : A ⟶ B} {u : x ⟶ y} (hu : α.hom ≫ (M.incl X).map φ = u ≫ β.hom) :
      (α.hom ≫ (M.push f).app A) ≫ (M.incl Y).map ((S.transport f).map φ) = (u ≫ ρ) ≫ θ.hom := by
    rw [Category.assoc, Category.assoc, e, ← reassoc_of% hu]
    exact congrArg (α.hom ≫ ·) ((M.push f).naturality φ).symm
  have hex (u : x ⟶ y) (hu : P.IsHomLift (𝟙 X) u) :
      ∃ φ : A ⟶ B, α.hom ≫ (M.incl X).map φ = u ≫ β.hom := by
    obtain ⟨φ, hφ, -⟩ := M.existsUnique_map (α.inv ≫ u ≫ β.hom) inferInstance
    exact ⟨φ, by rw [hφ, α.hom_inv_id_assoc]⟩
  have hlift {u : x ⟶ y} (hu : P.IsHomLift (𝟙 X) u) : P.IsHomLift f (u ≫ ρ) :=
    have := hρ.toIsHomLift
    inferInstance
  refine ⟨fun u => hlift, fun u hu u' hu' huu' => ?_, fun g hg => ?_⟩
  · obtain ⟨φ, hφ⟩ := hex u hu
    obtain ⟨φ', hφ'⟩ := hex u' hu'
    have := hlift hu
    rw [← cancel_mono β.hom, ← hφ, ← hφ', h.1 ((M.existsUnique_desc _ hA ((u ≫ ρ) ≫ θ.hom)
      inferInstance).unique (key hφ) ((key hφ').trans (congrArg (· ≫ θ.hom) huu').symm))]
  · have : P.IsHomLift f g := hg
    obtain ⟨χ, hχ, -⟩ := M.existsUnique_desc _ hA (g ≫ θ.hom) inferInstance
    obtain ⟨φ, rfl⟩ := h.2 χ
    have := M.isHomLift φ
    refine ⟨α.hom ≫ (M.incl X).map φ ≫ β.inv,
      (inferInstance : P.IsHomLift (𝟙 X) (α.hom ≫ (M.incl X).map φ ≫ β.inv)), ?_⟩
    rw [← cancel_mono θ.hom, ← hχ]
    exact (key (by simp)).symm

/-- Transport is bijective on maps when composition with the arrow to it is. -/
theorem bijective_map_of_bijOn {A B : 𝒯 X} {f : X ⟶ Y}
    (h : Set.BijOn (fun u : (M.incl X).obj A ⟶ (M.incl X).obj B => u ≫ (M.push f).app B)
      {u | P.IsHomLift (𝟙 X) u} {u | P.IsHomLift f u}) :
    Function.Bijective ((S.transport f).map : (A ⟶ B) → ((S.transport f).obj A ⟶ _)) := by
  have hn (φ : A ⟶ B) : (M.incl X).map φ ≫ (M.push f).app B =
      (M.push f).app A ≫ (M.incl Y).map ((S.transport f).map φ) := (M.push f).naturality φ
  refine ⟨fun φ ψ hφ => ?_, fun χ => ?_⟩
  · refine (M.existsUnique_map _ (M.isHomLift ψ)).unique (h.injOn (M.isHomLift φ) (M.isHomLift ψ) ?_)
      rfl
    exact (hn φ).trans ((congrArg (_ ≫ (M.incl Y).map ·) hφ).trans (hn ψ).symm)
  · have := M.isStronglyCocartesian f A
    have := M.isHomLift χ
    have hχ : P.IsHomLift f ((M.push f).app A ≫ (M.incl Y).map χ) := inferInstance
    obtain ⟨u, hu, e⟩ := h.surjOn hχ
    obtain ⟨φ, rfl, -⟩ := M.existsUnique_map u hu
    exact ⟨φ, (M.existsUnique_desc _ (M.isStronglyCocartesian f A) _ hχ).unique
      ((hn φ).symm.trans e) rfl⟩

end SatakeTheory.Stratification.Realisation
