import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalCofinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ProductColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# Siftedness over a base

For a right fibration `p : K ⟶ S` over a quasicategory, the diagonal of `K` is cofinal when for
every two vertices `a`, `b` of `S` the map from the base change of `p` along both slices under
them to the product of the two base changes is a weak equivalence. This property passes along
final maps over `S` and holds when `K` has a vertex whose inclusion is right anodyne.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1 and Definition 5.5.8.1.

## Main definitions

* `SSet.IsDiagonalEquivalence`: the property of the base changes.

## Main results

* `SSet.IsDiagonalEquivalence.isSifted`
* `SSet.IsDiagonalEquivalence.of_final`
* `SSet.IsDiagonalEquivalence.of_iso`
* `SSet.IsDiagonalEquivalence.of_rightAnodyne_point`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {S S' T X : SSet.{u}}

/-- The product of two right fibrations is a right fibration. -/
theorem IsRightFibration_o.tensorHom {K K' : SSet.{u}} {p : K ⟶ S} {p' : K' ⟶ S'}
    (hp : IsRightFibration_o p) (hp' : IsRightFibration_o p') : IsRightFibration_o (p ⊗ₘ p') :=
  fun n i hi ↦ ⟨fun {f g} sq ↦ by
    have := hp n i hi
    have := hp' n i hi
    have sq₁ : CommSq (f ≫ fst _ _) Λ[n + 1, i].ι p (g ≫ fst _ _) :=
      ⟨by rw [← sq.w_assoc, CartesianMonoidalCategory.tensorHom_fst, Category.assoc]⟩
    have sq₂ : CommSq (f ≫ snd _ _) Λ[n + 1, i].ι p' (g ≫ snd _ _) :=
      ⟨by rw [← sq.w_assoc, CartesianMonoidalCategory.tensorHom_snd, Category.assoc]⟩
    refine ⟨⟨⟨lift sq₁.lift sq₂.lift, ?_, ?_⟩⟩⟩
    · ext1 <;> simp
    · ext1 <;> simp⟩

instance quasicategory_tensor_o [Quasicategory S] [Quasicategory S'] : Quasicategory (S ⊗ S') :=
  quasicategory_of_bijective bijective_boolProj fun i ↦ by
    cases i
    exacts [inferInstance, inferInstance]

namespace coconeSpace_o

variable (s : (Δ[0] : SSet.{u}) ⟶ S ⊗ S')

/-- A cocone under a point of a product is a pair of cocones under its components. -/
theorem bijective_lift_map (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((lift (map s (fst S S')) (map s (snd S S'))).app m) := by
  refine ⟨fun x y h ↦ ?_, fun ⟨x, y⟩ ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact CoconeSimplex.ext (Prod.ext (congrArg CoconeSimplex.apex h₁ :)
      (congrArg CoconeSimplex.apex h₂ :))
      (CartesianMonoidalCategory.hom_ext _ _ (congrArg CoconeSimplex.hom h₁ :)
        (congrArg CoconeSimplex.hom h₂ :))
  · refine ⟨⟨(x.apex, y.apex), lift x.hom y.hom, ?_, ?_⟩, Prod.ext ?_ ?_⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simpa using x.hom_zero
      · simpa using y.hom_zero
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, x.hom_one, Category.assoc]
        exact congrArg (snd _ _ ≫ ·)
          (yonedaEquiv_symm_comp (X := S ⊗ S') ((x.apex, y.apex) : (S ⊗ S').obj m) (fst S S')).symm
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, y.hom_one, Category.assoc]
        exact congrArg (snd _ _ ≫ ·)
          (yonedaEquiv_symm_comp (X := S ⊗ S') ((x.apex, y.apex) : (S ⊗ S').obj m) (snd S S')).symm
    · exact CoconeSimplex.ext rfl (CartesianMonoidalCategory.lift_fst _ _)
    · exact CoconeSimplex.ext rfl (CartesianMonoidalCategory.lift_snd _ _)

end coconeSpace_o

namespace baseChange

variable {B B' : SSet.{u}} (a b : (Δ[0] : SSet.{u}) ⟶ S)

/-- The base change along the slices under two vertices. -/
noncomputable abbrev both (π : B ⟶ S) :=
  complex (coconeSpace_o.apex a) ((complex (coconeSpace_o.apex b) π).ι ≫ fst _ _ ≫ π)

/-- The map from the base change along two slices to the product of the base changes. -/
noncomputable def diagonalMap (π : B ⟶ S) :
    (both a b π : SSet.{u}) ⟶ (complex (coconeSpace_o.apex a) π : SSet.{u}) ⊗
      (complex (coconeSpace_o.apex b) π : SSet.{u}) :=
  lift (map (coconeSpace_o.apex a) ((complex (coconeSpace_o.apex b) π).ι ≫ fst _ _)
      (Category.assoc _ _ _))
    ((both a b π).ι ≫ fst _ _)

/-- Base change along two slices is functorial over the base. -/
noncomputable def bothMap {π : B ⟶ S} {π' : B' ⟶ S} (i : B ⟶ B') (h : i ≫ π' = π) :
    (both a b π : SSet.{u}) ⟶ (both a b π' : SSet.{u}) :=
  map (coconeSpace_o.apex a) (map (coconeSpace_o.apex b) i h) (by subst h; rfl)

/-- Base change along two slices keeps right anodyne maps. -/
theorem rightAnodyne_bothMap [Quasicategory S] {π : B ⟶ S} {π' : B' ⟶ S} {i : B ⟶ B'}
    (h : i ≫ π' = π) (hi : rightAnodyne i) : rightAnodyne (bothMap a b i h) :=
  coconeSpace_o.rightAnodyne_baseChange_map (coconeSpace_o.rightAnodyne_baseChange_map hi h) _

/-- The maps to the products commute with base change. -/
theorem bothMap_diagonalMap {π : B ⟶ S} {π' : B' ⟶ S} (i : B ⟶ B') (h : i ≫ π' = π) :
    bothMap a b i h ≫ diagonalMap a b π' =
      diagonalMap a b π ≫ (map (coconeSpace_o.apex a) i h ⊗ₘ map (coconeSpace_o.apex b) i h) := by
  subst h
  rfl

/-- Base change along two slices respects composites. -/
theorem bothMap_comp_bothMap {B'' : SSet.{u}} {π : B ⟶ S} {π' : B' ⟶ S} {π'' : B'' ⟶ S}
    (i : B ⟶ B') (h : i ≫ π' = π) (j : B' ⟶ B'') (h' : j ≫ π'' = π') (l : B ⟶ B'')
    (hl : i ≫ j = l) (hl' : l ≫ π'' = π) :
    bothMap a b i h ≫ bothMap a b j h' = bothMap a b l hl' := by
  subst hl
  rfl

/-- Base change along two slices keeps identities. -/
theorem bothMap_id (π : B ⟶ S) : bothMap a b (𝟙 B) (Category.id_comp π) = 𝟙 _ := rfl

/-- Base change keeps isomorphisms over the base. -/
theorem isIso_map {W : SSet.{u}} (ω : W ⟶ S) {π : B ⟶ S} {π' : B' ⟶ S} (i : B ⟶ B') [IsIso i]
    (h : i ≫ π' = π) : IsIso (map ω i h) :=
  ⟨map ω (inv i) (by rw [← h, IsIso.inv_hom_id_assoc]),
    map_comp_map ω i h _ _ (𝟙 B) (IsIso.hom_inv_id i) (Category.id_comp π),
    map_comp_map ω _ _ i h (𝟙 B') (IsIso.inv_hom_id i) (Category.id_comp π')⟩

/-- Base change along two slices of a map final over the base is a weak equivalence. -/
theorem isWeakEquivalence_bothMap [Quasicategory S] {π' : B' ⟶ S} (hπ' : IsRightFibration_o π')
    (v : B ⟶ B') (hv : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, Canon.IsWeakEquivalence
      (map (coconeSpace_o.apex s) (π := v ≫ π') v rfl)) :
    Canon.IsWeakEquivalence (bothMap a b (π := v ≫ π') v rfl) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := exists_finalFactorisation_over hπ' v hv
  have h₁ : i ≫ q ≫ π' = v ≫ π' := by rw [reassoc_of% hiq]
  have h₂ : t ≫ q ≫ π' = π' := by rw [reassoc_of% htq]
  have hi' := Canon.IsWeakEquivalence.of_anodyne (anodyneExtensions_of_rightAnodyne
    (rightAnodyne_bothMap a b h₁ hi))
  have ht' := Canon.IsWeakEquivalence.of_anodyne (anodyneExtensions_of_rightAnodyne
    (rightAnodyne_bothMap a b h₂ ht))
  have hq : Canon.IsWeakEquivalence (bothMap a b (π := q ≫ π') q rfl) := by
    refine (Canon.IsWeakEquivalence.comp_iff_right ht').1 ?_
    rw [bothMap_comp_bothMap a b t h₂ q rfl (𝟙 B') htq (Category.id_comp π'), bothMap_id]
    exact Canon.IsWeakEquivalence.of_isIso _
  rw [← bothMap_comp_bothMap a b i h₁ q rfl v hiq rfl]
  exact hi'.comp hq

end baseChange

/-- For every two vertices of the base, the base change along both their slices is the product of
the base changes, up to weak equivalence. -/
def IsDiagonalEquivalence {K : SSet.{u}} (p : K ⟶ S) : Prop :=
  ∀ a b, Canon.IsWeakEquivalence (baseChange.diagonalMap a b p)

namespace IsDiagonalEquivalence

variable {K E : SSet.{u}} {p : K ⟶ S} [Quasicategory S]

/-- A right anodyne point gives the property. -/
theorem of_rightAnodyne_point {k : (Δ[0] : SSet.{u}) ⟶ K} (hk : rightAnodyne k) :
    IsDiagonalEquivalence p := by
  intro a b
  have hw := fun s : (Δ[0] : SSet.{u}) ⟶ S ↦ Canon.IsWeakEquivalence.of_anodyne
    (anodyneExtensions_of_rightAnodyne
      (coconeSpace_o.rightAnodyne_baseChange_map (F := s) hk (π := k ≫ p) (π' := p) rfl))
  have hb := Canon.IsWeakEquivalence.of_anodyne
    (anodyneExtensions_of_rightAnodyne (baseChange.rightAnodyne_bothMap a b (π := k ≫ p) rfl hk))
  have : IsIso (baseChange.diagonalMap a b (k ≫ p)) := by
    have : ∀ m, IsIso ((baseChange.diagonalMap a b (k ≫ p)).app m) := fun m ↦
      (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun ⟨x, y⟩ ↦
        ⟨⟨(y, x.1.2), ?_⟩, ?_⟩⟩
    · exact NatIso.isIso_of_isIso_app _
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Subtype.ext (Prod.ext h₂ (congrArg (fun z ↦ z.1.2) h₁ :))
    · refine Eq.trans ?_ x.2
      exact congrArg ((k ≫ p).app m) (eq_of_stdSimplex_zero _ _)
    · exact Prod.ext (Subtype.ext (Prod.ext (eq_of_stdSimplex_zero _ _) rfl)) rfl
  refine (Canon.IsWeakEquivalence.comp_iff_right hb).1 ?_
  rw [baseChange.bothMap_diagonalMap]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp ((hw a).tensorHom (hw b))

/-- The property passes along maps final over the base. -/
theorem of_final (hp : IsRightFibration_o p) (v : E ⟶ K)
    (hv : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, Canon.IsWeakEquivalence
      (baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl))
    (h : IsDiagonalEquivalence (v ≫ p)) : IsDiagonalEquivalence p := fun a b ↦ by
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (baseChange.isWeakEquivalence_bothMap a b hp v hv)).1 ?_
  rw [baseChange.bothMap_diagonalMap]
  exact (h a b).comp ((hv a).tensorHom (hv b))

omit [Quasicategory S] in
/-- The property passes along isomorphisms over the base. -/
theorem of_iso {K₂ : SSet.{u}} {p₂ : K₂ ⟶ S} (e : K ≅ K₂) (he : e.hom ≫ p₂ = p)
    (h : IsDiagonalEquivalence p) : IsDiagonalEquivalence p₂ := fun a b ↦ by
  have := fun s : (Δ[0] : SSet.{u}) ⟶ S ↦ baseChange.isIso_map (coconeSpace_o.apex s) e.hom he
  have : IsIso (baseChange.bothMap a b e.hom he) := baseChange.isIso_map _ _ _
  refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
    (baseChange.bothMap a b e.hom he))).1 ?_
  rw [baseChange.bothMap_diagonalMap]
  exact (h a b).comp (Canon.IsWeakEquivalence.of_isIso _)

omit [Quasicategory S] in
/-- The base change of the diagonal along the slice under a point of `S ⊗ S` is then a weak
equivalence. -/
theorem isWeakEquivalence_baseChange_diag (h : IsDiagonalEquivalence p)
    (s : (Δ[0] : SSet.{u}) ⟶ S ⊗ S) : Canon.IsWeakEquivalence
      (baseChange.map (coconeSpace_o.apex s) (π := lift (𝟙 K) (𝟙 K) ≫ (p ⊗ₘ p))
        (π' := p ⊗ₘ p) (lift (𝟙 K) (𝟙 K)) rfl) := by
  let π : K ⟶ S ⊗ S := lift (𝟙 K) (𝟙 K) ≫ (p ⊗ₘ p)
  let a := s ≫ fst S S
  let b := s ≫ snd S S
  let pr₁ := coconeSpace_o.map s (fst S S)
  let pr₂ := coconeSpace_o.map s (snd S S)
  let C := baseChange.complex (coconeSpace_o.apex s) π
  let D := baseChange.complex (coconeSpace_o.apex s) (p ⊗ₘ p)
  let φ₂ : (C : SSet.{u}) ⟶ (baseChange.complex (coconeSpace_o.apex b) p : SSet.{u}) :=
    Subcomplex.lift (lift (C.ι ≫ fst _ _) (C.ι ≫ snd _ _ ≫ pr₂)) (by
      rintro m - ⟨z, rfl⟩
      exact congrArg Prod.snd z.2)
  let φ : (C : SSet.{u}) ⟶ (baseChange.both a b p : SSet.{u}) :=
    Subcomplex.lift (lift φ₂ (C.ι ≫ snd _ _ ≫ pr₁)) (by
      rintro m - ⟨z, rfl⟩
      exact congrArg Prod.fst z.2)
  let ψ₁ : (D : SSet.{u}) ⟶ (baseChange.complex (coconeSpace_o.apex a) p : SSet.{u}) :=
    Subcomplex.lift (lift (D.ι ≫ fst _ _ ≫ fst _ _) (D.ι ≫ snd _ _ ≫ pr₁)) (by
      rintro m - ⟨z, rfl⟩
      exact congrArg Prod.fst z.2)
  let ψ₂ : (D : SSet.{u}) ⟶ (baseChange.complex (coconeSpace_o.apex b) p : SSet.{u}) :=
    Subcomplex.lift (lift (D.ι ≫ fst _ _ ≫ snd _ _) (D.ι ≫ snd _ _ ≫ pr₂)) (by
      rintro m - ⟨z, rfl⟩
      exact congrArg Prod.snd z.2)
  let ψ := lift ψ₁ ψ₂
  have hφ : IsIso φ := by
    have : ∀ m, IsIso (φ.app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨fun x y e ↦ ?_, fun z ↦ ?_⟩
    · exact NatIso.isIso_of_isIso_app _
    · exact Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1.1.1) e :)
        ((coconeSpace_o.bijective_lift_map s m).1
          (Prod.ext (congrArg (fun z ↦ z.1.2) e :) (congrArg (fun z ↦ z.1.1.1.2) e :))))
    · obtain ⟨w, hw⟩ := (coconeSpace_o.bijective_lift_map s m).2 (z.1.2, z.1.1.1.2)
      obtain ⟨hw₁, hw₂⟩ := Prod.ext_iff.1 hw
      refine ⟨⟨(z.1.1.1.1, w), Prod.ext (z.2.trans ?_) (z.1.1.2.trans ?_)⟩,
        Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl hw₂)) hw₁)⟩
      exacts [congrArg CoconeSimplex.apex hw₁.symm, congrArg CoconeSimplex.apex hw₂.symm]
  have hψ : IsIso ψ := by
    have : ∀ m, IsIso (ψ.app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨fun x y e ↦ ?_, fun z ↦ ?_⟩
    · exact NatIso.isIso_of_isIso_app _
    · exact Subtype.ext (Prod.ext (Prod.ext (congrArg (fun z ↦ z.1.1.1) e :)
        (congrArg (fun z ↦ z.2.1.1) e :)) ((coconeSpace_o.bijective_lift_map s m).1
          (Prod.ext (congrArg (fun z ↦ z.1.1.2) e :) (congrArg (fun z ↦ z.2.1.2) e :))))
    · obtain ⟨w, hw⟩ := (coconeSpace_o.bijective_lift_map s m).2 (z.1.1.2, z.2.1.2)
      obtain ⟨hw₁, hw₂⟩ := Prod.ext_iff.1 hw
      refine ⟨⟨((z.1.1.1, z.2.1.1), w), Prod.ext (z.1.2.trans ?_) (z.2.2.trans ?_)⟩,
        Prod.ext (Subtype.ext (Prod.ext rfl hw₁)) (Subtype.ext (Prod.ext rfl hw₂))⟩
      exacts [congrArg CoconeSimplex.apex hw₁.symm, congrArg CoconeSimplex.apex hw₂.symm]
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso ψ)).1 ?_
  have e : baseChange.map (coconeSpace_o.apex s) (π := π) (lift (𝟙 K) (𝟙 K)) rfl ≫ ψ =
      φ ≫ baseChange.diagonalMap a b p := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
        fun z ↦ rfl
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso φ).comp (h a b)

/-- The diagonal then factors as a right anodyne map and a map with a right anodyne section. -/
theorem exists_factorisation (h : IsDiagonalEquivalence p) (hp : IsRightFibration_o p) :
    ∃ (Z : SSet.{u}) (i : K ⟶ Z) (q : Z ⟶ K ⊗ K) (t : K ⊗ K ⟶ Z),
      rightAnodyne i ∧ rightAnodyne t ∧ i ≫ q = lift (𝟙 K) (𝟙 K) ∧ t ≫ q = 𝟙 _ :=
  exists_finalFactorisation_over (hp.tensorHom hp) _ h.isWeakEquivalence_baseChange_diag

/-- A right fibration over a quasicategory with the property has a sifted source, also after a
change of universe. -/
theorem isSifted {K S : SSet.{0}} [Quasicategory S] {p : K ⟶ S} (h : IsDiagonalEquivalence p)
    (hp : IsRightFibration_o p) (hK : Nonempty (K _⦋0⦌)) :
    IsSifted_o (uliftFunctor.{u, 0}.obj K) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := h.exists_factorisation hp
  let U := uliftFunctor.{u, 0}
  let e : U.obj K ⊗ U.obj K ⟶ U.obj (K ⊗ K) :=
    { app := fun m ↦ ↾fun z ↦ ULift.up (z.1.down, z.2.down)
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso e := ⟨lift (U.map (fst K K)) (U.map (snd K K)), rfl, rfl⟩
  refine ⟨hK.map ULift.up, isCofinal_of_factorisation (i := U.map i) (q := U.map q ≫ inv e)
    (t := e ≫ U.map t) (rightAnodyne_uliftFunctor_map hi) ?_ ?_ ?_⟩
  · exact (rightAnodyne.cancel_left_of_respectsIso e _).2 (rightAnodyne_uliftFunctor_map ht)
  · simp [← U.map_comp_assoc, htq]
  · rw [← Category.assoc, IsIso.comp_inv_eq, ← U.map_comp, hiq]
    rfl

end IsDiagonalEquivalence

end SSet
