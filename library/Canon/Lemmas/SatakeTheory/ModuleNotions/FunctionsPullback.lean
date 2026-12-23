import Canon.ClassicalLanglands.DModule.InvariantAlong
import Canon.Lemmas.ClassicalLanglands.DModule.HorizontalSection
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Constants
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.CoordinateFields

/-!
# The inverse image of the functions

For a map `f : Y → X` of smooth schemes over a field of characteristic zero, pulling functions back
exhibits the D-module `O_Y` as the inverse image of `O_X`. So `O_X` is invariant along any two maps.

## Main definitions

* `SatakeTheory.functionsMap`: pulling functions back, as a map of D-modules over `f`.

## Main results

* `SatakeTheory.isUniversal_functionsMap`: it is universal.
* `SatakeTheory.isInvariantAlong_structureModule`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- On functions `∑ d(a i) ⊗ n i` represents the derivative of `m` when every vector field `v`
satisfies `v m = ∑ v (a i) n i`. -/
theorem representsDerivative_structureModule_iff {U : X.left.Opens} (m : Γ(X.left, U)) {r : ℕ}
    (a n : Fin r → Γ(X.left, U)) :
    RepresentsDerivative (structureModule X) U m a n ↔
      ∀ (U' : X.left.Opens) (h : U' ≤ U) (v : differentialOperatorsOn X U'), IsVectorField v →
        v.1 ⟨U', le_rfl⟩ (restrictSections X h m) = ∑ i,
          v.1 ⟨U', le_rfl⟩ (restrictSections X h (a i)) * restrictSections X h (n i) := by
  refine forall₄_congr fun U' h v hv => ?_
  change v.1 ⟨U', le_rfl⟩ (restrictSections X h m) = ∑ i, restrictSections X le_rfl
    (v.1 ⟨U', le_rfl⟩ (restrictSections X h (a i))) * restrictSections X h (n i) ↔ _
  simp only [restrictSections_self]

/-- A map of D-modules out of the functions is determined by its value at `1`. -/
theorem app_structureModule {f : Y ⟶ X} {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (φ : DModuleMap f (structureModule X) N) (U : X.left.Opens) (a : Γ(X.left, U)) :
    φ.app U a = functionSMul N ((f.left.app U).hom a)
      (restrictDSection N (le_top : f.left ⁻¹ᵁ U ≤ ⊤) (φ.app ⊤ (1 : Γ(X.left, ⊤)))) := by
  have h1 : functionSMul (structureModule X) a
      (restrictDSection (structureModule X) (le_top : U ≤ ⊤) (1 : Γ(X.left, ⊤))) = a := by
    change restrictSections X le_rfl a * restrictSections X le_top (1 : Γ(X.left, ⊤)) = a
    rw [map_one, mul_one, restrictSections_self]
  exact (congrArg (φ.app U) h1).symm.trans ((φ.app_smul U a _).trans
    (congrArg (functionSMul N _) (φ.app_restrict le_top (1 : Γ(X.left, ⊤)))))

/-- A map of D-modules out of the functions sends `1` to a horizontal section. -/
theorem isHorizontalSection_app_one {f : Y ⟶ X}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (φ : DModuleMap f (structureModule X) N) :
    IsHorizontalSection N (φ.app ⊤ (1 : Γ(X.left, ⊤))) := by
  have h1 : RepresentsDerivative (structureModule X) ⊤ (1 : Γ(X.left, ⊤))
      (Fin.elim0 : Fin 0 → Γ(X.left, ⊤)) Fin.elim0 :=
    (representsDerivative_structureModule_iff _ _ _).2 fun W hW w hw => by
      rw [Fin.sum_univ_zero, map_one, ← map_one (algebraMap k Γ(X.left, W))]
      exact vectorField_constant hw _ 1
  exact fun U θ => ((φ.app_derivative ⊤ _ _ _ h1) U le_top θ.1 θ.2).trans (Fin.sum_univ_zero _)

/-- A map of D-modules between the functions that sends `1` to `1` is an inverse image. -/
theorem isUniversal_of_app_one [CharZero k] [Smooth Y.hom] {f : Y ⟶ X}
    (φ : DModuleMap f (structureModule X) (structureModule Y))
    (h1 : φ.app ⊤ (1 : Γ(X.left, ⊤)) = (1 : Γ(Y.left, f.left ⁻¹ᵁ ⊤))) : φ.IsUniversal := by
  intro N ψ
  have hφ : ∀ (U : X.left.Opens) (a : Γ(X.left, U)), φ.app U a = (f.left.app U).hom a :=
    fun U a => by
      refine (app_structureModule φ U a).trans ?_
      rw [h1]
      change restrictSections Y le_rfl ((f.left.app U).hom a) *
        restrictSections Y le_top (1 : Γ(Y.left, ⊤)) = _
      rw [map_one, mul_one, restrictSections_self]
  refine ⟨horizontalHom (isHorizontalSection_app_one ψ), fun U a => ?_, fun g hg => ?_⟩
  · exact (congrArg _ (hφ U a)).trans (app_structureModule ψ U a).symm
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun (b : Γ(Y.left, U.unop)) => ?_))
    have hg1 : (g.val.app (op ⊤)).hom (1 : Γ(Y.left, ⊤)) = ψ.app ⊤ (1 : Γ(X.left, ⊤)) :=
      (congrArg (g.val.app (op ⊤)).hom h1).symm.trans (hg ⊤ (1 : Γ(X.left, ⊤)))
    refine (app_structureModule (DModuleMap.ofHom g) U.unop b).trans ?_
    exact congrArg (fun n => functionSMul N b (restrictDSection N le_top n)) hg1

variable [Smooth X.hom]

/-- Pulling functions back along a map to a smooth scheme is a map of D-modules. -/
def functionsMap (f : Y ⟶ X) : DModuleMap f (structureModule X) (structureModule Y) where
  app U := (f.left.app U).hom.toAddMonoidHom
  app_restrict {U U'} h (m : Γ(X.left, U)) :=
    congrArg (fun φ => φ.hom m) (f.left.naturality (homOfLE h).op)
  app_smul U a (m : Γ(X.left, U)) := by
    change (f.left.app U).hom (restrictSections X le_rfl a * m) =
      restrictSections Y le_rfl ((f.left.app U).hom a) * (f.left.app U).hom m
    rw [restrictSections_self, restrictSections_self, map_mul]
  app_derivative U (m : Γ(X.left, U)) r a (n : Fin r → Γ(X.left, U)) hrep := by
    refine (representsDerivative_structureModule_iff (X := Y) ((f.left.app U).hom m)
      (fun i => (f.left.app U).hom (a i)) fun i => (f.left.app U).hom (n i)).2
      fun U' h v hv => sections_ext_nhds Y fun x hx => ?_
    rw [representsDerivative_structureModule_iff] at hrep
    obtain ⟨V, hxV, hVU, hV, d, ⟨c⟩⟩ := exists_coordinateSystem_le (show f.left x ∈ U from h hx)
    let W : Y.left.Opens := U' ⊓ f.left ⁻¹ᵁ V
    have hW : W ≤ U' := inf_le_left
    have hWV : W ≤ f.left ⁻¹ᵁ V := inf_le_right
    have hw : IsVectorField (restrictOperators Y hW v) := fun T => hv ⟨T.1, T.2.trans hW⟩
    refine ⟨W, hW, ⟨hx, hxV⟩, ?_⟩
    have hres : ∀ b : Γ(X.left, U), restrictSections Y hW (restrictSections Y h
        ((f.left.app U).hom b)) = pullbackSections f hWV (restrictSections X hVU b) := fun b => by
      rw [show (f.left.app U).hom b = pullbackSections f (le_refl (f.left ⁻¹ᵁ U)) b by
          rw [Scheme.Hom.app_eq_appLE]; rfl,
        restrict_pullbackSections, restrict_pullbackSections]
      exact pullbackSections_restrict f hWV hVU b
    have hval : ∀ b : Γ(X.left, U), restrictSections Y hW (v.1 ⟨U', le_rfl⟩ (restrictSections Y h
        ((f.left.app U).hom b))) = ∑ l, (restrictOperators Y hW v).1 ⟨W, le_rfl⟩
          (pullbackSections f hWV (c.coord l)) *
            pullbackSections f hWV (c.deriv l (restrictSections X hVU b)) := fun b => by
      rw [← vectorField_pullbackSections f c hWV hw, ← hres]
      exact v.2.1 ⟨U', le_rfl⟩ ⟨W, hW⟩ hW _
    have hd : ∀ l, c.deriv l (restrictSections X hVU m) =
        ∑ i, c.deriv l (restrictSections X hVU (a i)) * restrictSections X hVU (n i) := fun l =>
      (coordinateField_apply hV c l _).symm.trans
        ((hrep V hVU _ (isVectorField_coordinateField hV c l)).trans
          (Finset.sum_congr rfl fun i _ => congrArg (· * _) (coordinateField_apply hV c l _)))
    rw [hval, map_sum]
    simp only [map_mul, hval, hres, hd, map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

variable [CharZero k] [Smooth Y.hom]

/-- **The inverse image of the functions is the functions.** -/
theorem isUniversal_functionsMap (f : Y ⟶ X) : (functionsMap f).IsUniversal :=
  isUniversal_of_app_one _ (map_one (f.left.app ⊤).hom)

/-- The functions are invariant along any two maps of smooth schemes. -/
theorem isInvariantAlong_structureModule (a p : Y ⟶ X) :
    IsInvariantAlong a p (structureModule X) :=
  ⟨_, functionsMap a, functionsMap p, isUniversal_functionsMap a, isUniversal_functionsMap p⟩

/-- A map of D-modules between the functions is an inverse image exactly when its value at `1` is
invertible. -/
theorem isUniversal_iff_isUnit_app_one {f : Y ⟶ X}
    (φ : DModuleMap f (structureModule X) (structureModule Y)) {c : Γ(Y.left, ⊤)}
    (hc : φ.app ⊤ (1 : Γ(X.left, ⊤)) = c) : φ.IsUniversal ↔ IsUnit c := by
  have hφ : ∀ (U : X.left.Opens) (a : Γ(X.left, U)), φ.app U a =
      (show Γ(Y.left, f.left ⁻¹ᵁ U) from
        (f.left.app U).hom a * restrictSections Y le_top c) := fun U a => by
    refine (app_structureModule φ U a).trans ?_
    rw [hc]
    change restrictSections Y le_rfl ((f.left.app U).hom a) * _ = _
    rw [restrictSections_self]
    rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, hg, -⟩ := h _ (functionsMap f)
    have h1 := (congrArg (g.val.app (op ⊤)).hom hc).symm.trans (hg ⊤ (1 : Γ(X.left, ⊤)))
    have h2 := (app_structureModule (DModuleMap.ofHom g) ⊤ c).symm.trans
      (h1.trans (map_one (f.left.app ⊤).hom))
    exact IsUnit.of_mul_eq_one (show Γ(Y.left, ⊤) from restrictDSection (structureModule Y) le_top
      ((DModuleMap.ofHom g).app ⊤ (1 : Γ(Y.left, ⊤))))
      ((congrArg (· * _) (restrictSections_self Y ⊤ c)).symm.trans h2)
  · obtain ⟨d, hd⟩ := h.exists_right_inv
    have hch : IsHorizontalSection (structureModule Y) c := by
      rw [← hc]
      exact isHorizontalSection_app_one φ
    have hdh : IsHorizontalSection (structureModule Y) d := fun U θ => by
      change θ.1.1 ⟨U, le_rfl⟩ (restrictSections Y le_top d) = 0
      have hcd : restrictSections Y (le_top : U ≤ ⊤) c * restrictSections Y le_top d = 1 := by
        rw [← map_mul, hd, map_one]
      have h0 : θ.1.1 ⟨U, le_rfl⟩ (restrictSections Y le_top c) = 0 := hch U θ
      have h1 := θ.2 ⟨U, le_rfl⟩ (restrictSections Y le_top c) (restrictSections Y le_top d)
      rw [h0, hcd, ← map_one (algebraMap k Γ(Y.left, U)),
        vectorField_constant (v := θ.1) θ.2 ⟨U, le_rfl⟩ 1] at h1
      rw [← one_mul (θ.1.1 ⟨U, le_rfl⟩ (restrictSections Y le_top d)), ← hcd]
      linear_combination (- restrictSections Y (le_top : U ≤ ⊤) d) * h1
    have hmul : ∀ {e : Γ(Y.left, ⊤)} (he : IsHorizontalSection (structureModule Y) e)
        (U : Y.left.Opens) (b : Γ(Y.left, U)), ((horizontalHom he).val.app (op U)).hom b =
          (show Γ(Y.left, U) from b * restrictSections Y le_top e) := fun he U b =>
      congrArg (· * _) (restrictSections_self Y U b)
    have hcancel : ∀ {e e' : Γ(Y.left, ⊤)} (_ : e * e' = 1) (U : Y.left.Opens) (b : Γ(Y.left, U)),
        b * restrictSections Y le_top e * restrictSections Y le_top e' = b := fun h U b => by
      rw [mul_assoc, ← map_mul, h, map_one, mul_one]
    have hid : horizontalHom hdh ≫ horizontalHom hch = 𝟙 (structureModule Y) :=
      SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
        (LinearMap.ext fun (b : Γ(Y.left, U.unop)) =>
          (congrArg ((horizontalHom hch).val.app U).hom (hmul hdh U.unop b)).trans
            ((hmul hch U.unop _).trans (hcancel ((mul_comm d c).trans hd) U.unop b))))
    intro N ψ
    obtain ⟨g, hg, huniq⟩ := isUniversal_functionsMap f N ψ
    refine ⟨horizontalHom hdh ≫ g, fun U a => ?_, fun g' hg' => ?_⟩
    · exact (congrArg (g.val.app _).hom ((congrArg ((horizontalHom hdh).val.app _).hom
        (hφ U a)).trans ((hmul hdh _ _).trans (hcancel hd _ _)))).trans (hg U a)
    · rw [← huniq (horizontalHom hch ≫ g') fun U a => ?_, ← Category.assoc, hid, Category.id_comp]
      exact (congrArg (g'.val.app _).hom ((hmul hch _ _).trans (hφ U a).symm)).trans (hg' U a)

end SatakeTheory

end
