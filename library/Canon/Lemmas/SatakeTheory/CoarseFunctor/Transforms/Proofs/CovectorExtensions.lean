import Canon.Lemmas.DerivedGeometry.Covectors.Extension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.Covectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CovectorValues

/-!
# Extensions of covectors to larger fields

At a point with a smooth chart a covector extends to larger fields, in one way.  Extensions are
compatible with sums and pullbacks.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.exists_isExtension`: existence.
* `DerivedGeometry.ClassicalPrestack.Covector.IsExtension.unique`: uniqueness.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u}

section Charts

variable [Field k] {X : ClassicalPrestack k} {x y : X.obj} {m : x ⟶ y}

/-- Extensions of covectors are unique if there is a chart with coordinates. -/
theorem IsExtension.unique_of_coordinates {w : X.obj} {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) (hw : X.HasInfinitesimalLifting w)
    (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g) (g : w ⟶ x)
    {ξ : Covector x} {ζ ζ' : Covector y} (h : ξ.IsExtension m ζ) (h' : ξ.IsExtension m ζ') :
    ζ = ζ' := by
  refine eq_of_coordinates_eq hw hc (g := g ≫ m) c (funext fun l => ?_)
  have h2 (a : X.p.obj w) : (c.tangentVector (X.p.map (g ≫ m)).hom l).1 a =
      (X.p.map m).hom ((c.tangentVector (X.p.map g).hom l).1 a) := by
    rw [Functor.map_comp]
    rfl
  exact (h g _ _ h2).trans (h' g _ _ h2).symm

variable (hX : X.HasFibreProducts) {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
  (hw : X.HasInfinitesimalLifting w) (g : w ⟶ x) (hx : IsField (X.p.obj x))

include hX hw g hx

/-- **Covectors extend to larger algebras** at points over a field with a smooth chart. -/
theorem exists_isExtension (m : x ⟶ y) (ξ : Covector x) : ∃ ζ : Covector y, ξ.IsExtension m ζ := by
  obtain ⟨w', -, g', n, c, -, -, hw'⟩ := exists_coordinates_near hx g
  obtain ⟨ζ, hζ, h⟩ := exists_extensions c (hw' hw)
    (fun b => (hX w' b).imp fun _ h => h.imp fun _ h => h.imp fun _ h => fun _ => h.1) hx g' ξ
  have h1 := h (𝟙 x) m
  rw [hζ] at h1
  exact ⟨_, h1⟩

/-- Extensions of covectors are unique. -/
theorem IsExtension.unique {ξ : Covector x} {ζ ζ' : Covector y} (h : ξ.IsExtension m ζ)
    (h' : ξ.IsExtension m ζ') : ζ = ζ' := by
  obtain ⟨w', -, g', n, c, -, -, hw'⟩ := exists_coordinates_near hx g
  exact h.unique_of_coordinates c (hw' hw)
    (fun b => (hX w' b).imp fun _ h => h.imp fun _ h => h.imp fun _ h => fun _ => h.1) g' h'

end Charts

/-- A covector at the image of a point is determined by its pullback if a chart through the point
maps to a chart. -/
theorem eq_of_pullback_eq [Field k] {X Y : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {w x : X.obj} (g : w ⟶ x)
    (hw : Y.HasInfinitesimalLifting (F.obj w)) (hY : Y.HasFibreProducts)
    {ξ ξ' : Covector (F.obj x)} (h : ξ.pullback F = ξ'.pullback F) : ξ = ξ' := by
  refine eq_of_toFun_eq hw (fun b => (hY (F.obj w) b).imp fun _ h => h.imp fun _ h => h.imp
    fun _ h _ f g => h.1 f g) (g := F.map g) (LinearMap.ext fun D => ?_)
  let D' : tangentVectors (X.p.map g).hom :=
    ⟨(algebraIso F x).toLinearMap ∘ₗ D.1 ∘ₗ (algebraIso F w).symm.toLinearMap, fun a b => by
      have hD := D.2 ((algebraIso F w).symm a) ((algebraIso F w).symm b)
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
      rw [hD, map_add, map_mul, map_mul, algebraIso_map, algebraIso_map,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]⟩
  have hD : pushTangent F g D' = D :=
    Subtype.ext (LinearMap.ext fun a => by simp [pushTangent, D'])
  rw [← hD]
  exact (algebraIso F x).injective (congrArg (fun ζ => ζ.toFun g D') h)

variable [CommRing k] {X Y : ClassicalPrestack k} {x y z : X.obj} {m : x ⟶ y} {n : y ⟶ z}

/-- A covector extends itself. -/
theorem isExtension_id (ξ : Covector x) : ξ.IsExtension (𝟙 x) ξ := fun w g D E hE => by
  rw [CategoryTheory.Functor.map_id] at hE ⊢
  exact toFun_congr ξ (Category.comp_id g) (LinearMap.ext hE)

theorem IsExtension.comp {ξ : Covector x} {ζ : Covector y} {η : Covector z}
    (h : ξ.IsExtension m ζ) (h' : ζ.IsExtension n η) : ξ.IsExtension (m ≫ n) η := by
  intro w g D E hE
  let F : tangentVectors (X.p.map (g ≫ m)).hom := ⟨(X.p.map m).hom.toLinearMap ∘ₗ D.1,
    fun a b => by simp [D.2 a b]⟩
  have hE' (a : X.p.obj w) : E.1 a = (X.p.map n).hom (F.1 a) := by
    rw [hE, Functor.map_comp]
    rfl
  refine (toFun_congr η (Category.assoc g m n).symm (D' := ⟨E.1, by
    rw [Category.assoc]; exact E.2⟩) rfl).trans ((h' (g ≫ m) F _ hE').trans ?_)
  rw [h g D F fun _ => rfl, Functor.map_comp]
  rfl

theorem IsExtension.add {ξ ξ' : Covector x} {ζ ζ' : Covector y} (h : ξ.IsExtension m ζ)
    (h' : ξ'.IsExtension m ζ') : (ξ + ξ').IsExtension m (ζ + ζ') := fun _ g D E hE =>
  (congrArg₂ (· + ·) (h g D E hE) (h' g D E hE)).trans (map_add (X.p.map m).hom _ _).symm

variable (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

theorem IsExtension.pullback {ξ : Covector (F.obj x)} {ζ : Covector (F.obj y)}
    (h : ξ.IsExtension (F.map m) ζ) : (ξ.pullback F).IsExtension m (ζ.pullback F) := by
  intro w g D E hE
  refine (congrArg (algebraIso F y) ((toFun_congr ζ (F.map_comp g m) (D' := ⟨_, by
    rw [← F.map_comp]; exact (pushTangent F (g ≫ m) E).2⟩) rfl).trans
      (h (F.map g) (pushTangent F g D) _ fun a => ?_))).trans (algebraIso_map F m _)
  refine (algebraIso F y).injective (((algebraIso F y).apply_symm_apply _).trans
    ((hE _).trans ?_))
  rw [algebraIso_map]
  exact congrArg _ ((algebraIso F x).apply_symm_apply _).symm

theorem toFun_injective : Function.Injective (toFun : Covector x → _) := fun ξ ζ h => by
  cases ξ
  cases ζ
  congr

theorem pullback_add (ξ ξ' : Covector (F.obj x)) :
    (ξ + ξ').pullback F = ξ.pullback F + ξ'.pullback F :=
  toFun_injective (funext fun _ => funext fun _ => LinearMap.ext fun _ =>
    map_add (algebraIso F x) _ _)

theorem add_assoc (ξ ζ η : Covector x) : ξ + ζ + η = ξ + (ζ + η) :=
  toFun_injective (funext fun _ => funext fun _ => _root_.add_assoc _ _ _)

section Composite

variable {Z : ClassicalPrestack k} (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)

theorem algebraIso_comp (a : Z.p.obj (G.obj (F.obj x))) :
    algebraIso (F.comp G) x a = algebraIso F x (algebraIso G (F.obj x) a) := by
  have h : eqToHom ((F.comp G).w_obj x) = eqToHom (G.w_obj (F.obj x)) ≫ eqToHom (F.w_obj x) := by
    exact (eqToHom_trans _ _).symm
  exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) a

/-- The pullback of the covector zero. -/
theorem exists_add_pullback_eq : ∃ η : Covector (F.obj x), ∀ ξ, ξ + η.pullback F = ξ :=
  ⟨⟨fun _ _ => 0, fun _ _ _ _ _ => rfl⟩, fun ξ => toFun_injective (funext fun _ => funext fun g =>
    LinearMap.ext fun D => (congrArg (ξ.toFun g D + ·) (map_zero (algebraIso F x))).trans
      (_root_.add_zero _))⟩

/-- The pullback along a composite. -/
theorem pullback_comp (ξ : Covector (G.obj (F.obj x))) :
    pullback (F.comp G) (x := x) ξ = (ξ.pullback G).pullback F := by
  refine toFun_injective (funext fun w => funext fun g => LinearMap.ext fun D => ?_)
  refine (algebraIso_comp F G _).trans (congrArg _ (congrArg _
    (toFun_congr ξ rfl (LinearMap.ext fun a => ?_))))
  refine (algebraIso (F.comp G) x).injective (((algebraIso _ x).apply_symm_apply _).trans ?_)
  refine (congrArg D.1 (algebraIso_comp F G a)).trans (Eq.trans ?_ (algebraIso_comp F G _).symm)
  exact ((congrArg (algebraIso F x) ((algebraIso G _).apply_symm_apply _)).trans
    ((algebraIso F x).apply_symm_apply _)).symm

end Composite

end DerivedGeometry.ClassicalPrestack.Covector

end
