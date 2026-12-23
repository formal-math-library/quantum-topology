import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurvePulledMaps

/-!
# Lifts of images over two kinds of operations

Let a functor between categories cofibred in groupoids over operations and algebras be part of a
square with another such functor, over a functor of operations.  Then the objects with a lift of
their image along the first functor map to those along the second.

## Main definitions

* `MainEquivalence.PointArrows.transportOver`: transports commute with functors over a functor of
  operations.
* `MainEquivalence.PointArrows.imageLiftsMap`: the map of objects with a lift of their image.
* `MainEquivalence.PointArrows.toImageLiftsOver`: it is compatible with the maps to them.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence.PointArrows

variable {k : Type u} [CommRing k] {B B' : Type (u + 1)} [Category.{0} B] [Category.{0} B']
  {J : B ⥤ B'} {ρ σ : B} (o : ρ ⟶ σ)

section Transport

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {p : C ⥤ B × CommAlgCat.{u} k}
  {q : D ⥤ B' × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : D) {d : B' × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : D) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac' : ∀ {a b c : D} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  (I : C ⥤ D) (hI : I ⋙ q = p ⋙ J.prod (𝟭 _))

/-- **Transports commute with functors** over a functor of operations. -/
def transportOver : (operationTransport p hlift hfac o).comp
      (fibreFunctor I J hI hlift hfac hlift' hfac' σ) ⟶
    (fibreFunctor I J hI hlift hfac hlift' hfac' ρ).comp
      (operationTransport q hlift' hfac' (J.map o)) where
  toNatTrans := (fibreTransportIso I J hI hlift hfac hlift' hfac' o).hom
  isHomLift' a := IsHomLift.of_fac' _ _ _
    (BasedFunctor.w_obj ((operationTransport p hlift hfac o).comp
      (fibreFunctor I J hI hlift hfac hlift' hfac' σ)) a)
    (BasedFunctor.w_obj ((fibreFunctor I J hI hlift hfac hlift' hfac' ρ).comp
      (operationTransport q hlift' hfac' (J.map o))) a)
    ((map_fibreTransportIso_hom I J hI hlift hfac hlift' hfac' o a).trans (by
      rw [Category.id_comp]
      exact (eqToHom_trans _ _).symm))

theorem map_transportHom_comp_transportOver (a : (operationFibre p hlift hfac ρ).obj) :
    I.map (transportHom p hlift o a) ≫
        ((transportOver o hlift hfac hlift' hfac' I hI).toNatTrans.app a).1 =
      transportHom q hlift' (J.map o) (fibreObj I J hI a) :=
  (fibreTransportApp_spec I J hI hlift hlift' hfac' o a).2

end Transport

variable {C C' D D' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] [Category.{u} D]
  [Category.{u} D'] {p : C ⥤ B × CommAlgCat.{u} k} {p' : C' ⥤ B × CommAlgCat.{u} k}
  {q : D ⥤ B' × CommAlgCat.{u} k} {q' : D' ⥤ B' × CommAlgCat.{u} k}
  {hp : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hp' : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {hr : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ}
  {hr' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g}
  {hq : ∀ (a : D) {d : B' × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : D) (φ : a ⟶ b), q.IsHomLift f φ}
  {hq' : ∀ {a b c : D} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {hs : ∀ (a : D') {d : B' × CommAlgCat.{u} k} (f : q'.obj a ⟶ d),
    ∃ (b : D') (φ : a ⟶ b), q'.IsHomLift f φ}
  {hs' : ∀ {a b c : D'} (φ : a ⟶ b) (g : a ⟶ c) (w : q'.obj b ⟶ q'.obj c),
    q'.map φ ≫ w = q'.map g → ∃! χ : b ⟶ c, q'.map χ = w ∧ φ ≫ χ = g}
  {R : C ⥤ C'} {hR : R ⋙ p' = p} {S : D ⥤ D'} {hS : S ⋙ q' = q}
  {I : C ⥤ D} {hI : I ⋙ q = p ⋙ J.prod (𝟭 _)} {I' : C' ⥤ D'} {hI' : I' ⋙ q' = p' ⋙ J.prod (𝟭 _)}

section

variable (γ : R ⋙ I' ⟶ I ⋙ S) (hγ : ∀ c, ∃ e, q'.map (γ.app c) = eqToHom e)

/-- Functors that agree up to maps over identities do so over one operation. -/
def fibreSquare (τ : B) :
    (fibreFunctor R (𝟭 _) hR hp hp' hr hr' τ).comp (fibreFunctor I' J hI' hr hr' hs hs' τ) ⟶
      (fibreFunctor I J hI hp hp' hq hq' τ).comp
        (fibreFunctor S (𝟭 _) hS hq hq' hs hs' (J.obj τ)) where
  app a := ⟨γ.app a.1, by
    obtain ⟨e, he⟩ := hγ a.1
    exact IsHomLift.of_fac' _ _ _ (fibreObj I' J hI' (fibreObj R (𝟭 _) hR a)).2
      (fibreObj S (𝟭 _) hS (fibreObj I J hI a)).2
      ((congrArg Prod.fst he).trans ((eqToHom_fst_snd e).1.trans (by
        rw [Category.id_comp]
        exact (eqToHom_trans _ _).symm)))⟩
  naturality _ _ m := Subtype.ext (γ.naturality m.1)
  isHomLift' a := by
    obtain ⟨e, he⟩ := hγ a.1
    exact IsHomLift.of_fac' _ _ _
      (BasedFunctor.w_obj ((fibreFunctor R (𝟭 _) hR hp hp' hr hr' τ).comp
        (fibreFunctor I' J hI' hr hr' hs hs' τ)) a)
      (BasedFunctor.w_obj ((fibreFunctor I J hI hp hp' hq hq' τ).comp
        (fibreFunctor S (𝟭 _) hS hq hq' hs hs' (J.obj τ))) a)
      ((congrArg Prod.snd he).trans ((eqToHom_fst_snd e).2.trans (by
        rw [Category.id_comp]
        exact (eqToHom_trans _ _).symm)))

end

variable
  (β : ∀ τ, (fibreFunctor R (𝟭 _) hR hp hp' hr hr' τ).comp (fibreFunctor I' J hI' hr hr' hs hs' τ) ⟶
    (fibreFunctor I J hI hp hp' hq hq' τ).comp (fibreFunctor S (𝟭 _) hS hq hq' hs hs' (J.obj τ)))

/-- **The objects with a lift of their image** along one functor map to those along another one. -/
def imageLiftsMap : (imageLifts hp hp' hr hr' R hR o).toBasedCategory ⥤ᵇ
    (imageLifts hq hq' hs hs' S hS (J.map o)).toBasedCategory :=
  mapFiberProduct (transportOver o hr hr' hs hs' I' hI') (β σ)

variable {o β} in
theorem isPointEquivalence_imageLiftsMap
    (h₁ : IsPointEquivalence (fibreFunctor I' J hI' hr hr' hs hs' ρ))
    (h₂ : IsPointEquivalence (fibreFunctor I J hI hp hp' hq hq' σ))
    (h₃ : IsPointEquivalence (fibreFunctor I' J hI' hr hr' hs hs' σ)) :
    IsPointEquivalence (imageLiftsMap o β) :=
  isPointEquivalence_mapFiberProduct h₁ h₂ h₃

variable (hβ : ∀ a : (operationFibre p hp hp' ρ).obj,
  I'.map (R.map (transportHom p hp o a)) ≫
      ((β σ).toNatTrans.app ((operationTransport p hp hp' o).obj a)).1 =
    ((β ρ).toNatTrans.app a).1 ≫ S.map (I.map (transportHom p hp o a)))

/-- A hexagon of maps commutes when the squares do. -/
private theorem comp_comp_eq_of_squares {E : Type*} [Category* E] {x x' y y' z w v v' : E}
    {t : x ⟶ y} {l : y ⟶ y'} {i : y' ⟶ w} {b : x ⟶ x'} {t' : x' ⟶ y'} {m : x ⟶ z} {c : z ⟶ y}
    {h : y ⟶ v'} {n : z ⟶ v} {b' : v ⟶ v'} {r : x' ⟶ v'} {s : v' ⟶ w} (h₁ : b ≫ t' = t ≫ l)
    (h₂ : t' ≫ i = r ≫ s) (h₃ : m ≫ c = t) (h₄ : c ≫ h = n ≫ b') (h₅ : (m ≫ n) ≫ b' = b ≫ r) :
    t ≫ l ≫ i = t ≫ h ≫ s := by
  rw [← Category.assoc, ← h₁, Category.assoc, h₂, ← Category.assoc, ← h₅, ← h₃]
  simp only [Category.assoc, reassoc_of% h₄]

include hβ in
/-- The isomorphisms of the two lifts of the image of an object agree. -/
theorem imageLiftsMap_w (a : (operationFibre p hp hp' ρ).obj) :
    (operationTransport q' hs hs' (J.map o)).map ((β ρ).toNatTrans.app a) ≫
        ((toImageLifts hq hq' hs hs' S hS (J.map o)).obj
          ((fibreFunctor I J hI hp hp' hq hq' ρ).obj a)).iso.hom =
      ((imageLiftsMap o β).obj ((toImageLifts hp hp' hr hr' R hR o).obj a)).iso.hom ≫
        (fibreFunctor S (𝟭 _) hS hq hq' hs hs' (J.obj σ)).map
          ((transportOver o hp hp' hq hq' I hI).toNatTrans.app a) := by
  let x : (operationFibre q' hs hs' (J.obj ρ)).obj := fibreObj I' J hI' (fibreObj R (𝟭 _) hR a)
  let y : (operationFibre q hq hq' (J.obj ρ)).obj := fibreObj I J hI a
  let P := (toImageLifts hp hp' hr hr' R hR o).obj a
  have h₁ := (transportTransformation q' hs hs' (J.map o)).naturality ((β ρ).toNatTrans.app a)
  have h₂ := transportHom_comp_transportAlong hq hq' hs hs' S hS (J.map o) y
  have h₃ := map_transportHom_comp_transportOver o hr hr' hs hs' I' hI' (fibreObj R (𝟭 _) hR a)
  have h₄ := congrArg Subtype.val (comp_mapFiberProductHom (transportOver o hr hr' hs hs' I' hI')
    (β σ) P)
  have h₅ := transportHom_comp_transportAlong hp hp' hr hr' R hR o a
  have h₆ := map_transportHom_comp_transportOver o hp hp' hq hq' I hI a
  refine Subtype.ext (hom_ext_of_comp hs' (transportHom q' hs (J.map o) x) ?_ ?_)
  · have i₁ := ((operationTransport q' hs hs' (J.map o)).isHomLift_iff _ _).2
      ((β ρ).isHomLift' a)
    have i₂ := (transportAlong hq hq' hs hs' S hS (J.map o)).inv.isHomLift
      ((fibreFunctor I J hI hp hp' hq hq' ρ).w_obj a)
    have i₃ := (mapFiberProductHom (transportOver o hr hr' hs hs' I' hI') (β σ)).isHomLift
      ((toImageLifts hp hp' hr hr' R hR o).w_obj a)
    have i₄ := ((fibreFunctor S (𝟭 _) hS hq hq' hs hs' (J.obj σ)).isHomLift_iff _ _).2
      ((transportOver o hp hp' hq hq' I hI).isHomLift' a)
    exact map_eq_of_isHomLift_id (@IsHomLift.comp_of_lift_id _ _ _ _ _ _ _ _ _ _ _ i₁ i₂)
      (@IsHomLift.comp_of_lift_id _ _ _ _ _ _ _ _ _ _ _ i₃ i₄)
  · exact comp_comp_eq_of_squares h₁ (h₂.trans ((congrArg S.map h₆.symm).trans (S.map_comp _ _))) h₃
      h₄ ((congrArg (· ≫ _) ((I'.map_comp _ _).symm.trans (congrArg I'.map h₅))).trans (hβ a))

/-- **This is compatible with the maps to them.** -/
def toImageLiftsOver : (toImageLifts hp hp' hr hr' R hR o).comp (imageLiftsMap o β) ⟶
    (fibreFunctor I J hI hp hp' hq hq' ρ).comp (toImageLifts hq hq' hs hs' S hS (J.map o)) where
  app a := ⟨(β ρ).toNatTrans.app a, (transportOver o hp hp' hq hq' I hI).toNatTrans.app a,
    imageLiftsMap_w o β hβ a⟩
  naturality _ _ m := ClassicalPrestack.FiberProductPoint.Hom.ext
    ((β ρ).toNatTrans.naturality m) ((transportOver o hp hp' hq hq' I hI).toNatTrans.naturality m)
  isHomLift' a := by
    have := (β ρ).isHomLift' a
    exact IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj _ a) (BasedFunctor.w_obj _ a)
      (IsHomLift.fac' (operationFibre q' hs hs' (J.obj ρ)).p (𝟙 _) ((β ρ).toNatTrans.app a))

end MainEquivalence.PointArrows
