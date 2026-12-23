import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.PointImages

/-!
# Restrictions of maps of sheaves along edges of points

A point of a prestack `Z` has an affine over it. An edge of points restricts the maps between the
pullbacks to these affines of two sheaves on `Z`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.restrictHom`: restriction along a map over `Z`.
* `SatakeTheory.MainEquivalence.edgeHom`: restriction along an edge, with
  `SatakeTheory.MainEquivalence.edgeHom_edgeHom`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

/-- Scalars and composites with identities. -/
private theorem eqToHom_comp_smul {R C : Type*} [Semiring R] [Category* C] [Preadditive C]
    [Linear R C] (r : R) {X X' Y Y' : C} (h : X' = X) (h' : Y = Y') (f : X ⟶ Y) :
    eqToHom h ≫ (r • f) ≫ eqToHom h' = r • (eqToHom h ≫ f ≫ eqToHom h') := by
  simp

variable {k : Type u} [Field k] [CharZero k] {S S' S'' Z : Prestack k} {p : S ⟶ Z} {p' : S' ⟶ Z}
  {p'' : S'' ⟶ Z} {M N : StableHomotopy (isStableCategory_qcoh Z)}

/-- The restriction of maps between pullbacks of sheaves on `Z` along a map over `Z`. -/
def restrictHom (t : S' ⟶ S) (w : t ≫ p = p') (f : (hoPull p).obj M ⟶ (hoPull p).obj N) :
    (hoPull p').obj M ⟶ (hoPull p').obj N :=
  eqToHom (hoPull_obj_of_comp w M) ≫ (hoPull t).map f ≫ eqToHom (hoPull_obj_of_comp w N).symm

theorem restrictHom_def (t : S' ⟶ S) (w : t ≫ p = p') (f : (hoPull p).obj M ⟶ (hoPull p).obj N) :
    restrictHom t w f = eqToHom (hoPull_obj_of_comp w M) ≫ (hoPull t).map f ≫
      eqToHom (hoPull_obj_of_comp w N).symm :=
  rfl

theorem restrictHom_add (t : S' ⟶ S) (w : t ≫ p = p') (f g : (hoPull p).obj M ⟶ (hoPull p).obj N) :
    restrictHom t w (f + g) = restrictHom t w f + restrictHom t w g := by
  rw [restrictHom, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  rfl

theorem restrictHom_smul (t : S' ⟶ S) (w : t ≫ p = p') (c : k)
    (f : (hoPull p).obj M ⟶ (hoPull p).obj N) :
    restrictHom t w (c • f) = c • restrictHom t w f := by
  have h : (hoPull t).map (c • f) = c • (hoPull t).map f := (hoPull t).map_smul c f
  exact (restrictHom_def t w _).trans ((congrArg (fun g => eqToHom (hoPull_obj_of_comp w M) ≫ g ≫
    eqToHom (hoPull_obj_of_comp w N).symm) h).trans ((eqToHom_comp_smul c _ _ _).trans
      (congrArg (c • ·) (restrictHom_def t w f).symm)))

/-- Restrictions compose. -/
theorem restrictHom_comp (t : S' ⟶ S) (w : t ≫ p = p') (t' : S'' ⟶ S') (w' : t' ≫ p' = p'')
    (f : (hoPull p).obj M ⟶ (hoPull p).obj N) :
    restrictHom t' w' (restrictHom t w f) =
      restrictHom (t' ≫ t) (by rw [Category.assoc, w, w']) f := by
  rw [restrictHom, restrictHom, restrictHom, hoPull_map_of_comp (p := t) (t := t') rfl]
  simp [eqToHom_map]

/-- **Restrictions along homotopic maps** over `Z` are the same. -/
theorem restrictHom_eq_of_homotopy {t t' : S' ⟶ S} (w : t ≫ p = p') (w' : t' ≫ p = p')
    {h : S'.points ⊗ Δ[1] ⟶ S.points} (hp : h ≫ Hom.points p = fst _ _ ≫ Hom.points p')
    (h₀ : ι₀ ≫ h = Hom.points t) (h₁ : ι₁ ≫ h = Hom.points t')
    (f : (hoPull p).obj M ⟶ (hoPull p).obj N) : restrictHom t w f = restrictHom t' w' f := by
  have hh : h ≫ S.proj = fst _ _ ≫ S'.proj := by
    rw [← Hom.points_proj p, ← Category.assoc, hp, Category.assoc, Hom.points_proj]
  obtain ⟨θ, hθ⟩ := exists_natTrans_app_eq hh h₀ h₁
  obtain ⟨e, he⟩ := hθ p p' hp M
  obtain ⟨e', he'⟩ := hθ p p' hp N
  have h₂ := θ.naturality f
  rw [he, he'] at h₂
  have h₃ : (hoPull t).map f = eqToHom e ≫ (hoPull t').map f ≫ eqToHom e'.symm := by
    rw [← Category.assoc, ← h₂]
    simp
  rw [restrictHom, restrictHom, h₃]
  simp

variable {z z' z'' : Z.points _⦋0⦌}

/-- The restriction of maps of sheaves on the affines under points along an edge of points. -/
def edgeHom (e : Edge z z')
    (f : (hoPull (pointSlice.toBase Z z)).obj M ⟶ (hoPull (pointSlice.toBase Z z)).obj N) :
    (hoPull (pointSlice.toBase Z z')).obj M ⟶ (hoPull (pointSlice.toBase Z z')).obj N :=
  restrictHom (exists_isEdgeMap e).choose (exists_isEdgeMap e).choose_spec.1 f

theorem edgeHom_eq {e : Edge z z'} {t : pointSlice Z z' ⟶ pointSlice Z z}
    (w : t ≫ pointSlice.toBase Z z = pointSlice.toBase Z z') (h : IsEdgeMap t e)
    (f : (hoPull (pointSlice.toBase Z z)).obj M ⟶ (hoPull (pointSlice.toBase Z z)).obj N) :
    edgeHom e f = restrictHom t w f := by
  obtain ⟨H, hH, h₀, h₁⟩ := IsEdgeMap.exists_homotopy (exists_isEdgeMap e).choose_spec.1 w
    (exists_isEdgeMap e).choose_spec.2 h
  exact restrictHom_eq_of_homotopy _ w hH h₀ h₁ f

/-- **Restrictions along edges compose.** -/
theorem edgeHom_edgeHom {e : Edge z z'} {e' : Edge z' z''} {e'' : Edge z z''}
    (σ : Edge.CompStruct e e' e'')
    (f : (hoPull (pointSlice.toBase Z z)).obj M ⟶ (hoPull (pointSlice.toBase Z z)).obj N) :
    edgeHom e' (edgeHom e f) = edgeHom e'' f := by
  obtain ⟨t, w, h⟩ := exists_isEdgeMap e
  obtain ⟨t', w', h'⟩ := exists_isEdgeMap e'
  rw [edgeHom_eq w h, edgeHom_eq w' h', restrictHom_comp,
    edgeHom_eq (by rw [Category.assoc, w, w']) (h.comp w h' σ)]

end SatakeTheory.MainEquivalence
