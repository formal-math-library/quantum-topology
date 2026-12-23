import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.SmoothDescent.FlatCoverDescent
import Canon.Lemmas.MainEquivalence.Deformations.SliceComparison

/-!
# Maps of slices of prestacks

A map `F` of prestacks carries a point with an arrow out of it to such a pair.  So the slices under
the image and what lies under the arrow correspond, as prestacks.

## Main results

* `SatakeTheory.MainEquivalence.exists_prestack_maps`: corepresented prestacks.
* `SatakeTheory.MainEquivalence.exists_slice_maps`: slices.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- A map of points over the points of a prestack is a map of prestacks. -/
theorem exists_hom_of_points {A C Y : Prestack k} {g : A ⟶ Y} {t : C ⟶ Y}
    {f : A.points ⟶ C.points} (h : f ≫ Hom.points t = Hom.points g) :
    ∃ f' : A ⟶ C, Hom.points f' = f ∧ f' ≫ t = g := by
  refine ⟨ObjectProperty.homMk (Over.homMk f ?_), rfl,
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)⟩
  exact (congrArg (f ≫ ·) (Hom.points_proj t)).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Y.proj) h).trans (Hom.points_proj g)))

/-- **Comparison of prestacks** under points of a prestack and their images. -/
theorem exists_prestack_maps {Y Y' S T O O₀ O' : Prestack k} {F : Y' ⟶ Y} {p : S ⟶ Y}
    (hp : leftFibrations (Hom.points p)) {q : O ⟶ Y} (hq : leftFibrations (Hom.points q))
    {ι : O₀ ⟶ O} (hι : leftFibrations (Hom.points ι)) {p' : O' ⟶ Y'}
    (hp' : leftFibrations (Hom.points p')) {t : T ⟶ Y'} {u : O₀ ⟶ S} (hu : u ≫ p = ι ≫ q)
    {v : T ⟶ S} {w : T.points _⦋0⦌} (hw : IsStronglyInitial w)
    (hw' : IsStronglyInitial (T.proj.app _ w)) {o' : O'.points _⦋0⦌} (ho' : IsStronglyInitial o')
    {o : O.points _⦋0⦌} (ho : IsStronglyInitial o) {z : O₀.points _⦋0⦌} (hz : IsStronglyInitial z)
    (hz' : IsStronglyInitial (O₀.proj.app _ z)) {x σ : Y.points _⦋0⦌} {x' τ : Y'.points _⦋0⦌}
    (hx : (Hom.points q).app _ o = x) (hx' : (Hom.points p').app _ o' = x')
    (hτ : (Hom.points t).app _ w = τ) (hσ : (Hom.points p).app _ ((Hom.points u).app _ z) = σ)
    (hσ' : (Hom.points q).app _ ((Hom.points ι).app _ z) = σ)
    (hτ' : (Hom.points p).app _ ((Hom.points v).app _ w) = (Hom.points F).app _ τ)
    {g : hoObj ((Hom.points F).app _ x') ⟶ hoObj x} [IsIso g] {a : hoObj x' ⟶ hoObj τ}
    {ε : hoObj o ⟶ hoObj ((Hom.points ι).app _ z)} {e : hoObj x ⟶ hoObj σ}
    (hε : imageClass (Hom.points q) ε ≫ eqToHom (congrArg hoObj hσ') =
      eqToHom (congrArg hoObj hx) ≫ e)
    {β : hoObj ((Hom.points u).app _ z) ⟶ hoObj ((Hom.points v).app _ w)}
    {c : hoObj σ ⟶ hoObj ((Hom.points F).app _ τ)} [IsIso c]
    (hβ : imageClass (Hom.points p) β ≫ eqToHom (congrArg hoObj hτ') =
      eqToHom (congrArg hoObj hσ) ≫ c)
    (h : g ≫ e ≫ c = imageClass (Hom.points F) a) :
    ∃ (ι' : T ⟶ O') (r : O' ⟶ O) (f : T ⟶ O₀), ι' ≫ p' = t ∧ r ≫ q = p' ≫ F ∧ f ≫ ι = ι' ≫ r ∧
      InfinityCat.IsEquivalence (Hom.points r) ∧ InfinityCat.IsEquivalence (Hom.points f) ∧
        ∃ j : Edge ((Hom.points (f ≫ u)).app _ w) ((Hom.points v).app _ w),
          (Hom.points p).app _ j.edge =
            Y.points.σ 0 ((Hom.points p).app _ ((Hom.points (f ≫ u)).app _ w)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base Y'
  obtain ⟨ι', r, f, hι', hr, hf, hro, j, hj⟩ := exists_comparison_maps (F := Hom.points F)
    hp hq hι hp' (t := Hom.points t) (congrArg Hom.points hu.symm) hw ho' ho hx hx' hτ hσ hσ' hτ'
    hε hβ h
  obtain ⟨ι', rfl, h₁⟩ := exists_hom_of_points hι'
  obtain ⟨r, rfl, h₂⟩ := exists_hom_of_points (g := p' ≫ F) hr
  obtain ⟨f, rfl, h₃⟩ := exists_hom_of_points (g := ι' ≫ r) hf
  exact ⟨ι', r, f, h₁, h₂, h₃, SSet.leftFibrations.isEquivalence_of_isStronglyInitial O'.property
    O.property _ (Hom.points_proj r) ho' hro, isEquivalence_of_isStronglyInitial_base T.property
      O₀.property (Hom.points_proj f) hw hz hw' hz', j, hj⟩

/-- The arrow from the identity to an arrow in a slice, up to an equality of its end. -/
theorem exists_class_identity {Y : Prestack k} {x σ : Y.points _⦋0⦌} (e : Edge x σ)
    {z : (pointSlice Y x).points _⦋0⦌} (hz : z = altSlice.edgeVertex x e)
    (hσ : (Hom.points (pointSlice.toBase Y x)).app _ z = σ) :
    ∃ ε : hoObj (pointSlice.identityPoint Y x) ⟶ hoObj z,
      imageClass (Hom.points (pointSlice.toBase Y x)) ε ≫ eqToHom (congrArg hoObj hσ) =
        eqToHom (congrArg hoObj (pointSlice.toBase_identityPoint Y x)) ≫ edgeClass e := by
  subst hz
  obtain ⟨η, hη⟩ := altSlice.exists_edge_identity e
  let η' : Edge (pointSlice.identityPoint Y x) (altSlice.edgeVertex x e) := η
  exact ⟨edgeClass η', (congrArg (· ≫ _) (imageClass_edgeClass _ η')).trans
    (edgeClass_comp_eqToHom (η'.map (Hom.points (pointSlice.toBase Y x))) e hη
      (pointSlice.toBase_identityPoint Y x) hσ)⟩

/-- An arrow over another one, up to an equality of its source. -/
theorem exists_class_of_eq {S B : SSet.{u}} {p : S ⟶ B} {a a' b : S _⦋0⦌} (h : a = a')
    {x y : B _⦋0⦌} (hx : p.app _ a' = x) (hy : p.app _ b = y) (β : hoObj a' ⟶ hoObj b)
    {c : hoObj x ⟶ hoObj y} (hβ : imageClass p β ≫ eqToHom (congrArg hoObj hy) =
      eqToHom (congrArg hoObj hx) ≫ c) : ∃ β' : hoObj a ⟶ hoObj b,
    imageClass p β' ≫ eqToHom (congrArg hoObj hy) =
      eqToHom (congrArg hoObj ((congrArg (p.app _) h).trans hx)) ≫ c := by
  subst h
  exact ⟨β, hβ⟩

/-- The identity of a point lies over the algebra of the point. -/
theorem proj_identityPoint (Y : Prestack k) (z : Y.points _⦋0⦌) :
    (pointSlice Y z).proj.app _ (pointSlice.identityPoint Y z) = Y.proj.app _ z :=
  congrArg (Y.proj.app _) (pointSlice.toBase_identityPoint Y z)

/-- **Comparison of the slices** under a point with an arrow and its image. -/
theorem exists_slice_maps {Y Y' : Prestack k} {F : Y' ⟶ Y} {x σ : Y.points _⦋0⦌}
    {x' τ : Y'.points _⦋0⦌} (hσ : IsStronglyInitial (Y.proj.app _ σ))
    (hτ : IsStronglyInitial (Y'.proj.app _ τ)) (e : Edge x σ)
    {u : pointSlice (pointSlice Y x) (altSlice.edgeVertex x e) ⟶ pointSlice Y σ}
    (hu : u ≫ pointSlice.toBase Y σ = pointSlice.toBase _ _ ≫ pointSlice.toBase Y x)
    (hu' : (Hom.points u).app _ (pointSlice.identityPoint _ _) = pointSlice.identityPoint Y σ)
    {v : pointSlice Y' τ ⟶ pointSlice Y σ} {g : hoObj ((Hom.points F).app _ x') ⟶ hoObj x} [IsIso g]
    {a : hoObj x' ⟶ hoObj τ}
    (β : hoObj (pointSlice.identityPoint Y σ) ⟶
      hoObj ((Hom.points v).app _ (pointSlice.identityPoint Y' τ)))
    (h₁ : (Hom.points (pointSlice.toBase Y σ)).app _ ((Hom.points v).app _
      (pointSlice.identityPoint Y' τ)) = (Hom.points F).app _ τ)
    {c : hoObj σ ⟶ hoObj ((Hom.points F).app _ τ)} [IsIso c]
    (hβ : imageClass (Hom.points (pointSlice.toBase Y σ)) β ≫ eqToHom (congrArg hoObj h₁) =
      eqToHom (congrArg hoObj (pointSlice.toBase_identityPoint Y σ)) ≫ c)
    (h : g ≫ edgeClass e ≫ c = imageClass (Hom.points F) a) :
    ∃ (ι' : pointSlice Y' τ ⟶ pointSlice Y' x') (r : pointSlice Y' x' ⟶ pointSlice Y x)
      (f : pointSlice Y' τ ⟶ pointSlice (pointSlice Y x) (altSlice.edgeVertex x e)),
      ι' ≫ pointSlice.toBase Y' x' = pointSlice.toBase Y' τ ∧
        r ≫ pointSlice.toBase Y x = pointSlice.toBase Y' x' ≫ F ∧
          f ≫ pointSlice.toBase _ _ = ι' ≫ r ∧
      InfinityCat.IsEquivalence (Hom.points r) ∧ InfinityCat.IsEquivalence (Hom.points f) ∧
        ∃ (j : Edge ((Hom.points (f ≫ u)).app _ (pointSlice.identityPoint Y' τ))
          ((Hom.points v).app _ (pointSlice.identityPoint Y' τ))) (y : Y.points _⦋0⦌),
          (Hom.points (pointSlice.toBase Y σ)).app _ j.edge = Y.points.σ 0 y := by
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base Y'
  have := pointSlice.quasicategory_base (pointSlice Y x)
  have h₂ : (Hom.points (pointSlice.toBase Y x)).app _ ((Hom.points (pointSlice.toBase _ _)).app _
      (pointSlice.identityPoint (pointSlice Y x) (altSlice.edgeVertex x e))) = σ :=
    (congrArg ((Hom.points (pointSlice.toBase Y x)).app _)
      (pointSlice.toBase_identityPoint _ _)).trans (forget_app_edgeVertex e)
  obtain ⟨ε, hε⟩ := exists_class_identity e (pointSlice.toBase_identityPoint (pointSlice Y x) _) h₂
  obtain ⟨β', hβ'⟩ := exists_class_of_eq hu' (pointSlice.toBase_identityPoint Y σ) h₁ β hβ
  obtain ⟨ι', r, f, h₃, h₄, h₅, h₆, h₇, j, hj⟩ := exists_prestack_maps (F := F)
    (pointSlice.leftFibrations_points Y σ) (pointSlice.leftFibrations_points Y x)
    (pointSlice.leftFibrations_points _ _) (pointSlice.leftFibrations_points Y' x')
    (t := pointSlice.toBase Y' τ) hu (HomInitial.isStronglyInitial_identity τ)
    ((congrArg IsStronglyInitial (proj_identityPoint Y' τ)).mpr hτ)
    (HomInitial.isStronglyInitial_identity x') (HomInitial.isStronglyInitial_identity x)
    (HomInitial.isStronglyInitial_identity _)
    ((congrArg IsStronglyInitial ((proj_identityPoint (pointSlice Y x) _).trans
      (congrArg (Y.proj.app _) (forget_app_edgeVertex e)))).mpr hσ)
    (pointSlice.toBase_identityPoint Y x) (pointSlice.toBase_identityPoint Y' x')
    (pointSlice.toBase_identityPoint Y' τ)
    ((congrArg ((Hom.points (pointSlice.toBase Y σ)).app _) hu').trans
      (pointSlice.toBase_identityPoint Y σ)) h₂ h₁ hε hβ' h
  exact ⟨ι', r, f, h₃, h₄, h₅, h₆, h₇, j, _, hj⟩

end SatakeTheory.MainEquivalence
