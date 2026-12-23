import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.AffineBaseChange
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Points of prestacks and paths

The paths in a prestack `Y` from a point over the ground ring have a universal one, the constant
path.  So this point is an affine map to `Y` when the ends of paths are an affine map, with the same
kind of maps of algebras.

## Main definitions and results

* `DerivedGeometry.Prestack.paths`: the prestack of paths.
* `DerivedGeometry.Prestack.IsPathObject`: what is needed of paths.
* `DerivedGeometry.Prestack.exists_hom_app_eq`: maps out of an affine.
* `DerivedGeometry.Prestack.isAffineMorphismWith_of_isPullback`: base changes.
* `DerivedGeometry.Prestack.IsPathObject.isAffineMorphismWith`: points are affine.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open Limits (pullback pullback.fst pullback.snd pullback.lift_fst pullback.lift_snd
  pullback.hom_ext)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The paths in the fibres of a prestack. -/
def paths (Z : Prestack k) : Prestack k :=
  ⟨Over.mk (VerticalPath.ends Z.proj ≫ pullback.snd _ _ ≫ Z.proj),
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (SSet.leftFibrations.leftFibrations_ends Z.property) (prod Z Z).property⟩

/-- The ends of a path. -/
def paths.ends (Z : Prestack k) : paths Z ⟶ prod Z Z :=
  ObjectProperty.homMk (Over.homMk (VerticalPath.ends Z.proj) rfl)

/-- The constant path at a point. -/
def paths.refl (Z : Prestack k) : Z ⟶ paths Z :=
  ObjectProperty.homMk (Over.homMk (VerticalPath.refl Z.proj) (by
    change VerticalPath.refl Z.proj ≫ VerticalPath.ends Z.proj ≫ pullback.snd _ _ ≫ Z.proj = Z.proj
    rw [VerticalPath.ends_snd_assoc, reassoc_of% (VerticalPath.refl_target Z.proj)]))

/-- Constant paths have equal ends. -/
theorem paths.refl_ends (Z : Prestack k) : paths.refl Z ≫ paths.ends Z = prod.lift (𝟙 Z) (𝟙 Z) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · change (VerticalPath.refl Z.proj ≫ VerticalPath.ends Z.proj) ≫ pullback.fst _ _ =
      pullback.lift _ _ _ ≫ pullback.fst _ _
    rw [Category.assoc, VerticalPath.ends_fst, VerticalPath.refl_source, pullback.lift_fst]
    rfl
  · change (VerticalPath.refl Z.proj ≫ VerticalPath.ends Z.proj) ≫ pullback.snd _ _ =
      pullback.lift _ _ _ ≫ pullback.snd _ _
    rw [Category.assoc, VerticalPath.ends_snd, VerticalPath.refl_target, pullback.lift_snd]
    rfl

variable {Y M A R : Prestack k}

/-- `A` consists of paths in `Y`, with their ends in the pairs `M` of points of `Y` and with the
constant paths. -/
structure IsPathObject (m₁ m₂ : M ⟶ Y) (L : A ⟶ M) (ι : Y ⟶ A) : Prop where
  /-- `M` are the pairs of points. -/
  isPullback : IsPullback (Hom.points m₁) (Hom.points m₂) Y.proj Y.proj
  /-- Paths can be transported along their ends. -/
  leftFibrations : leftFibrations (Hom.points L)
  /-- Paths are determined by their source. -/
  trivialFibrations : trivialFibrations (Hom.points (L ≫ m₁))
  /-- The source of a constant path. -/
  refl_source : ι ≫ L ≫ m₁ = 𝟙 Y
  /-- The target of a constant path. -/
  refl_target : ι ≫ L ≫ m₂ = 𝟙 Y

/-- The paths of a prestack. -/
theorem paths.isPathObject (Z : Prestack k) :
    IsPathObject (prod.fst Z Z) (prod.snd Z Z) (paths.ends Z) (paths.refl Z) where
  isPullback := IsPullback.of_hasPullback _ _
  leftFibrations := SSet.leftFibrations.leftFibrations_ends Z.property
  trivialFibrations := by
    change SSet.trivialFibrations (VerticalPath.ends Z.proj ≫ pullback.fst _ _)
    rw [VerticalPath.ends_fst]
    exact SSet.leftFibrations.rlp_monomorphisms_source Z.property
  refl_source := by rw [← Category.assoc, paths.refl_ends, prod.lift_fst]
  refl_target := by rw [← Category.assoc, paths.refl_ends, prod.lift_snd]

/-- **Maps out of an affine** into a left fibration, with a given value at an initial point. -/
theorem exists_hom_app_eq {f : A ⟶ M} (hf : SSet.leftFibrations (Hom.points f)) (g : R ⟶ M)
    {c : R.points _⦋0⦌} (hc : IsStronglyInitial c) (w : A.points _⦋0⦌)
    (hw : (Hom.points f).app _ w = (Hom.points g).app _ c) :
    ∃ h : R ⟶ A, h ≫ f = g ∧ (Hom.points h).app _ c = w := by
  obtain ⟨h, hh, hhc⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hf _ hc w hw
  have h' : h ≫ A.proj = R.proj := by
    rw [← Hom.points_proj f, ← Category.assoc, hh, Hom.points_proj]
  exact ⟨ObjectProperty.homMk (Over.homMk h h'),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hh), hhc⟩

/-- A point over an initial algebra is a map from the point. -/
theorem exists_point_app_eq {z : Y.points _⦋0⦌} (hz : IsStronglyInitial (Y.proj.app _ z)) :
    ∃ p : point k ⟶ Y, (Hom.points (toPoint Y ≫ p)).app _ z = z := by
  obtain ⟨g, hg, hgz⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property (𝟙 _) hz z
    rfl
  exact ⟨ObjectProperty.homMk (Over.homMk g hg), hgz⟩

variable {m₁ m₂ : M ⟶ Y} {L : A ⟶ M} {ι : Y ⟶ A}

/-- The pairs of a point and a variable point. -/
theorem IsPathObject.exists_pair (h : IsPathObject m₁ m₂ L ι) (p : point k ⟶ Y) :
    ∃ t : Y ⟶ M, t ≫ m₁ = toPoint Y ≫ p ∧ t ≫ m₂ = 𝟙 Y :=
  SatakeTheory.exists_hom_of_isPullback (f := toPoint Y) (g := toPoint Y) h.isPullback _ _
    ((comp_toPoint _).trans (comp_toPoint _).symm)

/-- **Paths from a point** have a universal one, the constant path. -/
theorem IsPathObject.exists_isStronglyInitial (h : IsPathObject m₁ m₂ L ι) {p : point k ⟶ Y}
    {t : Y ⟶ M} (ht₁ : t ≫ m₁ = toPoint Y ≫ p) (ht₂ : t ≫ m₂ = 𝟙 Y) {r : R ⟶ A} {s : R ⟶ Y}
    (sq : IsPullback (Hom.points r) (Hom.points s) (Hom.points L) (Hom.points t))
    {z : Y.points _⦋0⦌} (hz : IsStronglyInitial (Y.proj.app _ z))
    (hp : (Hom.points (toPoint Y ≫ p)).app _ z = z) :
    ∃ c : R.points _⦋0⦌, (Hom.points r).app _ c = (Hom.points ι).app _ z ∧
      (Hom.points s).app _ c = z ∧ IsStronglyInitial c := by
  have sq₁ : IsPullback (Hom.points t) (Hom.points (toPoint Y)) (Hom.points m₁) (Hom.points p) := by
    refine IsPullback.of_right ?_ (congrArg Hom.points ht₁) h.isPullback.flip
    have e₁ : Hom.points t ≫ Hom.points m₂ = 𝟙 _ := congrArg Hom.points ht₂
    have e₂ : Hom.points p ≫ Y.proj = 𝟙 _ := Over.w p.hom
    rw [e₁, e₂]
    exact IsPullback.id_horiz _
  have key {a b : Y ⟶ Y} (h : a = b) : (Hom.points a).app _ z = (Hom.points b).app _ z := h ▸ rfl
  obtain ⟨c, hr, hs⟩ := exists_app_of_isPullback sq ((Hom.points ι).app _ z) z
    (app_ext_of_isPullback h.isPullback ((key h.refl_source).trans (hp.symm.trans (key ht₁).symm))
      ((key h.refl_target).trans (key ht₂).symm))
  refine ⟨c, hr, hs, (isStronglyInitial_app_iff_of_trivialFibration
    (trivialFibrations_of_isPullback (sq.paste_vert sq₁) h.trivialFibrations) c).1 ?_⟩
  exact (congrArg (fun w => IsStronglyInitial (Y.proj.app _ w)) hs).mpr hz

section

variable {S : Set ((animatedAlgebras k) _⦋1⦌)}
  (hcomp : ∀ t : (animatedAlgebras k) _⦋2⦌, (animatedAlgebras k).δ 2 t ∈ S →
    (animatedAlgebras k).δ 0 t ∈ S → (animatedAlgebras k).δ 1 t ∈ S)
  (hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b), IsInvertibleEdge e → e.edge ∈ S)

include hcomp hinv

/-- **Base changes of affine left fibrations** of prestacks. -/
theorem isAffineMorphismWith_of_isPullback {P A B C : Prestack k} {g : A ⟶ C}
    (hg : SSet.leftFibrations (Hom.points g)) (h : IsAffineMorphismWith C.proj S (Hom.points g))
    {a : P ⟶ A} {f : P ⟶ B} {b : B ⟶ C}
    (sq : IsPullback (Hom.points a) (Hom.points f) (Hom.points g) (Hom.points b)) :
    IsAffineMorphismWith B.proj S (Hom.points f) := by
  have := animatedAlgebras.quasicategory k
  have hq (W : Prestack k) : Quasicategory W.points := quasicategory_of_leftFibrations W.property
  have := hq A
  have := hq B
  have := hq C
  have := hq P
  exact SatakeTheory.CoarseFunctor.isAffineMorphismWith_of_isPullback (F := 𝟙 _) hcomp hinv C.property
    B.property hg h ((Hom.points_proj b).trans (Category.comp_id _).symm) sq fun y =>
      ⟨_, _, altSlice.forget (SSet.const y), altSlice.forget _,
        altSlice.postcomp (Hom.points b) (SSet.const_comp _ _), _, altSlice.leftFibrations_forget _,
        altSlice.leftFibrations_forget _, altSlice.postcomp_forget _ _,
        SatakeTheory.CoarseFunctor.isEquivalence_slice_map b y,
        HomInitial.isStronglyInitial_identity y, SSet.yonedaEquiv_const y⟩

/-- **Points are affine** with the base changes of paths over their ends. -/
theorem IsPathObject.isAffineMorphismWith (h : IsPathObject m₁ m₂ L ι)
    (hL : IsAffineMorphismWith M.proj S (Hom.points L)) {E : Prestack k} {e : E ⟶ Y}
    (he : SSet.leftFibrations (Hom.points e)) {ε : E.points _⦋0⦌} (hε : IsStronglyInitial ε)
    (hb : IsStronglyInitial (E.proj.app _ ε)) : IsAffineMorphismWith Y.proj S (Hom.points e) := by
  have := animatedAlgebras.quasicategory k
  have hz : IsStronglyInitial (Y.proj.app _ ((Hom.points e).app _ ε)) := by
    have h : Y.proj.app _ ((Hom.points e).app _ ε) = E.proj.app _ ε :=
      congrArg (fun m => m.app _ ε) (Hom.points_proj e)
    rwa [h]
  obtain ⟨p, hp⟩ := exists_point_app_eq hz
  obtain ⟨t, ht₁, ht₂⟩ := h.exists_pair p
  have sq := (strictPullback.isPullback_points t L h.leftFibrations).flip
  obtain ⟨c, -, hc, hci⟩ := h.exists_isStronglyInitial ht₁ ht₂ sq hz hp
  have : Quasicategory (strictPullback t L h.leftFibrations).points :=
    quasicategory_of_leftFibrations (strictPullback t L h.leftFibrations).property
  exact IsAffineMorphismWith.of_isStronglyInitial hcomp hinv Y.property
    (isAffineMorphismWith_of_isPullback hcomp hinv h.leftFibrations hL sq)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq h.leftFibrations) he hci hε
    hc.symm

end

end DerivedGeometry.Prestack

end
