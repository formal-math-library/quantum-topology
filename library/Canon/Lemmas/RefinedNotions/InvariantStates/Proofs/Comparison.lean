/-
The invariant states of points are the vectors that the symmetries of their spheres fix.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.TwoEnds
import Canon.Lemmas.RefinedNotions.InvariantStates.Bent
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.FaceStates

/-!
# Invariant states as invariant vectors

The states of a point are vectors in the space of the sphere around it: those of solid balls with
the state on a coupon.  An arriving line is drawn as a leaving one with the dual object.  A
diffeomorphism of the sphere acts on this space by its mapping cylinder.  If only lines without
walls meet the point, a state is invariant exactly if its vector is fixed by all diffeomorphisms
that carry each line to a like one.

## Main definitions and results

* `RefinedNotions.InvariantStates.pointSphere`: the sphere around a point.
* `RefinedNotions.InvariantStates.likeMaps`: its maps that carry each line to a like one.
* `RefinedNotions.InvariantStates.pointState`: the vector of a state.
* `RefinedNotions.InvariantStates.isInvariant_iff_mem_invariantStates`: the comparison.
* `RefinedNotions.InvariantStates.isInvariant_iff_map_ball`: the action of mapping cylinders on the
  states of all points, also for lines where walls meet.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR Set Function
open BraidRep
open Braid.BraidGroup (toPerm)
open DefectTQFT (RTTheory fillingVector)
open DefectTQFT.RTDefect
open FarTopology.ConformalBlocks (SurfaceDecoration)
open FarTopology.ConformalBlocks.Skein BordismPresentation.ModularFunctor
open TensorCat (IsRibbon)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace RefinedNotions.InvariantStates

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A coevaluation detects the morphisms of its first object. -/
theorem eq_of_coevaluation {Y Y' W : C} [ExactPairing Y Y'] {f g : Y ⟶ W}
    (h : η_ Y Y' ≫ f ▷ Y' = η_ Y Y' ≫ g ▷ Y') : f = g := by
  have key (f : Y ⟶ W) :
      tensorRightHomEquiv (𝟙_ C) Y Y' W ((λ_ Y).hom ≫ f) = η_ Y Y' ≫ f ▷ Y' := by
    simp [tensorRightHomEquiv, unitors_equal]
  exact (cancel_epi _).1 ((tensorRightHomEquiv (𝟙_ C) Y Y' W).injective
    ((key f).trans (h.trans (key g).symm)))

/-- The left dual of an object of trivial twist has trivial twist. -/
theorem twist_leftDual [BraidedCategory C] [RightRigidCategory C] [LeftRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {X : C} (h : θ.hom.app X = 𝟙 X) :
    θ.hom.app (ᘁX : C) = 𝟙 (ᘁX : C) := by
  have e := comp_turn_whiskerRight hθ (η_ (ᘁX : C) X)
  rw [fullTurns_one, fullTurns_one, Iso.app_hom, Iso.app_hom, h] at e
  refine eq_of_coevaluation (Y := (ᘁX : C)) (Y' := X) (e.trans ?_)
  rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight]

end Twist

section Theory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  (Z : RTTheory k θ r)

include Z in
/-- The category of a theory has finite biproducts. -/
theorem hasFiniteBiproducts : Limits.HasFiniteBiproducts C := by
  obtain ⟨ab, rfl⟩ := Z.isModular.1.1.abelian
  exact Abelian.hasFiniteBiproducts

include Z in
/-- The category of a theory has an object other than the unit. -/
theorem exists_ne_unit : ∃ A : C, A ≠ 𝟙_ C := by
  have := Z.isModular.1.1
  have := TensorCat.IsFusion.simple_unit k C
  obtain ⟨ab, rfl⟩ := Z.isModular.1.1.abelian
  have := Abelian.hasZeroObject (C := C)
  obtain ⟨A, hA⟩ := Limits.HasZeroObject.zero (C := C)
  exact ⟨A, fun h => Simple.not_isZero (𝟙_ C) (h ▸ hA)⟩

end Theory

variable {ι : Type 1} {C : ι → Type 1}
  [∀ i, Category.{0} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct ℂ (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct ℂ fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {hd : IsEquator d left right back}

variable [LeftRigidCategory (regionProduct E d.regions).carrier]

variable (d) in
/-- The colours of the strands: the object of one that leaves and the dual object of one that
arrives. -/
abbrev strandColour (k : Fin (size d.marks)) : (regionProduct E d.regions).carrier :=
  endColour StrandLabel.obj (ends d k)

variable (d) in
/-- The **sphere around the point**: the boundary of a solid ball, with a point for every strand on
the equator of `d`. -/
abbrev pointSphere : DecoratedSurface (regionProduct E d.regions).carrier :=
  faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn (strandColour d))))

variable (d) in
/-- The maps of this sphere that carry every strand to a like one. -/
def likeMaps :
    Set ((pointSphere d).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (pointSphere d).surface.carrier) :=
  {f | ∀ i j : Fin (size d.marks), f (letterMark i (strandColour d i)).pt =
    (letterMark j (strandColour d j)).pt → ends d j = ends d i}

/-- The vector of the solid ball with the morphism `f` on a coupon. -/
def pointState {r : ℂ} (Z : RTTheory ℂ (regionProduct E d.regions).twist r)
    (M₀ : CGP.UnitBall.Model) (f : orderedTensor (fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) : Z.obj (pointSphere d) :=
  ballState Z M₀ (bentState d f ≫ eqToHom (orderedTensor_eq _))

/-- The standard sphere with a point for every strand on the equator of `d` and a transparent first
point, where the equator is cut. -/
abbrev strandModel (d : SphereDrawing P E) : MarkedSurface :=
  standardSphere (size d.marks + 1)

/-- The sphere with the colours of the strands. -/
abbrev strandSphere (δ : SurfaceDecoration (strandModel d)) :
    DecoratedSurface (regionProduct E d.regions).carrier :=
  colouredSphere δ (rowColour (strandColour d))

/-- `W` is the solid ball with the morphism `f` on a coupon.  Its boundary is parametrised by
`g`. -/
def IsBall (M₀ : CGP.UnitBall.Model) {δ : SurfaceDecoration (strandModel d)}
    (g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (strandModel d).surface.carrier)
    (f : orderedTensor (fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj)
    (W : DecoratedCobordism DecoratedSurface.empty (strandSphere δ)) : Prop :=
  ∃ K, K.IsMappingCylinder g ∧
    (drawnBall M₀ (couponDrawing (RibbonDiagramB.id (wordRow (rowWord (strandColour d))))
      ((bentState d f ≫ (rowIso (strandColour d)).hom) ≫
        eqToHom (obj_wordRow _).symm))).IsGluing K W

variable {r : ℂ} {Z : RTTheory ℂ (regionProduct E d.regions).twist r} {M₀ : CGP.UnitBall.Model}
  {δ : SurfaceDecoration (strandModel d)}

/-- The vector of a ball. -/
theorem fillingVector_eq {g} {f}
    {V : ∀ X : Fin (size d.marks) → (regionProduct E d.regions).carrier,
      (𝟙_ _ ⟶ orderedTensor X) → Z.obj (colouredSphere δ (rowColour X))}
    (hg : ∀ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary
        (wordRow (rowWord (strandColour d))))) (strandSphere δ), K.IsMappingCylinder g →
          ∀ u, V _ u = (Z.map K).hom (ballState Z M₀ (u ≫ (rowIso (strandColour d)).hom)))
    {W : DecoratedCobordism _ (strandSphere δ)} (hW : IsBall M₀ g f W) :
    fillingVector Z.map Z.unit W = V _ (bentState d f) := by
  obtain ⟨K, hK, hW⟩ := hW
  exact (congrArg (fun u => (Z.unit.hom ≫ u).hom (1 : ℂ))
    (Z.isGraphTQFT.1.map_comp _ K W hW)).trans (hg K hK _).symm

/-- Every morphism is on the coupon of a solid ball. -/
theorem exists_isBall {g}
    (hK : ∃ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary
      (wordRow (rowWord (strandColour d))))) (strandSphere δ), K.IsMappingCylinder g) (f) :
    ∃ W : DecoratedCobordism _ (strandSphere δ), IsBall M₀ g f W := by
  obtain ⟨K, hK⟩ := hK
  obtain ⟨W, hW⟩ := DecoratedCobordism.exists_isGluing _ K
  exact ⟨W, K, hK, hW⟩

/-- A morphism of the row that follows a braid without turns, after the strands are sent to copies
of one object. -/
theorem follows_comp_colourUpper {β : Braid.BraidGroup (size d.marks)} {t}
    (hs : ∀ k, ends d (toPerm _ β k) = ends d k) {U}
    (hU : Follows (regionProduct E d.regions).twist β t (strandColour d) (strandColour d) U)
    (ht : ∀ k, fullTurns (regionProduct E d.regions).twist (t k) (strandColour d k) = Iso.refl _)
    {Y : (regionProduct E d.regions).carrier}
    (y : ∀ l : Bool × StrandLabel P E d.regions, endColour StrandLabel.obj l ⟶ Y) :
    U ≫ colourUpper (fun k => y (ends d k)) =
      colourUpper (fun k => y (ends d k)) ≫ (rep Y _ β).hom := by
  have hy {l l' : Bool × StrandLabel P E d.regions} (h : l = l')
      (e : endColour StrandLabel.obj l = endColour StrandLabel.obj l') :
      eqToHom e ≫ y l' = y l := by
    subst h
    exact Category.id_comp _
  obtain ⟨h, hU⟩ := hU
  refine (hU Y fun k => y (ends d k)).trans
    (congrArg (fun u => colourUpper u ≫ (rep Y _ β).hom) (funext fun k => ?_))
  rw [ht k]
  exact (Category.id_comp _).trans (hy (hs k).symm _)

/-- Points where only lines without walls meet, on the standard sphere. -/
theorem isInvariant_iff_vector
    (hline : ∀ b i, ∃ y : {x : LineLabel P E // loopRegions x.region ⊆ d.regions},
      d.strand b i = .inl y ∧ y.1.size = 0)
    {V : ∀ X : Fin (size d.marks) → (regionProduct E d.regions).carrier,
      (𝟙_ _ ⟶ orderedTensor X) → Z.obj (colouredSphere δ (rowColour X))}
    (hV : ∀ X, Injective (V X)) (hA : ∀ φ β t, HasBraid φ β t → Acts Z δ V φ β t)
    (x : PointLabel hd) (like : HasLikeWalls d.around d.sphere d.strand) :
    x.IsInvariant like ↔ V _ (bentState d x.hom) ∈ invariantStates Z (strandSphere δ)
      {f | Morphism.IsMarkedDiffeo (strandModel d) (strandModel d) f ∧
        f (standardPoint (size d.marks + 1) 0) = standardPoint (size d.marks + 1) 0 ∧
        ∀ i j : Fin (size d.marks), f (standardPoint (size d.marks + 1) i.rev.succ) =
          standardPoint (size d.marks + 1) j.rev.succ → ends d j = ends d i} := by
  have := hasFiniteBiproducts Z
  have hθ (k) : (regionProduct E d.regions).twist.hom.app (strandColour d k) = 𝟙 _ := by
    obtain ⟨⟨b, i⟩, rfl⟩ := bijective_place.surjective k
    obtain ⟨y, hy, hy₀⟩ := hline b i
    have h := (eq_refl_of_isTurn hy hy₀ (isTurn_zero _)).2
    rw [strandColour, ends_place]
    cases b
    · exact twist_leftDual Z.isModular.1.2 h
    · exact h
  rw [isInvariant_iff_ends hline x like]
  have hX {β : Braid.BraidGroup (size d.marks)} (hs : ∀ k, ends d (toPerm _ β k) = ends d k) (k) :
      strandColour d k = strandColour d (toPerm _ β k) :=
    congrArg (endColour StrandLabel.obj) (hs k).symm
  refine ⟨?_, fun h β hs Y y => ?_⟩
  · rintro h f ⟨h₀, h₁, h₂⟩ H hH
    obtain ⟨β, t, hf⟩ := exists_hasBraid (φ := ⟨f, h₀⟩) h₁
    have hf := hA _ β t hf
    have hs (k) : ends d (toPerm _ β k) = ends d k := h₂ k _ (hf.strand k)
    obtain ⟨W, -, hf, hM⟩ := hf.map _ _ (hX hs)
    rw [hM H hH]
    exact congrArg (V _) (eq_of_colourUpper (endColour StrandLabel.obj) (s := ends d) fun Y y => by
      rw [Category.assoc, follows_comp_colourUpper hs hf fun k => fullTurns_eq_refl (hθ k) _,
        h β hs Y y])
  · obtain ⟨f, hf⟩ := exists_hasBraid_diffeo β 0
    have hf := hA f β 0 hf
    obtain ⟨W, -, hW, hM⟩ := hf.map _ _ (hX hs)
    obtain ⟨H, hH⟩ := exists_colouredCylinder (δ := δ) f hf.apply (rowColour_pointPerm (hX hs))
    have e := (hM H hH _).symm.trans (h f.1 ⟨f.2, hf.first, fun i j hij => ?_⟩ H hH)
    · rw [← follows_comp_colourUpper hs hW fun k => fullTurns_zero _ _, ← Category.assoc, hV _ e]
    · have hj : (toPerm _ β i).rev.succ = j.rev.succ :=
        (standardNumbering _).injective (Subtype.ext ((hf.strand i).symm.trans hij))
      rw [← Fin.rev_injective (Fin.succ_injective _ hj)]
      exact hs i

variable (Z M₀)

/-- **The invariant states of points where only lines without walls meet** are the vectors that all
maps of the sphere fix which carry lines to like ones. -/
theorem isInvariant_iff_mem_invariantStates
    (hline : ∀ b i, ∃ y : {x : LineLabel P E // loopRegions x.region ⊆ d.regions},
      d.strand b i = .inl y ∧ y.1.size = 0)
    (x : PointLabel hd) (like : HasLikeWalls d.around d.sphere d.strand) :
    x.IsInvariant like ↔
      pointState Z M₀ x.hom ∈ invariantStates Z (pointSphere d) (likeMaps d) := by
  let δ : SurfaceDecoration (strandModel d) := fun p => ⟨((strandModel d).ray p).someVector,
    ((strandModel d).ray p).someVector_ne_zero, ((strandModel d).ray p).someVector_ray⟩
  obtain ⟨V, hV, ⟨g, hg⟩, hA⟩ := exists_acts Z δ M₀
  obtain ⟨K, hK⟩ := (hg (strandColour d)).1
  rw [isInvariant_iff_vector hline hV hA x like, (hg _).2 K hK]
  exact ballState_mem_invariantStates_iff Z M₀ (exists_ne_unit Z) (fun X => (hg X).1)
    (like := fun i j => ends d j = ends d i) (fun i j => congrArg (endColour StrandLabel.obj)) hK _

variable (δ)

/-- **The formula of invariant states is the action of mapping cylinders**, also for lines where
walls meet.  A symmetry moves the strands like the braid `β` and turns them by coupons `ρ`.  The
state is invariant exactly if the mapping cylinders of the maps with this braid carry the ball with
the turned state to the ball with the state.  That these are, up to isotopy, all maps of the sphere
with its walls is cited, not proved. -/
theorem isInvariant_iff_map_ball :
    ∃ g, (∀ f, ∃ W : DecoratedCobordism _ (strandSphere δ), IsBall M₀ g f W) ∧
      ∀ (x : PointLabel hd) (like : HasLikeWalls d.around d.sphere d.strand),
        x.IsInvariant like ↔ ∀ β π r, IsSymmetry d.around back d.sphere d.strand β π r →
          ∀ ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj,
            (∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) →
              ∀ W W' : DecoratedCobordism _ (strandSphere δ), IsBall M₀ g x.hom W →
                IsBall M₀ g (orderedTensorHom (fun i => (ρ false i).inv) ≫ x.hom ≫
                  orderedTensorHom fun i => (ρ true i).hom) W' →
                ∀ f, HasBraid f β 0 →
                  ∀ H : DecoratedCobordism (strandSphere δ) (strandSphere δ),
                    H.IsMappingCylinder f.1 →
                      (Z.map H).hom (fillingVector Z.map Z.unit W') =
                        fillingVector Z.map Z.unit W := by
  have := hasFiniteBiproducts Z
  obtain ⟨V, hV, ⟨g, hg⟩, hA⟩ := exists_acts Z δ M₀
  refine ⟨g, exists_isBall (hg _).1, fun x like => ?_⟩
  rw [isInvariant_iff_bent]
  have hX {β π r} (hs : IsSymmetry d.around back d.sphere d.strand β π r) (k) :
      strandColour d k = strandColour d (toPerm _ β k) :=
    congrArg (endColour StrandLabel.obj) (ends_toPerm hs k).symm
  refine ⟨fun h β π r hs ρ hρ W W' hW hW' f hf H hH => ?_, fun h β π r hs ρ hρ Y y => ?_⟩
  · obtain ⟨U, -, hU, hM⟩ := (hA f β 0 hf).map _ _ (hX hs)
    rw [fillingVector_eq (hg _).2 hW, fillingVector_eq (hg _).2 hW', hM H hH]
    exact congrArg (V _) (eq_of_colourUpper (endColour StrandLabel.obj) (s := ends d) fun Y y => by
      rw [Category.assoc, follows_comp_colourUpper (ends_toPerm hs) hU fun k => fullTurns_zero _ _,
        h β π r hs ρ hρ Y y])
  · obtain ⟨f, hf⟩ := exists_hasBraid_diffeo β 0
    have hf' := hA f β 0 hf
    obtain ⟨U, -, hU, hM⟩ := hf'.map _ _ (hX hs)
    obtain ⟨H, hH⟩ := exists_colouredCylinder (δ := δ) f hf'.apply (rowColour_pointPerm (hX hs))
    obtain ⟨W, hW⟩ := exists_isBall (M₀ := M₀) (hg _).1 x.hom
    obtain ⟨W', hW'⟩ := exists_isBall (M₀ := M₀) (hg _).1
      (orderedTensorHom (fun i => (ρ false i).inv) ≫ x.hom ≫
        orderedTensorHom fun i => (ρ true i).hom)
    have e := h β π r hs ρ hρ W W' hW hW' f hf H hH
    rw [fillingVector_eq (hg _).2 hW, fillingVector_eq (hg _).2 hW', hM H hH] at e
    rw [← follows_comp_colourUpper (ends_toPerm hs) hU fun k => fullTurns_zero _ _,
      ← Category.assoc, hV _ e]

end RefinedNotions.InvariantStates
