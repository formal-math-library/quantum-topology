import Canon.Lemmas.MainEquivalence.RootRatio.ScalarMaps

/-!
# The scalar of a map of determinant lines in two frames

Let sections on the disc of two bundles that agree off the disc give bases of the classes modulo a
common lattice over every open of the base.  Then maps between the values of a determinant line at
the two bundles are scalars.

## Main definitions

* `MainEquivalence.RootRatio.IsFrame`: sections on the disc that are a basis modulo the lattice.
* `MainEquivalence.RootRatio.IsFrameScalar`: the scalar of a map in two frames.

## Main results

* `MainEquivalence.RootRatio.existsUnique_isFrameScalar`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)}
  (E : c.Side) {F G : c.Side} {V : FDComod.{u, u} k H} (M : ℕ) {p q : ℕ}

/-- The sections of the bundle of a side on the whole disc. -/
abbrev SideSections (F : c.Side) (V : FDComod.{u, u} k H) : Type u :=
  Γ(F.Q.associatedBundle V, (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1)

/-- The class over an open of the base of a section on the whole disc. -/
def frameClass (W : (testScheme R).left.affineOpens) (s : SideSections F V) :
    ClassModule c E F V M W :=
  classMk c E F V M W ((F.Q.associatedBundle V).res (discBase_mono (c := c) le_top) s)

/-- A basis of the classes over an open of the base is given by sections on the whole disc. -/
def IsClassBasis {W : (testScheme R).left.affineOpens} (v : Fin p → SideSections F V)
    (β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W)) : Prop :=
  ∀ i, β i = frameClass E M W (v i)

/-- **Sections on the disc that are a basis modulo the lattice** over every open of the base. -/
def IsFrame (v : Fin p → SideSections F V) : Prop :=
  ∀ W : (testScheme R).left.affineOpens,
    ∃ β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W),
      IsClassBasis E M v β

section Maps

variable {E} {M} {R' : CommAlgCat.{u} k} {ν : R ⟶ R'} {c' : DiscSquare H (X ⊗ testScheme R')}
  {h : DiscSquare.Hom (testHom ν) c c'} {E' F' : c'.Side} {gE : DiscSquare.Side.Hom h E E'}
  (gF : DiscSquare.Side.Hom h F F') {M' M₁ M₁' : ℕ}

variable (V) in
/-- The map of sections on the whole discs. -/
def sideSections : SideSections F V →+ SideSections F' V :=
  LanglandsSpectral.comparisonHom gF.q V (discBase_le h le_top)

/-- The sections on the disc are kept by the identity. -/
theorem sideSections_sideId (s : SideSections F V) : sideSections V (sideId F) s = s :=
  (comparisonHom_eq_res V rfl _ rfl (discBase_le (squareId c) le_top) le_rfl s).trans
    (Scheme.Modules.res_self _)

variable {gF} [IsSeparated X.hom] {hF : E.IsLattice F V M M₁} {hF' : E'.IsLattice F' V M' M₁'}
  (hgF : IsLatticeHom gE gF V hF hF') {U₀ U₁ : X.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤)
  {W : (testScheme R).left.affineOpens} {W' : (testScheme R').left.affineOpens}
  (hW : W'.1 ≤ (testHom ν).left ⁻¹ᵁ W.1)

/-- The map of classes is the map of sections on the whole discs. -/
theorem classMap_frameClass (s : SideSections F V) :
    classMap gE gF V hW hgF hcov (frameClass E M W s) =
      frameClass E' M' W' (sideSections V gF s) := by
  rw [frameClass, classMap_classMk, frameClass, sideSections, comparisonHom_res]
  exact congrArg _ (res_comparisonHom_le gF.q V _ _ s).symm

end Maps

variable {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)} (T : DiscTwist c g)

/-- A generator on the disc is its inverse image along the identity. -/
theorem DiscTwist.isPulledBack_squareId : T.IsPulledBack (squareId c) T := by
  have key : ∀ (U : X.left.Opens) (a : Γ(c.D.left, discOver c U)),
      discPull (squareId c) U a = a := fun U a => by
    show (𝟙 c.D.left : c.D.left ⟶ _).appLE _ _ _ a = a
    rw [Scheme.Modules.id_appLE]
    exact ConcreteCategory.congr_hom (c.D.left.presheaf.map_id _) a
  exact ⟨key _ _, key _ _⟩

/-- Resolutions restrict to smaller opens of the base. -/
theorem nonempty_res_of_le [Algebra.FiniteType k H] [IsSeparated X.hom]
    {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1)
    (b : _root_.DetCohomology.Res (repDiff V g (sidePoint F) W)) :
    Nonempty (_root_.DetCohomology.Res (repDiff V g (sidePoint F) W')) := by
  have hW : W'.1 ≤ (testHom (𝟙 R)).left ⁻¹ᵁ W.1 := by
    rw [PuncturedDiscData.testHom_id]
    exact h
  have := projective_side_box V F W (infOpen U₀ U₁)
  exact ⟨⟨_, _root_.DetCohomology.Approx.isQuis_mapAlong
    ((isBaseChangeMap_boxHom (sideId F) V hW U₀).prodMap
      (isBaseChangeMap_boxHom (sideId F) V hW U₁))
    (isBaseChangeMap_boxHom (sideId F) V hW (infOpen U₀ U₁)) (twistedDiff_boxHom (sideId F) V hW)
    b.2⟩⟩

variable [IsSeparated X.hom] (hcov : U₀.1 ⊔ U₁.1 = ⊤) {E M} {M₁ M₂ : ℕ}
  (hF : E.IsLattice F V M M₁) (hG : E.IsLattice G V M M₂)
  {L : StackLine (bunStack X (hopfGroup k H))} (ev : TwistedEval V g L)
  {v : Fin p → SideSections F V} {u : Fin q → SideSections G V}
  (a : L.module (sideObj F) →ₗ[R] L.module (sideObj G))

variable {T hcov hF hG ev a} in
/-- Scalars restrict to smaller opens of the base. -/
theorem IsScalarAt.res [Algebra.FiniteType k H] {W W' : (testScheme R).left.affineOpens}
    (h : W'.1 ≤ W.1) (b : _root_.DetCohomology.Res (repDiff V g (sidePoint F) W))
    {β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W)}
    {β' : Basis (Fin q) Γ((testScheme R).left, W.1) (ClassModule c E G V M W)}
    {γ : Basis (Fin p) Γ((testScheme R).left, W'.1) (ClassModule c E F V M W')}
    {γ' : Basis (Fin q) Γ((testScheme R).left, W'.1) (ClassModule c E G V M W')}
    (hβ : IsClassBasis E M v β) (hβ' : IsClassBasis E M u β') (hγ : IsClassBasis E M v γ)
    (hγ' : IsClassBasis E M u γ') {s : Γ((testScheme R).left, W.1)}
    (hs : IsScalarAt T hcov hF hG ev β β' a s) :
    IsScalarAt T hcov hF hG ev γ γ' a ((testScheme R).left.presheaf.map (homOfLE h).op s) := by
  have hW : W'.1 ≤ (testHom (𝟙 R)).left ⁻¹ᵁ W.1 := by
    rw [PuncturedDiscData.testHom_id]
    exact h
  rw [← appLE_testHom_id hW h]
  refine hs.map T.isPulledBack_squareId hcov (isLatticeHom_sideId hF) (isLatticeHom_sideId hG) hW ev
    b (fun i => ?_) (fun i => ?_) (carries_sideId a)
  · rw [hγ i, hβ i, classMap_frameClass, sideSections_sideId]
  · rw [hγ' i, hβ' i, classMap_frameClass, sideSections_sideId]

variable (v u) in
/-- **The scalar of a map of the values of a line in two frames.** -/
def IsFrameScalar (t : R) : Prop :=
  ∀ (W : (testScheme R).left.affineOpens)
    (β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W))
    (β' : Basis (Fin q) Γ((testScheme R).left, W.1) (ClassModule c E G V M W)),
    IsClassBasis E M v β → IsClassBasis E M u β' →
      IsScalarAt T hcov hF hG ev β β' a (openParam R W t)

/-- **A map of values has exactly one scalar** in two frames. -/
theorem existsUnique_isFrameScalar [Algebra.FiniteType k H] (hv : IsFrame E M v)
    (hu : IsFrame E M u) : ∃! t, IsFrameScalar T hcov hF hG ev v u a t := by
  choose W hxW b using ev.hasRes (sidePoint F)
  choose β hβ using hv
  choose β' hβ' using hu
  choose s hs hs' using fun x => existsUnique_isScalarAt T hcov hF hG ev (β (W x)) (β' (W x)) a
    (b x).some
  obtain ⟨t, ht⟩ := exists_openParam_eq W hxW s fun x y Z h₁ h₂ => by
    obtain ⟨b'⟩ := nonempty_res_of_le h₁ (b x).some
    exact (existsUnique_isScalarAt T hcov hF hG ev (β Z) (β' Z) a b').unique
      ((hs x).res h₁ (b x).some (hβ _) (hβ' _) (hβ Z) (hβ' Z))
      ((hs y).res h₂ (b y).some (hβ _) (hβ' _) (hβ Z) (hβ' Z))
  refine ⟨t, fun Z γ γ' hγ hγ' => ?_, fun t' ht' => ?_⟩
  · rcases isEmpty_or_nonempty (_root_.DetCohomology.Res (twistedLatticeDiff E V M Z g)) with
      hr | ⟨⟨r⟩⟩
    · exact fun x => Subtype.ext (funext fun r => hr.elim r)
    let bZ := extendRes (twistedClasses T hcov hF) γ r
    obtain ⟨z, hz, -⟩ := existsUnique_isScalarAt T hcov hF hG ev γ γ' a bZ
    suffices e : openParam R Z t = z from e ▸ hz
    refine sub_eq_zero.1 (eq_zero_of_forall_res fun x hx => ?_)
    obtain ⟨Y, hxY, hY⟩ := exists_affine_le (W := Z.1 ⊓ (W x).1) (x := x) ⟨hx, hxW x⟩
    have h₁ : Y.1 ≤ Z.1 := hY.trans inf_le_left
    have h₂ : Y.1 ≤ (W x).1 := hY.trans inf_le_right
    refine ⟨Y, h₁, hxY, ?_⟩
    obtain ⟨b'⟩ := nonempty_res_of_le h₁ bZ
    have e := (existsUnique_isScalarAt T hcov hF hG ev (β Y) (β' Y) a b').unique
      (hz.res h₁ bZ hγ hγ' (hβ Y) (hβ' Y)) ((hs x).res h₂ (b x).some (hβ _) (hβ' _) (hβ Y) (hβ' Y))
    rw [map_sub, e, ← ht x, res_openParam, res_openParam, sub_self]
  · refine sub_eq_zero.1 (eq_zero_of_openParam_eq_zero W (fun x => ⟨x, hxW x⟩) fun x => ?_)
    rw [map_sub, ht x, hs' x _ (ht' (W x) _ _ (hβ _) (hβ' _)), sub_self]

end MainEquivalence.RootRatio

end
