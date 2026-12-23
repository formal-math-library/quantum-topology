import Canon.Lemmas.MainEquivalence.Isogeny.BundleMaps
import Canon.Lemmas.MainEquivalence.Lines.Generators
import Canon.Lemmas.MainEquivalence.Torsors.TorsorPairs

/-!
# Lines at products of bundles with a given bundle

Let a line on the stack of bundles of a product of two groups be the product of the inverse images
of lines for the factors, and let the second line have a generator at a given bundle.  Then the
value of the line at the product of a bundle of the first group with the given one is that of the
first line.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.PairMaps.pullback`: inverse images of products of torsors.
* `MainEquivalence.BundlePair`: products of bundles with a given bundle.
* `MainEquivalence.BundlePair.line`: the comparison of the values of the lines.

## Main results

* `MainEquivalence.BundlePair.map_line`: it commutes with maps of bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori Opposite

namespace AlgebraicGeometry.SchemeTorsor.PairMaps

variable {B : Scheme.{u}} {G G₁ G₂ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂] {Y U Z : Over B}
  {π₁ : G ⟶ G₁} {π₂ : G ⟶ G₂} {F : SchemeTorsor G Y} {E : SchemeTorsor G₁ Y}
  {P : SchemeTorsor G₂ Z} {y : Y ⟶ Z}

/-- **The inverse image of a product** of torsors. -/
def pullback (T : PairMaps π₁ π₂ F E P y) (j : U ⟶ Y) {z : U ⟶ Z} (h : j ≫ y = z) :
    PairMaps π₁ π₂ (F.pullback j) (E.pullback j) P z :=
  have w : (F.pullbackFst j ≫ T.left) ≫ E.proj = (F.pullback j).proj ≫ j := by
    rw [Category.assoc, T.left_proj, pullbackFst_proj]
  have h₁ : (E.isPullback_pullbackFst j).lift _ _ w ≫ E.pullbackFst j = F.pullbackFst j ≫ T.left :=
    IsPullback.lift_fst _ _ _ w
  have h₂ : (E.isPullback_pullbackFst j).lift _ _ w ≫ (E.pullback j).proj = (F.pullback j).proj :=
    IsPullback.lift_snd _ _ _ w
  { left := (E.isPullback_pullbackFst j).lift _ _ w
    right := F.pullbackFst j ≫ T.right
    left_proj := h₂
    right_proj := by rw [Category.assoc, T.right_proj, pullbackFst_proj_assoc, h]
    act_left := by
      apply (E.isPullback_pullbackFst j).hom_ext
      · rw [Category.assoc, h₁, ← Category.assoc, F.act_pullbackFst, Category.assoc, T.act_left,
          Category.assoc, E.act_pullbackFst]
        simp [comp_lift_assoc, h₁]
      · rw [Category.assoc, h₂, (F.pullback j).act_proj, Category.assoc, (E.pullback j).act_proj,
          lift_fst_assoc, Category.assoc, h₂]
    act_right := by
      rw [← Category.assoc, F.act_pullbackFst, Category.assoc, T.act_right]
      simp }

end AlgebraicGeometry.SchemeTorsor.PairMaps

namespace MainEquivalence

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  {X : Over (Spec (CommRingCat.of k))} {R A A' : CommAlgCat.{u} k}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)} {a : R ⟶ A} {a' : R ⟶ A'}
  {E : SchemeTorsor (hopfGroup k H₁) (X ⊗ testScheme A)}
  {E' : SchemeTorsor (hopfGroup k H₁) (X ⊗ testScheme A')}
  {F : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
  {F' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A')}

variable (φ₁ φ₂ P a E F) in
/-- The maps from a bundle to the factors of a product with a given bundle. -/
abbrev BundlePair :=
  PairMaps (G := hopfGroup k H) (G₁ := hopfGroup k H₁) (G₂ := hopfGroup k H₂)
    (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) F E P (X ◁ testHom a)

namespace BundlePair

variable (T : BundlePair φ₁ φ₂ P a E F) (T' : BundlePair φ₁ φ₂ P a' E' F')

/-- The map to the first factor. -/
def toLeft : TorsorMapAlong φ₁ F E :=
  ⟨T.left, T.left_proj, T.act_left⟩

variable [Algebra.FiniteType k H₂]

include T in
/-- The second component factors through the image of the bundle. -/
theorem exists_toRight : ∃ m : MapOver (X ◁ testHom a)
    (BunPoint.torsor ((bunHopfMap X φ₂).obj (⟨A, F⟩ : BunPoint X (hopfGroup k H)))) P,
      (toBunImage φ₂ (⟨A, F⟩ : BunPoint X (hopfGroup k H))).hom ≫ m.hom = T.right := by
  let t := toBunImage φ₂ (⟨A, F⟩ : BunPoint X (hopfGroup k H))
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H))
    t.hom t.hom_proj t.act_hom T.right T.right_proj T.act_right
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁⟩

/-- The map to the second factor, as a map of bundles. -/
def toRight : (⟨R, P⟩ : BunPoint X (hopfGroup k H₂)) ⟶
    (bunHopfMap X φ₂).obj (⟨A, F⟩ : BunPoint X (hopfGroup k H)) where
  map := a
  torsor := T.exists_toRight.choose

/-- On the bundle it is the second component. -/
theorem hom_toRight : (toBunImage φ₂ (⟨A, F⟩ : BunPoint X (hopfGroup k H))).hom ≫
    (BunPoint.Hom.torsor T.toRight).hom = T.right :=
  T.exists_toRight.choose_spec

variable {T T'} {b : A ⟶ A'} (g : MapOver (X ◁ testHom b) F' F) (m : MapOver (X ◁ testHom b) E' E)

/-- Maps of products over the second factor. -/
theorem toRight_comp (h : a ≫ b = a') (h' : g.hom ≫ T.right = T'.right) :
    T.toRight ≫ (bunHopfMap X φ₂).map (⟨b, g⟩ : BunPoint.Hom (⟨A, F⟩ : BunPoint X (hopfGroup k H))
      ⟨A', F'⟩) = T'.toRight := by
  let f : (⟨A, F⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨A', F'⟩ := ⟨b, g⟩
  refine BunPoint.Hom.ext h (hom_ext_along (toBunImage φ₂ ⟨A', F'⟩)
    (m := BunPoint.Hom.torsor (T.toRight ≫ (bunHopfMap X φ₂).map f))
    (n := BunPoint.Hom.torsor T'.toRight) ?_)
  rw [T'.hom_toRight, ← h', ← T.hom_toRight]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (BunPoint.Hom.torsor T.toRight).hom)
    (toBunImage_map (φ := φ₂) f)).trans (Category.assoc _ _ _))

variable [Algebra.FiniteType k H₁] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))} {L : StackLine (bunStack X (hopfGroup k H))}
  (i : StackLine.Iso ((L₁.pullback (bunHopfMap X φ₁)).tensor (L₂.pullback (bunHopfMap X φ₂))) L)
  {s : bunLine L₂ ⟨R, P⟩} (hs : Submodule.span R {s} = ⊤)

variable (T) in
/-- **The line at a product with a given bundle.** -/
def line : bunLine L₁ ⟨A, E⟩ ≃ₗ[A] bunLine L ⟨A, F⟩ :=
  let e : bunLine (L₁.pullback (bunHopfMap X φ₁)) ⟨A, F⟩ ≃ₗ[A] bunLine L ⟨A, F⟩ :=
    StackLine.alongGenerator i hs T.toRight
  (lineAlong (P := ⟨A, F⟩) (.refl _) T.toLeft).symm.trans e

/-- It commutes with maps of bundles. -/
theorem map_line (h : a ≫ b = a') (h₁ : g.hom ≫ T.left = T'.left ≫ m.hom)
    (h₂ : g.hom ≫ T.right = T'.right) (x : bunLine L₁ ⟨A, E⟩) :
    L.map (⟨b, g⟩ : BunPoint.Hom (⟨A, F⟩ : BunPoint X (hopfGroup k H)) ⟨A', F'⟩) (T.line i hs x) =
      T'.line i hs (L₁.map (⟨b, m⟩ : BunPoint.Hom (⟨A, E⟩ : BunPoint X (hopfGroup k H₁)) ⟨A', E'⟩)
        x) := by
  let f : BunPoint.Hom (⟨A, F⟩ : BunPoint X (hopfGroup k H)) ⟨A', F'⟩ := ⟨b, g⟩
  obtain rfl : mapAlong T'.toLeft T.toLeft g = m :=
    MapOver.ext (hom_ext_along T'.toLeft ((hom_mapAlong _ _ _).trans h₁))
  refine (StackLine.map_alongGenerator i hs f (toRight_comp g h h₂) _).trans
    (congrArg _ ((LinearEquiv.eq_symm_apply _).2 ((map_lineAlong (P := ⟨A, F⟩) (P' := ⟨A', F'⟩) _
      T.toLeft T'.toLeft f _).symm.trans
        (congrArg (L₁.map (bunMapAlong (P := ⟨A, F⟩) (P' := ⟨A', F'⟩) T.toLeft T'.toLeft f)) ?_))))
  exact LinearEquiv.apply_symm_apply _ x

end BundlePair

end MainEquivalence

end
