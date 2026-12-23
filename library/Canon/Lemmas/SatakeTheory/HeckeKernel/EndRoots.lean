import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.SatakeTheory.HeckeKernel.FirstRoots
import Canon.Lemmas.SatakeTheory.HeckeKernel.ImageRoots

/-!
# Roots of a line at both ends of a correspondence

Let two morphisms of prestacks have inverse images of a line whose ratio is a second line.  A root
of the first inverse image and one of the ratio at a point are the same as roots of the line at
both images of the point.

## Main definitions

* `SatakeTheory.HeckeKernel.endRoots`: the points with roots at both images.
* `SatakeTheory.HeckeKernel.toEndRoots`: the morphism from the pairs of roots, which is full,
  faithful and reaches every point.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory.BunPicard
open LanglandsStatement.rootPairs (fstRoot sndRoot homFst)

noncomputable section

namespace SatakeTheory.HeckeKernel

variable {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k}

/-- Morphisms out of the points over identities reach them too. -/
theorem reachesPoints_of_exists_hom {F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (h : ∀ z : Z.obj, ∃ (y : Y.obj) (φ : z ⟶ F.obj y), Z.p.IsHomLift (𝟙 (Z.p.obj z)) φ) :
    ReachesPoints F := fun z => by
  obtain ⟨y, φ, hφ⟩ := h z
  have := isIso_of_isHomLift_id Z φ (R := Z.p.obj z)
  exact ⟨y, inv φ, IsHomLift.lift_id_inv_isIso Z.p _ φ⟩

variable (s t : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (L : StackLine Z)

/-- The points with a root of the line at each of their two images. -/
abbrev endRoots : ClassicalPrestack k :=
  ClassicalPrestack.fiberProduct
    ((ClassicalPrestack.fiberProductFst t (squareRootGerbeProj L)).comp s) (squareRootGerbeProj L)

variable {s t L} {M : StackLine Y} (φ : StackLine.Iso ((L.pullback s).tensor M) (L.pullback t))

/-- **A root of the first inverse image and one of the ratio give roots at both images.** -/
def toEndRoots : (rootPairs (L.pullback s) M).toBasedCategory ⥤ᵇ
    (endRoots s t L).toBasedCategory where
  obj P :=
    { fst :=
        { fst := (fstRoot P).point
          snd := productPoint t φ P
          iso := Iso.refl _
          isHomLift := IsHomLift.id (t.w_obj _) }
      snd := SquareRootPoint.image s (StackLine.Iso.refl _) (fstRoot P)
      iso := Iso.refl _
      isHomLift := IsHomLift.id (s.w_obj _) }
  map ψ :=
    { fst :=
        { fst := (homFst ψ).point
          snd := (productTo t φ).map ψ
          w := (Category.comp_id _).trans (Category.id_comp _).symm }
      snd := SquareRootPoint.imageMap s (StackLine.Iso.refl _) (homFst ψ)
      w := (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id P := ClassicalPrestack.FiberProductPoint.Hom.ext
    (ClassicalPrestack.FiberProductPoint.Hom.ext rfl ((productTo t φ).map_id P))
    ((squareRootGerbeMap s (StackLine.Iso.refl _)).map_id (fstRoot P))
  map_comp f g := ClassicalPrestack.FiberProductPoint.Hom.ext
    (ClassicalPrestack.FiberProductPoint.Hom.ext rfl ((productTo t φ).map_comp f g))
    ((squareRootGerbeMap s (StackLine.Iso.refl _)).map_comp (homFst f) (homFst g))
  w := rfl

/-- It is faithful. -/
instance faithful_toEndRoots : (toEndRoots φ).toFunctor.Faithful where
  map_injective {P Q ψ ψ'} e := by
    have h := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e
    have h₀ : SquareRootPoint.imageMap s (StackLine.Iso.refl _) (homFst ψ) =
        SquareRootPoint.imageMap s (StackLine.Iso.refl _) (homFst ψ') :=
      congrArg ClassicalPrestack.FiberProductPoint.Hom.snd e
    have h₁ := congrArg SquareRootPoint.Hom.root h₀
    refine rootPairsHom_ext_fst (φ := φ) (SquareRootPoint.Hom.ext
      (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst h) ?_)
      (congrArg ClassicalPrestack.FiberProductPoint.Hom.snd h)
    exact h₁

/-- It is full. -/
instance full_toEndRoots : (toEndRoots φ).toFunctor.Full where
  map_surjective {P Q} m := by
    let χ : (fstRoot P).point ⟶ (fstRoot Q).point := m.fst.fst
    let m₁ : productPoint t φ P ⟶ productPoint t φ Q := m.fst.snd
    let m₀ : SquareRootPoint.image s (StackLine.Iso.refl _) (fstRoot P) ⟶
      SquareRootPoint.image s (StackLine.Iso.refl _) (fstRoot Q) := m.snd
    have h₁ : m₁.point = t.map χ :=
      ((Category.comp_id _).symm.trans (m.fst.w.trans (Category.id_comp _))).symm
    have h₀ : m₀.point = s.map χ :=
      ((Category.comp_id _).symm.trans (m.w.trans (Category.id_comp _))).symm
    obtain ⟨n, hn, hn'⟩ := exists_imageMap s (StackLine.Iso.refl _) χ m₀ h₀
    obtain ⟨ψ, rfl, hψ⟩ := exists_rootPairsHom_fst (φ := φ) n m₁ (h₁.trans (congrArg _ hn.symm))
    exact ⟨ψ, ClassicalPrestack.FiberProductPoint.Hom.ext
      (ClassicalPrestack.FiberProductPoint.Hom.ext hn hψ) hn'⟩

/-- **It reaches every point.** -/
theorem reachesPoints_toEndRoots : ReachesPoints (toEndRoots φ) :=
  reachesPoints_of_exists_hom fun w => by
    obtain ⟨⟨y, δ, i₁, h₁⟩, γ, i₀, h₀⟩ := w
    change s.obj y ≅ (γ : SquareRootPoint L).point at i₀
    change t.obj y ≅ (δ : SquareRootPoint L).point at i₁
    obtain ⟨α, rfl, m₀, hm₀⟩ := exists_hom_image s (StackLine.Iso.refl _) γ y i₀.inv
    obtain ⟨P, rfl, m₁, hm₁⟩ := exists_rootPairs_fst t φ α δ i₁.inv
    have e₀ : m₀.point = i₀.inv :=
      (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (s.map_id _).symm).trans hm₀)
    have e₁ : m₁.point = i₁.inv :=
      (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (t.map_id _).symm).trans hm₁)
    refine ⟨P, ⟨⟨𝟙 _, m₁, ?_⟩, m₀, ?_⟩, ?_⟩
    · refine ((congrArg (· ≫ _) (t.map_id _)).trans (Category.id_comp _)).trans ?_
      exact (i₁.hom_inv_id.symm.trans (congrArg (i₁.hom ≫ ·) e₁.symm))
    · refine ((congrArg (· ≫ _) (s.map_id _)).trans (Category.id_comp _)).trans ?_
      exact (i₀.hom_inv_id.symm.trans (congrArg (i₀.hom ≫ ·) e₀.symm))
    · exact IsHomLift.of_fac' _ _ _ rfl rfl ((Y.p.map_id _).trans (by simp; rfl))

end SatakeTheory.HeckeKernel

end
