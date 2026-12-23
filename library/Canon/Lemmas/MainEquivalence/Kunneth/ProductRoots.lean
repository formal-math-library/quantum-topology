import Canon.Lemmas.SatakeTheory.HeckeKernel.EndRoots

/-!
# Pairs of roots with a given product

Let the product of two lines be the pullback of a third. Two roots at one point are the same as a
root of the third line at its image, and a root of the first line at the point.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toProductRoots`: the root of the first line at a pair, with the
  product of the pair; it is full and faithful.
* `SatakeTheory.MainEquivalence.reachesPoints_toProductRoots`: it reaches every point.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  LanglandsSpectral TensorProduct SatakeTheory.HeckeKernel LanglandsTheory.BunPicard
open LanglandsStatement.rootPairs (fstRoot sndRoot pointIso homFst homSnd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {Y W : ClassicalPrestack k} {L M : StackLine Y}
  {L₀ : StackLine W} {F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso (L.tensor M) (L₀.pullback F))

/-- **A pair of roots** as a root of the first line at a point with a root of the product. -/
def toProductRoots : (rootPairs L M).toBasedCategory ⥤ᵇ
    (squareRootGerbe (L.pullback
      (fiberProductFst F (squareRootGerbeProj L₀)))).toBasedCategory where
  obj P :=
    { point :=
        { fst := (fstRoot P).point
          snd := productPoint F φ P
          iso := Iso.refl _
          isHomLift := IsHomLift.id (F.w_obj _) }
      root := (fstRoot P).root
      invertible := (fstRoot P).invertible
      square := (fstRoot P).square
      square_surjective := (fstRoot P).square_surjective }
  map ψ :=
    { point :=
        { fst := (homFst ψ).point
          snd := (productTo F φ).map ψ
          w := (Category.comp_id _).trans (Category.id_comp _).symm }
      root := (homFst ψ).root
      root_smul := (homFst ψ).root_smul
      span_range_root := (homFst ψ).span_range_root
      map_square := (homFst ψ).map_square }
  map_id P := SquareRootPoint.Hom.ext (FiberProductPoint.Hom.ext rfl ((productTo F φ).map_id P)) rfl
  map_comp f g := SquareRootPoint.Hom.ext
    (FiberProductPoint.Hom.ext rfl ((productTo F φ).map_comp f g)) rfl
  w := rfl

/-- It is faithful. -/
instance faithful_toProductRoots : (toProductRoots φ).toFunctor.Faithful where
  map_injective {P Q ψ ψ'} e := by
    have h := congrArg SquareRootPoint.Hom.point e
    have hr := congrArg SquareRootPoint.Hom.root e
    exact rootPairsHom_ext_fst (φ := φ) (SquareRootPoint.Hom.ext
      (congrArg FiberProductPoint.Hom.fst h) hr) (congrArg FiberProductPoint.Hom.snd h)

/-- It is full. -/
instance full_toProductRoots : (toProductRoots φ).toFunctor.Full where
  map_surjective {P Q} m := by
    let n : fstRoot P ⟶ fstRoot Q :=
      ⟨m.point.fst, m.root, m.root_smul, m.span_range_root, m.map_square⟩
    let m₁ : productPoint F φ P ⟶ productPoint F φ Q := m.point.snd
    have h : m₁.point = F.map n.point :=
      ((Category.comp_id _).symm.trans (m.point.w.trans (Category.id_comp _))).symm
    obtain ⟨ψ, hn, hψ⟩ := exists_rootPairsHom_fst (φ := φ) n m₁ h
    have hr := congrArg SquareRootPoint.Hom.root hn
    exact ⟨ψ, SquareRootPoint.Hom.ext
      (FiberProductPoint.Hom.ext (congrArg SquareRootPoint.Hom.point hn) hψ) hr⟩

/-- A root of the first line at a point with a root of the third line at its image. -/
def productRoot (Q : SquareRootPoint L) (ℓ : SquareRootPoint L₀) (i : F.obj Q.point ≅ ℓ.point)
    (hi : W.p.IsHomLift (𝟙 (Y.p.obj Q.point)) i.hom) :
    (squareRootGerbe (L.pullback (fiberProductFst F (squareRootGerbeProj L₀)))).obj where
  point := { fst := Q.point, snd := ℓ, iso := i, isHomLift := hi }
  root := Q.root
  invertible := Q.invertible
  square := Q.square
  square_surjective := Q.square_surjective

/-- **Every root of the first line at a point with a root of the third line comes from a pair.** -/
theorem reachesPoints_toProductRoots : ReachesPoints (toProductRoots φ) := by
  have key (Q : SquareRootPoint L) (ℓ : SquareRootPoint L₀) (i : F.obj Q.point ≅ ℓ.point)
      (hi : W.p.IsHomLift (𝟙 (Y.p.obj Q.point)) i.hom) :
      ∃ (P : (rootPairs L M).obj) (m : productRoot Q ℓ i hi ⟶ (toProductRoots φ).obj P),
        (squareRootGerbe _).p.IsHomLift (𝟙 (Y.p.obj Q.point)) m := by
    obtain ⟨P, rfl, m, hm⟩ := exists_rootPairs_fst (M := M) F φ Q ℓ i.inv
    have e : m.point = i.inv :=
      (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (F.map_id _).symm).trans hm)
    let j : fstRoot P ⟶ fstRoot P := 𝟙 _
    refine ⟨P, ⟨⟨𝟙 _, m, ?_⟩, j.root, j.root_smul, j.span_range_root, j.map_square⟩, ?_⟩
    · refine ((congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _)).trans ?_
      exact i.hom_inv_id.symm.trans (congrArg (i.hom ≫ ·) e.symm)
    · exact IsHomLift.of_fac' _ _ _ rfl rfl ((Y.p.map_id _).trans (by simp; rfl))
  exact reachesPoints_of_exists_hom fun z => key
    ⟨z.point.fst, z.root, z.invertible, z.square, z.square_surjective⟩ z.point.snd z.point.iso
      z.point.isHomLift

end SatakeTheory.MainEquivalence

end
