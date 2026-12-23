import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting

/-!
# Square roots of a line along thickenings

Square roots of a line on a prestack in groupoids and their isomorphisms lift uniquely along
thickenings.  So gerbes of square roots inherit lifting properties.

## Main results

* `DerivedGeometry.ClassicalPrestack.isFormallySmooth_squareRootGerbeProj`
* `DerivedGeometry.ClassicalPrestack.IsFormallySmooth.squareRootGerbeMap`
* `DerivedGeometry.ClassicalPrestack.IsDetermined.squareRootGerbeMap`
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement SatakeTheory.CoarseFunctor.Presentation

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X Y E : ClassicalPrestack k} (L : StackLine X)

/-- **Square roots lift along thickenings.** -/
theorem isFormallySmooth_squareRootGerbeProj : IsFormallySmooth (squareRootGerbeProj L) := by
  intro w₀ x p hp
  obtain ⟨N, hN, sq, hs, q, hq⟩ := exists_root_of_thickening w₀ p hp.1 hp.2
  exact ⟨⟨x, N, hN, sq, hs⟩, q, Iso.refl _, (Category.id_comp p).trans hq.symm⟩

variable {L} [CharZero k]

/-- **Isomorphisms of square roots lift along thickenings.** -/
theorem exists_root_iso {a b c : (squareRootGerbe L).obj} (f : a ⟶ c) (g : b ⟶ c)
    (hf : IsThickening ((squareRootGerbe L).p.map f))
    (i : (squareRootGerbeProj L).obj a ≅ (squareRootGerbeProj L).obj b)
    (hi : i.hom ≫ (squareRootGerbeProj L).map g = (squareRootGerbeProj L).map f) :
    ∃ j : a ≅ b, (squareRootGerbeProj L).map j.hom = i.hom ∧ j.hom ≫ g = f := by
  have hg : IsThickening (X.p.map ((squareRootGerbeProj L).map g)) := by
    rw [← isThickening_iso_comp_iff (X.p.mapIso i), Functor.mapIso_hom, ← Functor.map_comp, hi]
    exact hf
  obtain ⟨j, ⟨hj, hjg⟩, -⟩ := existsUnique_root_lift (isUnit_iff_ne_zero.2 two_ne_zero) g hg.1 hg.2
    i.hom f hi
  have : IsIso ((squareRootGerbe L).p.map j) := by
    change IsIso (X.p.map j.point)
    exact hj ▸ (X.p.mapIso i).isIso_hom
  have := isIso_of_isIso_map j
  exact ⟨asIso j, hj, hjg⟩

/-- Isomorphisms of square roots with another point lift along thickenings. -/
theorem exists_root_prod_iso {a b c : ((squareRootGerbe L).prod E).obj} (f : a ⟶ c) (g : b ⟶ c)
    (hf : IsThickening (((squareRootGerbe L).prod E).p.map f))
    (i : (squareRootGerbeProj L).obj a.fst ≅ (squareRootGerbeProj L).obj b.fst) (j : a.snd ⟶ b.snd)
    (hij : X.p.map i.hom ≫ b.iso.hom = a.iso.hom ≫ E.p.map j)
    (hi : i.hom ≫ (squareRootGerbeProj L).map g.fst = (squareRootGerbeProj L).map f.fst)
    (hj : j ≫ g.snd = f.snd) : ∃ l : a ≅ b, l.hom.snd = j ∧ l.hom ≫ g = f := by
  obtain ⟨l, hl, hlg⟩ := exists_root_iso f.fst g.fst hf i hi
  let m : a ⟶ b := ⟨l.hom, j, (congrArg (X.p.map · ≫ b.iso.hom) hl).trans hij⟩
  have : IsIso (((squareRootGerbe L).prod E).p.map m) := ((squareRootGerbe L).p.mapIso l).isIso_hom
  have := isIso_of_isIso_map m
  exact ⟨asIso m, rfl, FiberProductPoint.Hom.ext hlg hj⟩

variable (L) {F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {r : Y.toBasedCategory ⥤ᵇ E.toBasedCategory}

/-- **Gerbes of square roots inherit lifts along thickenings.** -/
theorem IsFormallySmooth.squareRootGerbeMap (h : IsFormallySmooth (prodLift F r)) :
    IsFormallySmooth (prodLift (LanglandsStatement.squareRootGerbeMap F
      (StackLine.Iso.refl (L.pullback F))) ((squareRootGerbeProj _).comp r)) := by
  intro w₀ x p hp
  let p' : (⟨x.fst.point, x.snd, x.iso, x.isHomLift⟩ : (X.prod E).obj) ⟶
    (prodLift F r).obj w₀.point := ⟨p.fst.point, p.snd, p.w⟩
  obtain ⟨y, f, j, hj⟩ := h p' hp
  have hf : IsThickening (Y.p.map f) := by
    rw [← isThickening_map_iff (prodLift F r), ← hj]
    exact (congrArg IsThickening ((X.prod E).p.map_comp j.hom p')).mpr
      ((isThickening_iso_comp_iff ((X.prod E).p.mapIso j) _).2 hp)
  obtain ⟨N, hN, sq, hs, q, rfl⟩ := exists_root_of_thickening w₀ f hf.1 hf.2
  let G := prodLift (LanglandsStatement.squareRootGerbeMap F (StackLine.Iso.refl (L.pullback F)))
    ((squareRootGerbeProj _).comp r)
  obtain ⟨l, -, hl⟩ := exists_root_prod_iso (G.map q) p ((isThickening_map_iff G q).2 hf)
    ((fiberProductFst X.toFinal E.toFinal).mapIso j) j.hom.snd j.hom.w
    (congrArg FiberProductPoint.Hom.fst hj) (congrArg FiberProductPoint.Hom.snd hj)
  exact ⟨_, q, l, hl⟩

/-- **Gerbes of square roots inherit infinitesimal determination.** -/
theorem IsDetermined.squareRootGerbeMap (h : IsDetermined F r) :
    IsDetermined (LanglandsStatement.squareRootGerbeMap F (StackLine.Iso.refl (L.pullback F)))
      ((squareRootGerbeProj _).comp r) := by
  intro w₀ w₁ w₂ f₁ f₂ i hi hf
  obtain ⟨j, hj, hj'⟩ := h f₁.point f₂.point i hi hf
  let G := prodLift (LanglandsStatement.squareRootGerbeMap F (StackLine.Iso.refl (L.pullback F)))
    ((squareRootGerbeProj _).comp r)
  obtain ⟨l, hl, hl'⟩ := exists_root_prod_iso (G.map f₁) (G.map f₂)
    ((isThickening_map_iff G f₁).2 hf) ((fiberProductFst X.toFinal E.toFinal).mapIso j) j.hom.snd
    j.hom.w (congrArg FiberProductPoint.Hom.fst hj') (congrArg FiberProductPoint.Hom.snd hj')
  exact ⟨l, hl.trans hj, hl'⟩

end DerivedGeometry.ClassicalPrestack

end
