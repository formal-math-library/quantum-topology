import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Descent.ZariskiSite

/-!
# The rigidified Picard functor is the sum of its degree pieces

Let `(X, x)` be a pointed scheme over `B` whose rigidified Picard functor is a sheaf for open
covers. If each functor `Pic^d` is represented by a scheme `P d` and every class has, locally on
the base, one fibre degree, then the rigidified Picard functor is represented by `∐ P`.

## Main results

* `AlgebraicGeometry.HasFibreDegree.eq`: the fibre degree over a non-empty base is unique.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry

namespace Scheme.Modules

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

/-- An invertible module on an integral scheme has a non-zero section over some open. -/
lemma IsInvertible.exists_section_ne_zero {Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y]
    {L : Y.Modules}
    (hL : L.IsInvertible) : ∃ (U : Y.Opens) (s : Γ(L, U)), s ≠ 0 := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨V, hy, ⟨e⟩⟩ := hL y
  have : Nonempty (⊤ : V.toScheme.Opens) := ⟨⟨⟨y, hy⟩, trivial⟩⟩
  have : Nonempty V.toScheme := ⟨⟨y, hy⟩⟩
  let o : Γ(SheafOfModules.unit V.toScheme.ringCatSheaf, ⊤) := (1 : Γ(V.toScheme, ⊤))
  refine ⟨V.ι ''ᵁ ⊤, e.inv.app ⊤ o, fun h ↦ ?_⟩
  have h1 := ConcreteCategory.congr_hom
    (congrArg (fun φ : _ ⟶ _ ↦ Modules.Hom.app φ (⊤ : V.toScheme.Opens)) e.inv_hom_id) o
  have h0 : (1 : Γ(V.toScheme, ⊤)) = 0 := h1.symm.trans
    ((congrArg (e.hom.app ⊤) h).trans (map_zero (e.hom.app ⊤).hom))
  exact one_ne_zero h0

/-- The degree of a line bundle is unique. -/
lemma HasLineDegree.eq {Y : Scheme.{u}} {K : Type u} [Field K]
    {f : Y ⟶ Spec (CommRingCat.of K)} {L : Y.Modules} (hL : L.IsInvertible) {d d' : ℤ}
    (h : HasLineDegree f L d) (h' : HasLineDegree f L d') : d = d' := by
  obtain ⟨hi, _, -, hdeg⟩ := h
  obtain ⟨_, _, -, hdeg'⟩ := h'
  obtain ⟨U, s, hs⟩ := hL.exists_section_ne_zero
  exact (hdeg U s hs).symm.trans (hdeg' U s hs)

end Scheme.Modules

variable {B : Scheme.{u}} {X : Over B}

/-- The fibre degree over a non-empty base is unique. -/
theorem HasFibreDegree.eq {S : Over B} {L : (X ⊗ S).left.Modules} (hL : L.IsInvertible)
    (q : S.left) {d d' : ℤ} (h : HasFibreDegree L d) (h' : HasFibreDegree L d') : d = d' :=
  let s : Over.mk (S.left.fromSpecResidueField q ≫ S.hom) ⟶ S :=
    Over.homMk (S.left.fromSpecResidueField q) rfl
  Scheme.Modules.HasLineDegree.eq (hL.pullback _) (h (S.left.residueField q) _ s)
    (h' (S.left.residueField q) _ s)

end SatakeTheory.RankOne.AlgebraicGeometry

end
