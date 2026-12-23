/-
The vanishing of a tower over runs below the diagonal of bidegrees.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RunValues

/-!
# Towers over runs below the diagonal

An exact functor of cohomology that vanishes on the pieces of a split tower vanishes on the complex
that the tower filters.  The runs of a tower whose degree parts span are pure, one piece in each
height, so the filtered complex has nothing of negative height.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.isZero_value_of_pieces`
* `KernelCalculus.KhovanovStudies.KernelModels.isZero_pointPiece_of_lt`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram DerivedCategory

open CautisKamnitzer KernelCalculus.CautisKamnitzer

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

universe w' v u u' v'

/-- A functor of cohomology that vanishes on the pieces of a tower vanishes on the filtered
complex. -/
theorem isZero_value_of_pieces {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w'} C] {ι : Type} [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ}
    (T : FloerLinks.SplitTower ι ht B) {K : Type u'} [CommRing K] (E : C ⥤ ModuleCat.{v'} K)
    [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] (m : ℤ)
    (h : ∀ x, IsZero (E.obj ((homologyFunctor C m).obj (Q.obj (T.piece x))))) :
    IsZero (E.obj ((homologyFunctor C m).obj (Q.obj B))) := by
  have hgr : ∀ r, IsZero (E.obj ((homologyFunctor C m).obj (Q.obj (T.gr r)))) := fun r => by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id,
      ← CategoryTheory.Functor.map_id, ← T.total r]
    simp only [Functor.map_sum, Functor.map_comp]
    exact Finset.sum_eq_zero fun x _ => by simp [(h x).eq_of_src _ 0]
  obtain ⟨c, hc⟩ := T.top
  suffices ∀ (k : ℕ) (r : ℤ), c < r + k →
      IsZero (E.obj ((homologyFunctor C m).obj (Q.obj (T.F r)))) from
    (this (c + 1).toNat 0 (by omega)).of_iso
      (E.mapIso ((homologyFunctor C m).mapIso (Q.mapIso T.base)))
  intro k
  induction k with
  | zero =>
    exact fun r hr => E.map_isZero ((homologyFunctor C m).map_isZero
      (Q.map_isZero (hc r (by omega))))
  | succ k ih =>
    intro r hr
    exact ((HomologySequence.exact₂ _ (triangleOfSES_distinguished (T.shortExact r (r + 1) rfl))
      m).map E).isZero_X₂ ((ih (r + 1) (by push_cast at hr; omega)).eq_of_src _ _)
      ((hgr r).eq_of_tgt _ _)

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N) {δ : ResolutionMaps w N} {n : ℕ}
  {word : (Fin n → Bool) → List LayerStep}
  {B : CochainComplex (chartDiagram (Nat.zero_le N) 2 w).Modules ℤ}

/-- **A tower over pure runs has nothing of negative height.** -/
theorem isZero_pointPiece_of_lt (T : WordTower hN δ hN height word Adjacent B)
    (hspan : ∀ x, iSup (wordPart (w := w) hN (word x)) = ⊤) (q m : ℤ) (hm : m < 0 - q) :
    IsZero ((pointPiece w N m (-q)).obj (Q.obj B)) :=
  isZero_value_of_pieces T.tower (weightValue w N q) m fun x =>
    (isZero_pointPiece_run hN (T.last x) (hspan x)
      (show -height x + m ≠ -q by
        have : 0 ≤ height x := by exact Int.natCast_nonneg _
        omega)).of_iso ((weightValue w N q).mapIso
      ((homologyFunctor _ m).mapIso (T.pieceIso x) ≪≫
        ((homologyFunctor _ 0).shiftIso (-height x) m (-height x + m)
          rfl).app _))

end KernelCalculus.KhovanovStudies.KernelModels

end
