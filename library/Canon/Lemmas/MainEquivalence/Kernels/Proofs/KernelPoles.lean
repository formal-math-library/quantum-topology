import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.LostWeights
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport

/-!
# Poles of kernels on chains

At a chain over a field where the kernel of a colour does not vanish, the first bundle is a
modification of the last one with small poles.  If the poles in a character and in its inverse are
opposite, then the kernel lives on the chains that lose the degree of the poles.

## Main definitions and results

* `MainEquivalence.HasKernelPoles`: bounds for the poles of the chains where a class lives.
* `MainEquivalence.HasKernelPoles.losesDegree_sum`: the degree that these chains lose.
* `MainEquivalence.HasKernelPoles.le_of_losesDegree`: a bound for this degree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra
  DerivedGeometry LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke
  ModuleOperation SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre SatakeTheory.Tori
  SatakeTheory.HeckeKernel LanglandsStatement.HeckeActionOperad
open DerivedGeometry.Prestack (SheafClasses)
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CharZero k]
  {L : StackLine (bunStack X (hopfGroup k H))} {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- **The class `f` has poles of order at most `p`** in the functions `c`: at a chain over a field
where it does not vanish, the first bundle is a modification of the last one with such poles. -/
def HasKernelPoles (p : Fin s → ℤ) {m : ℕ} (c : Fin m → Fin m → H)
    (f : SheafClasses (labelsActionFibre L e).deRham) : Prop :=
  ∀ {Y : (labelsActionFibre L e).obj} (_ : IsField ((labelsActionFibre L e).p.obj Y))
    (_ : ¬ VanishesAt f Y)
    {v : (curveFibre X (hopfGroup k H) (lastPart (mapOperation (colourAction.{u + 1} n e)))).obj}
    {y : (sliceTotal (curveTransport X (hopfGroup k H)
      (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj}
    (_ : y.1 = (forgetCurveRoots L _).obj Y),
    HasPolesLE (fun t ↦ p (stepLabel (reachedNode _) v t)) c
      (stepModification rfl (isLeastOverStart_reachedNode _).start_le y).off

variable {f : SheafClasses (labelsActionFibre L e).deRham} {ν : Fin (n + 1) → ℤ} {p : Fin s → ℤ}
  (hp : ∀ j, p j = ∑ i with e i = j, ν i) {W : FDComod.{u, u} k H} (hW₁ : Module.finrank k W = 1)
  {g : GroupLike k H} (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] (g : H))
  {Y : (labelsActionFibre L e).obj}

include hp hW₁ hW in
/-- **A class with poles of order at most `p` in a character and at most `-p` in its inverse**
vanishes at the chains over fields that do not lose the sum of `p`. -/
theorem HasKernelPoles.losesDegree_sum (h : HasKernelPoles p (fun _ _ : Fin 1 ↦ (g : H)) f)
    (h' : HasKernelPoles (-p) (fun _ _ : Fin 1 ↦ ((g⁻¹ : GroupLike k H) : H)) f)
    (hY : IsField ((labelsActionFibre L e).p.obj Y)) (hf : ¬ VanishesAt f Y) :
    losesDegree L e W (∑ i, ν i) Y := by
  let o := toLastPart (mapOperation (colourAction.{u + 1} n e))
  let y : (sliceTotal (curveTransport X (hopfGroup k H) o)
      ((curveTransport X (hopfGroup k H) o).obj ((forgetCurveRoots L _).obj Y))).obj :=
    ⟨(forgetCurveRoots L _).obj Y, 𝟙 _⟩
  have hv : IsDomain ((curveTransport X (hopfGroup k H) o).obj
      ((forgetCurveRoots L _).obj Y)).1.algebra := by
    have := ((curveTransport X (hopfGroup k H) o).w_obj ((forgetCurveRoots L _).obj Y)).trans
      ((forgetCurveRoots L _).w_obj Y)
    exact (this ▸ hY.isDomain :)
  exact losesDegree_of_hasPolesLE hp hW₁ hW hY hv (y := y) rfl (h hY hf rfl) (h' hY hf rfl)

include hp hW₁ hW in
/-- **A class with poles of order at most `p`** in a representation with a character vanishes at the
chains over fields that lose more than the sum of `p` along the line of the character. -/
theorem HasKernelPoles.le_of_losesDegree {m : ℕ} {c : Fin m → Fin m → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hg : (g : H) ∈ Submodule.span k (Set.range fun q : Fin m × Fin m ↦ c q.1 q.2))
    (h : HasKernelPoles p c f) (hY : IsField ((labelsActionFibre L e).p.obj Y))
    (hf : ¬ VanishesAt f Y) {w : ℤ} (hw : losesDegree L e W w Y) : w ≤ ∑ i, ν i := by
  let o := toLastPart (mapOperation (colourAction.{u + 1} n e))
  let v := (curveTransport X (hopfGroup k H) o).obj ((forgetCurveRoots L _).obj Y)
  let y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj :=
    ⟨(forgetCurveRoots L _).obj Y, 𝟙 _⟩
  let M := stepModification rfl (isLeastOverStart_reachedNode _).start_le y
  have : IsDomain (stepChain y).1.algebra := IsField.isDomain hY
  have : IsDomain v.1.algebra := by
    have := ((curveTransport X (hopfGroup k H) o).w_obj ((forgetCurveRoots L _).obj Y)).trans
      ((forgetCurveRoots L _).w_obj Y)
    exact (this ▸ hY.isDomain :)
  obtain ⟨d, hd⟩ := exists_hasFibreDegree_of_isDomain
    (characterTorsor (groupLikeHom g) (stepBundle v).torsor).isInvertible_characterLine
  obtain ⟨d', hd'⟩ := exists_hasFibreDegree_of_isDomain
    (characterTorsor (groupLikeHom g) M.source).isInvertible_characterLine
  have hdd : d' ≤ d + ∑ i, ν i := ((h hY hf rfl).degree_le hc hg hd hd').1.trans
    (congrArg (d + ·) ((sum_stepLabel _ v p).trans (finsum_reachedNode_colourAction hp))).le
  obtain ⟨i⟩ := nonempty_characterLine_iso_of_coact (stepBundle v).torsor hW₁ hW
  obtain ⟨j⟩ := nonempty_characterLine_iso_of_coact M.source hW₁ hW
  obtain ⟨q, -, -⟩ := exists_stepBundle_hom y
  rw [start_lift_toLastPart] at q
  have : Nontrivial ((labelsFirst L e).obj Y).fst.point.algebra := hY.nontrivial
  have h₁ := hw (𝟙 Y) hY d (hasFibreDegree_of_mapOver q.torsor (hd.of_iso i))
  have h₂ := eq_of_hasFibreDegree_of_hom (𝟙 ((labelsFirst L e).obj Y).fst.point) hW₁ h₁
    (hd'.of_iso j)
  lia

end MainEquivalence
