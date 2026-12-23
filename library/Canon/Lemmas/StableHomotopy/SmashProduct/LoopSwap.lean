import Canon.Lemmas.HomotopyGroup.SquareRotation
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.LevelHomotopy

/-!
# The exchange of two loop coordinates

Exchanging the two coordinates of the loops of loops in a spectrum is the inversion on homotopy
groups, as reversing one of them is.

## Main definitions

* `SequentialSpectrum.loopSwap Y`: the exchange map of `Ω Ω Y`.

## Main statements

* `SequentialSpectrum.homotopyGroupMap_loopSwap`
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace Path

variable {A W : Type*} [TopologicalSpace A] [TopologicalSpace W] {w : W}

/-- A loop of loops at a pair of times. -/
def squareApply (p : Path (Path.refl w) (Path.refl w)) (q : I × I) : W := p q.1 q.2

theorem continuous_squareApply :
    Continuous fun q : Path (Path.refl w) (Path.refl w) × (I × I) => squareApply q.1 q.2 :=
  continuous_eval.comp ((continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    continuous_snd.snd)

theorem squareApply_of_mem (p : Path (Path.refl w) (Path.refl w)) {q : I × I}
    (hq : q ∈ unitInterval.squareBoundary) : squareApply p q = w := by
  obtain ⟨a, b⟩ := q
  change p a b = w
  rcases hq with h | h | h | h
  · rw [show a = 0 from h, p.source]
    rfl
  · rw [show a = 1 from h, p.target]
    rfl
  · rw [show b = 0 from h]
    exact (p a).source
  · rw [show b = 1 from h]
    exact (p a).target

/-- A continuous family of squares that take the boundary to a point, as a family of loops of
loops. -/
def ofSquares (F : A × (I × I) → W) (hF : Continuous F)
    (hb : ∀ a, ∀ q ∈ unitInterval.squareBoundary, F (a, q) = w) :
    C(A, Path (Path.refl w) (Path.refl w)) where
  toFun x :=
    { toFun := fun a =>
        { toFun := fun b => F (x, (a, b))
          continuous_toFun := by fun_prop
          source' := hb x _ (Or.inr (Or.inr (Or.inl rfl)))
          target' := hb x _ (Or.inr (Or.inr (Or.inr rfl))) }
      continuous_toFun := Path.continuous_uncurry_iff.1
        (by fun_prop : Continuous fun q : I × I => F (x, (q.1, q.2)))
      source' := Path.ext (funext fun b => hb x _ (Or.inl rfl))
      target' := Path.ext (funext fun b => hb x _ (Or.inr (Or.inl rfl))) }
  continuous_toFun := Path.continuous_uncurry_iff.1 <| Path.continuous_uncurry_iff.1
    (by fun_prop : Continuous fun q : (A × I) × I => F (q.1.1, (q.1.2, q.2)))

end Path

namespace SequentialSpectrum

variable (Y : SequentialSpectrum.{u})

/-- The exchange of the two loop coordinates of the loops of loops in a spectrum. -/
def loopSwap : Y.loop.loop ⟶ Y.loop.loop where
  app n := Path.ofSquares (w := Y.base n)
    (fun q : Path (Path.refl (Y.base n)) (Path.refl (Y.base n)) × (I × I) =>
      Path.squareApply q.1 q.2.swap)
    (Path.continuous_squareApply.comp (continuous_fst.prodMk (continuous_swap.comp continuous_snd)))
    fun p q hq => Path.squareApply_of_mem p
      (by rcases hq with h | h | h | h <;> simp [unitInterval.squareBoundary, h])
  app_base n := rfl
  app_structMap n t p := rfl

/-- On homotopy groups the exchange of the two loop coordinates is the inversion. -/
theorem homotopyGroupMap_loopSwap (n : ℤ) (z : Y.loop.loop.homotopyGroup n) :
    (loopSwap Y).homotopyGroupMap n z = z⁻¹ := by
  have hc (k : ℕ) : Continuous
      fun q : (Path (Path.refl (Y.base k)) (Path.refl (Y.base k)) × I) × (I × I) =>
        (q.1.1, unitInterval.squareRotation (q.1.2, q.2)) := by fun_prop
  let H (k : ℕ) : C(Y.loop.loop.space k × I, Y.loop.loop.space k) :=
    Path.ofSquares (w := Y.base k) _ (Path.continuous_squareApply.comp (hc k))
      fun p q hq => Path.squareApply_of_mem p.1 (unitInterval.squareRotation_mem_boundary _ hq)
  have h : Hom.homotopyGroupMap (𝟙 Y.loop.loop) n =
      Hom.homotopyGroupMap (loopSwap Y ≫ loopInv Y.loop) n := by
    refine homotopyGroupMap_eq_of_levelHomotopy H
      (fun k p => Path.ext (funext fun a => Path.ext (funext fun b => ?_)))
      (fun k p => Path.ext (funext fun a => Path.ext (funext fun b => ?_))) (fun _ _ => rfl) n
    · change Path.squareApply p (unitInterval.squareRotation (0, (a, b))) = _
      rw [unitInterval.squareRotation_zero]
      rfl
    · change Path.squareApply p (unitInterval.squareRotation (1, (a, b))) = _
      rw [unitInterval.squareRotation_one]
      rfl
  rw [← inv_inj, inv_inv, ← homotopyGroupMap_loopInv, ← Hom.homotopyGroupMap_comp, ← h,
    Hom.homotopyGroupMap_id]

theorem weakEquivalences_loopSwap : weakEquivalences (loopSwap Y) := fun n => by
  rw [funext (homotopyGroupMap_loopSwap Y n)]
  exact inv_involutive.bijective

end SequentialSpectrum
