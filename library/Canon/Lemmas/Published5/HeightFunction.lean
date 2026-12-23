/-
The height as a framed function on a bordism.
-/
import Canon.Lemmas.Published5.CutHeight

/-!
# The height as a framed function

The height of a bordism satisfies the conditions on the functions of a framed function.  So if it is
a generalised Morse function, then a framing makes it a framed function on the bordism.

## Main results

* `Published5.BordFramedFunction.ofHeight`: the framed function on a bordism whose function is the
  height.
* `Published5.isFramedFamily_ofHeight_iff`: the smooth families of such framed functions.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

variable {r m d l : ℕ} {k : Fin (d + 1) → ℕ} {σ : PBordSimplex r m (d + 1) k l}

/-- The height can be cut wherever the bordism can. -/
theorem isCut_of_eq_height {s : ExtSimplex l} {f : fibre σ.M s → ℝ} (hf : ∀ b, f b = height b.1) :
    IsCut σ s f :=
  ⟨fun b _ _ _ => by rw [hf]; exact ⟨Iff.rfl, Iff.rfl⟩, fun b _ _ _ => hf b⟩

/-- A framed function on the member of a family of bordisms whose function is the height is a framed
function on this bordism. -/
def BordFramedFunction.ofHeight {s : ExtSimplex l} (F : FramedFunctionOn m (fibre σ.M s))
    (hF : ∀ b, F.toFun b = height b.1) : BordFramedFunction σ s :=
  .ofIsCut F (isCut_of_eq_height hF)

/-- Framings of the heights of the members of a family are a smooth family of framed functions if
and only if they are compatible. -/
theorem isFramedFamily_ofHeight_iff {F : ∀ s, FramedFunctionOn m (fibre σ.M s)}
    {hF : ∀ s b, (F s).toFun b = height b.1} :
    IsFramedFamily (fun s => BordFramedFunction.ofHeight (F s) (hF s)) ↔ HasCompatibleFrames F :=
  ⟨And.right, fun h => ⟨fun _ => ⟨fun q => height q.2,
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Fin.last d) : Fin r ⊕ Fin (d + 1))).contDiff.comp
      contDiff_snd, Filter.Eventually.of_forall fun q => hF q.1.1 ⟨q.1.2, q.2⟩⟩, h⟩⟩

end Published5
