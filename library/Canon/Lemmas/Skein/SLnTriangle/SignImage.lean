/-
The triangle image under the change of the sign of the parameter.
-/
import Canon.Lemmas.SLnSkein.SignSymmetry
import Canon.Lemmas.Skein.SLnTriangle.TriangleInvariance

/-!
# The triangle image under the change of the sign of the parameter

Let the ring endomorphism `σ` send the parameter to minus itself, with an odd number of colours,
and let a semilinear ring endomorphism of the target fix the entries of the two corner matrices.
When the evaluation of a web changes by the sign of the number of its vertices, so does its
image in the triangle.

## Main results

* `SLnSkein.signClass_pairLeft`, `SLnSkein.signClass_pairRight`: the pairings have degree zero.
* `Skein.SLnTriangle.IsTriangleImage.map_eq`: the image of a banded web.
* `Skein.SLnTriangle.IsBandModel.map_triangleImage`: the image of a web of the triangle.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace SLnSkein

open VectorCat

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {σ : R →+* R}

/-- The pairing of two pairings has degree zero. -/
theorem signClass_pairTensor (hn : Odd n) (hσ : σ v = -v) {X X' Y Y' : VectorCat R n v}
    {eX : X' ⊗ X ⟶ 𝟙_ (VectorCat R n v)} {eY : Y' ⊗ Y ⟶ 𝟙_ (VectorCat R n v)}
    (hX : signClass σ 0 eX) (hY : signClass σ 0 eY) : signClass σ 0 (pairTensor eX eY) := by
  have h := isRibbonGrading_signClass (R := R) hn hσ
  have hα := fun X Y Z => h.associator X Y Z
  refine h.comp_zero_left ?_ (h.comp_zero_left (h.tensor hX hY) (h.leftUnitor _).1)
  exact h.comp_zero_left (hα _ _ _).1 (h.comp_zero_left (h.whiskerLeft_mem _ (hα _ _ _).2)
    (h.comp_zero_left (h.whiskerLeft_mem _ (h.whiskerRight_mem (h.braiding _ _).1 _))
      (h.comp_zero_left (h.whiskerLeft_mem _ (hα _ _ _).1) (hα _ _ _).2)))

/-- The pairing of a word from the left has degree zero. -/
theorem signClass_pairLeft (hn : Odd n) (hσ : σ v = -v) :
    ∀ w : Word Bool, signClass σ 0 (pairLeft (R := R) (n := n) v w)
  | .unit => ((isRibbonGrading_signClass hn hσ).leftUnitor _).1
  | .gen _ => (signEntries_turns hn hσ).2
  | .tensor l r => signClass_pairTensor hn hσ (signClass_pairLeft hn hσ l)
      (signClass_pairLeft hn hσ r)

/-- The pairing of a word from the right has degree zero. -/
theorem signClass_pairRight (hn : Odd n) (hσ : σ v = -v) :
    ∀ w : Word Bool, signClass σ 0 (pairRight (R := R) (n := n) v w)
  | .unit => ((isRibbonGrading_signClass hn hσ).leftUnitor _).1
  | .gen false => (signEntries_turns hn hσ).2
  | .gen true => (signEntries_turns hn hσ).2
  | .tensor l r => signClass_pairTensor hn hσ (signClass_pairRight hn hσ l)
      (signClass_pairRight hn hσ r)

variable {B : Type*} [Ring B] [Algebra R B] {T T' : Bool → Fin n → Fin n → B} {Ψ : B →+* B}

omit [Algebra R B] in
/-- An endomorphism fixing the corner entries fixes the transports. -/
theorem map_wordTransport (hT : ∀ x i j, Ψ (T x i j) = T x i j) :
    ∀ (u : Word Bool) (p q), Ψ (wordTransport (R := R) v T u p q) = wordTransport v T u p q
  | .unit, _, _ => map_one Ψ
  | .gen x, _, _ => hT x _ _
  | .tensor l r, p, q => by
    rw [wordTransport_tensor, map_mul, map_wordTransport hT r, map_wordTransport hT l]

/-- The triangle value of a morphism of degree `k` changes by the sign of `k`. -/
theorem map_triangleValue (hn : Odd n) (hσ : σ v = -v) (hΨ : ∀ r x, Ψ (r • x) = σ r • Ψ x)
    (hT : ∀ x i j, Ψ (T x i j) = T x i j) (hT' : ∀ x i j, Ψ (T' x i j) = T' x i j) {k : ℕ}
    {A M C : Word Bool} {G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩}
    (hG : signClass σ k G) (a b c) :
    Ψ (triangleValue T T' G a b c) = (-1 : R) ^ k • triangleValue T T' G a b c := by
  have h := isRibbonGrading_signClass (R := R) hn hσ
  have hl : signClass σ k (bendLeft (A := (⟨A⟩ : VectorCat R n v))
      (X := (⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩) (pairLeft v A) G) :=
    h.comp_zero_left (h.rightUnitor _).2 (h.comp_zero_right (h.whiskerLeft_mem _ hG)
      (h.comp_zero_left (h.associator _ _ _).2
        (h.comp_zero_left (h.whiskerRight_mem (signClass_pairLeft hn hσ A) _)
          (h.leftUnitor _).1)))
  have hr : signClass σ k (bendSides G) :=
    h.comp_zero_right (h.whiskerRight_mem hl _) (h.comp_zero_left (h.associator _ _ _).1
      (h.comp_zero_left (h.whiskerLeft_mem _ (signClass_pairRight hn hσ C)) (h.rightUnitor _).1))
  simp only [triangleValue, map_sum, Finset.smul_sum, hΨ, map_mul, map_wordTransport hT,
    map_wordTransport hT', smul_smul]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by rw [hr (p, r) b]

end SLnSkein

namespace Skein.SLnTriangle

open SLnSkein

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {σ : R →+* R} {B : Type*} [Ring B]
  [Algebra R B] {T T' : Bool → Fin n → Fin n → B} {Ψ : B →+* B}
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R}

/-- **The image of a banded web changes by the sign of its vertices**, when its evaluations do. -/
theorem IsTriangleImage.map_eq (hn : Odd n) (hσ : σ v = -v)
    (hΨ : ∀ r x, Ψ (r • x) = σ r • Ψ x)
    (hT : ∀ x i j, Ψ (T x i j) = T x i j) (hT' : ∀ x i j, Ψ (T' x i j) = T' x i j)
    (hε : ∀ W, σ (ε (StatedSLnSkein.mk halfPlaneOrientation R v W)) =
      (-1) ^ W.vertices.ncard * ε (StatedSLnSkein.mk halfPlaneOrientation R v W))
    {P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} {X : B} (hX : IsTriangleImage ε T T' P X) :
    Ψ X = (-1 : R) ^ P.vertices.ncard • X := by
  obtain ⟨A, M, C, G, a, b, c, hw, hG, -, rfl⟩ := hX
  refine map_triangleValue hn hσ hΨ hT hT' (fun p j => ?_) a b c
  obtain ⟨⟩ := p
  obtain ⟨W, h₁, h₂, h₃⟩ := hw.isEndWord.exists_restate (R := R) (v := v) j
  have h := hG W j h₁ h₂ h₃
  change σ (VectorCat.mat G PUnit.unit j) = _ * VectorCat.mat G PUnit.unit j
  rw [← h, ← h₂, hε W]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ι : S → EuclideanHalfSpace 2}

/-- **The image of a web of the triangle changes by the sign of its vertices.** -/
theorem IsBandModel.map_triangleImage (hι : IsBandModel o ι) (hev : IsEvaluation ε) (hn : Odd n)
    (hσ : σ v = -v) (hΨ : ∀ r x, Ψ (r • x) = σ r • Ψ x)
    (hT : ∀ x i j, Ψ (T x i j) = T x i j) (hT' : ∀ x i j, Ψ (T' x i j) = T' x i j)
    (hε : ∀ W, σ (ε (StatedSLnSkein.mk halfPlaneOrientation R v W)) =
      (-1) ^ W.vertices.ncard * ε (StatedSLnSkein.mk halfPlaneOrientation R v W))
    (W : FramedWeb (𝓡∂ 2) S n) :
    Ψ (hι.triangleImage ε T T' W) =
      (-1 : R) ^ W.vertices.ncard • hι.triangleImage ε T T' W := by
  have h := (hι.isTriangleImage_triangleImage (T := T) (T' := T') hev
    hι.isBandHeight_bandAngle W).map_eq hn hσ hΨ hT hT' hε
  rwa [show ((hι.isPushMap hι.isBandHeight_bandAngle).pushWeb W).vertices.ncard =
    W.vertices.ncard from Set.ncard_image_of_injective _
      (hι.isPushMap hι.isBandHeight_bandAngle).injective] at h

end Skein.SLnTriangle

end
