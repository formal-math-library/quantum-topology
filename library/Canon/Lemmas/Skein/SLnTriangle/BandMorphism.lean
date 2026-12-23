/-
Morphisms on the bands pass to the images.
-/
import Canon.Lemmas.Skein.SLnTriangle.TriangleImage

/-!
# Morphisms on the bands

If the entries of a banded web are those of another one composed with flippable morphisms on the
three bands that move across the two corners, the image of the first web is the combination of the
images of the second, stated by all states, with the entries of the morphisms as coefficients.

## Main results

* `Skein.SLnTriangle.IsTriangleImage.eq_sum`: the combination.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set SLnSkein SLnSkein.VectorCat

noncomputable section

universe w

namespace Skein.SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}
  {P P₀ P₁ Q : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}

/-- The entries of a tensor product. -/
theorem mat_tensorHom_apply {A A' C C' : Word Bool} (f : (⟨A⟩ : VectorCat R n v) ⟶ ⟨A'⟩)
    (g : (⟨C⟩ : VectorCat R n v) ⟶ ⟨C'⟩)
    (p : ((vectorBraiding (R := R) n v).val (.tensor A C)).ι)
    (q : ((vectorBraiding (R := R) n v).val (.tensor A' C')).ι) :
    mat (X := ⟨.tensor A C⟩) (Y := ⟨.tensor A' C'⟩) (f ⊗ₘ g) p q =
      mat f p.1 q.1 * mat g p.2 q.2 := by
  exact congrFun (congrFun (GenBraiding.NatObj.tensorHom_val f.1 g.1) p) q

/-- Band words depend only on the oriented framed points. -/
theorem IsBandWord.of_frames_eq {A M C : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (h : IsBandWord P A M C) (hf : Q.frames = P.frames) : IsBandWord Q A M C :=
  ⟨h.isEndWord.of_frames_eq hf, h.first, h.middle, h.last⟩

/-- Values depend only on the oriented framed points and the vertices. -/
theorem IsValue.of_frames_eq {L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    {G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨L.map Prod.snd⟩} (h : IsValue ε P L G)
    (hf : Q.frames = P.frames) (hv : Q.vertices = P.vertices) : IsValue ε Q L G :=
  fun W j h₁ h₂ h₃ => h W j (h₁.trans hf) (h₂.trans hv) h₃

/-- **Morphisms on the bands pass to the images.** -/
theorem IsTriangleImage.eq_sum (hε : IsEvaluation ε)
    {A M C A₀ M₀ C₀ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (h₀ : IsBandWord P₀ A₀ M₀ C₀) (h₁ : IsBandWord P₁ A M C)
    {fA : (⟨A.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨A₀.map Prod.snd⟩}
    {fM : (⟨M.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨M₀.map Prod.snd⟩}
    {fC : (⟨C.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨C₀.map Prod.snd⟩}
    (hA : IsFlippable fA) (heA : IsEquivariant v (fun x => T !x) (mat fA))
    (hC : IsFlippable fC) (heC : IsEquivariant v (fun x => T' !x) (mat fC))
    (Q : ((vectorBraiding (R := R) n v).val ((Word.tensor A (.tensor M C)).map Prod.snd)).ι →
      FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (hQ : ∀ i, (Q i).frames = P₁.frames ∧ (Q i).vertices = P₁.vertices ∧
      (Q i).states = endStates (.tensor A (.tensor M C)) i)
    (hrel : ∀ (W₀ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) (a b c),
      W₀.frames = P₀.frames → W₀.vertices = P₀.vertices →
      W₀.states = endStates (R := R) (v := v) (.tensor A₀ (.tensor M₀ C₀)) (a, (b, c)) →
        ε (StatedSLnSkein.mk halfPlaneOrientation R v W₀) =
          ∑ i, (mat fA i.1 a * (mat fM i.2.1 b * mat fC i.2.2 c)) *
            ε (StatedSLnSkein.mk halfPlaneOrientation R v (Q i)))
    {a b c} (hs : P₀.states =
      endStates (R := R) (v := v) (.tensor A₀ (.tensor M₀ C₀)) (a, (b, c)))
    {X₀ : B} (hX₀ : IsTriangleImage ε T T' P₀ X₀)
    (X : ((vectorBraiding (R := R) n v).val ((Word.tensor A (.tensor M C)).map Prod.snd)).ι → B)
    (hX : ∀ i, IsTriangleImage ε T T' (Q i) (X i)) :
    X₀ = ∑ i, (mat fA i.1 a * (mat fM i.2.1 b * mat fC i.2.2 c)) • X i := by
  obtain ⟨G, hG⟩ := hε.exists_isValue P₁ _ h₁.isEndWord
  have hXi : ∀ i, X i = triangleValue T T' (A := A.map Prod.snd) (M := M.map Prod.snd)
      (C := C.map Prod.snd) G i.1 i.2.1 i.2.2 := fun i => by
    refine (hX i).unique ⟨A, M, C, G, i.1, i.2.1, i.2.2, h₁.of_frames_eq (hQ i).1,
      hG.of_frames_eq (hQ i).1 (hQ i).2.1, (hQ i).2.2, rfl⟩
  have hval : IsValue ε P₀ (.tensor A₀ (.tensor M₀ C₀)) (G ≫ (fA ⊗ₘ (fM ⊗ₘ fC))) := by
    intro W j hf hv hj
    rw [hrel W j.1 j.2.1 j.2.2 hf hv hj]
    refine Eq.trans ?_ (RMat.comp_apply (mat G) (mat (fA ⊗ₘ (fM ⊗ₘ fC))) PUnit.unit j).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, hG _ i (hQ i).1 (hQ i).2.1 (hQ i).2.2]
    congr 1
    exact ((mat_tensorHom_apply fA (fM ⊗ₘ fC) i j).trans
      (congrArg _ (mat_tensorHom_apply fM fC i.2 j.2))).symm
  rw [hX₀.unique ⟨A₀, M₀, C₀, _, a, b, c, h₀, hval, hs, rfl⟩]
  have hd : ∀ G : (⟨.unit⟩ : VectorCat R n v) ⟶
      ⟨.tensor (A.map Prod.snd) (.tensor (M.map Prod.snd) (C.map Prod.snd))⟩,
      G ≫ (fA ⊗ₘ (fM ⊗ₘ fC)) =
      ((G ≫ (fA ⊗ₘ 𝟙 ((⟨M.map Prod.snd⟩ : VectorCat R n v) ⊗ ⟨C.map Prod.snd⟩))) ≫
        (⟨A₀.map Prod.snd⟩ : VectorCat R n v) ◁
          (fM ⊗ₘ 𝟙 (⟨C.map Prod.snd⟩ : VectorCat R n v))) ≫
        (⟨A₀.map Prod.snd⟩ : VectorCat R n v) ◁
          (𝟙 (⟨M₀.map Prod.snd⟩ : VectorCat R n v) ⊗ₘ fC) := by
    intro G
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    erw [Category.id_comp]
  refine Eq.trans (congrArg (fun F => triangleValue T T' (A := A₀.map Prod.snd)
    (M := M₀.map Prod.snd) (C := C₀.map Prod.snd) F a b c) (hd G)) ?_
  rw [triangleValue_comp_last hC heC]
  refine (Finset.sum_congr rfl fun c' _ => congrArg (_ • ·)
    ((triangleValue_comp_middle fM _ a b c').trans (Finset.sum_congr rfl fun b' _ =>
      congrArg (_ • ·) (triangleValue_comp_first hA heA G a b' c')))).trans ?_
  simp only [Finset.smul_sum, smul_smul, hXi]
  refine Eq.trans ?_ (RMat.sum_tensorObj (M := B)
    (X := (vectorBraiding (R := R) n v).val (A.map Prod.snd))
    (Y := (vectorBraiding (R := R) n v).val (M.map Prod.snd) ⊗
      (vectorBraiding (R := R) n v).val (C.map Prod.snd)) _).symm
  refine Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun a' _ => ?_)
  refine Eq.trans ?_ (RMat.sum_tensorObj (M := B) _).symm
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun c' _ => ?_)
  congr 1
  ring

end Skein.SLnTriangle
