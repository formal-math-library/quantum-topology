/-
The matrices of one colour of the Fuss–Catalan algebras with the loop values `2` and `1`.
-/
import Canon.TemperleyLieb.FussCatalan.TangleValue
import Canon.Lemmas.PlanarAlgebra.TensorPresentation
import Canon.Lemmas.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.FussCatalan.ColourModel
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleOperations

/-!
# One colour of the Fuss–Catalan algebras as matrices

With the loop values `2` and `1` the matrices of the colour `0` turn the tangle values into the
tensor evaluation of tangles.

## Main results

* `TemperleyLiebB.FussCatalanColourZero.colourZero_tangleValue`: the matrix of the value of a
  labelled tangle is the tensor evaluation of its image.
-/

namespace TemperleyLiebB.FussCatalanColourZero

open TemperleyLiebB FussCatalan PlanarAlgebraB PlanarAlgebraB.WordCalc ColourModel

/-- The matrix of a combination of diagrams in the colour `0`. -/
noncomputable def colour0 (c b : ℕ) :
    (ColouredDiagram (colour 2) (b * 2) (c * 2) →₀ ℤ) →ₗ[ℤ]
      Matrix (Fin c → Bool) (Fin b → Bool) ℤ :=
  Finsupp.linearCombination ℤ fun D => mat (0 : Fin 2) c b D.1

/-- The matrix of one diagram. -/
theorem colour0_single (c b : ℕ) (D : ColouredDiagram (colour 2) (b * 2) (c * 2)) (r : ℤ) :
    colour0 c b (Finsupp.single D r) = r • mat (0 : Fin 2) c b D.1 :=
  Finsupp.linearCombination_single ℤ _ _

/-- The colour `0` as maps on the algebras. -/
noncomputable def colourZero (a : Fin 2 → ℤ) (n : ℕ) :
    FussCatalan ℤ a n →ₗ[ℤ] Matrix (Fin n → Bool) (Fin n → Bool) ℤ :=
  colour0 n n

/-- With the loop value `1` for the other colour, stacking multiplies the matrices. -/
theorem colour0_compose {b c d : ℕ} (x : ColouredDiagram (colour 2) (b * 2) (c * 2) →₀ ℤ)
    (y : ColouredDiagram (colour 2) (c * 2) (d * 2) →₀ ℤ) :
    colour0 d b (colouredCompose (colour 2) ![2, 1] x y) = colour0 d c y * colour0 c b x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => rw [map_add, LinearMap.add_apply, map_add, map_add, h, h', Matrix.mul_add]
  | single D r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => rw [map_add, map_add, map_add, h, h', Matrix.add_mul]
    | single D' s =>
      simp only [colouredCompose_single_single, colour0_single, Matrix.smul_mul, Matrix.mul_smul]
      rw [mat_comp 0 D.2 D'.2, smul_smul, smul_smul]
      simp [Fin.prod_univ_two, mul_comm, mul_assoc, ColouredDiagram.comp]

/-- The matrix of a slice in the colour `0` is that of its operator. -/
theorem colour0_slice (g : Slice fun j => FussCatalan ℤ ![(2 : ℤ), 1] j) (c : ℕ)
    (h : g.Fits false c) :
    colour0 c (c - g.top + g.bot) (sliceValue ![2, 1] g c h) =
      toMat c (c - g.top + g.bot) (sliceOp (fun j x => colourZero ![2, 1] j x) g) := by
  rcases g with ⟨i, (_ | _) | ⟨j, x⟩⟩
  · obtain ⟨D, hD, hm⟩ := exists_sliceValue_eq ![(2 : ℤ), 1] (k := 2) (i, Sum.inl false) c h h
    refine (congrArg (colour0 _ _) hD).trans ((colour0_single _ _ D 1).trans ?_)
    rw [one_smul]
    exact (hm 0).symm
  · obtain ⟨D, hD, hm⟩ := exists_sliceValue_eq ![(2 : ℤ), 1] (k := 2) (i, Sum.inl true) c h h
    refine (congrArg (colour0 _ _) hD).trans ((colour0_single _ _ D 1).trans ?_)
    rw [one_smul]
    exact (hm 0).symm
  · suffices key : ∀ (y : ColouredDiagram (colour 2) (j * 2) (j * 2) →₀ ℤ)
        (hy : Slice.Fits (L := fun j => FussCatalan ℤ ![(2 : ℤ), 1] j) false c
          (i, Sum.inr ⟨j, y⟩)),
        colour0 c (c - j + j) (sliceValue ![2, 1] (i, Sum.inr ⟨j, y⟩) c hy) =
          toMat c (c - j + j) (locAt i j (matOp (colour0 j j y))) from key x h
    intro y
    induction y using Finsupp.induction_linear with
    | zero =>
      intro hy
      refine (congrArg (colour0 _ _) Finsupp.mapDomain_zero).trans ?_
      rw [map_zero, map_zero,
        show matOp (0 : Matrix (Fin j → Bool) (Fin j → Bool) ℤ) = (0 : ℤ) • matOp 0 by
          rw [← matOp_smul, zero_smul], locAt_smul, toMat_smul, zero_smul]
    | add y y' hy₁ hy₂ =>
      intro hy
      refine (congrArg (colour0 _ _) Finsupp.mapDomain_add).trans ?_
      rw [map_add, map_add, matOp_add, locAt_add, toMat_add, ← hy₁ hy, ← hy₂ hy]
      rfl
    | single D r =>
      intro hy
      obtain ⟨D', hD, hm⟩ := exists_sliceValue_eq ![(2 : ℤ), 1] (k := 2)
        (i, Sum.inr ⟨j, D⟩) c hy hy
      have hD' := Finsupp.mapDomain_single.symm.trans hD
      replace hD' := Finsupp.single_left_injective one_ne_zero hD'
      refine (congrArg (colour0 _ _) Finsupp.mapDomain_single).trans ?_
      refine (colour0_single _ _ _ r).trans ?_
      rw [colour0_single, matOp_smul, locAt_smul, toMat_smul]
      refine congrArg (r • ·) ?_
      refine Eq.trans ?_ (hm 0).symm
      exact congrArg (fun E : ColouredDiagram (colour 2) ((c - j + j) * 2) (c * 2) =>
        mat (0 : Fin 2) c (c - j + j) E.1) hD'

/-- The matrix of a list of slices in the colour `0` is that of its operator. -/
theorem colour0_word : ∀ (w : List (Slice fun j => FussCatalan ℤ ![(2 : ℤ), 1] j)) (c b : ℕ)
    (h : Valid false c w b), colour0 c b (wordValue ![2, 1] w c b h) =
      toMat c b (wordOp (fun j x => colourZero ![2, 1] j x) w)
  | [], c, b, h => by
    obtain rfl : c = b := h
    rw [wordOp_nil, toMat_id]
    exact ((colour0_single _ _ _ 1).trans (one_smul _ _)).trans (mat_id 0 c)
  | g :: w, c, b, h => by
    show colour0 c b (colouredCompose (colour 2) ![2, 1] (wordValue ![2, 1] w _ b h.2)
      (sliceValue ![2, 1] g c h.1)) = _
    rw [colour0_compose, colour0_word w _ b h.2, colour0_slice g c h.1,
      show g :: w = [g] ++ w from rfl,
      toMat_wordOp_append _ c [g] (PlanarAlgebraB.Tensor.wf_of_valid h.2), wordOp_cons, wordOp_nil,
      LinearMap.comp_id]

/-- The matrix of the value of a labelled tangle is the evaluation of the tangle with every label
replaced by its matrix, also after a change `σ` of matrices that keeps all these matrices. -/
theorem colourZero_tangleValue
    (σ : ∀ j, Matrix (Fin j → Bool) (Fin j → Bool) ℤ → Matrix (Fin j → Bool) (Fin j → Bool) ℤ)
    (hσ : ∀ j x, σ j (colourZero ![2, 1] j x) = colourZero ![2, 1] j x) (n : ℕ)
    (w : List (Slice fun j => FussCatalan ℤ ![(2 : ℤ), 1] j)) (h : Valid false n w n) :
    colourZero ![2, 1] n (tangleValue ![(2 : ℤ), 1] w h) =
      Tensor.eval σ (TangleB.relabel (fun j x => colourZero ![2, 1] j x) (TangleB.ofWord w h)) := by
  rw [TangleB.relabel_ofWord, Tensor.eval_ofWord]
  have hop : ∀ v : List (Slice fun j => FussCatalan ℤ ![(2 : ℤ), 1] j),
      wordOp σ (v.map (Slice.relabel fun j x => colourZero ![2, 1] j x)) =
        wordOp (fun j x => colourZero ![2, 1] j x) v := by
    intro v
    induction v with
    | nil => rfl
    | cons g v ihv =>
      rw [List.map_cons, wordOp_cons, wordOp_cons, ihv]
      have hg : sliceOp σ (Slice.relabel (fun j x => colourZero ![2, 1] j x) g) =
          sliceOp (fun j x => colourZero ![2, 1] j x) g := by
        rcases g with ⟨i, (_ | _) | ⟨j, x⟩⟩
        · rfl
        · rfl
        · simp [Slice.relabel, sliceOp, kindBot, kindOp, hσ]
      rw [hg]
  exact (colour0_word w n n h).trans (congrArg (toMat n n) (hop w).symm)

/-- At the level `0` the unit goes to the unit. -/
theorem colourZero_zero_one : colourZero ![2, 1] 0 1 = 1 :=
  ((colour0_single 0 0 _ 1).trans (one_smul _ _)).trans (mat_id 0 0)

/-- At the level `1` the matrices of the colour are scalar. -/
theorem exists_colourZero_one_eq_smul (x : FussCatalan ℤ ![(2 : ℤ), 1] 1) :
    ∃ c : ℤ, colourZero ![2, 1] 1 x = c • 1 := by
  suffices key : ∀ y : ColouredDiagram (colour 2) (1 * 2) (1 * 2) →₀ ℤ,
      ∃ c : ℤ, colour0 1 1 y = c • 1 from key x
  intro y
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
  | add u v hu hv =>
    obtain ⟨c, hc⟩ := hu
    obtain ⟨d, hd⟩ := hv
    exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩
  | single D r =>
    refine ⟨r, ?_⟩
    rw [colour0_single, eq_id_of_one D]
    exact congrArg (r • ·) (mat_id 0 1)

end TemperleyLiebB.FussCatalanColourZero
