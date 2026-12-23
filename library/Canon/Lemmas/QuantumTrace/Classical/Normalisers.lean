/-
The normal forms of the developed triangles along a lifted cut curve, with their signs.
-/
import Canon.Lemmas.QuantumTrace.Classical.FaceChain
import Canon.Lemmas.QuantumTrace.Classical.Turns
import Canon.Lemmas.Teichmuller.FaceSides

/-!
# Normal forms along a lifted cut curve

Let `dev` be a developing map with shear parameters `x` along an ideal triangulation, and let
`κ` be a continuous lift of a closed curve with a cut structure
(`Surface.IdealTriangulation.IsCutStructure`).  The lifted curve runs through a chain of lifted
faces, and the triangle developed from the face of the piece number `j` is put in normal form,
at the side through which the curve enters it, by a matrix `N j` which is determined up to sign.

Here the signs are fixed by a recursion: `N (j + 1)` is `N j` multiplied on the left by the
transposed turn matrix of the piece `j` (`Teichmuller.turnMatrix`) and by the diagonal matrix of
the shear parameter of the edge through which the piece leaves its face
(`Teichmuller.shearMatrix`).  With these matrices the development `c = dev ∘ κ` of the lifted
curve is described piece by piece in the standard ideal triangle: the piece `j`, seen through
`N j`, starts on the imaginary axis, runs to the left of it inside the standard triangle, and,
when it comes back to the side through which it entered, ends on the axis above or below its
starting point according to the order of the two ends along the side.  After one period the
matrices are multiplied on the right, up to sign, by the inverse of the matrix by which the
development changes.

This is the input, on the side of the surface, of the computation of the trace of the holonomy
along the curve as the itinerary trace (`Teichmuller.itineraryTrace`).

## Main statements

* `Teichmuller.IsShearCoordinates.exists_normalisers`: the matrices `N j` and their properties.
-/

open UpperHalfPlane Topology Surface Set
open scoped MatrixGroups Matrix

namespace Teichmuller

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

open Classical in
/-- **The normal forms along a lifted cut curve.**  Let `dev` be a developing map with shear
parameters `x`, let `κ` be a continuous lift of a closed curve with a cut structure, and let
`T` be a matrix by which the development of `κ` changes after one period.  There are matrices
`N 0`, `N 1`, … of `SL(2, ℝ)` such that:

* `N (j + 1)` is `N j` multiplied on the left by the transposed turn matrix of the piece `j`
  and then by the diagonal matrix of the shear parameter of the edge through which the piece
  `j` leaves its face;
* after the `m` pieces of one period, `N m = ± N 0 * T⁻¹`;
* seen through `N j`, the development of the piece `j` starts on the imaginary axis, runs
  strictly to the left of it between its two ends, and stays in the standard ideal triangle;
* if the piece `j` comes back to the side through which it entered, its entry point comes first
  along this side exactly when, seen through `N j`, its development ends above its starting
  point. -/
theorem IsShearCoordinates.exists_normalisers {lam : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (hx : IsShearCoordinates lam π dev x) (hd : IsDevelopment π dev)
    {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hc : lam.IsCutStructure γ m t f a b y) {κ : ℝ → X} (hκ : Continuous κ)
    (hκγ : ∀ s, π (κ s) = γ s) {T : SL(2, ℝ)} (hT : ∀ s, dev (κ (s + 1)) = T • dev (κ s)) :
    ∃ N : ℕ → SL(2, ℝ),
      (∀ j : ℕ, (N (j + 1) : Matrix (Fin 2) (Fin 2) ℝ) =
        shearMatrix (x (lam.side (f j) (b j))) *
          (turnMatrix (a j) (b j) (y j (t j) (a j + 1) < y j (t (j + 1)) (a j + 1)))ᵀ * N j) ∧
      (N m = N 0 * T⁻¹ ∨ N m = -(N 0 * T⁻¹)) ∧
      (∀ j : ℕ, (N j • dev (κ (t j))).re = 0) ∧
      (∀ j : ℕ, ∀ s ∈ Ioo (t j) (t (j + 1)), (N j • dev (κ s)).re < 0) ∧
      (∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)), N j • dev (κ s) ∈ standardTriangle) ∧
      ∀ j : ℕ, b j = a j → (y j (t j) (a j + 1) < y j (t (j + 1)) (a j + 1) ↔
        (N j • dev (κ (t j))).im < (N j • dev (κ (t (j + 1)))).im) := by
  obtain ⟨J, hJ, hJκ, hglue⟩ := exists_faceLift_chain hx.1.2.1 hc hκ hκγ
  have hle : ∀ j : ℤ, t j ≤ t (j + 1) := fun j => (hc.strictMono (lt_add_one j)).le
  -- the matrix of the step from the piece `j` to the next one, with its sign
  set G : ℤ → SL(2, ℝ) := fun j =>
    if b j = a j ∧ ¬(y j (t j) (a j + 1) < y j (t (j + 1)) (a j + 1)) then
      shearInversion (x (lam.side (f j) (b j))) * standardRotation ^ ((b j - a j : Fin 3) : ℕ)
    else -(shearInversion (x (lam.side (f j) (b j))) *
      standardRotation ^ ((b j - a j : Fin 3) : ℕ)) with hG
  obtain ⟨N₀, hN₀⟩ := exists_isStandardFace_of_zero (hx.2.2.2.2.1 (f 0) (J 0) (hJ 0)) (a 0)
  let N : ℕ → SL(2, ℝ) := fun n => Nat.rec N₀ (fun j Nj => G j * Nj) n
  have hNs : ∀ j : ℕ, N (j + 1) = G j * N j := fun j => rfl
  -- every `N j` puts the face of the piece `j` in normal form at its side of entry
  have hstd : ∀ j : ℕ, IsStandardFace (fun z => N j • dev (J j z)) (a j) := by
    intro j
    induction j with
    | zero => exact hN₀
    | succ j ih =>
      obtain ⟨N', hN'⟩ := exists_isStandardFace_of_zero
        (hx.2.2.2.2.1 (f (j + 1)) (J (j + 1)) (hJ (j + 1))) (a (j + 1))
      have hcase := hx.normaliser_succ hc hJ hglue j ih hN'
      have hpm : N (j + 1) = N' ∨ N (j + 1) = -N' := by
        rw [hNs]
        simp only [hG]
        split_ifs
        · rcases hcase with e | e
          · exact Or.inl e.symm
          · exact Or.inr (by rw [e, neg_neg])
        · rcases hcase with e | e
          · exact Or.inr (by rw [e, neg_mul])
          · exact Or.inl (by rw [e, neg_mul])
      have hfun : (fun z => N (j + 1) • dev (J (j + 1) z)) =
          fun z => N' • dev (J (j + 1) z) := by
        rcases hpm with e | e
        · rw [e]
        · funext z
          rw [e, neg_smul_eq]
      have hcast : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := Nat.cast_succ j
      rw [hcast, hfun]
      exact hN'
  -- a face in normal form at its side of entry has this side developed into the axis
  have hside : ∀ (i : ℤ) (g : SL(2, ℝ)),
      IsStandardFace (fun z => g • dev (J (i + 1) z)) (a (i + 1)) → ∀ z : idealTriangle,
      (z : Fin 3 → ℝ) (a (i + 1) + 2) = 0 → (g • dev (J (i + 1) z)).re = 0 :=
    fun i g hg z hz => hx.re_smul_dev_eq_zero (Ne.symm (hc.side_ne i)) (hc.side_eq i).symm
      (hJ (i + 1)) (hJ i) (fun z z' hz hz' e => (hglue i z' z hz' hz e.symm).symm) hg z hz
  have hside' : ∀ (j : ℤ) (g : SL(2, ℝ)), IsStandardFace (fun z => g • dev (J j z)) (a j) →
      ∀ z : idealTriangle, (z : Fin 3 → ℝ) (a j + 2) = 0 → (g • dev (J j z)).re = 0 := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
    exact hside i
  refine ⟨N, fun j => ?_, ?_, fun j => ?_, fun j s hs => ?_, fun j s hs => ?_, fun j hba => ?_⟩
  · -- the recursion
    rw [hNs, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    rw [shearMatrix_mul_transpose_turnMatrix (hx.2.2.1 _)]
  · -- one period
    have hm : IsStandardFace (fun z => N m • dev (J ((0 : ℤ) + m) z)) (a 0) := by
      have h1 := hstd m
      rw [← hc.a_add 0]
      simpa only [zero_add] using h1
    exact hx.normaliser_add_period hd hc hκ hκγ hJ hJκ hT 0 hN₀ hm
  · -- the entry point is on the axis
    obtain ⟨hmem, -⟩ := hc.lift j (t j) ⟨le_rfl, hle j⟩
    rw [← hJκ j (t j) ⟨le_rfl, hle j⟩ hmem]
    exact hside' j (N j) (hstd j) ⟨y j (t j), hmem⟩ (hc.start j)
  · -- the open piece is to the left of the axis
    obtain ⟨hmem, -⟩ := hc.lift j s (Ioo_subset_Icc_self hs)
    rw [← hJκ j s (Ioo_subset_Icc_self hs) hmem]
    exact IsStandardFace.re_neg (c := fun z => N j • dev (J j z))
      (hx.continuous_smul_dev (hJ j) (N j)) (hstd j) (hside' j (N j) (hstd j))
      (y := ⟨y j s, hmem⟩) (hc.pos_of_mem_Ioo j s hs (a j + 2)).ne'
  · -- the piece is in the standard triangle
    obtain ⟨hmem, -⟩ := hc.lift j s hs
    rw [← hJκ j s hs hmem, ← (hstd j).2.1]
    exact mem_range_self (f := fun z => N j • dev (J j z)) ⟨y j s, hmem⟩
  · -- a returning piece
    obtain ⟨hmem, -⟩ := hc.lift j (t j) ⟨le_rfl, hle j⟩
    obtain ⟨hmem', -⟩ := hc.lift j (t (j + 1)) ⟨hle j, le_rfl⟩
    rw [← hJκ j (t j) ⟨le_rfl, hle j⟩ hmem, ← hJκ j (t (j + 1)) ⟨hle j, le_rfl⟩ hmem']
    have hstop : (⟨y j (t (j + 1)), hmem'⟩ : idealTriangle).1 (a j + 2) = 0 := by
      rw [← hba]
      exact hc.stop j
    exact (IsStandardFace.im_lt_im_iff (c := fun z => N j • dev (J j z))
      (hx.continuous_smul_dev (hJ j) (N j)) (hstd j) (hside' j (N j) (hstd j))
      (y := ⟨y j (t j), hmem⟩) (y' := ⟨y j (t (j + 1)), hmem'⟩) (hc.start j) hstop).symm

end Teichmuller
