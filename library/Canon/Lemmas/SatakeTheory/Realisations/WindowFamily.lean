/-
The windows of a further representation over a chart of lattices.
-/
import Canon.Lemmas.SatakeTheory.Realisations.MovedMatrix
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The windows of a further representation over a chart

For a faithful realisation `ρ` of a group with a normalised integral and a further representation
`e`, the lattices of `e` near a loop `g₀` are, over the functions of a chart of the ambient of `ρ`
about its point, the row spans of one matrix.

## Main results

* `SatakeTheory.finrank_truncatedColumns_add`: the dimensions of the windows of a lattice and its
  dual.
* `SatakeTheory.exists_windowFamily`.
-/

noncomputable section

universe u

open Matrix LaurentSeries HopfAlgebra AlgebraicGeometry RightComodule LanglandsStatement

namespace SatakeTheory

section Window

variable {k : Type*} [Field k] {m N : ℕ} {a a' : Matrix (Fin m) (Fin m) (LaurentSeries k)}
  (h : a * a' = 1) (h' : a' * a = 1) (ha : ∀ i j, a i j ∈ degreeGE (-N : ℤ))
  (ha' : ∀ i j, a' i j ∈ degreeGE (-N : ℤ))
include h h' ha ha'

/-- The windows of a lattice and of its dual have complementary dimensions. -/
theorem finrank_truncatedColumns_add :
    Module.finrank k (Submodule.span k (Set.range (truncatedColumn N a))) +
      Module.finrank k (Submodule.span k (Set.range (truncatedColumn N a'ᵀ))) =
        Fintype.card (Fin m × Fin (2 * N)) := by
  let rev : Fin m × Fin (2 * N) ≃ Fin m × Fin (2 * N) :=
    Equiv.prodCongr (Equiv.refl _) Fin.revPerm
  let W := Submodule.span k (Set.range (truncatedColumn N a))
  let Φ : Submodule k (Module.Dual k (Fin m × Fin (2 * N) → k)) :=
    W.map (dotProductEquiv k _).toLinearMap
  have hΦ : Submodule.span k (Set.range (truncatedColumn N a'ᵀ)) =
      Φ.dualCoannihilator.comap (LinearEquiv.funCongrLeft k k rev).toLinearMap := by
    ext z
    rw [mem_span_truncatedColumns_iff (A := a'ᵀ) (A' := aᵀ)
      (by rw [← transpose_mul, h, transpose_one]) (by rw [← transpose_mul, h', transpose_one])
      (fun i j ↦ ha' j i) (fun i j ↦ ha j i),
      ← forall_dotProduct_truncatedColumns_iff, Submodule.mem_comap,
      Submodule.mem_dualCoannihilator]
    refine (Grassmannian.dotProduct_eq_zero_span_iff
      (M := Matrix.of (truncatedColumn N a))).symm.trans ⟨?_, fun hz w hw ↦ hz _ ⟨w, hw, rfl⟩⟩
    rintro hz _ ⟨w, hw, rfl⟩
    exact hz w hw
  have hcomap : Φ.dualCoannihilator.comap (LinearEquiv.funCongrLeft k k rev).toLinearMap =
      Φ.dualCoannihilator.map (LinearEquiv.funCongrLeft k k rev).symm.toLinearMap :=
    (Submodule.map_equiv_eq_comap_symm (LinearEquiv.funCongrLeft k k rev).symm _).symm
  rw [hΦ, hcomap, LinearEquiv.finrank_map_eq,
    ← LinearEquiv.finrank_map_eq (dotProductEquiv k _) (Submodule.span k _),
    ← Module.finrank_fintype_fun_eq_card k]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq Φ

/-- Columns in a lattice have their truncations in its window. -/
theorem truncatedColumn_mem {E : Matrix (Fin m) (Fin m) (LaurentSeries k)}
    (hE : ∀ i b, (a' * E) i b ∈ degreeGE 0) (bi : Fin m × ℕ) :
    truncatedColumn N E bi ∈ Submodule.span k (Set.range (truncatedColumn N a)) := by
  obtain ⟨b, i⟩ := bi
  rw [mem_span_truncatedColumns_iff h h' ha ha']
  let s : Fin m → LaurentSeries k := Pi.single b (HahnSeries.single (i : ℤ) (1 : k))
  have hs : s ∈ bound 0 := fun l j hj ↦ by
    rcases eq_or_ne l b with rfl | hl
    · simpa [s] using HahnSeries.coeff_single_of_ne (by omega)
    · simp [s, Pi.single_eq_of_ne hl]
  have h1 : a' *ᵥ (E *ᵥ s) ∈ bound 0 := by
    rw [Matrix.mulVec_mulVec]
    exact mulVec_mem_bound hE (by omega) hs
  have h2 : E *ᵥ s ∈ bound (-N : ℤ) := by
    have := mulVec_mem_bound ha (q := (-N : ℤ)) (by omega) h1
    rwa [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at this
  have h3 : truncate N (E *ᵥ s) = truncatedColumn N E (b, i) := funext fun p ↦ by
    simp [s, truncate, truncatedColumn, Matrix.mulVec_single, HahnSeries.coeff_single_mul]
  have h4 : windowVec N (truncatedColumn N E (b, i)) =
      E *ᵥ s - (E *ᵥ s - windowVec N (truncate N (E *ᵥ s))) := by rw [sub_sub_cancel, h3]
  rw [h4, Matrix.mulVec_sub]
  exact sub_mem h1 (mulVec_mem_bound ha' (by omega) (sub_windowVec_truncate_mem h2))

end Window

variable {k : Type u} [Field k]

/-- The window of the lattice of a matrix of Laurent series. -/
def matrixWindow {m : ℕ} (N : ℕ) (a : Matrix (Fin m) (Fin m) (LaurentSeries k)) :
    Submodule k (ULift.{u} (Fin m × Fin (2 * N)) → k) :=
  Submodule.span k (Set.range fun bi p ↦ truncatedColumn N a bi p.down)

/-- The window on the coordinates without the change of universe. -/
theorem matrixWindow_eq_map {m N : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k)) :
    matrixWindow N a = (Submodule.span k (Set.range (truncatedColumn N a))).map
      (LinearEquiv.funCongrLeft k k Equiv.ulift).toLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N : ℕ} {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}

/-- The matrix of a loop in a representation and its inverse have poles of order at most `N'`. -/
def HasLevel {m : ℕ} (e : Fin m → Fin m → H) (N' : ℕ) (g : LoopGroup k H k) : Prop :=
  ∀ a b, pointMatrix e g.val.ofConv a b ∈ degreeGE (-N' : ℤ) ∧
    pointMatrix e (inversePoint g.val.ofConv) a b ∈ degreeGE (-N' : ℤ)

/-- Over a chart about the point of `g₀` there are independent vectors in the windows of a
further representation, as many as the dimension of the window of `g₀`. -/
theorem exists_independentRows {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {m : ℕ}
    {e : Fin m → Fin m → H} (he : FDComod.IsComatrix (k := k) e)
    (hJ : ∀ j, Function.Injective (J j)) (N' : ℕ) {g₀ : LoopGroup k H k}
    {x₀ : MvPolynomial (Grassmannian.ProductVariables J) k →ₐ[k] k} (hg₀ : IsPointOf ρ J g₀ x₀) :
    ∃ (W : Matrix (Fin (Module.finrank k (matrixWindow N' (pointMatrix e g₀.val.ofConv))))
        (ULift.{u} (Fin m × Fin (2 * N')))
          (MvPolynomial (Grassmannian.ProductVariables J) k))
      (J' : _ → ULift.{u} (Fin m × Fin (2 * N'))), x₀ (W.submatrix id J').det ≠ 0 ∧
      ∀ x g, IsPointOf ρ J g x → HasLevel e N' g →
        ∀ a, (W.map x).row a ∈ matrixWindow N' (pointMatrix e g.val.ofConv) := by
  obtain ⟨E, hE⟩ := exists_movedMatrix ρ hμ he hJ hg₀.1
  obtain ⟨b, hli⟩ : ∃ b : Fin (Module.finrank k (matrixWindow N' (pointMatrix e g₀.val.ofConv))) →
      Fin m × ℕ, LinearIndependent k fun a (p : ULift.{u} (Fin m × Fin (2 * N'))) ↦
        truncatedColumn N' (pointMatrix e g₀.val.ofConv) (b a) p.down := by
    obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq k
      (Set.range fun bi (p : ULift.{u} (Fin m × Fin (2 * N'))) ↦
        truncatedColumn N' (pointMatrix e g₀.val.ofConv) bi p.down)
    choose b hb using hf
    exact ⟨b, (funext hb : (fun a ↦ _) = f) ▸ hli⟩
  let W : Matrix (Fin _) (ULift.{u} (Fin m × Fin (2 * N')))
      (MvPolynomial (Grassmannian.ProductVariables J) k) := Matrix.of fun a p ↦
    (E p.down.1 (b a).1).coeff ((p.down.2 : ℤ) - N' - (b a).2)
  have hW (x : MvPolynomial (Grassmannian.ProductVariables J) k →ₐ[k] k) (a) :
      (W.map x).row a = fun p ↦ truncatedColumn N' (E.map (mapCoeffAlgHom x)) (b a) p.down := rfl
  have hW₀ : (W.map x₀).row = fun a p ↦
      truncatedColumn N' (pointMatrix e g₀.val.ofConv) (b a) p.down := funext fun a ↦ by
    rw [hW, (hE x₀).1 hg₀]
  obtain ⟨J', hJ'⟩ := Grassmannian.exists_minor_isUnit (M := W.map x₀) (hW₀ ▸ hli)
  refine ⟨W, J', ?_, fun x g hx hg a ↦ ?_⟩
  · have h := hJ'.ne_zero
    rwa [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det] at h
  · rw [hW, matrixWindow_eq_map]
    exact ⟨_, truncatedColumn_mem (pointMatrix_mul_inv he _) (pointMatrix_inv_mul he _)
      (fun i j ↦ (hg i j).1) (fun i j ↦ (hg i j).2) ((hE x).2 g hx) _, rfl⟩

/-- Rows with a non-zero minor span a space of their number. -/
theorem finrank_span_row {ι : Type*} [Fintype ι] {r : ℕ} {A : Matrix (Fin r) ι k} {I : Fin r → ι}
    (hA : (A.submatrix id I).det ≠ 0) :
    Module.finrank k (Submodule.span k (Set.range A.row)) = r := by
  have hli : LinearIndependent k A.row := by
    refine Fintype.linearIndependent_iff.2 fun c hc a ↦ ?_
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hA (funext fun b ↦ by
      simpa [Matrix.vecMul, dotProduct, Matrix.row] using congrFun hc (I b))) a
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- The dimensions of the windows of a representation and of its dual. -/
theorem finrank_matrixWindow_add {m : ℕ} {e : Fin m → Fin m → H}
    (he : FDComod.IsComatrix (k := k) e) {N' : ℕ} {g : LoopGroup k H k} (hg : HasLevel e N' g) :
    Module.finrank k (matrixWindow N' (pointMatrix e g.val.ofConv)) +
      Module.finrank k (matrixWindow N' (pointMatrix e (inversePoint g.val.ofConv))ᵀ) =
        Fintype.card (Fin m × Fin (2 * N')) := by
  rw [matrixWindow_eq_map, matrixWindow_eq_map, LinearEquiv.finrank_map_eq,
    LinearEquiv.finrank_map_eq]
  exact finrank_truncatedColumns_add (pointMatrix_mul_inv he _) (pointMatrix_inv_mul he _)
    (fun i j ↦ (hg i j).1) fun i j ↦ (hg i j).2

/-- **The windows of a further representation over a chart**: near the point of `g₀` they are the
row spans of one matrix. -/
theorem exists_windowFamily {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {m : ℕ}
    {e : Fin m → Fin m → H} (he : FDComod.IsComatrix (k := k) e)
    (hJ : ∀ j, Function.Injective (J j)) {N' : ℕ} {g₀ : LoopGroup k H k}
    {x₀ : MvPolynomial (Grassmannian.ProductVariables J) k →ₐ[k] k} (hg₀ : IsPointOf ρ J g₀ x₀)
    (hl₀ : HasLevel e N' g₀) :
    ∃ (r : Fin (Fintype.card (ULift.{u} (Fin m × Fin (2 * N'))) + 1))
      (W : Matrix (Fin r) (ULift.{u} (Fin m × Fin (2 * N')))
        (MvPolynomial (Grassmannian.ProductVariables J) k))
      (J' : Fin r → ULift.{u} (Fin m × Fin (2 * N')))
      (f : MvPolynomial (Grassmannian.ProductVariables J) k),
      x₀ f ≠ 0 ∧ (W.submatrix id J').det ∣ f ∧
      ∀ x g, IsPointOf ρ J g x → HasLevel e N' g → x f ≠ 0 →
        matrixWindow N' (pointMatrix e g.val.ofConv) =
          Submodule.span k (Set.range (W.map x).row) := by
  let e' : Fin m → Fin m → H := fun i j ↦ antipode k (e j i)
  have he' : FDComod.IsComatrix (k := k) e' := he.transpose_antipode
  have hinv (g : LoopGroup k H k) : pointMatrix e' g.val.ofConv =
      (pointMatrix e (inversePoint g.val.ofConv))ᵀ := rfl
  have hinv' (g : LoopGroup k H k) : pointMatrix e' (inversePoint g.val.ofConv) =
      (pointMatrix e g.val.ofConv)ᵀ := by
    ext i j
    simp [pointMatrix, inversePoint, e', Hopf.antipode_antipode_of_comm]
  have hl' {g : LoopGroup k H k} (hg : HasLevel e N' g) : HasLevel e' N' g := fun a b ↦ by
    rw [hinv, hinv']
    exact ⟨(hg b a).2, (hg b a).1⟩
  obtain ⟨W, J', hW₀, hW⟩ := exists_independentRows ρ hμ he hJ N' hg₀
  obtain ⟨W', J'', hW'₀, hW'⟩ := exists_independentRows ρ hμ he' hJ N' hg₀
  refine ⟨⟨_, Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simp))⟩, W, J',
    (W.submatrix id J').det * (W'.submatrix id J'').det, ?_, dvd_mul_right _ _,
    fun x g hx hg hf ↦ ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hW₀ hW'₀
  rw [map_mul, mul_ne_zero_iff, AlgHom.map_det, AlgHom.map_det, AlgHom.mapMatrix_apply,
    AlgHom.mapMatrix_apply, ← Matrix.submatrix_map, ← Matrix.submatrix_map] at hf
  have hle : Submodule.span k (Set.range (W.map x).row) ≤
      matrixWindow N' (pointMatrix e g.val.ofConv) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 (hW x g hx hg))
  have hle' : Submodule.span k (Set.range (W'.map x).row) ≤
      matrixWindow N' (pointMatrix e' g.val.ofConv) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 (hW' x g hx (hl' hg)))
  have hsum {g : LoopGroup k H k} (hg : HasLevel e N' g) :
      Module.finrank k (matrixWindow N' (pointMatrix e g.val.ofConv)) +
        Module.finrank k (matrixWindow N' (pointMatrix e' g.val.ofConv)) =
          Fintype.card (Fin m × Fin (2 * N')) := finrank_matrixWindow_add he hg
  have h1 := hsum hg
  have h2 := hsum hl₀
  have h3 := Submodule.finrank_mono hle
  have h4 := Submodule.finrank_mono hle'
  rw [finrank_span_row hf.1] at h3
  rw [finrank_span_row hf.2] at h4
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_row hf.1]
  omega

end SatakeTheory

end
