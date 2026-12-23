import Canon.LanglandsStatement.Satake.Category
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Canon.Lemmas.SatakeTheory.Realisations.LocalMap

/-!
# Self-dual realisations

An affine group of finite type has a faithful matrix realisation by self-dual representations. For
such a realisation the lattices of all loops lie in the part of one dimension of the ambient, and so
do the modules of the Satake category.

## Main definitions and results

* `SatakeTheory.IsSelfDual`, with `SatakeTheory.exists_isSelfDual`.
* `SatakeTheory.IsSelfDual.loopClosedPoint_mem_dimensionLocus`, `SatakeTheory.IsSelfDual.isZeroOn`.
-/

noncomputable section

universe u

open AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A realisation by representations that are their own duals after a permutation of the
coordinates. -/
def IsSelfDual (ρ : MatrixRealisation k H) : Prop :=
  ∀ j, ∃ σ : Equiv.Perm (Fin (ρ.size j)), ∀ a b,
    ρ.coeff j (σ a) (σ b) = antipode k (ρ.coeff j b a)

/-- **Self-dual realisations exist.** -/
theorem exists_isSelfDual [Algebra.FiniteType k H] : ∃ ρ : MatrixRealisation k H, IsSelfDual ρ := by
  obtain ⟨n, c, hc, hadj⟩ := exists_comatrix_adjoin_eq_top k H
  let D : Fin n ⊕ Fin n → Fin n ⊕ Fin n → H :=
    Sum.elim (fun i => Sum.elim (c i) 0) fun i => Sum.elim 0 fun j => antipode k (c j i)
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let C : Fin (n + n) → Fin (n + n) → H := fun i j => D (e.symm i) (e.symm j)
  have hD : (∀ i j, Coalgebra.comul (R := k) (D i j) = ∑ l, D i l ⊗ₜ[k] D l j) ∧
      ∀ i j, Coalgebra.counit (R := k) (D i j) = if i = j then 1 else 0 := by
    have hc' := hc.transpose_antipode
    refine ⟨?_, ?_⟩
    · rintro (i | i) (j | j)
      · simpa [D] using hc.1 i j
      · simp [D]
      · simp [D]
      · simpa [D] using hc'.1 i j
    · rintro (i | i) (j | j)
      · simpa [D] using hc.2 i j
      · simp [D]
      · simp [D]
      · simpa [D] using hc'.2 i j
  have hC : FDComod.IsComatrix (k := k) C :=
    ⟨fun i j => (hD.1 _ _).trans
        (e.symm.sum_comp fun l => D (e.symm i) l ⊗ₜ[k] D l (e.symm j)).symm,
      fun i j => (hD.2 _ _).trans (by simp)⟩
  refine ⟨⟨1, fun _ => n + n, fun _ => C, fun _ => hC, eq_top_iff.2 ?_⟩, fun j =>
    ⟨e.symm.trans ((Equiv.sumComm _ _).trans e), fun a b => ?_⟩⟩
  · rw [← hadj]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨p, rfl⟩
    refine Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨e (.inl p.1),
      Set.mem_iUnion.2 ⟨e (.inl p.2), Or.inl ?_⟩⟩⟩
    simp [C, D]
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [C, D, Hopf.antipode_antipode_of_comm]

/-- The windows of a matrix and of the matrix in permuted coordinates. -/
theorem finrank_matrixWindow_submatrix {m N : ℕ} (A : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (σ : Equiv.Perm (Fin m)) :
    Module.finrank k (matrixWindow N (A.submatrix σ σ)) = Module.finrank k (matrixWindow N A) := by
  let τ : ULift.{u} (Fin m × Fin (2 * N)) ≃ ULift.{u} (Fin m × Fin (2 * N)) :=
    Equiv.ulift.trans ((σ.prodCongr (Equiv.refl _)).trans Equiv.ulift.symm)
  refine Eq.trans (congrArg (fun V : Submodule k _ => Module.finrank k V) ?_)
    (LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft k k τ) (matrixWindow N A))
  rw [matrixWindow, matrixWindow, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span k) ((σ.prodCongr (Equiv.refl ℕ)).surjective.range_comp
    (LinearEquiv.funCongrLeft k k τ ∘ fun bi p => LaurentSeries.truncatedColumn N A bi p.down))

variable {ρ : MatrixRealisation k H} {N : ℕ}

/-- The lattices of loops have the middle dimension. -/
theorem IsSelfDual.finrank_window (hρ : IsSelfDual ρ) {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (j : Fin ρ.count) : Module.finrank k (ρ.window N g j) = N * ρ.size j := by
  obtain ⟨σ, hσ⟩ := hρ j
  have h := finrank_matrixWindow_add (ρ.isComatrix j) (hasLevel_of_isBounded ρ hg j)
  have h' : (pointMatrix (ρ.coeff j) (inversePoint g.val.ofConv)).transpose =
      (pointMatrix (ρ.coeff j) g.val.ofConv).submatrix σ σ :=
    Matrix.ext fun a b => congrArg g.val.ofConv (hσ a b).symm
  rw [h', finrank_matrixWindow_submatrix, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  refine Nat.eq_of_mul_eq_mul_left two_pos ((two_mul _).trans (h.trans ?_))
  ring

/-- **The lattices of loops lie in the part of one dimension.** -/
theorem IsSelfDual.loopClosedPoint_mem_dimensionLocus (hρ : IsSelfDual ρ)
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ρ.loopClosedPoint N g ∈ dimensionLocus (ρ.latticeAmbient N k) (∑ j, (N * ρ.size j) ^ 2) := by
  obtain ⟨d, J, hJ, x, hx⟩ := ρ.exists_pointMatrix g N
  have hd (j : Fin ρ.count) : (d j : ℕ) = N * ρ.size j := by
    rw [← hρ.finrank_window hg, hx j, finrank_span_row (I := J j)]
    rw [ρ.pointMatrix_submatrix hJ, Matrix.det_one]
    exact one_ne_zero
  have h := ρ.mem_dimensionLocus_of_mem_standardChart N hJ
    ⟨_, ((ρ.loopClosedPoint_eq_standardChart_iff hJ g x).2 hx).symm⟩
  convert h using 3 with j
  have hc : ρ.size j * (2 * N) - N * ρ.size j = N * ρ.size j := by
    rw [Nat.sub_eq_iff_eq_add] <;> nlinarith
  rw [hd, Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hc]
  ring

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}

theorem IsSelfDual.schubertVariety_subset_dimensionLocus (hρ : IsSelfDual ρ) (l : X →+ ℤ) :
    ρ.schubertVariety P N l ⊆ dimensionLocus (ρ.latticeAmbient N k) (∑ j, (N * ρ.size j) ^ 2) := by
  have := ρ.smooth_latticeAmbient N k
  refine closure_minimal ?_ (isClosed_of_cover (pairwise_disjoint_dimensionLocus _)
    (iSup_dimensionLocus _) _)
  rintro _ ⟨g, ⟨hg, -⟩, rfl⟩
  exact hρ.loopClosedPoint_mem_dimensionLocus hg

/-- **The modules of the Satake category vanish off the part of one dimension.** -/
theorem IsSelfDual.isZeroOn [CharZero k] (hρ : IsSelfDual ρ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsSatakeModule P N M) {V : (ρ.latticeAmbient N k).left.Opens}
    (hV : Disjoint V (dimensionLocus _ (∑ j, (N * ρ.size j) ^ 2))) : IsZeroOn M V := by
  obtain ⟨S, hS⟩ := hM.2.1
  refine hS V (Set.disjoint_left.2 fun x hx hxS => ?_)
  obtain ⟨l, -, hl⟩ := Set.mem_iUnion₂.1 hxS
  exact hV.le_bot ⟨hx, hρ.schubertVariety_subset_dimensionLocus l hl⟩

end SatakeTheory

end
