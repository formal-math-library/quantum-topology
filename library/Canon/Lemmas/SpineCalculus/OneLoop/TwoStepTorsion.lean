/-
Torsion of a complex of length two with homology in degrees one and two.
-/
import Canon.Lemmas.Torsion.HomologyCertificate
import Canon.Lemmas.Torsion.MatrixComplex
import Canon.Lemmas.Torsion.Unique
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Torsion of complexes of length two with homology

Let `C₂ → C₁ → C₀` be given by matrices, with cycles `z₂`, `z₁`, as many in each degree, and
chains `b₂`, `b₁` such that `z₂ b₂`, `∂b₂ z₁ b₁` and `∂b₁` are as many vectors as the dimensions.
If their three determinants do not vanish, the cycles give bases of the homology, and the torsion
in these bases is `d₁ / (d₀ d₂)` up to sign.

## Main results

* `SpineCalculus.exists_homology_basis_and_torsion`: the bases and the torsion.
* `SpineCalculus.det_ne_zero_of_spanning`: if the cycles span the homology in degree one, `d₁`
  does not vanish when `d₀` and `d₂` do not.
-/

noncomputable section

open CategoryTheory Finset Matrix Torsion

namespace SpineCalculus

universe u

variable {F : Type u} [Field F]

section Frame

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a family of vectors, listed by an equivalence with the coordinates. -/
def frameDet (σ : ι ≃ κ) (w : κ → ι → F) : F :=
  (Matrix.of fun i j => w (σ j) i).det

/-- A family with non-zero determinant is a basis. -/
theorem exists_basis_of_frameDet_ne_zero {σ : ι ≃ κ} {w : κ → ι → F} (h : frameDet σ w ≠ 0) :
    ∃ b : Module.Basis κ F (ι → F), ∀ x, b x = w x := by
  have hu : IsUnit ((Pi.basisFun F ι).det (w ∘ σ)) := by
    rw [Module.Basis.det_apply, show (Pi.basisFun F ι).toMatrix (w ∘ σ) =
      Matrix.of fun i j => w (σ j) i by ext i j; simp [Module.Basis.toMatrix_apply]]
    exact h.isUnit
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det (Pi.basisFun F ι)).2 hu
  refine ⟨(Module.Basis.mk hli hsp.ge).reindex σ, fun x => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply, Function.comp_apply,
    Equiv.apply_symm_apply]

/-- A family that spans has non-zero determinant. -/
theorem frameDet_ne_zero_of_span {σ : ι ≃ κ} {w : κ → ι → F}
    (h : ⊤ ≤ Submodule.span F (Set.range w)) : frameDet σ w ≠ 0 := by
  have hsp : ⊤ ≤ Submodule.span F (Set.range (w ∘ σ)) := by
    rwa [σ.surjective.range_comp]
  have hli : LinearIndependent F (w ∘ σ) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp (by simp)
  have hu := (Module.Basis.is_basis_iff_det (Pi.basisFun F ι)).1 ⟨hli, top_le_iff.1 hsp⟩
  rw [Module.Basis.det_apply, show (Pi.basisFun F ι).toMatrix (w ∘ σ) =
    Matrix.of fun i j => w (σ j) i by ext i j; simp [Module.Basis.toMatrix_apply]] at hu
  exact hu.ne_zero

end Frame

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
  {N : ℕ → ℕ} (e : ∀ k, ι k ≃ Fin (N k))

/-- The bracket of the vectors of a family in the standard basis is its determinant, up to
sign. -/
theorem bracket_matrixBasis_eq_or (i : ℕ) {L : ℕ} {κ : Type*} (σ : ι i ≃ κ) (w : κ → ι i → F)
    (φ : Fin L ≃ κ) (v : Fin L → (matrixComplex M hM).X i) (hv : ∀ x, v x = w (φ x)) :
    bracket (matrixBasis M hM e i) v = frameDet σ w ∨
      bracket (matrixBasis M hM e i) v = -frameDet σ w := by
  have hL : L = N i := by
    simpa using Fintype.card_congr ((φ.trans σ.symm).trans (e i))
  subst hL
  unfold bracket
  rw [dif_pos rfl, Module.Basis.det_apply]
  let π : Equiv.Perm (ι i) := ((e i).trans φ).trans σ.symm
  have hmat : (matrixBasis M hM e i).toMatrix (v ∘ Fin.cast rfl) =
      ((Matrix.of fun a b => w (σ b) a).submatrix id π).submatrix (e i).symm (e i).symm := by
    ext x y
    refine ((Module.Basis.toMatrix_apply _ _ _ _).trans (matrixBasis_repr M hM e i _ x)).trans ?_
    exact (congrFun (hv y) _).trans (by simp [π])
  rw [hmat, det_submatrix_equiv_self, det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs, frameDet]

variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
  (σ₂ : ι 2 ≃ Fin n ⊕ P) (σ₁ : ι 1 ≃ (P ⊕ Fin n) ⊕ Q) (σ₀ : ι 0 ≃ Q)
  (z₂ : Fin n → ι 2 → F) (b₂ : P → ι 2 → F) (z₁ : Fin n → ι 1 → F) (b₁ : Q → ι 1 → F)

omit [∀ n, DecidableEq (ι n)] [Fintype P] [Fintype Q] in
/-- The middle family: the boundaries of `b₂`, the cycles `z₁` and the chains `b₁`. -/
def middleFamily : (P ⊕ Fin n) ⊕ Q → ι 1 → F :=
  Sum.elim (Sum.elim (fun p => M 1 *ᵥ b₂ p) z₁) b₁

/-- The ranks of the boundaries. -/
def splitRank (P Q : Type*) [Fintype P] [Fintype Q] (i : ℕ) : ℕ :=
  if i = 1 then Fintype.card Q else if i = 2 then Fintype.card P else 0

/-- The chains whose boundaries span the boundaries. -/
def splitChains (i : ℕ) : Fin (splitRank P Q i) → (matrixComplex M hM).X i :=
  match i with
  | 1 => fun j => b₁ ((Fintype.equivFin Q).symm (Fin.cast (by simp [splitRank]) j))
  | 2 => fun j => b₂ ((Fintype.equivFin P).symm (Fin.cast (by simp [splitRank]) j))
  | 0 => fun _ => 0
  | _ + 3 => fun _ => 0

/-- The cycles that give the homology in degrees one and two. -/
def splitCycles {C : ChainComplex (ModuleCat.{u} F) ℕ} (y₁ : Fin n → C.cycles 1)
    (y₂ : Fin n → C.cycles 2) (i : ℕ) :
    Fin (if i = 1 ∨ i = 2 then n else 0) → C.cycles i :=
  match i with
  | 1 => fun j => y₁ (Fin.cast (by simp) j)
  | 2 => fun j => y₂ (Fin.cast (by simp) j)
  | 0 => fun _ => 0
  | _ + 3 => fun _ => 0

omit [∀ n, DecidableEq (ι n)] in
/-- A boundary is a combination of those of the chains `b₂`. -/
theorem exists_mulVec_eq_sum (hz₂ : ∀ x, M 1 *ᵥ z₂ x = 0)
    {B₂ : Module.Basis (Fin n ⊕ P) F (ι 2 → F)} (hB₂ : ∀ x, B₂ x = Sum.elim z₂ b₂ x)
    (x : ι 2 → F) : ∃ g : P → F, M 1 *ᵥ x = ∑ p, g p • (M 1 *ᵥ b₂ p) := by
  refine ⟨fun p => B₂.repr x (Sum.inr p), ?_⟩
  conv_lhs => rw [← B₂.sum_repr x]
  rw [Fintype.sum_sum_type, mulVec_add, mulVec_sum, mulVec_sum]
  simp [hB₂, mulVec_smul, hz₂]

omit [∀ n, DecidableEq (ι n)] in
include hM in
/-- A cycle of degree one is a combination of `z₁` up to the boundary of one of `b₂`. -/
theorem sub_sum_coord_eq_mulVec (hz₁ : ∀ x, M 0 *ᵥ z₁ x = 0)
    {B₁ : Module.Basis ((P ⊕ Fin n) ⊕ Q) F (ι 1 → F)}
    (hB₁ : ∀ x, B₁ x = middleFamily M b₂ z₁ b₁ x) {B₀ : Module.Basis Q F (ι 0 → F)}
    (hB₀ : ∀ q, B₀ q = M 0 *ᵥ b₁ q) (v : ι 1 → F) (hv : M 0 *ᵥ v = 0) :
    v - ∑ x, B₁.coord (.inl (.inr x)) v • z₁ x =
      M 1 *ᵥ ∑ p, B₁.coord (.inl (.inl p)) v • b₂ p := by
  have hdec : v = (∑ p, B₁.repr v (Sum.inl (Sum.inl p)) • (M 1 *ᵥ b₂ p)) +
      (∑ x, B₁.repr v (Sum.inl (Sum.inr x)) • z₁ x) +
        ∑ q, B₁.repr v (Sum.inr q) • b₁ q := by
    conv_lhs => rw [← B₁.sum_repr v]
    simp [Fintype.sum_sum_type, hB₁, middleFamily]
  have hq : ∀ q, B₁.repr v (Sum.inr q) = 0 := by
    have h0 : ∑ q, B₁.repr v (Sum.inr q) • (M 0 *ᵥ b₁ q) = 0 := by
      have hMM : ∀ p, M 0 *ᵥ (M 1 *ᵥ b₂ p) = 0 := fun p => by
        rw [mulVec_mulVec, hM 0, zero_mulVec]
      have hv' := hv
      rw [hdec] at hv'
      simpa [mulVec_add, mulVec_sum, mulVec_smul, hMM, hz₁] using hv'
    simp only [← hB₀] at h0
    exact fun q => Fintype.linearIndependent_iff.1 B₀.linearIndependent _ h0 q
  simp only [mulVec_sum, mulVec_smul, Module.Basis.coord_apply]
  conv_lhs => arg 1; rw [hdec]
  simp [hq]

omit [∀ n, DecidableEq (ι n)] [Fintype Q] in
/-- A cycle of degree two is a combination of `z₂`. -/
theorem sub_sum_coord_eq_zero (hz₂ : ∀ x, M 1 *ᵥ z₂ x = 0)
    {B₂ : Module.Basis (Fin n ⊕ P) F (ι 2 → F)} (hB₂ : ∀ x, B₂ x = Sum.elim z₂ b₂ x)
    {B₁ : Module.Basis ((P ⊕ Fin n) ⊕ Q) F (ι 1 → F)}
    (hB₁ : ∀ x, B₁ x = middleFamily M b₂ z₁ b₁ x) (v : ι 2 → F) (hv : M 1 *ᵥ v = 0) :
    v - ∑ x, B₂.coord (.inl x) v • z₂ x = 0 := by
  have hdec : v = (∑ x, B₂.repr v (Sum.inl x) • z₂ x) +
      ∑ p, B₂.repr v (Sum.inr p) • b₂ p := by
    conv_lhs => rw [← B₂.sum_repr v]
    simp [Fintype.sum_sum_type, hB₂]
  have hp : ∀ p, B₂.repr v (Sum.inr p) = 0 := by
    have h0 : ∑ p, B₂.repr v (Sum.inr p) • (M 1 *ᵥ b₂ p) = 0 := by
      have hv' := hv
      rw [hdec] at hv'
      simpa [mulVec_add, mulVec_sum, mulVec_smul, hz₂] using hv'
    have hli := B₁.linearIndependent.comp (fun p => Sum.inl (Sum.inl p))
      (Sum.inl_injective.comp Sum.inl_injective)
    rw [show (⇑B₁ ∘ fun p => Sum.inl (Sum.inl p)) = fun p => M 1 *ᵥ b₂ p from
      funext fun p => hB₁ _] at hli
    exact fun p => Fintype.linearIndependent_iff.1 hli _ h0 p
  simp only [Module.Basis.coord_apply]
  conv_lhs => arg 1; rw [hdec]
  simp [hp]

omit [∀ n, DecidableEq (ι n)] in
/-- The cycles give bases of the homology. -/
theorem exists_homology_bases (hemp : ∀ i, IsEmpty (ι (i + 3)))
    (hz₂ : ∀ x, M 1 *ᵥ z₂ x = 0) (hz₁ : ∀ x, M 0 *ᵥ z₁ x = 0)
    {B₂ : Module.Basis (Fin n ⊕ P) F (ι 2 → F)} (hB₂ : ∀ x, B₂ x = Sum.elim z₂ b₂ x)
    {B₁ : Module.Basis ((P ⊕ Fin n) ⊕ Q) F (ι 1 → F)}
    (hB₁ : ∀ x, B₁ x = middleFamily M b₂ z₁ b₁ x) {B₀ : Module.Basis Q F (ι 0 → F)}
    (hB₀ : ∀ q, B₀ q = M 0 *ᵥ b₁ q) :
    ∃ (h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) F
        ((matrixComplex M hM).homology k))
      (y₁ : Fin n → (matrixComplex M hM).cycles 1) (y₂ : Fin n → (matrixComplex M hM).cycles 2),
      ∀ x, ((matrixComplex M hM).iCycles 1).hom (y₁ x) = z₁ x ∧
        ((matrixComplex M hM).homologyπ 1).hom (y₁ x) = h 1 (Fin.cast (by simp) x) ∧
        ((matrixComplex M hM).iCycles 2).hom (y₂ x) = z₂ x ∧
        ((matrixComplex M hM).homologyπ 2).hom (y₂ x) = h 2 (Fin.cast (by simp) x) := by
  classical
  set C := matrixComplex M hM with hC
  have hd : ∀ i (x : ι (i + 1) → F), (C.d (i + 1) i).hom x = M i *ᵥ x :=
    fun i x => matrixComplex_d_apply M hM i x
  choose y₁ hy₁ using fun x => exists_cycle_of_d_eq_zero C 0 (z₁ x) ((hd 0 _).trans (hz₁ x))
  choose y₂ hy₂ using fun x => exists_cycle_of_d_eq_zero C 1 (z₂ x) ((hd 1 _).trans (hz₂ x))
  have hX : ∀ i, Subsingleton (C.X (i + 3)) := fun i => by
    have := hemp i
    show Subsingleton (ι (i + 3) → F)
    infer_instance
  have h1 : ∃ h : Module.Basis (Fin n) F (C.homology 1),
      ∀ x, h x = (C.homologyπ 1).hom (y₁ x) := by
    refine exists_basis_homology C 1 y₁ (fun x => (B₁.coord (Sum.inl (Sum.inr x)) : C.X 1 →ₗ[F] F))
      (fun x w => ?_) (fun x x' => ?_) (fun y => ?_)
    · obtain ⟨g, hg⟩ := exists_mulVec_eq_sum M z₂ b₂ hz₂ hB₂ w
      refine (congrArg (B₁.coord (Sum.inl (Sum.inr x))) ((hd 1 w).trans hg)).trans ?_
      rw [map_sum]
      refine sum_eq_zero fun p _ => ?_
      rw [map_smul, show M 1 *ᵥ b₂ p = B₁ (Sum.inl (Sum.inl p)) from (hB₁ (.inl (.inl p))).symm]
      simp
    · refine (congrArg (B₁.coord (Sum.inl (Sum.inr x))) (hy₁ x')).trans ?_
      rw [show z₁ x' = B₁ (Sum.inl (Sum.inr x')) from (hB₁ (.inl (.inr x'))).symm]
      simp [Finsupp.single_apply, eq_comm]
    · have hv := (hd 0 _).symm.trans (d_iCycles_apply C 1 0 y)
      refine ⟨∑ p, B₁.coord (.inl (.inl p)) ((C.iCycles 1).hom y) • b₂ p, (hd 1 _).trans ?_⟩
      refine (sub_sum_coord_eq_mulVec M hM b₂ z₁ b₁ hz₁ hB₁ hB₀ _ hv).symm.trans ?_
      simp only [hy₁]
      rfl
  have h2 : ∃ h : Module.Basis (Fin n) F (C.homology 2),
      ∀ x, h x = (C.homologyπ 2).hom (y₂ x) := by
    refine exists_basis_homology C 2 y₂ (fun x => (B₂.coord (Sum.inl x) : C.X 2 →ₗ[F] F))
      (fun x w => ?_) (fun x x' => ?_) (fun y => ?_)
    · rw [(hX 0).elim w 0, map_zero]
      exact (B₂.coord (Sum.inl x)).map_zero
    · refine (congrArg (B₂.coord (Sum.inl x)) (hy₂ x')).trans ?_
      rw [show z₂ x' = B₂ (Sum.inl x') from (hB₂ (.inl x')).symm]
      simp [Finsupp.single_apply, eq_comm]
    · have hv := (hd 1 _).symm.trans (d_iCycles_apply C 2 1 y)
      refine ⟨0, (map_zero _).trans ?_⟩
      refine (sub_sum_coord_eq_zero M z₂ b₂ z₁ b₁ hz₂ hB₂ hB₁ _ hv).symm.trans ?_
      simp only [hy₂]
      rfl
  obtain ⟨H₁, hH₁⟩ := h1
  obtain ⟨H₂, hH₂⟩ := h2
  have hsur : ∀ v : ι 0 → F, M 0 *ᵥ (∑ q, B₀.repr v q • b₁ q) = v := fun v => by
    simp only [mulVec_sum, mulVec_smul, ← hB₀]
    exact B₀.sum_repr _
  have h0 : Subsingleton (C.homology 0) := Torsion.subsingleton_homology C 0 fun y =>
    ⟨_, (hd 0 _).trans (hsur ((C.iCycles 0).hom y))⟩
  have h3 : ∀ i, Subsingleton (C.homology (i + 3)) := fun i =>
    Torsion.subsingleton_homology C (i + 3) fun y => ⟨0, (hX i).elim _ _⟩
  let h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) F (C.homology k) := fun k =>
    match k with
    | 0 => (Module.Basis.empty _ : Module.Basis (Fin 0) F (C.homology 0)).reindex
        (finCongr (by simp))
    | 1 => H₁.reindex (finCongr (by simp))
    | 2 => H₂.reindex (finCongr (by simp))
    | i + 3 =>
      haveI := h3 i
      (Module.Basis.empty _ : Module.Basis (Fin 0) F (C.homology (i + 3))).reindex
        (finCongr (by simp))
  refine ⟨h, y₁, y₂, fun x => ⟨hy₁ x, ?_, hy₂ x, ?_⟩⟩
  · simp [h, hH₁]
    rfl
  · simp [h, hH₂]
    rfl

omit [∀ n, DecidableEq (ι n)] in
/-- The chains and the cycles split the complex. -/
theorem isSplitting_twoStep (hemp : ∀ i, IsEmpty (ι (i + 3)))
    (hz₂ : ∀ x, M 1 *ᵥ z₂ x = 0)
    {B₂ : Module.Basis (Fin n ⊕ P) F (ι 2 → F)} (hB₂ : ∀ x, B₂ x = Sum.elim z₂ b₂ x)
    {B₁ : Module.Basis ((P ⊕ Fin n) ⊕ Q) F (ι 1 → F)}
    (hB₁ : ∀ x, B₁ x = middleFamily M b₂ z₁ b₁ x) {B₀ : Module.Basis Q F (ι 0 → F)}
    (hB₀ : ∀ q, B₀ q = M 0 *ᵥ b₁ q)
    {h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) F
      ((matrixComplex M hM).homology k)}
    {y₁ : Fin n → (matrixComplex M hM).cycles 1} {y₂ : Fin n → (matrixComplex M hM).cycles 2}
    (hH₁ : ∀ x, ((matrixComplex M hM).homologyπ 1).hom (y₁ x) = h 1 (Fin.cast (by simp) x))
    (hH₂ : ∀ x, ((matrixComplex M hM).homologyπ 2).hom (y₂ x) = h 2 (Fin.cast (by simp) x)) :
    IsSplitting (matrixComplex M hM) h (splitChains M hM b₂ b₁) (splitCycles y₁ y₂) := by
  classical
  set C := matrixComplex M hM with hC
  have hd : ∀ i (x : ι (i + 1) → F), (C.d (i + 1) i).hom x = M i *ᵥ x :=
    fun i x => matrixComplex_d_apply M hM i x
  have hX : ∀ i, Subsingleton (C.X (i + 3)) := fun i => by
    have := hemp i
    show Subsingleton (ι (i + 3) → F)
    infer_instance
  set r := splitRank P Q
  set b := splitChains M hM b₂ b₁ with hb
  refine ⟨by simp [splitRank], fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · match i with
    | 0 =>
      have := B₀.linearIndependent.comp (fun j : Fin (r 1) =>
        (Fintype.equivFin Q).symm (Fin.cast (by simp [r, splitRank]) j))
            (fun a b hab => by simpa using hab)
      rw [show boundarySeq C b 1 0 = fun j =>
          (B₀ ((Fintype.equivFin Q).symm (Fin.cast (by simp [splitRank]) j)) : C.X 0) from
        funext fun j => (hd 0 _).trans (hB₀ _).symm]
      exact this
    | 1 =>
      have := B₁.linearIndependent.comp (fun j : Fin (r 2) => Sum.inl (Sum.inl
        ((Fintype.equivFin P).symm (Fin.cast (by simp [r, splitRank]) j))))
        (fun a b hab => by simpa using hab)
      rw [show boundarySeq C b 2 1 = fun j => (B₁ (Sum.inl (Sum.inl
          ((Fintype.equivFin P).symm (Fin.cast (by simp [splitRank]) j)))) : C.X 1) from
        funext fun j => (hd 1 _).trans (hB₁ (Sum.inl (Sum.inl _))).symm]
      exact this
    | i + 2 =>
      have : IsEmpty (Fin (r (i + 3))) := by simp [r, splitRank]; infer_instance
      exact linearIndependent_empty_type
  · match i with
    | 0 =>
      intro x _
      have key : ∀ v : ι 0 → F, v = ∑ q, B₀.repr v q • B₀ q := fun v => (B₀.sum_repr v).symm
      rw [key x]
      refine sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨Fin.cast (by simp [splitRank]) (Fintype.equivFin Q q), ?_⟩)
      refine (hd 0 _).trans ?_
      simp [b, splitChains, hB₀]
      rfl
    | 1 =>
      rintro _ ⟨x, rfl⟩
      obtain ⟨g, hg⟩ := exists_mulVec_eq_sum M z₂ b₂ hz₂ hB₂ x
      rw [show (C.d 2 1).hom x = ∑ p, g p • (M 1 *ᵥ b₂ p) from (hd 1 x).trans hg]
      refine sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨Fin.cast (by simp [splitRank]) (Fintype.equivFin P p), ?_⟩)
      refine (hd 1 _).trans ?_
      simp [b, splitChains]
      rfl
    | i + 2 =>
      rintro _ ⟨x, rfl⟩
      rw [(hX i).elim x 0, map_zero]
      exact zero_mem _
  · match i, j with
    | 0, j => exact (Fin.cast (by simp) j : Fin 0).elim0
    | 1, j => simp [splitCycles, hH₁]
    | 2, j => simp [splitCycles, hH₂]
    | i + 3, j => exact (Fin.cast (by simp) j : Fin 0).elim0

/-- **The homology bases and the torsion**: three non-zero determinants make the cycles bases of
the homology, with torsion `d₁ / (d₀ d₂)` up to sign. -/
theorem exists_homology_basis_and_torsion (hemp : ∀ i, IsEmpty (ι (i + 3)))
    (hz₂ : ∀ x, M 1 *ᵥ z₂ x = 0) (hz₁ : ∀ x, M 0 *ᵥ z₁ x = 0)
    (hd₂ : frameDet σ₂ (Sum.elim z₂ b₂) ≠ 0)
    (hd₁ : frameDet σ₁ (middleFamily M b₂ z₁ b₁) ≠ 0)
    (hd₀ : frameDet σ₀ (fun q => M 0 *ᵥ b₁ q) ≠ 0) :
    ∃ (h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) F
        ((matrixComplex M hM).homology k))
      (y₁ : Fin n → (matrixComplex M hM).cycles 1) (y₂ : Fin n → (matrixComplex M hM).cycles 2),
      (∀ x, ((matrixComplex M hM).iCycles 1).hom (y₁ x) = z₁ x ∧
        ((matrixComplex M hM).homologyπ 1).hom (y₁ x) = h 1 (Fin.cast (by simp) x) ∧
        ((matrixComplex M hM).iCycles 2).hom (y₂ x) = z₂ x ∧
        ((matrixComplex M hM).homologyπ 2).hom (y₂ x) = h 2 (Fin.cast (by simp) x)) ∧
      (torsion (matrixComplex M hM) (matrixBasis M hM e) h =
          frameDet σ₁ (middleFamily M b₂ z₁ b₁) /
            (frameDet σ₀ (fun q => M 0 *ᵥ b₁ q) * frameDet σ₂ (Sum.elim z₂ b₂)) ∨
        torsion (matrixComplex M hM) (matrixBasis M hM e) h =
          -(frameDet σ₁ (middleFamily M b₂ z₁ b₁) /
            (frameDet σ₀ (fun q => M 0 *ᵥ b₁ q) * frameDet σ₂ (Sum.elim z₂ b₂)))) := by
  classical
  obtain ⟨B₂, hB₂⟩ := exists_basis_of_frameDet_ne_zero hd₂
  obtain ⟨B₁, hB₁⟩ := exists_basis_of_frameDet_ne_zero hd₁
  obtain ⟨B₀, hB₀⟩ := exists_basis_of_frameDet_ne_zero hd₀
  set C := matrixComplex M hM with hC
  have hd : ∀ i (x : ι (i + 1) → F), (C.d (i + 1) i).hom x = M i *ᵥ x :=
    fun i x => matrixComplex_d_apply M hM i x
  obtain ⟨h, y₁, y₂, hy⟩ :=
    exists_homology_bases M hM z₂ b₂ z₁ b₁ hemp hz₂ hz₁ hB₂ hB₁ hB₀
  refine ⟨h, y₁, y₂, hy, ?_⟩
  have hy₁ := fun x => (hy x).1
  have hy₂ := fun x => (hy x).2.2.1
  have hs := isSplitting_twoStep M hM z₂ b₂ z₁ b₁ hemp hz₂ hB₂ hB₁ hB₀
    (fun x => (hy x).2.1) (fun x => (hy x).2.2.2)
  set r := splitRank P Q
  set b := splitChains M hM b₂ b₁
  set z := splitCycles y₁ y₂
  have hN : ∀ i, 2 < i → N i = 0 := fun i hi => by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
    have := hemp k
    have hc := Fintype.card_congr (e (k + 3))
    rw [Fintype.card_eq_zero, Fintype.card_fin] at hc
    exact hc.symm
  rw [torsion_eq_prod hs (matrixBasis M hM e) 2 hN, prod_range_succ, prod_range_succ,
    prod_range_succ, prod_range_zero, one_mul]
  -- the three brackets
  let φ₀ : Fin (r 1 + (if 0 = 1 ∨ 0 = 2 then n else 0) + r 0) ≃ Q :=
    (finCongr (by simp [r, splitRank])).trans (Fintype.equivFin Q).symm
  let φ₁ : Fin (r 2 + (if 1 = 1 ∨ 1 = 2 then n else 0) + r 1) ≃ (P ⊕ Fin n) ⊕ Q :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (finSumFinEquiv.symm.trans (Equiv.sumCongr
      ((finCongr (by simp [r, splitRank])).trans (Fintype.equivFin P).symm) (finCongr (by simp))))
      ((finCongr (by simp [r, splitRank])).trans (Fintype.equivFin Q).symm))
  let φ₂ : Fin (r 3 + (if 2 = 1 ∨ 2 = 2 then n else 0) + r 2) ≃ Fin n ⊕ P :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (finCongr (by simp [r, splitRank]))
      ((finCongr (by simp [r, splitRank])).trans (Fintype.equivFin P).symm))
  have e0 := bracket_matrixBasis_eq_or M hM e 0 σ₀ (fun q => M 0 *ᵥ b₁ q) φ₀
    (juxtaposed C b z 1 0) fun x => by
      induction x using Fin.addCases with
      | left x =>
        induction x using Fin.addCases with
        | left x =>
          exact (juxtaposed_boundary C b z 0 x).trans
            ((hd 0 _).trans (congrArg (fun q => M 0 *ᵥ b₁ q)
              (congrArg (Fintype.equivFin Q).symm (Fin.ext (by simp)))))
        | right x => exact (Fin.cast (by simp) x : Fin 0).elim0
      | right x => exact (Fin.cast (by simp [r, splitRank]) x : Fin 0).elim0
  have e1 := bracket_matrixBasis_eq_or M hM e 1 σ₁ (middleFamily M b₂ z₁ b₁) φ₁
    (juxtaposed C b z 2 1) fun x => by
      induction x using Fin.addCases with
      | left x =>
        induction x using Fin.addCases with
        | left x =>
          refine (juxtaposed_boundary C b z 1 x).trans ((hd 1 _).trans ?_)
          simp [φ₁, b, splitChains, middleFamily]
          rfl
        | right x =>
          refine (juxtaposed_cycle C b z 1 x).trans ((hy₁ _).trans ?_)
          simp [φ₁, middleFamily]
          rfl
      | right x =>
        refine (juxtaposed_chain C b z 1 x).trans ?_
        simp [φ₁, b, splitChains, middleFamily]
        rfl
  have e2 := bracket_matrixBasis_eq_or M hM e 2 σ₂ (Sum.elim z₂ b₂) φ₂
    (juxtaposed C b z 3 2) fun x => by
      induction x using Fin.addCases with
      | left x =>
        induction x using Fin.addCases with
        | left x => exact (Fin.cast (by simp [r, splitRank]) x : Fin 0).elim0
        | right x =>
          refine (juxtaposed_cycle C b z 2 x).trans ((hy₂ _).trans ?_)
          have : φ₂ (Fin.castAdd (r 2) (Fin.natAdd (r 3) x)) =
              Sum.inl (Fin.cast (by simp) x) := by
            simp only [φ₂, Equiv.trans_apply]
            rw [finSumFinEquiv_symm_apply_castAdd]
            refine congrArg Sum.inl (Fin.ext ?_)
            show r 3 + (x : ℕ) = x
            simp [r, splitRank]
          rw [this]
          rfl
      | right x =>
        refine (juxtaposed_chain C b z 2 x).trans ?_
        simp [φ₂, b, splitChains]
        rfl
  rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
    rw [e0, e1, e2] <;> simp <;> first | (left; field_simp; done) | (right; field_simp)

/-- **The converse**: if the first and the last determinant are not zero and every cycle of degree
one is a combination of `z₁` up to a boundary, the middle determinant is not zero. -/
theorem det_ne_zero_of_spanning (hz₂ : ∀ x, M 1 *ᵥ z₂ x = 0)
    (hd₂ : frameDet σ₂ (Sum.elim z₂ b₂) ≠ 0) (hd₀ : frameDet σ₀ (fun q => M 0 *ᵥ b₁ q) ≠ 0)
    (hspan : ∀ v, M 0 *ᵥ v = 0 → ∃ (g : Fin n → F) (w : ι 2 → F),
      v = ∑ x, g x • z₁ x + M 1 *ᵥ w) :
    frameDet σ₁ (middleFamily M b₂ z₁ b₁) ≠ 0 := by
  obtain ⟨B₂, hB₂⟩ := exists_basis_of_frameDet_ne_zero hd₂
  obtain ⟨B₀, hB₀⟩ := exists_basis_of_frameDet_ne_zero hd₀
  refine frameDet_ne_zero_of_span fun v _ => ?_
  have hb : ∑ q, B₀.repr (M 0 *ᵥ v) q • (M 0 *ᵥ b₁ q) = M 0 *ᵥ v := by
    simpa only [hB₀] using B₀.sum_repr (M 0 *ᵥ v)
  obtain ⟨g, w, hgw⟩ := hspan (v - ∑ q, B₀.repr (M 0 *ᵥ v) q • b₁ q) (by
    rw [mulVec_sub, mulVec_sum]
    simp only [mulVec_smul, hb, sub_self])
  have hw : M 1 *ᵥ w = ∑ p, B₂.repr w (Sum.inr p) • (M 1 *ᵥ b₂ p) := by
    conv_lhs => rw [← B₂.sum_repr w]
    rw [Fintype.sum_sum_type, mulVec_add, mulVec_sum, mulVec_sum]
    simp [hB₂, mulVec_smul, hz₂]
  rw [eq_add_of_sub_eq hgw, hw]
  have mem : ∀ x, middleFamily M b₂ z₁ b₁ x ∈
      Submodule.span F (Set.range (middleFamily M b₂ z₁ b₁)) :=
    fun x => Submodule.subset_span ⟨x, rfl⟩
  refine add_mem (add_mem (sum_mem fun x _ => Submodule.smul_mem _ _ (mem (.inl (.inr x))))
    (sum_mem fun p _ => Submodule.smul_mem _ _ (mem (.inl (.inl p)))))
    (sum_mem fun q _ => Submodule.smul_mem _ _ (mem (.inr q)))

end SpineCalculus

end
