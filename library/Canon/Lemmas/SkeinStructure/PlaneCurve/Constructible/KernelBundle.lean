/-
Bundles of subspaces of the kernels of a rational family of matrices.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ChiProduct
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Coordinates
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.GrassmannianChi
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.LinearSection

/-!
# Subspaces of the kernels

Over a constructible base let a matrix depend rationally on the point.  Where its rank is constant
the base has finitely many constructible pieces with a rational frame of the kernel, and the
subspaces of the kernel of dimension `j` correspond through the frame to those of a coordinate
space.  The image of a subspace under a matrix injective on it has the rational projector
`A s (s Aᴴ A s + 1 - s)⁻¹ s Aᴴ`, `s` the projector of the subspace, so the bundle of these
subspaces is trivial over each piece, and its Euler characteristic is a sum over the ranks.

## Main definitions

* `SkeinStructure.Constructible.imageProjector`: the projector on the image of a subspace.
* `SkeinStructure.Constructible.kernelBundle`: the subspaces of the kernels.

## Main results

* `SkeinStructure.Constructible.isConstructible_setOf_rank_le`: rank loci of rational families.
* `SkeinStructure.Constructible.isConstructible_setOf_rank_add_eq`: the strata of the dimension of
  the kernel.
* `SkeinStructure.Constructible.isConstructible_kernelBundle`.
* `SkeinStructure.Constructible.chi_kernelBundle`: the Euler characteristic.
-/

open Set Matrix Module.Grassmannian
open scoped ComplexOrder

noncomputable section

namespace SkeinStructure.Constructible

variable {σ τ : Type}

/-- A rational function of some of the coordinates is rational. -/
theorem IsRationalOn.comp_coordMap {φ : (σ → ℝ) → ℂ} {X : Set (σ → ℝ)} (hφ : IsRationalOn φ X)
    (s : σ → τ) {Y : Set (τ → ℝ)} (hY : MapsTo (fun z : τ → ℝ => z ∘ s) Y X) :
    IsRationalOn (fun z : τ → ℝ => φ (z ∘ s)) Y := by
  obtain ⟨P, P', Q, h⟩ := hφ
  refine ⟨MvPolynomial.rename s P, MvPolynomial.rename s P', MvPolynomial.rename s Q,
    fun z hz => ?_⟩
  simp only [MvPolynomial.eval_rename]
  exact h _ (hY hz)

/-- The entries of a product of matrices of rational functions are rational. -/
theorem IsRationalOn.matrix_mul {ι κ μ : Type*} [Fintype κ] {X : Set (σ → ℝ)}
    {A : (σ → ℝ) → Matrix ι κ ℂ} {B : (σ → ℝ) → Matrix κ μ ℂ}
    (hA : ∀ i k, IsRationalOn (fun x => A x i k) X) (hB : ∀ k l, IsRationalOn (fun x => B x k l) X)
    (i : ι) (l : μ) : IsRationalOn (fun x => (A x * B x) i l) X := by
  simp only [Matrix.mul_apply]
  exact IsRationalOn.sum _ fun k _ => (hA i k).mul (hB k l)

/-- A map into pairs of coordinates whose second part is a matrix of rational functions and whose
first part is some of the coordinates is regular. -/
theorem isRegularOn_sumElim_matrixCoord {υ ι κ : Type} [Finite ι] [Finite κ] (s : υ → σ)
    {X : Set (σ → ℝ)} {A : (σ → ℝ) → Matrix ι κ ℂ}
    (hA : ∀ i k, IsRationalOn (fun x => A x i k) X) :
    IsRegularOn (fun x => Sum.elim (x ∘ s) (matrixCoord (A x))) X := by
  obtain ⟨P, Q, hQ, h⟩ := exists_denominator (f := fun x (p : ι × κ) => A x p.1 p.2)
    fun p => hA p.1 p.2
  refine isRegularOn_sumElim_of_rational (fun i => MvPolynomial.X (s i)) 1
    (fun x _ => by simp) (fun x _ i => by simp) (fun t => P ((t.1, t.2.1), t.2.2)) Q hQ
    fun x hx t => ?_
  rw [← h x hx ((t.1, t.2.1), t.2.2)]
  rfl

/-- The entries of the matrix with given coordinates are rational. -/
theorem isRationalOn_toMatrix {ι κ : Type} (s : ι × κ × Bool → σ) (X : Set (σ → ℝ)) (i : ι)
    (k : κ) : IsRationalOn (fun x => toMatrix (x ∘ s) i k) X :=
  IsRationalOn.coord X (s (i, k, false)) (s (i, k, true))

section ImageProjector

variable {p q r : Type*} [Fintype p] [Fintype q] [DecidableEq q] [Fintype r]
  (A : Matrix p q ℂ) (s : Matrix q q ℂ)

/-- The orthogonal projector on the image under `A` of the range of the projector `s`, when `A` is
injective there. -/
def imageProjector : Matrix p p ℂ :=
  A * s * (s * Aᴴ * A * s + (1 - s))⁻¹ * (s * Aᴴ)

variable {A s}

/-- The matrix inverted in the projector on an image is invertible. -/
theorem det_imageProjector_ne_zero (hs : s * s = s) (hsH : sᴴ = s)
    (hA : ∀ v, (A * s) *ᵥ v = 0 → s *ᵥ v = 0) : (s * Aᴴ * A * s + (1 - s)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : s * (s * Aᴴ * A * s + (1 - s)) = (A * s)ᴴ * (A * s) := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hs, sub_self, add_zero,
      Matrix.conjTranspose_mul, hsH]
    simp only [← Matrix.mul_assoc, hs]
  have h2 := congrArg (fun w => s *ᵥ w) hHv
  simp only [Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero,
    Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h2
  refine hv ?_
  have h3 : s *ᵥ v = 0 := hA v h2
  rwa [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec v _ s, h3,
    Matrix.mulVec_zero, zero_add, sub_zero] at hHv

/-- The image projector is a projector of the same rank; it fixes `A s`, and factors through it. -/
theorem imageProjector_spec (hs : s * s = s) (hsH : sᴴ = s)
    (hA : ∀ v, (A * s) *ᵥ v = 0 → s *ᵥ v = 0) :
    imageProjector A s * imageProjector A s = imageProjector A s ∧
      (imageProjector A s)ᴴ = imageProjector A s ∧
      (imageProjector A s).trace = s.trace ∧
      imageProjector A s * (A * s) = A * s ∧
      ∃ X, imageProjector A s = A * s * X := by
  set H := s * Aᴴ * A * s + (1 - s) with hH
  have hd := (det_imageProjector_ne_zero hs hsH hA).isUnit
  have hfix : H * (1 - s) = 1 - s := by
    rw [hH, Matrix.add_mul, Matrix.mul_assoc _ s, Matrix.mul_sub s, Matrix.mul_one, hs, sub_self,
      Matrix.mul_zero, zero_add, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      hs, sub_self, sub_zero]
  have hinv : H⁻¹ * (1 - s) = 1 - s := by
    conv_lhs => rw [← hfix]
    exact Matrix.nonsing_inv_mul_cancel_left _ _ hd
  have hHH : Hᴴ = H := by
    simp only [hH, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hsH, Matrix.mul_assoc]
  have hmid : H⁻¹ * (s * Aᴴ * (A * s)) = s := by
    rw [show s * Aᴴ * (A * s) = H - (1 - s) by rw [hH, add_sub_cancel_right]; simp only
      [Matrix.mul_assoc], Matrix.mul_sub, Matrix.nonsing_inv_mul _ hd, hinv, sub_sub_cancel]
  have hkey : imageProjector A s * (A * s) = A * s := by
    rw [imageProjector, Matrix.mul_assoc (A * s * H⁻¹), Matrix.mul_assoc (A * s), hmid,
      Matrix.mul_assoc, hs]
  refine ⟨?_, ?_, ?_, hkey, H⁻¹ * (s * Aᴴ), Matrix.mul_assoc _ _ _⟩
  · have hX : imageProjector A s = A * s * (H⁻¹ * (s * Aᴴ)) := Matrix.mul_assoc _ _ _
    conv_lhs =>
      arg 2
      rw [hX]
    rw [← Matrix.mul_assoc, hkey, ← hX]
  · rw [imageProjector, ← hH]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hHH,
      Matrix.conjTranspose_conjTranspose, hsH, Matrix.mul_assoc]
  · rw [imageProjector, ← hH, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hmid]

/-- Two Hermitian matrices that fix each other are equal. -/
theorem eq_of_mul_eq_of_mul_eq {P Q : Matrix r r ℂ} (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hPQ : P * Q = Q) (hQP : Q * P = P) : P = Q := by
  rw [← hP, ← hQP, Matrix.conjTranspose_mul, hP, hQ, hPQ]

variable {B : Matrix q p ℂ} [DecidableEq p]

/-- A left inverse takes the image projector back to the projector. -/
theorem imageProjector_imageProjector (hBA : B * A = 1) (hs : s * s = s) (hsH : sᴴ = s) :
    imageProjector B (imageProjector A s) = s := by
  have hA : ∀ v, (A * s) *ᵥ v = 0 → s *ᵥ v = 0 := fun v hv => by
    have := congrArg (fun w => B *ᵥ w) hv
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBA] using this
  obtain ⟨hP, hPH, -, hfix, X, hX⟩ := imageProjector_spec hs hsH hA
  have hB : ∀ v, (B * imageProjector A s) *ᵥ v = 0 → imageProjector A s *ᵥ v = 0 := fun v hv => by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBA, Matrix.one_mul] at hv
    rw [hX, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  obtain ⟨-, hQH, -, hfix', X', hX'⟩ := imageProjector_spec hP hPH hB
  have hBP : B * imageProjector A s = s * X := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
  refine eq_of_mul_eq_of_mul_eq hQH hsH ?_ ?_
  · conv_rhs => rw [← Matrix.one_mul s, ← hBA, Matrix.mul_assoc, ← hfix, ← Matrix.mul_assoc,
      ← hfix', Matrix.mul_assoc, Matrix.mul_assoc, hfix, ← Matrix.mul_assoc B, hBA, Matrix.one_mul]
  · rw [hX', hBP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs]

/-- The matrix takes the projector of a subspace in its range, pulled back, to that projector. -/
theorem imageProjector_imageProjector_of_mem_range {P : Matrix p p ℂ}
    (hBA : B * A = 1) (hP : P * P = P) (hPH : Pᴴ = P) (hrange : A * B * P = P) :
    imageProjector A (imageProjector B P) = P := by
  have hB : ∀ v, (B * P) *ᵥ v = 0 → P *ᵥ v = 0 := fun v hv => by
    rw [← hrange, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  obtain ⟨hs, hsH, -, hfix, X, hX⟩ := imageProjector_spec hP hPH hB
  have hA : ∀ v, (A * imageProjector B P) *ᵥ v = 0 → imageProjector B P *ᵥ v = 0 := fun v hv => by
    have := congrArg (fun w => B *ᵥ w) hv
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBA] using this
  obtain ⟨-, hQH, -, hfix', X', hX'⟩ := imageProjector_spec hs hsH hA
  refine eq_of_mul_eq_of_mul_eq hQH hPH ?_ ?_
  · conv_rhs => rw [← hrange, Matrix.mul_assoc, ← hfix, ← Matrix.mul_assoc, ← hfix',
      Matrix.mul_assoc, Matrix.mul_assoc, hfix, ← Matrix.mul_assoc A, hrange]
  · rw [hX', hX, ← Matrix.mul_assoc A (B * P), ← Matrix.mul_assoc A B, hrange, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hP]

omit [DecidableEq p] in
/-- The image projector of a rational family is rational. -/
theorem isRationalOn_imageProjector {X : Set (σ → ℝ)} {A : (σ → ℝ) → Matrix p q ℂ}
    {s : (σ → ℝ) → Matrix q q ℂ} (hA : ∀ i k, IsRationalOn (fun x => A x i k) X)
    (hs : ∀ i k, IsRationalOn (fun x => s x i k) X)
    (h : ∀ x ∈ X, (s x * (A x)ᴴ * A x * s x + (1 - s x)).det ≠ 0) (i k : p) :
    IsRationalOn (fun x => imageProjector (A x) (s x) i k) X := by
  have hAH : ∀ a b, IsRationalOn (fun x => (A x)ᴴ a b) X := fun a b => (hA b a).conj
  have hH : ∀ a b, IsRationalOn
      (fun x => (s x * (A x)ᴴ * A x * s x + (1 - s x) : Matrix q q ℂ) a b) X :=
    fun a b => by
    simp only [Matrix.add_apply, Matrix.sub_apply]
    exact (IsRationalOn.matrix_mul (IsRationalOn.matrix_mul (IsRationalOn.matrix_mul hs hAH) hA)
      hs a b).add ((IsRationalOn.const _ X).sub (hs a b))
  exact IsRationalOn.matrix_mul (IsRationalOn.matrix_mul (IsRationalOn.matrix_mul hA hs)
    (IsRationalOn.nonsingInv hH h)) (IsRationalOn.matrix_mul hs hAH) i k

end ImageProjector

/-- Over a constructible set the points where a rational family of matrices has rank at most `r`
form a constructible set. -/
theorem isConstructible_setOf_rank_le {ι κ : Type*} [Fintype ι] [Fintype κ] {X : Set (σ → ℝ)}
    (hX : IsConstructible X) {M : (σ → ℝ) → Matrix ι κ ℂ}
    (hM : ∀ i k, IsRationalOn (fun x => M x i k) X) (r : ℕ) :
    IsConstructible (X ∩ {x | (M x).rank ≤ r}) := by
  classical
  have h := hX.diff (IsConstructible.iUnion_finset
    (Finset.univ : Finset ((Fin (r + 1) → ι) × (Fin (r + 1) → κ))) fun t _ =>
    hX.diff ((IsRationalOn.det fun a b => hM (t.1 a) (t.2 b)).isConstructible_zeros hX
      (φ := fun x => ((M x).submatrix t.1 t.2).det)))
  convert h using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, rank_le_iff_det_submatrix_eq_zero, mem_sdiff,
    mem_iUnion, Finset.mem_univ, exists_true_left, Prod.forall, not_exists, not_and]
  exact and_congr_right fun hx => forall₂_congr fun a b =>
    ⟨fun h _ h' => h' hx h, fun h => by_contra fun hn => h hx fun _ => hn⟩

/-- Conditions on finitely many ranks define constructible sets. -/
theorem isConstructible_setOf_ranks {μ ι κ : Type*} [Fintype μ] [Fintype ι] [Fintype κ]
    {X : Set (σ → ℝ)} (hX : IsConstructible X) (M : μ → (σ → ℝ) → Matrix ι κ ℂ)
    (hM : ∀ u i k, IsRationalOn (fun x => M u x i k) X) (Q : (μ → ℕ) → Prop) :
    IsConstructible {x ∈ X | Q fun u => (M u x).rank} := by
  classical
  have hlt : ∀ u x, (M u x).rank < Fintype.card κ + 1 := fun u x =>
    Nat.lt_succ_of_le (M u x).rank_le_card_width
  have heq : ∀ u r, IsConstructible (X ∩ {x | (M u x).rank = r}) := fun u r => by
    rcases r with _ | r
    · simpa using isConstructible_setOf_rank_le hX (hM u) 0
    · convert (isConstructible_setOf_rank_le hX (hM u) (r + 1)).diff
        (isConstructible_setOf_rank_le hX (hM u) r) using 1
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_sdiff, not_and, not_le]
      exact ⟨fun ⟨hx, h⟩ => ⟨⟨hx, h.le⟩, fun _ => by omega⟩,
        fun ⟨⟨hx, h⟩, h'⟩ => ⟨hx, le_antisymm h (h' hx)⟩⟩
  have hset : ∀ r : μ → ℕ, X \ ⋃ u ∈ (Finset.univ : Finset μ),
      X \ (X ∩ {x | (M u x).rank = r u}) = {x ∈ X | ∀ u, (M u x).rank = r u} := fun r => by
    ext x
    simp +contextual
  have hall : {x ∈ X | Q fun u => (M u x).rank} =
      ⋃ r ∈ Finset.univ.filter fun r : μ → Fin (Fintype.card κ + 1) => Q fun u => (r u : ℕ),
        {x ∈ X | ∀ u, (M u x).rank = (r u : ℕ)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    refine ⟨fun ⟨hx, h⟩ => ⟨fun u => ⟨_, hlt u x⟩, h, hx, fun u => rfl⟩, ?_⟩
    rintro ⟨r, hQ, hx, h⟩
    exact ⟨hx, by rwa [funext h]⟩
  rw [hall]
  refine IsConstructible.iUnion_finset _ fun r _ => ?_
  rw [← hset]
  exact hX.diff (IsConstructible.iUnion_finset _ fun u _ => hX.diff (heq u _))

variable {m n : ℕ}

/-- The subspaces of dimension `j` of the kernels of `M x`, for `x` in `X`, in coordinates. -/
def kernelBundle (X : Set (σ → ℝ)) (M : (σ → ℝ) → Matrix (Fin m) (Fin n) ℂ) (j : ℕ) :
    Set (σ ⊕ (Fin n × Fin n × Bool) → ℝ) :=
  {z | z ∘ Sum.inl ∈ X ∧ z ∘ Sum.inr ∈ grassmannianSet n j ∧
    M (z ∘ Sum.inl) * toMatrix (z ∘ Sum.inr) = 0}

/-- The bundle of subspaces of the kernels is constructible. -/
theorem isConstructible_kernelBundle {X : Set (σ → ℝ)} (hX : IsConstructible X)
    {M : (σ → ℝ) → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ a b, IsRationalOn (fun x => M x a b) X)
    (j : ℕ) : IsConstructible (kernelBundle X M j) := by
  set Z := coordProd X (grassmannianSet n j)
  have hZ : IsConstructible Z := hX.coordProd (isAlgebraic_grassmannianSet n j).isConstructible
  have hzero : ∀ t : Fin m × Fin n, IsConstructible (Z \ (Z ∩
      {z | (M (z ∘ Sum.inl) * toMatrix (z ∘ Sum.inr)) t.1 t.2 = 0})) := fun t =>
    hZ.diff (IsRationalOn.isConstructible_zeros (IsRationalOn.matrix_mul
      (fun a b => (hM a b).comp_coordMap Sum.inl fun z hz => hz.1)
      (fun a b => isRationalOn_toMatrix Sum.inr Z a b) t.1 t.2) hZ)
  convert hZ.diff (IsConstructible.iUnion_finset (Finset.univ : Finset (Fin m × Fin n))
    fun t _ => hzero t) using 1
  ext z
  simp only [kernelBundle, Z, coordProd, mem_ofPred_eq, mem_sdiff, mem_iUnion, Finset.mem_univ,
    exists_true_left, mem_inter_iff, not_exists, not_and, Prod.forall, ← Matrix.ext_iff,
    Matrix.zero_apply]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun a b _ h' => h' ⟨h.1, h.2.1⟩ (h.2.2 a b)⟩,
    fun h => ⟨h.1.1, h.1.2, fun a b => by_contra fun hn => h.2 a b h.1 fun _ => hn⟩⟩

/-- At values of the unknowns, the determinant of the matrix of unknowns is that of the matrix of
values. -/
theorem eval_det_X (n : ℕ) (g : Fin n × Fin n → ℂ) :
    MvPolynomial.eval g (Matrix.of fun a b => MvPolynomial.X (a, b) :
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ)).det =
        (Matrix.of fun a b => g (a, b)).det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp

/-- Where the rank is constant, the kernel has rational frames on constructible pieces. -/
theorem exists_kernel_frames {X : Set (σ → ℝ)} (hX : IsConstructible X)
    {M : (σ → ℝ) → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ a b, IsRationalOn (fun x => M x a b) X)
    {k : ℕ} (hk : ∀ x ∈ X, (M x).rank + k = n) :
    ∃ (N : ℕ) (S : Fin N → Set (σ → ℝ)) (A : Fin N → (σ → ℝ) → Matrix (Fin n) (Fin k) ℂ)
      (B : Fin N → (σ → ℝ) → Matrix (Fin k) (Fin n) ℂ),
      (∀ a, IsConstructible (S a)) ∧ (Pairwise fun a b => Disjoint (S a) (S b)) ∧
      X = ⋃ a, S a ∧ (∀ a i l, IsRationalOn (fun x => A a x i l) (S a)) ∧
      (∀ a l i, IsRationalOn (fun x => B a x l i) (S a)) ∧
      ∀ a, ∀ x ∈ S a, M x * A a x = 0 ∧ B a x * A a x = 1 ∧
        ∀ v, M x *ᵥ v = 0 → (A a x * B a x) *ᵥ v = v := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp,
      fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  have hkn : k ≤ n := le_of_le_of_eq (Nat.le_add_left _ _) (hk x₀ hx₀)
  let c : Fin k → Fin n := Fin.castLE hkn
  have hc : Function.Injective c := Fin.castLE_injective hkn
  -- the system on the entries of a square matrix: the first columns lie in the kernel
  let L : (σ → ℝ) → Matrix (Fin m × Fin k) (Fin n × Fin n) ℂ := fun x =>
    Matrix.of fun t u => if u.2 = c t.2 then M x t.1 u.1 else 0
  have hL : ∀ x g t, (L x *ᵥ g) t = (M x *ᵥ fun a => g (a, c t.2)) t.1 := fun x g t => by
    simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsol : ∀ x ∈ X, ∃ g, L x *ᵥ g = 0 ∧ MvPolynomial.eval g
      (Matrix.of fun a b => MvPolynomial.X (a, b) :
        Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ)).det ≠ 0 := by
    intro x hx
    set K := LinearMap.ker (M x).mulVecLin
    have hK : Module.finrank ℂ K = k := by
      have h := (M x).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      have := hk x hx
      rw [Matrix.rank] at this
      change _ + Module.finrank ℂ K = n at h
      omega
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl K
    have hWd : Module.finrank ℂ W = n - k := by
      have h := Submodule.finrank_add_eq_of_isCompl hW
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hK] at h
      omega
    let b : Module.Basis (Fin k ⊕ Fin (n - k)) ℂ (Fin n → ℂ) :=
      ((Module.finBasisOfFinrankEq ℂ K hK).prod (Module.finBasisOfFinrankEq ℂ W hWd)).map
        (Submodule.prodEquivOfIsCompl K W hW)
    let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn))
    refine ⟨fun u => (b.reindex e) u.2 u.1, funext fun t => ?_, ?_⟩
    · rw [hL, Pi.zero_apply]
      have he : e (Sum.inl t.2) = c t.2 := Fin.ext (by simp [e, c])
      have hmem : (b.reindex e) (c t.2) ∈ K := by
        rw [← he, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
        simp [b]
      exact congrFun (LinearMap.mem_ker.1 hmem) t.1
    · rw [eval_det_X]
      have hu : IsUnit (Matrix.of fun a b' => (b.reindex e) b' a : Matrix (Fin n) (Fin n) ℂ) :=
        Matrix.linearIndependent_cols_iff_isUnit.1 (b.reindex e).linearIndependent
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  obtain ⟨N, S, g, hS, hd, hu, hg, hgS⟩ := exists_rational_solution hX L (fun _ => 0)
    (fun t u => by
      simp only [L, Matrix.of_apply]
      split
      · exact hM t.1 u.1
      · exact IsRationalOn.const _ X)
    (fun _ => IsRationalOn.const _ X) _ hsol
  let G : Fin N → (σ → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun a x =>
    Matrix.of fun i l => g a x (i, l)
  have hG : ∀ a, ∀ x ∈ S a, (G a x).det ≠ 0 := fun a x hx =>
    eval_det_X n (g a x) ▸ (hgS a x hx).2
  refine ⟨N, S, fun a x => (G a x).submatrix id c, fun a x => (G a x)⁻¹.submatrix c id, hS, hd, hu,
    fun a i l => hg a (i, c l),
    fun a l i => IsRationalOn.nonsingInv (fun r u => hg a (r, u)) (hG a) (c l) i,
    fun a x hx => ?_⟩
  have hsub : S a ⊆ X := hu ▸ subset_iUnion S a
  have hMA : M x * (G a x).submatrix id c = 0 := Matrix.ext fun i l => by
    have h := congrFun (hgS a x hx).1 (i, l)
    rw [hL] at h
    exact h
  have hBA : (G a x)⁻¹.submatrix c id * (G a x).submatrix id c = 1 := by
    rw [← Matrix.submatrix_mul _ _ c id c Function.bijective_id,
      Matrix.nonsing_inv_mul _ (hG a x hx).isUnit, Matrix.submatrix_one c hc]
  refine ⟨hMA, hBA, fun v hv => ?_⟩
  have hinj : Function.Injective ((G a x).submatrix id c).mulVecLin := fun u w huw => by
    have := congrArg (fun y => (G a x)⁻¹.submatrix c id *ᵥ y) huw
    simpa [Matrix.mulVec_mulVec, hBA] using this
  have hle : LinearMap.range ((G a x).submatrix id c).mulVecLin ≤
      LinearMap.ker (M x).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hMA, Matrix.zero_mulVec]
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have h := (M x).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    have := hk x (hsub hx)
    rw [Matrix.rank] at this
    omega)
  obtain ⟨u, rfl⟩ : v ∈ LinearMap.range ((G a x).submatrix id c).mulVecLin := heq ▸ hv
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hBA, Matrix.mul_one]

/-- Over a constructible set the points where the kernel of a rational family has dimension `k`
form a constructible set. -/
theorem isConstructible_setOf_rank_add_eq {X : Set (σ → ℝ)} (hX : IsConstructible X)
    {M : (σ → ℝ) → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ a b, IsRationalOn (fun x => M x a b) X)
    (k : ℕ) : IsConstructible {x ∈ X | (M x).rank + k = n} := by
  by_cases hkn : k < n
  · convert (isConstructible_setOf_rank_le hX hM (n - k)).diff
      (isConstructible_setOf_rank_le hX hM (n - k - 1)) using 1
    ext x
    simp only [mem_ofPred_eq, mem_sdiff, mem_inter_iff]
    exact ⟨fun ⟨hx, h⟩ => ⟨⟨hx, by omega⟩, fun h' => by have := h'.2; omega⟩,
      fun ⟨⟨hx, h⟩, h'⟩ => ⟨hx, by
        have : ¬(M x).rank ≤ n - k - 1 := fun h'' => h' ⟨hx, h''⟩
        omega⟩⟩
  · by_cases hkn' : k = n
    · subst hkn'
      simpa [Set.inter_def] using isConstructible_setOf_rank_le hX hM 0
    · convert (isConstructible_empty : IsConstructible (∅ : Set (σ → ℝ))) using 1
      exact Set.eq_empty_iff_forall_notMem.2 fun x hx => by have := hx.2; omega

variable [Fintype σ]

/-- Where the rank is constant the bundle has the Euler characteristic of a product. -/
theorem chi_kernelBundle_of_rank {X : Set (σ → ℝ)} (hX : IsConstructible X)
    {M : (σ → ℝ) → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ a b, IsRationalOn (fun x => M x a b) X)
    (j : ℕ) {k : ℕ} (hk : ∀ x ∈ X, (M x).rank + k = n) :
    chi (kernelBundle X M j) = chi X * k.choose j := by
  obtain ⟨N, S, A, B, hS, hd, rfl, hA, hB, h⟩ := exists_kernel_frames hX hM hk
  have hsub : ∀ a, S a ⊆ ⋃ a, S a := subset_iUnion S
  have hpiece : ∀ a, IsConstructible (kernelBundle (S a) M j) := fun a =>
    isConstructible_kernelBundle (hS a) (fun i l => (hM i l).mono (hsub a)) j
  have hval : ∀ a, chi (kernelBundle (S a) M j) = chi (S a) * k.choose j := by
    intro a
    let f : (σ ⊕ (Fin n × Fin n × Bool) → ℝ) → σ ⊕ (Fin k × Fin k × Bool) → ℝ := fun z =>
      Sum.elim (z ∘ Sum.inl)
        (matrixCoord (imageProjector (B a (z ∘ Sum.inl)) (toMatrix (z ∘ Sum.inr))))
    let g : (σ ⊕ (Fin k × Fin k × Bool) → ℝ) → σ ⊕ (Fin n × Fin n × Bool) → ℝ := fun z =>
      Sum.elim (z ∘ Sum.inl)
        (matrixCoord (imageProjector (A a (z ∘ Sum.inl)) (toMatrix (z ∘ Sum.inr))))
    have hrange : ∀ z ∈ kernelBundle (S a) M j,
        A a (z ∘ Sum.inl) * B a (z ∘ Sum.inl) * toMatrix (z ∘ Sum.inr) =
          toMatrix (z ∘ Sum.inr) := by
      intro z hz
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
      refine (h a _ hz.1).2.2 _ ?_
      rw [Matrix.mulVec_mulVec, hz.2.2, Matrix.zero_mulVec]
    have hBinj : ∀ z ∈ kernelBundle (S a) M j, ∀ v,
        (B a (z ∘ Sum.inl) * toMatrix (z ∘ Sum.inr)) *ᵥ v = 0 →
          toMatrix (z ∘ Sum.inr) *ᵥ v = 0 := fun z hz v hv => by
      rw [← hrange z hz, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have hAinj : ∀ z ∈ coordProd (S a) (grassmannianSet k j), ∀ v,
        (A a (z ∘ Sum.inl) * toMatrix (z ∘ Sum.inr)) *ᵥ v = 0 →
          toMatrix (z ∘ Sum.inr) *ᵥ v = 0 := fun z hz v hv => by
      have := congrArg (fun w => B a (z ∘ Sum.inl) *ᵥ w) hv
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (h a _ hz.1).2.1] using this
    have hf : IsRegularOn f (kernelBundle (S a) M j) :=
      isRegularOn_sumElim_matrixCoord Sum.inl (isRationalOn_imageProjector
        (fun i l => (hB a i l).comp_coordMap Sum.inl fun z hz => hz.1)
        (isRationalOn_toMatrix Sum.inr _)
        fun z hz => det_imageProjector_ne_zero hz.2.1.1 hz.2.1.2.1 (hBinj z hz))
    have hg : IsRegularOn g (coordProd (S a) (grassmannianSet k j)) :=
      isRegularOn_sumElim_matrixCoord Sum.inl (isRationalOn_imageProjector
        (fun i l => (hA a i l).comp_coordMap Sum.inl fun z hz => hz.1)
        (isRationalOn_toMatrix Sum.inr _)
        fun z hz => det_imageProjector_ne_zero hz.2.1 hz.2.2.1 (hAinj z hz))
    have hfm : MapsTo f (kernelBundle (S a) M j) (coordProd (S a) (grassmannianSet k j)) := by
      intro z hz
      obtain ⟨h1, h2, h3, -, -⟩ := imageProjector_spec hz.2.1.1 hz.2.1.2.1 (hBinj z hz)
      exact ⟨hz.1, h1, h2, h3.trans hz.2.1.2.2⟩
    have hgm : MapsTo g (coordProd (S a) (grassmannianSet k j)) (kernelBundle (S a) M j) := by
      intro z hz
      obtain ⟨h1, h2, h3, -, X, hX⟩ := imageProjector_spec hz.2.1 hz.2.2.1 (hAinj z hz)
      refine ⟨hz.1, ⟨h1, h2, h3.trans hz.2.2.2⟩, ?_⟩
      show M (z ∘ Sum.inl) *
        imageProjector (A a (z ∘ Sum.inl)) (toMatrix (z ∘ Sum.inr)) = 0
      rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (h a _ hz.1).1, Matrix.zero_mul,
        Matrix.zero_mul]
    have hfg : InvOn g f (kernelBundle (S a) M j) (coordProd (S a) (grassmannianSet k j)) := by
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;> funext t <;> rcases t with t | t
      · rfl
      · show matrixCoord (imageProjector (A a (z ∘ Sum.inl))
          (imageProjector (B a (z ∘ Sum.inl)) (toMatrix (z ∘ Sum.inr)))) t = _
        rw [imageProjector_imageProjector_of_mem_range (h a _ hz.1).2.1 hz.2.1.1 hz.2.1.2.1
          (hrange z hz), matrixCoord_toMatrix]
        rfl
      · rfl
      · show matrixCoord (imageProjector (B a (z ∘ Sum.inl))
          (imageProjector (A a (z ∘ Sum.inl)) (toMatrix (z ∘ Sum.inr)))) t = _
        rw [imageProjector_imageProjector (h a _ hz.1).2.1 hz.2.1 hz.2.2.1, matrixCoord_toMatrix]
        rfl
    rw [chi_eq_of_bijOn (hpiece a)
        ((hS a).coordProd (isAlgebraic_grassmannianSet k j).isConstructible) f g hf hg hfg hfm hgm,
      chi_coordProd (hS a) (isAlgebraic_grassmannianSet k j).isConstructible,
      chi_grassmannianSet]
  have hu : kernelBundle (⋃ a, S a) M j = ⋃ a ∈ Finset.univ, kernelBundle (S a) M j := by
    ext z
    simp [kernelBundle]
  have hu' : (⋃ a, S a) = ⋃ a ∈ (Finset.univ : Finset (Fin N)), S a := by simp
  rw [hu, chi_iUnion_finset _ (fun a _ => hpiece a) fun a _ b _ hab =>
      disjoint_left.2 fun z hz hz' => disjoint_left.1 (hd hab) hz.1 hz'.1,
    hu', chi_iUnion_finset _ (fun a _ => hS a) fun a _ b _ hab => hd hab, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => hval a

/-- **The bundle of subspaces of the kernels.**  Its Euler characteristic is the sum over the
dimensions `k` of the kernel of `binom k j` times that of the points with this dimension. -/
theorem chi_kernelBundle {X : Set (σ → ℝ)} (hX : IsConstructible X)
    {M : (σ → ℝ) → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ a b, IsRationalOn (fun x => M x a b) X)
    (j : ℕ) :
    chi (kernelBundle X M j) =
      ∑ k ∈ Finset.range (n + 1), chi {x ∈ X | (M x).rank + k = n} * k.choose j := by
  classical
  have hc := isConstructible_setOf_rank_add_eq hX hM
  have hu : kernelBundle X M j =
      ⋃ k ∈ Finset.range (n + 1), kernelBundle {x ∈ X | (M x).rank + k = n} M j := by
    ext z
    simp only [kernelBundle, mem_iUnion, mem_ofPred_eq, Finset.mem_range, exists_prop]
    refine ⟨fun h => ⟨n - (M (z ∘ Sum.inl)).rank, by omega, ⟨h.1, ?_⟩, h.2⟩,
      fun ⟨k, _, h, h'⟩ => ⟨h.1, h'⟩⟩
    have := (M (z ∘ Sum.inl)).rank_le_width
    omega
  rw [hu, chi_iUnion_finset _
    (fun k _ => isConstructible_kernelBundle (hc k) (fun a b => (hM a b).mono fun x hx => hx.1) j)
    fun k _ l _ hkl => disjoint_left.2 fun z hz hz' => hkl (by
      have := hz.1.2
      have := hz'.1.2
      omega)]
  exact Finset.sum_congr rfl fun k _ =>
    chi_kernelBundle_of_rank (hc k) (fun a b => (hM a b).mono fun x hx => hx.1) j fun x hx => hx.2

end SkeinStructure.Constructible

end
