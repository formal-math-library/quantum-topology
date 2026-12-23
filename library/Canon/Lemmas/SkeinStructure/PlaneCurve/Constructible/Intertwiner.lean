/-
Rational intertwiners on pieces of an orbit.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.KernelBundle
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Pieces of an orbit with rational frames

Over a point let `P` be the projector on a subspace `W`, let `T` and `S` act and `v` be a
covector.  An intertwiner to a fixed pair `(a₀, η₀)` is a matrix `G` supported on `W`, of full
rank, killing `T W`, carrying `S` to `a₀` and `η₀` to `v`: it exists when `W / T W` with `S` and
`v` lies in the orbit of `(a₀, η₀)`, and its equations are linear in `G`.  So this locus is
constructible and has finitely many pieces with a rational intertwiner.

## Main definitions

* `SkeinStructure.Constructible.IsIntertwiner`: the equations of an intertwiner.

## Main results

* `SkeinStructure.Constructible.exists_intertwiner_pieces`
-/

open Set Matrix MvPolynomial

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- A full rank matrix supported on the range of `P`, killing the image of `T` there, carrying
`S` to `a₀` and `η₀` to `v`. -/
def IsIntertwiner (P T S : Matrix ι ι ℂ) (v : ι → ℂ) (a₀ : Matrix (Fin n) (Fin n) ℂ)
    (η₀ : Fin n → ℂ) (G : Matrix (Fin n) ι ℂ) : Prop :=
  G * P = G ∧ G * T * P = 0 ∧ G * S * P = a₀ * G ∧ η₀ ᵥ* G = v ᵥ* P ∧
    ∃ c : Fin n → ι, (G.submatrix id c).det ≠ 0

/-- The linear part of the equations of an intertwiner. -/
def intertwinerSystem (P T S : Matrix ι ι ℂ) (a₀ : Matrix (Fin n) (Fin n) ℂ) (η₀ : Fin n → ℂ) :
    (Fin n × ι → ℂ) →ₗ[ℂ] ((Fin n × ι) ⊕ (Fin n × ι) ⊕ (Fin n × ι) ⊕ ι → ℂ) where
  toFun g :=
    let G : Matrix (Fin n) ι ℂ := Matrix.of fun i j => g (i, j)
    Sum.elim (fun q => (G * P - G) q.1 q.2) (Sum.elim (fun q => (G * T * P) q.1 q.2)
      (Sum.elim (fun q => (G * S * P - a₀ * G) q.1 q.2) (η₀ ᵥ* G)))
  map_add' g g' := by
    ext (q | q | q | q) <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_add, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul] <;> ring
  map_smul' r g := by
    ext (q | q | q | q) <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul,
        mul_sub, mul_assoc, mul_left_comm r]

omit [DecidableEq ι] in
/-- The solutions of the linear part. -/
theorem intertwinerSystem_eq_iff {P T S : Matrix ι ι ℂ} {v : ι → ℂ}
    {a₀ : Matrix (Fin n) (Fin n) ℂ} {η₀ : Fin n → ℂ} (g : Fin n × ι → ℂ) :
    intertwinerSystem P T S a₀ η₀ g =
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (v ᵥ* P))) ↔
      (let G : Matrix (Fin n) ι ℂ := Matrix.of fun i j => g (i, j)
      G * P = G ∧ G * T * P = 0 ∧ G * S * P = a₀ * G ∧ η₀ ᵥ* G = v ᵥ* P) := by
  simp only [intertwinerSystem, LinearMap.coe_mk, AddHom.coe_mk, _root_.funext_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, Prod.forall, Matrix.sub_apply, sub_eq_zero,
    ← Matrix.ext_iff, Matrix.zero_apply]

/-- **Pieces with rational intertwiners.**  The locus where an intertwiner exists is constructible
and is the union of finitely many disjoint constructible pieces with a rational one. -/
theorem exists_intertwiner_pieces {X : Set (σ → ℝ)} (hX : IsConstructible X)
    (P T S : (σ → ℝ) → Matrix ι ι ℂ) (v : (σ → ℝ) → ι → ℂ)
    (hP : ∀ i j, IsRationalOn (fun x => P x i j) X) (hT : ∀ i j, IsRationalOn (fun x => T x i j) X)
    (hS : ∀ i j, IsRationalOn (fun x => S x i j) X) (hv : ∀ i, IsRationalOn (fun x => v x i) X)
    (a₀ : Matrix (Fin n) (Fin n) ℂ) (η₀ : Fin n → ℂ) :
    IsConstructible {x ∈ X | ∃ G, IsIntertwiner (P x) (T x) (S x) (v x) a₀ η₀ G} ∧
    ∃ (N : ℕ) (U : Fin N → Set (σ → ℝ)) (G : Fin N → (σ → ℝ) → Matrix (Fin n) ι ℂ),
      (∀ k, IsConstructible (U k)) ∧ (Pairwise fun k m => Disjoint (U k) (U m)) ∧
      {x ∈ X | ∃ G, IsIntertwiner (P x) (T x) (S x) (v x) a₀ η₀ G} = ⋃ k, U k ∧
      (∀ k i j, IsRationalOn (fun x => G k x i j) (U k)) ∧
      ∀ k, ∀ x ∈ U k, IsIntertwiner (P x) (T x) (S x) (v x) a₀ η₀ (G k x) := by
  classical
  let A := fun x => LinearMap.toMatrix' (intertwinerSystem (P x) (T x) (S x) a₀ η₀)
  let b : (σ → ℝ) → (Fin n × ι) ⊕ (Fin n × ι) ⊕ (Fin n × ι) ⊕ ι → ℂ := fun x =>
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (v x ᵥ* P x)))
  let p : (Fin n → ι) → MvPolynomial (Fin n × ι) ℂ := fun c =>
    (Matrix.of fun i j => MvPolynomial.X (i, c j)).det
  have hA : ∀ k i, IsRationalOn (fun x => A x k i) X := fun k i => by
    simp only [A, LinearMap.toMatrix'_apply, intertwinerSystem, LinearMap.coe_mk, AddHom.coe_mk]
    set G : Matrix (Fin n) ι ℂ := Matrix.of fun a b => Pi.single (M := fun _ => ℂ) i 1 (a, b)
    have hG : ∀ a b, IsRationalOn (fun _ => G a b) X := fun a b => IsRationalOn.const _ X
    rcases k with q | q | q | q <;> simp only [Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply]
    · exact (IsRationalOn.matrix_mul hG hP q.1 q.2).sub (hG _ _)
    · exact IsRationalOn.matrix_mul (IsRationalOn.matrix_mul hG hT) hP q.1 q.2
    · exact (IsRationalOn.matrix_mul (IsRationalOn.matrix_mul hG hS) hP q.1 q.2).sub
        (IsRationalOn.const _ X)
    · exact IsRationalOn.const _ X
  have hb : ∀ k, IsRationalOn (fun x => b x k) X := by
    rintro (q | q | q | q)
    iterate 3 exact IsRationalOn.const 0 X
    exact IsRationalOn.sum _ fun j _ => (hv j).mul (hP j q)
  have hp : ∀ c g, eval g (p c) =
      ((Matrix.of fun i j => g (i, j) : Matrix (Fin n) ι ℂ).submatrix id c).det := fun c g => by
    simp only [p, RingHom.map_det]
    congr 1
    ext i j
    simp
  have key : ∀ x g, A x *ᵥ g = b x ↔
      intertwinerSystem (P x) (T x) (S x) a₀ η₀ g = b x := fun x g => by
    rw [LinearMap.toMatrix'_mulVec]
  choose M W w hW hWd hWX hw hwsol using fun c => exists_rational_solution_pieces hX A b hA hb (p c)
  let e := (Fintype.equivFin ((c : Fin n → ι) × Fin (M c))).symm
  let d := Fintype.equivFin (Fin n → ι)
  let U : Fin _ → Set (σ → ℝ) := fun k => W (e k).1 (e k).2 \
    ⋃ c ∈ Finset.univ.filter (fun c => d c < d (e k).1), ⋃ m ∈ (Finset.univ : Finset (Fin (M c))),
      W c m
  have hUc : ∀ k, IsConstructible (U k) := fun k =>
    (hW _ _).diff (IsConstructible.iUnion_finset _ fun c _ =>
      IsConstructible.iUnion_finset _ fun m _ => hW c m)
  let G : Fin _ → (σ → ℝ) → Matrix (Fin n) ι ℂ := fun k x =>
    Matrix.of fun i j => w (e k).1 (e k).2 x (i, j)
  have hG : ∀ k, ∀ x ∈ U k, IsIntertwiner (P x) (T x) (S x) (v x) a₀ η₀ (G k x) := fun k x hx => by
    obtain ⟨h1, h2⟩ := hwsol _ _ x hx.1
    obtain ⟨a, b', c, d'⟩ := (intertwinerSystem_eq_iff _).1 ((key x _).1 h1)
    exact ⟨a, b', c, d', (e k).1, by rwa [← hp]⟩
  have heq : {x ∈ X | ∃ G, IsIntertwiner (P x) (T x) (S x) (v x) a₀ η₀ G} = ⋃ k, U k := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨hxX, G₀, h1, h2, h3, h4, c, hc⟩
      let s := Finset.univ.filter fun c => ∃ m, x ∈ W c m
      have hs : s.Nonempty := by
        refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_iUnion.1 ?_⟩⟩
        rw [← hWX c]
        exact ⟨hxX, fun q => G₀ q.1 q.2,
          (key x _).2 ((intertwinerSystem_eq_iff _).2 ⟨h1, h2, h3, h4⟩), by rw [hp]; exact hc⟩
      obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image s d hs
      obtain ⟨m, hm⟩ := (Finset.mem_filter.1 hc₀).2
      refine mem_iUnion.2 ⟨e.symm ⟨c₀, m⟩, ?_⟩
      simp only [U]
      rw [Equiv.apply_symm_apply]
      refine ⟨hm, fun h => ?_⟩
      obtain ⟨c₁, h₁, hc₁⟩ := mem_iUnion₂.1 h
      obtain ⟨m₁, -, hm₁⟩ := mem_iUnion₂.1 hc₁
      exact absurd (hmin c₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, m₁, hm₁⟩))
        (not_le.2 (Finset.mem_filter.1 h₁).2)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      have hx' : x ∈ ⋃ m, W (e k).1 m := mem_iUnion.2 ⟨_, hk.1⟩
      rw [← hWX] at hx'
      exact ⟨hx'.1, _, hG k x hk⟩
  refine ⟨heq ▸ by simpa using IsConstructible.iUnion_finset Finset.univ fun k _ => hUc k,
    _, U, G, hUc, fun k m hkm => ?_, heq,
    fun k i j => (hw (e k).1 (e k).2 (i, j)).mono fun x hx => hx.1, hG⟩
  refine Set.disjoint_left.2 fun x hk hm => ?_
  by_cases hc : (e k).1 = (e m).1
  · refine hkm (e.injective ?_)
    have hk' := hk.1
    have hm' := hm.1
    clear hk hm hkm
    generalize e k = p at hc hk'
    generalize e m = q at hc hm'
    obtain ⟨c, a⟩ := p
    obtain ⟨c', b⟩ := q
    obtain rfl : c = c' := hc
    by_contra hab
    exact Set.disjoint_left.1 (hWd c fun h => hab (congrArg _ h)) hk' hm'
  · rcases lt_or_gt_of_ne (d.injective.ne hc) with h | h
    · exact hm.2 (mem_iUnion₂.2 ⟨(e k).1, by simpa using h, mem_iUnion₂.2 ⟨_, by simp, hk.1⟩⟩)
    · exact hk.2 (mem_iUnion₂.2 ⟨(e m).1, by simpa using h, mem_iUnion₂.2 ⟨_, by simp, hm.1⟩⟩)

end SkeinStructure.Constructible

end
