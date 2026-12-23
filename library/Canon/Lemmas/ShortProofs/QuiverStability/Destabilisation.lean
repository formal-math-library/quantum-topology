/-
King's condition on a representation through changes of basis.
-/
import Canon.QuantumGroup.QuantumQuiver.Stability
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Destabilised representations

A representation of the doubled quiver is destabilised for `θ` when in some bases of the vertices
some coordinate subspaces, neither all zero nor all whole, are preserved and have `θ`-sum at
least zero.  At `θ · d = 0` and `d ≠ 0` the stable points are those that are not destabilised.

## Main definitions

* `ShortProofs.QuiverStability.conjugate`: change of basis of the matrices of the arrows.
* `ShortProofs.QuiverStability.IsDestabilised`: the destabilised matrices.
* `ShortProofs.QuiverStability.coordinates`: the matrices of a point of `M_fr(Q, d)°`.

## Main results

* `ShortProofs.QuiverStability.isStablePoint_iff`: the comparison with `IsStablePoint`.
-/

noncomputable section

universe u v w w'

namespace ShortProofs.QuiverStability

open QuantumGroup SourceTargetQuiver Matrix

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- Square matrices at the vertices. -/
abbrev VertexMatrices (Q : SourceTargetQuiver.{u, v}) (d : Q.I₀ → ℕ) (R : Type w) : Type _ :=
  ∀ v, Matrix (Fin (d v)) (Fin (d v)) R

/-- The matrix of an arrow in a table of entries. -/
def arrowMatrix {R : Type w} (y : Q.Entry d → R) (x : Q.I₁ ⊕ Q.I₁) :
    Matrix (Fin (d (Q.doubledSource x))) (Fin (d (Q.doubledTarget x))) R :=
  Matrix.of fun i j => y ⟨x, (i, j)⟩

/-- The entries of `g_r A g'_c` for the matrix `A` of each arrow `r → c`. -/
def conjugate {R : Type w} [CommSemiring R] (g g' : VertexMatrices Q d R) (y : Q.Entry d → R) :
    Q.Entry d → R := fun e =>
  (g (Q.doubledSource e.1) * arrowMatrix y e.1 * g' (Q.doubledTarget e.1)) e.2.1 e.2.2

theorem arrowMatrix_conjugate {R : Type w} [CommSemiring R] (g g' : VertexMatrices Q d R)
    (y : Q.Entry d → R) (x : Q.I₁ ⊕ Q.I₁) :
    arrowMatrix (conjugate g g' y) x =
      g (Q.doubledSource x) * arrowMatrix y x * g' (Q.doubledTarget x) :=
  rfl

theorem conjugate_conjugate {R : Type w} [CommSemiring R] (g g' h h' : VertexMatrices Q d R)
    (y : Q.Entry d → R) :
    conjugate g g' (conjugate h h' y) = conjugate (fun v => g v * h v) (fun v => h' v * g' v) y := by
  funext e
  simp only [conjugate, arrowMatrix_conjugate, Matrix.mul_assoc]

theorem conjugate_one {R : Type w} [CommSemiring R] (y : Q.Entry d → R) :
    conjugate (fun _ => 1) (fun _ => 1) y = y := by
  funext e
  simp [conjugate, arrowMatrix]

theorem map_conjugate {R : Type w} {R' : Type w'} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (g g' : VertexMatrices Q d R) (y : Q.Entry d → R) (e : Q.Entry d) :
    φ (conjugate g g' y e) =
      conjugate (fun v => (g v).map φ) (fun v => (g' v).map φ) (φ ∘ y) e := by
  have h : arrowMatrix (φ ∘ y) e.1 = (arrowMatrix y e.1).map φ := rfl
  rw [conjugate, conjugate, h, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]

/-- The matrices `y` are destabilised for `θ`: after some change of basis the coordinate
subspaces of index sets `S`, not all empty and not all full, are preserved and their `θ`-sum is
at least zero. -/
def IsDestabilised [Fintype Q.I₀] (θ : Q.I₀ → ℤ) (y : Q.Entry d → ℂ) : Prop :=
  ∃ (k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) (S : ∀ v, Finset (Fin (d v))),
    (∃ v, (S v).Nonempty) ∧ (∃ v, S v ≠ Finset.univ) ∧ 0 ≤ ∑ v, θ v * ((S v).card : ℤ) ∧
      ∀ e : Q.Entry d, e.2.1 ∈ S (Q.doubledSource e.1) → e.2.2 ∉ S (Q.doubledTarget e.1) →
        conjugate (fun v => (k v : Matrix _ _ ℂ)) (fun v => ((k v)⁻¹ : (Matrix _ _ ℂ)ˣ)) y e = 0

/-- Being destabilised does not depend on the bases. -/
theorem IsDestabilised.conjugate [Fintype Q.I₀] {θ : Q.I₀ → ℤ} {y : Q.Entry d → ℂ}
    (h : IsDestabilised θ y) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) :
    IsDestabilised θ
      (conjugate (fun v => (g v : Matrix _ _ ℂ)) (fun v => ((g v)⁻¹ : (Matrix _ _ ℂ)ˣ)) y) := by
  obtain ⟨k, S, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun v => k v * (g v)⁻¹, S, h₁, h₂, h₃, fun e he he' => ?_⟩
  rw [conjugate_conjugate]
  simp only [← Units.val_mul, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right,
    inv_mul_cancel_left]
  exact h₄ e he he'

/-- The span of some rows of an invertible matrix has dimension their number. -/
theorem finrank_span_rows {N : ℕ} (k : (Matrix (Fin N) (Fin N) ℂ)ˣ) (S : Finset (Fin N)) :
    Module.finrank ℂ (Submodule.span ℂ ((k : Matrix (Fin N) (Fin N) ℂ) '' (S : Set (Fin N)))) =
      S.card := by
  have hli : LinearIndependent ℂ (k : Matrix (Fin N) (Fin N) ℂ).row :=
    Matrix.linearIndependent_rows_iff_isUnit.2 k.isUnit
  have : (k : Matrix (Fin N) (Fin N) ℂ) '' (S : Set (Fin N)) =
      Set.range ((k : Matrix (Fin N) (Fin N) ℂ).row ∘ ((↑) : S → Fin N)) := by
    rw [Set.range_comp, Subtype.range_coe]
    rfl
  rw [this, finrank_span_eq_card (hli.comp _ Subtype.val_injective), Fintype.card_coe]

/-- Every subspace of `ℂ^N` is the span of some rows of an invertible matrix. -/
theorem exists_eq_span_rows {N : ℕ} (U : Submodule ℂ (Fin N → ℂ)) :
    ∃ (k : (Matrix (Fin N) (Fin N) ℂ)ˣ) (S : Finset (Fin N)),
      U = Submodule.span ℂ ((k : Matrix (Fin N) (Fin N) ℂ) '' (S : Set (Fin N))) := by
  obtain ⟨W, hW⟩ := U.exists_isCompl
  let b := ((Module.finBasis ℂ U).prod (Module.finBasis ℂ W)).map
    (Submodule.prodEquivOfIsCompl U W hW)
  have hcard : Fintype.card (Fin (Module.finrank ℂ U) ⊕ Fin (Module.finrank ℂ W)) =
      Fintype.card (Fin N) := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq hcard
  let K : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i => b (e.symm i)
  have hK : IsUnit K :=
    Matrix.linearIndependent_rows_iff_isUnit.1 (b.linearIndependent.comp _ e.symm.injective)
  refine ⟨hK.unit, Finset.univ.image (e ∘ Sum.inl), ?_⟩
  have him : (K : Fin N → Fin N → ℂ) '' (Finset.univ.image (e ∘ Sum.inl) : Finset (Fin N)) =
      U.subtype '' Set.range (Module.finBasis ℂ U) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine (Set.range_comp _ _).symm.trans (Eq.trans ?_ (Set.range_comp _ _))
    refine congrArg Set.range (funext fun a => ?_)
    change b (e.symm (e (Sum.inl a))) = (Module.finBasis ℂ U a : Fin N → ℂ)
    simp [b, Submodule.coe_prodEquivOfIsCompl']
  exact ((congrArg (Submodule.span ℂ) him).trans (by
    rw [Submodule.span_image, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype])).symm

/-- In the coordinates of the rows of `k`, the span of the rows in `S` has no other
coordinates. -/
theorem vecMul_inv_eq_zero {N : ℕ} (k : (Matrix (Fin N) (Fin N) ℂ)ˣ) (S : Finset (Fin N))
    {w : Fin N → ℂ}
    (hw : w ∈ Submodule.span ℂ ((k : Matrix (Fin N) (Fin N) ℂ) '' (S : Set (Fin N)))) {j : Fin N}
    (hj : j ∉ S) : (w ᵥ* ((k⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) j = 0 := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, hi, rfl⟩ := hu
    change ((k : Matrix (Fin N) (Fin N) ℂ) *
      ((k⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) i j = 0
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_ne]
    exact fun h => hj (h ▸ hi)
  | zero => simp
  | add u u' _ _ hu hu' => simp only [Matrix.add_vecMul, Pi.add_apply, hu, hu', add_zero]
  | smul c u _ hu => simp only [Matrix.smul_vecMul, Pi.smul_apply, hu, smul_zero]

/-- **King's condition through changes of basis**, for the matrices of a representation. -/
theorem forall_subspace_iff [Fintype Q.I₀] (θ : Q.I₀ → ℤ) (y : Q.Entry d → ℂ) :
    (∀ U : ∀ v, Submodule ℂ (Fin (d v) → ℂ),
      (∀ a, ∀ u ∈ U (Q.doubledSource a),
        Matrix.vecMul u (arrowMatrix y a) ∈ U (Q.doubledTarget a)) →
      (∃ v, U v ≠ ⊥) → (∃ v, U v ≠ ⊤) →
      ∑ v, θ v * (Module.finrank ℂ (U v) : ℤ) < 0) ↔ ¬ IsDestabilised θ y := by
  constructor
  · rintro h ⟨k, S, ⟨v₁, h₁⟩, ⟨v₂, h₂⟩, h₃, h₄⟩
    let U : ∀ v, Submodule ℂ (Fin (d v) → ℂ) := fun v =>
      Submodule.span ℂ ((k v : Matrix (Fin (d v)) (Fin (d v)) ℂ) '' (S v : Set (Fin (d v))))
    have hdim : ∀ v, Module.finrank ℂ (U v) = (S v).card := fun v => finrank_span_rows (k v) (S v)
    have := h U (fun a w hw => ?_) ⟨v₁, fun hb => ?_⟩ ⟨v₂, fun ht => h₂ ?_⟩
    · simp only [hdim] at this
      omega
    · induction hw using Submodule.span_induction with
      | zero => simp
      | add u u' _ _ hu hu' => rw [Matrix.add_vecMul]; exact add_mem hu hu'
      | smul c u _ hu => rw [Matrix.smul_vecMul]; exact Submodule.smul_mem _ c hu
      | mem u hu =>
        obtain ⟨i, hi, rfl⟩ := hu
        set B := arrowMatrix (conjugate (fun v => (k v : Matrix _ _ ℂ))
          (fun v => ((k v)⁻¹ : (Matrix _ _ ℂ)ˣ)) y) a with hB
        have hBA : (k (Q.doubledSource a) : Matrix _ _ ℂ) * arrowMatrix y a =
            B * (k (Q.doubledTarget a) : Matrix _ _ ℂ) := by
          rw [hB, arrowMatrix_conjugate]
          simp only [Matrix.mul_assoc, ← Units.val_mul]
          rw [ inv_mul_cancel, Units.val_one, Matrix.mul_one]
        change ((k (Q.doubledSource a) : Matrix (Fin (d (Q.doubledSource a)))
          (Fin (d (Q.doubledSource a))) ℂ) * arrowMatrix y a) i ∈ _
        rw [hBA, show (B * (k (Q.doubledTarget a) : Matrix (Fin (d (Q.doubledTarget a)))
            (Fin (d (Q.doubledTarget a))) ℂ)) i = ∑ j, B i j •
              (k (Q.doubledTarget a) : Matrix (Fin (d (Q.doubledTarget a)))
                (Fin (d (Q.doubledTarget a))) ℂ) j from by
            funext l; simp [Matrix.mul_apply, Finset.sum_apply]]
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hj : j ∈ S (Q.doubledTarget a)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
        · rw [show B i j = 0 from h₄ ⟨a, (i, j)⟩ hi hj, zero_smul]
          exact zero_mem _
    · have := hdim v₁
      rw [hb, finrank_bot] at this
      exact (Finset.card_pos.2 h₁).ne this
    · have := hdim v₂
      rw [ht, finrank_top, Module.finrank_fintype_fun_eq_card] at this
      exact Finset.eq_univ_of_card _ this.symm
  · intro h U hU hbot htop
    by_contra hcon
    choose k S hkS using fun v => exists_eq_span_rows (U v)
    refine h ⟨k, S, ?_, ?_, ?_, fun e he he' => ?_⟩
    · obtain ⟨v, hv⟩ := hbot
      refine ⟨v, Finset.nonempty_iff_ne_empty.2 fun he => hv ?_⟩
      rw [← Submodule.finrank_eq_zero, hkS v, finrank_span_rows, he, Finset.card_empty]
    · obtain ⟨v, hv⟩ := htop
      refine ⟨v, fun he => hv (Submodule.eq_top_of_finrank_eq ?_)⟩
      rw [hkS v, finrank_span_rows, he]
      simp
    · have : ∀ v, Module.finrank ℂ (U v) = (S v).card := fun v => by rw [hkS v, finrank_span_rows]
      simp only [this] at hcon
      omega
    · have hmem := hU e.1 ((k (Q.doubledSource e.1) : Matrix _ _ ℂ) e.2.1) (by
        rw [hkS]; exact Submodule.subset_span ⟨e.2.1, he, rfl⟩)
      rw [hkS] at hmem
      exact vecMul_inv_eq_zero _ _ hmem he'

/-- The matrices of a point of `M_fr(Q, d)°`. -/
def coordinates [DecidableEq Q.I₀] [Fintype Q.I₁]
    (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) : Q.Entry d → ℂ := fun e =>
  x (FramedCoordinateRing.gen ℂ Q d e.1 e.2.1 e.2.2)

/-- A point of `M_fr(Q, d)°` is stable when changes of basis do not destabilise its matrices. -/
theorem isStablePoint_iff [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁] (θ : Q.I₀ → ℤ)
    (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    FramedCoordinateRing.IsStablePoint θ x ↔
      ∑ v, θ v * (d v : ℤ) = 0 ∧ (∃ v, d v ≠ 0) ∧ ¬ IsDestabilised θ (coordinates x) :=
  and_congr_right fun _ => and_congr_right fun _ => forall_subspace_iff θ (coordinates x)

end ShortProofs.QuiverStability
