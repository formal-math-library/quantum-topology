/-
Coproducts of the Borel algebra and the projections to its pieces.
-/
import Canon.Lemmas.QuantumAffine.Transfer.AffineWords
import Canon.Lemmas.RootSystem.FiniteType
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Coproducts of the Borel algebra

`IsBorelCoproduct e₀ Δ` says that the algebra map `Δ` has the values of the coproduct on the
generators.  It forces the monomials in the `k_i` to be linearly independent.

## Main statements

* `QuantumAffine.Loop.linearIndependent_kBorel`.
* `QuantumAffine.Loop.pieceProj_of_mem`, `QuantumAffine.Loop.pieceProj_of_ne`: the projections.
-/

open Module TensorProduct

namespace QuantumGroup.QuantumAffine.Loop

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- An algebra map with the values of the coproduct on the generators of the Borel algebra. -/
structure IsBorelCoproduct (e₀ : borel C q) (Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q) :
    Prop where
  /-- The monomials in the `k_i` are group-like. -/
  kBorel : ∀ μ, Δ (kBorel C q μ) = Loop.kBorel C q μ ⊗ₜ Loop.kBorel C q μ
  /-- The coproduct of the generator of a node. -/
  nodeE : ∀ o, Δ (nodeE C q e₀ o) = QuantumAffine.nodeE C q e₀ o ⊗ₜ 1 +
    Loop.kBorel C q (nodeRoot C o) ⊗ₜ QuantumAffine.nodeE C q e₀ o

/-- The value of the form at a simple root. -/
theorem form_toWeight_single (μ : I → ℤ) (i : I) :
    C.form μ (C.toWeight (Pi.single i 1)) = (C.d i : ℤ) * C.toWeight μ i := by
  rw [C.form_toWeight_comm, C.form_single_left]

/-- The monomials in the `k_i` differ. -/
theorem kBorel_injective (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    Function.Injective (kBorel C q) := by
  intro μ ν h
  refine hC.toWeight_injective (funext fun i => ?_)
  have h' : (kmono C q μ : QuantumLoop C q) = kmono C q ν := congrArg Subtype.val h
  have h1 := kmono_mul_of_mem μ (xgen_mem_piece (C := C) (q := q) 1 i 0)
  rw [h', kmono_mul_of_mem ν (xgen_mem_piece (C := C) (q := q) 1 i 0), ← sub_eq_zero, ← sub_smul,
    smul_eq_zero, Units.mul_left_eq_zero] at h1
  have h2 := h1.resolve_right (by simpa [xgen] using toLoop_x_pos_pow_ne_zero hC hq i 0 1)
  rw [sub_eq_zero] at h2
  have h3 := injective_zpow_iff_not_isOfFinOrder.2 hq (Units.ext h2)
  rw [Units.val_one, one_smul, form_toWeight_single, form_toWeight_single] at h3
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 (C.d_pos i).ne') h3.symm

/-- Distinct nonzero vectors with `Δ x = x ⊗ x` are linearly independent. -/
theorem linearIndependent_of_groupLike {ι V : Type*} [AddCommGroup V] [Module ℂ V] {g : ι → V}
    (hg : Function.Injective g) (h0 : ∀ a, g a ≠ 0) (Δ : V →ₗ[ℂ] V ⊗[ℂ] V)
    (hΔ : ∀ a, Δ (g a) = g a ⊗ₜ g a) : LinearIndependent ℂ g := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  induction s using Finset.induction with
  | empty => exact linearIndependent_empty_type
  | insert a s ha ih =>
    show LinearIndepOn ℂ g ((insert a s : Finset ι) : Set ι)
    rw [Finset.coe_insert, linearIndepOn_insert (by simpa using ha)]
    refine ⟨ih, fun hmem => ?_⟩
    obtain ⟨f, hfs, hf⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hmem
    have ih' : LinearIndependent ℂ fun b : ↥s => g b := ih
    have hli := ih'.tmul_of_flat_left ih'
    have hsum : g a = ∑ b : ↥s, f b • g b := by
      rw [← hf, Finsupp.linearCombination_apply_of_mem_supported ℂ hfs]
      exact (Finset.sum_coe_sort s fun b => f b • g b).symm
    have hΔa := hΔ a
    conv_lhs at hΔa => rw [hsum]
    conv_rhs at hΔa => rw [hsum]
    simp only [map_sum, map_smul, hΔ, sum_tmul, tmul_sum, smul_tmul_smul] at hΔa
    have key : ∀ b c : ↥s, (if b = c then f b else 0) = f b * f c := by
      intro b c
      have h0 : ∑ p : ↥s × ↥s, ((if p.1 = p.2 then f p.1 else 0) - f p.1 * f p.2) •
          (g p.1 ⊗ₜ[ℂ] g p.2) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
          Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_eq_zero]
        rw [hΔa, Finset.sum_comm]
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 (b, c))
    by_cases hall : ∀ b : ↥s, f b = 0
    · simp only [hall, zero_smul, Finset.sum_const_zero] at hsum
      exact h0 a hsum
    · push Not at hall
      obtain ⟨b, hb⟩ := hall
      have hb1 : f b = 1 := by
        have := key b b
        rw [if_pos rfl] at this
        exact (mul_right_eq_self₀.1 this.symm).resolve_right hb
      have hrest : ∀ c, c ≠ b → f c = 0 := fun c hc => by
        have := key b c
        rwa [if_neg hc.symm, hb1, one_mul, eq_comm] at this
      rw [Finset.sum_eq_single b (fun c _ hc => by rw [hrest c hc, zero_smul])
        (fun h => absurd (Finset.mem_univ b) h), hb1, one_smul] at hsum
      exact ha (hg hsum ▸ b.2)

/-- **The monomials in the `k_i` are linearly independent.** -/
theorem linearIndependent_kBorel [Nonempty I] (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {e₀ : borel C q}
    {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q} (hΔ : IsBorelCoproduct e₀ Δ) :
    LinearIndependent ℂ (kBorel C q) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have : Nontrivial (borel C q) := nontrivial_of_ne (Borel.e C q i) 0 fun h =>
    toLoop_x_pos_pow_ne_zero hC hq i 0 1 (by rw [pow_one]; exact congrArg Subtype.val h)
  refine linearIndependent_of_groupLike (kBorel_injective hC hq) (fun μ h => ?_) Δ.toLinearMap
    hΔ.kBorel
  have h1 := kBorel_mul_neg (C := C) (q := q) μ
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

variable (C q) in
/-- A piece inside the Borel algebra. -/
noncomputable def borelPiece (p : (I → ℤ) × ℤ) : Submodule ℂ (borel C q) :=
  (piece C q p.1 p.2).comap (borel C q).val.toLinearMap

omit [DecidableEq I] in
/-- Membership of a piece of the Borel algebra. -/
theorem mem_borelPiece [DecidableEq I] {p : (I → ℤ) × ℤ} {b : borel C q} :
    b ∈ borelPiece C q p ↔ (b : QuantumLoop C q) ∈ piece C q p.1 p.2 := Iff.rfl

/-- The pieces multiply. -/
theorem mul_mem_borelPiece {p p' : (I → ℤ) × ℤ} {a b : borel C q} (ha : a ∈ borelPiece C q p)
    (hb : b ∈ borelPiece C q p') : a * b ∈ borelPiece C q (p + p') :=
  mul_mem_piece ha hb

/-- The monomials in the `k_i` are of weight and degree zero. -/
theorem kBorel_mem_borelPiece (μ : I → ℤ) : kBorel C q μ ∈ borelPiece C q 0 :=
  kmono_mem_piece μ

/-- A monomial in the `k_i` past an element of a piece. -/
theorem kBorel_mul_of_mem {p : (I → ℤ) × ℤ} {b : borel C q} (hb : b ∈ borelPiece C q p)
    (μ : I → ℤ) : kBorel C q μ * b =
      ((q ^ C.form μ (C.toWeight p.1) : ℂˣ) : ℂ) • (b * kBorel C q μ) :=
  Subtype.ext <| by simpa using kmono_mul_of_mem μ hb

variable {e₀ : borel C q} {f₀ : QuantumLoop C q} (hpair : IsNodeZeroPair C q e₀ f₀)
  (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)

include hpair in
/-- A monomial in the generators of the nodes lies in the piece of its weight and degree. -/
theorem prod_nodeE_mem_borelPiece (w : List (Option I)) :
    (w.map (nodeE C q e₀)).prod ∈
      borelPiece C q ((w.map (nodeRoot C)).sum, (w.map nodeDegree).sum) :=
  prod_nodeE_mem_piece hpair w

include hC hq in
/-- The pieces of the Borel algebra are independent. -/
theorem iSupIndep_borelPiece : iSupIndep (borelPiece C q) := by
  intro p
  rw [disjoint_iff, eq_bot_iff]
  rintro b ⟨hb, hb'⟩
  have hmap : (b : QuantumLoop C q) ∈ ⨆ (p') (_ : p' ≠ p), piece C q p'.1 p'.2 :=
    (iSup₂_le fun p' hp' x hx => Submodule.mem_comap.2
      (Submodule.mem_iSup_of_mem p' (Submodule.mem_iSup_of_mem hp' hx)) :
      (⨆ (p') (_ : p' ≠ p), borelPiece C q p') ≤
        (⨆ (p') (_ : p' ≠ p), piece C q p'.1 p'.2).comap (borel C q).val.toLinearMap) hb'
  exact (Submodule.mem_bot ℂ).2 (Subtype.ext
    (Submodule.disjoint_def.1 (iSupIndep_piece hC hq p) _ hb hmap))

include hpair hC hq in
/-- The pieces span the Borel algebra. -/
theorem iSup_borelPiece : ⨆ p, borelPiece C q p = ⊤ := by
  refine eq_top_iff.2 fun b _ => ?_
  have h := borel_le_wordSpan hpair hC hq b.2
  suffices h' : wordSpan C q e₀ ≤ (⨆ p, borelPiece C q p).map (borel C q).val.toLinearMap by
    obtain ⟨b', hb', he⟩ := h' h
    exact Subtype.ext he ▸ hb'
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨w, μ⟩, rfl⟩
  refine ⟨(w.map (nodeE C q e₀)).prod * kBorel C q μ, ?_, by simp⟩
  refine Submodule.mem_iSup_of_mem ((w.map (nodeRoot C)).sum, (w.map nodeDegree).sum) ?_
  simpa using mul_mem_borelPiece (prod_nodeE_mem_borelPiece hpair w) (kBorel_mem_borelPiece μ)

variable (C q) in
/-- The projection of the Borel algebra to a piece. -/
noncomputable def pieceProj (p : (I → ℤ) × ℤ) : borel C q →ₗ[ℂ] borel C q :=
  (borelPiece C q p).subtype ∘ₗ componentProjection (borelPiece C q) p

include hpair hC hq in
/-- A piece has the sum of the others as complement. -/
theorem isCompl_borelPiece (p : (I → ℤ) × ℤ) :
    IsCompl (borelPiece C q p) (⨆ p' ≠ p, borelPiece C q p') := by
  refine ⟨iSupIndep_borelPiece hC hq p, codisjoint_iff.2 ?_⟩
  rw [eq_top_iff, ← iSup_borelPiece hpair hC hq]
  refine iSup_le fun p' => ?_
  rcases eq_or_ne p' p with rfl | h
  · exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le p' h le_rfl)

include hpair hC hq in
/-- The projection fixes its piece. -/
theorem pieceProj_of_mem {p : (I → ℤ) × ℤ} {b : borel C q} (hb : b ∈ borelPiece C q p) :
    pieceProj C q p b = b := by
  rw [pieceProj, componentProjection, dif_pos (isCompl_borelPiece hpair hC hq p),
    LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left _ hb]
  rfl

include hpair hC hq in
/-- The projection kills the other pieces. -/
theorem pieceProj_of_ne {p p' : (I → ℤ) × ℤ} (h : p' ≠ p) {b : borel C q}
    (hb : b ∈ borelPiece C q p') : pieceProj C q p b = 0 := by
  rw [pieceProj, componentProjection, dif_pos (isCompl_borelPiece hpair hC hq p),
    LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_right _
      (Submodule.mem_iSup_of_mem p' (Submodule.mem_iSup_of_mem h hb))]
  rfl

include hpair hC hq in
/-- The projections of a pure tensor in two pieces. -/
theorem pieceProj_of_mem_ite {p p' : (I → ℤ) × ℤ} {b : borel C q} (hb : b ∈ borelPiece C q p') :
    pieceProj C q p b = if p' = p then b else 0 := by
  split_ifs with h
  · exact pieceProj_of_mem hpair hC hq (h ▸ hb)
  · exact pieceProj_of_ne hpair hC hq h hb

end QuantumGroup.QuantumAffine.Loop
