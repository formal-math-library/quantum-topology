import Canon.TemperleyLieb.TensorIdeal
import Canon.TemperleyLieb.Algebra
import Canon.Lemmas.TemperleyLieb.Bend
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.TensorLaws
import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.Lemmas.TemperleyLieb.GramForm
import Canon.Lemmas.TemperleyLieb.GramNondegenerate
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.Mirror
import Canon.Lemmas.TemperleyLieb.NegligibleIdeal
import Canon.Lemmas.TemperleyLieb.PartialTrace
import Canon.Lemmas.TemperleyLieb.TensorHom
import Canon.Lemmas.TemperleyLieb.TensorUnit
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Tensor ideals of the Temperley–Lieb category: minimality and the negligible morphisms

## The Jones–Wenzl element in every nonzero tensor ideal

Let `f` be an element of the Temperley–Lieb algebra on `s` strands with `f z f = ε(z) f` for all
`z`, over a field. If the Gram matrix of the monic diagrams from `s` to `s + 2 p` points, with
entries `⟨y, x⟩ = ε(flip y ∘ x)`, is non-degenerate for every `p`, then `f` lies in every
nonzero tensor ideal of the Temperley–Lieb category.

* `TensorIdeal.exists_ne_zero_of_ne_bot`: a nonzero tensor ideal has a nonzero morphism without
  bottom points (bending);
* `exists_coeff_id_ne_zero`: a nonzero combination `b` of diagrams without bottom points, with
  `s` strands added on its left, pairs non-trivially with some monic diagram;
* `TensorIdeal.mem_of_det_ne_zero`: the statement above;
* `TensorIdeal.jonesWenzl_mem_of_det_ne_zero`: the case of the Jones–Wenzl element;
* `TensorIdeal.jonesWenzl_mem_of_ne_bot`, `TensorIdeal.generatedBy_jonesWenzl_le`: at the loop
  value `q + q⁻¹` with `q ^ 2` a primitive `m`-th root of unity, in characteristic zero, every
  nonzero tensor ideal contains the Jones–Wenzl element on `m - 1` strands, hence the tensor
  ideal that it generates.

## Negligible morphisms and juxtaposition

* `isNegligible_strandRight`, `IsNegligible.tensorHom_id_right`, `IsNegligible.tensorHom_right`:
  a negligible morphism with a strand, with vertical strands, or with any morphism placed on its
  right is negligible (partial trace and Markov property);
* `IsNegligible.tensorHom_id_left`, `IsNegligible.tensorHom_left`: the same on the left, by
  reflection in a vertical line;
* `negligibleSubmodule`, `negligibleTensorIdeal`: the negligible morphisms between two objects
  form a linear subspace, and these subspaces form a tensor ideal.
-/

namespace TemperleyLiebB

open CategoryTheory

section raw

variable {m n m' n' : ℕ}

/-- Identity strands to the left of a diagram without bottom points form a monic diagram. -/
theorem Diagram.isMonic_id_tensor (s : ℕ) {N : ℕ} (d : Diagram 0 N) :
    Diagram.IsMonic (m := s) (n := s + N) ((Diagram.id s).tensor d) := by
  intro i
  refine ⟨Fin.castAdd N i, ?_⟩
  have h := tensorPartner_apply (idPartner s) d.1 (Sum.inl (Sum.inl i))
  rw [tensorEquiv_inl_inl] at h
  exact h.trans (tensorEquiv_inl_inr i)

/-- A diagram is determined by its juxtaposition with a fixed diagram on its left. -/
theorem Diagram.tensor_right_injective (a : Diagram m n) :
    Function.Injective fun d : Diagram m' n' => a.tensor d := by
  intro d d' h
  apply Subtype.ext
  funext v
  have h' : tensorPartner a.1 d.1 = tensorPartner a.1 d'.1 := congrArg Subtype.val h
  have h'' := congrFun h' (tensorEquiv m n m' n' (Sum.inr v))
  rw [tensorPartner_apply, tensorPartner_apply] at h''
  simpa using h''

end raw

section ideal

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- A nonzero tensor ideal of the Temperley–Lieb category contains a nonzero morphism without
bottom points. -/
theorem TensorIdeal.exists_ne_zero_of_ne_bot (I : TensorIdeal k δ) (hI : I ≠ ⊥) :
    ∃ (N : ℕ) (b : TLCat.obj k δ 0 ⟶ TLCat.obj k δ N),
      b ∈ I.hom (TLCat.obj k δ 0) (TLCat.obj k δ N) ∧ b ≠ 0 := by
  have h : ∃ (m n : ℕ) (a : TLCat.obj k δ m ⟶ TLCat.obj k δ n),
      a ∈ I.hom (TLCat.obj k δ m) (TLCat.obj k δ n) ∧ a ≠ 0 := by
    by_contra hcon
    apply hI
    refine TensorIdeal.ext fun m n => ?_
    change I.hom (TLCat.obj k δ m) (TLCat.obj k δ n) = ⊥
    refine le_antisymm (fun a ha => ?_) bot_le
    by_contra ha0
    exact hcon ⟨m, n, a, ha, fun h0 => ha0 (by rw [h0]; exact Submodule.zero_mem _)⟩
  obtain ⟨m, n, a, ha, ha0⟩ := h
  exact exists_ne_zero_of_closed δ
    (fun m n x => x ∈ I.hom (TLCat.obj k δ m) (TLCat.obj k δ n))
    (fun l m n u x hx => I.comp_mem_left u hx)
    (fun m n x hx => I.tensor_mem_right (Finsupp.single (Diagram.id 1) 1) hx) a ha ha0

end ideal

section pairing

universe u

variable {K : Type u} [Field K] (δ : K) {s n N : ℕ}

/-- Juxtaposition with a fixed diagram on the left acts on a combination of diagrams term by
term. -/
theorem tensorLin_single_left {m n m' n' : ℕ} (a : Diagram m n) (b : Diagram m' n' →₀ K) :
    tensorLin (Finsupp.single a 1) b = Finsupp.mapDomain (fun d => a.tensor d) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.mapDomain_add, hx, hy]
  | single d r => rw [tensorLin_single_single, Finsupp.mapDomain_single, one_mul]

/-- A combination of diagrams in which only monic diagrams occur is the sum of its monic
terms. -/
theorem eq_sum_monicDiagram (v : Diagram s n →₀ K) (hv : ∀ d, v d ≠ 0 → d.IsMonic) :
    v = ∑ x : MonicDiagram s n, Finsupp.single x.1 (v x.1) := by
  classical
  ext d
  rw [Finsupp.finsetSum_apply]
  by_cases hd : d.IsMonic
  · have h := Finset.sum_eq_single (s := Finset.univ)
      (f := fun x : MonicDiagram s n => (Finsupp.single x.1 (v x.1)) d) ⟨d, hd⟩
      (fun x _ hx => by
        show (Finsupp.single x.1 (v x.1)) d = 0
        rw [Finsupp.single_apply, if_neg]
        intro h
        exact hx (Subtype.ext h))
      (fun h => absurd (Finset.mem_univ _) h)
    exact (h.trans Finsupp.single_eq_same).symm
  · have h0 : v d = 0 := by
      by_contra h
      exact hd (hv d h)
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Finsupp.single_apply, if_neg]
    intro h
    exact hd (h ▸ x.2)

/-- If the Gram matrix of the monic diagrams from `s` to `s + N` points is non-degenerate, then
a nonzero combination of diagrams without bottom points, with `s` strands added on its left,
has a composite with a reflected monic diagram in which the identity diagram occurs. -/
theorem exists_coeff_id_ne_zero (hdet : (gram δ s (s + N)).det ≠ 0)
    (b : Diagram 0 N →₀ K) (hb : b ≠ 0) :
    ∃ y : Diagram (s + N) s →₀ K,
      (compose (l := s) δ (tensorLin (m := s) (m' := 0) (Finsupp.single (Diagram.id s) 1) b) y)
        (Diagram.id s) ≠ 0 := by
  classical
  have hv_eq := tensorLin_single_left (m := s) (m' := 0) (Diagram.id s) b
  generalize tensorLin (m := s) (m' := 0) (Finsupp.single (Diagram.id s) (1 : K)) b = v at hv_eq ⊢
  have hv0 : v ≠ 0 := by
    rw [hv_eq]
    intro h
    exact hb (Finsupp.mapDomain_injective (Diagram.tensor_right_injective (Diagram.id s))
      (h.trans Finsupp.mapDomain_zero.symm))
  have hvm : ∀ d : Diagram s (s + N), v d ≠ 0 → d.IsMonic := by
    intro d hd
    rw [hv_eq] at hd
    have h := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hd)
    obtain ⟨d', -, rfl⟩ := Finset.mem_image.mp h
    exact Diagram.isMonic_id_tensor s d'
  obtain ⟨d, hd⟩ := Finsupp.support_nonempty_iff.mpr hv0
  have hw : (fun x : MonicDiagram s (s + N) => v x.1) ≠ 0 := by
    intro h
    exact (Finsupp.mem_support_iff.mp hd)
      (congrFun h ⟨d, hvm d (Finsupp.mem_support_iff.mp hd)⟩)
  obtain ⟨y, hy⟩ := Function.ne_iff.mp fun h => hw (Matrix.eq_zero_of_mulVec_eq_zero hdet h)
  refine ⟨flipLin (Finsupp.single y.1 1), ?_⟩
  have hsum := eq_sum_monicDiagram v hvm
  have e : (compose δ v (flipLin (Finsupp.single y.1 1))) (Diagram.id s) =
      ∑ x : MonicDiagram s (s + N), gram δ s (s + N) y x * v x.1 := by
    conv_lhs => rw [hsum]
    rw [map_sum, LinearMap.sum_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
    exact congrArg (fun r => r * v x.1) (compose_flipLin_apply_id δ y x)
  rw [e]
  exact hy

variable {δ}

/-- Let `f` be an element of the Temperley–Lieb algebra on `s` strands, over a field, with
`f z f = ε(z) f` for all `z`, where `ε` is the coefficient of the identity diagram. If for
every `p` the Gram matrix of the monic diagrams from `s` to `s + 2 p` points is non-degenerate,
then every nonzero tensor ideal of the Temperley–Lieb category contains `f`. -/
theorem TensorIdeal.mem_of_det_ne_zero (f : TL K δ s)
    (hf : ∀ z : TL K δ s, f * z * f = TL.eps K δ s z • f)
    (hdet : ∀ p : ℕ, (gram δ s (s + 2 * p)).det ≠ 0) (I : TensorIdeal K δ) (hI : I ≠ ⊥) :
    (f : TLCat.obj K δ s ⟶ TLCat.obj K δ s) ∈ I.hom (TLCat.obj K δ s) (TLCat.obj K δ s) := by
  have key : ∀ g z : TLCat.obj K δ s ⟶ TLCat.obj K δ s,
      g ≫ z ≫ g = TL.eps K δ s z • g → z ∈ I.hom (TLCat.obj K δ s) (TLCat.obj K δ s) →
      TL.eps K δ s z ≠ 0 → g ∈ I.hom (TLCat.obj K δ s) (TLCat.obj K δ s) := by
    intro g z e hz hy
    have h1 := I.comp_mem_left g (I.comp_mem_right g hz)
    rw [e] at h1
    have h2 := (I.hom (TLCat.obj K δ s) (TLCat.obj K δ s)).smul_mem (TL.eps K δ s z)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hy, one_smul] at h2
  obtain ⟨N, b, hb, hb0⟩ := I.exists_ne_zero_of_ne_bot hI
  -- the number of top points is even
  obtain ⟨d, -⟩ := Finsupp.support_nonempty_iff.mpr (show (b : Diagram 0 N →₀ K) ≠ 0 from hb0)
  have hcard : 0 < Fintype.card (Diagram 0 N) := Fintype.card_pos_iff.mpr ⟨d⟩
  have hN : Even N := by
    rw [card_diagram] at hcard
    by_contra h
    rw [if_neg (by simpa using h)] at hcard
    exact absurd hcard (lt_irrefl 0)
  obtain ⟨p, hp⟩ := hN
  obtain rfl : N = 2 * p := by omega
  obtain ⟨y, hy⟩ := exists_coeff_id_ne_zero δ (hdet p) b hb0
  have hv := I.tensor_mem_left
    (Finsupp.single (Diagram.id s) 1 : TLCat.obj K δ s ⟶ TLCat.obj K δ s) hb
  exact key f _ (hf _) (I.comp_mem_right (a := TLCat.obj K δ (s + 0)) y hv) hy

/-- If the Chebyshev values `Δ 0, …, Δ (s - 1)` at the loop value are invertible and the Gram
matrices of the monic diagrams from `s` to `s + 2 p` points are non-degenerate, then every
nonzero tensor ideal of the Temperley–Lieb category contains the Jones–Wenzl element on `s`
strands. -/
theorem TensorIdeal.jonesWenzl_mem_of_det_ne_zero
    (hΔ : ∀ j : ℕ, j < s → IsUnit ((Polynomial.Chebyshev.S K j).eval δ))
    (hdet : ∀ p : ℕ, (gram δ s (s + 2 * p)).det ≠ 0) (I : TensorIdeal K δ) (hI : I ≠ ⊥) :
    (jonesWenzl K δ s : TLCat.obj K δ s ⟶ TLCat.obj K δ s) ∈
      I.hom (TLCat.obj K δ s) (TLCat.obj K δ s) :=
  TensorIdeal.mem_of_det_ne_zero (jonesWenzl K δ s)
    (fun z => by rw [jonesWenzl_mul hΔ, smul_mul_assoc, jonesWenzl_mul_self hΔ]) hdet I hI

/-- **Minimality.** Over a field of characteristic zero, let `q * q' = 1` with `q ^ 2` a
primitive `m`-th root of unity, `2 ≤ m`. Every nonzero tensor ideal of the Temperley–Lieb
category with loop value `q + q'` contains the Jones–Wenzl element on `m - 1` strands. -/
theorem TensorIdeal.jonesWenzl_mem_of_ne_bot [CharZero K] {q q' : K} (h : q * q' = 1) {m : ℕ}
    (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m) (I : TensorIdeal K (q + q')) (hI : I ≠ ⊥) :
    (jonesWenzl K (q + q') (m - 1) : TLCat.obj K (q + q') (m - 1) ⟶ TLCat.obj K (q + q') (m - 1)) ∈
      I.hom (TLCat.obj K (q + q') (m - 1)) (TLCat.obj K (q + q') (m - 1)) :=
  TensorIdeal.jonesWenzl_mem_of_det_ne_zero
    (fun _ hj => isUnit_iff_ne_zero.mpr
      (QuantumInteger.eval_S_ne_zero_of_lt h hm h2 (by omega)))
    (fun p => det_gram_ne_zero h hm h2 p) I hI

/-- The tensor ideal generated by the Jones–Wenzl element on `m - 1` strands is contained in
every nonzero tensor ideal, at the loop value `q + q'` with `q ^ 2` a primitive `m`-th root of
unity. -/
theorem TensorIdeal.generatedBy_jonesWenzl_le [CharZero K] {q q' : K} (h : q * q' = 1) {m : ℕ}
    (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m) (I : TensorIdeal K (q + q')) (hI : I ≠ ⊥) :
    TensorIdeal.generatedBy (jonesWenzl K (q + q') (m - 1)) ≤ I :=
  sInf_le (TensorIdeal.jonesWenzl_mem_of_ne_bot h hm h2 I hI)

end pairing

section NegligibleTensor

universe u

variable {k : Type u} [CommRing k] {δ : k} {m n m' n' : ℕ}

/-- The partial trace of a composite that begins with a combination of diagrams with a strand
added on its right: the added strand is bent and closed on the second factor. -/
theorem ptrace_compose_tensorLin_id (δ : k) (x : Diagram m n →₀ k)
    (y : Diagram (n + 1) (m + 1) →₀ k) :
    ptrace δ m (compose δ (tensorLin x (Finsupp.single (Diagram.id 1) 1)) y) =
      compose δ x (compose δ (bendLin y) (Finsupp.single (Diagram.id (m + 1)).bend.flip 1)) := by
  rw [ptrace_apply, ← compose_bendLin, compose_assoc]

/-- The Markov trace of a composite that begins with a morphism with a strand added on its
right is the Markov trace of a composite that begins with the morphism. -/
theorem markovTrace_strandRight_comp (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (y : TLCat.obj k δ (n + 1) ⟶ TLCat.obj k δ (m + 1)) :
    markovTrace k δ (m + 1) (strandRight δ m n x ≫ y) =
      markovTrace k δ m (x ≫ (compose δ (bendLin y)
        (Finsupp.single (Diagram.id (m + 1)).bend.flip 1) :
          TLCat.obj k δ n ⟶ TLCat.obj k δ m)) :=
  (markovTrace_ptrace δ _).symm.trans
    (congrArg (markovTrace k δ m) (ptrace_compose_tensorLin_id δ x y))

/-- A negligible morphism with a strand added on its right is negligible. -/
theorem isNegligible_strandRight {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (hx : IsNegligible k δ x) : IsNegligible k δ (strandRight δ m n x) := by
  rw [isNegligible_iff_comp] at hx ⊢
  intro y
  rw [markovTrace_strandRight_comp]
  exact hx _

/-- A negligible morphism with vertical strands placed on its right is negligible. -/
theorem IsNegligible.tensorHom_id_right {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (hx : IsNegligible k δ x) (c : ℕ) :
    IsNegligible k δ (tensorHom x (𝟙 (TLCat.obj k δ c))) := by
  induction c with
  | zero =>
    have h : tensorHom x (𝟙 (TLCat.obj k δ 0)) = x := tensorLin_id_zero x
    rw [h]
    exact hx
  | succ c ih =>
    have h : tensorHom x (𝟙 (TLCat.obj k δ (c + 1))) =
        strandRight δ (m + c) (n + c) (tensorHom x (𝟙 (TLCat.obj k δ c))) :=
      (congrArg (tensorLin x) (tensorLin_id_id c 1).symm).trans
        (tensorLin_tensorLin_one x _ _).symm
    rw [h]
    exact isNegligible_strandRight ih

/-- A negligible morphism with any morphism placed on its right is negligible. -/
theorem IsNegligible.tensorHom_right {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (hx : IsNegligible k δ x) (u : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    IsNegligible k δ (tensorHom x u) := by
  have h : tensorHom x u =
      tensorHom x (𝟙 (TLCat.obj k δ m')) ≫ tensorHom (𝟙 (TLCat.obj k δ n)) u := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [h]
  exact (hx.tensorHom_id_right m').comp_right _

/-- A negligible morphism with vertical strands placed on its left is negligible. -/
theorem IsNegligible.tensorHom_id_left {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (hx : IsNegligible k δ x) (c : ℕ) :
    IsNegligible k δ (tensorHom (𝟙 (TLCat.obj k δ c)) x) :=
  isNegligible_tensorHom_id_left c (fun _ h => h.tensorHom_id_right c) x hx

/-- A negligible morphism with any morphism placed on its left is negligible. -/
theorem IsNegligible.tensorHom_left {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (hx : IsNegligible k δ x) (u : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    IsNegligible k δ (tensorHom u x) := by
  have h : tensorHom u x =
      tensorHom (𝟙 (TLCat.obj k δ m')) x ≫ tensorHom u (𝟙 (TLCat.obj k δ n)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [h]
  exact (hx.tensorHom_id_left m').comp_right _

variable (k δ) in
/-- The negligible morphisms from `a` to `b` of the Temperley–Lieb category, as a linear
subspace of the morphisms from `a` to `b`. -/
noncomputable def negligibleSubmodule (a b : TLCat k δ) : Submodule k (a ⟶ b) where
  carrier := {x | IsNegligible k δ x}
  add_mem' := fun hx hy => hx.add hy
  zero_mem' := isNegligible_zero
  smul_mem' := fun r _ hx => hx.smul r

variable (k δ) in
/-- The tensor ideal of the negligible morphisms of the Temperley–Lieb category. -/
noncomputable def negligibleTensorIdeal : TensorIdeal k δ where
  hom := negligibleSubmodule k δ
  comp_mem hx w u := ⟨IsNegligible.comp_left hx u, IsNegligible.comp_right hx w⟩
  tensor_mem hx u := ⟨IsNegligible.tensorHom_right hx u, IsNegligible.tensorHom_left hx u⟩

/-- A morphism lies in the tensor ideal of negligible morphisms exactly when it is
negligible. -/
theorem mem_negligibleTensorIdeal {a b : TLCat k δ} (x : a ⟶ b) :
    x ∈ (negligibleTensorIdeal k δ).hom a b ↔ IsNegligible k δ x :=
  Iff.rfl

end NegligibleTensor

end TemperleyLiebB
