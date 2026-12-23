/-
The scalar open-closed topological field theory: every state space is the line of complex
numbers and every product multiplies its entries.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosedTFT.JoinedStates

/-!
# The scalar open-closed topological field theory

The simplest `OpenClosedTopologicalFieldTheory`: the bulk state space and every boundary state
space is the line `ℂ`, all of whose vectors are even, and the product of a surface with `m`
incoming and `n` outgoing string boundaries is `x₁ ⊗ ⋯ ⊗ x_m ↦ (x₁ ⋯ x_m) • 1 ⊗ ⋯ ⊗ 1`,
whatever the surface.

## Main definitions

* `OpenClosedTopologicalFieldTheory.scalarTheory L`: the theory.

## Main statements

* `OpenClosedTopologicalFieldTheory.gradedReindex_tprod`: the graded permutation on a tensor of
  homogeneous vectors.
* `OpenClosedTopologicalFieldTheory.scalarTheory_Φ_tprod`: the products of the scalar theory.
* `OpenClosedTopologicalFieldTheory.scalarTheory_amplitude`: the number which the scalar theory
  gives to a surface without outgoing string boundaries.
* `OpenClosedTopologicalFieldTheory.scalarTheory_state`: the state which the scalar theory gives
  to a surface with one outgoing string boundary.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory

open TensorProduct

/-- A degree is `0` or `1`. -/
theorem zmodTwo_eq_zero_or_one (e : ZMod 2) : e = 0 ∨ e = 1 := by
  revert e
  decide

section Graded

variable {V : Type} [AddCommGroup V] [Module ℂ V] (G : SuperVectorSpace ℂ V)

/-- The projection onto the part of degree `e` fixes the vectors of degree `e`. -/
theorem parityProj_of_mem {e : ZMod 2} {x : V} (hx : x ∈ G.part e) : parityProj G e x = x := by
  rcases zmodTwo_eq_zero_or_one e with rfl | rfl
  · simp only [parityProj, if_true]
    exact Submodule.projection_apply_of_mem_left G.isCompl hx
  · simp only [parityProj, show (1 : ZMod 2) ≠ 0 by decide, if_false]
    exact Submodule.projection_apply_of_mem_left G.isCompl.symm hx

/-- The projection onto the part of degree `e` kills the vectors of the other degree. -/
theorem parityProj_of_mem_of_ne {e e' : ZMod 2} (h : e' ≠ e) {x : V} (hx : x ∈ G.part e) :
    parityProj G e' x = 0 := by
  rcases zmodTwo_eq_zero_or_one e with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one e' with rfl | rfl
  · exact absurd rfl h
  · simp only [parityProj, show (1 : ZMod 2) ≠ 0 by decide, if_false]
    exact Submodule.projection_apply_of_mem_right G.isCompl.symm hx
  · simp only [parityProj, if_true]
    exact Submodule.projection_apply_of_mem_right G.isCompl hx
  · exact absurd rfl h

end Graded

section Tensor

variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] (G : ∀ i, SuperVectorSpace ℂ (V i))

/-- A tensor of homogeneous vectors is homogeneous, and its degree is the sum of their
degrees. -/
theorem tprod_mem_tensorPart {d : ι → ZMod 2} {x : ∀ i, V i}
    (hx : ∀ i, x i ∈ (G i).part (d i)) : (⨂ₜ[ℂ] i, x i) ∈ tensorPart G (∑ i, d i) :=
  Submodule.subset_span ⟨d, x, hx, rfl, rfl⟩


end Tensor

section Reindex

variable {n : ℕ} {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (G : ∀ i, SuperVectorSpace ℂ (V i))

/-- The graded permutation on homogeneous vectors: the new factor `i` is the old factor `σ i`,
and the sign is the Koszul sign of the degrees. -/
theorem gradedReindex_tprod (σ : Equiv.Perm (Fin n)) {d : Fin n → ZMod 2} {x : ∀ i, V i}
    (hx : ∀ i, x i ∈ (G i).part (d i)) :
    gradedReindex G σ (⨂ₜ[ℂ] i, x i) = OpenClosedTFT.koszulSign σ d • ⨂ₜ[ℂ] i, x (σ i) := by
  unfold gradedReindex
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, PiTensorProduct.map_tprod]
  rw [Finset.sum_eq_single d]
  · have h : (fun i => parityProj (G i) (d i) (x i)) = x :=
      funext fun i => parityProj_of_mem (G i) (hx i)
    rw [h, PiTensorProduct.reindex_tprod]
    rfl
  · intro d' _ hd
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
    rw [(PiTensorProduct.tprod ℂ).map_coord_zero j
      (parityProj_of_mem_of_ne (G j) hj (hx j)), map_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ d) h


end Reindex

section Scalar

variable {L : Type}

/-- The grading of a space all of whose vectors are even. -/
def evenGrading (V : Type) [AddCommGroup V] [Module ℂ V] : SuperVectorSpace ℂ V where
  part e := if e = 0 then ⊤ else ⊥
  isCompl := by
    simp only [if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false]
    exact isCompl_top_bot

/-- A linear map between tensor products of spaces all of whose vectors are even has degree
zero. -/
theorem hasDegree_zero_of_even {ι κ : Type} [Fintype ι] [Fintype κ] {V : ι → Type}
    {V' : κ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ j, AddCommGroup (V' j)] [∀ j, Module ℂ (V' j)] (G : ∀ i, SuperVectorSpace ℂ (V i))
    (G' : ∀ j, SuperVectorSpace ℂ (V' j)) (hG : ∀ i, (G i).part 1 = ⊥)
    (hG' : ∀ j, (G' j).part 0 = ⊤) (f : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] j, V' j) :
    HasDegree G G' f 0 := by
  have htop : tensorPart G' 0 = ⊤ := by
    rw [eq_top_iff, ← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have h := tprod_mem_tensorPart G' (d := fun _ => 0) (x := x) fun j => by
      rw [hG' j]
      exact Submodule.mem_top
    rwa [Finset.sum_const_zero] at h
  have hbot : ∀ t ∈ tensorPart G 1, t = 0 := by
    intro t ht
    refine Submodule.span_induction ?_ rfl (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht
    · rintro _ ⟨d, x, hx, hd, rfl⟩
      have hex : ∃ i, d i = 1 := by
        by_contra hne
        have h0 : ∀ i, d i = 0 := fun i =>
          (zmodTwo_eq_zero_or_one (d i)).resolve_right fun h1 => hne ⟨i, h1⟩
        rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_const_zero] at hd
        exact absurd hd (by decide)
      obtain ⟨i, hi⟩ := hex
      have hxi := hx i
      rw [hi, hG i] at hxi
      exact (PiTensorProduct.tprod ℂ).map_coord_zero i ((Submodule.mem_bot ℂ).1 hxi)
    · rw [ha, hb, add_zero]
    · rw [ha, smul_zero]
  intro e t ht
  rw [add_zero]
  rcases zmodTwo_eq_zero_or_one e with rfl | rfl
  · rw [htop]
    exact Submodule.mem_top
  · rw [hbot t ht, map_zero]
    exact Submodule.zero_mem _

/-- A theory without odd states has no odd metric. -/
theorem not_hasOddMetric_of_even (T : OpenClosedTopologicalFieldTheory.{0} L)
    (h1 : ∀ s, (T.grading s).part 1 = ⊥) (h0 : ∀ s, (T.grading s).part 0 = ⊤) :
    ¬ ComplementaryLemmas.OpenClosedTFT.HasOddMetric T.grading T.Φ := fun ⟨a, b, S, _, _, h, hn⟩ =>
  hn (hasDegree_zero_of_even (fun i => T.grading (a i)) (fun j => T.grading (b j))
    (fun i => h1 (a i)) (fun j => h0 (b j)) (T.Φ S h))

/-- The product of the entries: `x₁ ⊗ ⋯ ⊗ x_m ↦ (x₁ ⋯ x_m) • 1 ⊗ ⋯ ⊗ 1`. -/
def scalarProduct (m n : ℕ) : (⨂[ℂ] _ : Fin m, ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ :=
  (LinearMap.toSpanSingleton ℂ _ (⨂ₜ[ℂ] _ : Fin n, (1 : ℂ))) ∘ₗ
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ)

/-- The product of the entries on a tensor of numbers. -/
theorem scalarProduct_tprod (m n : ℕ) (x : Fin m → ℂ) :
    scalarProduct m n (⨂ₜ[ℂ] i, x i) = (∏ i, x i) • ⨂ₜ[ℂ] _ : Fin n, (1 : ℂ) := by
  simp [scalarProduct]

/-- The products of the entries compose. -/
theorem scalarProduct_comp (m n p : ℕ) :
    scalarProduct m p = scalarProduct n p ∘ₗ scalarProduct m n := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m p (⨂ₜ[ℂ] i, x i) = scalarProduct n p (scalarProduct m n (⨂ₜ[ℂ] i, x i))
  rw [scalarProduct_tprod, scalarProduct_tprod, map_smul, scalarProduct_tprod]
  simp

/-- With as many outputs as inputs the product of the entries is the identity. -/
theorem scalarProduct_self (m : ℕ) : scalarProduct m m = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m m (⨂ₜ[ℂ] i, x i) = ⨂ₜ[ℂ] i, x i
  rw [scalarProduct_tprod, ← MultilinearMap.map_smul_univ]
  simp

/-- The Koszul sign of a permutation of even vectors is `1`. -/
theorem koszulSign_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OpenClosedTFT.koszulSign σ (fun _ => 0) = 1 := by
  unfold OpenClosedTFT.koszulSign
  exact Finset.prod_eq_one fun p _ => by simp

/-- The product of the entries does not see a permutation of even inputs. -/
theorem scalarProduct_comp_gradedReindex (m n : ℕ) (σ : Equiv.Perm (Fin m)) :
    scalarProduct m n ∘ₗ gradedReindex (fun _ : Fin m => evenGrading ℂ) σ =
      scalarProduct m n := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m n (gradedReindex (fun _ : Fin m => evenGrading ℂ) σ (⨂ₜ[ℂ] i, x i)) =
    scalarProduct m n (⨂ₜ[ℂ] i, x i)
  rw [gradedReindex_tprod (fun _ : Fin m => evenGrading ℂ) σ (d := fun _ => 0)
    (fun i => Submodule.mem_top), koszulSign_zero, one_smul, scalarProduct_tprod,
    scalarProduct_tprod, Equiv.prod_comp σ x]

/-- The tensor `1 ⊗ ⋯ ⊗ 1` of even vectors is fixed by every permutation of its factors. -/
theorem gradedReindex_comp_scalarProduct (m n : ℕ) (τ : Equiv.Perm (Fin n)) :
    scalarProduct m n =
      gradedReindex (fun _ : Fin n => evenGrading ℂ) τ ∘ₗ scalarProduct m n := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m n (⨂ₜ[ℂ] i, x i) =
    gradedReindex (fun _ : Fin n => evenGrading ℂ) τ (scalarProduct m n (⨂ₜ[ℂ] i, x i))
  rw [scalarProduct_tprod, map_smul, gradedReindex_tprod (fun _ : Fin n => evenGrading ℂ) τ
    (d := fun _ => 0) (fun i => Submodule.mem_top), koszulSign_zero, one_smul]

open ComplementaryLemmas.OpenClosedTFT in
/-- The product of the entries of two lists, one after the other, is the product of the two
products. -/
theorem scalarProduct_comp_joinTensors {m₁ n₁ m₂ n₂ : ℕ} (a₁ : Fin m₁ → Option (L × L))
    (b₁ : Fin n₁ → Option (L × L)) (a₂ : Fin m₂ → Option (L × L)) (b₂ : Fin n₂ → Option (L × L)) :
    scalarProduct (m₁ + m₂) (n₁ + n₂) ∘ₗ joinTensors (fun _ => ℂ) a₁ a₂ =
      joinTensors (fun _ => ℂ) b₁ b₂ ∘ₗ TensorProduct.map
        (scalarProduct m₁ n₁ ∘ₗ signOperator (fun _ : Fin m₁ => evenGrading ℂ) 0)
        (scalarProduct m₂ n₂) := by
  rw [signOperator_zero, LinearMap.comp_id]
  refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun x =>
    PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)))
  change scalarProduct (m₁ + m₂) (n₁ + n₂) (joinTensors (fun _ => ℂ) a₁ a₂
    ((⨂ₜ[ℂ] i, x i) ⊗ₜ[ℂ] (⨂ₜ[ℂ] j, y j))) = joinTensors (fun _ => ℂ) b₁ b₂
      (scalarProduct m₁ n₁ (⨂ₜ[ℂ] i, x i) ⊗ₜ[ℂ] scalarProduct m₂ n₂ (⨂ₜ[ℂ] j, y j))
  have h : ∀ {m n : ℕ} (a : Fin m → Option (L × L)) (b : Fin n → Option (L × L)) (x : Fin m → ℂ)
      (y : Fin n → ℂ), joinTensors (fun _ => ℂ) a b ((⨂ₜ[ℂ] i, x i) ⊗ₜ[ℂ] (⨂ₜ[ℂ] j, y j)) =
        ⨂ₜ[ℂ] i, Sum.elim x y (finSumFinEquiv.symm i) := fun a b x y =>
    joinTensors_tmul (H := fun _ : Option (L × L) => ℂ) (a := a) (b := b) x y
  have h1 : ∀ s : Fin n₁ ⊕ Fin n₂, Sum.elim (fun _ => (1 : ℂ)) (fun _ => 1) s = 1 := by simp
  rw [h, scalarProduct_tprod, scalarProduct_tprod, scalarProduct_tprod,
    TensorProduct.smul_tmul_smul, map_smul, h, Equiv.prod_comp finSumFinEquiv.symm (Sum.elim x y),
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, h1]

/-- The scalar theory: every state space is the line `ℂ`, all of whose vectors are even, and
the product of every surface multiplies its entries. -/
def scalarTheory (L : Type) : OpenClosedTopologicalFieldTheory.{0} L where
  H _ := ℂ
  grading _ := evenGrading ℂ
  Φ {m n _ _} _ {_ _} _ := scalarProduct m n
  Φ_congr _ _ _ := rfl
  union {_ _ _ _ a₁ b₁ a₂ b₂ _ _ _ _ _ _ _ _ _} _ _ _ _ :=
    ⟨0, hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _,
      .inl (scalarProduct_comp_joinTensors a₁ b₁ a₂ b₂)⟩
  degree_one _ _ _ := hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _
  degree_metric _ := ⟨0, hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _⟩
  sewing _ _ _ _ := .inl (scalarProduct_comp _ _ _)
  perm_in σ _ _ _ := .inl (scalarProduct_comp_gradedReindex _ _ σ)
  perm_out τ _ _ _ := .inl (gradedReindex_comp_scalarProduct _ _ τ)
  normalization _ _ := scalarProduct_self _

/-- The products of the scalar theory multiply the entries, whatever the surface. -/
theorem scalarTheory_Φ_tprod {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S a b inc out) (x : Fin m → ℂ) :
    (scalarTheory L).Φ S h (⨂ₜ[ℂ] i, x i) = (∏ i, x i) • ⨂ₜ[ℂ] _ : Fin n, (1 : ℂ) :=
  scalarProduct_tprod m n x

/-- The number which the scalar theory gives to a surface without outgoing string boundaries
is the product of the entries. -/
theorem scalarTheory_amplitude {m : ℕ} {a : Fin m → Option (L × L)} {b : Fin 0 → Option (L × L)}
    (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin 0 → Fin S.n}
    (h : IsEnumeration S a b inc out) (x : Fin m → ℂ) :
    PiTensorProduct.isEmptyEquiv (Fin 0) ((scalarTheory L).Φ S h (⨂ₜ[ℂ] i, x i)) = ∏ i, x i := by
  rw [scalarTheory_Φ_tprod S h x]
  refine ((PiTensorProduct.isEmptyEquiv (Fin 0)).map_smul _ _).trans ?_
  have h1 : PiTensorProduct.isEmptyEquiv (Fin 0) (⨂ₜ[ℂ] _ : Fin 0, (1 : ℂ)) = 1 :=
    PiTensorProduct.isEmptyEquiv_apply_tprod _ _
  exact (congrArg (fun c => (∏ i, x i) • c) h1).trans (mul_one _)

/-- The state which the scalar theory gives to a surface with one outgoing string boundary is
the product of the entries. -/
theorem scalarTheory_state {m : ℕ} {a : Fin m → Option (L × L)} {b : Fin 1 → Option (L × L)}
    (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin 1 → Fin S.n}
    (h : IsEnumeration S a b inc out) (x : Fin m → ℂ) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) ((scalarTheory L).Φ S h (⨂ₜ[ℂ] i, x i)) =
      ∏ i, x i := by
  rw [scalarTheory_Φ_tprod S h x]
  refine ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).map_smul _ _).trans ?_
  have h1 : PiTensorProduct.subsingletonEquiv (0 : Fin 1) (⨂ₜ[ℂ] _ : Fin 1, (1 : ℂ)) = 1 :=
    PiTensorProduct.subsingletonEquiv_apply_tprod _ _
  exact (congrArg (fun c : ℂ => (∏ i, x i) • c) h1).trans (mul_one (∏ i, x i))

end Scalar

end OpenClosedTopologicalFieldTheory

end
