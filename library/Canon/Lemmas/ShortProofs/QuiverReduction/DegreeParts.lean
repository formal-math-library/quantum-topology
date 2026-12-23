/-
The grading of D_q(Mat(Q, d))° by the scalars at the vertices and the moment ideal.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.Grading

/-!
# The grading by the scalars at the vertices

Every element of `D_q(Mat(Q, d))°` is the sum of its components, the entries of the quantum moment
map have degree zero, so the moment ideal holds the components of its elements.

* `ShortProofs.QuiverReduction.coeff_mem_degreePart`, `sum_coeff`: the components.
* `ShortProofs.QuiverReduction.momentMap_mem`: the moment map has degree zero.
* `ShortProofs.QuiverReduction.coeff_mem_momentIdeal`: the moment ideal is homogeneous.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius

namespace ShortProofs.QuiverReduction

variable {k : Type*} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
    AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)}

/-- The components lie in their parts and add up to the element. -/
theorem coeff_mem_degreePart_and_sum (hΦ : IsGrading Φ)
    (z : DetLocalizedQuantumQuiverAlgebra q Q d) :
    (∀ δ, (Φ z).coeff δ ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ) ∧
      (Φ z).coeff.sum (fun _ a => a) = z := by
  classical
  have hz : z ∈ ⨆ δ, DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ := by
    rw [iSup_degreePart]
    exact Submodule.mem_top
  induction hz using Submodule.iSup_induction' with
  | mem γ a ha =>
    rw [hΦ γ a ha, AddMonoidAlgebra.coeff_single]
    refine ⟨fun δ => ?_, Finsupp.sum_single_index rfl⟩
    by_cases h : γ = δ
    · subst h; rwa [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; exact Submodule.zero_mem _
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, AddMonoidAlgebra.coeff_add]
    refine ⟨fun δ => Submodule.add_mem _ (ha.1 δ) (hb.1 δ), ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ha.2, hb.2]

/-- The component of degree `δ` has degree `δ`. -/
theorem coeff_mem_degreePart (hΦ : IsGrading Φ) (z : DetLocalizedQuantumQuiverAlgebra q Q d)
    (δ : Q.I₀ → ℤ) :
    (Φ z).coeff δ ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ :=
  (coeff_mem_degreePart_and_sum hΦ z).1 δ

/-- An element is the sum of its components. -/
theorem sum_coeff (hΦ : IsGrading Φ) (z : DetLocalizedQuantumQuiverAlgebra q Q d) :
    (Φ z).coeff.sum (fun _ a => a) = z :=
  (coeff_mem_degreePart_and_sum hΦ z).2

/-- The generators of an arrow have its degree. -/
theorem grading_gen (hΦ : IsGrading Φ) (x : Q.I₁ ⊕ Q.I₁) (i) (j) :
    Φ (DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j) =
      AddMonoidAlgebra.single (Pi.single (Q.doubledSource x) 1 - Pi.single (Q.doubledTarget x) 1)
        (DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j) :=
  hΦ _ _ (gen_mem_degreePart x i j)

/-- A generator whose ends agree has degree zero. -/
theorem grading_gen_loop (hΦ : IsGrading Φ) (x : Q.I₁ ⊕ Q.I₁)
    (h : Q.doubledSource x = Q.doubledTarget x) (i) (j) :
    Φ (DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j) =
      AddMonoidAlgebra.single 0 (DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j) := by
  rw [grading_gen hΦ, h, sub_self]

/-- The elements of degree zero. -/
def degreeZero (Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
    AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)) :
    Subalgebra k (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  AlgHom.equalizer Φ AddMonoidAlgebra.singleZeroAlgHom

/-- A product of a generator and its opposite has degree zero. -/
theorem gen_mul_gen_mem (hΦ : IsGrading Φ) {x y : Q.I₁ ⊕ Q.I₁}
    (h : Q.doubledTarget x = Q.doubledSource y) (h' : Q.doubledSource x = Q.doubledTarget y)
    (i j i' j') :
    DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j *
      DetLocalizedQuantumQuiverAlgebra.gen q Q d y i' j' ∈ degreeZero Φ := by
  change Φ _ = AddMonoidAlgebra.single 0 _
  rw [map_mul, grading_gen hΦ, grading_gen hΦ, AddMonoidAlgebra.single_mul_single, h, h']
  simp

/-- The factors of the moment map have degree zero. -/
theorem factor_mem (hΦ : IsGrading Φ) (c : k) (e : Q.I₁) :
    (∀ i j, sourceFactor c (DetLocalizedQuantumQuiverAlgebra.gen q Q d) e i j ∈ degreeZero Φ) ∧
      ∀ i j, targetFactor c (DetLocalizedQuantumQuiverAlgebra.gen q Q d) e i j ∈ degreeZero Φ := by
  have hone : ∀ {N : ℕ} (i j : Fin N),
      (1 : Matrix (Fin N) (Fin N) (DetLocalizedQuantumQuiverAlgebra q Q d)) i j ∈ degreeZero Φ := by
    intro N i j
    rw [Matrix.one_apply]
    split_ifs <;> simp
  unfold sourceFactor targetFactor
  split_ifs with h
  · exact ⟨fun i j => grading_gen_loop hΦ (.inl e) h _ _,
      fun i j => grading_gen_loop hΦ (.inr e) h.symm _ _⟩
  · constructor <;> intro i j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply] <;>
      refine add_mem (hone i j) (Subalgebra.smul_mem _ ?_ c) <;>
      erw [Matrix.mul_apply] <;>
      exact sum_mem fun l _ => gen_mul_gen_mem hΦ (by rfl) (by rfl) _ _ _ _

variable [Fintype Q.I₁]

/-- The moment map has degree zero. -/
theorem momentMap_mem (hΦ : IsGrading Φ) (v : Q.I₀) (i j : Fin (d v)) :
    DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v i j ∈ degreeZero Φ := by
  have hG := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  let ι : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
      AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ) :=
    AddMonoidAlgebra.singleZeroAlgHom
  have hinv : ∀ {N : ℕ} (M M' : Matrix (Fin N) (Fin N) (DetLocalizedQuantumQuiverAlgebra q Q d)),
      (∀ i j, M i j ∈ degreeZero Φ) → M * M' = 1 → M' * M = 1 →
        Φ.mapMatrix M' = ι.mapMatrix M' := by
    intro N M M' hM h1 h2
    have e : Φ.mapMatrix M = ι.mapMatrix M := Matrix.ext fun i j => hM i j
    refine left_inv_eq_right_inv (a := Φ.mapMatrix M) ?_ ?_
    · rw [← map_mul, h2, map_one]
    · rw [e, ← map_mul, h1, map_one]
  have key : Φ.mapMatrix (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v) =
      ι.mapMatrix (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v) := by
    rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, map_list_prod, map_list_prod,
      List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
    have ha : ∀ (f : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
          AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)) {x : Q.I₀}
        (h : x = v) (M : Matrix (Fin (d x)) (Fin (d x)) (DetLocalizedQuantumQuiverAlgebra q Q d)),
        f.mapMatrix (atVertexMatrix h M) = atVertexMatrix h (f.mapMatrix M) := fun f _ h M =>
      (Matrix.submatrix_map _ _ _ _).symm
    have hfac := factor_mem hΦ ((q : k) - ↑q⁻¹) e
    have hs := hinv _ _ hfac.1 (hG.source_mul e) (hG.mul_source e)
    have ht := hinv _ _ hfac.2 (hG.target_mul e) (hG.mul_target e)
    have hs' : Φ.mapMatrix _ = ι.mapMatrix _ := Matrix.ext fun i j => hfac.1 i j
    have ht' : Φ.mapMatrix _ = ι.mapMatrix _ := Matrix.ext fun i j => hfac.2 i j
    simp only [Function.comp_apply]
    unfold arrowMoment
    split_ifs <;> simp only [map_mul, map_one, ha, hs, ht, hs', ht']
  exact congrFun (congrFun key i) j

/-- The moment ideal contains the components of its elements. -/
theorem coeff_mem_momentIdeal (hΦ : IsGrading Φ) (ξ : Q.I₀ → k)
    {z : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hz : z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ) (δ : Q.I₀ → ℤ) :
    (Φ z).coeff δ ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ := by
  classical
  induction hz using Submodule.span_induction generalizing δ with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, AddMonoidAlgebra.coeff_add]
    exact Submodule.add_mem _ (ha δ) (hb δ)
  | smul b a _ ha =>
    rw [smul_eq_mul, map_mul]
    induction Φ b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [add_mul, AddMonoidAlgebra.coeff_add]
      exact Submodule.add_mem _ hf hg
    | single γ r =>
      rw [AddMonoidAlgebra.coeff_single_mul_apply]
      exact Submodule.smul_mem _ r (ha _)
  | mem a ha =>
    have h0 : Φ a = AddMonoidAlgebra.single 0 a := by
      obtain ⟨v, i, j, rfl⟩ := ha
      refine (show _ ∈ degreeZero Φ from ?_)
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
      refine sub_mem (momentMap_mem hΦ v i j) (Subalgebra.smul_mem _ ?_ _)
      split_ifs <;> simp
    rw [h0, AddMonoidAlgebra.coeff_single]
    by_cases h : δ = 0
    · subst h
      rw [Finsupp.single_eq_same]
      exact Submodule.subset_span ha
    · rw [Finsupp.single_eq_of_ne h]
      exact Submodule.zero_mem _

end ShortProofs.QuiverReduction
