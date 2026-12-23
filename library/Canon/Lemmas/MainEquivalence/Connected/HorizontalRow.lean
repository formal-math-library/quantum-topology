import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.MainEquivalence.Borel.ConeSpecialization

/-!
# Horizontal lines in associated bundles

A row of functions spans a line that is stable under a derivation when the derivatives of its
ratios vanish.  A reduction of a torsor with connection to a subgroup that keeps a line of a
representation gives such a row, with values in the cone of the orbit of the line.

## Main definitions and results

* `MainEquivalence.IsHorizontalLine`: the rows.
* `MainEquivalence.exists_isHorizontalLine_of_homAlong`: the row of a reduction.
-/

noncomputable section

open HopfAlgebra LanglandsSpectral MvPolynomial TensorProduct WithConv

universe u

/-- Equivariant maps of the functions on a torsor keep its rows. -/
theorem HopfAlgebra.AffineTorsor.comp_mem_rows_of_isEquivariant {k H B : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] {T : AffineTorsor k H B} {n : ℕ}
    {c : Fin n → Fin n → H} {δ : T.A →ₗ[k] T.A} (hδ : T.coaction.IsEquivariant T.coaction δ)
    {u : Fin n → T.A} (hu : u ∈ T.rows c) : (fun j ↦ δ (u j)) ∈ T.rows c := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  rw [← hδ.apply, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hu j, map_sum]
  rfl

namespace MainEquivalence

section

variable {k A σ X Y : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing X] [Algebra k X]
  [CommRing Y] [Algebra k Y]

variable (k) in
/-- The row `u` satisfies the homogeneous equations of `a`, and `δ` keeps its line. -/
structure IsHorizontalLine (a : σ → A) (δ : X → X) (u : σ → X) : Prop where
  isConeSpecialization : IsConeSpecialization k a u
  mul_apply_comm : ∀ i j, u i * δ (u j) = u j * δ (u i)

namespace IsHorizontalLine

variable {a : σ → A} {δ : X → X} {δ' : Y → Y} {u : σ → X} {φ : X →ₐ[k] Y} {e : Y}

/-- Maps that commute with the derivations up to a factor keep horizontal lines. -/
theorem comp (hu : IsHorizontalLine k a δ u) (h : ∀ x, δ' (φ x) = e * φ (δ x)) :
    IsHorizontalLine k a δ' fun i ↦ φ (u i) := by
  refine ⟨hu.1.trans (isConeSpecialization_comp _ _), fun i j ↦ ?_⟩
  have := congrArg φ (hu.2 i j)
  simp only [map_mul] at this
  rw [h, h]
  linear_combination e * this

/-- Injective maps that commute with the derivations up to a regular factor reflect horizontal
lines. -/
theorem of_comp (hu : IsHorizontalLine k a δ' fun i ↦ φ (u i)) (hφ : Function.Injective φ)
    (he : IsLeftRegular e) (h : ∀ x, δ' (φ x) = e * φ (δ x)) : IsHorizontalLine k a δ u := by
  refine ⟨fun d F hF ha ↦ hφ ?_, fun i j ↦ hφ (he ?_)⟩
  · rw [map_zero, comp_aeval_apply, hu.1 d F hF ha]
  · have := hu.2 i j
    rw [h, h] at this
    simp only [map_mul]
    linear_combination this

/-- Multiples of horizontal lines are horizontal. -/
theorem mul {δ : Derivation k X X} (hu : IsHorizontalLine k a δ u) (t : X) :
    IsHorizontalLine k a δ fun i ↦ t * u i := by
  refine ⟨hu.1.trans (isConeSpecialization_mul t u), fun i j ↦ ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination t ^ 2 * hu.2 i j

end IsHorizontalLine

end

variable {k H H' B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing B] [Algebra k B] {T : AffineTorsor k H B} {Q : AffineTorsor k H' B}
  {π : H →ₐc[k] H'} {n : ℕ} {c : Fin n → Fin n → H}

/-- An invariant line of a subgroup gives a row of functions on each of its torsors. -/
theorem exists_smul_mem_rows [Nontrivial B] {c : Fin n → Fin n → H'}
    (hc : FDComod.IsComatrix (k := k) c) {a : Fin n → k} (ha : a ≠ 0) {χ : H'}
    (h : ∀ j, ∑ i, a i • c i j = a j • χ) :
    ∃ q : Q.A, q ≠ 0 ∧ (fun j ↦ a j • q) ∈ Q.rows c := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ha
  have hχ : χ = (a l)⁻¹ • ∑ i, a i • c i l := by rw [h, inv_smul_smul₀ hl]
  have hd : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦ χ := by
    refine ⟨fun _ _ ↦ ?_, fun i j ↦ ?_⟩
    · rw [Fin.sum_univ_one]
      conv_lhs => rw [hχ]
      simp only [map_smul, map_sum, hc.1, Finset.smul_sum (r := a _)]
      rw [Finset.sum_comm]
      simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, h]
      simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, h]
      rw [← TensorProduct.tmul_smul, inv_smul_smul₀ hl]
    · rw [if_pos (Subsingleton.elim i j), hχ]
      simp only [map_smul, map_sum, hc.2]
      simp [inv_mul_cancel₀ hl]
  have := Q.isTorsor.faithfullyFlat
  have : Nontrivial Q.A := (FaithfulSMul.algebraMap_injective B Q.A).nontrivial
  obtain ⟨q, hq0, hq⟩ : ∃ q : Fin 1 → Q.A, q 0 ≠ 0 ∧ q ∈ Q.rows fun _ _ ↦ χ := by
    by_contra! h0
    obtain ⟨z, hz⟩ := (Q.isTorsor.bijective_rowsMap hd).2 1
    suffices Q.isTorsor.rowsMap _ z = 0 from
      one_ne_zero (α := Q.A) (congrFun (hz.symm.trans this) 0)
    clear hz
    induction z with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul x e =>
      rw [Q.isTorsor.rowsMap_tmul, show (e : Fin 1 → Q.A) = 0 from funext fun i ↦
        Subsingleton.elim 0 i ▸ not_not.1 fun h1 ↦ h0 _ h1 e.2, smul_zero]
  refine ⟨q 0, hq0, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_⟩
  rw [map_smul, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hq 0, Fin.sum_univ_one,
    ← TensorProduct.tmul_smul, ← h, TensorProduct.tmul_sum]
  simp only [TensorProduct.smul_tmul]

/-- The values of rows at a point of a torsor when they are known at another one. -/
theorem exists_apply_eq_mul {X : Type u} [CommRing X] [Algebra k X] {x y : T.A →ₐ[k] X}
    (hxy : ∀ b, x (algebraMap B T.A b) = y (algebraMap B T.A b)) (o : Fin n) (g : H →ₐ[k] k)
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ z : H →ₐ[k] X, ∀ v ∈ T.rows c, ∀ s, (∀ i, x (v i) = g (c o i) • s) →
      ∀ j, y (v j) = s * z (c o j) := by
  obtain ⟨h, hh, -⟩ := T.isTorsor.existsUnique_act_eq x y hxy
  refine ⟨(toConv ((Algebra.ofId k X).comp g) * h).ofConv, fun v hv s hs j ↦ ?_⟩
  rw [← hh, RightComodule.IsAlgebraCoaction.act_apply,
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv j, map_sum]
  simp [AlgHom.convMul_apply, hc.1, hs, Finset.mul_sum, Algebra.smul_def, Algebra.ofId_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The horizontal line of a reduction.**  A reduction of a torsor with connection to a subgroup
that keeps the line of a point in the orbit of the row `o` gives a row of functions whose line is
horizontal and lies in the cone of the row. -/
theorem exists_isHorizontalLine_of_homAlong [Nontrivial B] (hc : FDComod.IsComatrix (k := k) c)
    (w : HomAlong π (AlgHom.id k B) T Q) {δ : T.A →ₗ[k] T.A} {δ' : Q.A → Q.A}
    (hδ : T.coaction.IsEquivariant T.coaction δ) (hδ' : ∀ (a : k) x, δ' (a • x) = a • δ' x)
    (hw : ∀ a, w.toAlgHom (δ a) = δ' (w.toAlgHom a)) {o : Fin n} {g : H →ₐ[k] k} {χ : H'}
    (h : ∀ j, ∑ i, g (c o i) • π (c i j) = g (c o j) • χ) :
    ∃ u ∈ T.rows c, u ≠ 0 ∧ IsHorizontalLine k (c o) δ u := by
  have hg : (fun j ↦ g (c o j)) ≠ 0 := fun h0 ↦ by
    have := congrArg g (hc.sum_mul_antipode o o)
    simp [map_sum, congrFun h0 _] at this
  obtain ⟨q, hq0, hq⟩ := exists_smul_mem_rows (Q := Q) (isComatrix_comp π hc) hg h
  obtain ⟨⟨u, hu⟩, hwu⟩ := (w.bijective_mapRows hc).2 ⟨_, hq⟩
  have hwu (j) : w.toAlgHom (u j) = g (c o j) • q := congrFun (congrArg Subtype.val hwu) j
  have := Q.isTorsor.faithfullyFlat
  have := T.isTorsor.faithfullyFlat
  let x : T.A →ₐ[k] Q.A ⊗[B] T.A :=
    ((Algebra.TensorProduct.includeLeft (S := B)).restrictScalars k).comp w.toAlgHom
  let y : T.A →ₐ[k] Q.A ⊗[B] T.A :=
    (Algebra.TensorProduct.includeRight (R := B) (A := Q.A)).restrictScalars k
  have hy : Function.Injective y :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective B Q.A)
  obtain ⟨z, hz⟩ := exists_apply_eq_mul (x := x) (y := y) (fun b ↦
    ((congrArg (Algebra.TensorProduct.includeLeft (S := B) (B := T.A)) (w.map_algebraMap b)).trans
      (AlgHom.commutes _ b)).trans (Algebra.TensorProduct.includeRight.commutes b).symm) o g hc
  have h1 := hz u hu (q ⊗ₜ 1) fun i ↦ congrArg (· ⊗ₜ[B] (1 : T.A)) (hwu i)
  have h2 := hz _ (T.comp_mem_rows_of_isEquivariant hδ hu) (δ' q ⊗ₜ 1) fun i ↦
    congrArg (· ⊗ₜ[B] (1 : T.A)) ((hw _).trans ((congrArg δ' (hwu i)).trans (hδ' _ _)))
  refine ⟨u, hu, ?_, ⟨fun d F hF ha ↦ hy ?_, fun i j ↦ hy ?_⟩⟩
  · rintro rfl
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hg
    have := hwu l
    rw [Pi.zero_apply, map_zero, eq_comm, smul_eq_zero_iff_right hl] at this
    exact hq0 this
  · rw [map_zero, comp_aeval_apply]
    simp only [h1]
    exact (isConeSpecialization_comp _ z).trans (isConeSpecialization_mul _ _) d F hF ha
  · rw [map_mul, map_mul, h1, h1, h2, h2]
    ring

end MainEquivalence
