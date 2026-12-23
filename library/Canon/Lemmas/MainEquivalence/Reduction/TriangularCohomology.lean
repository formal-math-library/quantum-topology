import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction

/-!
# The first cohomology of a triangular bundle

Let the torsors of a group `P` over the two charts of a curve have reductions to a subgroup `M`, and
let a representation of `P` have a triangular matrix with the diagonal blocks of a representation
that agrees with it on `M`. If the bundle of the diagonal blocks has no first cohomology, then the
bundle of the representation has none.

## Main definitions

* `LanglandsSpectral.IsTriangular`: triangular matrices of representations.

## Main results

* `LanglandsSpectral.IsTriangular.surjective_cech`
-/

noncomputable section

universe u

open HopfAlgebra ClassicalLanglands.BunG RightComodule.IsAlgebraCoaction
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k K L : Type u} [Field k] [CommRing K] [HopfAlgebra k K] [CommRing L] [HopfAlgebra k L]
  {i : K →ₐc[k] L} {m : ℕ} {deg : Fin m → ℕ} {d e : Fin m → Fin m → K}

/-- The matrix `d` is triangular with the diagonal blocks `e`, which have the same restriction to a
subgroup. -/
structure IsTriangular (i : K →ₐc[k] L) (deg : Fin m → ℕ) (d e : Fin m → Fin m → K) : Prop where
  isComatrix : FDComod.IsComatrix (k := k) d
  isComatrix_diagonal : FDComod.IsComatrix (k := k) e
  eq_zero_of_lt {a b : Fin m} (h : deg b < deg a) : d a b = 0
  eq_of_eq {a b : Fin m} (h : deg a = deg b) : d a b = e a b
  eq_zero_of_ne {a b : Fin m} (h : deg a ≠ deg b) : e a b = 0
  map_eq (a b : Fin m) : i (d a b) = i (e a b)

variable (h : IsTriangular i deg d e)
include h

/-- The part of a section of the diagonal blocks in one degree is a section. -/
theorem IsTriangular.part_mem_rows {B : Type u} [CommRing B] [Algebra k B]
    (E : AffineTorsor k K B) {v : Fin m → E.A} (hv : v ∈ E.rows e) (n : ℕ) :
    (fun j ↦ if deg j = n then v j else 0) ∈ E.rows e := by
  rw [AffineTorsor.rows, mem_equivariantRows] at hv ⊢
  intro j
  by_cases hj : deg j = n
  · rw [if_pos hj, hv]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rfl
    · rw [h.eq_zero_of_ne fun h' ↦ ha (h'.trans hj), TensorProduct.tmul_zero,
        TensorProduct.tmul_zero]
  · rw [if_neg hj, map_zero]
    refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
    split_ifs with ha
    · rw [h.eq_zero_of_ne fun h' ↦ hj (h'.symm.trans ha), TensorProduct.tmul_zero]
    · rw [TensorProduct.zero_tmul]

/-- Sections of the diagonal blocks over an affine scheme lift to sections of the bundle. -/
theorem IsTriangular.exists_mem_rows {B : Type u} [CommRing B] [Algebra k B]
    {E : AffineTorsor k K B} {W : AffineTorsor k L B} (σ : HomAlong i (AlgHom.id k B) E W)
    {u : Fin m → E.A} (hu : u ∈ E.rows e) {n : ℕ} (hn : ∀ j, deg j ≠ n → u j = 0) :
    ∃ v ∈ E.rows d, ∀ j, deg j ≤ n → v j = u j := by
  have hσu : σ.toAlgHom ∘ u ∈ W.rows fun a b ↦ i (d a b) := by
    simpa only [h.map_eq] using σ.comp_mem_rows hu
  obtain ⟨v, hv⟩ := (σ.bijective_mapRows h.isComatrix).2 ⟨_, hσu⟩
  have hv' (j : Fin m) : σ.toAlgHom ((v : Fin m → E.A) j) = σ.toAlgHom (u j) :=
    congrFun (congrArg Subtype.val hv) j
  refine ⟨v, v.2, fun j hj ↦ σ.injective_shearHom ?_⟩
  rw [σ.shearHom_apply, σ.shearHom_apply, (mem_equivariantRows _ _).1 v.2,
    (mem_equivariantRows _ _).1 hu, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, hv']
  by_cases ha : deg a = n
  · rcases hj.lt_or_eq with hj | hj
    · rw [h.eq_zero_of_lt (hj.trans_eq ha.symm), h.eq_zero_of_ne (by omega)]
    · rw [h.eq_of_eq (ha.trans hj.symm)]
  · rw [hn a ha, map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]

/-- **The first cohomology of a triangular bundle** vanishes if that of the diagonal blocks does. -/
theorem IsTriangular.surjective_cech {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
    {E : TwoChartTorsor K C R} {W₀ : AffineTorsor k L (R ⊗[k] C.A₀)}
    {W₁ : AffineTorsor k L (R ⊗[k] C.A₁)} (σ₀ : HomAlong i (AlgHom.id k _) E.P₀ W₀)
    (σ₁ : HomAlong i (AlgHom.id k _) E.P₁ W₁) {r : ℤ} (hs : Function.Surjective (E.cech e r)) :
    Function.Surjective (E.cech d r) := by
  have hc {c : Fin m → Fin m → K} (x : E.P₀.rows c × E.P₁.rows c) (j : Fin m) :
      (E.cech c r x : Fin m → E.P.A) j = E.ι₀.toAlgHom ((x.1 : Fin m → E.P₀.A) j) -
        (↑(C.coord R ^ r) : R ⊗[k] C.A) • E.ι₁.toAlgHom ((x.2 : Fin m → E.P₁.A) j) :=
    rfl
  suffices key : ∀ t n, (∀ a, deg a < n + t) → ∀ w : E.P.rows d,
      (∀ j, deg j < n → (w : Fin m → E.P.A) j = 0) → ∃ x, E.cech d r x = w from
    fun w ↦ key (Finset.univ.sup deg + 1) 0
      (fun a ↦ by have := Finset.le_sup (f := deg) (Finset.mem_univ a); omega) w fun j hj ↦ by omega
  intro t
  induction t with
  | zero => exact fun n hn w hw ↦ ⟨0, Subtype.ext (funext fun j ↦ by
      rw [map_zero]
      exact (hw j (by simpa using hn j)).symm)⟩
  | succ t ih =>
  intro n hn w hw
  let w' : E.P.rows e := ⟨fun j ↦ if deg j = n then (w : Fin m → E.P.A) j else 0, by
    refine (mem_equivariantRows _ _).2 fun j ↦ ?_
    by_cases hj : deg j = n
    · rw [if_pos hj, (mem_equivariantRows _ _).1 w.2]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with ha
      · rw [h.eq_of_eq (ha.trans hj.symm)]
      · rcases Ne.lt_or_gt ha with ha | ha
        · rw [hw a ha, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
        · rw [h.eq_zero_of_lt (hj.trans_lt ha), TensorProduct.tmul_zero, TensorProduct.zero_tmul]
    · rw [if_neg hj, map_zero]
      refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      split_ifs with ha
      · rw [h.eq_zero_of_ne fun h' ↦ hj (h'.symm.trans ha), TensorProduct.tmul_zero]
      · rw [TensorProduct.zero_tmul]⟩
  obtain ⟨u, hu⟩ := hs w'
  obtain ⟨v₀, hv₀, h₀⟩ := h.exists_mem_rows σ₀ (h.part_mem_rows _ u.1.2 n) (n := n)
    fun j hj ↦ if_neg hj
  obtain ⟨v₁, hv₁, h₁⟩ := h.exists_mem_rows σ₁ (h.part_mem_rows _ u.2.2 n) (n := n)
    fun j hj ↦ if_neg hj
  obtain ⟨x, hx⟩ := ih (n + 1) (fun a ↦ by have := hn a; omega)
    (w - E.cech d r (⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩)) fun j hj ↦ by
      have hu' := (hc u j).symm.trans (congrFun (congrArg Subtype.val hu) j)
      show (w : Fin m → E.P.A) j - (E.cech d r _ : Fin m → E.P.A) j = 0
      rw [hc]
      show (w : Fin m → E.P.A) j - (E.ι₀.toAlgHom (v₀ j) - _ • E.ι₁.toAlgHom (v₁ j)) = 0
      rw [h₀ j (by omega), h₁ j (by omega)]
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | hj
      · rw [hw j hj, if_neg hj.ne, if_neg hj.ne, map_zero, map_zero, smul_zero, sub_self, sub_self]
      · rw [if_pos hj, if_pos hj, hu', sub_eq_zero]
        exact (if_pos hj).symm
  exact ⟨x + (⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩), by rw [map_add, hx, sub_add_cancel]⟩

end LanglandsSpectral

end
