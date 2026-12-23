import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.BigCellWindow

/-!
# Multiples of the columns of a loop in a window

For a loop `y` of level `N` and `a + N ≤ b` the classes in the window of radius `b` of `y tⁱ e_c`,
`-a ≤ i < a`, are independent modulo the classes of `y tᵃ Λ₀`, and those with `0 ≤ i` span the
window of `y` together with the classes of `y tᵃ Λ₀`.

## Main definitions

* `LanglandsSatake.translateClass`: the class of the translate by a loop.
* `LanglandsSatake.upperImage`: the classes of `y tᵃ Λ₀`.

## Main results

* `LanglandsSatake.eq_zero_of_translateClass_mem_upperImage`: independence.
* `LanglandsSatake.window_eq_sup`: spanning.
* `LanglandsSatake.upperImage_eq_span`: finitely many classes span those of `y tᵃ Λ₀`.
-/

noncomputable section

open Matrix LaurentSeries LanglandsStatement

open AlgebraicGeometry (LoopGroup)

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N a b : ℕ} (y : LoopGroup k H k) (j : Fin ρ.count)

/-- The class of the translate by a loop. -/
def translateClass (b : ℕ) : (Fin (ρ.size j) → LaurentSeries k) →ₗ[k] (ρ.Slots j b → k) :=
  (windowClass ρ b j).comp (mulVecLinear (ρ.matrix y j))

/-- The classes of `y tᵃ Λ₀`. -/
def upperImage (a b : ℕ) : Submodule k (ρ.Slots j b → k) :=
  (bound (a : ℤ)).map (translateClass ρ y j b)

/-- The class of `y tⁱ e_c` reads the coefficients of a column. -/
theorem translateClass_single (b : ℕ) (c : Fin (ρ.size j)) (i : ℤ) (q : ρ.Slots j b) :
    translateClass ρ y j b (Pi.single c (HahnSeries.single i 1)) q =
      (ρ.matrix y j q.down.1 c).coeff ((q.down.2.1 : ℤ) - b - i) := by
  rw [translateClass, LinearMap.comp_apply, windowClass_apply, mulVecLinear_apply,
    Matrix.mulVec_single]
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.col_apply]
  rw [← sub_add_cancel ((q.down.2.1 : ℤ) - b) i, HahnSeries.coeff_mul_single_add,
    mul_one, add_sub_cancel_right]

/-- A window vector is a sum of multiples of the unit vectors. -/
theorem windowVec_eq_sum (n M : ℕ) (z : Fin n × Fin (2 * M) → k) :
    windowVec M z = ∑ q, z q • Pi.single q.1 (HahnSeries.single ((q.2.1 : ℤ) - M) (1 : k)) := by
  classical
  funext i
  simp only [windowVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    Fintype.sum_prod_type, Pi.single_apply, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  ext m
  simp [HahnSeries.coeff_single]

variable {ρ y}

/-- Vectors far up have zero class. -/
theorem translateClass_eq_zero (hy : ρ.IsBounded N y) {v : Fin (ρ.size j) → LaurentSeries k}
    (hv : v ∈ bound ((b + N : ℕ) : ℤ)) : translateClass ρ y j b v = 0 :=
  windowClass_eq_zero ρ b j (LaurentSeries.mulVec_mem_bound
    ((matrix_mem_degreeGE ρ hy j).1) (by omega) hv)

/-- The classes of `tⁱ e_c`, `i < a`, are independent modulo those of `tᵃ Λ₀`. -/
theorem eq_zero_of_translateClass_mem_upperImage (hy : ρ.IsBounded N y) (hab : a + N ≤ b)
    {z : Fin (ρ.size j) × Fin (2 * a) → k}
    (h : translateClass ρ y j b (windowVec a z) ∈ upperImage ρ y j a b) : z = 0 := by
  obtain ⟨u, hu, he⟩ := h
  have hlow : windowVec a z - u ∈ bound (-a : ℤ) :=
    sub_mem (windowVec_mem_bound z) (bound_anti (by omega) hu)
  have hzero : translateClass ρ y j b (windowVec a z - u) = 0 := by rw [map_sub, he, sub_self]
  have hup := mem_bound_of_windowClass_eq_zero ρ b j
    (LaurentSeries.mulVec_mem_bound ((matrix_mem_degreeGE ρ hy j).1) (by omega) hlow)
    hzero
  have h' := LaurentSeries.mulVec_mem_bound (q := (a : ℤ))
    ((matrix_mem_degreeGE ρ hy j).2) (by omega) hup
  rw [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).2, Matrix.one_mulVec] at h'
  have hw : windowVec a z ∈ bound (a : ℤ) := by simpa using add_mem h' hu
  funext q
  rw [← truncate_windowVec z]
  exact hw q.1 _ (by omega)

/-- The window of a loop is spanned by the classes of `tⁱ e_c`, `0 ≤ i < a`, and of `tᵃ Λ₀`. -/
theorem window_eq_sup (hy : ρ.IsBounded N y) (hab : a + N ≤ b) :
    ρ.window b y j = Submodule.span k (Set.range fun q : {q : Fin (ρ.size j) × Fin (2 * a) //
        a ≤ q.2.1} => translateClass ρ y j b
          (Pi.single q.1.1 (HahnSeries.single ((q.1.2.1 : ℤ) - a) 1))) ⊔
      upperImage ρ y j a b := by
  have hyb : ρ.IsBounded b y := fun j x z m hm => hy j x z m (by omega)
  have hmem : ∀ v ∈ bound (0 : ℤ), translateClass ρ y j b v ∈ ρ.window b y j := fun v hv => by
    refine (windowClass_mem_window_iff ρ j hyb (LaurentSeries.mulVec_mem_bound
      ((matrix_mem_degreeGE ρ hy j).1) (by omega) hv)).2 ?_
    rwa [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).2, Matrix.one_mulVec]
  refine le_antisymm ?_ (sup_le (Submodule.span_le.2 ?_) ?_)
  · intro w hw
    let v := windowVec b fun q => w ⟨q⟩
    have hvw : windowClass ρ b j v = w := funext fun p =>
      congrFun (truncate_windowVec fun q => w ⟨q⟩) p.down
    let u := ρ.matrix y⁻¹ j *ᵥ v
    have hu : u ∈ bound (0 : ℤ) :=
      (windowClass_mem_window_iff ρ j hyb (windowVec_mem_bound _)).1 (by rwa [hvw])
    have hwu : w = translateClass ρ y j b u := by
      rw [translateClass, LinearMap.comp_apply, mulVecLinear_apply, Matrix.mulVec_mulVec,
        (matrix_mul_inv ρ _ _).1, Matrix.one_mulVec, hvw]
    have hu' : u ∈ bound (-a : ℤ) := bound_anti (by omega) hu
    rw [hwu, ← sub_add_cancel u (windowVec a (truncate a u)), map_add, add_comm]
    refine Submodule.add_mem_sup ?_ (Submodule.mem_map_of_mem (sub_windowVec_truncate_mem hu'))
    rw [windowVec_eq_sum, map_sum]
    refine sum_mem fun q _ => ?_
    rw [map_smul]
    rcases lt_or_ge q.2.1 a with hq | hq
    · rw [show truncate a u q = 0 from hu q.1 _ (by omega), zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩)
  · rintro _ ⟨q, rfl⟩
    refine hmem _ fun x => ?_
    rcases eq_or_ne x q.1.1 with rfl | hx
    · rw [Pi.single_eq_same]
      exact degreeGE_anti (by have := q.2; omega) (single_mem_degreeGE _ _)
    · rw [Pi.single_eq_of_ne hx]
      exact zero_mem _
  · rintro _ ⟨v, hv, rfl⟩
    exact hmem v (bound_anti (by omega) hv)

/-- Finitely many classes span those of `tᵃ Λ₀`. -/
theorem upperImage_eq_span (hy : ρ.IsBounded N y) (hab : a + N ≤ b) :
    upperImage ρ y j a b = Submodule.span k (Set.range
      fun q : {q : Fin (ρ.size j) × Fin (2 * (b + N)) // (a : ℤ) ≤ (q.2.1 : ℤ) - (b + N : ℕ)} =>
        translateClass ρ y j b
          (Pi.single q.1.1 (HahnSeries.single ((q.1.2.1 : ℤ) - (b + N : ℕ)) 1))) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ bound (-((b + N : ℕ) : ℤ)) := bound_anti (by omega) hv
    rw [← sub_add_cancel v (windowVec (b + N) (truncate (b + N) v)), map_add,
      translateClass_eq_zero j hy (sub_windowVec_truncate_mem hv'), zero_add, windowVec_eq_sum,
      map_sum]
    refine sum_mem fun q _ => ?_
    rw [map_smul]
    rcases lt_or_ge ((q.2.1 : ℤ) - (b + N : ℕ)) a with hq | hq
    · rw [show truncate (b + N) v q = 0 from hv q.1 _ hq, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩)
  · rintro _ ⟨q, rfl⟩
    refine Submodule.mem_map_of_mem fun x => ?_
    rcases eq_or_ne x q.1.1 with rfl | hx
    · rw [Pi.single_eq_same]
      exact degreeGE_anti q.2 (single_mem_degreeGE _ _)
    · rw [Pi.single_eq_of_ne hx]
      exact zero_mem _

end SatakePackage.LanglandsSatake
