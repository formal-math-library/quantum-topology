/-
Singular chains of the circle which are affine in a lift to the real line.
-/
import Canon.Lemmas.TopManifold.IntervalCycle
import Canon.Lemmas.TopManifold.Closed

/-!
# Affine chains of the circle

The circle is `UnitAddCircle`, the quotient of the real line by the integers.  A singular simplex
of the circle is *affine in a lift* when it is the image of the affine simplex of the real line
with given vertices `v i`; its faces are of the same kind, and it does not change when an integer
is added to all the vertices.  These simplices give explicit chains:

* the `1`-simplex with vertices `a`, `b` is a cycle when `b - a` is an integer;
* the boundary of the `2`-simplex with vertices `a`, `b`, `c` is the sum of the edges `a b` and
  `b c` minus the edge `a c`;
* hence the loop `0 ⟶ k` which winds `k` times around the circle is homologous to `k` times the
  loop `0 ⟶ 1`, and the loop `a ⟶ a + 1` is homologous to the loop `0 ⟶ 1`.

## Main definitions

* `TopManifold.circleAffineSimplex v`: the singular simplex of the circle with lifted vertices
  `v`.

## Main results

* `TopManifold.circleAffineSimplex_comp_stdFace`, `TopManifold.circleAffineSimplex_add_intCast`:
  faces and translation by integers.
* `TopManifold.d_circleChain_two`: the boundary of a triangle.
* `TopManifold.exists_d_eq_circleChain_sub_nsmul`,
  `TopManifold.exists_d_eq_circleChain_sub_circleChain`: the two homologies above.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial Set Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A)
  (n : ℕ)

/-- Two chains of `A` whose difference is a boundary have the same class modulo `B`, when one of
them is a cycle modulo `B`. -/
theorem cycleClass_toRelativeChainComplex_eq_of_d_eq
    {c c' : (singularChainComplexB R A).X n} {w : (singularChainComplexB R A).X (n + 1)}
    (hc' : IsCycle R (relativeChainComplex R A B h) n
      (((toRelativeChainComplex R A B h).f n).hom c'))
    (hw : ((singularChainComplexB R A).d (n + 1) n).hom w = c - c') :
    IsCycle R (relativeChainComplex R A B h) n (((toRelativeChainComplex R A B h).f n).hom c) ∧
      cycleClass R (relativeChainComplex R A B h) n
          (((toRelativeChainComplex R A B h).f n).hom c) =
        cycleClass R (relativeChainComplex R A B h) n
          (((toRelativeChainComplex R A B h).f n).hom c') := by
  have hcomm : ((toRelativeChainComplex R A B h).f n).hom
      (((singularChainComplexB R A).d (n + 1) n).hom w) =
      ((relativeChainComplex R A B h).d (n + 1) n).hom
        (((toRelativeChainComplex R A B h).f (n + 1)).hom w) :=
    (congrArg (fun φ => φ.hom w) ((toRelativeChainComplex R A B h).comm (n + 1) n)).symm
  have e : ((toRelativeChainComplex R A B h).f n).hom c =
      ((toRelativeChainComplex R A B h).f n).hom c' +
        ((relativeChainComplex R A B h).d (n + 1) n).hom
          (((toRelativeChainComplex R A B h).f (n + 1)).hom w) := by
    rw [← hcomm, hw, map_sub]
    abel
  rw [e]
  refine ⟨hc'.add R n (isCycle_d R n _), ?_⟩
  rw [cycleClass_add R n _ _ hc' (isCycle_d R n _), cycleClass_d, add_zero]

open Classical in
/-- **Integral chains have norm at least one.**  Read with real coefficients, a non-zero
integral chain of `A` has coefficients whose absolute values add up to at least `1`; here the
sum leaves out the simplices which lie in a set `B`, and `B` is empty. -/
theorem one_le_sum_abs_changeCoeff_of_ne_zero {B : Set X} (hB : B = ∅)
    {c : (singularChainComplexB ℤ A).X n} (hc : c ≠ 0) :
    1 ≤ (singularChainLinearEquivFinsupp ℝ A n
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) A n c)).sum fun σ r =>
        if ∀ t, ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋n⦌) σ t : A) : X) ∈ B then 0
        else |r| := by
  subst hB
  have e : singularChainLinearEquivFinsupp ℝ A n
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) A n c) =
      Finsupp.mapRange (Int.castRingHom ℝ) (map_zero _) (singularChainLinearEquivFinsupp ℤ A n c) :=
    LinearEquiv.apply_symm_apply _ _
  have hne : singularChainLinearEquivFinsupp ℤ A n c ≠ 0 := fun h0 =>
    hc ((singularChainLinearEquivFinsupp ℤ A n).injective (h0.trans (map_zero _).symm))
  obtain ⟨σ, hσ⟩ := Finsupp.ne_iff.1 hne
  rw [Finsupp.zero_apply] at hσ
  rw [e, Finsupp.sum]
  have hmem : σ ∈ (Finsupp.mapRange (Int.castRingHom ℝ) (map_zero _)
      (singularChainLinearEquivFinsupp ℤ A n c)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.mapRange_apply]
    exact Int.cast_ne_zero.2 hσ
  refine le_trans ?_ (Finset.single_le_sum (fun τ _ => ?_) hmem)
  · rw [if_neg fun hall => hall (stdSimplex.vertex 0), Finsupp.mapRange_apply]
    have h1 : (1 : ℤ) ≤ |singularChainLinearEquivFinsupp ℤ A n c σ| := Int.one_le_abs hσ
    have h2 : ((|singularChainLinearEquivFinsupp ℤ A n c σ| : ℤ) : ℝ) =
        |((singularChainLinearEquivFinsupp ℤ A n c σ : ℤ) : ℝ)| := Int.cast_abs
    rw [eq_intCast, ← h2]
    exact_mod_cast h1
  · split_ifs
    · exact le_refl _
    · exact abs_nonneg _

end AlgebraicTopology

namespace TopManifold

/-- The singular `n`-simplex of the circle `ℝ / ℤ` which is affine in a lift: the image in the
circle of the affine simplex of the real line with vertices `v 0, …, v n`, which sends the
point with barycentric coordinates `s` to the class of `∑ i, v i * s i`. -/
noncomputable def circleAffineSimplex {n : ℕ} (v : Fin (n + 1) → ℝ) :
    C(stdSimplex ℝ (Fin (n + 1)), UnitAddCircle) where
  toFun s := ((∑ i, v i * s i : ℝ) : UnitAddCircle)
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp <|
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

/-- The simplex `circleAffineSimplex v` of the circle sends the point with barycentric coordinates
`s` to the class of `∑ i, v i * s i`. -/
theorem circleAffineSimplex_apply {n : ℕ} (v : Fin (n + 1) → ℝ) (s : stdSimplex ℝ (Fin (n + 1))) :
    circleAffineSimplex v s = ((∑ i, v i * s i : ℝ) : UnitAddCircle) :=
  rfl

/-- The faces of a simplex of the circle which is affine in a lift: the `i`-th face has the
lifted vertices other than the `i`-th one. -/
theorem circleAffineSimplex_comp_stdFace {n : ℕ} (v : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    (circleAffineSimplex v).comp (stdFace i) = circleAffineSimplex (v ∘ i.succAbove) := by
  ext1 s
  show circleAffineSimplex v (stdFace i s) = _
  rw [circleAffineSimplex_apply, circleAffineSimplex_apply, Fin.sum_univ_succAbove _ i,
    stdFace_apply_self, mul_zero, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [stdFace_apply_succAbove]; rfl

/-- Adding an integer to all the lifted vertices does not change the simplex of the circle. -/
theorem circleAffineSimplex_add_intCast {n : ℕ} (v : Fin (n + 1) → ℝ) (m : ℤ) :
    circleAffineSimplex (fun i => v i + m) = circleAffineSimplex v := by
  ext1 s
  rw [circleAffineSimplex_apply, circleAffineSimplex_apply]
  have h1 : ∑ i, (v i + m) * s i = ∑ i, v i * s i + m := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i, (s : Fin (n + 1) → ℝ) i = 1 from s.2.2, mul_one]
  rw [h1, AddCircle.coe_add]
  have h2 : ((m : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩
  rw [h2, add_zero]

variable (R : Type v) [CommRing R]

/-- The chain of the circle carried by the simplex with lifted vertices `v`, with coefficients
in `R`: a chain of the whole circle, seen as the subset `univ`. -/
noncomputable def circleChain {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (singularChainComplexB R (univ : Set UnitAddCircle)).X n :=
  singularChainComplexB.ofSimplex R n (corestrict (circleAffineSimplex v) univ fun _ => mem_univ _)

/-- The boundary of the chain of a simplex of the circle which is affine in a lift is the
alternating sum of the chains of its faces. -/
theorem d_circleChain {n : ℕ} (v : Fin (n + 2) → ℝ) :
    ((singularChainComplexB R (univ : Set UnitAddCircle)).d (n + 1) n).hom (circleChain R v) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • circleChain R (v ∘ i.succAbove) := by
  unfold circleChain
  rw [singularChainComplexB.d_ofSimplex]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext1 s
  exact Subtype.ext (congrArg (fun f => f s) (circleAffineSimplex_comp_stdFace v i))

/-- Adding an integer to all the lifted vertices does not change the chain. -/
theorem circleChain_add_intCast {n : ℕ} (v : Fin (n + 1) → ℝ) (m : ℤ) :
    circleChain R (fun i => v i + m) = circleChain R v := by
  unfold circleChain
  rw [circleAffineSimplex_add_intCast]

/-- **The boundary of a triangle.**  The boundary of the triangle with lifted vertices `a`, `b`,
`c` is the edge `b c` minus the edge `a c` plus the edge `a b`. -/
theorem d_circleChain_two (a b c : ℝ) :
    ((singularChainComplexB R (univ : Set UnitAddCircle)).d 2 1).hom (circleChain R ![a, b, c]) =
      circleChain R ![b, c] - circleChain R ![a, c] + circleChain R ![a, b] := by
  have h0 : ![a, b, c] ∘ (0 : Fin 3).succAbove = ![b, c] := by
    ext i
    fin_cases i <;> rfl
  have h1 : ![a, b, c] ∘ (1 : Fin 3).succAbove = ![a, c] := by
    ext i
    fin_cases i <;> rfl
  have h2 : ![a, b, c] ∘ (2 : Fin 3).succAbove = ![a, b] := by
    ext i
    fin_cases i <;> rfl
  rw [d_circleChain, Fin.sum_univ_three, h0, h1, h2]
  simp [sub_eq_add_neg]

/-- The edge of the circle with lifted end points `a` and `b = a + m`, for an integer `m`, is a
cycle. -/
theorem isCycle_circleChain_one {a b : ℝ} {m : ℤ} (hab : b = a + m) :
    IsCycle R (singularChainComplexB R (univ : Set UnitAddCircle)) 1 (circleChain R ![a, b]) := by
  subst hab
  rw [isCycle_succ_iff, d_circleChain, Fin.sum_univ_two]
  have h0 : ![a, a + m] ∘ (0 : Fin 2).succAbove = fun i => ![a] i + m := by
    ext i
    fin_cases i
    rfl
  have h1 : ![a, a + m] ∘ (1 : Fin 2).succAbove = ![a] := by
    ext i
    fin_cases i
    rfl
  rw [h0, h1, circleChain_add_intCast]
  simp

/-- The edge of the circle with lifted end points `a` and `b = a + m`, for an integer `m`, is a
cycle modulo every subset of the circle. -/
theorem isCycle_toRelativeChainComplex_circleChain_one (B : Set UnitAddCircle) {a b : ℝ} {m : ℤ}
    (hab : b = a + m) :
    IsCycle R (relativeChainComplex R univ B (subset_univ _)) 1
      (((toRelativeChainComplex R univ B (subset_univ _)).f 1).hom (circleChain R ![a, b])) :=
  isCycle_map R _ 1 _ (isCycle_circleChain_one R hab)

/-- **Winding `k` times.**  The loop of the circle with lifted end points `0` and `k` is
homologous to `k` times the loop with lifted end points `0` and `1`. -/
theorem exists_d_eq_circleChain_sub_nsmul (k : ℕ) :
    ∃ w, ((singularChainComplexB R (univ : Set UnitAddCircle)).d 2 1).hom w =
      circleChain R ![0, (k : ℝ)] - k • circleChain R ![0, 1] := by
  induction k with
  | zero =>
    refine ⟨circleChain R ![0, 0, 0], ?_⟩
    rw [d_circleChain_two]
    simp
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w - circleChain R ![0, (k : ℝ), (k : ℝ) + 1], ?_⟩
    have h : circleChain R ![(k : ℝ), (k : ℝ) + 1] = circleChain R ![0, 1] := by
      rw [← circleChain_add_intCast R ![0, 1] k]
      congr 1
      ext i
      fin_cases i <;> simp [add_comm]
    rw [map_sub, hw, d_circleChain_two, h, succ_nsmul, Nat.cast_succ]
    abel

/-- **Moving the base point.**  The loop of the circle with lifted end points `a` and `a + 1`
is homologous to the loop with lifted end points `0` and `1`. -/
theorem exists_d_eq_circleChain_sub_circleChain (a : ℝ) :
    ∃ w, ((singularChainComplexB R (univ : Set UnitAddCircle)).d 2 1).hom w =
      circleChain R ![a, a + 1] - circleChain R ![0, 1] := by
  refine ⟨circleChain R ![0, a, 1] - circleChain R ![a, 1, a + 1], ?_⟩
  have h : circleChain R ![1, a + 1] = circleChain R ![0, a] := by
    rw [← circleChain_add_intCast R ![0, a] 1]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [map_sub, d_circleChain_two, d_circleChain_two, h]
  abel

/-- **Real coefficients.**  With real coefficients the loop with lifted end points `0` and `1`
is homologous to `1 / k` times the loop which winds `k` times, for every `k ≥ 1`. -/
theorem exists_d_eq_inv_smul_circleChain_sub (k : ℕ) (hk : k ≠ 0) :
    ∃ w, ((singularChainComplexB ℝ (univ : Set UnitAddCircle)).d 2 1).hom w =
      (k : ℝ)⁻¹ • circleChain ℝ ![0, (k : ℝ)] - circleChain ℝ ![0, 1] := by
  obtain ⟨w, hw⟩ := exists_d_eq_circleChain_sub_nsmul ℝ k
  refine ⟨(k : ℝ)⁻¹ • w, ?_⟩
  rw [map_smul, hw, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk), one_smul]

/-! ### The loop of the circle at the local homology of a point -/

/-- The path `t ↦ a + t` of the real line, for `t` in the unit interval, projected to the
circle: a loop which passes once through every point. -/
noncomputable def circlePath (a : ℝ) : C(unitInterval, UnitAddCircle) :=
  ⟨fun t => ((a + t : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_subtype_val)⟩

/-- The loop `t ↦ a + t`, as a singular simplex, has the lifted vertices `a` and `a + 1`. -/
theorem circlePath_comp_unitIntervalSimplex (a : ℝ) :
    (circlePath a).comp unitIntervalSimplex = circleAffineSimplex ![a, a + 1] := by
  ext1 s
  show ((a + (stdSimplexHomeomorphUnitInterval s : ℝ) : ℝ) : UnitAddCircle) = _
  rw [circleAffineSimplex_apply, Fin.sum_univ_two]
  congr 1
  have h1 : (stdSimplexHomeomorphUnitInterval s : ℝ) = s 1 := rfl
  have h2 : s 0 + s 1 = 1 := stdSimplex.add_eq_one s
  rw [h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-a) * h2

/-- The projection of the open interval `(a, a + 1)` to the circle is an open embedding. -/
theorem isOpenEmbedding_circle_Ioo (a : ℝ) :
    IsOpenEmbedding fun t : Ioo (0 : ℝ) 1 => ((a + t : ℝ) : UnitAddCircle) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_subtype_val)
  · intro s t hst
    have hs : a + (s : ℝ) ∈ Ico a (a + 1) := ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have ht : a + (t : ℝ) ∈ Ico a (a + 1) := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    exact Subtype.ext (add_left_cancel ((AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).1 hst))
  · exact QuotientAddGroup.isOpenMap_coe.comp
      ((Homeomorph.addLeft a).isOpenMap.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap)

/-- The middle point of the unit interval. -/
noncomputable def unitIntervalHalf : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- **The loop generates the local homology.**  The loop of the circle with lifted end points
`a` and `a + 1` is a cycle modulo the complement of its middle point `x`, the class of
`a + 1 / 2`, and its class generates the local homology `H_1(S¹ | x; R)`: near `x` the loop is
the identity simplex of an interval about `x`. -/
theorem span_ofSimplex_circleAffineSimplex (a : ℝ) :
    Submodule.span R {relativeHomology.ofSimplex R (univ : Set UnitAddCircle)
      ({circlePath a unitIntervalHalf}ᶜ : Set UnitAddCircle) (subset_univ _) 1
      (circleAffineSimplex ![a, a + 1])} = ⊤ := by
  set t₀ : unitInterval := unitIntervalHalf with ht₀
  set x : UnitAddCircle := circlePath a t₀ with hx
  have hmem : t₀ ∈ (boundary 1 unitInterval)ᶜ := half_mem_compl_boundary_unitInterval
  -- the loop is injective off its end points
  have hinj : ∀ t : unitInterval, circlePath a t = x → t = t₀ := by
    intro t ht
    have h1 : ((a + t : ℝ) : UnitAddCircle) = ((a + 1 / 2 : ℝ) : UnitAddCircle) := ht
    rcases eq_or_lt_of_le t.2.2 with h | h
    · have h2 : ((a + 1 : ℝ) : UnitAddCircle) = ((a + 1 / 2 : ℝ) : UnitAddCircle) := by
        rw [← h1, h]
      rw [AddCircle.coe_add_period] at h2
      have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
        ⟨le_refl a, by linarith⟩ ⟨by linarith, by linarith⟩).1 h2
      linarith
    · have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
        ⟨by linarith [t.2.1], by linarith⟩ ⟨by linarith, by linarith⟩).1 h1
      exact Subtype.ext (by simpa [ht₀, unitIntervalHalf] using add_left_cancel h3)
  have hm₁ : MapsTo (circlePath a) (boundary 1 unitInterval) ({x}ᶜ : Set UnitAddCircle) :=
    fun t ht h => hmem (hinj t h ▸ ht)
  have hm₂ : MapsTo (circlePath a) ({t₀}ᶜ : Set unitInterval) ({x}ᶜ : Set UnitAddCircle) :=
    fun t ht h => ht (hinj t h)
  have hm₀ : MapsTo (ContinuousMap.id unitInterval) (boundary 1 unitInterval)
      ({t₀}ᶜ : Set unitInterval) := mapsTo_id_compl_singleton_val ⟨t₀, hmem⟩
  -- the class of the identity simplex generates the local homology of the interval at `t₀`
  have h1 := LinearMap.span_singleton_apply_eq_top _
    (bijective_map_id_unitInterval R ⟨t₀, hmem⟩ 1).2 (span_ofSimplex_unitIntervalSimplex R)
  -- the loop induces a surjection of local homology: it is an open embedding near `t₀`
  have hΦ : Function.Surjective (relativeHomology.map R (circlePath a)
      (subset_univ ({t₀}ᶜ : Set unitInterval)) (subset_univ ({x}ᶜ : Set UnitAddCircle))
      (mapsTo_univ _ _) hm₂ 1).hom := by
    let j : C(Ioo (0 : ℝ) 1, unitInterval) :=
      ⟨fun t => ⟨t, t.2.1.le, t.2.2.le⟩, continuous_subtype_val.subtype_mk _⟩
    let w₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have hg : IsOpenEmbedding ((circlePath a).comp j) := isOpenEmbedding_circle_Ioo a
    have hmg : MapsTo ((circlePath a).comp j) ({w₀}ᶜ : Set (Ioo (0 : ℝ) 1))
        ({((circlePath a).comp j) w₀}ᶜ : Set UnitAddCircle) :=
      fun t ht h => ht (hg.injective h)
    have hG := homologyAlong.bijective_map_singleton_of_isOpenEmbedding R
      ((circlePath a).comp j) hg w₀ isClosed_singleton hmg 1
    have hmj : MapsTo j ({w₀}ᶜ : Set (Ioo (0 : ℝ) 1)) ({t₀}ᶜ : Set unitInterval) :=
      fun t ht h => ht (Subtype.ext (congrArg (fun r : unitInterval => (r : ℝ)) h))
    have hcomp := relativeHomology.map_comp R j (circlePath a)
      (subset_univ ({w₀}ᶜ : Set (Ioo (0 : ℝ) 1))) (subset_univ ({t₀}ᶜ : Set unitInterval))
      (subset_univ ({x}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _) hmj (mapsTo_univ _ _) hm₂ 1
    intro y
    obtain ⟨w, hw⟩ := hG.2 y
    exact ⟨_, (congrArg (fun φ => φ.hom w) hcomp).symm.trans hw⟩
  have h2 := LinearMap.span_singleton_apply_eq_top _ hΦ h1
  -- the image of the class of the identity simplex is the class of the loop
  have hcomp := relativeHomology.map_comp R (ContinuousMap.id unitInterval) (circlePath a)
    (subset_univ (boundary 1 unitInterval)) (subset_univ ({t₀}ᶜ : Set unitInterval))
    (subset_univ ({x}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _) hm₀ (mapsTo_univ _ _) hm₂ 1
  have h3 := relativeHomology.map_ofSimplex R (subset_univ (boundary 1 unitInterval)) 1
    (circlePath a) (subset_univ ({x}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _) hm₁
    unitIntervalSimplex (fun _ => mem_univ _) (isCycle_unitIntervalSimplex R)
  rw [circlePath_comp_unitIntervalSimplex] at h3
  rw [← h3]
  exact (congrArg (fun s => Submodule.span R {s})
    (congrArg (fun φ => φ.hom (relativeHomology.ofSimplex R (univ : Set unitInterval)
      (boundary 1 unitInterval) (subset_univ _) 1 unitIntervalSimplex)) hcomp)).trans h2

/-- **The loop is a fundamental cycle at every point.**  The class of the loop of the circle
with lifted end points `0` and `1`, modulo the complement of any point `x`, generates the local
homology `H_1(S¹ | x; R)`. -/
theorem span_cycleClass_circleChain (x : UnitAddCircle) :
    Submodule.span R {cycleClass R
      (relativeChainComplex R (univ : Set UnitAddCircle) ({x}ᶜ : Set UnitAddCircle)
        (subset_univ _)) 1
      (((toRelativeChainComplex R (univ : Set UnitAddCircle) ({x}ᶜ : Set UnitAddCircle)
        (subset_univ _)).f 1).hom (circleChain R ![0, 1]))} = ⊤ := by
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, circlePath a unitIntervalHalf = x := by
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨b - 1 / 2, ?_⟩
    show ((b - 1 / 2 + (1 / 2 : ℝ) : ℝ) : UnitAddCircle) = _
    rw [sub_add_cancel]
  obtain ⟨w, hw⟩ := exists_d_eq_circleChain_sub_circleChain R a
  have hcyc := isCycle_toRelativeChainComplex_circleChain_one R
    ({circlePath a unitIntervalHalf}ᶜ : Set UnitAddCircle) (a := a) (b := a + 1) (m := 1)
    (by norm_num)
  have hcyc₀ := isCycle_toRelativeChainComplex_circleChain_one R
    ({circlePath a unitIntervalHalf}ᶜ : Set UnitAddCircle) (a := 0) (b := 1) (m := 1)
    (by norm_num)
  have hw' : ((singularChainComplexB R (univ : Set UnitAddCircle)).d 2 1).hom (-w) =
      circleChain R ![0, 1] - circleChain R ![a, a + 1] := by
    rw [map_neg, hw, neg_sub]
  rw [(cycleClass_toRelativeChainComplex_eq_of_d_eq R univ _ (subset_univ _) 1 hcyc hw').2]
  have h := span_ofSimplex_circleAffineSimplex R a
  rw [relativeHomology.ofSimplex_of_mem R univ _ (subset_univ _) 1 _ fun _ => mem_univ _] at h
  exact h

/-- The class of the loop of the circle with lifted end points `0` and `1`, modulo a subset
`B`, restricts to a generator of the local homology `H_1(S¹ | x; R)` at every point `x` off
`B`. -/
theorem span_map_cycleClass_circleChain {B : Set UnitAddCircle} (x : ↥Bᶜ) :
    Submodule.span R {(relativeHomology.map R (ContinuousMap.id UnitAddCircle) (subset_univ B)
      (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val x) 1).hom
      (cycleClass R (relativeChainComplex R (univ : Set UnitAddCircle) B (subset_univ _)) 1
        (((toRelativeChainComplex R (univ : Set UnitAddCircle) B (subset_univ _)).f 1).hom
          (circleChain R ![0, 1])))} = ⊤ := by
  rw [relativeHomology.map_cycleClass R (subset_univ B) 1 (ContinuousMap.id UnitAddCircle)
    (subset_univ _) (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val x) _
    (isCycle_toRelativeChainComplex_circleChain_one R B (a := 0) (b := 1) (m := 1) (by norm_num))]
  have e : ((singularChainMap R (restrictPair (ContinuousMap.id UnitAddCircle)
      (mapsTo_univ _ _ : MapsTo (ContinuousMap.id UnitAddCircle) univ univ))).f 1).hom
      (circleChain R ![0, 1]) = circleChain R ![0, 1] := by
    unfold circleChain
    rw [singularChainComplexB.map_ofSimplex]
    rfl
  rw [e]
  exact span_cycleClass_circleChain R x

/-! ### The orientations of the circle -/

/-- The circle `ℝ / ℤ` is a closed manifold of dimension `1`. -/
theorem isClosedManifold_unitAddCircle : IsClosedManifold 1 UnitAddCircle :=
  isClosedManifold_circle.of_homeomorph (AddCircle.homeomorphCircle one_ne_zero).symm

/-- The circle has no boundary points. -/
theorem boundary_unitAddCircle : boundary 1 UnitAddCircle = ∅ :=
  isClosedManifold_unitAddCircle.boundary_eq_empty

/-- The empty boundary of the circle is closed. -/
theorem isClosed_boundary_unitAddCircle : IsClosed (boundary 1 UnitAddCircle) :=
  boundary_unitAddCircle ▸ isClosed_empty

/-- Every point of the circle, seen off its empty boundary, has a chart with values in `ℝ¹`. -/
theorem exists_chart_compl_boundary_unitAddCircle (x : ↥(boundary 1 UnitAddCircle)ᶜ) :
    ∃ e : OpenPartialHomeomorph ↥(boundary 1 UnitAddCircle)ᶜ (EuclideanSpace ℝ (Fin 1)),
      x ∈ e.source := by
  obtain ⟨Ψ, hΨ⟩ := isClosedManifold_unitAddCircle.exists_chart x.1
  refine ⟨Ψ.subtypeRestr
    (s := ⟨(boundary 1 UnitAddCircle)ᶜ, isClosed_boundary_unitAddCircle.isOpen_compl⟩) ⟨x⟩, ?_⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact hΨ

/-- **An orientation of the circle.**  The circle has an orientation for which the loop with
lifted end points `0` and `1` is a fundamental cycle: its class restricts to the generator
`μ_x` at every point `x`. -/
theorem exists_rOrientation_forall_map_cycleClass_circleChain_eq :
    ∃ μ : ROrientation ℤ 1 ↥(boundary 1 UnitAddCircle)ᶜ,
      ∀ x : ↥(boundary 1 UnitAddCircle)ᶜ,
        (relativeHomology.map ℤ (ContinuousMap.id UnitAddCircle)
          (subset_univ (boundary 1 UnitAddCircle))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x) 1).hom
          (cycleClass ℤ (relativeChainComplex ℤ (univ : Set UnitAddCircle)
              (boundary 1 UnitAddCircle) (subset_univ _)) 1
            (((toRelativeChainComplex ℤ (univ : Set UnitAddCircle) (boundary 1 UnitAddCircle)
              (subset_univ _)).f 1).hom (circleChain ℤ ![0, 1]))) =
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 1 UnitAddCircle)ᶜ, UnitAddCircle))
          (subset_univ ({x}ᶜ : Set ↥(boundary 1 UnitAddCircle)ᶜ))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton x) 1).hom (μ.toFun x).val := by
  obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top isClosed_boundary_unitAddCircle _
    fun x : ↥(boundary 1 UnitAddCircle)ᶜ => span_map_cycleClass_circleChain ℤ x
  exact ⟨μ, fun x => (hμ x).symm⟩

/-- **A fundamental cycle is not zero.**  An integral chain of the circle whose class restricts
to the generators of an orientation is not the zero chain. -/
theorem ne_zero_of_forall_map_cycleClass_eq (μ : ROrientation ℤ 1 ↥(boundary 1 UnitAddCircle)ᶜ)
    (c : (singularChainComplexB ℤ (univ : Set UnitAddCircle)).X 1)
    (hc : ∀ x : ↥(boundary 1 UnitAddCircle)ᶜ,
        (relativeHomology.map ℤ (ContinuousMap.id UnitAddCircle)
          (subset_univ (boundary 1 UnitAddCircle))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x) 1).hom
          (cycleClass ℤ (relativeChainComplex ℤ (univ : Set UnitAddCircle)
              (boundary 1 UnitAddCircle) (subset_univ _)) 1
            (((toRelativeChainComplex ℤ (univ : Set UnitAddCircle) (boundary 1 UnitAddCircle)
              (subset_univ _)).f 1).hom c)) =
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 1 UnitAddCircle)ᶜ, UnitAddCircle))
          (subset_univ ({x}ᶜ : Set ↥(boundary 1 UnitAddCircle)ᶜ))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton x) 1).hom (μ.toFun x).val) :
    c ≠ 0 := by
  rintro rfl
  have hx₀ : (0 : UnitAddCircle) ∈ (boundary 1 UnitAddCircle)ᶜ := by
    rw [boundary_unitAddCircle, compl_empty]
    exact mem_univ _
  obtain ⟨e, he⟩ := exists_chart_compl_boundary_unitAddCircle ⟨0, hx₀⟩
  refine LocalOrientation.val_ne_zero e he (μ.toFun ⟨0, hx₀⟩) ?_
  refine (relativeHomology.bijective_map_val_compl_singleton ℤ isClosed_boundary_unitAddCircle
    ⟨0, hx₀⟩ isClosed_singleton 1).1 ?_
  have h0 : cycleClass ℤ (relativeChainComplex ℤ (univ : Set UnitAddCircle)
      (boundary 1 UnitAddCircle) (subset_univ _)) 1
      (((toRelativeChainComplex ℤ (univ : Set UnitAddCircle) (boundary 1 UnitAddCircle)
        (subset_univ _)).f 1).hom 0) = 0 := by
    rw [map_zero]
    exact cycleClass_zero ℤ 1
  exact (hc ⟨0, hx₀⟩).symm.trans (((congrArg _ h0).trans (map_zero _)).trans (map_zero _).symm)

/-- **The orientations of the circle.**  For every orientation `μ` of the circle, the loop with
lifted end points `0` and `1` or its negative is a fundamental cycle: the class of one of these
two integral chains restricts to `μ_x` at every point `x`. -/
theorem exists_circleChain_forall_map_cycleClass_eq
    (μ : ROrientation ℤ 1 ↥(boundary 1 UnitAddCircle)ᶜ) :
    ∃ c : (singularChainComplexB ℤ (univ : Set UnitAddCircle)).X 1,
      (c = circleChain ℤ ![0, 1] ∨ c = -circleChain ℤ ![0, 1]) ∧
      ∀ x : ↥(boundary 1 UnitAddCircle)ᶜ,
        (relativeHomology.map ℤ (ContinuousMap.id UnitAddCircle)
          (subset_univ (boundary 1 UnitAddCircle))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x) 1).hom
          (cycleClass ℤ (relativeChainComplex ℤ (univ : Set UnitAddCircle)
              (boundary 1 UnitAddCircle) (subset_univ _)) 1
            (((toRelativeChainComplex ℤ (univ : Set UnitAddCircle) (boundary 1 UnitAddCircle)
              (subset_univ _)).f 1).hom c)) =
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 1 UnitAddCircle)ᶜ, UnitAddCircle))
          (subset_univ ({x}ᶜ : Set ↥(boundary 1 UnitAddCircle)ᶜ))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton x) 1).hom (μ.toFun x).val := by
  have hBe := boundary_unitAddCircle
  have hB := isClosed_boundary_unitAddCircle
  have hbij := fun x : ↥(boundary 1 UnitAddCircle)ᶜ =>
    relativeHomology.bijective_map_val_compl_singleton ℤ hB x isClosed_singleton 1
  have hchart := exists_chart_compl_boundary_unitAddCircle
  have : PreconnectedSpace ↥(boundary 1 UnitAddCircle)ᶜ := by
    rw [← isPreconnected_iff_preconnectedSpace, hBe, compl_empty]
    exact isPreconnected_univ
  have hlc : ∀ ν : ROrientation ℤ 1 ↥(boundary 1 UnitAddCircle)ᶜ,
      IsLocallyConsistent ℤ 1 fun x => (ν.toFun x).val := fun ν x => by
    obtain ⟨U, hU, hxU, w, -, hw⟩ := ν.locally_consistent x
    exact ⟨U, hU, hxU, w, hw⟩
  -- a class whose restrictions generate and which agrees with `μ` at one point agrees everywhere
  have key : ∀ (z : relativeHomology ℤ (univ : Set UnitAddCircle) (boundary 1 UnitAddCircle)
      (subset_univ _) 1) (x₀ : ↥(boundary 1 UnitAddCircle)ᶜ),
      (∀ x : ↥(boundary 1 UnitAddCircle)ᶜ, Submodule.span ℤ
        {(relativeHomology.map ℤ (ContinuousMap.id UnitAddCircle)
          (subset_univ (boundary 1 UnitAddCircle))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x) 1).hom z} = ⊤) →
      (relativeHomology.map ℤ (ContinuousMap.id UnitAddCircle)
          (subset_univ (boundary 1 UnitAddCircle))
          (subset_univ ({(x₀ : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x₀) 1).hom z =
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 1 UnitAddCircle)ᶜ, UnitAddCircle))
          (subset_univ ({x₀}ᶜ : Set ↥(boundary 1 UnitAddCircle)ᶜ))
          (subset_univ ({(x₀ : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton x₀) 1).hom (μ.toFun x₀).val →
      ∀ x : ↥(boundary 1 UnitAddCircle)ᶜ,
        (relativeHomology.map ℤ (ContinuousMap.id UnitAddCircle)
          (subset_univ (boundary 1 UnitAddCircle))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x) 1).hom z =
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 1 UnitAddCircle)ᶜ, UnitAddCircle))
          (subset_univ ({x}ᶜ : Set ↥(boundary 1 UnitAddCircle)ᶜ))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton x) 1).hom (μ.toFun x).val := by
    intro z x₀ hz h₀ x
    obtain ⟨ν, hν⟩ := exists_rOrientation_of_span_map_eq_top hB z hz
    have h0 : (ν.toFun x₀).val = (μ.toFun x₀).val := (hbij x₀).1 ((hν x₀).trans h₀)
    have hall := (hlc ν).eq_of_eq hchart (hlc μ) h0 x
    rw [← hall]
    exact (hν x).symm
  -- the class of the loop
  have hcyc := isCycle_toRelativeChainComplex_circleChain_one ℤ (boundary 1 UnitAddCircle)
    (a := 0) (b := 1) (m := 1) (by norm_num)
  have hz := fun x : ↥(boundary 1 UnitAddCircle)ᶜ => span_map_cycleClass_circleChain ℤ x
  -- the two generators at the point `0`
  have hx₀ : (0 : UnitAddCircle) ∈ (boundary 1 UnitAddCircle)ᶜ := by
    rw [hBe, compl_empty]
    exact mem_univ _
  obtain ⟨Ψ, hΨ⟩ := isClosedManifold_unitAddCircle.exists_chart (0 : UnitAddCircle)
  obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ Ψ hΨ
    finrank_euclideanSpace_fin
  have h₁ := (span_singleton_eq_top_iff_bijective_smul hμ₀ _).1 (hz ⟨0, hx₀⟩)
  obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul h₁ _).1
    (LinearMap.span_singleton_apply_eq_top _ (hbij ⟨0, hx₀⟩).2 (μ.toFun ⟨0, hx₀⟩).span_eq_top)
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine ⟨_, Or.inl rfl, key _ ⟨0, hx₀⟩ hz ?_⟩
    rw [hu, Units.val_one]
    exact (@one_smul ℤ _ _ Module.toDistribMulAction.toMulAction _).symm
  · have e : cycleClass ℤ (relativeChainComplex ℤ (univ : Set UnitAddCircle)
          (boundary 1 UnitAddCircle) (subset_univ _)) 1
          (((toRelativeChainComplex ℤ (univ : Set UnitAddCircle) (boundary 1 UnitAddCircle)
            (subset_univ _)).f 1).hom (-circleChain ℤ ![0, 1])) =
        -cycleClass ℤ (relativeChainComplex ℤ (univ : Set UnitAddCircle)
          (boundary 1 UnitAddCircle) (subset_univ _)) 1
          (((toRelativeChainComplex ℤ (univ : Set UnitAddCircle) (boundary 1 UnitAddCircle)
            (subset_univ _)).f 1).hom (circleChain ℤ ![0, 1])) := by
      rw [map_neg]
      exact cycleClass_neg ℤ 1 _ hcyc
    have hneg : ∀ x : ↥(boundary 1 UnitAddCircle)ᶜ,
        (relativeHomology.map ℤ (ContinuousMap.id UnitAddCircle)
          (subset_univ (boundary 1 UnitAddCircle))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x) 1).hom
          (cycleClass ℤ (relativeChainComplex ℤ (univ : Set UnitAddCircle)
              (boundary 1 UnitAddCircle) (subset_univ _)) 1
            (((toRelativeChainComplex ℤ (univ : Set UnitAddCircle) (boundary 1 UnitAddCircle)
              (subset_univ _)).f 1).hom (-circleChain ℤ ![0, 1]))) =
        -(relativeHomology.map ℤ (ContinuousMap.id UnitAddCircle)
          (subset_univ (boundary 1 UnitAddCircle))
          (subset_univ ({(x : UnitAddCircle)}ᶜ : Set UnitAddCircle)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x) 1).hom
          (cycleClass ℤ (relativeChainComplex ℤ (univ : Set UnitAddCircle)
              (boundary 1 UnitAddCircle) (subset_univ _)) 1
            (((toRelativeChainComplex ℤ (univ : Set UnitAddCircle) (boundary 1 UnitAddCircle)
              (subset_univ _)).f 1).hom (circleChain ℤ ![0, 1]))) :=
      fun x => (congrArg _ e).trans (map_neg _ _)
    refine ⟨_, Or.inr rfl, key _ ⟨0, hx₀⟩ (fun x => ?_) ?_⟩
    · rw [hneg x, ← Set.neg_singleton, Submodule.span_neg]
      exact hz x
    · rw [hneg ⟨0, hx₀⟩, hu, Units.val_neg, Units.val_one, neg_one_smul ℤ]

end TopManifold
