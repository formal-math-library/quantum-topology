import Canon.Lemmas.WFoam.StrandMap.FoldTrees
import Canon.Lemmas.WFoam.Translate.Solution
import Canon.Lemmas.KashiwaraVergne.DufloDegreeTwo

/-!
# The fold of the vertex series

In Bar-Natan–Dancso II, Theorem 4.27, the value on the noose is the vertex series with its two
branches joined by a loop. For a solution `u = (y / 2, 0) + ⋯` with Duflo function `a` this fold
is `exp (ι a₊(x) - t / 2)`, for the even part `a₊` of `a` and the short arrow `t`: the trees of
degree at least two fold to zero, and the wheels `c(x) + c(y) - c(ch(y, x))`, `c = a / 2`, to
`c(-x) + c(x)`.

## Main results

* `WFoamB.ArrowAlgebra.foldSeries`: the fold of series.
* `WFoamB.ArrowAlgebra.foldSeries_eq_of_isVertexSeries`: the fold of a normalised vertex series.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

namespace ArrowAlgebra

open StrandWords

variable (K : Type*) [Field K] [CharZero K]

theorem fold_mem_degreePart (d : ℕ) (x : ArrowAlgebra K 2) (hx : x ∈ degreePart K 2 d) :
    fold K x ∈ degreePart K 1 d :=
  reword_mem_degreePart isRewiring_foldRewire d (switchStrands_mem_degreePart _ d x hx)

/-- The fold of series. -/
noncomputable def foldSeries : Series K 2 →ₐ[K] Series K 1 :=
  GradedCompletion.map (fold K) (fold_mem_degreePart K)

variable {K}

theorem component_foldSeries (X : Series K 2) (d : ℕ) :
    component (degreePart K 1) d (foldSeries K X) = fold K (component (degreePart K 2) d X) :=
  GradedCompletion.component_map _ _ d X

/-- The fold of a sum of wheels. -/
theorem foldSeries_wheelSum (f : Ass K (Fin 2)) :
    foldSeries K (wheelsOfTr (tr.mk f)) =
      wheelsOfTr (tr.mk (subst ![-Ass.gen (0 : Fin 1), Ass.gen 0] f)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_foldSeries, component_wheelSum, component_wheelSum, fold_wheelMap]
  refine congrArg (wheelMap K) ?_
  have e : (![-Ass.gen (0 : Fin 1), Ass.gen 0] : Fin 2 → Ass K (Fin 1)) =
      fun i => FreeAlgebra.lift K (Ass.gen : Fin 1 → Ass K (Fin 1))
        ((![-FreeAlgebra.ι K 0, FreeAlgebra.ι K 0] : Fin 2 → FreeAlgebra K (Fin 1)) i) := by
    funext i
    fin_cases i <;> simp
  rw [e]
  refine (Ass.component_subst_lift_gen (fun i => ?_) f d).symm
  fin_cases i
  · exact neg_mem (FreeAlgebra.ι_mem_gradedPart_one 0)
  · exact FreeAlgebra.ι_mem_gradedPart_one 0

/-- The fold of the trees of a normalised derivation is half the short arrow with a minus
sign. -/
theorem foldSeries_treeSeries {a : Fin 2 → Ass K (Fin 2)} (ha : ∀ k, a k ∈ lie K (Fin 2))
    (h0 : component (gradedPart K (Fin 2)) 1 (a 0) = 0)
    (h1 : component (gradedPart K (Fin 2)) 1 (a 1) = (1 / 2 : K) • FreeAlgebra.ι K 0) :
    foldSeries K (treeSeries a) = -((1 / 2 : K) • treeSeries (fun _ : Fin 1 => Ass.gen 0)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_foldSeries, component_treeSeries, map_neg, map_smul, component_treeSeries,
    Fin.sum_univ_one, map_sum, Fin.sum_univ_two]
  have hg : ∀ k, component (gradedPart K (Fin 1)) k (Ass.gen (0 : Fin 1)) =
      if k = 1 then FreeAlgebra.ι K 0 else 0 := fun k => by
    have h := component_lift_gen_of_mem (FreeAlgebra.ι_mem_gradedPart_one (K := K) (0 : Fin 1)) k
    rwa [FreeAlgebra.lift_ι_apply] at h
  rw [hg]
  by_cases hd : d = 1
  · subst hd
    obtain ⟨M, hM⟩ := fold_treeMap (K := K) 1
    have hσ : foldLetters K (FreeAlgebra.ι K (0 : Fin 2)) =
        foldLetters K (-FreeAlgebra.ι K (1 : Fin 2)) := by
      simp [foldLetters]
    have e : fold K (treeMap K (1 : Fin 2) (FreeAlgebra.ι K 0)) =
        -treeMap K (0 : Fin 1) (FreeAlgebra.ι K 0) := by
      rw [hM, hσ, ← hM, map_neg, map_neg]
      congr 1
      have h := fold_placeHom_one (treeMap K (0 : Fin 1) (FreeAlgebra.ι K 0))
      rwa [placeHom_treeMap (Function.injective_of_subsingleton _), renameLetters,
        FreeAlgebra.lift_ι_apply] at h
    rw [h0, h1, map_zero, map_zero, zero_add, map_smul, map_smul, e, smul_neg, if_pos rfl]
  · rw [if_neg hd, map_zero, smul_zero, neg_zero]
    rw [fold_treeMap_eq_zero hd (KV.mem_lie_iff.1 (ha 0) d) (component_mem d _) 0,
      fold_treeMap_eq_zero hd (KV.mem_lie_iff.1 (ha 1) d) (component_mem d _) 1,
      add_zero]

omit [CharZero K] in
/-- A series in the series `s x` has the terms `s ^ k c_k x ^ k`. -/
theorem component_evalSeries_smul_gen (c : PowerSeries K) (s : K) (k : ℕ) :
    component (gradedPart K (Fin 1)) k (evalSeries c (s • Ass.gen (0 : Fin 1))) =
      (s ^ k * PowerSeries.coeff k c) • FreeAlgebra.ι K (0 : Fin 1) ^ k := by
  have hmem : ∀ m, FreeAlgebra.ι K (0 : Fin 1) ^ m ∈ gradedPart K (Fin 1) m := fun m => by
    simpa using SetLike.pow_mem_graded m (FreeAlgebra.ι_mem_gradedPart_one (0 : Fin 1))
  have hg : ∀ m, (s • Ass.gen 0 : Ass K (Fin 1)) ^ m =
      s ^ m • FreeAlgebra.lift K Ass.gen (FreeAlgebra.ι K (0 : Fin 1) ^ m) := fun m => by
    rw [map_pow, FreeAlgebra.lift_ι_apply, smul_pow]
  rw [evalSeries, component_sum, Finset.sum_eq_single k]
  · rw [map_smul, hg, map_smul, component_lift_gen_of_mem (hmem k), if_pos rfl, smul_smul,
      mul_comm]
  · intro m _ hm
    rw [map_smul, hg, map_smul, component_lift_gen_of_mem (hmem m), if_neg (Ne.symm hm),
      smul_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_range.2 k.lt_succ_self) h

/-- The even part of a power series. -/
noncomputable def evenPart (a : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun k => if Even k then PowerSeries.coeff k a else 0

theorem wheelSum_evalSeries_half_add (a : PowerSeries K) :
    (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (-Ass.gen (0 : Fin 1)) +
      evalSeries ((2 : K)⁻¹ • a) (Ass.gen 0))) : Series K 1) =
      wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen 0))) := by
  refine wheelSum_mk_congr fun k _ => ?_
  rw [map_add, ← neg_one_smul K (Ass.gen (0 : Fin 1)), component_evalSeries_smul_gen,
    component_evalSeries_gen, component_evalSeries_gen, ← add_smul]
  congr 1
  rw [evenPart, PowerSeries.coeff_mk, map_smul, smul_eq_mul]
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, if_pos he]
    ring
  · rw [ho.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 ho)]
    ring

/-- **The fold of the series of a vertex** with normalised derivation. -/
theorem foldSeries_eq_of_isVertexSeries {u : tder K 2} (hu : IsSolution u) {a : PowerSeries K}
    (ha : IsDufloFunction u a)
    (h1 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0)
    {b : tr K (Fin 2)} {D : tder K 2}
    (hD : (D : Fin 2 → Ass K (Fin 2)) = ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2)))
    (hV : IsVertexSeries (exp (wheelsOfTr b + upper D 0))) :
    foldSeries K (exp (wheelsOfTr b + upper D 0)) =
      exp (wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1))))) *
        exp (-((1 / 2 : K) • treeSeries (fun _ : Fin 1 => Ass.gen 0))) := by
  obtain ⟨D', b₀, hD', hc, h4, hj, hb⟩ := vertex_equations_of_isDufloFunction hu ha (two_ne_zero' K)
  obtain rfl : D = D' := Subtype.ext (hD.trans hD'.symm)
  have hl : ∀ k, (D : Fin 2 → Ass K (Fin 2)) k ∈ lie K (Fin 2) := fun k =>
    (KV.mem_tder_iff.1 D.2 k).1
  obtain ⟨b', e⟩ := exists_exp_wheelSum_add_upper D b₀
  rw [← treeSeries_coe] at e
  have h0 : IsVertexSeries (exp (wheelsOfTr b' + upper D 0)) := by
    rw [← treeSeries_coe, e]
    exact (isVertexSeries_iff hl b₀).2 ⟨h4, by rw [hj, sub_self, map_zero]⟩
  rw [eq_of_isVertexSeries hV h0, ← treeSeries_coe, e, map_mul,
    show foldSeries K (exp (wheelsOfTr b₀)) = exp (foldSeries K (wheelsOfTr b₀)) from
      GradedCompletion.map_exp _ _ _,
    show foldSeries K (exp (treeSeries (D : Fin 2 → Ass K (Fin 2)))) =
      exp (foldSeries K (treeSeries (D : Fin 2 → Ass K (Fin 2)))) from
      GradedCompletion.map_exp _ _ _]
  have hgen : ∀ k : Fin 2, coeff [] (Ass.gen k : Ass K (Fin 2)) = 0 := fun k => by
    simp [coeff_gen]
  -- the wheels
  set c := (2 : K)⁻¹ • a
  set σ : Fin 2 → Ass K (Fin 1) := ![-Ass.gen 0, Ass.gen 0]
  have hσ : ∀ i, coeff [] (σ i) = 0 := Fin.forall_fin_two.2 ⟨by simp [σ, coeff_gen],
    by simp [σ, coeff_gen]⟩
  have hw : foldSeries K (wheelsOfTr b₀) =
      wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1)))) := by
    rw [hb, foldSeries_wheelSum, map_sub, map_add,
      map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_subst σ) c (hgen 0),
      map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_subst σ) c (hgen 1),
      map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_subst σ) c (coeff_nil_ch _ _),
      (isFilteredAlgHom_subst σ).map_ch (hgen 1) (hgen 0),
      subst_gen_of_coeff_nil (b := σ) (x := 0) (hσ 0),
      subst_gen_of_coeff_nil (b := σ) (x := 1) (hσ 1)]
    have hch : ch (σ 1) (σ 0) = 0 := by
      rw [ch_of_commute (hσ 1) (hσ 0) (Commute.refl (Ass.gen (0 : Fin 1) : Ass K (Fin 1))).neg_right, show σ 1 + σ 0 = 0 by simp [σ]]
    have h0 : evalSeries c (0 : Ass K (Fin 1)) = 0 := by
      have := component_evalSeries_smul_gen c (0 : K)
      rw [zero_smul] at this
      refine GradedCompletion.ext fun k => ?_
      rw [this k, map_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [PowerSeries.X_pow_dvd_iff.1 hc 0 (by norm_num), mul_zero, zero_smul]
      · rw [zero_pow hk.ne', zero_mul, zero_smul]
    rw [hch, h0, sub_zero]
    exact wheelSum_evalSeries_half_add a
  -- the trees
  have hcomp : ∀ (k l : Fin 2), (![some 1, some 0] : Fin 2 → Option (Fin 2)) k = some l →
      component (gradedPart K (Fin 2)) 1 ((D : Fin 2 → Ass K (Fin 2)) k) =
        renameLetters K ![1, 0] (component (gradedPart K (Fin 2)) 1
          ((u : Fin 2 → Ass K (Fin 2)) l)) := by
    intro k l h
    rw [hD, ins_apply_of_eq_some _ h, strandSum_one_zero,
      show (![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) = fun i => FreeAlgebra.lift K
        (Ass.gen : Fin 2 → Ass K (Fin 2)) (FreeAlgebra.ι K ((![1, 0] : Fin 2 → Fin 2) i)) from
        funext fun i => by fin_cases i <;> simp]
    exact Ass.component_subst_lift_gen (fun i => FreeAlgebra.ι_mem_gradedPart_one _) _ 1
  have hu0 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 0) =
      (1 / 2 : K) • FreeAlgebra.ι K 1 := by
    have hd := coeff_sub_coeff_of_tanExp_add_eq_ch hu.1
    have h10 : coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1) = 0 := by
      rw [coeff_eq_repr_component, List.length_singleton, h1, map_zero, Finsupp.zero_apply]
    rw [h10, sub_zero] at hd
    have e : FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [1]) =
        FreeAlgebra.ι K 1 := by
      simp [FreeAlgebra.basisFreeMonoid_apply]
    classical
    refine (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr.injective (Finsupp.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
    rw [← e, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hv : v.length = 1
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hv
      have he := coeff_eq_repr_component [i] ((u : Fin 2 → Ass K (Fin 2)) 0)
      rw [List.length_singleton] at he
      rw [← he]
      fin_cases i
      · have : (FreeMonoid.of (1 : Fin 2)) ≠ FreeMonoid.of 0 := fun h =>
          Fin.zero_ne_one (FreeMonoid.of_injective h).symm
        simpa [if_neg this] using (KV.mem_tder_iff.1 u.2 0).2
      · simpa using hd
    · rw [FreeAlgebra.repr_eq_zero_of_mem_gradedPart (component_mem 1 _)
          (show (FreeMonoid.ofList v).length ≠ 1 from hv),
        if_neg fun h => hv (by rw [← FreeMonoid.ofList.injective h]; rfl), smul_zero]
  rw [hw, foldSeries_treeSeries hl (by rw [hcomp 0 1 rfl, h1, map_zero])
    (by rw [hcomp 1 0 rfl, hu0, map_smul, renameLetters, FreeAlgebra.lift_ι_apply]; rfl)]

end ArrowAlgebra

end WFoamB
