/-
The real displacement of maps to the circle along singular chains.
-/
import Canon.Lemmas.SingularHomology.CircleCup
import Canon.Lemmas.SpineCalculus.Peripheral.Torus
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Displacements along chains

A map of a simplex to the circle lifts to the real line, and two lifts differ by a constant.  So
the difference of a lift at the ends of a singular 1-simplex, counted in turns, does not depend on
the lift; it is additive on chains and vanishes on boundaries.  Unlike the integral winding it is
read off from the ends of any lift of a segment.

## Main definitions

* `SpineCalculus.turns`: the displacement along a path on a simplex.
* `SpineCalculus.displacementOn`: the displacement on classes of chains in a surface.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology Simplicial Opposite CategoryTheory
open Topology

universe u

namespace SpineCalculus

/-- Two lifts of one map on a preconnected space differ by a constant. -/
theorem sub_eq_sub_of_lifts {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] (θ θ' : C(A, ℝ))
    (h : ∀ s, Circle.exp (θ s) = Circle.exp (θ' s)) (s s' : A) : θ s' - θ s = θ' s' - θ' s := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h s)
  have := Circle.isCoveringMap_exp.eq_of_comp_eq θ.continuous
    (θ'.continuous.add (continuous_const (y := (m : ℝ) * (2 * Real.pi))))
    (funext fun x => by
      show Circle.exp (θ x) = Circle.exp (θ' x + m * (2 * Real.pi))
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, h]) s hm
  rw [congrFun this s', congrFun this s]
  simp only [Pi.add_apply]
  ring

/-- The turns of a map of the 1-simplex to the circle: the difference of a lift at the ends. -/
def turns (f : C(stdSimplex ℝ (Fin 2), Circle)) : ℝ :=
  angleVariation f (stdSimplex.vertex 0) (stdSimplex.vertex 1) / (2 * Real.pi)

/-- The turns are read off from any lift. -/
theorem turns_eq (f : C(stdSimplex ℝ (Fin 2), Circle)) (θ : C(stdSimplex ℝ (Fin 2), ℝ))
    (h : ∀ s, Circle.exp (θ s) = f s) :
    turns f = (θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0)) / (2 * Real.pi) := by
  rw [turns, angleVariation_eq f θ.continuous h]

variable {M : Type u} [TopologicalSpace M] {S : Set M}

/-- A simplex in `S` as a map to `S`. -/
def intoSurface {n : ℕ} (e : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌)
    (h : ∀ z, SingularSimplex.toMap e z ∈ S) : C(stdSimplex ℝ (Fin (n + 1)), S) :=
  ⟨fun z => ⟨SingularSimplex.toMap e z, h z⟩, (SingularSimplex.toMap e).continuous.subtype_mk h⟩

open Classical in
/-- The displacement of a map of `S` to the circle along the simplices that lie in `S`. -/
def displacementAlong (S : Set M) (ℓ : C(S, Circle)) : singularChain M 1 →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ fun e =>
    if h : ∀ z, SingularSimplex.toMap e z ∈ S then turns (ℓ.comp (intoSurface e h)) else 0

/-- The displacement along one simplex in `S`. -/
theorem displacementAlong_single (ℓ : C(S, Circle)) (e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌)
    (h : ∀ z, SingularSimplex.toMap e z ∈ S) :
    displacementAlong S ℓ (Finsupp.single e 1) = turns (ℓ.comp (intoSurface e h)) := by
  simp [displacementAlong, h]

/-- The displacement kills the boundaries in `S`. -/
theorem displacementAlong_boundariesIn (ℓ : C(S, Circle)) :
    boundariesIn S ≤ LinearMap.ker (displacementAlong S ℓ) := by
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, mem_singularChainsIn_iff] at hc
  rw [LinearMap.mem_ker, ← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [← Finsupp.smul_single_one e (c e), map_smul, map_smul]
  refine smul_eq_zero_of_right _ ?_
  have hS := hc e he
  rw [singularChainBoundary_single_succ, Fin.sum_univ_three]
  obtain ⟨θ, hθ⟩ := exists_lift_stdSimplex (ℓ.comp (intoSurface e hS))
  have hface : ∀ i : Fin 3,
      displacementAlong S ℓ (Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).δ i e) 1) =
        (θ (stdSimplex.vertex (i.succAbove 1)) - θ (stdSimplex.vertex (i.succAbove 0))) /
          (2 * Real.pi) := fun i => by
    have hd : ∀ z, SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of M)).δ i e) z =
        SingularSimplex.toMap e (stdSimplex.map i.succAbove z) := fun z => by
      conv_lhs => rw [← SingularSimplex.ofMap_toMap e, SingularSimplex.δ_ofMap,
        SingularSimplex.toMap_ofMap]
      rfl
    rw [displacementAlong_single ℓ _ fun z => (hd z).symm ▸ hS _,
      turns_eq _ (θ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) fun z => ?_]
    · simp [stdSimplex.map_vertex]
    · exact (hθ _).trans (congrArg ℓ (Subtype.ext (hd z).symm))
  simp only [map_add, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    even_two.neg_one_pow, one_smul, neg_smul, map_neg, hface]
  rw [show (0 : Fin 3).succAbove 1 = 2 by decide, show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (1 : Fin 3).succAbove 1 = 2 by decide, show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 1 = 1 by decide, show (2 : Fin 3).succAbove 0 = 0 by decide]
  ring

/-- The displacement on classes. -/
def displacementOn (ℓ : C(S, Circle)) : singularChain M 1 ⧸ boundariesIn S →ₗ[ℤ] ℝ :=
  (boundariesIn S).liftQ (displacementAlong S ℓ) (displacementAlong_boundariesIn ℓ)

/-- The displacement of the class of a simplex in `S`, from a lift. -/
theorem displacementOn_single (ℓ : C(S, Circle)) (e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌)
    (h : ∀ z, SingularSimplex.toMap e z ∈ S) (θ : C(stdSimplex ℝ (Fin 2), ℝ))
    (hθ : ∀ s, Circle.exp (θ s) = ℓ ⟨SingularSimplex.toMap e s, h s⟩) :
    displacementOn ℓ (chainClass S (Finsupp.single e 1)) =
      (θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0)) / (2 * Real.pi) :=
  (displacementAlong_single ℓ e h).trans (turns_eq _ θ hθ)

variable [T2Space M] {r : ℕ} {e : Fin r → Circle × Circle → M}

/-- Coordinates on a union of embedded tori: `ℓ (i, false)` and `ℓ (i, true)` are the two factors
on the `i`-th torus, and `1` on the others. -/
structure IsTorusCoordinates (e : Fin r → Circle × Circle → M)
    (ℓ : Fin r × Bool → C(S, Circle)) : Prop where
  mem : ∀ i w, e i w ∈ S
  apply_self : ∀ i b w, ℓ (i, b) ⟨e i w, mem i w⟩ = if b then w.2 else w.1
  apply_of_ne : ∀ i j b w, j ≠ i → ℓ (i, b) ⟨e j w, mem j w⟩ = 1

/-- A union of embedded tori has coordinates. -/
theorem exists_isTorusCoordinates (he : ∀ i, IsEmbedding (e i))
    (hd : Pairwise (Function.onFun Disjoint fun i => Set.range (e i)))
    (hu : ⋃ i, Set.range (e i) = S) :
    ∃ ℓ : Fin r × Bool → C(S, Circle), IsTorusCoordinates e ℓ := by
  choose ℓ hℓ hℓ' using fun k : Fin r × Bool => exists_coordinate he hd hu k.1
    (if k.2 then (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle))
      else ⟨Prod.fst, continuous_fst⟩)
  refine ⟨ℓ, fun i w => hu.le (Set.mem_iUnion.2 ⟨i, w, rfl⟩), fun i b w => ?_,
    fun i j b w hji => hℓ' (i, b) j hji w _⟩
  refine (hℓ (i, b) w _).trans ?_
  cases b <;> rfl

variable {ℓ : Fin r × Bool → C(S, Circle)}

/-- The displacements in all the coordinates. -/
def displacementVec (ℓ : Fin r × Bool → C(S, Circle)) :
    singularChain M 1 ⧸ boundariesIn S →ₗ[ℤ] Fin r × Bool → ℝ :=
  LinearMap.pi fun k => displacementOn (ℓ k)

omit [T2Space M] in
/-- The displacement of a simplex in the `i`-th torus, from a lift to the plane. -/
theorem displacementVec_single (hℓ : IsTorusCoordinates e ℓ) {i : Fin r}
    {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌} (v : C(stdSimplex ℝ (Fin 2), ℝ × ℝ))
    (hv : ∀ s, SingularSimplex.toMap σ s =
      e i (Circle.exp (2 * Real.pi * (v s).1), Circle.exp (2 * Real.pi * (v s).2))) :
    displacementVec ℓ (chainClass S (Finsupp.single σ 1)) = fun k : Fin r × Bool =>
      if k.1 = i then if k.2 then (v (stdSimplex.vertex 1)).2 - (v (stdSimplex.vertex 0)).2
        else (v (stdSimplex.vertex 1)).1 - (v (stdSimplex.vertex 0)).1
      else 0 := by
  have hS : ∀ s, SingularSimplex.toMap σ s ∈ S := fun s => (hv s).symm ▸ hℓ.mem i _
  have hval : ∀ (k : Fin r × Bool) s, ℓ k ⟨SingularSimplex.toMap σ s, hS s⟩ =
      ℓ k ⟨_, hℓ.mem i (Circle.exp (2 * Real.pi * (v s).1), Circle.exp (2 * Real.pi * (v s).2))⟩ :=
    fun k s => congrArg (ℓ k) (Subtype.ext (hv s))
  funext k
  obtain ⟨j, b⟩ := k
  rw [displacementVec, LinearMap.pi_apply]
  rcases eq_or_ne j i with rfl | hji
  · refine (displacementOn_single (ℓ (j, b)) σ hS
      ⟨fun s => 2 * Real.pi * (if b then (v s).2 else (v s).1), ?_⟩ fun s => ?_).trans ?_
    · cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    · rw [hval, hℓ.apply_self]
      cases b <;> rfl
    · have hpi := Real.two_pi_pos.ne'
      cases b <;> simp <;> field_simp
  · rw [displacementOn_single (ℓ (j, b)) σ hS (ContinuousMap.const _ 0) fun s => ?_]
    · simp [hji]
    · rw [hval, hℓ.apply_of_ne j i b _ hji.symm]
      simp

omit [T2Space M] in
/-- The coordinate loops have the unit vectors as displacements. -/
theorem exists_loop_displacementVec (hℓ : IsTorusCoordinates e ℓ) (he : ∀ i, Continuous (e i))
    (k : Fin r × Bool) :
    ∃ c ∈ singularChainsIn M S 1, singularChainBoundary M 1 c = 0 ∧
      displacementVec ℓ (chainClass S c) = Pi.single k 1 := by
  let v : C(stdSimplex ℝ (Fin 2), ℝ × ℝ) :=
    ⟨fun s => if k.2 then (0, s 1) else (s 1, 0), by
      have hc : Continuous fun s : stdSimplex ℝ (Fin 2) => s 1 :=
        (continuous_apply 1).comp continuous_subtype_val
      exact Continuous.if_const _ (continuous_const.prodMk hc) (hc.prodMk continuous_const)⟩
  let σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ := SingularSimplex.ofMap
    ⟨fun s => e k.1 (Circle.exp (2 * Real.pi * (v s).1), Circle.exp (2 * Real.pi * (v s).2)),
      (he k.1).comp (by fun_prop)⟩
  refine ⟨Finsupp.single σ 1, single_mem_singularChainsIn_of_forall_mem _ (fun s => ?_) 1, ?_, ?_⟩
  · rw [SingularSimplex.toMap_ofMap]
    exact hℓ.mem _ _
  · rw [singularChainBoundary_single_one, sub_eq_zero]
    refine congrArg (fun p : M => Finsupp.single (SingularSimplex.vertexAt p) (1 : ℤ)) ?_
    simp only [σ, SingularSimplex.toMap_ofMap]
    refine congrArg (e k.1) ?_
    cases hb : k.2 <;> simp [v, hb]
  · rw [displacementVec_single hℓ v fun s => by rw [SingularSimplex.toMap_ofMap]; rfl]
    funext l
    obtain ⟨i, b⟩ := l
    obtain ⟨j, c⟩ := k
    rcases eq_or_ne i j with rfl | hij
    · cases b <;> cases c <;> simp [v]
    · simp [hij]

/-- **The displacements tell classes apart**, when the surface is a union of tori. -/
theorem displacementVec_fluxClass_injective {T : GluedTetrahedra M} (hT : T.IsTorusCusped)
    (hS : T.truncationSurface = S) (he : ∀ i, IsEmbedding (e i))
    (hu : ⋃ i, Set.range (e i) = S) (hℓ : IsTorusCoordinates e ℓ) :
    Function.Injective fun x => displacementVec ℓ (fluxClass hT.1 hS x) := by
  classical
  subst hS
  obtain ⟨μ, lam, -, hbij⟩ := hT.exists_isPeripheralBasis
  let gen : T.Cusp × Bool → T.PeripheralHomology := fun q =>
    if q.2 then (lam q.1).homologyClass else (μ q.1).homologyClass
  let w : T.Cusp × Bool → Fin r × Bool → ℝ := fun q =>
    displacementVec ℓ (fluxClass hT.1 rfl (gen q))
  have hexp : ∀ c : T.Cusp → ℤ × ℤ, displacementVec ℓ (fluxClass hT.1 rfl
      (∑ h, ((c h).1 • (μ h).homologyClass + (c h).2 • (lam h).homologyClass))) =
      ∑ q : T.Cusp × Bool, ((if q.2 then (c q.1).2 else (c q.1).1 : ℤ) : ℝ) • w q := fun c => by
    rw [map_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_bool, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, add_comm]
    rfl
  have hspan : (⊤ : Submodule ℝ (Fin r × Bool → ℝ)) ≤ Submodule.span ℝ (Set.range w) := by
    rw [← (Pi.basisFun ℝ (Fin r × Bool)).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨c, hc, hc0, hck⟩ := exists_loop_displacementVec hℓ (fun i => (he i).continuous) k
    obtain ⟨φ, hφ⟩ := exists_peripheralCycle_chainClass_eq hT.1.1 hc hc0
    obtain ⟨u, hu'⟩ := hbij.2 (QuotientAddGroup.mk φ)
    rw [SetLike.mem_coe, Pi.basisFun_apply, ← hck, ← hφ, ← fluxClass_mk hT.1 rfl,
      show QuotientAddGroup.mk φ = _ from hu'.symm, hexp]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  have hcard : Fintype.card (T.Cusp × Bool) = Module.finrank ℝ (Fin r × Bool → ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (card_cusp_le hT.1.1 he hu)
    · have := finrank_range_le_card (R := ℝ) w
      rwa [Set.finrank, top_le_iff.1 hspan, finrank_top] at this
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard
  intro x y hxy
  obtain ⟨u, rfl⟩ := hbij.2 x
  obtain ⟨u', rfl⟩ := hbij.2 y
  suffices u = u' by rw [this]
  funext h
  have := Fintype.linearIndependent_iff.1 hli
    (fun q => ((if q.2 then (u q.1).2 else (u q.1).1 : ℤ) : ℝ) -
      ((if q.2 then (u' q.1).2 else (u' q.1).1 : ℤ) : ℝ)) (by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hexp]
      exact sub_eq_zero.2 hxy)
  exact Prod.ext (by simpa [sub_eq_zero] using this (h, false))
    (by simpa [sub_eq_zero] using this (h, true))

end SpineCalculus

end
