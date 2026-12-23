/-
The products at two colliding points joined by several edges.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairIdentity
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.TwoPointLimit

/-!
# Several edges between two colliding points

The limit of the product at two colliding interior points is the product of the two coefficients
and of one form of degree `n` for each edge, on a space of dimension `2 n + 1`.  So it vanishes
for three edges if `n ≥ 2`, and, for odd `n`, as soon as two edges have the same head.  It is
integrable over the direction on any vectors, so that the sums over numberings may be taken under
the integral.

## Main definitions

* `QuantisationTheory.BVBFV.edgePairValue`: the product, as a function of the coefficients.
* `QuantisationTheory.BVBFV.edgePairFace`: its integral over the sphere of directions.

## Main results

* `QuantisationTheory.BVBFV.integrable_edgePairValue`: it is integrable.
* `QuantisationTheory.BVBFV.pairSum_edgePairValue_parallel_eq_zero`: **the sum of parallel pairs
  vanishes at each direction.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- A product with a vanishing tail vanishes. -/
theorem wedgeValue_append_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : List (HomForm V)) {B : List (HomForm V)}
    (hB : ∀ (M : ℕ) (z : Fin M → V), wedgeValue B z = 0) {N : ℕ} (z : Fin N → V) :
    wedgeValue (A ++ B) z = 0 := by
  induction A generalizing N with
  | nil => exact hB N z
  | cons a A ih =>
    rw [List.cons_append,
      wedgeValue_cons_congr a rfl (c := 0) (fun M w => (ih w).trans (zero_mul _).symm) z, zero_mul]

/-- A product of degree above the dimension vanishes. -/
theorem wedgeValue_eq_zero_of_finrank_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : List (HomForm V)} (h : finrank ℝ V < degreeSum L)
    {N : ℕ} (z : Fin N → V) : wedgeValue L z = 0 := by
  by_cases hN : degreeSum L = N
  swap
  · exact wedgeValue_of_degreeSum_ne hN z
  rw [← wedgeForm_apply]
  refine (wedgeForm N L).toAlternatingMap.map_linearDependent z fun hli => ?_
  have := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

/-- A product with a repeated factor of odd degree vanishes. -/
theorem wedgeValue_eq_zero_of_repeated {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : J → HomForm V) {L : List J} (hL : L.Nodup) {a b : J} (ha : a ∈ L) (hb : b ∈ L)
    (hne : a ≠ b) (hab : F a = F b) (hodd : Odd (F a).1) {N : ℕ} (z : Fin N → V) :
    wedgeValue (L.map F) z = 0 := by
  classical
  have hperm : L.Perm (a :: b :: (L.erase a).erase b) :=
    (List.perm_cons_erase ha).trans
      (List.Perm.cons a (List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).2 hb)))
  have hkey : (L.map fun j => L.idxOf j).Nodup :=
    List.Nodup.map_on (fun x hx y _ h => (List.idxOf_inj hx).1 h) hL
  have h := wedgeValue_perm F hperm hkey z
  have h2 : ∀ l : List (HomForm V), wedgeValue (F a :: F a :: l) z = 0 := fun l => by
    have hs := wedgeValue_swap (F a) (F a) l z
    rw [(hodd.mul hodd).neg_one_pow] at hs
    linarith
  simp only [List.map_cons, ← hab, h2, mul_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (signValue_mul_self _) (by rw [h]; norm_num)
  · exact h

variable {n : ℕ}

/-- The space of the base point and the direction has dimension `2 n + 1`. -/
theorem finrank_interiorSpace_zero (n : ℕ) : finrank ℝ (InteriorSpace n 0) = 2 * n + 1 := by
  simp [InteriorSpace, ConfigurationVector, Module.finrank_pi_fintype]
  omega

/-- The product of two coefficients and the edge forms at a direction. -/
def edgePairValue
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (es : List (Fin (0 + 2) × Fin (0 + 2))) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (ε : ℝ) (u : ConfigurationVector n 0 1) (a b : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  wedgeValue ([a, b].map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1))) ++
    es.map (interiorEdgeForm α ε u))
    (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i))

/-- Its integral over the sphere of directions. -/
def edgePairFace
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (es : List (Fin (0 + 2) × Fin (0 + 2))) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (a b : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  (∫ u, edgePairValue α es v 1 u a b) - ∫ u, edgePairValue α es v (-1) u a b

variable {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {q : ℕ} {v : Fin q → EuclideanSpace ℝ (Fin (n + 1))}

/-- The product is graded symmetric in the coefficients. -/
theorem edgePairValue_comm (es : List (Fin (0 + 2) × Fin (0 + 2))) (ε : ℝ)
    (u : ConfigurationVector n 0 1) (a b : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) :
    edgePairValue α es v ε u b a = (-1) ^ (a.1 * b.1) * edgePairValue α es v ε u a b := by
  rw [Nat.mul_comm]
  exact wedgeValue_swap (b.comp _) (a.comp _) _ _

/-- The integral is graded symmetric in the coefficients. -/
theorem edgePairFace_comm (es : List (Fin (0 + 2) × Fin (0 + 2)))
    (a b : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) :
    edgePairFace α es v b a = (-1) ^ (a.1 * b.1) * edgePairFace α es v a b := by
  simp only [edgePairFace, edgePairValue_comm (a := a) (b := b), integral_const_mul, mul_sub]

/-- Two edges with the same head and tail give nothing for odd `n`. -/
theorem edgePairValue_replicate_eq_zero (hn : Odd n) (e : Fin (0 + 2) × Fin (0 + 2)) (ε : ℝ)
    (u : ConfigurationVector n 0 1) (a b : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) :
    edgePairValue α [e, e] v ε u a b = 0 :=
  wedgeValue_append_eq_zero _ (fun _ z =>
    wedgeValue_eq_zero_of_repeated (fun _ : Fin 2 => interiorEdgeForm α ε u e) (L := [0, 1])
      (by simp) (a := 0) (b := 1) (by simp) (by simp) (by simp) rfl hn z) _

section Sums

variable {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}

open Classical in
/-- **Parallel pairs sum to zero at each direction.** -/
theorem pairSum_edgePairValue_parallel_eq_zero (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (w : List (ι ⊕ ι)) (x : P.M) (es : List (Fin (0 + 2) × Fin (0 + 2))) (ε : ℝ)
    (u : ConfigurationVector n 0 1) :
    pairSum V G w.get x (edgePairValue α es v ε u)
      (fun {_} π => HasPattern ![0, 1, 0, 1] π) = 0 := by
  let c : (Σ τ : Fin (0 + 2) → V.Monomial, PairSlot V G τ ≃ Fin (4 + w.length)) → ℝ := fun z =>
    if IsPairNumbering w.get z.2 ∧ HasPattern ![0, 1, 0, 1] z.2 then
      signValue (pairNumberingSign z.2) else 0
  have key := sum_wedgeValue_append_eq_zero (Finset.univ.sigma fun _ => Finset.univ) c
    (fun z => [V.coeffAt (z.1 0) x, V.coeffAt (z.1 1) x].map
      (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1)))) (fun d v' => ?_)
    (es.map (interiorEdgeForm α ε u))
    (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i))
  · rw [Finset.sum_sigma] at key
    refine Eq.trans ?_ key
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun π _ => ?_
    simp only [c, ite_mul, zero_mul]
    rfl
  · refine Eq.trans ?_ (pairSum_parallel_eq_zero (G := G) hcme hV w x
      (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1) ∘ v'))
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun π _ => ?_
    simp only [c, ite_mul, zero_mul, wedgeValue_map_comp]

end Sums

section Integrable

variable {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

open Classical in
/-- **The product is integrable over the directions**, on all vectors. -/
theorem integrable_edgePairValue (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    {p : P.M} (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (hα : IsEdgeLimit G p α)
    {τ'' : Fin (0 + 2) → V.Monomial}
    {Q : HalfEdge V G τ'' ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ'' ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ'' ([] : List (G.variables ι).Point) Q)
    (ends : HalfEdge V G τ'' ([] : List (G.variables ι).Point) → Fin (0 + 2) × Fin (0 + 2))
    (hends : ∀ g ∈ (insertionList V G τ'' ([] : List (G.variables ι).Point)).filter
      (isInternalHead Q), (ends g).1 ≠ (ends g).2 ∧ ∃ a b, g = Sum.inl ⟨(ends g).1, a⟩ ∧
        Q g = some (Sum.inl ⟨(ends g).2, b⟩))
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) {ε : ℝ} (hε : ε ≠ 0) :
    Integrable fun u => edgePairValue α
      (((insertionList V G τ'' ([] : List (G.variables ι).Point)).filter (isInternalHead Q)).map
        ends) v ε u (V.coeffAt (τ'' 0) p) (V.coeffAt (τ'' 1) p) := by
  set es := ((insertionList V G τ'' ([] : List (G.variables ι).Point)).filter
    (isInternalHead Q)).map ends
  set bs := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have hbasis : ∀ i : Fin q → Fin (n + 1), Integrable fun u =>
      edgePairValue α es (fun a => bs (i a)) ε u (V.coeffAt (τ'' 0) p) (V.coeffAt (τ'' 1) p) := by
    intro i
    have h := integrableOn_hiddenFace hincl heta hQ hp ε i
    rw [interiorDomain_two_eq_univ hε, integrableOn_univ] at h
    refine h.congr (Eventually.of_forall fun u => ?_)
    show (limUnder _ _) = _
    rw [limUnder_hiddenFaceIntegrand_two hp hα ends hends _ hε u]
    simp only [edgePairValue, es, List.map_map, Function.comp_def]
    rfl
  have hexp : ∀ u, edgePairValue α es v ε u (V.coeffAt (τ'' 0) p) (V.coeffAt (τ'' 1) p) =
      ∑ i : Fin q → Fin (n + 1), (∏ a, bs.repr (v a) (i a)) *
        edgePairValue α es (fun a => bs (i a)) ε u (V.coeffAt (τ'' 0) p) (V.coeffAt (τ'' 1) p) := by
    intro u
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
      ([V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p].map
        (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1))) ++
          es.map (interiorEdgeForm α ε u)) (q + (0 * (n + 1) + 1 * n))
    let fr : Fin (0 * (n + 1) + 1 * n) → InteriorSpace n 0 := fun i => (0, interiorFrame n 0 i)
    let atFrame : MultilinearMap ℝ (fun _ : Fin (0 * (n + 1) + 1 * n) => InteriorSpace n 0) ℝ →ₗ[ℝ]
        ℝ :=
      { toFun := fun f => f fr
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let M := atFrame.compMultilinearMap
        (((Ω.toMultilinearMap.domDomCongr finSumFinEquiv.symm).currySum).compLinearMap fun _ =>
          LinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + 1))) (ConfigurationVector n 0 1))
    have hM : ∀ v' : Fin q → EuclideanSpace ℝ (Fin (n + 1)), M v' =
        edgePairValue α es v' ε u (V.coeffAt (τ'' 0) p) (V.coeffAt (τ'' 1) p) := fun v' => by
      rw [edgePairValue, ← hΩ]
      simp only [M, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
        atFrame, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.currySum_apply',
        MultilinearMap.domDomCongr_apply]
      refine congrArg Ω (funext fun k => ?_)
      induction k using Fin.addCases <;> simp [fr]
    simp only [← hM]
    conv_lhs => rw [show v = fun a => ∑ k, bs.repr (v a) k • bs k from
      funext fun a => (bs.sum_repr (v a)).symm, M.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [M.map_smul_univ (fun a => bs.repr (v a) (i a)) fun a => bs (i a), smul_eq_mul]
  simp only [hexp]
  exact integrable_finsetSum _ fun i _ => (hbasis i).const_mul _

end Integrable

end QuantisationTheory.BVBFV
