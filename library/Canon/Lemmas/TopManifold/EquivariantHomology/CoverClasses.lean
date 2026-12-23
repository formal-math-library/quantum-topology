/-
The cycles of a covering with trivial coefficients generate the twisted cycles of the base.
-/
import Canon.Lemmas.Covering.DeckLifts
import Canon.Lemmas.TopManifold.EquivariantHomology.DualCocycle

/-!
# Cycles of a covering with trivial coefficients

Let `p : E → W` be a regular covering on which a system of coefficients in `Γ` is trivial, and let
its covering transformations embed into `Γ`.  The covering of `W` with the group `Γ` consists of
copies of `E`, one for every coset of the group of the covering transformations.  So its chains are
sums of multiples of chains of `E`, and its cycles are sums of multiples of cycles of `E`.

## Main results

* `TopManifold.EquivariantHomology.exists_sheetMap`: the part of a chain that lies in `E`.
* `TopManifold.EquivariantHomology.mem_span_coverMap`: cycles from cycles of the covering.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex CassonGordon
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant FarTopology.Rho TopologicalFour
open TopologicalFour.InfiniteRank MixedLemmas Topology SingularHomology

noncomputable section

namespace TopManifold.EquivariantHomology

variable {W E : Type} [TopologicalSpace W] [TopologicalSpace E] {Γ : Type} [Group Γ]
  {a : singularCochain W Γ 1} {p : C(E, W)} {n : ℕ}

/-- Simplices with the same image differ by a covering transformation. -/
theorem exists_deck_singularSimplexMap_eq (hp : IsNormalCovering p)
    {s t : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (h : singularSimplexMap n p s = singularSimplexMap n p t) :
    ∃ τ : deckTransformations p, singularSimplexMap n (τ.1 : C(E, E)) s = t := by
  have hst : ∀ v, p (toMap s v) = p (toMap t v) := fun v => by
    have h1 := congrArg (toMap · v) h
    simp only [toMap_singularSimplexMap] at h1
    exact h1
  obtain ⟨τ, hτ, he⟩ := hp.exists_deck _ _ (hst (stdSimplex.vertex 0))
  refine ⟨⟨τ, hτ⟩, ext_toMap fun v => ?_⟩
  rw [toMap_singularSimplexMap]
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  exact congrFun (hp.isCoveringMap.eq_of_comp_eq (τ.continuous.comp (toMap s).continuous)
    (toMap t).continuous (funext fun v => (congrFun hτ _).trans (hst v)) _ he) v

/-- A covering transformation does not change the image of a simplex. -/
theorem singularSimplexMap_deck (τ : deckTransformations p)
    (s : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    singularSimplexMap n p (singularSimplexMap n (τ.1 : C(E, E)) s) = singularSimplexMap n p s :=
  ext_toMap fun t => by
    simp only [toMap_singularSimplexMap]
    exact congrFun τ.2 _

/-- The identity does not move a chain. -/
theorem singularChainPush_one (c : singularChain E n) :
    singularChainPush n ((1 : deckTransformations p).1 : C(E, E)) c = c := by
  rw [singularChainPush, Finsupp.lmapDomain_apply,
    show singularSimplexMap n ((1 : deckTransformations p).1 : C(E, E)) = id from
      funext fun s => ext_toMap fun t => by rw [toMap_singularSimplexMap]; rfl,
    Finsupp.mapDomain_id]

/-- Simplices lift. -/
theorem exists_singularSimplexMap_eq (hp : IsNormalCovering p) (hs : Function.Surjective p)
    (σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌) : ∃ s, singularSimplexMap n p s = σ := by
  obtain ⟨e, he⟩ := hs (toMap σ (stdSimplex.vertex 0))
  obtain ⟨s, -, h⟩ := hp.isCoveringMap.exists_lift_simplex (toMap σ) _ he
  exact ⟨ofMap s, ext_toMap fun t => by
    rw [toMap_singularSimplexMap, toMap_ofMap]
    exact h t⟩

variable {u : E → Γ} {χ : deckTransformations p →* Γ} (hχ : ∀ τ e, u (τ.1 e) * χ τ = u e)
include hχ

/-- A covering transformation multiplies the image of a chain with its group element. -/
theorem coverMap_singularChainPush_deck {R : Type} [CommRing R] (τ : deckTransformations p)
    (c : singularChain E n) : coverMap R p u n (singularChainPush n (τ.1 : C(E, E)) c) =
      MonoidAlgebra.single (χ τ) (1 : R) • coverMap R p u n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, map_add, h, h', smul_add]
  | single s m =>
    rw [singularChainPush_single, coverMap_single, coverMap_single,
      smul_comm (MonoidAlgebra.single (χ τ) (1 : R))]
    refine congrArg (m • ·) ?_
    rw [Finsupp.smul_single, smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul,
      ← hχ τ (toMap s (stdSimplex.vertex 0)), mul_inv_rev, mul_inv_cancel_left,
      toMap_singularSimplexMap]
    exact congrArg (Finsupp.single · _) (singularSimplexMap_deck τ s)

omit hχ in
/-- The images of the chains of the covering generate all chains. -/
theorem span_range_coverMap (R : Type) [CommRing R] (hp : IsNormalCovering p)
    (hs : Function.Surjective p) (u : E → Γ) :
    Submodule.span (MonoidAlgebra R Γ) (Set.range (coverMap R p u n)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  induction y using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add y y' h h' => exact add_mem (h trivial) (h' trivial)
  | single σ r =>
    obtain ⟨s, rfl⟩ := exists_singularSimplexMap_eq hp hs σ
    have h := Submodule.smul_mem _ (r * MonoidAlgebra.single (u (toMap s (stdSimplex.vertex 0))) 1)
      (Submodule.subset_span (R := MonoidAlgebra R Γ) (Set.mem_range_self (f := coverMap R p u n)
        (Finsupp.single s 1)))
    rwa [coverMap_single, one_smul, Finsupp.smul_single, smul_eq_mul, mul_assoc,
      MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, ← MonoidAlgebra.one_def,
      mul_one] at h

/-- **The part of a chain on one sheet.**  The chains of the covering of `W` with the group `Γ` have
an additive map to the chains of `E` that keeps the simplices in the image of `E`.  It commutes with
the boundary, and on the multiples of a chain of `E` it is the action of the group ring of the
covering transformations. -/
theorem exists_sheetMap (hp : IsNormalCovering p) (hs : Function.Surjective p)
    (hχi : Function.Injective χ) (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
      a (singularSimplexMap 1 p e) =
        u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹) :
    ∃ β : ∀ n, CoverChain ℤ W Γ n →+ singularChain E n,
      (∀ n y, β n (coverBoundary ℤ a n y) = singularChainBoundary E (n + 1) (β (n + 1) y)) ∧
      ∀ n (r : MonoidAlgebra ℤ Γ) (c : singularChain E n), β n (r • coverMap ℤ p u n c) =
        (r.coeff.comapDomain χ hχi.injOn).sum
          fun τ m => m • singularChainPush n (τ.1 : C(E, E)) c := by
  -- a covering transformation is known by its value at one point
  have hτ : ∀ {τ τ' : deckTransformations p} {e : E}, u (τ.1 e) = u (τ'.1 e) → τ = τ' :=
    fun {τ τ' e} h => hχi (mul_left_cancel ((hχ τ e).trans (by rw [h, hχ])))
  have hinj : ∀ n, Function.Injective fun s : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ =>
      (singularSimplexMap n p s, (u (toMap s (stdSimplex.vertex 0)))⁻¹) := fun n s t h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨τ, rfl⟩ := exists_deck_singularSimplexMap_eq hp h1
    rw [inv_inj, toMap_singularSimplexMap] at h2
    rw [← hτ (τ := 1) (τ' := τ) h2]
    exact ext_toMap fun t => by rw [toMap_singularSimplexMap]; rfl
  have hfin : ∀ n (y : CoverChain ℤ W Γ n), (Function.support fun
      s : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ =>
        (y (singularSimplexMap n p s)).coeff (u (toMap s (stdSimplex.vertex 0)))⁻¹).Finite :=
    fun n y => ((y.support.finite_toSet.biUnion fun σ _ =>
      ((y σ).coeff.support.finite_toSet.image (Prod.mk σ))).preimage (hinj n).injOn).subset
        fun s hs => Set.mem_iUnion₂.2 ⟨singularSimplexMap n p s,
          Finsupp.mem_support_iff.2 fun h => hs (by simp [h]), _, Finsupp.mem_support_iff.2 hs, rfl⟩
  let β : ∀ n, CoverChain ℤ W Γ n →+ singularChain E n := fun n =>
    { toFun := fun y => Finsupp.ofSupportFinite _ (hfin n y)
      map_zero' := Finsupp.ext fun _ => rfl
      map_add' := fun _ _ => Finsupp.ext fun _ => rfl }
  have hβ : ∀ n y s, β n y s =
    (y (singularSimplexMap n p s)).coeff (u (toMap s (stdSimplex.vertex 0)))⁻¹ := fun _ _ _ => rfl
  -- the values on the multiples of a chain of `E`
  have hβr : ∀ n (r : MonoidAlgebra ℤ Γ) (c : singularChain E n), β n (r • coverMap ℤ p u n c) =
      (r.coeff.comapDomain χ hχi.injOn).sum
        fun τ m => m • singularChainPush n (τ.1 : C(E, E)) c := fun n r c => by
    classical
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' h h' =>
      rw [map_add, smul_add, map_add, h, h', ← Finsupp.sum_add]
      simp only [map_add, smul_add]
    | single t k =>
      refine Finsupp.ext fun s => ?_
      rw [hβ, coverMap_single, smul_comm r k, Finsupp.smul_single, Finsupp.smul_single,
        Finsupp.single_apply, Finsupp.sum_apply]
      simp only [singularChainPush_single, Finsupp.smul_single, Finsupp.single_apply]
      split_ifs with h1
      · obtain ⟨τ, rfl⟩ := exists_deck_singularSimplexMap_eq hp h1
        rw [Finsupp.sum, Finset.sum_eq_single τ, if_pos rfl, toMap_singularSimplexMap,
          ← hχ τ (toMap t (stdSimplex.vertex 0))]
        · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul r,
            MonoidAlgebra.coeff_mul_single_apply, mul_one, inv_inv, ContinuousMap.comp_apply]
          exact (congrArg (fun g => k • r.coeff g) (inv_mul_cancel_left _ _)).trans (mul_comm _ _)
        · refine fun σ _ hσ => if_neg fun h => hσ (hτ (e := toMap t (stdSimplex.vertex 0)) ?_)
          have h2 := congrArg (fun s => u (toMap s (stdSimplex.vertex 0))) h
          simp only [toMap_singularSimplexMap] at h2
          exact h2
        · intro h
          rw [Finsupp.notMem_support_iff.1 h]
          simp
      · refine (Finset.sum_eq_zero fun τ _ => if_neg ?_).symm
        rintro rfl
        exact h1 (singularSimplexMap_deck τ t).symm
  refine ⟨β, fun n y => ?_, hβr⟩
  have hy : y ∈ Submodule.span (MonoidAlgebra ℤ Γ) (Set.range (coverMap ℤ p u (n + 1))) := by
    rw [span_range_coverMap ℤ hp hs u]
    trivial
  suffices h : ∀ r : MonoidAlgebra ℤ Γ, β n (coverBoundary ℤ a n (r • y)) =
      singularChainBoundary E (n + 1) (β (n + 1) (r • y)) by simpa only [one_smul] using h 1
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨c, rfl⟩ := h
    intro r
    rw [map_smul, coverBoundary_coverMap hu, hβr, hβr, map_finsuppSum]
    simp only [map_zsmul, singularChainBoundary_singularChainPush]
    rfl
  | zero => simp
  | add y y' _ _ h h' =>
    intro r
    rw [smul_add, map_add, map_add, map_add, h, h', map_add]
  | smul r' y _ h =>
    intro r
    rw [← mul_smul]
    exact h _

/-- Every chain is a sum of multiples of chains of `E`, one for every coset of the group of the
covering transformations. -/
theorem exists_sum_smul_coverMap (hp : IsNormalCovering p) (hs : Function.Surjective p)
    (y : CoverChain ℤ W Γ n) : ∃ C : (Γ ⧸ χ.range) →₀ singularChain E n,
      y = C.sum fun q c => MonoidAlgebra.single q.out (1 : ℤ) • coverMap ℤ p u n c := by
  have hadd : ∀ {y y' : CoverChain ℤ W Γ n},
      (∃ C : (Γ ⧸ χ.range) →₀ singularChain E n,
        y = C.sum fun q c => MonoidAlgebra.single q.out (1 : ℤ) • coverMap ℤ p u n c) →
      (∃ C : (Γ ⧸ χ.range) →₀ singularChain E n,
        y' = C.sum fun q c => MonoidAlgebra.single q.out (1 : ℤ) • coverMap ℤ p u n c) →
      ∃ C : (Γ ⧸ χ.range) →₀ singularChain E n,
        y + y' = C.sum fun q c => MonoidAlgebra.single q.out (1 : ℤ) • coverMap ℤ p u n c := by
    rintro _ _ ⟨C, rfl⟩ ⟨C', rfl⟩
    exact ⟨C + C', (Finsupp.sum_add_index' (fun q => by simp) fun q c c' => by
      rw [map_add, smul_add]).symm⟩
  have hy : y ∈ Submodule.span (MonoidAlgebra ℤ Γ) (Set.range (coverMap ℤ p u n)) := by
    rw [span_range_coverMap ℤ hp hs u]
    trivial
  suffices h : ∀ r : MonoidAlgebra ℤ Γ, ∃ C : (Γ ⧸ χ.range) →₀ singularChain E n,
      r • y = C.sum fun q c => MonoidAlgebra.single q.out (1 : ℤ) • coverMap ℤ p u n c by
    simpa only [one_smul] using h 1
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨c, rfl⟩ := h
    intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add r r' h h' =>
      rw [add_smul]
      exact hadd h h'
    | single g m =>
      obtain ⟨⟨_, τ, rfl⟩, h⟩ := QuotientGroup.mk_out_eq_mul χ.range g
      refine ⟨Finsupp.single g (m • singularChainPush n ((τ⁻¹).1 : C(E, E)) c), ?_⟩
      rw [Finsupp.sum_single_index (by simp), map_zsmul, coverMap_singularChainPush_deck hχ, h,
        smul_comm, ← mul_smul, MonoidAlgebra.single_mul_single, map_inv, mul_inv_cancel_right,
        mul_one, ← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  | zero => exact fun r => ⟨0, by simp⟩
  | add y y' _ _ h h' =>
    intro r
    rw [smul_add]
    exact hadd (h r) (h' r)
  | smul r' y _ h =>
    intro r
    rw [← mul_smul]
    exact h _

/-- **Cycles from cycles of the covering.**  The images of the cycles of `E` generate the cycles of
the covering of `W` with the group `Γ`. -/
theorem mem_span_coverMap (hp : IsNormalCovering p) (hs : Function.Surjective p)
    (hχi : Function.Injective χ) (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
      a (singularSimplexMap 1 p e) =
        u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
    {y : CoverChain ℤ W Γ (n + 1)} (hy : coverBoundary ℤ a n y = 0) :
    y ∈ Submodule.span (MonoidAlgebra ℤ Γ)
      (coverMap ℤ p u (n + 1) '' {c | singularChainBoundary E (n + 1) c = 0}) := by
  obtain ⟨β, hβ, hβr⟩ := exists_sheetMap hχ hp hs hχi hu
  obtain ⟨C, hC⟩ := exists_sum_smul_coverMap hχ hp hs y
  have hβ1 : ∀ g c, β (n + 1) (MonoidAlgebra.single g (1 : ℤ) • coverMap ℤ p u (n + 1) c) =
      ((Finsupp.single g (1 : ℤ)).comapDomain χ hχi.injOn).sum
        fun τ m => m • singularChainPush (n + 1) (τ.1 : C(E, E)) c := fun g c => hβr _ _ c
  have hCβ : ∀ q, C q = β (n + 1) (MonoidAlgebra.single q.out⁻¹ (1 : ℤ) • y) := fun q => by
    simp only [hC, Finsupp.smul_sum, map_finsuppSum, ← mul_smul, MonoidAlgebra.single_mul_single,
      mul_one, hβ1]
    rw [Finsupp.sum, Finset.sum_eq_single q]
    · rw [inv_mul_cancel, ← map_one χ, Finsupp.comapDomain_single,
        Finsupp.sum_single_index (by simp), one_smul, singularChainPush_one]
    · intro q' _ hq
      rw [Finsupp.comapDomain_single_of_not_mem_range, Finsupp.sum_zero_index]
      rintro ⟨τ, h⟩
      exact hq ((QuotientGroup.out_eq' q').symm.trans
        ((QuotientGroup.eq.2 (MonoidHom.mem_range.2 ⟨τ, h⟩)).symm.trans (QuotientGroup.out_eq' q)))
    · intro h
      simp [Finsupp.notMem_support_iff.1 h]
  rw [hC]
  refine Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨C q, ?_, rfl⟩)
  rw [Set.mem_ofPred_eq, hCβ, ← hβ, map_smul, hy, smul_zero, map_zero]

end TopManifold.EquivariantHomology

end
