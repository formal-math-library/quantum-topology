/-
Singular cochains and cycles of small simplices against cochains on nearby tuples.
-/
import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.Geometry.Manifold.SmoothCycleHomology
import Canon.Lemmas.Manifold.CechDeRham.Retract
import Canon.Manifold.FundamentalCycle

/-!
# Cochains on nearby tuples and singular cochains

On a retract of a Euclidean space a cochain on tuples which is a cocycle on nearby tuples is,
read by the vertices on small simplices, a singular cocycle; a singular cocycle gives such a
cochain by straight simplices, and by the vertices it comes back to its class.  So values on
cycles of small simplices compute the evaluations and the cup products of singular classes.

## Main definitions

* `CechDeRham.Retract.IsSmallSimplex`: the image of a simplex has diameter less than `δ`.

## Main results

* `CechDeRham.Retract.exists_cocycle_eq_toSingular`: small cocycles extend to cocycles.
* `CechDeRham.Retract.exists_small_cycle`, `CechDeRham.Retract.exists_isFundamentalCycle_small`:
  small representatives.
* `CechDeRham.Retract.sub_mem_coboundaries_of_eq_toSingular_pull`: back by vertices is
  cohomologous.
* `CechDeRham.Retract.linearCombination_cupTwo`, `CechDeRham.Retract.linearCombination_cupTwo_pull`:
  the cup product evaluated on small cycles.
-/

open Set Finset CategoryTheory Simplicial Opposite AlgebraicTopology Metric Finsupp
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

variable {M : Type} [TopologicalSpace M] {A : Type*} [CommRing A]

/-- The singular cochain of a product of two cochains on tuples is their cup product. -/
theorem toSingular_cupTwo (c e : (Fin 3 → M) → A) :
    toSingular (k := 4) (cupTwo c e) =
      cochainCup (LinearMap.mul A A) 2 2 (toSingular (k := 2) c) (toSingular (k := 2) e) := by
  funext σ
  rw [cochainCup_apply, LinearMap.mul_apply']
  simp only [toSingular, cupTwo, SingularSimplex.toMap_map_op_apply, stdSimplex.map_vertex]
  refine congrArg₂ (· * ·) (congrArg c (funext fun i => ?_)) (congrArg e (funext fun i => ?_)) <;>
    fin_cases i <;> rfl

namespace Retract

variable {n k : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (R : Retract n M)

/-- The image of a singular simplex has diameter less than `δ` in the ambient space. -/
def IsSmallSimplex (δ : ℝ) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) : Prop :=
  ∀ s t, dist (R.emb (SingularSimplex.toMap σ s)) (R.emb (SingularSimplex.toMap σ t)) < δ

variable {R}

/-- Smallness is monotone. -/
theorem IsSmallSimplex.mono {δ δ' : ℝ} (hδ : δ ≤ δ')
    {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌} (h : R.IsSmallSimplex δ σ) :
    R.IsSmallSimplex δ' σ :=
  fun s t => (h s t).trans_le hδ

/-- The vertices of a small simplex are near. -/
theorem IsSmallSimplex.near {δ : ℝ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌}
    (h : R.IsSmallSimplex δ σ) :
    R.Near δ fun i => SingularSimplex.toMap σ (stdSimplex.vertex i) :=
  fun _ _ => h _ _

/-- The simplices obtained from a small one along the simplex category are small. -/
theorem IsSmallSimplex.map {δ : ℝ} {l : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌}
    (h : R.IsSmallSimplex δ σ) (f : ⦋l⦌ ⟶ ⦋k⦌) :
    R.IsSmallSimplex δ ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ) := fun s t => by
  simp only [SingularSimplex.toMap_map_op_apply]
  exact h _ _

/-- The faces of a small simplex are small. -/
theorem IsSmallSimplex.face {δ : ℝ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k + 1⦌}
    (h : R.IsSmallSimplex δ σ) (i : Fin (k + 2)) :
    R.IsSmallSimplex δ ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) := fun s t => by
  simp only [SingularSimplex.toMap_δ_apply]
  exact h _ _

variable (R)

/-- The subsets of diameter less than `δ` detect the small simplices. -/
theorem exists_mem_range_subset_iff {δ : ℝ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌} :
    (∃ V ∈ ({V | ∀ x ∈ V, ∀ y ∈ V, dist (R.emb x) (R.emb y) < δ} : Set (Set M)),
      Set.range (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) ⊆ V) ↔ R.IsSmallSimplex δ σ := by
  refine ⟨fun ⟨V, hV, hσ⟩ s t => hV _ (hσ ⟨s, rfl⟩) _ (hσ ⟨t, rfl⟩),
    fun h => ⟨_, ?_, subset_rfl⟩⟩
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  exact h s t

/-- The subsets of diameter less than a positive `δ` cover by their interiors. -/
theorem iUnion_interior_smallSets {δ : ℝ} (hδ : 0 < δ) :
    ⋃ V ∈ ({V | ∀ x ∈ V, ∀ y ∈ V, dist (R.emb x) (R.emb y) < δ} : Set (Set M)), interior V = univ := by
  refine eq_univ_of_forall fun p => ?_
  refine mem_biUnion (x := R.emb ⁻¹' ball (R.emb p) (δ / 2)) (fun x hx y hy => ?_) ?_
  · calc dist (R.emb x) (R.emb y) ≤ dist (R.emb x) (R.emb p) + dist (R.emb y) (R.emb p) :=
          dist_triangle_right _ _ _
      _ < δ := by linarith [mem_ball.1 (mem_preimage.1 hx), mem_ball.1 (mem_preimage.1 hy)]
  · rw [(isOpen_ball.preimage R.smooth_emb.continuous).interior_eq]
    exact mem_ball_self (half_pos hδ)

/-- **Straight simplices of nearby points are small.** -/
theorem exists_isSmallSimplex_straight [CompactSpace M] {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ R.radius ∧
      ∀ (k : ℕ) (v : Fin (k + 1) → M), R.Near ε v → R.IsSmallSimplex δ (R.straight v) := by
  obtain ⟨ε, hε, hεr, h⟩ := R.exists_forall_dist_straight (half_pos hδ)
  refine ⟨ε, hε, hεr, fun k v hv s t => ?_⟩
  calc dist (R.emb (SingularSimplex.toMap (R.straight v) s))
        (R.emb (SingularSimplex.toMap (R.straight v) t))
      ≤ dist (R.emb (SingularSimplex.toMap (R.straight v) s)) (R.emb (v 0)) +
          dist (R.emb (SingularSimplex.toMap (R.straight v) t)) (R.emb (v 0)) :=
        dist_triangle_right _ _ _
    _ < δ := by linarith [h k v hv s 0, h k v hv t 0]

/-- A cocycle vanishing on the small simplices is a coboundary. -/
theorem mem_coboundaries_of_forall_small {δ : ℝ} (hδ : 0 < δ) {ξ : singularCochain M A k}
    (hξ : ξ ∈ singularCocyclesB A M A k) (h : ∀ σ, R.IsSmallSimplex δ σ → ξ σ = 0) :
    ξ ∈ singularCoboundariesB A M A k := by
  have hops := exists_small_cochain_operators (R := A) (A := A) (R.iUnion_interior_smallSets hδ)
  have hv : IsVanishingOnSmall _ ξ := fun σ hσ => h σ (R.exists_mem_range_subset_iff.1 hσ)
  have hd := mem_singularCocycles_iff.1 hξ
  cases k with
  | zero => rw [hops.2.1 ξ hv hd]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨ζ, -, hζ⟩ := hops.2.2 m ξ hv hd
    exact mem_singularCoboundaries_succ_iff.2 ⟨ζ, hζ⟩

/-- **A cocycle on nearby tuples extends to a singular cocycle**, equal to it by the vertices on
small simplices. -/
theorem exists_cocycle_eq_toSingular {δ : ℝ} (hδ : 0 < δ) (c : (Fin (k + 1) → M) → A)
    (hc : ∀ v, R.Near δ v → coboundary c v = 0) :
    ∃ e ∈ singularCocyclesB A M A k, ∀ σ, R.IsSmallSimplex δ σ → e σ = toSingular c σ := by
  obtain ⟨e, hde, he⟩ :=
    (exists_small_cochain_operators (R := A) (A := A) (R.iUnion_interior_smallSets hδ)).1 k
      (toSingular c) fun σ hσ => by
        rw [singularCoboundary_toSingular]
        exact hc _ (R.exists_mem_range_subset_iff.1 hσ).near
  exact ⟨e, mem_singularCocycles_iff.2 hde, fun σ hσ =>
    sub_eq_zero.1 (he σ (R.exists_mem_range_subset_iff.2 hσ))⟩

/-- A cochain on tuples which is a coboundary on nearby tuples gives a coboundary. -/
theorem mem_coboundaries_of_eq_coboundary {δ : ℝ} (hδ : 0 < δ) {c : (Fin (k + 2) → M) → A}
    {y : (Fin (k + 1) → M) → A} (hy : ∀ v, R.Near δ v → c v = coboundary y v)
    {e : singularCochain M A (k + 1)} (he : e ∈ singularCocyclesB A M A (k + 1))
    (hce : ∀ σ, R.IsSmallSimplex δ σ → e σ = toSingular c σ) :
    e ∈ singularCoboundariesB A M A (k + 1) := by
  have hb : singularCoboundary A M A k (toSingular y) ∈ singularCoboundariesB A M A (k + 1) :=
    mem_singularCoboundaries_succ_iff.2 ⟨_, rfl⟩
  have h := R.mem_coboundaries_of_forall_small hδ
    (Submodule.sub_mem _ he (mem_singularCocycles_of_mem_singularCoboundaries A M A _ hb))
    fun σ hσ => by
      rw [Pi.sub_apply, hce σ hσ, singularCoboundary_toSingular, sub_eq_zero]
      exact hy _ hσ.near
  simpa using Submodule.add_mem _ h hb

/-- Cochains which agree on the small simplices have the same value on a chain of small
simplices. -/
theorem linearCombination_congr_small {δ : ℝ} {φ ψ : singularCochain M A k}
    (h : ∀ σ, R.IsSmallSimplex δ σ → φ σ = ψ σ) {z : singularChain M k}
    (hz : ∀ σ ∈ z.support, R.IsSmallSimplex δ σ) :
    Finsupp.linearCombination ℤ φ z = Finsupp.linearCombination ℤ ψ z := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun σ hσ => congrArg (z σ • ·) (h σ (hz σ hσ))

/-- **Small representatives**: a cycle of positive degree is homologous to one of small
simplices. -/
theorem exists_small_cycle {δ : ℝ} (hδ : 0 < δ) {z : singularChain M (k + 1)}
    (hz : singularChainBoundary M (k + 1) z = 0) :
    ∃ z', (∀ σ ∈ z'.support, R.IsSmallSimplex δ σ) ∧ singularChainBoundary M (k + 1) z' = 0 ∧
      ∃ a, singularChainBoundary M (k + 2) a = z' - z := by
  obtain ⟨D, -, -, hD⟩ := SingularSubdivision.exists_homotopy_operator (X := TopCat.of M) _
    (R.iUnion_interior_smallSets hδ)
  set T : singularChain M (k + 1) →ₗ[ℤ] singularChain M (k + 1) :=
    LinearMap.id - SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of M)) (k + 1) ∘ₗ
        D (k + 1) - D k ∘ₗ SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of M)) k with hT
  have hsupp : ∀ c, T c ∈ Finsupp.supported ℤ ℤ {σ | R.IsSmallSimplex δ σ} := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add c₁ c₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | single σ a =>
      rw [← Finsupp.smul_single_one σ a, map_smul]
      exact Submodule.smul_mem _ a fun τ hτ => R.exists_mem_range_subset_iff.1 (hD k σ τ hτ)
  set w : singularChain M (k + 1) :=
    singularChainBoundary M (k + 2) (D (k + 1) z) with hw
  have hT0 : T z = z - w := by
    show z - w - D k (singularChainBoundary M (k + 1) z) = z - w
    rw [hz, map_zero, sub_zero]
  refine ⟨T z, fun σ hσ => hsupp z hσ, ?_, -D (k + 1) z, ?_⟩
  · rw [hT0, map_sub, hz, hw]
    exact (congrArg (0 - ·)
      (singularChainBoundary_singularChainBoundary_succ (k + 1) (D (k + 1) z))).trans (sub_zero 0)
  · rw [hT0, map_neg, sub_sub_cancel_left]

/-- **A closed manifold has fundamental cycles of small simplices.** -/
theorem exists_isFundamentalCycle_small [IsManifold (𝓡 n) 1 M] {o : Manifold.Orientation (𝓡 n) M} {δ : ℝ} (hδ : 0 < δ)
    {z : singularChain M (k + 1)} (hz : Manifold.IsFundamentalCycle o z) :
    ∃ z' : singularChain M (k + 1), Manifold.IsFundamentalCycle o z' ∧ ∀ σ ∈ z'.support, R.IsSmallSimplex δ σ := by
  have hzb : singularChainBoundary M (k + 1) z = 0 := by
    have h := hz.2.1
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set M))) h h
  obtain ⟨z', hs, hb, a, ha⟩ := R.exists_small_cycle hδ hzb
  refine ⟨z', ⟨hz.1, by rw [hb]; exact Submodule.zero_mem _, fun x hx => ?_⟩, hs⟩
  obtain ⟨v, b, t, τ, w, u, c, h1, h2, h3, h4, h5, h6, h7⟩ := hz.2.2 x hx
  refine ⟨v, b, t, τ, w + a, u, c, h1, h2, h3, h4, h5, h6, ?_⟩
  rw [map_add, h7, ha]
  abel

/-- On small simplices a cocycle differs from its pull read by the vertices by a coboundary. -/
theorem pull_sub_self_eq_coboundary {Φ : singularCochain M A (k + 1)}
    (hΦ : Φ ∈ singularCocyclesB A M A (k + 1)) :
    ∃ η : singularCochain M A k, ∀ σ, R.IsSmallSimplex R.radius σ →
      toSingular (R.pull Φ) σ - Φ σ = singularCoboundary A M A k η σ := by
  set U := thickening R.radius (range R.emb) with hU
  set H := Manifold.straight (U := U) R.smooth_emb.continuous R.proj
    R.smooth_proj.continuousOn with hH
  set ev : ∀ j, singularCochain M A j → SingularSubdivision.SChain M j →ₗ[ℤ] A := fun j φ =>
    Finsupp.linearCombination ℤ fun f => φ (SingularSimplex.ofMap f) with hev
  have hface : ∀ {j : ℕ} (φ : singularCochain M A j) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋j + 1⦌),
      singularCoboundary A M A j φ σ =
        ev j φ (SingularSubdivision.sbdry M j (single (SingularSimplex.toMap σ) 1)) := by
    intro j φ σ
    rw [SingularSubdivision.sbdry_single, map_sum, singularCoboundary_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hev]
    simp only [Finsupp.linearCombination_single, one_smul]
    conv_lhs => rw [← SingularSimplex.ofMap_toMap σ]
    rfl
  have hcl : ∀ d, ev (k + 1) Φ (SingularSubdivision.sbdry M (k + 1) d) = 0 := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | single f a =>
      have h := hface Φ (SingularSimplex.ofMap f)
      rw [mem_singularCocycles_iff.1 hΦ, SingularSimplex.toMap_ofMap] at h
      rw [← Finsupp.smul_single_one f a, map_smul, map_smul, ← h, Pi.zero_apply, smul_zero]
  refine ⟨fun τ => ev (k + 1) Φ
    (SingularSubdivision.prismChain H k (single (SingularSimplex.toMap τ) 1)), fun σ hσ => ?_⟩
  set f := SingularSimplex.toMap σ with hf
  have hhull : SingularSubdivision.SmallSupp ({S | convexHull ℝ (R.emb '' S) ⊆ U} : Set (Set M))
      (single f (1 : ℤ)) := by
    intro τ hτ
    obtain rfl : τ = f := by simpa [Finsupp.mem_support_iff, Finsupp.single_apply, eq_comm] using hτ
    refine ⟨range f, (convexHull_min ?_ (convex_ball (R.emb (f (stdSimplex.vertex 0))) R.radius)).trans
      ?_, subset_rfl⟩
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact mem_ball.2 (hσ _ _)
    · exact ball_subset_thickening (mem_range_self _) _
  have he := congrArg (ev (k + 1) Φ) (Manifold.sbdry_prismChain_straight
    (hι := R.smooth_emb.continuous) (hr := R.smooth_proj.continuousOn) R.proj_emb hhull)
  rw [map_add, hcl, zero_add, map_sub] at he
  have hmove : ev (k + 1) Φ (SingularSubdivision.moveChain H (k + 1) (single f 1)) =
      toSingular (R.pull Φ) σ := by
    simp only [SingularSubdivision.moveChain, Finsupp.linearCombination_single, one_smul, hev]
    refine congrArg Φ (SingularSimplex.ext_toMap fun t => ?_)
    rw [toMap_straight R hσ.near, SingularSimplex.toMap_ofMap]
    have hv : ∀ x, Manifold.straightValue R.emb f x ∈ U :=
      Manifold.straightValue_mem (S := range f)
        (by obtain ⟨S, hS, hfS⟩ := hhull f (by simp)
            exact (convexHull_mono (image_mono hfS)).trans hS) subset_rfl
    simp only [hH, Manifold.straight, dif_pos hv, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Manifold.straightValue_inr]
    rfl
  have hself : ev (k + 1) Φ (single f 1) = Φ σ := by
    simp [hev, hf]
  rw [← hmove, ← hself, ← he, hface, SingularSubdivision.sbdry_single, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul]
  simp [hev, hH]

/-- **Back by vertices is cohomologous**: a cocycle which is on small simplices the pull of a
cocycle read by the vertices has the same class. -/
theorem sub_mem_coboundaries_of_eq_toSingular_pull {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ R.radius)
    {Φ e : singularCochain M A (k + 1)} (hΦ : Φ ∈ singularCocyclesB A M A (k + 1))
    (he : e ∈ singularCocyclesB A M A (k + 1))
    (h : ∀ σ, R.IsSmallSimplex δ σ → e σ = toSingular (R.pull Φ) σ) :
    e - Φ ∈ singularCoboundariesB A M A (k + 1) := by
  obtain ⟨η, hη⟩ := R.pull_sub_self_eq_coboundary hΦ
  have hb : singularCoboundary A M A k η ∈ singularCoboundariesB A M A (k + 1) :=
    mem_singularCoboundaries_succ_iff.2 ⟨η, rfl⟩
  have h0 := R.mem_coboundaries_of_forall_small hδ
    (Submodule.sub_mem _ (Submodule.sub_mem _ he hΦ)
      (mem_singularCocycles_of_mem_singularCoboundaries A M A _ hb))
    fun σ hσ => by rw [Pi.sub_apply, Pi.sub_apply, h σ hσ, hη σ (hσ.mono hδr), sub_self]
  simpa using Submodule.add_mem _ h0 hb

/-- The pull of a cocycle is a cocycle on nearby tuples. -/
theorem coboundary_pull_eq_zero {Φ : singularCochain M A k} (hΦ : Φ ∈ singularCocyclesB A M A k)
    {v : Fin (k + 2) → M} (hv : R.Near R.radius v) : coboundary (R.pull Φ) v = 0 := by
  rw [coboundary_pull R Φ hv, mem_singularCocycles_iff.1 hΦ]
  rfl

/-- The cup product of two cocycles is computed by the products on nearby tuples. -/
theorem linearCombination_cupTwo {δ : ℝ} {x x' : (Fin 3 → M) → A} {e e' : singularCochain M A 2}
    (he : ∀ σ, R.IsSmallSimplex δ σ → e σ = toSingular x σ)
    (he' : ∀ σ, R.IsSmallSimplex δ σ → e' σ = toSingular x' σ)
    {z : singularChain M 4} (hz : ∀ σ ∈ z.support, R.IsSmallSimplex δ σ) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul A A) 2 2 e e') z =
      Finsupp.linearCombination ℤ (toSingular (cupTwo x x')) z := by
  refine R.linearCombination_congr_small (fun σ hσ => ?_) hz
  rw [toSingular_cupTwo, cochainCup_apply, cochainCup_apply, he _ (hσ.map _), he' _ (hσ.map _)]

/-- **The cup product on the pulls**: on a cycle of small simplices the product of the pulls of
two cocycles has the value of their cup product. -/
theorem linearCombination_cupTwo_pull {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ R.radius)
    {Φ Ψ : singularCochain M A 2} (hΦ : Φ ∈ singularCocyclesB A M A 2)
    (hΨ : Ψ ∈ singularCocyclesB A M A 2) {z : singularChain M 4}
    (hz : ∀ σ ∈ z.support, R.IsSmallSimplex δ σ) (hzb : singularChainBoundary M 4 z = 0) :
    Finsupp.linearCombination ℤ (toSingular (cupTwo (R.pull Φ) (R.pull Ψ))) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul A A) 2 2 Φ Ψ) z := by
  obtain ⟨e, he, hea⟩ := R.exists_cocycle_eq_toSingular hδ (R.pull Φ)
    fun v hv => R.coboundary_pull_eq_zero hΦ (hv.mono hδr)
  obtain ⟨e', he', hea'⟩ := R.exists_cocycle_eq_toSingular hδ (R.pull Ψ)
    fun v hv => R.coboundary_pull_eq_zero hΨ (hv.mono hδr)
  rw [← R.linearCombination_cupTwo hea hea' hz, ← sub_eq_zero, ← linearCombination_sub_fun]
  have hmem : cochainCup (LinearMap.mul A A) 2 2 e e' - cochainCup (LinearMap.mul A A) 2 2 Φ Ψ ∈
      singularCoboundariesB A M A 4 := by
    rw [show cochainCup (LinearMap.mul A A) 2 2 e e' - cochainCup (LinearMap.mul A A) 2 2 Φ Ψ =
      cochainCup (LinearMap.mul A A) 2 2 (e - Φ) e' +
        cochainCup (LinearMap.mul A A) 2 2 Φ (e' - Ψ) by
      rw [map_sub, LinearMap.sub_apply, map_sub]; abel]
    exact Submodule.add_mem _
      (cochainCup_mem_singularCoboundaries_left _
        (R.sub_mem_coboundaries_of_eq_toSingular_pull hδ hδr hΦ he hea) he')
      (cochainCup_mem_singularCoboundaries_right _ hΦ
        (R.sub_mem_coboundaries_of_eq_toSingular_pull hδ hδr hΨ he' hea'))
  obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1 hmem
  rw [← hζ, linearCombination_singularCoboundary_eq, hzb, map_zero]

end Retract

end CechDeRham
