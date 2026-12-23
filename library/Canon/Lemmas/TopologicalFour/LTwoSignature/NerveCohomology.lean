/-
Twisted cohomology through the based complex of a nerve.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.NerveComplex
import Canon.Lemmas.TopologicalFour.LTwoSignature.Twisted.LocalComparison

/-!
# Twisted cohomology through a fine nerve

Let a cocycle `a` have on short edges the values of a pair cocycle `c`.  The twisted singular
cochains with values in any module map to the cochains of a fine enough nerve and back, by
coboundary-preserving maps, naturally in the module.  A singular cocycle differs from its image
under the round trip by a coboundary, and the round trip on the nerve is the twist of a local
matrix.  So twisted cohomology is the image of that matrix in the cohomology of the finite
complex of the nerve.

## Main results

* `TopologicalFour.LTwo.Nerve.restrictCochain_cobdry`,
  `TopologicalFour.LTwo.Nerve.cobdry_extendCochain`: the cochain maps.
* `TopologicalFour.LTwo.Nerve.exists_extendCochain_restrictCochain`: the round trip on cocycles.
* `TopologicalFour.LTwo.Nerve.restrictCochain_extendCochain`: the round trip on the nerve.
-/

open Finsupp SingularSubdivision TopologicalFour.Twisted

noncomputable section

namespace TopologicalFour.Twisted

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {a : Simplex X 1 → G}
  {M : Type*} [AddCommGroup M] (act : G →* AddMonoid.End M) {𝒰 : Set (Set X)} {n : ℕ}

/-- Values on chains of small simplices only see values on small simplices. -/
theorem ev_congr_small {φ ψ : Simplex X n → M}
    (h : ∀ σ, IsSmall 𝒰 (SingularSimplex.toMap σ) → φ σ = ψ σ) {d : Chain X G n}
    (hd : SmallSupp 𝒰 d) : ev act φ d = ev act ψ d :=
  Finsupp.sum_congr fun p hp => by simp only [h p.1 (hd p hp)]

/-- The chain map to small twisted chains has small values. -/
theorem smallSupp_toSmallOne (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (ha : IsCocycle a)
    (σ : Simplex X n) : Twisted.SmallSupp 𝒰 (toSmallOne 𝒰 a n σ) := by
  cases n with
  | zero => simpa only [toSmallOne, hop_single_one] using smallSupp_hop_zero h𝒰 ha σ
  | succ n =>
    simpa only [toSmallOne, hop_single_one, bdry_single_one] using smallSupp_hop h𝒰 ha σ

/-- Cochains that agree on small simplices extend to the same cochain. -/
theorem smallCochain_congr (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (ha : IsCocycle a)
    {φ ψ : Simplex X n → M} (h : ∀ σ, IsSmall 𝒰 (SingularSimplex.toMap σ) → φ σ = ψ σ) :
    smallCochain 𝒰 act a n φ = smallCochain 𝒰 act a n ψ :=
  funext fun σ => ev_congr_small act h (smallSupp_toSmallOne h𝒰 ha σ)

omit [TopologicalSpace X] in
/-- Twisted values are additive in the cochain. -/
theorem ev_add {Y : Type*} [TopologicalSpace Y] (φ ψ : Simplex Y n → M) (d : Chain Y G n) :
    ev act (φ + ψ) d = ev act φ d + ev act ψ d := by
  simp [ev, linearCombination_apply, Finsupp.sum_add, smul_add]

/-- Extension from small simplices is additive. -/
theorem smallCochain_add (φ ψ : Simplex X n → M) :
    smallCochain 𝒰 act a n (φ + ψ) = smallCochain 𝒰 act a n φ + smallCochain 𝒰 act a n ψ :=
  funext fun _ => ev_add act _ _ _

/-- The twisted coboundary is additive. -/
theorem cobdry_add (φ ψ : Simplex X n → M) :
    cobdry act a (φ + ψ) = cobdry act a φ + cobdry act a ψ :=
  funext fun _ => ev_add act _ _ _

end TopologicalFour.Twisted

namespace TopologicalFour.LTwo.Nerve

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) {n : ℕ}

/-- A small simplex has diameter less than `ε`. -/
theorem dist_lt_of_isSmall {σ : C(Splx n, X)} (h : IsSmall N.cover σ) (t u : Splx n) :
    dist (σ t) (σ u) < ε := by
  obtain ⟨U, hU, hσ⟩ := h
  exact N.dist_lt_of_mem_cover U hU _ (hσ ⟨t, rfl⟩) _ (hσ ⟨u, rfl⟩)

/-- A small simplex is of diameter at most every larger bound. -/
theorem isSmall_diamCover {ρ : ℝ} (hρ : ε ≤ ρ) {σ : C(Splx n, X)} (h : IsSmall N.cover σ) :
    IsSmall (diamCover ρ) σ :=
  ⟨Set.range σ, fun _ ⟨t, ht⟩ _ ⟨u, hu⟩ => ht ▸ hu ▸ (N.dist_lt_of_isSmall h t u).le.trans hρ,
    subset_rfl⟩

/-- The vertices of a tuple of the nerve are closer than `ε`. -/
theorem dist_pos_lt (w : N.Tuple n) (i j : Fin (n + 1)) :
    dist (N.pos (w.1 i)) (N.pos (w.1 j)) < ε := by
  rw [← N.realise_vertex w.2 i]
  exact N.dist_realise w.2 _ _

/-- The straight simplex of a tuple has diameter at most twice `ε`. -/
theorem isSmall_realise {ρ : ℝ} (hρ : 2 * ε ≤ ρ) (w : N.Tuple n) :
    IsSmall (diamCover ρ) (N.realise w.1) := by
  refine ⟨Set.range (N.realise w.1), ?_, subset_rfl⟩
  rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
  linarith [dist_triangle_right (N.realise w.1 t) (N.realise w.1 u) (N.pos (w.1 0)),
    N.dist_realise w.2 t 0, N.dist_realise w.2 u 0]

/-- A face of a simplex starts at one of its points. -/
theorem dist_le_of_mem_sbdry {σ : C(Splx (n + 1), X)} {d : ℝ}
    (hσ : ∀ t u, dist (σ t) (σ u) ≤ d) {τ : C(Splx n, X)}
    (hτ : τ ∈ (sbdry X n (single σ 1)).support) : dist (simplexPos σ) (simplexPos τ) ≤ d := by
  classical
  rw [sbdry_single] at hτ
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  rw [Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul hk))]
  exact hσ _ _

/-- The tuples of a simplex sit near it. -/
theorem dist_le_of_mem_toTuples {σ : C(Splx n, X)} {d : ℝ} (hσ : ∀ t u, dist (σ t) (σ u) ≤ d)
    {w : N.Tuple n} (hw : w ∈ (N.toTuples n (single σ 1)).support) :
    dist (simplexPos σ) (N.tuplePos w) ≤ d + ε := by
  obtain ⟨_, ⟨t, rfl⟩, h⟩ := N.dist_lt_of_mem_toTuples (V := Set.range σ)
    (smallSupp_single (𝒰 := {Set.range σ}) (σ := σ) ⟨_, rfl, subset_rfl⟩ 1) hw 0
  exact (dist_triangle_right _ _ (σ t)).trans (add_le_add (hσ _ _) h.le)

/-- The homotopy of a simplex stays near it. -/
theorem dist_le_of_mem_retractionHomotopy (hε : 0 < ε) {σ : C(Splx n, X)} {d : ℝ}
    (hσ : ∀ t u, dist (σ t) (σ u) ≤ d) {τ : C(Splx (n + 1), X)}
    (hτ : τ ∈ (N.retractionHomotopy n (single σ 1)).support) :
    (∀ t u, dist (τ t) (τ u) ≤ d + 2 * ε) ∧ dist (simplexPos σ) (simplexPos τ) ≤ d + ε := by
  have h : ∀ t, ∃ s, dist (τ t) (σ s) < ε := fun t => by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := N.dist_lt_of_mem_retractionHomotopy hε (V := Set.range σ)
      (smallSupp_single (𝒰 := {Set.range σ}) (σ := σ) ⟨_, rfl, subset_rfl⟩ 1) hτ t
    exact ⟨s, hs⟩
  refine ⟨fun t u => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := h t
    obtain ⟨s', hs'⟩ := h u
    linarith [dist_triangle4 (τ t) (σ s) (σ s') (τ u), hσ s s', dist_comm (σ s') (τ u)]
  · obtain ⟨s, hs⟩ := h (vertices (n + 1) 0)
    exact (dist_triangle_right _ _ (σ s)).trans (add_le_add (hσ _ _) hs.le)

/-- A simplex of the straightening of a tuple is the straight simplex, which starts at the
position of the tuple. -/
theorem eq_of_mem_ofTuples {w : N.Tuple n} {τ : C(Splx n, X)}
    (hτ : τ ∈ (N.ofTuples n (single w 1)).support) :
    τ = N.realise w.1 ∧ dist (N.tuplePos w) (simplexPos τ) = 0 := by
  rw [ofTuples_single] at hτ
  obtain rfl := Finset.mem_singleton.1 (support_single_subset hτ)
  exact ⟨rfl, by rw [simplexPos, N.realise_vertex w.2, tuplePos, dist_self]⟩

/-- A face of a tuple sits near it. -/
theorem dist_le_of_mem_tupleBdry {w : N.Tuple (n + 1)} {v : N.Tuple n}
    (hv : v ∈ (N.tupleBdry n (single w 1)).support) :
    dist (N.tuplePos w) (N.tuplePos v) ≤ ε := by
  obtain ⟨j, hj⟩ := N.exists_of_mem_tupleBdry hv 0
  rw [tuplePos, tuplePos, hj]
  exact (N.dist_pos_lt w _ _).le

/-- Taking nearest tuples only sees the small chain. -/
theorem toTuples_comp_toSmall : N.toTuples n ∘ₗ toSmall N.cover n = N.toTuples n := by
  have hfix : ∀ {d : SChain X n}, SingularSubdivision.SmallSupp N.cover d →
      toSmall N.cover n d = d := fun {d} hd => by
    have key : d ∈ LinearMap.eqLocus (toSmall N.cover n) LinearMap.id := by
      rw [← d.sum_single]
      refine Submodule.sum_mem _ fun σ hσ => ?_
      show single σ (d σ) ∈ _
      rw [← smul_single_one σ (d σ)]
      refine Submodule.smul_mem _ _ ?_
      simpa [LinearMap.mem_eqLocus] using toSmall_of_isSmall (hd σ hσ)
    exact key
  refine LinearMap.ext fun d => ?_
  simp [toTuples, toNerve, hfix (smallSupp_toSmall N.cover_interior d)]

section Cochains

variable {G : Type*} [Group G] {M : Type*} [AddCommGroup M] (act : G →* AddMonoid.End M)
  (c : X → X → G) (a : Simplex X 1 → G)

/-- The coboundary of twisted cochains of the nerve. -/
def tupleCobdry (φ : N.Tuple n → M) : N.Tuple (n + 1) → M :=
  pullback act c N.tuplePos N.tuplePos (N.tupleBdry n) φ

/-- A twisted singular cochain on the straight simplices of the tuples. -/
def restrictCochain (φ : Simplex X n → M) : N.Tuple n → M :=
  pullback act c N.tuplePos simplexPos (N.ofTuples n) (φ ∘ SingularSimplex.ofMap)

/-- A cochain of the nerve on the nearest tuples of small simplices, and so on all simplices. -/
def extendCochain (φ : N.Tuple n → M) : Simplex X n → M :=
  smallCochain N.cover act a n fun σ =>
    pullback act c simplexPos N.tuplePos (N.toTuples n) φ (SingularSimplex.toMap σ)

variable {act c a} {ρ : ℝ} (hε : 0 < ε) (hρ : 8 * ε ≤ ρ) (hc : IsLocalCocycle ρ c)
include hε hρ hc

/-- The coboundary of the nerve squares to zero. -/
theorem tupleCobdry_tupleCobdry (φ : N.Tuple n → M) :
    N.tupleCobdry act c (N.tupleCobdry act c φ) = 0 := by
  funext w
  rw [tupleCobdry, tupleCobdry, ← pullback_comp act c hc _ _ φ w hε.le hε.le (by linarith)
    (fun v hv => N.dist_le_of_mem_tupleBdry hv)
    fun v _ u hu => N.dist_le_of_mem_tupleBdry hu,
    show N.tupleBdry n ∘ₗ N.tupleBdry (n + 1) = 0 from LinearMap.ext N.tupleBdry_tupleBdry,
    pullback_zero]

variable (hac : IsEdgeValue ρ c a) (ha : IsCocycle a)
include hac ha

/-- Restriction to the nerve is a cochain map. -/
theorem restrictCochain_cobdry (φ : Simplex X n → M) :
    N.restrictCochain act c (cobdry act a φ) =
      N.tupleCobdry act c (N.restrictCochain act c φ) := by
  funext w
  have h2 : ∀ {m} (v : N.Tuple m), IsSmall (diamCover ρ) (N.realise v.1) := fun v =>
    N.isSmall_realise (by linarith) v
  rw [restrictCochain, pullback_congr (ψ := pullback act c simplexPos simplexPos (sbdry X n)
      (φ ∘ SingularSimplex.ofMap)) act c _ w fun τ hτ => by
    obtain ⟨rfl, -⟩ := N.eq_of_mem_ofTuples hτ
    exact cobdry_ofMap act hac ha (h2 w) φ]
  rw [← pullback_comp act c hc _ _ _ w le_rfl (mul_nonneg zero_le_two hε.le) (by linarith)
      (fun τ hτ => (N.eq_of_mem_ofTuples hτ).2.le) fun τ hτ τ' hτ' => by
    obtain ⟨rfl, -⟩ := N.eq_of_mem_ofTuples hτ
    exact dist_le_of_mem_sbdry (dist_le_of_isSmall (N.isSmall_realise le_rfl w)) hτ']
  rw [show sbdry X n ∘ₗ N.ofTuples (n + 1) = N.ofTuples n ∘ₗ N.tupleBdry n from
    LinearMap.ext N.sbdry_ofTuples]
  exact pullback_comp act c hc _ _ _ w hε.le le_rfl (by linarith)
    (fun v hv => N.dist_le_of_mem_tupleBdry hv) fun v _ τ hτ => (N.eq_of_mem_ofTuples hτ).2.le

/-- Extension from the nerve is a cochain map. -/
theorem cobdry_extendCochain (φ : N.Tuple n → M) :
    cobdry act a (N.extendCochain act c a φ) =
      N.extendCochain act c a (N.tupleCobdry act c φ) := by
  rw [extendCochain, extendCochain, cobdry_smallCochain _ _ ha]
  refine smallCochain_congr act N.cover_interior ha fun σ hσ => ?_
  have hd : ∀ t u, dist (SingularSimplex.toMap σ t) (SingularSimplex.toMap σ u) ≤ ε :=
    fun t u => (N.dist_lt_of_isSmall hσ t u).le
  rw [show cobdry act a (fun σ => pullback act c simplexPos N.tuplePos (N.toTuples n) φ
      (SingularSimplex.toMap σ)) σ = pullback act c simplexPos simplexPos (sbdry X n)
        (pullback act c simplexPos N.tuplePos (N.toTuples n) φ) (SingularSimplex.toMap σ) from by
    conv_lhs => rw [← SingularSimplex.ofMap_toMap σ,
      cobdry_ofMap act hac ha (N.isSmall_diamCover (by linarith) hσ)]
    simp [Function.comp_def],
    ← pullback_comp act c hc _ _ φ _ hε.le (mul_nonneg zero_le_two hε.le) (by linarith)
      (fun τ hτ => dist_le_of_mem_sbdry hd hτ) (fun τ hτ w hw => by
        refine (N.dist_le_of_mem_toTuples (d := ε) (fun t u => ?_) hw).trans (by linarith)
        classical
        rw [sbdry_single] at hτ
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
        rw [Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul hk))]
        exact hd _ _),
    show N.toTuples n ∘ₗ sbdry X n = N.tupleBdry n ∘ₗ N.toTuples (n + 1) from
      LinearMap.ext fun d => (N.tupleBdry_toTuples d).symm]
  exact pullback_comp act c hc _ _ _ _ (mul_nonneg zero_le_two hε.le) hε.le (by linarith)
    (fun w hw => (N.dist_le_of_mem_toTuples hd hw).trans (by linarith))
    fun w _ v hv => N.dist_le_of_mem_tupleBdry hv

/-- A twisted cocycle of degree zero is fixed by the round trip. -/
theorem extendCochain_restrictCochain_zero {φ : Simplex X 0 → M} (hφ : cobdry act a φ = 0) :
    N.extendCochain act c a (N.restrictCochain act c φ) = φ := by
  conv_rhs => rw [eq_smallCochain_zero N.cover act hφ]
  rw [extendCochain]
  refine smallCochain_congr act N.cover_interior ha fun σ hσ => ?_
  set f := SingularSimplex.toMap σ
  have hd : ∀ t u, dist (f t) (f u) ≤ ε := fun t u => (N.dist_lt_of_isSmall hσ t u).le
  rw [restrictCochain, ← pullback_comp act c hc _ _ _ f (mul_nonneg zero_le_two hε.le) le_rfl
      (by linarith) (fun w hw => (N.dist_le_of_mem_toTuples hd hw).trans (by linarith))
      fun w _ τ hτ => (N.eq_of_mem_ofTuples hτ).2.le,
    show N.ofTuples 0 ∘ₗ N.toTuples 0 = LinearMap.id + sbdry X 0 ∘ₗ N.retractionHomotopy 0 from
      LinearMap.ext fun d => N.ofTuples_toTuples_zero d,
    pullback_add, Pi.add_apply, pullback_id act c (by linarith) hc]
  rw [pullback_comp act c hc _ _ _ f (r := 2 * ε) (s := 3 * ε) (mul_nonneg zero_le_two hε.le)
      (by linarith) (by linarith)
      (fun τ hτ => (N.dist_le_of_mem_retractionHomotopy hε hd hτ).2.trans (by linarith))
      fun τ hτ τ' hτ' => dist_le_of_mem_sbdry
        (fun t u => ((N.dist_le_of_mem_retractionHomotopy hε hd hτ).1 t u).trans (by linarith)) hτ',
    pullback_congr (ψ := 0) act c _ f fun τ hτ => by
      rw [← cobdry_ofMap act hac ha (σ := τ) ⟨Set.range τ, ?_, subset_rfl⟩ φ, hφ]
      · rfl
      · rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
        exact ((N.dist_le_of_mem_retractionHomotopy hε hd hτ).1 t u).trans (by linarith),
    pullback_zero_cochain, Pi.zero_apply, add_zero]
  simp [f]

/-- A twisted cocycle differs from its round trip through the nerve by a coboundary. -/
theorem exists_extendCochain_restrictCochain {φ : Simplex X (n + 1) → M}
    (hφ : cobdry act a φ = 0) :
    ∃ ψ, N.extendCochain act c a (N.restrictCochain act c φ) = φ + cobdry act a ψ := by
  let η : Simplex X n → M := fun τ => pullback act c simplexPos simplexPos
    (N.retractionHomotopy n) (φ ∘ SingularSimplex.ofMap) (SingularSimplex.toMap τ)
  have key : N.extendCochain act c a (N.restrictCochain act c φ) =
      smallCochain N.cover act a (n + 1) (φ + cobdry act a η) := by
    rw [extendCochain]
    refine smallCochain_congr act N.cover_interior ha fun σ hσ => ?_
    set f := SingularSimplex.toMap σ
    have hd : ∀ t u, dist (f t) (f u) ≤ ε := fun t u => (N.dist_lt_of_isSmall hσ t u).le
    rw [restrictCochain, ← pullback_comp act c hc _ _ _ f (mul_nonneg zero_le_two hε.le) le_rfl
        (by linarith) (fun w hw => (N.dist_le_of_mem_toTuples hd hw).trans (by linarith))
        fun w _ τ hτ => (N.eq_of_mem_ofTuples hτ).2.le,
      show N.ofTuples (n + 1) ∘ₗ N.toTuples (n + 1) = LinearMap.id +
          (sbdry X (n + 1) ∘ₗ N.retractionHomotopy (n + 1) +
            N.retractionHomotopy n ∘ₗ sbdry X n) from
        LinearMap.ext fun d => N.ofTuples_toTuples d,
      pullback_add, pullback_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      pullback_id act c (by linarith) hc]
    rw [pullback_comp act c hc (N.retractionHomotopy (n + 1)) (sbdry X (n + 1)) _ f (r := 2 * ε)
        (s := 3 * ε) (mul_nonneg zero_le_two hε.le) (by linarith) (by linarith)
        (fun τ hτ => (N.dist_le_of_mem_retractionHomotopy hε hd hτ).2.trans (by linarith))
        fun τ hτ τ' hτ' => dist_le_of_mem_sbdry
          (fun t u => ((N.dist_le_of_mem_retractionHomotopy hε hd hτ).1 t u).trans (by linarith))
          hτ',
      pullback_congr (ψ := 0) act c (N.retractionHomotopy (n + 1)) f fun τ hτ => by
        rw [← cobdry_ofMap act hac ha (σ := τ) ⟨Set.range τ, ?_, subset_rfl⟩ φ, hφ]
        · rfl
        · rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
          exact ((N.dist_le_of_mem_retractionHomotopy hε hd hτ).1 t u).trans (by linarith),
      pullback_zero_cochain, Pi.zero_apply, zero_add]
    rw [pullback_comp act c hc (sbdry X n) (N.retractionHomotopy n) _ f (r := ε)
        (s := 2 * ε) hε.le (mul_nonneg zero_le_two hε.le) (by linarith)
        (fun τ hτ => dist_le_of_mem_sbdry hd hτ) fun τ hτ τ' hτ' => by
      refine ((N.dist_le_of_mem_retractionHomotopy hε (d := ε) (fun t u => ?_) hτ').2).trans
        (by linarith)
      classical
      rw [sbdry_single] at hτ
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
      rw [Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul hk))]
      exact hd _ _]
    conv_rhs => rw [← SingularSimplex.ofMap_toMap σ,
      cobdry_ofMap act hac ha (N.isSmall_diamCover (by linarith) hσ)]
    simp [f, η, Function.comp_def]
  refine ⟨smallCochain N.cover act a n η - fun τ => ev act φ (hopOne N.cover a τ), ?_⟩
  have hsub : ∀ g h : Simplex X n → M,
      cobdry act a (g - h) = cobdry act a g - cobdry act a h := fun g h =>
    eq_sub_of_add_eq (by rw [← cobdry_add, sub_add_cancel])
  rw [key, smallCochain_add, ← cobdry_smallCochain _ _ ha, hsub]
  conv_rhs => arg 1; rw [eq_smallCochain_add N.cover act hφ]
  abel

/-- The round trip on the nerve is the twist of straightening and taking nearest tuples. -/
theorem restrictCochain_extendCochain (φ : N.Tuple n → M) :
    N.restrictCochain act c (N.extendCochain act c a φ) =
      pullback act c N.tuplePos N.tuplePos (N.toTuples n ∘ₗ N.ofTuples n) φ := by
  funext w
  rw [restrictCochain, pullback_congr (ψ := pullback act c simplexPos N.tuplePos (N.toTuples n) φ)
      act c _ w fun τ hτ => ?_]
  · refine (pullback_comp act c hc _ _ φ w le_rfl (s := 3 * ε) (by linarith) (by linarith)
      (fun τ hτ => (N.eq_of_mem_ofTuples hτ).2.le) fun τ hτ v hv => ?_).symm
    obtain ⟨rfl, -⟩ := N.eq_of_mem_ofTuples hτ
    exact (N.dist_le_of_mem_toTuples (dist_le_of_isSmall (N.isSmall_realise le_rfl w)) hv).trans
      (by linarith)
  · obtain ⟨rfl, -⟩ := N.eq_of_mem_ofTuples hτ
    have hd := dist_le_of_isSmall (N.isSmall_realise (le_refl (2 * ε)) w)
    have hsupp : SingularSubdivision.SmallSupp {Set.range (N.realise w.1)}
        (toSmall N.cover n (single (N.realise w.1) 1)) :=
      N.smallSupp_toSmall_of_mem
        (smallSupp_single (σ := N.realise w.1) ⟨_, Set.mem_singleton _, subset_rfl⟩ 1)
    have hrange : ∀ τ ∈ (toSmall N.cover n (single (N.realise w.1) 1)).support, ∀ t,
        τ t ∈ Set.range (N.realise w.1) := fun τ hτ t => by
      obtain ⟨U, rfl, hU⟩ := hsupp τ hτ
      exact hU ⟨t, rfl⟩
    rw [Function.comp_apply, extendCochain, smallCochain,
      ev_toSmallOne_ofMap act hac ha _ (N.isSmall_realise (by linarith) w)]
    simp only [Function.comp_def, SingularSimplex.toMap_ofMap]
    rw [← pullback_comp act c hc _ _ φ _ (r := 2 * ε) (s := 3 * ε) (mul_nonneg zero_le_two hε.le)
      (by linarith) (by linarith) (fun τ hτ => ?_) fun τ hτ v hv => ?_, toTuples_comp_toSmall]
    · obtain ⟨u, hu⟩ := hrange τ hτ (vertices n 0)
      exact (congrArg (dist _) hu.symm).trans_le (hd _ _)
    · refine (N.dist_le_of_mem_toTuples (d := 2 * ε) (fun t u => ?_) hv).trans (by linarith)
      obtain ⟨t', ht⟩ := hrange τ hτ t
      obtain ⟨u', hu⟩ := hrange τ hτ u
      rw [← ht, ← hu]
      exact hd _ _

end Cochains

end TopologicalFour.LTwo.Nerve
