/-
Maps into the complex of orbits carried by straight simplices.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.Carrier.Weights
import Canon.Lemmas.LowDimensionalTopology.Tower.Developed
import Canon.Lemmas.LowDimensionalTopology.Tower.Glue
import Canon.Lemmas.LowDimensionalTopology.Tower.TruncatedQuotient
import Canon.Lemmas.Triangulation.Realization

/-!
# Carriers of straight simplices

The simplices of a complex are straightened in a developed cone, compatibly with the group on
common faces, each with its vertices in the cone except at most one at a cusp.  The signs of the
differences of the distances to the finitely many elements in labels on a simplex cut the complex
into cells on which the labels are constant.  So the straight points are replaced by combinations
of the marks of their labels: this is a map of the complex into the complex of orbits with boundedly
many affine pieces, lifted on each simplex to a map with the same labels as the straight one.

## Main definitions and results

* `LowDimensionalTopology.Tower.straightAt`: the straight point.
* `LowDimensionalTopology.Tower.IsDeveloped.exists_straightCarrier`: the carrier and its lifts.
-/

open Set Filter Pointwise Diagram AbstractSimplicialComplex
open scoped Classical Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V}
  {q : Set G → V}

/-- The straight point with barycentric coordinates `x`, brought to time one. -/
def straightAt {n : ℕ} (τ : V →L[ℝ] ℝ) (z : Fin n → V) (x : Fin n → ℝ) : V :=
  (τ (∑ i, x i • z i))⁻¹ • ∑ i, x i • z i

omit [Group G] in
/-- If on the way to `w` the labels come from `F`, and comparisons in `F` at `v` hold at `w`, the
label of `v` is part of that of `w`. -/
theorem labels_subset_of_sides {F : Set G} {v w : V} (hv : labels B v ⊆ F)
    (hne : ∀ t ∈ Ioo (0 : ℝ) 1, (labels B ((1 - t) • v + t • w)).Nonempty ∧
      labels B ((1 - t) • v + t • w) ⊆ F)
    (hle : ∀ d ∈ F, ∀ e ∈ F, B d v ≤ B e v → B d w ≤ B e w) : labels B v ⊆ labels B w := by
  intro d hd
  have hlim : Tendsto (fun t : ℝ => (1 - t) • v + t • w) (𝓝[<] 1) (𝓝 w) := by
    have h : ContinuousAt (fun t : ℝ => (1 - t) • v + t • w) 1 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  refine (isClosed_setOf_mem_labels d).mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  obtain ⟨⟨e, he⟩, hsub⟩ := hne t ht
  refine fun e' => le_trans ?_ (he e')
  simp only [map_add, map_smul, smul_eq_mul]
  have := hle d (hv hd) e (hsub he) (hd e)
  nlinarith [hd e, ht.1, ht.2]

/-- The pieces of the carrier are below a tower. -/
theorem carrier_count_le {n N y J T : ℕ} (hJ : J ≤ n + 1 + T * (N * N)) (hT : T ≤ 2 ^ n)
    (hy : n + N + 8 ≤ y) :
    T * (((2 ^ (J * 2) + 1) * (2 ^ (J * 2) + 1)) ^ 2 ^ 2 ^ (J * 2) * 2 ^ 2 ^ (J * 2)) ≤
      iteratedExp 8 y := by
  have hlin : ∀ a, 8 ≤ a → 2 * a + 2 ≤ 2 ^ a := fun a ha => by
    have h1 := (Nat.lt_two_pow_self : a - 2 < 2 ^ (a - 2))
    have h2 : 2 ^ a = 2 ^ (a - 2) * 4 := by
      conv_lhs => rw [show a = a - 2 + 2 by omega, pow_add]
      norm_num
    omega
  have hJ2 : J * 2 ≤ iteratedExp 2 y := by
    have h1 : n + 1 ≤ 2 ^ (2 * y) :=
      (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : T * (N * N) ≤ 2 ^ (2 * y) :=
      calc T * (N * N) ≤ 2 ^ n * (2 ^ N * 2 ^ N) :=
            Nat.mul_le_mul hT (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
        _ = 2 ^ (n + (N + N)) := by rw [pow_add, pow_add]
        _ ≤ 2 ^ (2 * y) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 2 ^ (2 * y + 2) ≤ iteratedExp 2 y := by
      rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
      exact Nat.pow_le_pow_right two_pos (hlin y (by omega))
    have h4 : 2 ^ (2 * y + 2) = 4 * 2 ^ (2 * y) := by rw [pow_add]; ring
    omega
  have hM : 2 ^ (J * 2) ≤ iteratedExp 3 y := by
    rw [iteratedExp_succ]
    exact Nat.pow_le_pow_right two_pos hJ2
  have hy3 : y ≤ iteratedExp 3 y := self_le_iteratedExp 3 y
  have hexp : iteratedExp 6 y = 2 ^ 2 ^ 2 ^ iteratedExp 3 y := by
    rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_succ]
  refine le_trans ?_ (iteratedExp_le_iteratedExp (show 6 ≤ 8 by norm_num) le_rfl)
  rw [hexp]
  set Y := iteratedExp 3 y
  set m := 2 ^ (J * 2)
  have hn : n ≤ Y := by omega
  calc T * (((m + 1) * (m + 1)) ^ 2 ^ m * 2 ^ m)
      ≤ 2 ^ n * ((2 ^ Y * 2 ^ Y) ^ 2 ^ Y * 2 ^ Y) := by
        have hm : m + 1 ≤ 2 ^ Y := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hM)
        have hm' : 2 ^ m ≤ 2 ^ Y := Nat.pow_le_pow_right two_pos hM
        exact Nat.mul_le_mul hT (Nat.mul_le_mul
          ((Nat.pow_le_pow_left (Nat.mul_le_mul hm hm) _).trans
            (Nat.pow_le_pow_right (by positivity) hm')) hm')
    _ = 2 ^ (n + ((Y + Y) * 2 ^ Y + Y)) := by
        rw [← pow_add, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ 2 ^ 2 ^ Y := by
        refine Nat.pow_le_pow_right two_pos
          (le_trans ?_ (Nat.pow_le_pow_right two_pos (hlin Y (by omega))))
        rw [show 2 * Y + 2 = Y + Y + 2 by omega, pow_add, pow_add]
        have h1 : Y ≤ 2 ^ Y := Nat.lt_two_pow_self.le
        nlinarith

namespace IsDeveloped

variable (h : IsDeveloped ρ B τ future C q)
include h

/-- The combination of the marks has the least label of the weights. -/
theorem labels_markSum {w : Set G →₀ ℝ} (hw : IsLabelWeight (labels B '' C) w) {A : Set G}
    (hA : A ∈ w.support) (hmin : ∀ A' ∈ w.support, A ⊆ A') :
    labels B ((τ (markSum q w))⁻¹ • markSum q w) = A := by
  obtain ⟨-, u, hu, huv, hsum⟩ := h.exists_chainWeight hw
  have hg := h.labelling.isGreatest_support hu
  rw [hsum] at hg
  refine Subset.antisymm ((h.mem_of_weight hw).2 A hA) (hmin _ (Finsupp.mem_support_iff.2 ?_))
  intro h0
  exact Finsupp.mem_support_iff.1 hg.1 (by rw [huv, h0, zero_mul, zero_div])

/-- A straight point is a point of the slice, in the cone off the vertices at cusps. -/
theorem straight_spec {n : ℕ} {s A : Finset (Fin n)} {z : Fin n → V} (hC : C.Nonempty)
    (hA : (s ∩ A).card ≤ 1) (hfut : ∀ i ∈ s, i ∉ A → z i ∈ future)
    (hcusp : ∀ i ∈ s, i ∈ A → 0 < τ (z i) ∧ (τ (z i))⁻¹ • z i ∈ C ∧ z i ∉ future)
    {x : Fin n → ℝ} (hx : x ∈ closedFace s) :
    0 < τ (∑ i, x i • z i) ∧ straightAt τ z x ∈ C ∧
      ((∀ a ∈ A, x a ≠ 1) → ∑ i, x i • z i ∈ future) ∧
      ((∃ a ∈ A, x a = 1) → (labels B (∑ i, x i • z i)).Infinite) := by
  by_cases hi : ∃ i ∈ s, i ∉ A ∧ x i ≠ 0
  · obtain ⟨i₀, hs₀, hA₀, hx₀⟩ := hi
    have hclosure : ∀ i ∈ s, z i ∈ closure future := fun i hi => by
      by_cases hiA : i ∈ A
      · obtain ⟨hpos, hmem, -⟩ := hcusp i hi hiA
        simpa [hpos.ne'] using h.labelSpace.smul_closure hpos (h.subset_closure hmem)
      · exact _root_.subset_closure (hfut i hi hiA)
    let z' : Fin n → V := fun i => if i ∈ s then z i else z i₀
    have heq : ∑ i, x i • z i = ∑ i, x i • z' i := Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ s
      · simp [z', hi]
      · simp [hx.2 i hi]
    have hmem : ∑ i, x i • z i ∈ future := heq ▸ h.labelSpace.sum_mem_future hx.1.1
      (fun i => by
        simp only [z']
        split_ifs with hi
        exacts [hclosure i hi, hclosure i₀ hs₀])
      ((hx.1.1 i₀).lt_of_ne' hx₀) (by simpa [z', hs₀] using hfut i₀ hs₀ hA₀)
    obtain ⟨c, hc⟩ := hC
    have hne : ∑ i, x i • z i ≠ 0 := fun h0 =>
      h.labelSpace.zero_notMem (by rw [h.time_eq c hc]; exact one_ne_zero) (h0 ▸ hmem)
    have hpos := h.labelSpace.time_pos _ (_root_.subset_closure hmem) hne
    refine ⟨hpos, h.mem_of_future _ (h.labelSpace.smul_mem _ hmem _ (inv_pos.2 hpos)) ?_,
      fun _ => hmem, fun ⟨a, ha, hxa⟩ => absurd hx₀ (not_not.2 ?_)⟩
    · rw [straightAt, map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    · have hne' : i₀ ≠ a := fun he => hA₀ (he ▸ ha)
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i₀, a})
        fun i _ _ => hx.1.1 i
      rw [Finset.sum_pair hne', hx.1.2, hxa] at this
      linarith [hx.1.1 i₀]
  · push Not at hi
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.1.2.trans_ne one_ne_zero)
    have has : a ∈ s := mem_of_mem_closedFace_of_ne_zero hx ha
    have haA : a ∈ A := by_contra fun haA => ha (hi a has haA)
    have hzero : ∀ i, i ≠ a → x i = 0 := fun i hia => by_contra fun hxi => hia <| by
      have hi' := mem_of_mem_closedFace_of_ne_zero hx hxi
      exact Finset.card_le_one.1 hA i
        (Finset.mem_inter.2 ⟨hi', by_contra fun h' => hxi (hi i hi' h')⟩) a
        (Finset.mem_inter.2 ⟨has, haA⟩)
    have hone : x a = 1 := by
      rw [← hx.1.2, Finset.sum_eq_single a (fun i _ => hzero i) (by simp)]
    have hv : ∑ i, x i • z i = z a := by
      rw [Finset.sum_eq_single a (fun i _ hia => by simp [hzero i hia]) (by simp), hone, one_smul]
    obtain ⟨hpos, hmem, hnot⟩ := hcusp a has haA
    refine ⟨hv.symm ▸ hpos, by rwa [straightAt, hv], fun hall => absurd hone (hall a haA),
      fun _ => hv.symm ▸ ?_⟩
    rw [← labels_smul (inv_pos.2 hpos)]
    refine h.infinite_of_notMem _ hmem fun hf => hnot ?_
    simpa [hpos.ne'] using h.labelSpace.smul_mem _ hf _ hpos

/-- **The straight carrier.**  A complex straightened in a developed cone maps to the complex of
orbits with boundedly many affine pieces, with lifts on the simplices that have the labels of the
straight points. -/
theorem exists_straightCarrier (hC : C.Nonempty) [Fintype (ChainOrbit (labels B '' C))] {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (z : Finset (Fin n) → Fin n → V)
    (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1)
    (hglue : ∀ s ∈ K.faces, ∀ u ⊆ s, u.Nonempty → ∃ g, ∀ i ∈ u, z s i = ρ g (z u i))
    (hfut : ∀ s ∈ K.faces, ∀ i ∈ s, i ∉ A → z s i ∈ future)
    (hcusp : ∀ s ∈ K.faces, ∀ i ∈ s, i ∈ A →
      0 < τ (z s i) ∧ (τ (z s i))⁻¹ • z s i ∈ C ∧ z s i ∉ future)
    {N : ℕ} (F : Finset (Fin n) → Finset G) (hN : ∀ s ∈ K.faces, (F s).card ≤ N)
    (hF : ∀ s ∈ K.faces, ∀ x ∈ closedFace s,
      (∀ a ∈ A, x a ≠ 1) → labels B (∑ i, x i • z s i) ⊆ F s) :
    ∃ (φ : (Fin n → ℝ) → ChainOrbit (labels B '' C) → ℝ)
      (ψ : Finset (Fin n) → (Fin n → ℝ) → V),
      ContinuousOn φ K.stdRealization ∧
      MapsTo φ K.stdRealization (chainComplex (labels B '' C)).stdRealization ∧
      HasPiecesOn (iteratedExp 8 (n + N + Fintype.card (ChainOrbit (labels B '' C)) + 8)) φ
        K.stdRealization ∧
      (∀ s ∈ K.faces, ContinuousOn (ψ s) (closedFace s) ∧
        ∀ x ∈ closedFace s, ψ s x ∈ C ∧
          φ x = developedPoint B τ C q (ψ s x) ∧
          labels B (ψ s x) = labels B (straightAt τ (z s) x) ∧
          ((∀ a ∈ A, x a ≠ 1) → ψ s x ∈ future) ∧
          (∀ a ∈ A, x a = 1 → ∃ v, IsCuspVertex v ∧ φ x v = 1)) ∧
      (∀ s ∈ K.faces, ∀ u ⊆ s, u.Nonempty → ∀ g, (∀ i ∈ u, z s i = ρ g (z u i)) →
        ∀ x ∈ closedFace u, ψ s x = actOnSlice ρ τ g (ψ u x)) := by
  let T : Finset (Finset (Fin n)) := Finset.univ.filter (· ∈ K.faces)
  let J := Fin n ⊕ Unit ⊕ (Σ s : T, {d // d ∈ F s.1} × {d // d ∈ F s.1})
  let sides : J → (Fin n → ℝ) →ᵃ[ℝ] ℝ := Sum.elim (fun i => (LinearMap.proj i).toAffineMap)
    (Sum.elim (fun _ => (∑ i, LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap -
        AffineMap.const ℝ _ 1)
      fun j => ((B j.2.1.1 - B j.2.2.1).toLinearMap ∘ₗ
        Fintype.linearCombination ℝ (z j.1.1)).toAffineMap)
  -- a point on all sides of a point of a face is in that face
  have hface : ∀ {s : Finset (Fin n)} {x y : Fin n → ℝ}, x ∈ closedFace s →
      sideLabel sides y ≤ sideLabel sides x → y ∈ closedFace s := by
    intro s x y hx hle
    rw [sideLabel_le_iff] at hle
    have hi : ∀ i, (0 ≤ x i → 0 ≤ y i) ∧ (x i ≤ 0 → y i ≤ 0) := fun i => by
      simpa [sides] using hle (.inl i)
    have h1 := hle (.inr (.inl ()))
    simp only [sides, Sum.elim_inr, Sum.elim_inl, AffineMap.coe_sub, Pi.sub_apply,
      LinearMap.coe_toAffineMap, LinearMap.sum_apply, LinearMap.proj_apply, AffineMap.const_apply,
      hx.1.2, sub_self, le_refl, forall_const, sub_nonneg, sub_nonpos] at h1
    exact ⟨⟨fun i => (hi i).1 (hx.1.1 i), le_antisymm h1.2 h1.1⟩, fun i his =>
      le_antisymm ((hi i).2 (hx.2 i his).le) ((hi i).1 (hx.2 i his).ge)⟩
  obtain ⟨p, hl⟩ := exists_isCellLabelling_sides (h := sides) K.isCompact_realization
    fun x hx y hle => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      exact closedFace_subset_realization K hs (hface hxs hle)
  choose! W hW hWp using fun x (hx : x ∈ K.stdRealization) => (hl.existsUnique_weight hx).exists
  -- the labels grow on more sides
  have hmono : ∀ {s}, s ∈ K.faces → ∀ {x y : Fin n → ℝ}, x ∈ closedFace s →
      sideLabel sides y ≤ sideLabel sides x →
      labels B (∑ i, x i • z s i) ⊆ labels B (∑ i, y i • z s i) := by
    intro s hs x y hx hle
    have hy := hface hx hle
    by_cases hcase : ∀ a ∈ A, x a ≠ 1
    · refine labels_subset_of_sides (F := (F s : Set G)) (hF s hs x hx hcase) (fun t ht => ?_)
        fun d hd e he hde => ?_
      · have hm : (1 - t) • x + t • y ∈ closedFace s := convex_closedFace s hx hy
          (by linarith [ht.2]) ht.1.le (by ring)
        have hcase' : ∀ a ∈ A, ((1 - t) • x + t • y) a ≠ 1 := fun a ha he => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
          have hx1 : x a < 1 := lt_of_le_of_ne (hx.1.2 ▸ Finset.single_le_sum
            (fun i _ => hx.1.1 i) (Finset.mem_univ a)) (hcase a ha)
          have hy1 : y a ≤ 1 := hy.1.2 ▸ Finset.single_le_sum
            (fun i _ => hy.1.1 i) (Finset.mem_univ a)
          nlinarith [ht.1, ht.2]
        have hv : (1 - t) • (∑ i, x i • z s i) + t • ∑ i, y i • z s i =
            ∑ i, ((1 - t) • x + t • y) i • z s i := by
          simp [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
        rw [hv]
        exact ⟨(h.labelSpace.finite_labels ((h.straight_spec hC (hA s hs) (hfut s hs) (hcusp s hs)
          hm).2.2.1 hcase')).2, hF s hs _ hm hcase'⟩
      · have := (sideLabel_le_iff.1 hle
          (.inr (.inr ⟨⟨s, by simp [T, hs]⟩, ⟨d, hd⟩, e, he⟩))).2
        simp only [sides, Sum.elim_inr, LinearMap.coe_toAffineMap, LinearMap.comp_apply,
          Fintype.linearCombination_apply, ContinuousLinearMap.coe_coe,
          sub_apply, sub_nonpos] at this
        exact this hde
    · push Not at hcase
      obtain ⟨a, -, hxa⟩ := hcase
      have hsing : x ∈ closedFace {a} := by
        refine ⟨hx.1, fun i hi => ?_⟩
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, a})
          fun j _ _ => hx.1.1 j
        rw [Finset.sum_pair (by simpa using hi), hx.1.2, hxa] at this
        linarith [hx.1.1 i]
      have hy' := hface hsing hle
      have hxy : y = x := funext fun i => by
        by_cases hi : i = a
        · subst hi
          have := hy'.1.2
          rw [Finset.sum_eq_single i (fun j _ hj => hy'.2 j (by simpa using hj)) (by simp)] at this
          rw [this, hxa]
        · rw [hy'.2 i (by simpa using hi), hsing.2 i (by simpa using hi)]
      rw [hxy]
  let η : Finset (Fin n) → (Finset (J × Bool))ᵒᵈ → Set G :=
    fun s σ => labels B (∑ i, p σ i • z s i)
  let W' : Finset (Fin n) → (Fin n → ℝ) → Set G →₀ ℝ := fun s x => (W x).mapDomain (η s)
  have hreal : ∀ {s}, s ∈ K.faces → closedFace s ⊆ K.stdRealization :=
    fun hs => closedFace_subset_realization K hs
  have hmark : ∀ {s}, s ∈ K.faces → ∀ {x}, x ∈ closedFace s →
      ((W x).support : Set (Finset (J × Bool))ᵒᵈ) ⊆ Iic (sideLabel sides x) ∧
      ∀ σ ∈ (W x).support, p σ ∈ closedFace s ∧ sideLabel sides (p σ) = σ := by
    intro s hs x hx
    have hg := hl.isGreatest_support (hW x (hreal hs hx))
    rw [hWp x (hreal hs hx)] at hg
    refine ⟨hg.2, fun σ hσ => ?_⟩
    obtain ⟨-, hlab⟩ := hl.mark_of_mem ((hW x (hreal hs hx)).2.2.1 hσ)
    exact ⟨hface hx (by rw [hlab]; exact hg.2 hσ), hlab⟩
  have hspec : ∀ {s}, s ∈ K.faces → ∀ {x}, x ∈ closedFace s →
      IsLabelWeight (labels B '' C) (W' s x) ∧
      labels B ((τ (markSum q (W' s x)))⁻¹ • markSum q (W' s x)) =
        labels B (∑ i, x i • z s i) := by
    intro s hs x hx
    have hwx := hW x (hreal hs hx)
    obtain ⟨hle, hin⟩ := hmark hs hx
    have hval : ∀ A', W' s x A' = ∑ σ ∈ (W x).support with η s σ = A', W x σ := fun A' => by
      simp only [W', Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply,
        Finsupp.single_apply, Finset.sum_filter]
    have hsupp : ∀ A' ∈ (W' s x).support, ∃ σ ∈ (W x).support, η s σ = A' := fun A' hA' =>
      Finset.mem_image.1 (Finsupp.mapDomain_support hA')
    have hweight : IsLabelWeight (labels B '' C) (W' s x) := by
      refine ⟨fun A' => hval A' ▸ Finset.sum_nonneg fun σ _ => hwx.1 σ, fun A' hA' => ?_, ?_, ?_⟩
      · obtain ⟨σ, hσ, rfl⟩ := hsupp A' hA'
        obtain ⟨hpos, hmem, -⟩ := h.straight_spec hC (hA s hs) (hfut s hs) (hcusp s hs) (hin σ hσ).1
        exact ⟨_, hmem, labels_smul (inv_pos.2 hpos) _⟩
      · intro A₁ hA₁ A₂ hA₂ _
        obtain ⟨σ₁, hσ₁, rfl⟩ := hsupp A₁ hA₁
        obtain ⟨σ₂, hσ₂, rfl⟩ := hsupp A₂ hA₂
        rcases hwx.2.2.2.total hσ₁ hσ₂ with hle' | hle'
        · exact .inr (hmono hs (hin σ₂ hσ₂).1 (by rw [(hin σ₁ hσ₁).2, (hin σ₂ hσ₂).2]; exact hle'))
        · exact .inl (hmono hs (hin σ₁ hσ₁).1 (by rw [(hin σ₁ hσ₁).2, (hin σ₂ hσ₂).2]; exact hle'))
      · exact (Finsupp.sum_mapDomain_index (h := fun _ (a : ℝ) => a) (fun _ => rfl)
          fun _ _ _ => rfl).trans hwx.2.1
    have htop : sideLabel sides x ∈ (W x).support := by
      have := (hl.isGreatest_support hwx).1
      rwa [hWp x (hreal hs hx)] at this
    have heq : η s (sideLabel sides x) = labels B (∑ i, x i • z s i) :=
      Subset.antisymm (hmono hs (hin _ htop).1 (hin _ htop).2.ge)
        (hmono hs hx (hin _ htop).2.le)
    refine ⟨hweight, h.labels_markSum hweight (Finsupp.mem_support_iff.2 ?_) fun A' hA' => ?_⟩
    · refine ((?_ : 0 < W x (sideLabel sides x)).trans_le (hval _ ▸ Finset.single_le_sum
        (f := fun σ => W x σ) (fun σ _ => hwx.1 σ) (Finset.mem_filter.2 ⟨htop, heq⟩))).ne'
      exact (hwx.1 _).lt_of_ne' (Finsupp.mem_support_iff.1 htop)
    · obtain ⟨σ, hσ, rfl⟩ := hsupp A' hA'
      exact hmono hs hx ((hin σ hσ).2.le.trans (hle hσ))
  have hglue' : ∀ {s}, s ∈ K.faces → ∀ {u}, u ⊆ s → u.Nonempty → ∀ g,
      (∀ i ∈ u, z s i = ρ g (z u i)) → ∀ {x}, x ∈ closedFace u →
      W' s x = (W' u x).mapDomain (g • ·) := by
    intro s hs u hus hne g hg x hx
    have hu := (K.isRelLowerSet_faces hs).2 hus hne
    simp only [W', ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_congr fun σ hσ => ?_
    show labels B _ = g • labels B _
    rw [← h.labelSpace.labels_map, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ u
    · rw [map_smul, hg i hi]
    · simp [((hmark hu hx).2 σ hσ).1.2 i hi]
  let φ : (Fin n → ℝ) → ChainOrbit (labels B '' C) → ℝ := fun x =>
    modelPoint (labels B '' C) (W' (Finset.univ.filter fun i => x i ≠ 0) x)
  let ψ : Finset (Fin n) → (Fin n → ℝ) → V := fun s x =>
    (τ (markSum q (W' s x)))⁻¹ • markSum q (W' s x)
  have hφ : ∀ {s}, s ∈ K.faces → ∀ {x}, x ∈ closedFace s →
      φ x = modelPoint (labels B '' C) (W' s x) := by
    intro s hs x hx
    set u := Finset.univ.filter fun i => x i ≠ 0
    have hus : u ⊆ s := fun i hi => mem_of_mem_closedFace_of_ne_zero hx (Finset.mem_filter.1 hi).2
    have hne : u.Nonempty := by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.1.2.trans_ne one_ne_zero)
      exact ⟨i, by simp [u, hi]⟩
    have hxu : x ∈ closedFace u := ⟨hx.1, fun i hi => by simpa [u] using hi⟩
    obtain ⟨g, hg⟩ := hglue s hs u hus hne
    rw [hglue' hs hus hne g hg hxu, h.family.modelPoint_mapDomain
      (hspec ((K.isRelLowerSet_faces hs).2 hus hne) hxu).1]
  have hpush : ∀ {s}, s ∈ K.faces → ∀ x ∈ closedFace s, ∀ u,
      IsChainWeight K.stdRealization (sideLabel sides) u → (u.sum fun σ a => a • p σ) = x →
      φ x = modelPoint (labels B '' C) (u.mapDomain (η s)) := fun hs x hx u hu hux => by
    rw [hφ hs hx, hl.weight_unique hu (hW x (hreal hs hx))
      (hux.trans (hWp x (hreal hs hx)).symm)]
  have hunion : K.stdRealization = ⋃ i : Fin T.card, closedFace (T.equivFin.symm i).1 := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => hreal ?_)
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨T.equivFin ⟨s, by simp [T, hs]⟩, by simpa using hxs⟩
    · exact (Finset.mem_filter.1 (T.equivFin.symm i).2).2
  have hT : ∀ i, (T.equivFin.symm i).1 ∈ K.faces := fun i =>
    (Finset.mem_filter.1 (T.equivFin.symm i).2).2
  refine ⟨φ, ψ, ?_, ?_, ?_, fun s hs => ⟨?_, fun x hx => ?_⟩, fun s hs u hus hne g hg x hx => ?_⟩
  · rw [hunion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion (fun i => isClosed_closedFace _)
      fun i => hl.continuousOn_modelPoint _ (hreal (hT i)) (hpush (hT i))
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    rw [hφ hs hxs]
    exact (hspec hs hxs).1.modelPoint_mem
  · rw [hunion]
    refine (HasPiecesOn.iUnion fun i =>
      hl.hasPiecesOn_modelPoint _ (hreal (hT i)) (hpush (hT i))).mono ?_
    simp only [Fintype.card_orderDual, Fintype.card_finset, Fintype.card_prod, Fintype.card_bool]
    refine carrier_count_le (n := n) (N := N) ?_ ((Finset.card_le_univ T).trans_eq (by simp))
      (by omega)
    simp only [J, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_unit, ← Nat.add_assoc]
    refine Nat.add_le_add_left ((Finset.sum_le_sum fun s _ => Nat.mul_le_mul
      (hN s.1 (Finset.mem_filter.1 s.2).2) (hN s.1 (Finset.mem_filter.1 s.2).2)).trans ?_) _
    simp
  · have hcont : ContinuousOn (fun x => markSum q (W' s x)) K.stdRealization := by
      refine hl.continuousOn (q := fun σ => q (η s σ)) (fun x hx u hu hux => ?_) (toFinite _)
      show markSum q (W' s x) = _
      simp only [W']
      rw [hl.weight_unique (hW x hx) hu ((hWp x hx).trans hux.symm), markSum,
        Finsupp.sum_mapDomain_index (h := fun (A' : Set G) (a : ℝ) => a • q A')
          (fun A' => zero_smul ℝ (q A')) fun A' a b => add_smul a b (q A')]
    exact ((τ.continuous.comp_continuousOn (hcont.mono (hreal hs))).inv₀ fun x hx =>
      (h.exists_chainWeight (hspec hs hx).1).1.ne').smul (hcont.mono (hreal hs))
  · obtain ⟨hw, hlab⟩ := hspec hs hx
    obtain ⟨hpos, -, hfin, hinf⟩ := h.straight_spec hC (hA s hs) (hfut s hs) (hcusp s hs) hx
    have hmem := (h.mem_of_weight hw).1
    have hdev : φ x = developedPoint B τ C q (ψ s x) := by
      rw [hφ hs hx, developedPoint, h.markWeight_eq hw]
    refine ⟨hmem, hdev, by rw [straightAt, labels_smul (inv_pos.2 hpos)]; exact hlab,
      fun hall => by_contra fun hnot => ?_, fun a ha hxa => ?_⟩
    · exact h.infinite_of_notMem _ hmem hnot (hlab ▸ (h.labelSpace.finite_labels (hfin hall)).1)
    · rw [hdev]
      refine h.developedPoint_cusp hmem fun hf => ?_
      exact hinf ⟨a, ha, hxa⟩ (hlab ▸ (h.labelSpace.finite_labels hf).1)
  · have hu := (hspec ((K.isRelLowerSet_faces hs).2 hus hne) hx).1
    have hmem := (h.mem_of_weight hu).1
    show (τ (markSum q (W' s x)))⁻¹ • markSum q (W' s x) = _
    rw [hglue' hs hus hne g hg hx]
    obtain ⟨hmem', hact⟩ := h.markWeight_act hmem g
    rw [h.markWeight_eq hu] at hact
    have := (h.markWeight_spec hmem').2
    rwa [hact] at this

end IsDeveloped

end LowDimensionalTopology.Tower
