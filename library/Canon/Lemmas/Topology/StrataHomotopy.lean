import Canon.Lemmas.Topology.BipartiteRealization
import Canon.Lemmas.Topology.ConeHomotopy
import Canon.Lemmas.Topology.StrataWeights
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Straightening a map along a cover in three strata

With weights subordinate to a cover in three strata, a map of a compact space is moved, rank by
rank, to a map through cones over the finite graph of the sets of ranks `0` and `1`, one cone for
each set of rank `2`. It is null-homotopic as soon as the map of the graph has a null-homotopy that
extends over each cone.

* `StrataCover.Weights.graphRel`, `StrataCover.Weights.below`: the graph and its parts.
* `StrataCover.Weights.exists_coneForm`: the statement.
-/

open Set Topology unitInterval BipartiteRealization

namespace StrataCover

/-- Homotopies on disjointly supported closed sets glue with one outside them. -/
theorem exists_glue_supported {Y Z K : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace K] {ι : Type*} [Fintype ι] (w : ι → C(K, ℝ)) (δ : ℝ)
    (huniq : ∀ i j k, δ ≤ w i k → δ ≤ w j k → i = j)
    (F : ∀ i, C(Y × {k // δ ≤ w i k}, Z)) (G : C(Y × {k // ∀ i, w i k ≤ δ}, Z))
    (h : ∀ i y k (hk : δ ≤ w i k) (hk' : ∀ j, w j k ≤ δ), F i (y, ⟨k, hk⟩) = G (y, ⟨k, hk'⟩)) :
    ∃ H : C(Y × K, Z), (∀ i y k (hk : δ ≤ w i k), H (y, k) = F i (y, ⟨k, hk⟩)) ∧
      ∀ y k (hk : ∀ i, w i k ≤ δ), H (y, k) = G (y, ⟨k, hk⟩) := by
  classical
  have hout : ∀ k, (¬∃ i, δ ≤ w i k) → ∀ i, w i k ≤ δ := fun k hk i =>
    le_of_lt (not_le.1 fun h => hk ⟨i, h⟩)
  let H : Y × K → Z := fun p =>
    if hp : ∃ i, δ ≤ w i p.2 then F hp.choose (p.1, ⟨p.2, hp.choose_spec⟩)
    else G (p.1, ⟨p.2, hout p.2 hp⟩)
  have hF : ∀ i y k (hk : δ ≤ w i k), H (y, k) = F i (y, ⟨k, hk⟩) := fun i y k hk => by
    have hp : ∃ i, δ ≤ w i k := ⟨i, hk⟩
    have he := huniq _ i k hp.choose_spec hk
    simp only [H, dif_pos hp]
    generalize hp.choose_spec = hj
    revert hj
    rw [he]
    exact fun _ => rfl
  have hG : ∀ y k (hk : ∀ i, w i k ≤ δ), H (y, k) = G (y, ⟨k, hk⟩) := fun y k hk => by
    by_cases hp : ∃ i, δ ≤ w i k
    · simp only [H, dif_pos hp]
      exact h _ _ _ hp.choose_spec hk
    · simp only [H, dif_neg hp]
  let S : Option ι → Set (Y × K) := fun o =>
    o.elim {p | ∀ i, w i p.2 ≤ δ} fun i => {p | δ ≤ w i p.2}
  refine ⟨⟨H, (locallyFinite_of_finite S).continuous ?_ ?_ ?_⟩, hF, hG⟩
  · refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
    by_cases hp : ∃ i, δ ≤ w i p.2
    · exact ⟨some hp.choose, hp.choose_spec⟩
    · exact ⟨none, hout p.2 hp⟩
  · rintro (_ | i)
    · simp only [S, Option.elim_none, Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
  · rintro (_ | i)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (G.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2))).congr fun p => ?_
      exact (hG p.1.1 p.1.2 p.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((F i).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2))).congr fun p => ?_
      exact (hF i p.1.1 p.1.2 p.2).symm

variable {X : Type*} [TopologicalSpace X] {P₀ P₁ P₂ : Type*} {𝒱 : StrataCover X P₀ P₁ P₂}
  {K : Type} [TopologicalSpace K] {f : C(K, X)}

namespace Weights

variable (W : 𝒱.Weights f)

/-- The incidence of the sets of ranks `0` and `1` in use. -/
def graphRel (i : Fin W.n₀) (l : Fin W.n₁) : Prop := 𝒱.r₀₁ (W.idx₀ i) (W.idx₁ l)

/-- The sets of ranks `0` and `1` in use below one of rank `2`. -/
def below (c : Fin W.n₂) : Set (Fin W.n₀ ⊕ Fin W.n₁) :=
  Sum.elim (fun i => 𝒱.r₀₂ (W.idx₀ i) (W.idx₂ c)) fun l => 𝒱.r₁₂ (W.idx₁ l) (W.idx₂ c)

/-- A part of the graph lies in the graph. -/
theorem carrier_subset {c : Fin W.n₂} {z : Fin W.n₀ ⊕ Fin W.n₁ → ℝ}
    (hz : z ∈ carrier W.graphRel (W.below c)) : z ∈ carrier W.graphRel univ :=
  ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun _ _ => trivial⟩

/-- Weights on the graph: where one of rank `0` is chosen, all of that rank is there. -/
theorem sum_eq_of_unique {n : ℕ} {w : Fin n → C(K, ℝ)} {k : K}
    (hu : ∀ i j, w i k ≠ 0 → w j k ≠ 0 → i = j) {i : Fin n} (hi : w i k ≠ 0) :
    ∑ j, w j k = w i k :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
    by_contra h; exact hj (hu j i h hi)

/-- A unit ramp. -/
theorem ramp_eq_zero {x a b : ℝ} (hab : a < b) (hx : x ≤ a) :
    projIcc 0 1 zero_le_one ((x - a) / (b - a)) = (0 : I) :=
  projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The end of a unit ramp. -/
theorem ramp_eq_one {x a b : ℝ} (hab : a < b) (hx : b ≤ x) :
    projIcc 0 1 zero_le_one ((x - a) / (b - a)) = (1 : I) :=
  projIcc_of_right_le _ (by rw [le_div_iff₀ (by linarith)]; linarith)

variable [CompactSpace K] [T2Space K]

/-- **Straightening.** There are a map of the graph and cones over its parts such that `f` is
null-homotopic whenever a null-homotopy of the graph extends over all the cones. -/
theorem exists_coneForm :
    ∃ (β : C(carrier W.graphRel univ, X)) (a : Fin W.n₂ → X)
      (h : ∀ c, C(I × carrier W.graphRel (W.below c), X)),
      (∀ c z, h c (0, z) = β ⟨z, W.carrier_subset z.2⟩) ∧ (∀ c z, h c (1, z) = a c) ∧
      ∀ (x₀ : X) (N : C(I × carrier W.graphRel univ, X)) (q : Fin W.n₂ → C(I, X))
        (E : ∀ c, C(I × (I × carrier W.graphRel (W.below c)), X)),
        (∀ z, N (0, z) = β z) → (∀ z, N (1, z) = x₀) →
        (∀ c, q c 0 = a c) → (∀ c, q c 1 = x₀) →
        (∀ c u z, E c (0, (u, z)) = h c (u, z)) → (∀ c u z, E c (1, (u, z)) = x₀) →
        (∀ c s z, E c (s, (0, z)) = N (s, ⟨z, W.carrier_subset z.2⟩)) →
        (∀ c s z, E c (s, (1, z)) = q c s) → f.Homotopic (ContinuousMap.const K x₀) := by
  classical
  -- rank 0: near the sets of rank 0 the map becomes constant
  let χ : ℝ → I := fun x => projIcc 0 1 zero_le_one ((x - 1 / 8) / (1 / 4 - 1 / 8))
  have hχ : Continuous χ := continuous_projIcc.comp (by fun_prop)
  have hχ0 : ∀ x, x ≤ 1 / 8 → χ x = 0 := fun x hx => ramp_eq_zero (by norm_num) hx
  have hχ1 : ∀ x, 1 / 4 ≤ x → χ x = 1 := fun x hx => ramp_eq_one (by norm_num) hx
  have hcl : ∀ (w : C(K, ℝ)) (δ : ℝ), CompactSpace {k // δ ≤ w k} := fun w δ =>
    isCompact_iff_compactSpace.1 (isClosed_le continuous_const w.continuous).isCompact
  have hne8 : ∀ {x : ℝ}, 1 / 8 ≤ x → x ≠ 0 := fun hx h => by rw [h] at hx; norm_num at hx
  have hA : ∀ i, ∃ (p : 𝒱.V₀ (W.idx₀ i)) (F : C(I × {k // (1 / 8 : ℝ) ≤ W.w₀ i k}, X)),
      (∀ k, F (0, k) = f k) ∧ (∀ s k, F (s, k) ∈ 𝒱.V₀ (W.idx₀ i)) ∧
      (∀ s k, W.w₀ i k.1 ≤ 1 / 8 → F (s, k) = f k) ∧
      ∀ k, 1 / 4 ≤ W.w₀ i k.1 → F (1, k) = p := by
    intro i
    have := hcl (W.w₀ i) (1 / 8)
    obtain ⟨p, ⟨L⟩⟩ := (𝒱.null₀ (W.idx₀ i)).2 {k // (1 / 8 : ℝ) ≤ W.w₀ i k}
      ⟨fun k => ⟨f k, W.mem₀ i k (hne8 k.2)⟩, by fun_prop⟩
    refine ⟨p, ⟨fun z => (L (z.1 * χ (W.w₀ i z.2.1), z.2) : X), by fun_prop⟩, fun k => ?_,
      fun s k => Subtype.coe_prop _, fun s k hk => ?_, fun k hk => ?_⟩
    · simp
    · simp [hχ0 _ hk]
    · simp [hχ1 _ hk]
  choose p FA hA0 hAmem hAout hA1 using hA
  obtain ⟨HA, hHA, hHA'⟩ := exists_glue_supported W.w₀ (1 / 8)
    (fun i j k hi hj => W.unique₀ i j k (hne8 hi) (hne8 hj)) FA
    ⟨fun z => f z.2.1, by fun_prop⟩ fun i s k hk hk' => hAout i s ⟨k, hk⟩ (hk' i)
  let f₁ : C(K, X) := ⟨fun k => HA (1, k), by fun_prop⟩
  have hf₁ : f.Homotopic f₁ := by
    refine ⟨⟨HA, fun k => ?_, fun k => rfl⟩⟩
    change HA (0, k) = f k
    by_cases hk : ∀ i, W.w₀ i k ≤ 1 / 8
    · exact hHA' 0 k hk
    · simp only [not_forall, not_le] at hk
      obtain ⟨i, hi⟩ := hk
      exact (hHA i 0 k hi.le).trans (hA0 i _)
  have hmove₁ : ∀ k, f₁ k = f k ∨ ∃ i, W.w₀ i k ≠ 0 ∧ f₁ k ∈ 𝒱.V₀ (W.idx₀ i) := fun k => by
    by_cases hk : ∀ i, W.w₀ i k ≤ 1 / 8
    · exact .inl (hHA' 1 k hk)
    · simp only [not_forall, not_le] at hk
      obtain ⟨i, hi⟩ := hk
      exact .inr ⟨i, hne8 hi.le, (hHA i 1 k hi.le).symm ▸ hAmem i 1 _⟩
  have hpt : ∀ i k, 1 / 4 ≤ W.w₀ i k → f₁ k = p i := fun i k hk =>
    (hHA i 1 k (by linarith)).trans (hA1 i _ hk)
  have hf₁V : ∀ l k, W.w₁ l k ≠ 0 → f₁ k ∈ 𝒱.V₁ (W.idx₁ l) := fun l k hl => by
    rcases hmove₁ k with h | ⟨i, hi, h⟩
    · rw [h]; exact W.mem₁ l k hl
    · exact 𝒱.subset₀₁ _ _ (𝒱.mem₀₁ _ _ _ (W.mem₀ i k hi) (W.mem₁ l k hl)) h
  -- rank 1: in each set of rank 1 the map becomes one into a star
  let W₀ : C(K, ℝ) := ∑ i, W.w₀ i
  let W₁ : C(K, ℝ) := ∑ l, W.w₁ l
  have hW₀ : ∀ k, W₀ k = ∑ i, W.w₀ i k := fun k => by simp [W₀]
  have hW₁ : ∀ k, W₁ k = ∑ l, W.w₁ l k := fun k => by simp [W₁]
  have hex : ∀ k, 0 < W₀ k → ∃ i, W.w₀ i k ≠ 0 ∧ W.w₀ i k = W₀ k := fun k hk => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hW₀ k ▸ hk.ne')
    exact ⟨i, hi, by rw [hW₀, sum_eq_of_unique (fun a b => W.unique₀ a b k) hi]⟩
  have hB : ∀ l, ∃ (al : 𝒱.V₁ (W.idx₁ l)) (hl : C(I × {i // W.graphRel i l}, X))
      (F : C(I × {k // (1 / 8 : ℝ) ≤ W.w₁ l k}, X)),
      (∀ i, hl (0, i) = p i) ∧ (∀ i, hl (1, i) = al) ∧ (∀ t i, hl (t, i) ∈ 𝒱.V₁ (W.idx₁ l)) ∧
      (∀ k, F (0, k) = f₁ k) ∧ (∀ s k, F (s, k) ∈ 𝒱.V₁ (W.idx₁ l)) ∧
      (∀ s k, W.w₁ l k.1 ≤ 1 / 8 → F (s, k) = f₁ k) ∧
      (∀ k, 1 / 2 ≤ W₀ k.1 → F (1, k) = f₁ k) ∧
      (∀ k, 1 / 4 ≤ W.w₁ l k.1 → 1 / 4 ≤ W₀ k.1 → ∀ i, W.w₀ i.1 k.1 ≠ 0 →
        F (1, k) = hl (projIcc 0 1 zero_le_one ((1 - W₀ k.1 - 1 / 2) / (5 / 8 - 1 / 2)), i)) ∧
      ∀ k, 1 / 4 ≤ W.w₁ l k.1 → W₀ k.1 ≤ 3 / 8 → F (1, k) = al := by
    intro l
    have := hcl (W.w₁ l) (1 / 8)
    obtain ⟨al, ⟨L⟩⟩ := (𝒱.null₁ (W.idx₁ l)).2 {i // W.graphRel i l}
      ⟨fun i => ⟨p i, 𝒱.subset₀₁ _ _ i.2 (p i.1).2⟩, continuous_of_discreteTopology⟩
    let hl : C(I × {i // W.graphRel i l}, 𝒱.V₁ (W.idx₁ l)) := L.toContinuousMap
    let w : C({k // (1 / 8 : ℝ) ≤ W.w₁ l k}, ℝ) := ⟨fun k => 1 - W₀ k.1, by fun_prop⟩
    have hsel : ∀ k : {k // w k ≤ (3 / 4 : ℝ)}, ∃ i : {i // W.graphRel i l},
        W.w₀ i.1 k.1.1 ≠ 0 := fun k => by
      obtain ⟨i, hi, -⟩ := hex k.1.1 (by have := k.2; simp only [w, ContinuousMap.coe_mk] at this; linarith)
      exact ⟨⟨i, 𝒱.mem₀₁ _ _ _ (W.mem₀ i _ hi) (W.mem₁ l _ (hne8 k.1.2))⟩, hi⟩
    choose sel hsel using hsel
    have hselc : Continuous sel := IsLocallyConstant.continuous <|
      IsLocallyConstant.iff_isOpen_fiber.2 fun i => by
        have : sel ⁻¹' {i} = (fun k => W.w₀ i.1 k.1.1) ⁻¹' {0}ᶜ := Set.ext fun k =>
          ⟨fun h => h ▸ hsel k, fun h => Subtype.ext (W.unique₀ _ _ _ (hsel k) h)⟩
        rw [this]
        exact isOpen_compl_singleton.preimage (by fun_prop)
    obtain ⟨H, hH0, hHrel, hH1, hHtop⟩ := (𝒱.null₁ (W.idx₁ l)).exists_coneHomotopy hl
      (fun i => L.apply_one i) w (show (1 / 2 : ℝ) < 5 / 8 by norm_num)
      (show (5 / 8 : ℝ) < 3 / 4 by norm_num)
      ⟨fun k => ⟨f₁ k, hf₁V l k (hne8 k.2)⟩, by fun_prop⟩ ⟨sel, hselc⟩ (fun k hk => by
        refine Subtype.ext ((hpt (sel ⟨k, hk⟩).1 k.1 ?_).trans ?_)
        · rw [← sum_eq_of_unique (fun a b => W.unique₀ a b k.1) (hsel ⟨k, hk⟩), ← hW₀]
          simp only [w, ContinuousMap.coe_mk] at hk
          linarith
        · exact congrArg Subtype.val (L.apply_zero (sel ⟨k, hk⟩)).symm)
    refine ⟨al, ⟨fun z => (hl z : X), by fun_prop⟩,
      ⟨fun z => (H (z.1 * χ (W.w₁ l z.2.1), z.2) : X), by fun_prop⟩,
      fun i => congrArg Subtype.val (L.apply_zero i),
      fun i => congrArg Subtype.val (L.apply_one i), fun t i => Subtype.coe_prop _, fun k => ?_,
      fun s k => Subtype.coe_prop _, fun s k hk => ?_, fun k hk => ?_, fun k hk hk' i hi => ?_,
      fun k hk hk' => ?_⟩
    · simp [hH0]
    · simp [hχ0 _ hk, hH0]
    · exact congrArg Subtype.val (hHrel _ k (by simp only [w, ContinuousMap.coe_mk]; linarith))
    · have hw : w k ≤ 3 / 4 := by simp only [w, ContinuousMap.coe_mk]; linarith
      have he : sel ⟨k, hw⟩ = i := Subtype.ext (W.unique₀ _ _ _ (hsel ⟨k, hw⟩) hi)
      simp only [ContinuousMap.coe_mk, hχ1 _ hk, mul_one, hH1 k hw, he]
      rfl
    · simp [hχ1 _ hk, hHtop k (show (5 / 8 : ℝ) ≤ w k by
        simp only [w, ContinuousMap.coe_mk]; linarith)]
  choose al hl FB hl0 hl1 hlmem hB0 hBmem hBout hBhigh hBmid hBlow using hB
  obtain ⟨HB, hHB, hHB'⟩ := exists_glue_supported W.w₁ (1 / 8)
    (fun i j k hi hj => W.unique₁ i j k (hne8 hi) (hne8 hj)) FB
    ⟨fun z => f₁ z.2.1, by fun_prop⟩ fun i s k hk hk' => hBout i s ⟨k, hk⟩ (hk' i)
  let f₂ : C(K, X) := ⟨fun k => HB (1, k), by fun_prop⟩
  have hf₂ : f₁.Homotopic f₂ := by
    refine ⟨⟨HB, fun k => ?_, fun k => rfl⟩⟩
    change HB (0, k) = f₁ k
    by_cases hk : ∀ i, W.w₁ i k ≤ 1 / 8
    · exact hHB' 0 k hk
    · simp only [not_forall, not_le] at hk
      obtain ⟨i, hi⟩ := hk
      exact (hHB i 0 k hi.le).trans (hB0 i _)
  -- the map of the graph
  let βfun : carrier W.graphRel univ → X := fun z =>
    if hL : ∃ l, z.1 (.inr l) ≠ 0 then
      (if hI : ∃ i, z.1 (.inl i) ≠ 0 then
        hl hL.choose (⟨z.1 (.inr hL.choose), z.2.1.1 _,
          (Finset.single_le_sum (fun v _ => z.2.1.1 v) (Finset.mem_univ _)).trans_eq z.2.1.2⟩,
          ⟨hI.choose, z.2.2.2.2.1 _ _ hI.choose_spec hL.choose_spec⟩)
      else al hL.choose)
    else if hI : ∃ i, z.1 (.inl i) ≠ 0 then p hI.choose
    else f₂ (Classical.choice (show Nonempty K from by
      exfalso
      obtain ⟨v, hv, h⟩ | ⟨i, l, t, -, -, -, h⟩ := exists_eq W.graphRel univ z.2
      · rcases v with v | v
        · exact hI ⟨v, by simp [h, vertexPoint]⟩
        · exact hL ⟨v, by simp [h, vertexPoint]⟩
      · by_cases ht : (t : ℝ) = 0
        · exact hI ⟨i, by simp [h, edgePoint, ht]⟩
        · exact hL ⟨l, by simp [h, edgePoint, ht]⟩))
  have hβedge : ∀ (z : carrier W.graphRel univ) i l (hr : W.graphRel i l) (t : I),
      z.1 = edgePoint i l t → βfun z = hl l (t, ⟨i, hr⟩) := by
    rintro ⟨z, hz⟩ i l hr t (rfl : z = _)
    have hi : ∀ j, edgePoint i l t (.inl j) ≠ 0 → j = i := fun j hj => by
      by_contra h; simp [edgePoint, h] at hj
    have hl' : ∀ j, edgePoint i l t (.inr j) ≠ 0 → j = l := fun j hj => by
      by_contra h; simp [edgePoint, h] at hj
    simp only [βfun]
    by_cases ht : (t : ℝ) = 0
    · obtain rfl : t = 0 := Subtype.ext ht
      rw [dif_neg (fun ⟨j, hj⟩ => by simp [edgePoint] at hj), dif_pos ⟨i, by simp [edgePoint]⟩]
      have he : ∀ h : ∃ j, edgePoint i l 0 (.inl j) ≠ 0, h.choose = i := fun h => hi _ h.choose_spec
      rw [he]
      exact (hl0 l ⟨i, hr⟩).symm
    · rw [dif_pos ⟨l, by simpa [edgePoint] using ht⟩]
      by_cases ht1 : (t : ℝ) = 1
      · obtain rfl : t = 1 := Subtype.ext ht1
        rw [dif_neg (fun ⟨j, hj⟩ => by
          obtain rfl := hi j hj
          simp [edgePoint] at hj)]
        generalize_proofs hL
        rw [hl' _ hL.choose_spec]
        exact (hl1 l ⟨i, hr⟩).symm
      · rw [dif_pos ⟨i, by simpa [edgePoint, sub_eq_zero] using Ne.symm ht1⟩]
        generalize_proofs hL _ hm hI hr'
        revert hm hr'
        rw [hl' _ hL.choose_spec, hi _ hI.choose_spec]
        intro hm hr'
        congr 2
        exact Subtype.ext (by simp [edgePoint])
  have hβ0 : ∀ (z : carrier W.graphRel univ) i, z.1 = vertexPoint (.inl i) → βfun z = p i := by
    rintro ⟨z, hz⟩ i (rfl : z = _)
    simp only [βfun]
    rw [dif_neg (fun ⟨j, hj⟩ => by simp [vertexPoint] at hj), dif_pos ⟨i, by simp [vertexPoint]⟩]
    have he : ∀ h : ∃ j, vertexPoint (α := Fin W.n₀) (β := Fin W.n₁) (.inl i) (.inl j) ≠ 0,
        h.choose = i := fun h =>
      (vertexPoint_mem W.graphRel univ (mem_univ _)).2.1 _ _ h.choose_spec
        (by simp [vertexPoint])
    rw [he]
  have hβ1 : ∀ (z : carrier W.graphRel univ) l, z.1 = vertexPoint (.inr l) → βfun z = al l := by
    rintro ⟨z, hz⟩ l (rfl : z = _)
    simp only [βfun]
    rw [dif_pos ⟨l, by simp [vertexPoint]⟩, dif_neg (fun ⟨j, hj⟩ => by simp [vertexPoint] at hj)]
    have he : ∀ h : ∃ j, vertexPoint (α := Fin W.n₀) (β := Fin W.n₁) (.inr l) (.inr j) ≠ 0,
        h.choose = l := fun h =>
      (vertexPoint_mem W.graphRel univ (mem_univ _)).2.2.1 _ _ h.choose_spec
        (by simp [vertexPoint])
    rw [he]
  have hβc : Continuous βfun := by
    have h : Continuous fun p : Unit × carrier W.graphRel univ => βfun p.2 := by
      refine continuous_dom _ _ (fun v hv => (continuous_const (y :=
        βfun ⟨vertexPoint v, vertexPoint_mem _ _ hv⟩)).congr fun _ => rfl) fun i l hr ha hb => ?_
      refine ((hl l).continuous.comp (continuous_snd.prodMk
        (continuous_const (y := (⟨i, hr⟩ : {i // W.graphRel i l}))))).congr fun q => ?_
      exact (hβedge _ i l hr q.2 rfl).symm
    exact h.comp ((continuous_const (y := ())).prodMk continuous_id)
  let β : C(carrier W.graphRel univ, X) := ⟨βfun, hβc⟩
  -- the position in the graph
  let τ : C(K, ℝ) := ⟨fun k =>
    (projIcc 0 1 zero_le_one ((1 - W₀ k - 1 / 2) / (5 / 8 - 1 / 2)) : I), by fun_prop⟩
  let W₂ : C(K, ℝ) := ∑ c, W.w₂ c
  have hW₂ : ∀ k, W₂ k = ∑ c, W.w₂ c k := fun k => by simp [W₂]
  let pos : C(K, Fin W.n₀ ⊕ Fin W.n₁ → ℝ) :=
    ⟨fun k => Sum.elim (fun i => (1 - τ k) * W.w₀ i k / max (W₀ k) (1 / 4))
      (fun l => τ k * W.w₁ l k / max (W₁ k) (1 / 4)), continuous_pi fun v => by
        rcases v with i | l
        · exact ((continuous_const.sub τ.continuous).mul (W.w₀ i).continuous).div
            (W₀.continuous.max continuous_const) fun k => by positivity
        · exact (τ.continuous.mul (W.w₁ l).continuous).div
            (W₁.continuous.max continuous_const) fun k => by positivity⟩
  have hsum : ∀ k, W₀ k + W₁ k + W₂ k = 1 := fun k => by
    rw [hW₀, hW₁, hW₂]; exact W.sum_eq_one k
  have hτ0 : ∀ k, 1 / 2 ≤ W₀ k → τ k = 0 := fun k hk => by
    change ((projIcc 0 1 zero_le_one ((1 - W₀ k - 1 / 2) / (5 / 8 - 1 / 2)) : I) : ℝ) = 0
    rw [ramp_eq_zero (by norm_num) (by linarith)]; rfl
  have hτ1 : ∀ k, W₀ k ≤ 3 / 8 → τ k = 1 := fun k hk => by
    change ((projIcc 0 1 zero_le_one ((1 - W₀ k - 1 / 2) / (5 / 8 - 1 / 2)) : I) : ℝ) = 1
    rw [ramp_eq_one (by norm_num) (by linarith)]; rfl
  have hτI : ∀ k, 0 ≤ τ k ∧ τ k ≤ 1 := fun k => by
    exact (projIcc 0 1 zero_le_one ((1 - W₀ k - 1 / 2) / (5 / 8 - 1 / 2))).2
  have hpos0 : ∀ k i, pos k (.inl i) ≠ 0 → W.w₀ i k ≠ 0 := fun k i h h' => h (by simp [pos, h'])
  have hpos1 : ∀ k l, pos k (.inr l) ≠ 0 → W.w₁ l k ≠ 0 := fun k l h h' => h (by simp [pos, h'])
  have hposmem : ∀ k, W₂ k ≤ 1 / 4 → pos k ∈ carrier W.graphRel univ := fun k hk => by
    have hs := hsum k
    refine ⟨⟨fun v => ?_, ?_⟩, fun i j hi hj => W.unique₀ i j k (hpos0 k i hi) (hpos0 k j hj),
      fun i j hi hj => W.unique₁ i j k (hpos1 k i hi) (hpos1 k j hj),
      fun i l hi hl => 𝒱.mem₀₁ _ _ _ (W.mem₀ i k (hpos0 k i hi)) (W.mem₁ l k (hpos1 k l hl)),
      fun _ _ => trivial⟩
    · have := hτI k
      rcases v with i | l
      · exact div_nonneg (mul_nonneg (by linarith) (W.nonneg₀ i k)) (by positivity)
      · exact div_nonneg (mul_nonneg this.1 (W.nonneg₁ l k)) (by positivity)
    · rw [Fintype.sum_sum_type]
      simp only [pos, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_div,
        ← Finset.mul_sum, ← hW₀, ← hW₁]
      rcases le_or_gt (W₀ k) (3 / 8) with h0 | h0
      · rw [hτ1 k h0, max_eq_left (show 1 / 4 ≤ W₁ k by linarith)]
        field_simp [show W₁ k ≠ 0 by linarith]
        simp
      rcases le_or_gt (1 / 2) (W₀ k) with h1 | h1
      · rw [hτ0 k h1, max_eq_left (show 1 / 4 ≤ W₀ k by linarith)]
        field_simp [show W₀ k ≠ 0 by linarith]
        simp
      · rw [max_eq_left (show 1 / 4 ≤ W₀ k by linarith),
          max_eq_left (show 1 / 4 ≤ W₁ k by linarith)]
        field_simp [show W₀ k ≠ 0 by linarith, show W₁ k ≠ 0 by linarith]
        ring
  have hex₁ : ∀ k, 0 < W₁ k → ∃ l, W.w₁ l k ≠ 0 ∧ W.w₁ l k = W₁ k := fun k hk => by
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hW₁ k ▸ hk.ne')
    exact ⟨l, hl, by rw [hW₁, sum_eq_of_unique (fun a b => W.unique₁ a b k) hl]⟩
  have hother : ∀ k i, W.w₀ i k ≠ 0 → ∀ j, j ≠ i → W.w₀ j k = 0 := fun k i hi j hj => by
    by_contra h; exact hj (W.unique₀ j i k h hi)
  have hother₁ : ∀ k l, W.w₁ l k ≠ 0 → ∀ j, j ≠ l → W.w₁ j k = 0 := fun k l hl j hj => by
    by_contra h; exact hj (W.unique₁ j l k h hl)
  have hf₂β : ∀ k (hk : W₂ k ≤ 1 / 4), f₂ k = β ⟨pos k, hposmem k hk⟩ := fun k hk => by
    have hs := hsum k
    change _ = βfun _
    rcases lt_or_ge (W₁ k) (1 / 4) with h1 | h1
    · have h0 : 1 / 2 ≤ W₀ k := by linarith
      obtain ⟨i, hi, hiW⟩ := hex k (by linarith)
      rw [hβ0 _ i (funext fun v => by
        rcases v with j | l
        · by_cases hj : j = i
          · subst hj
            simp [pos, vertexPoint, hτ0 k h0, hiW, max_eq_left (show 4⁻¹ ≤ W₀ k by linarith)]
            exact fun h => by linarith
          · simp [pos, vertexPoint, hother k i hi j hj, hj]
        · simp [pos, vertexPoint, hτ0 k h0])]
      rw [← hpt i k (by linarith)]
      change HB (1, k) = f₁ k
      by_cases hb : ∀ l, W.w₁ l k ≤ 1 / 8
      · exact hHB' 1 k hb
      · simp only [not_forall, not_le] at hb
        obtain ⟨l, hl'⟩ := hb
        exact (hHB l 1 k hl'.le).trans (hBhigh l _ h0)
    · obtain ⟨l, hl', hlW⟩ := hex₁ k (by linarith)
      have hmax1 : max (W₁ k) (1 / 4) = W₁ k := max_eq_left h1
      have hle : (1 / 8 : ℝ) ≤ W.w₁ l k := by linarith
      rw [show f₂ k = FB l (1, ⟨k, hle⟩) from hHB l 1 k hle]
      rcases le_or_gt (W₀ k) (3 / 8) with h0 | h0
      · rw [hBlow l _ (by rw [hlW]; exact h1) h0, hβ1 _ l (funext fun v => by
          rcases v with j | j
          · simp [pos, vertexPoint, hτ1 k h0]
          · by_cases hj : j = l
            · subst hj
              simp only [pos, vertexPoint, ContinuousMap.coe_mk, Sum.elim_inr, hτ1 k h0, one_mul,
                hlW, hmax1, Pi.single_eq_same]
              exact div_self (by linarith)
            · simp [pos, vertexPoint, hother₁ k l hl' j hj, hj])]
      · obtain ⟨i, hi, hiW⟩ := hex k (by linarith)
        have hr : W.graphRel i l := 𝒱.mem₀₁ _ _ _ (W.mem₀ i k hi) (W.mem₁ l k hl')
        have hmax0 : max (W₀ k) (1 / 4) = W₀ k := max_eq_left (by linarith)
        rw [hBmid l _ (by rw [hlW]; exact h1) (by linarith) ⟨i, hr⟩ hi,
          hβedge _ i l hr _ (funext fun v => ?_)]
        rcases v with j | j
        · by_cases hj : j = i
          · subst hj
            simp only [pos, edgePoint, ContinuousMap.coe_mk, Sum.elim_inl, Pi.add_apply,
              Pi.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne,
              add_zero, hiW, hmax0]
            rw [mul_div_assoc, div_self (by linarith), mul_one]
            rfl
          · simp [pos, edgePoint, hother k i hi j hj, hj]
        · by_cases hj : j = l
          · subst hj
            simp only [pos, edgePoint, ContinuousMap.coe_mk, Sum.elim_inr, Pi.add_apply,
              Pi.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne,
              zero_add, hlW, hmax1]
            rw [mul_div_assoc, div_self (by linarith), mul_one]
            rfl
          · simp [pos, edgePoint, hother₁ k l hl' j hj, hj]
  have hf₂V : ∀ c k, W.w₂ c k ≠ 0 → f₂ k ∈ 𝒱.V₂ (W.idx₂ c) := fun c k hc => by
    by_cases hb : ∀ l, W.w₁ l k ≤ 1 / 8
    · rw [show f₂ k = f₁ k from hHB' 1 k hb]
      rcases hmove₁ k with h | ⟨i, hi, h⟩
      · rw [h]; exact W.mem₂ c k hc
      · exact 𝒱.subset₀₂ _ _ (𝒱.mem₀₂ _ _ _ (W.mem₀ i k hi) (W.mem₂ c k hc)) h
    · simp only [not_forall, not_le] at hb
      obtain ⟨l, hl'⟩ := hb
      rw [show f₂ k = FB l (1, ⟨k, hl'.le⟩) from hHB l 1 k hl'.le]
      exact 𝒱.subset₁₂ _ _ (W.flag l c k (hne8 hl'.le) hc) (hBmem l _ _)
  -- rank 2: cones
  have hne16 : ∀ {x : ℝ}, 1 / 16 ≤ x → x ≠ 0 := fun hx h => by rw [h] at hx; norm_num at hx
  have hW₂c : ∀ c k, W.w₂ c k ≠ 0 → W₂ k = W.w₂ c k := fun c k hc => by
    rw [hW₂, sum_eq_of_unique (fun a b => W.unique₂ a b k) hc]
  have hC : ∀ c, ∃ (ac : 𝒱.V₂ (W.idx₂ c)) (h : C(I × carrier W.graphRel (W.below c), X))
      (ν : C({k : {k // (1 / 16 : ℝ) ≤ W.w₂ c k} // W.w₂ c k.1 ≤ 1 / 4},
        carrier W.graphRel (W.below c)))
      (F : C(I × {k // (1 / 16 : ℝ) ≤ W.w₂ c k}, X)),
      (∀ z, h (0, z) = β ⟨z, W.carrier_subset z.2⟩) ∧ (∀ z, h (1, z) = ac) ∧
      (∀ k, (ν k).1 = pos k.1.1) ∧ (∀ k, F (0, k) = f₂ k) ∧
      (∀ s k, W.w₂ c k.1 ≤ 1 / 8 → F (s, k) = f₂ k) ∧
      (∀ k (hk : W.w₂ c k.1 ≤ 1 / 4), F (1, k) =
        h (projIcc 0 1 zero_le_one ((W.w₂ c k.1 - 1 / 8) / (5 / 32 - 1 / 8)), ν ⟨k, hk⟩)) ∧
      ∀ k, 5 / 32 ≤ W.w₂ c k.1 → F (1, k) = ac := by
    intro c
    have := hcl (W.w₂ c) (1 / 16)
    have hmemV : ∀ z : carrier W.graphRel (W.below c),
        β ⟨z, W.carrier_subset z.2⟩ ∈ 𝒱.V₂ (W.idx₂ c) := fun z => by
      obtain ⟨v, hv, h⟩ | ⟨i, l, t, hr, -, hb, h⟩ := exists_eq _ _ z.2
      · rcases v with i | l
        · rw [show β ⟨z, W.carrier_subset z.2⟩ = p i from hβ0 _ i h]
          exact 𝒱.subset₀₂ _ _ hv (p i).2
        · rw [show β ⟨z, W.carrier_subset z.2⟩ = al l from hβ1 _ l h]
          exact 𝒱.subset₁₂ _ _ hv (al l).2
      · rw [show β ⟨z, W.carrier_subset z.2⟩ = hl l (t, ⟨i, hr⟩) from hβedge _ i l hr t h]
        exact 𝒱.subset₁₂ _ _ hb (hlmem l _ _)
    obtain ⟨ac, ⟨L⟩⟩ := (𝒱.null₂ (W.idx₂ c)).2 (carrier W.graphRel (W.below c))
      ⟨fun z => ⟨β ⟨z, W.carrier_subset z.2⟩, hmemV z⟩,
        (β.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
    let w : C({k // (1 / 16 : ℝ) ≤ W.w₂ c k}, ℝ) := ⟨fun k => W.w₂ c k.1, by fun_prop⟩
    have hsmall : ∀ k : {k // w k ≤ (1 / 4 : ℝ)}, W₂ k.1.1 ≤ 1 / 4 := fun k => by
      rw [hW₂c c _ (hne16 k.1.2)]; exact k.2
    have hνmem : ∀ k : {k // w k ≤ (1 / 4 : ℝ)}, pos k.1.1 ∈ carrier W.graphRel (W.below c) :=
      fun k => by
        obtain ⟨h1, h2, h3, h4, -⟩ := hposmem _ (hsmall k)
        refine ⟨h1, h2, h3, h4, fun v hv => ?_⟩
        rcases v with i | l
        · exact 𝒱.mem₀₂ _ _ _ (W.mem₀ i _ (hpos0 _ i hv)) (W.mem₂ c _ (hne16 k.1.2))
        · exact W.flag l c _ (hpos1 _ l hv) (hne16 k.1.2)
    let ν : C({k // w k ≤ (1 / 4 : ℝ)}, carrier W.graphRel (W.below c)) :=
      ⟨fun k => ⟨pos k.1.1, hνmem k⟩, (pos.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
    obtain ⟨H, hH0, hHrel, hH1, hHtop⟩ := (𝒱.null₂ (W.idx₂ c)).exists_coneHomotopy L.toContinuousMap
      (fun z => L.apply_one z) w (show (1 / 8 : ℝ) < 5 / 32 by norm_num)
      (show (5 / 32 : ℝ) < 1 / 4 by norm_num)
      ⟨fun k => ⟨f₂ k, hf₂V c k (hne16 k.2)⟩, by fun_prop⟩ ν
      fun k hk => Subtype.ext ((hf₂β k.1 (hsmall ⟨k, hk⟩)).trans
        (congrArg Subtype.val (L.apply_zero (ν ⟨k, hk⟩))).symm)
    refine ⟨ac, ⟨fun z => (L z : X), by fun_prop⟩, ν, ⟨fun z => (H z : X), by fun_prop⟩,
      fun z => congrArg Subtype.val (L.apply_zero z),
      fun z => congrArg Subtype.val (L.apply_one z), fun k => rfl,
      fun k => congrArg Subtype.val (hH0 k), fun s k hk => congrArg Subtype.val (hHrel s k hk),
      fun k hk => congrArg Subtype.val (hH1 k hk), fun k hk => congrArg Subtype.val (hHtop k hk)⟩
  choose ac h ν FC hh0 hh1 hνpos hC0 hCout hCmid hCtop using hC
  obtain ⟨HC, hHC, hHC'⟩ := exists_glue_supported W.w₂ (1 / 16)
    (fun i j k hi hj => W.unique₂ i j k (hne16 hi) (hne16 hj)) FC
    ⟨fun z => f₂ z.2.1, by fun_prop⟩
    fun i s k hk hk' => hCout i s ⟨k, hk⟩ (by change W.w₂ i k ≤ 1 / 8; linarith [hk' i])
  let f₃ : C(K, X) := ⟨fun k => HC (1, k), by fun_prop⟩
  have hf₃ : f₂.Homotopic f₃ := by
    refine ⟨⟨HC, fun k => ?_, fun k => rfl⟩⟩
    change HC (0, k) = f₂ k
    by_cases hk : ∀ i, W.w₂ i k ≤ 1 / 16
    · exact hHC' 0 k hk
    · simp only [not_forall, not_le] at hk
      obtain ⟨i, hi⟩ := hk
      exact (hHC i 0 k hi.le).trans (hC0 i _)
  refine ⟨β, fun c => ac c, h, hh0, hh1, fun x₀ N q E hN0 hN1 hq0 hq1 hE0 hE1 hEN hEq => ?_⟩
  -- null-homotope the straight map
  have hlow : ∀ k : {k // ∀ c, W.w₂ c k ≤ 1 / 16}, W₂ k.1 ≤ 1 / 4 := fun k => by
    by_cases hc : ∃ c, W.w₂ c k.1 ≠ 0
    · obtain ⟨c, hc⟩ := hc
      rw [hW₂c c _ hc]
      linarith [k.2 c]
    · simp only [not_exists, not_not] at hc
      simp [hW₂, hc]
  let G : C(I × {k // ∀ c, W.w₂ c k ≤ 1 / 16}, X) :=
    ⟨fun z => N (z.1, ⟨pos z.2.1, hposmem _ (hlow z.2)⟩), N.continuous.comp
      (continuous_fst.prodMk ((pos.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _))⟩
  let ρ : ℝ → I := fun x => projIcc 0 1 zero_le_one ((x - 1 / 8) / (5 / 32 - 1 / 8))
  have hρ : Continuous ρ := continuous_projIcc.comp (by fun_prop)
  have hD : ∀ c, ∃ F : C(I × {k // (1 / 16 : ℝ) ≤ W.w₂ c k}, X),
      (∀ s k (hk : W.w₂ c k.1 ≤ 1 / 4), F (s, k) = E c (s, (ρ (W.w₂ c k.1), ν c ⟨k, hk⟩))) ∧
      ∀ s k, 5 / 32 ≤ W.w₂ c k.1 → F (s, k) = q c s := by
    intro c
    let F : I × {k // (1 / 16 : ℝ) ≤ W.w₂ c k} → X := fun z =>
      if hk : W.w₂ c z.2.1 ≤ 1 / 4 then E c (z.1, (ρ (W.w₂ c z.2.1), ν c ⟨z.2, hk⟩)) else q c z.1
    have htop : ∀ z : I × {k // (1 / 16 : ℝ) ≤ W.w₂ c k}, 5 / 32 ≤ W.w₂ c z.2.1 →
        F z = q c z.1 := fun z hz => by
      simp only [F]
      split_ifs with hk
      · rw [show ρ (W.w₂ c z.2.1) = 1 from ramp_eq_one (by norm_num) hz]
        exact hEq c _ _
      · rfl
    refine ⟨⟨F, ?_⟩, fun s k hk => dif_pos hk, fun s k hk => htop (s, k) hk⟩
    rw [← continuousOn_univ,
      show (univ : Set (I × {k // (1 / 16 : ℝ) ≤ W.w₂ c k})) =
        {z | W.w₂ c z.2.1 ≤ 1 / 4} ∪ {z | 5 / 32 ≤ W.w₂ c z.2.1} from
        (eq_univ_of_forall fun z => by
          rcases le_total (W.w₂ c z.2.1) (1 / 4) with hz | hz
          · exact .inl hz
          · exact .inr (show 5 / 32 ≤ W.w₂ c z.2.1 by linarith)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le continuous_const (by fun_prop))
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((E c).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (((hρ.comp (W.w₂ c).continuous).comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))).prodMk ((ν c).continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun z => z.2))))).congr
            fun z => ?_
      change _ = F z.1
      simp only [F]
      rw [dif_pos (show W.w₂ c z.1.2.1 ≤ 1 / 4 from z.2)]
      rfl
    · exact ((q c).continuous.comp continuous_fst).continuousOn.congr htop
  choose FD hDmid hDtop using hD
  obtain ⟨HD, hHD, hHD'⟩ := exists_glue_supported W.w₂ (1 / 16)
    (fun i j k hi hj => W.unique₂ i j k (hne16 hi) (hne16 hj)) FD G fun c s k hk hk' => by
      have hk4 : W.w₂ c k ≤ 1 / 4 := by linarith [hk' c]
      rw [hDmid c s ⟨k, hk⟩ hk4,
        show ρ (W.w₂ c k) = 0 from ramp_eq_zero (by norm_num) (by linarith [hk' c]), hEN]
      exact congrArg (fun z => N (s, z)) (Subtype.ext (hνpos c _))
  refine hf₁.trans (hf₂.trans (hf₃.trans ⟨⟨HD, fun k => ?_, fun k => ?_⟩⟩))
  · change HD (0, k) = HC (1, k)
    by_cases hk : ∀ c, W.w₂ c k ≤ 1 / 16
    · rw [hHD' 0 k hk, hHC' 1 k hk]
      exact (hN0 _).trans (hf₂β k (hlow ⟨k, hk⟩)).symm
    · simp only [not_forall, not_le] at hk
      obtain ⟨c, hc⟩ := hk
      rw [hHD c 0 k hc.le, hHC c 1 k hc.le]
      rcases le_or_gt (W.w₂ c k) (1 / 4) with hk4 | hk4
      · rw [hDmid c 0 ⟨k, hc.le⟩ hk4, hE0, hCmid c ⟨k, hc.le⟩ hk4]
      · rw [hDtop c 0 ⟨k, hc.le⟩ (show 5 / 32 ≤ W.w₂ c k by linarith), hq0,
          hCtop c ⟨k, hc.le⟩ (show 5 / 32 ≤ W.w₂ c k by linarith)]
  · change HD (1, k) = x₀
    by_cases hk : ∀ c, W.w₂ c k ≤ 1 / 16
    · rw [hHD' 1 k hk]
      exact hN1 _
    · simp only [not_forall, not_le] at hk
      obtain ⟨c, hc⟩ := hk
      rw [hHD c 1 k hc.le]
      rcases le_or_gt (W.w₂ c k) (1 / 4) with hk4 | hk4
      · rw [hDmid c 1 ⟨k, hc.le⟩ hk4, hE1]
      · rw [hDtop c 1 ⟨k, hc.le⟩ (show 5 / 32 ≤ W.w₂ c k by linarith), hq1]

end Weights

end StrataCover
