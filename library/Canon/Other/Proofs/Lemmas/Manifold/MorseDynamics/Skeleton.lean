import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Canon.Other.Proofs.Lemmas.Topology.Flow.Branches
import Canon.Other.Proofs.Lemmas.Topology.Flow.Connected

/-!
# The two graphs of a flow with branches to extrema

The lower graph of a flow with linear zeros and branches to extrema is the attractor of the
backward flow and the upper graph that of the forward flow. So both are compact and disjoint,
compact sets off one flow into every neighbourhood of the other, and in a connected manifold
both are connected.

## Main results

* `LinearZeroFlow.isCompact_lowGraph`, `LinearZeroFlow.isCompact_highGraph`;
* `LinearZeroFlow.disjoint_lowGraph_highGraph`;
* `LinearZeroFlow.exists_time_mapsTo_lowGraph`, `LinearZeroFlow.exists_time_mapsTo_highGraph`;
* `LinearZeroFlow.isConnected_lowGraph`, `LinearZeroFlow.isConnected_highGraph`.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics FlowAttractor

/-- The coordinates of positive rate are those from the index on. -/
theorem morseSign_eq_one_iff {n i : ℕ} {l : Fin n} : morseSign i l = 1 ↔ i ≤ (l : ℕ) := by
  unfold morseSign
  split_ifs with h
  · exact iff_of_false (by norm_num) (by omega)
  · exact iff_of_true rfl (by omega)

/-- The coordinates of negative rate are those below the index. -/
theorem morseSign_eq_neg_one_iff {n i : ℕ} {l : Fin n} : morseSign i l = -1 ↔ (l : ℕ) < i := by
  unfold morseSign
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

namespace LinearZeroFlow

variable {M : ClosedOrientedManifold 3} (H : LinearZeroFlow M)

/-- The flow in the direction `d`. -/
abbrev dirFlow (d : ℝ) : Flow ℝ M.carrier := directedFlow H.isFlow d

variable {H}

/-- A zero is a linear rest point of the flow in either direction. -/
theorem exists_linearRestPoint {d : ℝ} (hd : d = 1 ∨ d = -1) {i : ℕ} {p : M.carrier}
    (hp : p ∈ H.zeros i) :
    Nonempty (LinearRestPoint (H.dirFlow d) p (Expanded 3 i d) (Contracted 3 i d)) := by
  obtain ⟨φ, hc⟩ := (H.isLinearZero i p hp).exists_chart
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset
    (φ.open_target.mem_nhds (hc.map_center ▸ φ.map_source hc.mem_source))
  exact ⟨linearRestPoint hc H.isFlow H.contMDiff_field hd (half_pos hr)
    (by rwa [mul_div_cancel₀ r two_ne_zero])⟩

/-- With at most one expanded coordinate the sphere of the expanded factor is finite. -/
theorem finite_sphere_expanded {i : ℕ} {d r : ℝ}
    (h : ∀ l l' : Fin 3, morseSign i l = d → morseSign i l' = d → l = l') :
    (sphere (0 : Expanded 3 i d) r).Finite := by
  refine (finite_range fun s : Bool => fun _ : {l : Fin 3 // morseSign i l = d} =>
    cond s r (-r)).subset fun a ha => ?_
  rw [mem_sphere_zero_iff_norm] at ha
  rcases isEmpty_or_nonempty {l : Fin 3 // morseSign i l = d} with he | ⟨⟨l₀, hl₀⟩⟩
  · exact ⟨true, funext fun l => (he.false l).elim⟩
  have hconst : ∀ l, a l = a ⟨l₀, hl₀⟩ := fun l => congrArg a (Subtype.ext (h l.1 l₀ l.2 hl₀))
  have habs : |a ⟨l₀, hl₀⟩| = r := by
    refine ha ▸ le_antisymm (norm_le_pi_norm a _) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
      fun l => ?_)
    rw [hconst l, Real.norm_eq_abs]
  rcases (abs_eq (habs ▸ abs_nonneg _)).1 habs with e | e
  · exact ⟨true, funext fun l => ((hconst l).trans e).symm⟩
  · exact ⟨false, funext fun l => ((hconst l).trans e).symm⟩

/-- With two expanded coordinates the sphere of the expanded factor is infinite. -/
theorem infinite_sphere_expanded {i : ℕ} {d r : ℝ} (hr : 0 < r) {l l' : Fin 3}
    (hl : morseSign i l = d)
    (hl' : morseSign i l' = d) (hne : l ≠ l') : (sphere (0 : Expanded 3 i d) r).Infinite := by
  classical
  let g : ℝ → Expanded 3 i d := fun u =>
    Pi.single ⟨l, hl⟩ r + Pi.single ⟨l', hl'⟩ u
  have hinj : InjOn g (Icc 0 r) := fun u _ v _ huv => by
    simpa [g, Pi.single_eq_of_ne (show (⟨l', hl'⟩ : {l // morseSign i l = d}) ≠ ⟨l, hl⟩ from
      fun e => hne (congrArg Subtype.val e).symm)] using congrFun huv ⟨l', hl'⟩
  refine ((Icc_infinite hr).image hinj).mono ?_
  rintro _ ⟨u, ⟨hu0, hu⟩, rfl⟩
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hr.le).2 fun k => ?_) ?_
  · by_cases hk : k.1 = l
    · obtain rfl : k = ⟨l, hl⟩ := Subtype.ext hk
      simp [g, Pi.single_eq_of_ne (show (⟨l, hl⟩ : {l // morseSign i l = d}) ≠ ⟨l', hl'⟩ from
        fun e => hne (congrArg Subtype.val e)), abs_of_pos hr]
    · by_cases hk' : k.1 = l'
      · obtain rfl : k = ⟨l', hl'⟩ := Subtype.ext hk'
        simp [g, Pi.single_eq_of_ne (show (⟨l', hl'⟩ : {l // morseSign i l = d}) ≠ ⟨l, hl⟩ from
          fun e => hne (congrArg Subtype.val e).symm), abs_of_nonneg hu0, hu]
      · simp [g, Pi.single_eq_of_ne (show k ≠ ⟨l, hl⟩ from fun e => hk (congrArg Subtype.val e)),
          Pi.single_eq_of_ne (show k ≠ ⟨l', hl'⟩ from fun e => hk' (congrArg Subtype.val e)), hr.le]
  · refine le_trans ?_ (norm_le_pi_norm (g u) ⟨l, hl⟩)
    simp [g, Pi.single_eq_of_ne (show (⟨l, hl⟩ : {l // morseSign i l = d}) ≠ ⟨l', hl'⟩ from
      fun e => hne (congrArg Subtype.val e)), le_abs_self]

/-- A zero with index at most one does not have index two or three. -/
theorem notMem_zeros_of_le_one {i j : ℕ} (hi : i ≤ 1) (hj : 2 ≤ j) {p : M.carrier}
    (hpi : p ∈ H.zeros i) : p ∉ H.zeros j := fun hpj => by
  obtain ⟨ψ⟩ := exists_linearRestPoint (d := 1) (Or.inl rfl) hpi
  obtain ⟨ψ'⟩ := exists_linearRestPoint (d := 1) (Or.inl rfl) hpj
  obtain ⟨g, hg, hinj⟩ := ψ.exists_injOn_sphere ψ'
  refine infinite_sphere_expanded (i := i) (d := 1) ψ.radius_pos (l := 1) (l' := 2) ?_ ?_
    (by decide) ?_
  · rw [morseSign_eq_one_iff]; simpa using hi
  · rw [morseSign_eq_one_iff]; exact hi.trans (by decide)
  · refine Set.Finite.of_finite_image ((finite_sphere_expanded fun l l' hl hl' => ?_).subset
      hg.image_subset) hinj
    rw [morseSign_eq_one_iff] at hl hl'
    exact Fin.ext (by omega)

/-- Only a sink itself tends backwards to it. -/
theorem eq_of_tendsto_atBot_of_mem_zeros_three {p x : M.carrier} (hp : p ∈ H.zeros 3)
    (hx : Tendsto (fun t => H.flow t x) atBot (𝓝 p)) : x = p := by
  obtain ⟨ψ⟩ := exists_linearRestPoint (d := 1) (Or.inl rfl) hp
  have : IsEmpty {l : Fin 3 // morseSign 3 l = 1} :=
    ⟨fun l => absurd (morseSign_eq_one_iff.1 l.2) (by omega)⟩
  exact ψ.eq_of_tendsto_atBot (by simpa using hx)

/-- Only a source itself tends forwards to it. -/
theorem eq_of_tendsto_atTop_of_mem_zeros_zero {p x : M.carrier} (hp : p ∈ H.zeros 0)
    (hx : Tendsto (fun t => H.flow t x) atTop (𝓝 p)) : x = p := by
  obtain ⟨ψ⟩ := exists_linearRestPoint (d := -1) (Or.inr rfl) hp
  have : IsEmpty {l : Fin 3 // morseSign 0 l = -1} :=
    ⟨fun l => absurd (morseSign_eq_neg_one_iff.1 l.2) (by omega)⟩
  exact ψ.eq_of_tendsto_atBot
    (by simpa [Function.comp_def] using hx.comp tendsto_neg_atBot_atTop)

/-- Every saddle of index one has a branch. -/
theorem exists_branch {q : M.carrier} (hq : q ∈ H.zeros 1) :
    ∃ x, x ≠ q ∧ Tendsto (fun t => H.flow t x) atTop (𝓝 q) := by
  obtain ⟨φ, hc, r, hr, hsub⟩ := H.exists_chart_box hq
  set y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 r
  have hy : y ∈ coordBox r := fun l => by
    by_cases e : l = 0 <;> simp [y, e, abs_of_pos hr, hr.le]
  refine ⟨φ.symm y, fun e => ?_, (hc.tendsto_atTop_iff H.isFlow H.contMDiff_field hr hsub).2
    ⟨0, ?_⟩⟩
  · have he := congrArg φ e
    rw [φ.right_inv (hsub hy), hc.map_center] at he
    simpa [y, hr.ne'] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) he
  · rw [H.isFlow.map_zero, φ.right_inv (hsub hy)]
    refine ⟨φ.map_target (hsub hy), hy, fun l hl => ?_⟩
    have : l ≠ 0 := fun e => by
      simp [e, morseSign] at hl
      linarith
    simp [y, this]

/-- A source is not a saddle of index one. -/
theorem notMem_zeros_zero_of_mem_zeros_one {p : M.carrier} (h1 : p ∈ H.zeros 1) :
    p ∉ H.zeros 0 := fun h0 => by
  obtain ⟨x, hne, hlim⟩ := exists_branch h1
  exact hne (eq_of_tendsto_atTop_of_mem_zeros_zero h0 hlim)

/-- Off the upper graph every orbit comes from a source or a saddle of index one. -/
theorem exists_tendsto_atBot_of_notMem_highGraph {x : M.carrier} (hx : x ∉ H.highGraph) :
    ∃ p ∈ (H.zeros 0 : Set M.carrier) ∪ H.zeros 1,
      Tendsto (fun t => H.flow t x) atBot (𝓝 p) := by
  obtain ⟨p, hp, hlim⟩ := H.exists_tendsto_atBot x
  obtain ⟨i, hi⟩ := H.exists_mem_zeros p hp
  have h3 := (H.isLinearZero i p hi).1
  interval_cases i
  · exact ⟨p, Or.inl hi, hlim⟩
  · exact ⟨p, Or.inr hi, hlim⟩
  · exact absurd (Or.inr ⟨p, hi, hlim⟩) hx
  · exact absurd (Or.inl (eq_of_tendsto_atBot_of_mem_zeros_three hi hlim ▸ hi)) hx

/-- Off the lower graph every orbit goes to a sink or a saddle of index two. -/
theorem exists_tendsto_atTop_of_notMem_lowGraph {x : M.carrier} (hx : x ∉ H.lowGraph) :
    ∃ p ∈ (H.zeros 3 : Set M.carrier) ∪ H.zeros 2,
      Tendsto (fun t => H.flow t x) atTop (𝓝 p) := by
  obtain ⟨p, hp, hlim⟩ := H.exists_tendsto_atTop x
  obtain ⟨i, hi⟩ := H.exists_mem_zeros p hp
  have h3 := (H.isLinearZero i p hi).1
  interval_cases i
  · exact absurd (Or.inl (eq_of_tendsto_atTop_of_mem_zeros_zero hi hlim ▸ hi)) hx
  · exact absurd (Or.inr ⟨p, hi, hlim⟩) hx
  · exact ⟨p, Or.inr hi, hlim⟩
  · exact ⟨p, Or.inl hi, hlim⟩

variable (H) in
/-- The zeros `S` and `Q` with the orbits that leave `Q` in the direction `d`. -/
private def sideGraph (d : ℝ) (e k : ℕ) : Set M.carrier :=
  ↑(H.zeros e) ∪ {x | ∃ q ∈ H.zeros k, Tendsto (fun t => H.dirFlow d t x) atBot (𝓝 q)}

/-- The lower graph is the side graph of the backward flow. -/
private theorem lowGraph_eq : H.lowGraph = sideGraph H (-1) 0 1 := by
  ext x
  simp only [lowGraph, sideGraph, mem_union, mem_ofPred_eq, directedFlow_apply, neg_one_mul]
  refine or_congr Iff.rfl (exists_congr fun q => and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩)
  · exact h.comp tendsto_neg_atBot_atTop
  · simpa [Function.comp_def] using h.comp tendsto_neg_atTop_atBot

/-- The upper graph is the side graph of the forward flow. -/
private theorem highGraph_eq : H.highGraph = sideGraph H 1 3 2 := by
  simp [highGraph, sideGraph]

section Side

variable {d : ℝ} {e k : ℕ} (hd : d = 1 ∨ d = -1) (he : ∀ l : Fin 3, morseSign e l ≠ d)
  (hb : ∀ x, ∀ q ∈ H.zeros k, x ≠ q → Tendsto (fun t => H.dirFlow d t x) atBot (𝓝 q) →
    ∃ p ∈ H.zeros e, Tendsto (fun t => H.dirFlow d t x) atTop (𝓝 p))
include hd he hb

/-- The attractor lemmas apply to a side graph. -/
private theorem exists_attractor : ∃ ψ : ∀ q : H.zeros k,
    LinearRestPoint (H.dirFlow d) (q : M.carrier) (Expanded 3 k d) (Contracted 3 k d),
    sideGraph H d e k = attractor ψ (H.zeros e : Set M.carrier) ∧
    (∀ p ∈ (H.zeros e : Set M.carrier), IsStable (H.dirFlow d) p) ∧
    ∀ q a, ‖a‖ = (ψ q).radius → ∃ p ∈ (H.zeros e : Set M.carrier),
      Tendsto (fun t => H.dirFlow d t ((ψ q).toFun (a, 0))) atTop (𝓝 p) := by
  let ψ := fun q : H.zeros k => Classical.choice (exists_linearRestPoint hd q.2)
  refine ⟨ψ, ?_, fun p hp => ?_, forall_branch ψ fun q x => hb x q q.2⟩
  · rw [attractor_eq]
    ext x
    simp [sideGraph]
  · obtain ⟨χ⟩ := exists_linearRestPoint hd hp
    have : IsEmpty {l : Fin 3 // morseSign e l = d} := ⟨fun l => he _ l.2⟩
    exact χ.isStable

/-- A side graph is compact. -/
private theorem isCompact_sideGraph : IsCompact (sideGraph H d e k) := by
  obtain ⟨ψ, hG, hS, hbr⟩ := exists_attractor hd he hb
  rw [hG]
  exact isCompact_attractor ψ hS hbr (H.zeros e).finite_toSet

/-- A compact set of points tending to the side zeros flows into every neighbourhood of the side
graph. -/
private theorem exists_time_mapsTo_sideGraph {U C : Set M.carrier} (hU : IsOpen U)
    (hGU : sideGraph H d e k ⊆ U) (hC : IsCompact C)
    (hlim : ∀ x ∈ C, ∃ q ∈ (H.zeros e : Set M.carrier) ∪ H.zeros k,
      Tendsto (fun t => H.dirFlow d t x) atTop (𝓝 q)) :
    ∃ T, ∀ t, T ≤ t → MapsTo (H.dirFlow d t) C U := by
  obtain ⟨ψ, hG, hS, hbr⟩ := exists_attractor hd he hb
  exact exists_time_mapsTo ψ hS hbr hU (hG ▸ hGU) hC (by simpa using hlim)

/-- A side graph is preconnected when it lies in a preconnected set of points tending to the side
zeros. -/
private theorem isPreconnected_sideGraph {D : Set M.carrier} (hD : IsPreconnected D)
    (hGD : sideGraph H d e k ⊆ D)
    (hlim : ∀ x ∈ D, ∃ q ∈ (H.zeros e : Set M.carrier) ∪ H.zeros k,
      Tendsto (fun t => H.dirFlow d t x) atTop (𝓝 q)) :
    IsPreconnected (sideGraph H d e k) := by
  obtain ⟨ψ, hG, hS, hbr⟩ := exists_attractor hd he hb
  rw [hG]
  exact isPreconnected_attractor ψ hS hbr (H.zeros e).finite_toSet hD (hG ▸ hGD)
    (by simpa using hlim)

omit he hb in
/-- A side graph with at most one expanded direction at its saddles lies on finitely many
orbits. -/
private theorem exists_orbits_sideGraph
    (hk : ∀ l l' : Fin 3, morseSign k l = d → morseSign k l' = d → l = l') :
    ∃ F : Set M.carrier, F.Finite ∧
      sideGraph H d e k ⊆ ⋃ y : F, (fun t => H.flow t (y : M.carrier)) '' univ := by
  let ψ' := fun q : H.zeros k => Classical.choice (exists_linearRestPoint (H := H) hd q.2)
  refine ⟨(↑(H.zeros e) ∪ ↑(H.zeros k)) ∪
    ⋃ q, (fun a => (ψ' q).toFun (a, 0)) '' sphere 0 (ψ' q).radius,
    ((H.zeros e).finite_toSet.union (H.zeros k).finite_toSet).union
      (finite_iUnion fun q => (finite_sphere_expanded hk).image _), ?_⟩
  rintro x (hx | ⟨q, hq, hx⟩)
  · exact mem_iUnion.2 ⟨⟨x, Or.inl (Or.inl hx)⟩, 0, trivial, H.isFlow.map_zero x⟩
  by_cases hne : x = q
  · exact mem_iUnion.2 ⟨⟨x, Or.inl (Or.inr (hne ▸ hq))⟩, 0, trivial, H.isFlow.map_zero x⟩
  obtain ⟨t, a, ha, hta⟩ := (ψ' ⟨q, hq⟩).exists_sphere_eq_of_tendsto_atBot hne hx
  exact mem_iUnion.2 ⟨⟨(ψ' ⟨q, hq⟩).toFun (a, 0), Or.inr (mem_iUnion.2
    ⟨⟨q, hq⟩, a, mem_sphere_zero_iff_norm.2 ha, rfl⟩)⟩, d * t, trivial, hta⟩

omit he hb in
/-- A closed side graph with at most one expanded direction at its saddles has non-empty
preconnected complement in a connected manifold. -/
private theorem isConnected_compl_sideGraph [ConnectedSpace M.carrier]
    (hk : ∀ l l' : Fin 3, morseSign k l = d → morseSign k l' = d → l = l')
    (hG : IsClosed (sideGraph H d e k)) : IsConnected (sideGraph H d e k)ᶜ := by
  obtain ⟨F, hF, hsub⟩ := exists_orbits_sideGraph hd hk
  have := hF.countable.to_subtype
  have hγ : ∀ y : F, ∀ t ∈ (univ : Set ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => H.flow t y.1) t := by
    intro y t _
    have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => H.flow t y.1 :=
      H.isFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    exact h.contMDiffAt.of_le (by exact_mod_cast le_top)
  exact (isPathConnected_compl_of_subset_curves (by simp) hγ hG hsub).isConnected

end Side

/-- The lower graph is compact as soon as the branches into saddles of index one come from
sources. -/
theorem isCompact_lowGraph_of_branches
    (hb : ∀ x, ∀ q ∈ H.zeros 1, x ≠ q → Tendsto (fun t => H.flow t x) atTop (𝓝 q) →
      ∃ p ∈ H.zeros 0, Tendsto (fun t => H.flow t x) atBot (𝓝 p)) :
    IsCompact H.lowGraph :=
  lowGraph_eq (H := H) ▸ isCompact_sideGraph (Or.inr rfl)
    (fun l h => absurd (morseSign_eq_neg_one_iff.1 h) (by omega)) fun x q hq hne h => by
      obtain ⟨p, hp, hlim⟩ := hb x q hq hne
        (by simpa [Function.comp_def] using h.comp tendsto_neg_atTop_atBot)
      exact ⟨p, hp, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩

variable (H) in
/-- The two graphs lie on finitely many orbits. -/
theorem exists_orbits_lowGraph_union_highGraph : ∃ F : Set M.carrier, F.Finite ∧
    H.lowGraph ∪ H.highGraph ⊆ ⋃ y : F, (fun t => H.flow t (y : M.carrier)) '' univ := by
  obtain ⟨F, hF, hFsub⟩ := exists_orbits_sideGraph (H := H) (e := 0) (k := 1) (d := -1)
    (Or.inr rfl) fun l l' hl hl' => by
      rw [morseSign_eq_neg_one_iff] at hl hl'; exact Fin.ext (by omega)
  obtain ⟨F', hF', hF'sub⟩ := exists_orbits_sideGraph (H := H) (e := 3) (k := 2) (d := 1)
    (Or.inl rfl) fun l l' hl hl' => by
      rw [morseSign_eq_one_iff] at hl hl'; exact Fin.ext (by omega)
  rw [lowGraph_eq, highGraph_eq]
  refine ⟨F ∪ F', hF.union hF', union_subset (hFsub.trans ?_) (hF'sub.trans ?_)⟩ <;>
    refine iUnion_subset fun y => ?_
  · exact subset_iUnion_of_subset ⟨y, Or.inl y.2⟩ Subset.rfl
  · exact subset_iUnion_of_subset ⟨y, Or.inr y.2⟩ Subset.rfl

variable (hH : H.HasBranchesToExtrema)
include hH

/-- Backwards the branches into saddles of index one go to sources. -/
private theorem branch_low : ∀ x, ∀ q ∈ H.zeros 1, x ≠ q →
    Tendsto (fun t => H.dirFlow (-1) t x) atBot (𝓝 q) →
    ∃ p ∈ H.zeros 0, Tendsto (fun t => H.dirFlow (-1) t x) atTop (𝓝 p) := fun x q hq hne h => by
  obtain ⟨p, hp, hlim⟩ := hH.1 x q hq hne
    (by simpa [Function.comp_def] using h.comp tendsto_neg_atTop_atBot)
  exact ⟨p, hp, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩

/-- The branches out of saddles of index two go to sinks. -/
private theorem branch_high : ∀ x, ∀ q ∈ H.zeros 2, x ≠ q →
    Tendsto (fun t => H.dirFlow 1 t x) atBot (𝓝 q) →
    ∃ p ∈ H.zeros 3, Tendsto (fun t => H.dirFlow 1 t x) atTop (𝓝 p) := fun x q hq hne h => by
  simpa using hH.2 x q hq hne (by simpa using h)

/-- The lower graph is compact. -/
theorem isCompact_lowGraph : IsCompact H.lowGraph :=
  isCompact_lowGraph_of_branches hH.1

/-- The upper graph is compact. -/
theorem isCompact_highGraph : IsCompact H.highGraph :=
  highGraph_eq (H := H) ▸ isCompact_sideGraph (Or.inl rfl)
    (fun l h => absurd (morseSign_eq_one_iff.1 h) (by omega)) (branch_high hH)

/-- The two graphs are disjoint. -/
theorem disjoint_lowGraph_highGraph : Disjoint H.lowGraph H.highGraph := by
  refine disjoint_left.2 fun x hl hh => ?_
  have fix : ∀ {i}, x ∈ H.zeros i → Tendsto (fun t => H.flow t x) atBot (𝓝 x) := fun {i} hx => by
    obtain ⟨φ, hc⟩ := (H.isLinearZero i x hx).exists_chart
    simp [hc.flow_center H.isFlow H.contMDiff_field]
  have hbot : ∀ {i p}, i ≤ 1 → p ∈ H.zeros i → Tendsto (fun t => H.flow t x) atBot (𝓝 p) →
      False := by
    intro i p hi hp hlim
    rcases hh with hh | ⟨q, hq, hq'⟩
    · exact notMem_zeros_of_le_one hi (by norm_num) hp (tendsto_nhds_unique (fix hh) hlim ▸ hh)
    · exact notMem_zeros_of_le_one hi le_rfl hp (tendsto_nhds_unique hq' hlim ▸ hq)
  rcases hl with hl | ⟨q, hq, hq'⟩
  · exact hbot zero_le_one hl (fix hl)
  · by_cases hne : x = q
    · subst hne
      exact hbot le_rfl hq (fix hq)
    · obtain ⟨p, hp, hlim⟩ := hH.1 x q hq hne hq'
      exact hbot zero_le_one hp hlim

/-- A compact set off the upper graph is carried backwards into every neighbourhood of the lower
graph. -/
theorem exists_time_mapsTo_lowGraph {U C : Set M.carrier} (hU : IsOpen U) (hGU : H.lowGraph ⊆ U)
    (hC : IsCompact C) (hCH : Disjoint C H.highGraph) :
    ∃ T, ∀ t, T ≤ t → MapsTo (H.flow (-t)) C U := by
  obtain ⟨T, hT⟩ := exists_time_mapsTo_sideGraph (Or.inr rfl)
    (fun l h => absurd (morseSign_eq_neg_one_iff.1 h) (by omega)) (branch_low hH) hU
    (lowGraph_eq (H := H) ▸ hGU) hC fun x hx => by
      obtain ⟨p, hp, hlim⟩ :=
        exists_tendsto_atBot_of_notMem_highGraph (disjoint_left.1 hCH hx)
      exact ⟨p, hp, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩
  exact ⟨T, fun t ht x hx => by simpa using hT t ht hx⟩

/-- A compact set off the lower graph is carried forwards into every neighbourhood of the upper
graph. -/
theorem exists_time_mapsTo_highGraph {U C : Set M.carrier} (hU : IsOpen U)
    (hGU : H.highGraph ⊆ U) (hC : IsCompact C) (hCL : Disjoint C H.lowGraph) :
    ∃ T, ∀ t, T ≤ t → MapsTo (H.flow t) C U := by
  obtain ⟨T, hT⟩ := exists_time_mapsTo_sideGraph (Or.inl rfl)
    (fun l h => absurd (morseSign_eq_one_iff.1 h) (by omega)) (branch_high hH) hU
    (highGraph_eq (H := H) ▸ hGU) hC fun x hx => by
      simpa using exists_tendsto_atTop_of_notMem_lowGraph (disjoint_left.1 hCL hx)
  exact ⟨T, fun t ht x hx => by simpa using hT t ht hx⟩

variable [ConnectedSpace M.carrier]

/-- The complement of the lower graph of a connected manifold is connected. -/
theorem isConnected_compl_lowGraph : IsConnected H.lowGraphᶜ := by
  have hc := (isCompact_lowGraph hH).isClosed
  rw [lowGraph_eq] at hc ⊢
  exact isConnected_compl_sideGraph (Or.inr rfl)
    (fun l l' hl hl' => by rw [morseSign_eq_neg_one_iff] at hl hl'; exact Fin.ext (by omega)) hc

/-- The complement of the upper graph of a connected manifold is connected. -/
theorem isConnected_compl_highGraph : IsConnected H.highGraphᶜ := by
  have hc := (isCompact_highGraph hH).isClosed
  rw [highGraph_eq] at hc ⊢
  exact isConnected_compl_sideGraph (Or.inl rfl)
    (fun l l' hl hl' => by rw [morseSign_eq_one_iff] at hl hl'; exact Fin.ext (by omega)) hc

/-- Between the two graphs a connected manifold is connected. -/
theorem isConnected_compl_lowGraph_union_highGraph : IsConnected (H.lowGraph ∪ H.highGraph)ᶜ := by
  have hc := ((isCompact_lowGraph hH).union (isCompact_highGraph hH)).isClosed
  obtain ⟨F, hF, hsub⟩ := exists_orbits_lowGraph_union_highGraph H
  have := hF.countable.to_subtype
  have hγ : ∀ y : F, ∀ t ∈ (univ : Set ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => H.flow t y.1) t := fun y t _ =>
    ((H.isFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt).of_le
      (by exact_mod_cast le_top)
  exact (isPathConnected_compl_of_subset_curves (by simp) hγ hc hsub).isConnected

/-- The lower graph of a connected manifold is connected. -/
theorem isConnected_lowGraph : IsConnected H.lowGraph := by
  obtain ⟨⟨x, hx⟩, hD⟩ := isConnected_compl_highGraph hH
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp | hp, -⟩ := exists_tendsto_atBot_of_notMem_highGraph hx
    · exact ⟨p, Or.inl hp⟩
    · refine ⟨p, Or.inr ⟨p, hp, ?_⟩⟩
      obtain ⟨φ, hc⟩ := (H.isLinearZero 1 p hp).exists_chart
      simp [hc.flow_center H.isFlow H.contMDiff_field]
  · rw [lowGraph_eq]
    refine isPreconnected_sideGraph (Or.inr rfl)
      (fun l h => absurd (morseSign_eq_neg_one_iff.1 h) (by omega)) (branch_low hH) hD
      (lowGraph_eq (H := H) ▸ (disjoint_lowGraph_highGraph hH).subset_compl_right) fun y hy => ?_
    obtain ⟨p, hp, hlim⟩ := exists_tendsto_atBot_of_notMem_highGraph hy
    exact ⟨p, hp, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩

/-- The upper graph of a connected manifold is connected. -/
theorem isConnected_highGraph : IsConnected H.highGraph := by
  obtain ⟨⟨x, hx⟩, hD⟩ := isConnected_compl_lowGraph hH
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp | hp, -⟩ := exists_tendsto_atTop_of_notMem_lowGraph hx
    · exact ⟨p, Or.inl hp⟩
    · refine ⟨p, Or.inr ⟨p, hp, ?_⟩⟩
      obtain ⟨φ, hc⟩ := (H.isLinearZero 2 p hp).exists_chart
      simp [hc.flow_center H.isFlow H.contMDiff_field]
  · rw [highGraph_eq]
    refine isPreconnected_sideGraph (Or.inl rfl)
      (fun l h => absurd (morseSign_eq_one_iff.1 h) (by omega)) (branch_high hH) hD
      (highGraph_eq (H := H) ▸ (disjoint_lowGraph_highGraph hH).subset_compl_left) fun y hy => ?_
    simpa using exists_tendsto_atTop_of_notMem_lowGraph hy

end LinearZeroFlow

end Canon
