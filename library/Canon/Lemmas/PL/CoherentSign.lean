/-
The sign that an orientation of a simplicial complex gives to a piecewise-linear chart.
-/
import Canon.Lemmas.PL.PolyhedronChart
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# The sign of a chart in an oriented complex

Let the `n`-simplices of a finite complex `K` be oriented, and let `F` be a piecewise-linear chart
of the polyhedron of `K`.  On each `n`-simplex `v` at the point `p` the chart has a sign `ε = ±1`,
and the orientation gives `v` another sign.  Their product does not depend on `v`: it is the sign of
the chart at `p`.  For two `n`-simplices with a common facet both signs change, and any two
`n`-simplices at `p` are joined by a chain of such pairs, since the simplices of codimension at
least two do not disconnect small neighbourhoods.

## Main results

* `PL.exists_isCoherentSign_iff`: the signs of the listings of `n`-simplices that come from
  orientations.
* `PL.IsCoherentSign.exists_hasOrientationSign`: the sign of a chart exists at each point.
-/

open Set Filter Topology Module

namespace Geometry.SimplicialComplex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V] {n : ℕ}
  {K : SimplicialComplex ℝ V} {v : Fin (n + 1) → V}

/-- A reordered listing of a simplex lists the simplex. -/
theorem IsOrderedFace.comp_perm (hv : K.IsOrderedFace v) (π : Equiv.Perm (Fin (n + 1))) :
    K.IsOrderedFace (v ∘ π) :=
  ⟨hv.1.comp π.injective, by
    rw [← Finset.image_image, Finset.image_univ_equiv]
    exact hv.2⟩

/-- The vertices of a simplex are affinely independent. -/
theorem IsOrderedFace.affineIndependent (hv : K.IsOrderedFace v) : AffineIndependent ℝ v :=
  (K.indep hv.2).comp_embedding
    (⟨fun i => ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩, fun _ _ h =>
      hv.1 (congrArg Subtype.val h)⟩ : Fin (n + 1) ↪ (Finset.univ.image v : Finset V))

/-- A simplex lies in the polyhedron. -/
theorem IsOrderedFace.convexHull_subset (hv : K.IsOrderedFace v) :
    convexHull ℝ (range v) ⊆ K.space := by
  simpa using K.convexHull_subset_space hv.2

/-- An `n`-simplex has `n + 1` vertices. -/
theorem IsOrderedFace.card_image (hv : K.IsOrderedFace v) :
    (Finset.univ.image v).card = n + 1 := by
  rw [Finset.card_image_of_injective _ hv.1, Finset.card_univ, Fintype.card_fin]

/-- A finite complex has finitely many listings of `n`-simplices. -/
theorem finite_setOf_isOrderedFace (hK : K.faces.Finite) :
    {v : Fin (n + 1) → V | K.IsOrderedFace v}.Finite :=
  (Finite.pi' fun _ => hK.biUnion fun s _ => s.finite_toSet).subset fun _ hv i =>
    mem_biUnion hv.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))

end Geometry.SimplicialComplex

namespace PL

open Geometry.SimplicialComplex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V] {n : ℕ}
  {K : Geometry.SimplicialComplex ℝ V} {o : (Fin (n + 1) → V) → ℤˣ}

/-- The signs `o` of the listings of the `n`-simplices of `K` are those of an orientation of `K`. -/
structure IsCoherentSign (K : Geometry.SimplicialComplex ℝ V) (o : (Fin (n + 1) → V) → ℤˣ) :
    Prop where
  /-- Reordering a listing multiplies its sign by the sign of the permutation. -/
  comp_perm : ∀ v, K.IsOrderedFace v → ∀ π : Equiv.Perm (Fin (n + 1)),
    o (v ∘ π) = o v * Equiv.Perm.sign π
  /-- Two different `n`-simplices through one face of dimension `n - 1` orient it oppositely. -/
  opposite : ∀ (a a' : V) (g : Fin n → V), a ≠ a' → Finset.univ.image g ∈ K.faces →
    K.IsOrderedFace (Fin.cons a g : Fin (n + 1) → V) →
    K.IsOrderedFace (Fin.cons a' g : Fin (n + 1) → V) → o (Fin.cons a g) = -o (Fin.cons a' g)

/-- A complex has coherent signs exactly when it has an orientation. -/
theorem exists_isCoherentSign_iff (K : Geometry.SimplicialComplex ℝ V) :
    (∃ o : (Fin (n + 1) → V) → ℤˣ, IsCoherentSign K o) ↔ Nonempty (K.Orientation n) := by
  classical
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨{ toFun := fun v => if K.IsOrderedFace v then (o v : ℤ) else 0
              toFun_eq_zero := fun v hv => if_neg hv
              toFun_eq_one_or := fun v hv => ?_
              toFun_comp_perm := fun v π => ?_
              opposite := fun a a' g haa hg ha ha' => ?_ }⟩
    · rw [if_pos hv]
      exact (Int.units_eq_one_or (o v)).imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl
    · by_cases hv : K.IsOrderedFace v
      · rw [if_pos hv, if_pos (hv.comp_perm π), ho.comp_perm v hv, Units.val_mul, mul_comm]
      · rw [if_neg hv, if_neg fun h => hv ?_, mul_zero]
        simpa [Function.comp_assoc] using h.comp_perm π⁻¹
    · rw [if_pos ha, if_pos ha', ho.opposite a a' g haa hg ha ha', Units.val_neg]
  · rintro ⟨ω⟩
    have key : ∀ v, K.IsOrderedFace v →
        ((if ω.toFun v = 1 then 1 else -1 : ℤˣ) : ℤ) = ω.toFun v := fun v hv => by
      rcases ω.toFun_eq_one_or v hv with h | h <;> simp [h]
    refine ⟨fun v => if ω.toFun v = 1 then 1 else -1, fun v hv π => Units.ext ?_,
      fun a a' g haa hg ha ha' => Units.ext ?_⟩
    · rw [key _ (hv.comp_perm π), Units.val_mul, key v hv, ω.toFun_comp_perm, mul_comm]
    · rw [key _ ha, Units.val_neg, key _ ha', ω.opposite a a' g haa hg ha ha']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : AffineBasis (Fin (n + 1)) ℝ E} {F G : V → E} {p : V} {v w : Fin (n + 1) → V} {ε δ t t' : ℤˣ}

namespace IsChartAt

/-- A chart has a sign at each point of an `n`-simplex. -/
theorem exists_hasSimplexSign (hF : IsChartAt F K.space p) (hv : K.IsOrderedFace v)
    (hp : p ∈ convexHull ℝ (range v)) : ∃ ε, HasSimplexSign b ε F v p := by
  obtain ⟨u, hu, hFc, hFi, A, hA⟩ := hF.exists_selection
  exact PL.exists_hasSimplexSign hv.affineIndependent hp (nhdsWithin_mono _ hv.convexHull_subset hu)
    hFc hFi A hA

/-- A chart has opposite signs on the two sides of a facet. -/
theorem exists_hasSimplexSign_facet {a a' : V} {g : Fin n → V} {x : E}
    (hF : IsChartAt F K.space (simplexMap b (Fin.cons a g) x)) (haa : a ≠ a')
    (ha : K.IsOrderedFace (Fin.cons a g : Fin (n + 1) → V))
    (ha' : K.IsOrderedFace (Fin.cons a' g : Fin (n + 1) → V)) (hx0 : b.coord 0 x = 0)
    (hx : ∀ i, i ≠ 0 → 0 < b.coord i x) :
    ∃ ε, HasSimplexSign b ε F (Fin.cons a g) (simplexMap b (Fin.cons a g) x) ∧
      HasSimplexSign b (-ε) F (Fin.cons a' g) (simplexMap b (Fin.cons a g) x) := by
  obtain ⟨u, hu, hFc, hFi, A, hA⟩ := hF.exists_selection
  refine PL.exists_hasSimplexSign_facet ha.affineIndependent ha'.affineIndependent (fun q hq => ?_)
    hx0 hx (nhdsWithin_mono _ (union_subset ha.convexHull_subset ha'.convexHull_subset) hu)
    hFc hFi A hA
  refine convexHull_mono ?_ (K.inter_subset_convexHull ha.2 ha'.2 (by simpa using hq))
  simp only [Finset.coe_image, Finset.coe_univ, image_univ, Fin.range_cons]
  rintro c ⟨rfl | hc, hc'⟩
  · exact hc'.resolve_left haa
  · exact hc

/-- A point with a chart lies in an `n`-simplex. -/
theorem exists_isOrderedFace (b : AffineBasis (Fin (n + 1)) ℝ E) (hK : K.faces.Finite)
    (hF : IsChartAt F K.space p) :
    ∃ v : Fin (n + 1) → V, K.IsOrderedFace v ∧ p ∈ convexHull ℝ (range v) := by
  obtain ⟨s, hs, hc, hps⟩ := hF.exists_face hK
  obtain ⟨v, hv, hvs⟩ := exists_range_eq hs (finrank_eq_of_affineBasis b ▸ hc)
  have h : Finset.univ.image v = s := Finset.coe_injective (by simpa using hvs)
  exact ⟨v, ⟨hv.injective, h ▸ hs⟩, hvs ▸ hps⟩

end IsChartAt

/-- Two listings of one set differ by a permutation. -/
theorem exists_perm_eq {α : Type*} {v w : Fin (n + 1) → α} (hv : Function.Injective v)
    (hw : Function.Injective w) (h : range v = range w) :
    ∃ π : Equiv.Perm (Fin (n + 1)), v ∘ π = w :=
  ⟨(Equiv.ofInjective w hw).trans ((Equiv.setCongr h.symm).trans (Equiv.ofInjective v hv).symm),
    funext fun i => by simp [Equiv.apply_ofInjective_symm]⟩

/-- A listing of a facet of an `n`-simplex extends to one of the `n`-simplex. -/
theorem exists_isOrderedFace_cons (hv : K.IsOrderedFace v) {g : Fin n → V}
    (hg : Function.Injective g) (hgv : range g ⊆ range v) :
    ∃ a, K.IsOrderedFace (Fin.cons a g : Fin (n + 1) → V) ∧
      range (Fin.cons a g : Fin (n + 1) → V) = range v := by
  have hcg : (Finset.univ.image g).card = n := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, ha, hag⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.image g) (t := Finset.univ.image v) (by rw [hcg, hv.card_image]; omega)
  have h : insert a (Finset.univ.image g) = Finset.univ.image v :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ha (Finset.coe_subset.1 (by simpa using hgv)))
      (by rw [Finset.card_insert_of_notMem hag, hcg, hv.card_image])
  have h' : Finset.univ.image (Fin.cons a g : Fin (n + 1) → V) = Finset.univ.image v := by
    rw [← h]
    exact Finset.coe_injective (by simp [Fin.range_cons])
  exact ⟨a, ⟨Fin.cons_injective_iff.2 ⟨by simpa using hag, hg⟩, h' ▸ hv.2⟩,
    by simpa using congrArg ((↑) : Finset V → Set V) h'⟩

namespace IsCoherentSign

/-- The sign of a chart does not depend on the listing of an `n`-simplex. -/
theorem mul_eq_of_range_eq (ho : IsCoherentSign K o) (hv : K.IsOrderedFace v)
    (hw : K.IsOrderedFace w) (h : range v = range w) (hε : HasSimplexSign b ε F v p)
    (hδ : HasSimplexSign b δ F w p) : ε * o v = δ * o w := by
  obtain ⟨π, rfl⟩ := exists_perm_eq hv.1 hw.1 h
  rw [hδ.unique hw.affineIndependent (hε.comp_perm π), ho.comp_perm v hv, mul_mul_mul_comm,
    Int.units_mul_self, mul_one]

/-- At a point in no simplex of codimension at least two the sign of a chart does not depend on the
`n`-simplex. -/
theorem mul_eq_of_notMem (ho : IsCoherentSign K o) (hF : IsChartAt F K.space p)
    (hp : ∀ s ∈ K.faces, s.card < n → p ∉ convexHull ℝ (s : Set V)) (hv : K.IsOrderedFace v)
    (hw : K.IsOrderedFace w) (hε : HasSimplexSign b ε F v p) (hδ : HasSimplexSign b δ F w p) :
    ε * o v = δ * o w := by
  by_cases h : range v = range w
  · exact ho.mul_eq_of_range_eq hv hw h hε hδ
  -- `p` lies in the common face of the two simplices, which is a facet of both
  obtain ⟨t, ht⟩ : ∃ t, t = Finset.univ.image v ∩ Finset.univ.image w := ⟨_, rfl⟩
  have hpt : p ∈ convexHull ℝ (t : Set V) := by
    rw [ht, Finset.coe_inter]
    exact K.inter_subset_convexHull hv.2 hw.2
      ⟨by simpa using hε.mem_convexHull, by simpa using hδ.mem_convexHull⟩
  have hface : ∀ s : Finset V, s ⊆ t → p ∈ convexHull ℝ (s : Set V) → s ∈ K.faces := fun s hs hps =>
    K.down_closed hv.2 (hs.trans (ht ▸ Finset.inter_subset_left))
      (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨p, hps⟩))
  have hcard : t.card = n := by
    refine le_antisymm (Nat.lt_succ_iff.1 (lt_of_le_of_ne ?_ fun hc => h ?_))
      (not_lt.1 fun hc => hp _ (hface t subset_rfl hpt) hc hpt)
    · exact (Finset.card_le_card (ht ▸ Finset.inter_subset_left)).trans_eq hv.card_image
    · have h1 := Finset.eq_of_subset_of_card_le (s := t) (t := Finset.univ.image v)
        (ht ▸ Finset.inter_subset_left) (by rw [hv.card_image, hc])
      have h2 := Finset.eq_of_subset_of_card_le (s := t) (t := Finset.univ.image w)
        (ht ▸ Finset.inter_subset_right) (by rw [hw.card_image, hc])
      simpa using congrArg ((↑) : Finset V → Set V) (h1.symm.trans h2)
  obtain ⟨g, hg, hgt⟩ : ∃ g : Fin n → V, Function.Injective g ∧ range g = t :=
    ⟨fun i => (t.equivFinOfCardEq hcard).symm i, Subtype.val_injective.comp (Equiv.injective _), by
      rw [← Subtype.range_coe (s := (t : Set V))]
      exact (t.equivFinOfCardEq hcard).symm.surjective.range_comp _⟩
  have hgv : range g ⊆ range v := by
    rw [hgt, ht, Finset.coe_inter]
    simp
  have hgw : range g ⊆ range w := by
    rw [hgt, ht, Finset.coe_inter]
    simp
  obtain ⟨a, ha, hav⟩ := exists_isOrderedFace_cons hv hg hgv
  obtain ⟨a', ha', haw⟩ := exists_isOrderedFace_cons hw hg hgw
  have haa : a ≠ a' := by
    rintro rfl
    exact h (hav.symm.trans haw)
  -- it is an inner point of the facet
  obtain ⟨x, hx0, hx, rfl⟩ := exists_coord_pos (b := b) ha.affineIndependent (hgt ▸ hpt)
    fun i hi => by
      rw [show g '' {i}ᶜ = ((Finset.univ.erase i).image g : Finset V) by
        simp [compl_eq_univ_sdiff]] at hi
      refine hp _ (hface _ ?_ hi) (Finset.card_image_le.trans_lt ((Finset.card_erase_lt_of_mem
        (Finset.mem_univ i)).trans_eq (by simp))) hi
      rw [← Finset.coe_subset, ← hgt, Finset.coe_image]
      exact image_subset_range _ _
  obtain ⟨η, h1, h2⟩ := hF.exists_hasSimplexSign_facet haa ha ha' hx0 hx
  have hgf : Finset.univ.image g ∈ K.faces := by
    rw [show Finset.univ.image g = t from Finset.coe_injective (by simpa using hgt)]
    exact hface t subset_rfl hpt
  rw [ho.mul_eq_of_range_eq hv ha hav.symm hε h1, ho.mul_eq_of_range_eq hw ha' haw.symm hδ h2,
    ho.opposite a a' g haa hgf ha ha', mul_neg, neg_mul]

end IsCoherentSign

/-- The signs `o` of the listings of the `n`-simplices of `K` give the chart `F` the sign `t` at the
point `p`. -/
def HasOrientationSign (b : AffineBasis (Fin (n + 1)) ℝ E) (K : Geometry.SimplicialComplex ℝ V)
    (o : (Fin (n + 1) → V) → ℤˣ) (t : ℤˣ) (F : V → E) (p : V) : Prop :=
  ∀ v, K.IsOrderedFace v → p ∈ convexHull ℝ (range v) → HasSimplexSign b (t * o v) F v p

namespace HasOrientationSign

/-- An orientation gives a chart at most one sign at a point. -/
theorem unique (h : HasOrientationSign b K o t F p) (h' : HasOrientationSign b K o t' F p)
    (hK : K.faces.Finite) (hF : IsChartAt F K.space p) : t = t' := by
  obtain ⟨v, hv, hpv⟩ := hF.exists_isOrderedFace b hK
  exact mul_right_cancel ((h v hv hpv).unique hv.affineIndependent (h' v hv hpv))

/-- The sign of a chart in an oriented complex is locally constant. -/
theorem eventually (h : HasOrientationSign b K o t F p) (hK : K.faces.Finite) :
    ∀ᶠ q in 𝓝 p, HasOrientationSign b K o t F q := by
  refine (finite_setOf_isOrderedFace hK).eventually_all.2 fun v hv => ?_
  by_cases hp : p ∈ convexHull ℝ (range v)
  · exact eventually_nhdsWithin_iff.1 ((h v hv hp).eventually hv.affineIndependent)
  · filter_upwards [((finite_range v).isClosed_convexHull ℝ).isOpen_compl.mem_nhds hp] with q hq h
    exact absurd h hq

/-- The sign of a chart is multiplied by `δ` when a selection among affine maps of sign `δ`
follows. -/
theorem comp (h : HasOrientationSign b K o t F p) {A : Finset (E →ᵃ[ℝ] E)}
    (hA : ∀ a ∈ A, 0 < ((δ : ℤ) : ℝ) * LinearMap.det a.linear)
    (hG : ∀ᶠ q in 𝓝[K.space] p, ∃ a ∈ A, G q = a (F q)) :
    HasOrientationSign b K o (δ * t) G p := fun v hv hpv => by
  rw [mul_assoc]
  exact (h v hv hpv).comp hv.affineIndependent hA (nhdsWithin_mono _ hv.convexHull_subset hG)

end HasOrientationSign

omit [FiniteDimensional ℝ E] in
/-- An inner point of an `n`-simplex lies in no simplex of codimension at least two. -/
theorem notMem_convexHull_of_mem_interior (hv : K.IsOrderedFace v) {y : E}
    (hy : y ∈ interior (convexHull ℝ (range b))) {s : Finset V} (hs : s ∈ K.faces)
    (hc : s.card < n) : simplexMap b v y ∉ convexHull ℝ (s : Set V) := by
  intro h
  obtain ⟨a, ha, has⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := s) (t := Finset.univ.image v) (by rw [hv.card_image]; omega)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  have h1 := K.inter_subset_convexHull hv.2 hs
    ⟨by simpa using simplexMap_mem_convexHull (v := v) (interior_subset hy), h⟩
  rw [b.interior_convexHull] at hy
  refine (hy i).ne' (coord_eq_zero_of_mem_convexHull hv.affineIndependent (convexHull_mono ?_ h1))
  rintro c ⟨hcv, hcs⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hcv)
  exact ⟨j, fun hj => has (by rwa [mem_singleton_iff.1 hj] at hcs), rfl⟩

namespace IsCoherentSign

/-- At a point in no simplex of codimension at least two an orientation gives a chart a sign. -/
theorem exists_hasOrientationSign_of_notMem (ho : IsCoherentSign K o) (hK : K.faces.Finite)
    (hF : IsChartAt F K.space p) (hp : ∀ s ∈ K.faces, s.card < n → p ∉ convexHull ℝ (s : Set V)) :
    ∃ t, HasOrientationSign b K o t F p := by
  obtain ⟨v, hv, hpv⟩ := hF.exists_isOrderedFace b hK
  obtain ⟨ε, hε⟩ := hF.exists_hasSimplexSign (b := b) hv hpv
  refine ⟨ε * o v, fun w hw hpw => ?_⟩
  obtain ⟨δ, hδ⟩ := hF.exists_hasSimplexSign (b := b) hw hpw
  rwa [ho.mul_eq_of_notMem hF hp hv hw hε hδ, mul_assoc, Int.units_mul_self, mul_one]

/-- **The sign of a chart in an oriented complex.**  An orientation of a finite complex gives a
piecewise-linear chart a sign at each point. -/
theorem exists_hasOrientationSign (ho : IsCoherentSign K o) (hK : K.faces.Finite)
    (hF : ∀ᶠ q in 𝓝[K.space] p, IsChartAt F K.space q) (hp : p ∈ K.space) :
    ∃ t, HasOrientationSign b K o t F p := by
  have hFp := hF.self_of_nhdsWithin hp
  obtain ⟨N, hN, hNF, hNc⟩ := hFp.exists_isPreconnected_diff hK hF
  rw [finrank_eq_of_affineBasis b] at hNc
  set S : Set V := {q | ∃ s ∈ K.faces, s.card < n ∧ q ∈ convexHull ℝ (s : Set V)}
  -- the sign is constant near `p` off the simplices of codimension at least two
  have hex : ∀ q ∈ N \ S, ∃ t, HasOrientationSign b K o t F q := fun q hq =>
    ho.exists_hasOrientationSign_of_notMem hK (hNF hq.1) fun s hs hc hqs => hq.2 ⟨s, hs, hc, hqs⟩
  choose! T hT using hex
  have hTc : ContinuousOn T (N \ S) := fun q hq => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hT q hq).eventually hK), self_mem_nhdsWithin]
      with q' h1 h2
    exact h1.unique (hT q' h2) hK (hNF h2.1)
  -- each `n`-simplex at `p` has inner points near `p`
  have key : ∀ v, K.IsOrderedFace v → p ∈ convexHull ℝ (range v) →
      ∃ q ∈ N \ S, HasSimplexSign b (T q * o v) F v p := fun v hv hpv => by
    obtain ⟨ε, hε⟩ := hFp.exists_hasSimplexSign (b := b) hv hpv
    obtain ⟨x, hx, rfl, -⟩ := id hε
    have h1 := (hε.eventually hv.affineIndependent).and (nhdsWithin_mono _ hv.convexHull_subset hN)
    rw [← map_nhdsWithin_simplexMap hv.affineIndependent, eventually_map,
      eventually_nhdsWithin_iff] at h1
    obtain ⟨y, hyi, hy⟩ := ((mem_closure_iff_frequently.1
      (convexHull_subset_closure_interior b hx)).and_eventually h1).exists
    obtain ⟨h2, h3⟩ := hy (interior_subset hyi)
    have hyS : simplexMap b v y ∈ N \ S := ⟨h3, fun ⟨s, hs, hc, hys⟩ =>
      notMem_convexHull_of_mem_interior hv hyi hs hc hys⟩
    exact ⟨_, hyS, h2.unique hv.affineIndependent (hT _ hyS v hv h2.mem_convexHull) ▸ hε⟩
  obtain ⟨v₀, hv₀, hpv₀⟩ := hFp.exists_isOrderedFace b hK
  obtain ⟨q₀, hq₀, -⟩ := key v₀ hv₀ hpv₀
  refine ⟨T q₀, fun v hv hpv => ?_⟩
  obtain ⟨q, hq, h⟩ := key v hv hpv
  rwa [hNc.constant hTc hq₀ hq]

end IsCoherentSign

end PL
