import Canon.Lemmas.StatementNotions.PLPolytope.Cut
import Canon.Lemmas.StatementNotions.PLPolytope.Top

/-!
# Facets of polytopes

A polytope is cut out of its affine span by finitely many half-spaces, one for each facet.

## Main definitions

* `PLBlob.IsFacetSystem P o S`: the functions in `S` define the facets of `P`.

## Main results

* `PLBlob.IsPolyhedron.exists_isFacetSystem`: polyhedra have facets.
* `PLBlob.IsFacetSystem.finrank_facet`: the dimension of a facet.
* `PLBlob.IsFacetSystem.mem_boundarySet_iff`: the boundary is the union of the facets.
* `PLBlob.eventually_mem_top_iff`: the top near a point.
-/

open Filter Set Topology

noncomputable section

namespace PLBlob

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} {k : ℕ}

/-- The functions in `S` define the **facets** of `P`: inside its affine span, `P` is where they are
nonnegative, none of them can be omitted, and all have the value `1` at the point `o`. -/
structure IsFacetSystem (P : Set V) (o : V) (S : Finset (V →ᵃ[ℝ] ℝ)) : Prop where
  apply_eq_one : ∀ l ∈ S, l o = 1
  mem_iff : ∀ x, x ∈ P ↔ x ∈ affineSpan ℝ P ∧ ∀ l ∈ S, 0 ≤ l x
  exists_neg : ∀ l ∈ S, ∃ x ∈ affineSpan ℝ P, l x < 0 ∧ ∀ m ∈ S, m ≠ l → 0 ≤ m x

variable [FiniteDimensional ℝ V]

/-- A polytope has facets. -/
theorem IsPolyhedron.exists_isFacetSystem (hP : IsPolyhedron P) (hne : P.Nonempty) :
    ∃ o ∈ P, ∃ S, IsFacetSystem P o S := by
  classical
  let R (S : Finset (V →ᵃ[ℝ] ℝ)) : Prop := ∀ x, x ∈ P ↔ x ∈ affineSpan ℝ P ∧ ∀ l ∈ S, 0 ≤ l x
  have hR : ∃ S, R S := by
    obtain ⟨S, hS⟩ := hP
    refine ⟨S, fun x => ⟨fun hx => ⟨subset_affineSpan ℝ P hx, ?_⟩, fun hx => ?_⟩⟩
    · rw [hS] at hx
      exact hx
    · rw [hS]
      exact hx.2
  obtain ⟨S, hS, hmin⟩ := exists_minimal_of_wellFoundedLT R hR
  obtain ⟨o, ho, hoP⟩ := exists_forall_eventually_mem hP.convex hne
  have hneg (l) (hl : l ∈ S) : ∃ x ∈ affineSpan ℝ P, l x < 0 ∧ ∀ m ∈ S, m ≠ l → 0 ≤ m x := by
    by_contra! h
    refine Finset.notMem_erase l S (hmin (fun x => ?_) (S.erase_subset l) hl)
    refine (hS x).trans (and_congr_right fun hx =>
      ⟨fun h' m hm => h' m (Finset.mem_of_mem_erase hm), fun h' => ?_⟩)
    have hlx : 0 ≤ l x := by
      by_contra! hlx
      obtain ⟨m, hm, hml, hmx⟩ := h x hx hlx
      exact hmx.not_ge (h' m (Finset.mem_erase.2 ⟨hml, hm⟩))
    intro m hm
    rcases eq_or_ne m l with rfl | hml
    exacts [hlx, h' m (Finset.mem_erase.2 ⟨hml, hm⟩)]
  have hpos (l) (hl : l ∈ S) : 0 < l o := by
    refine (((hS o).1 ho).2 l hl).lt_of_ne' fun h0 => ?_
    obtain ⟨x, hx, hlx, -⟩ := hneg l hl
    obtain ⟨t, ht, ht0 : 0 < t⟩ := ((hoP x hx).and self_mem_nhdsWithin).exists
    have := ((hS _).1 ht).2 l hl
    rw [affineMap_add_smul, ← vsub_eq_sub, l.linearMap_vsub, h0, zero_add, vsub_eq_sub,
      sub_zero] at this
    exact (mul_neg_of_pos_of_neg ht0 hlx).not_ge this
  have hinv (l) (hl : l ∈ S) (x : V) : 0 ≤ ((l o)⁻¹ • l) x ↔ 0 ≤ l x := by
    simp [hpos l hl]
  refine ⟨o, ho, S.image fun l => (l o)⁻¹ • l, ?_, fun x => ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun l hl => inv_mul_cancel₀ (hpos l hl).ne'
  · rw [hS x, Finset.forall_mem_image]
    exact and_congr_right fun _ => forall₂_congr fun l hl => (hinv l hl x).symm
  · simp only [Finset.forall_mem_image]
    intro l hl
    obtain ⟨x, hx, hlx, h⟩ := hneg l hl
    refine ⟨x, hx, ?_, fun m hm hml => (hinv m hm x).2 (h m hm ?_)⟩
    · exact lt_of_not_ge fun h => hlx.not_ge ((hinv l hl x).1 h)
    · rintro rfl
      exact hml rfl

/-- Near the point `x`, the faces of `Q` through which one leaves `Q` in the direction `w` form the
top of `Q`. -/
theorem eventually_mem_top_iff {Q A : Set V} {S : Finset (V →ᵃ[ℝ] ℝ)} {J : Set (V →ᵃ[ℝ] ℝ)}
    {w x : V} (hQ : ∀ z, z ∈ Q ↔ z ∈ A ∧ ∀ l ∈ S, 0 ≤ l z) (hA : ∀ z ∈ A, ∀ t : ℝ, z + t • w ∈ A)
    (hJ : ∀ l ∈ S, l x = 0 → (l ∈ J ↔ l.linear w < 0)) :
    ∀ᶠ z in 𝓝 x, (z ∈ Q ∧ ∃ l ∈ S, l ∈ J ∧ l z = 0) ↔ z ∈ top w Q := by
  have h : ∀ᶠ z in 𝓝 x, ∀ l ∈ S, l z = 0 → l x = 0 := by
    refine (Finset.eventually_all S).2 fun l _ => ?_
    by_cases hl : l x = 0
    · exact Eventually.of_forall fun _ _ => hl
    · filter_upwards [l.continuous_of_finiteDimensional.continuousAt.eventually_ne hl] with z hz hz'
      exact absurd hz' hz
  filter_upwards [h] with z hz
  constructor
  · rintro ⟨hzQ, l, hl, hlJ, hlz⟩
    refine ⟨hzQ, fun t ht htQ => ?_⟩
    have := ((hQ _).1 htQ).2 l hl
    rw [affineMap_add_smul, hlz, zero_add] at this
    exact (mul_neg_of_pos_of_neg ht ((hJ l hl (hz l hl hlz)).1 hlJ)).not_ge this
  · rintro ⟨hzQ, hztop⟩
    refine ⟨hzQ, ?_⟩
    by_contra! hno
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l ∈ S, 0 ≤ l (z + t • w) := by
      refine (Finset.eventually_all S).2 fun l hl => ?_
      rcases (((hQ z).1 hzQ).2 l hl).eq_or_lt with hlz | hlz
      · have := mt (hJ l hl (hz l hl hlz.symm)).2 fun hlJ => hno l hl hlJ hlz.symm
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [affineMap_add_smul, ← hlz, zero_add]
        exact mul_nonneg ht.le (not_lt.1 this)
      · have : Continuous fun t : ℝ => l (z + t • w) :=
          l.continuous_of_finiteDimensional.comp (by fun_prop)
        exact nhdsWithin_le_nhds ((this.tendsto' 0 (l z) (by simp)).eventually_const_le hlz)
    obtain ⟨t, ht, ht0 : 0 < t⟩ := (h.and self_mem_nhdsWithin).exists
    exact hztop t ht0 ((hQ _).2 ⟨hA z ((hQ z).1 hzQ).1 t, ht⟩)

namespace IsFacetSystem

variable {o : V} {S : Finset (V →ᵃ[ℝ] ℝ)} {l : V →ᵃ[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
theorem nonneg (h : IsFacetSystem P o S) (hl : l ∈ S) {x : V} (hx : x ∈ P) : 0 ≤ l x :=
  ((h.mem_iff x).1 hx).2 l hl

omit [FiniteDimensional ℝ V] in
theorem linear_sub (h : IsFacetSystem P o S) (hl : l ∈ S) (x : V) : l.linear (x - o) = l x - 1 := by
  rw [← vsub_eq_sub, l.linearMap_vsub, h.apply_eq_one l hl, vsub_eq_sub]

omit [FiniteDimensional ℝ V] in
/-- A facet contains a point that lies on no other facet. -/
theorem exists_pos (h : IsFacetSystem P o S) (ho : o ∈ P) (hl : l ∈ S) :
    ∃ z ∈ P, l z = 0 ∧ ∀ m ∈ S, m ≠ l → 0 < m z := by
  obtain ⟨x, hx, hlx, hm⟩ := h.exists_neg l hl
  have h1 : 0 < 1 - l x := by linarith
  let a : ℝ := 1 / (1 - l x)
  have ha0 : 0 < a := by positivity
  have ha1 : 0 < 1 - a := by
    rw [sub_pos, div_lt_one h1]
    linarith
  have hz (m) (hm : m ∈ S) : m (a • x + (1 - a) • o) = a * m x + (1 - a) := by
    rw [Convex.combo_affine_apply (by ring), h.apply_eq_one m hm, smul_eq_mul, smul_eq_mul, mul_one]
  have hlz : l (a • x + (1 - a) • o) = 0 := by
    rw [hz l hl]
    simp only [a]
    field_simp
    ring
  have hmz (m) (hmS : m ∈ S) (hml : m ≠ l) : 0 < m (a • x + (1 - a) • o) := by
    rw [hz m hmS]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha0.le (hm m hmS hml)) ha1
  refine ⟨_, (h.mem_iff _).2 ⟨(affineSpan ℝ P).convex hx (subset_affineSpan ℝ P ho) ha0.le ha1.le
    (by ring), fun m hm => ?_⟩, hlz, hmz⟩
  rcases eq_or_ne m l with rfl | hml
  exacts [hlz.ge, (hmz m hm hml).le]

/-- The dimension of a facet. -/
theorem finrank_facet (h : IsFacetSystem P o S) (ho : o ∈ P) (hl : l ∈ S) :
    Module.finrank ℝ (vectorSpan ℝ {x ∈ P | l x = 0}) + 1 =
      Module.finrank ℝ (vectorSpan ℝ P) := by
  obtain ⟨x, hx, hlx, hm⟩ := h.exists_neg l hl
  -- without the function `l` the facet lies in the interior
  let P' : Set V := affineSpan ℝ P ∩ {x | ∀ m ∈ S, m ≠ l → 0 ≤ m x}
  have hPP' : P ⊆ P' := fun x hx => ⟨subset_affineSpan ℝ P hx, fun m hm _ => h.nonneg hm hx⟩
  have hP' : Convex ℝ P' := by
    refine (affineSpan ℝ P).convex.inter ?_
    simp only [ofPred_forall]
    exact convex_iInter fun m => convex_iInter₂ fun _ _ => (convex_Ici 0).affine_preimage m
  have hspan : vectorSpan ℝ P' = vectorSpan ℝ P := by
    refine le_antisymm ?_ (vectorSpan_mono ℝ hPP')
    refine (vectorSpan_mono ℝ inter_subset_left).trans ?_
    rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
  have hfacet : {x ∈ P | l x = 0} = P' ∩ {x | l x = 0} := by
    ext z
    refine ⟨fun hz => ⟨hPP' hz.1, hz.2⟩, fun hz => ⟨(h.mem_iff z).2 ⟨hz.1.1, fun m hm => ?_⟩, hz.2⟩⟩
    rcases eq_or_ne m l with rfl | hml
    exacts [hz.2.ge, hz.1.2 m hm hml]
  rw [hfacet, ← hspan]
  exact finrank_vectorSpan_inter_hyperplane hP' (hPP' ho) (by rw [h.apply_eq_one l hl]; simp)
    ⟨hx, hm⟩ hlx

/-- The boundary of a polytope is the union of its facets. -/
theorem mem_boundarySet_iff (h : IsFacetSystem P o S) (hP : IsPolytope P) (ho : o ∈ P)
    (hk : Module.finrank ℝ (vectorSpan ℝ P) = k + 1) {x : V} (hx : x ∈ P) :
    x ∈ boundarySet (k + 1) P ↔ ∃ l ∈ S, l x = 0 := by
  rw [mem_boundarySet_iff_of_convex hP.convex hP.isCompact hk hx]
  constructor
  · rintro ⟨f, hfx, hf, y, hy, hfy⟩
    by_contra! hno
    have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l ∈ S, 0 ≤ l (x + t • (x - y)) := by
      refine (Finset.eventually_all S).2 fun l hl => ?_
      have : Continuous fun t : ℝ => l (x + t • (x - y)) :=
        l.continuous_of_finiteDimensional.comp (by fun_prop)
      exact nhdsWithin_le_nhds ((this.tendsto' 0 (l x) (by simp)).eventually_const_le
        ((h.nonneg hl hx).lt_of_ne' (hno l hl)))
    obtain ⟨t, ht, ht0 : 0 < t⟩ := (h'.and self_mem_nhdsWithin).exists
    have := hf _ ((h.mem_iff _).2 ⟨?_, ht⟩)
    · rw [affineMap_add_smul, ← vsub_eq_sub, f.linearMap_vsub, hfx, vsub_eq_sub] at this
      linarith [mul_pos ht0 hfy]
    · rw [add_comm]
      exact vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan (mem_affineSpan ℝ hx)
        (Submodule.smul_mem _ t (vsub_mem_vectorSpan ℝ hx hy))
  · rintro ⟨l, hl, hlx⟩
    exact ⟨l, hlx, fun y hy => h.nonneg hl hy, o, ho, by rw [h.apply_eq_one l hl]; simp⟩

/-- The directions of a facet. -/
theorem mem_vectorSpan_facet (h : IsFacetSystem P o S) (ho : o ∈ P) (hl : l ∈ S) {w : V}
    (hw : w ∈ vectorSpan ℝ P) (hlw : l.linear w = 0) : w ∈ vectorSpan ℝ {x ∈ P | l x = 0} := by
  obtain ⟨z, hz, hlz, hmz⟩ := h.exists_pos ho hl
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ m ∈ S, 0 ≤ m (z + t • w) := by
    refine (Finset.eventually_all S).2 fun m hm => ?_
    rcases eq_or_ne m l with rfl | hml
    · exact Eventually.of_forall fun t => by rw [affineMap_add_smul, hlz, hlw]; simp
    · have : Continuous fun t : ℝ => m (z + t • w) :=
        m.continuous_of_finiteDimensional.comp (by fun_prop)
      exact nhdsWithin_le_nhds ((this.tendsto' 0 (m z) (by simp)).eventually_const_le
        (hmz m hm hml))
  obtain ⟨t, ht, ht0 : 0 < t⟩ := (h'.and self_mem_nhdsWithin).exists
  have hzt : z + t • w ∈ {x ∈ P | l x = 0} := by
    refine ⟨(h.mem_iff _).2 ⟨?_, ht⟩, by rw [affineMap_add_smul, hlz, hlw]; simp⟩
    rw [add_comm]
    exact vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan (mem_affineSpan ℝ hz)
      (Submodule.smul_mem _ t hw)
  have := vsub_mem_vectorSpan ℝ hzt ⟨hz, hlz⟩
  rw [vsub_eq_sub, add_sub_cancel_left] at this
  exact (Submodule.smul_mem_iff _ ht0.ne').1 this

omit [FiniteDimensional ℝ V] in
/-- Different facets are met in different order by a generic direction. -/
theorem exists_injOn (h : IsFacetSystem P o S) (ho : o ∈ P) :
    ∃ u ∈ vectorSpan ℝ P, InjOn (fun l : V →ᵃ[ℝ] ℝ => l.linear u) S := by
  have key (p : {p : S × S // p.1 ≠ p.2}) :
      ∃ v ∈ vectorSpan ℝ P, (p.1.1.1.linear - p.1.2.1.linear) v ≠ 0 := by
    obtain ⟨⟨⟨l, hl⟩, ⟨m, hm⟩⟩, hne⟩ := p
    obtain ⟨z, hz, hlz, hz'⟩ := h.exists_pos ho hl
    refine ⟨z - o, vsub_mem_vectorSpan ℝ hz ho, ?_⟩
    have := hz' m hm fun h => hne (Subtype.ext h.symm)
    rw [LinearMap.sub_apply, h.linear_sub hl, h.linear_sub hm, hlz]
    linarith
  obtain ⟨u, hu, hS⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _ _ key
  refine ⟨u, hu, fun l hl m hm hlm => ?_⟩
  by_contra hne
  exact hS ⟨(⟨l, hl⟩, ⟨m, hm⟩), fun h => hne (congrArg Subtype.val h)⟩ (sub_eq_zero.2 hlm)

end IsFacetSystem

end PLBlob

end
