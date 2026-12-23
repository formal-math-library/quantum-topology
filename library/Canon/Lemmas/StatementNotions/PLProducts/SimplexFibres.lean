import Canon.Lemmas.StatementNotions.PLPolytope.Cells

/-!
# Degeneracy maps of simplices

## Main definitions

* `PLBlob.PLProducts.simplex k`: the standard simplex as a manifold.

## Main results

* `PLBlob.PLProducts.exists_ball_fibre`: the fibres of an iterated degeneracy map are balls of the
  expected dimension, except where a coordinate that is a sum of several ones is zero.
* `PLBlob.PLProducts.exists_isPL_injOn`: an iterated degeneracy map `Δˡ → Δᵏ` embeds `Δˡ` in
  `Δᵏ × ℝˡ⁻ᵏ`.
-/

open Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace PLBlob.PLProducts

variable {k l : ℕ}

theorem isPolytope_stdSimplex (k : ℕ) : IsPolytope (stdSimplex ℝ (Fin (k + 1))) :=
  ⟨Finset.univ.image fun i => Pi.single i 1, by simp [convexHull_rangle_single_eq_stdSimplex]⟩

theorem finrank_vectorSpan_stdSimplex (k : ℕ) :
    Module.finrank ℝ (vectorSpan ℝ (stdSimplex ℝ (Fin (k + 1)))) = k := by
  rw [← convexHull_rangle_single_eq_stdSimplex, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]
  have h := (Pi.basisFun ℝ (Fin (k + 1))).linearIndependent.affineIndependent
  rw [funext (Pi.basisFun_apply ℝ (Fin (k + 1)))] at h
  exact h.finrank_vectorSpan (Fintype.card_fin _)

/-- The maps of simplices that are given on the vertices are piecewise linear. -/
theorem isPL_map {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (s : ι → κ) :
    IsPL (stdSimplex.map s : stdSimplex ℝ ι → stdSimplex ℝ κ) :=
  isPL_of_affine (stdSimplex.continuous_map s) (FunOnFinite.linearMap ℝ ℝ s).toAffineMap
    fun _ => rfl

/-- The standard simplex. -/
def simplex (k : ℕ) : Manifold k := Polytope.toManifold (n := k + 1)
  { carrier := stdSimplex ℝ (Fin (k + 1))
    isPolytope := isPolytope_stdSimplex k
    nonempty := ⟨_, single_mem_stdSimplex ℝ 0⟩
    finrank_eq := finrank_vectorSpan_stdSimplex k }

/-- The boundary of a simplex consists of its faces. -/
theorem mem_rim_simplex_iff {y : stdSimplex ℝ (Fin (k + 1))} :
    (y : simplex k) ∈ (simplex k).rim ↔ ∃ a, y a = 0 := by
  obtain _ | k := k
  · refine iff_of_false id fun ⟨a, ha⟩ => zero_ne_one (ha.symm.trans
      ((Fintype.sum_subsingleton (ι := Fin 1) y.1 a).symm.trans y.2.2))
  refine (Manifold.mem_range_incl_iff.trans (mem_boundarySet_iff _).symm).trans
    ((mem_boundarySet_iff_of_convex (convex_stdSimplex ℝ _) (isCompact_stdSimplex ℝ _)
      (finrank_vectorSpan_stdSimplex _) y.2).trans ⟨fun ⟨f, hf, hf0, z, hz, hfz⟩ => ?_,
        fun ⟨a, ha⟩ => ?_⟩)
  · by_contra! h
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
    have ha0 : 0 < y a := (stdSimplex.zero_le y a).lt_of_ne' (h a)
    have hw (r) : AffineMap.lineMap y.1 z (-y a) r = y r + y a * (y r - z r) := by
      rw [AffineMap.lineMap_apply_module', Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      show -y a * (z r - y r) + y r = _
      ring
    have h1 := hf0 (AffineMap.lineMap y.1 z (-y a)) ⟨fun r => ?_, ?_⟩
    · rw [AffineMap.apply_lineMap, hf, AffineMap.lineMap_apply_ring, mul_zero, zero_add] at h1
      nlinarith
    · rw [hw]
      nlinarith [ha r (Finset.mem_univ r), (mem_Icc_of_mem_stdSimplex hz r).2]
    · simp_rw [hw, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [stdSimplex.sum_eq_one, hz.2, sub_self, mul_zero, add_zero]
  · let c : (Fin (k + 2) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a
    refine ⟨c.toAffineMap, ha, fun z hz => hz.1 a, _, single_mem_stdSimplex ℝ a, ?_⟩
    exact one_pos.trans_eq (Pi.single_eq_same (M := fun _ => ℝ) a 1).symm

/-- Boundary points are preserved by a map that is injective near the point and onto a neighbourhood
of its image. -/
theorem mem_rim_iff_of_injOn {L Y : Manifold k} {i : L → Y} (hi : IsPL i) {b : L} {B : Set L}
    (hB : B ∈ 𝓝 b) (hBc : IsClosed B) (hiB : InjOn i B) (h : i '' B ∈ 𝓝 (i b)) :
    i b ∈ Y.rim ↔ b ∈ L.rim := by
  obtain _ | k := k
  · exact Iff.rfl
  have hc : CompactSpace B := isCompact_iff_compactSpace.1 hBc.isCompact
  have hf : Continuous fun x : B => i x := hi.continuous.comp continuous_subtype_val
  have hr : range (fun x : B => i x) ∈ 𝓝 (i b) := image_eq_range i B ▸ h
  have h' := TopManifold.mem_boundary_iff_of_nhds_homeomorph (n := k + 1)
    (hf.isClosedEmbedding hiB.injective).isEmbedding.toHomeomorph ⟨b, mem_of_mem_nhds hB⟩ hB hr
  exact (Manifold.mem_range_incl_iff.trans h'.symm).trans Manifold.mem_range_incl_iff.symm

theorem map_apply (s : Fin (l + 1) → Fin (k + 1)) (x : stdSimplex ℝ (Fin (l + 1))) (a) :
    stdSimplex.map s x a = ∑ r with s r = a, x r :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ s x.1 a

/-- The points of a simplex with the same image under a degeneracy map and the same coordinates
outside the vertices `σ a`, one over each vertex `a`, are equal. -/
theorem eq_of_map_eq {s : Fin (l + 1) → Fin (k + 1)} {σ : Fin (k + 1) → Fin (l + 1)}
    (hσ : ∀ a, s (σ a) = a) {x z : stdSimplex ℝ (Fin (l + 1))}
    (h : stdSimplex.map s x = stdSimplex.map s z) (h' : ∀ r ∉ range σ, x r = z r) : x = z := by
  refine stdSimplex.ext (funext fun r => ?_)
  by_cases hr : r ∈ range σ
  · obtain ⟨a, rfl⟩ := hr
    have h1 := DFunLike.congr_fun h a
    have ha : σ a ∈ Finset.univ.filter fun r => s r = a := by simp [hσ]
    rw [map_apply, map_apply, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha] at h1
    refine add_right_cancel (h1.trans (congrArg _ (Finset.sum_congr rfl fun b hb =>
      (h' b ?_).symm)))
    rintro ⟨a', rfl⟩
    simp [hσ] at hb
    exact hb.1 (congrArg σ hb.2)
  · exact h' r hr

/-- An iterated degeneracy map `Δˡ → Δᵏ` embeds `Δˡ` in `Δᵏ × ℝˡ⁻ᵏ`. -/
theorem exists_isPL_injOn {s : Fin (l + 1) → Fin (k + 1)} (hs : Surjective s) :
    ∃ h : stdSimplex ℝ (Fin (l + 1)) → Fin (l - k) → ℝ,
      IsPL (fun x => (⟨h x, trivial⟩ : (univ : Set (Fin (l - k) → ℝ)))) ∧
        ∀ y, InjOn h (stdSimplex.map s ⁻¹' {y}) := by
  choose σ hσ using hs
  have hcard : Fintype.card {r // r ∉ range σ} = l - k := by
    classical
    have h := Fintype.card_congr (Equiv.ofInjective σ (LeftInverse.injective hσ))
    have h' := Fintype.card_subtype_compl fun r => r ∈ range σ
    rw [Fintype.card_fin] at h h'
    exact h'.trans (by rw [← h]; omega)
  let e : Fin (l - k) ≃ {r // r ∉ range σ} := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun x r => x (e r), ?_, fun y x hx z hz hxz =>
    eq_of_map_eq hσ (hx.trans hz.symm) fun r hr => ?_⟩
  · have h : Continuous fun (x : stdSimplex ℝ (Fin (l + 1))) r => x (e r).1 :=
      continuous_pi fun r => (continuous_apply _).comp continuous_subtype_val
    exact isPL_of_affine (Q := univ) (h.subtype_mk fun _ => trivial)
      (LinearMap.pi fun r => LinearMap.proj (e r).1).toAffineMap fun _ => rfl
  · simpa using congrFun hxz (e.symm ⟨r, hr⟩)

/-- The fibres of a degeneracy map are polytopes, of dimension `l - k` except where a coordinate
that is a sum of several ones is zero. -/
theorem exists_polytope_fibre {s : Fin (l + 1) → Fin (k + 1)} (hs : Surjective s)
    (b : stdSimplex ℝ (Fin (k + 1))) : ∃ d, ∃ F : Polytope (l + 1) d,
      F.carrier = Subtype.val '' (stdSimplex.map s ⁻¹' {b}) ∧ d ≤ l - k ∧
        (d < l - k ↔ ∃ a, (s ⁻¹' {a}).Nontrivial ∧ b a = 0) := by
  let L := FunOnFinite.linearMap ℝ ℝ s
  have hL (x a) : L x a = ∑ r with s r = a, x r := FunOnFinite.linearMap_apply_apply ℝ ℝ s x a
  have hLs (r : Fin (l + 1)) (t : ℝ) : L (Pi.single r t) = Pi.single (s r) t :=
    FunOnFinite.linearMap_piSingle ℝ ℝ s r t
  have hL' : Surjective L := fun y => by
    choose σ hσ using hs
    refine ⟨∑ a, Pi.single (σ a) (y a), ?_⟩
    simp [hLs, hσ, Finset.univ_sum_single]
  have hk : Module.finrank ℝ L.ker = l - k := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hL', finrank_top] at h
    simp only [Module.finrank_fin_fun] at h
    omega
  let K := stdSimplex ℝ (Fin (l + 1)) ∩ L.toAffineMap ⁻¹' {b.1}
  have hK : K = Subtype.val '' (stdSimplex.map s ⁻¹' {b}) := by
    ext x
    constructor
    · exact fun h => ⟨⟨x, h.1⟩, Subtype.ext h.2, rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨x.2, congrArg Subtype.val h⟩
  have hd : vectorSpan ℝ K ≤ L.ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have : L x = L y := hx.2.trans hy.2.symm
    simp [this]
  have hsum (x : Fin (l + 1) → ℝ) : ∑ r, x r = ∑ a, L x a := by
    simp_rw [hL]
    exact (Finset.sum_fiberwise _ _ _).symm
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ K, ∀ r, x r = 0 → b (s r) = 0 := by
    let c (a : Fin (k + 1)) : ℝ := (Finset.univ.filter fun r => s r = a).card
    have hc (a) : 0 < c a := by
      obtain ⟨r, hr⟩ := hs a
      exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨r, by simp [hr]⟩)
    have hb : L (fun r => b (s r) / c (s r)) = b.1 := funext fun a => by
      rw [hL, Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2], Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel₀ _ (hc a).ne']
      rfl
    refine ⟨_, ⟨⟨fun r => div_nonneg (b.2.1 _) (hc _).le, ?_⟩, hb⟩, fun r hr => ?_⟩
    · exact (hsum _).trans ((Finset.sum_congr rfl fun a _ => congrFun hb a).trans b.2.2)
    · exact (div_eq_zero_iff.1 hr).resolve_right (hc _).ne'
  have hm : Module.finrank ℝ (vectorSpan ℝ K) ≤ l - k := (Submodule.finrank_mono hd).trans_eq hk
  refine ⟨_, ⟨K, (isPolytope_stdSimplex _).inter ((isPolyhedron_singleton b.1).preimage _),
    ⟨x, hx⟩, rfl⟩, hK, hm, fun h => ?_, fun ⟨a, ha, hba⟩ => ?_⟩
  · by_contra! h'
    refine h.ne ((congrArg (fun S : Submodule ℝ _ => Module.finrank ℝ S)
      (hd.antisymm fun v hv => ?_)).trans hk)
    have hvr (r) (hr : x r = 0) : v r = 0 := by
      have h1 := congrFun (LinearMap.mem_ker.1 hv) (s r)
      have h2 : (s ⁻¹' {s r}).Subsingleton := by
        by_contra h3
        exact h' _ (Set.not_subsingleton_iff.1 h3) (hx0 r hr)
      rw [hL, Finset.sum_eq_single r] at h1
      · exact h1
      · exact fun r' hr' hne => (hne (h2 (Finset.mem_filter.1 hr').2 rfl)).elim
      · exact fun h => (h (by simp)).elim
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r, 0 ≤ x r + t * v r := by
      refine Filter.eventually_all.2 fun r => ?_
      rcases (hx.1.1 r).eq_or_lt with h | h
      · simp [← h, hvr r h.symm]
      · have : Continuous fun t : ℝ => x r + t * v r := by fun_prop
        exact nhdsWithin_le_nhds ((this.tendsto' 0 (x r) (by simp)).eventually_const_le h)
    obtain ⟨t, ht, ht0 : 0 < t⟩ := (h1.and self_mem_nhdsWithin).exists
    have h2 : x + t • v ∈ K := by
      have h3 : L (x + t • v) = b.1 := by
        rw [map_add, map_smul, LinearMap.mem_ker.1 hv, smul_zero, add_zero]
        exact hx.2
      exact ⟨⟨ht, by rw [hsum, h3, b.2.2]⟩, h3⟩
    have h3 := vsub_mem_vectorSpan ℝ h2 hx
    rw [vsub_eq_sub, add_sub_cancel_left] at h3
    exact (Submodule.smul_mem_iff _ ht0.ne').1 h3
  · obtain ⟨r, hr, r', hr', hne⟩ := ha
    have h1 : vectorSpan ℝ K ≤ (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) r).ker := by
      have h2 {z} (hz : z ∈ K) : z r = 0 := by
        have h3 := (hL z a).symm.trans ((congrFun hz.2 a).trans hba)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hz.1.1 c).1 h3 r
          (by simpa using hr)
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨z, hz, z', hz', rfl⟩
      simp [h2 hz, h2 hz']
    refine (Submodule.finrank_lt_finrank_of_lt (hd.lt_of_ne fun h2 => ?_)).trans_eq hk
    have h3 : Pi.single r 1 - Pi.single r' 1 ∈ L.ker := by
      rw [LinearMap.mem_ker, map_sub, hLs, hLs, show s r = a from hr, show s r' = a from hr',
        sub_self]
    have h4 := LinearMap.mem_ker.1 (h1 (h2 ▸ h3))
    simp [hne] at h4

/-- **The fibres of a degeneracy map are balls**, of dimension `l - k` except where a coordinate
that is a sum of several ones is zero. -/
theorem exists_ball_fibre {s : Fin (l + 1) → Fin (k + 1)} (hs : Surjective s)
    (b : stdSimplex ℝ (Fin (k + 1))) : ∃ (d : ℕ) (F : Manifold d)
      (f : F → stdSimplex ℝ (Fin (l + 1))), F.IsBall ∧ IsPL f ∧ Injective f ∧
        range f = stdSimplex.map s ⁻¹' {b} ∧ d ≤ l - k ∧
          (d < l - k ↔ ∃ a, (s ⁻¹' {a}).Nontrivial ∧ b a = 0) := by
  obtain ⟨d, F, hF, hd⟩ := exists_polytope_fibre hs b
  have hFs : F.carrier ⊆ stdSimplex ℝ (Fin (l + 1)) := hF ▸ Subtype.coe_image_subset _ _
  refine ⟨d, F.toManifold, inclusion hFs, F.isBall, isPL_inclusion hFs, inclusion_injective hFs,
    (range_inclusion hFs).trans (ext fun x => ?_), hd⟩
  rw [hF]
  exact Subtype.val_injective.mem_set_image

end PLBlob.PLProducts

end
