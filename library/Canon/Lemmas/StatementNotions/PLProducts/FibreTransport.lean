import Canon.Lemmas.StatementNotions.PLManifold.Descent
import Canon.Lemmas.StatementNotions.PLPolytope.Pieces
import Canon.Lemmas.StatementNotions.PLProducts.SimplexFibres
import Canon.Lemmas.StatementNotions.PLTopology.Covers

/-!
# Maps between the fibres of a degeneracy map

Let `π : E → Y` be a map of compact piecewise-linear manifolds that is near each of its fibres an
iterated degeneracy map of simplices.  Then a fibre can be embedded in all nearby ones whose
dimension is at least as large.  So a flow on `Y` that moves the boundary to the interior can be
lifted to `E`, near every fibre and for a short time.

## Main results

* `PLBlob.PLProducts.exists_transport`: the fibres of a degeneracy map `Δˡ → Δᵏ` over nearby points
  can be embedded in each other, as long as no coordinate is shrunk too much.
* `PLBlob.PLProducts.exists_lift`: flows on `Y` can be lifted to `E`.
-/

open Set Function PLTopology Topology
open scoped Manifold

noncomputable section

namespace PLBlob.PLProducts

variable {k l : ℕ}

/-! ### The fibres of a degeneracy map -/

/-- The function `max (ε * t) (t - d)` is superadditive. -/
theorem sum_max_le {ι : Type*} (S : Finset ι) {x : ι → ℝ} (hx : ∀ r, 0 ≤ x r) {ε d : ℝ}
    (hd : 0 ≤ d) (hε : ε ≤ 1) :
    ∑ r ∈ S, max (ε * x r) (x r - d) ≤ max (ε * ∑ r ∈ S, x r) (∑ r ∈ S, x r - d) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hd]
  | insert a S ha ih =>
    have h := hx a
    have h' : 0 ≤ ∑ r ∈ S, x r := Finset.sum_nonneg fun r _ => hx r
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (add_le_add_right ih _).trans ?_
    rcases max_cases (ε * x a) (x a - d) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases max_cases (ε * ∑ r ∈ S, x r) (∑ r ∈ S, x r - d) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2]
    · exact le_max_of_le_left (by linarith)
    all_goals exact le_max_of_le_right (by nlinarith)

/-- The fibres of an iterated degeneracy map over nearby points can be embedded in each other, if no
coordinate is shrunk by more than the factor `ε`. -/
theorem exists_transport {s : Fin (l + 1) → Fin (k + 1)} (hs : Surjective s) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ θ : (Fin (l + 1) → ℝ) × (Fin (k + 1) → ℝ) → Fin (l + 1) → ℝ, IsPLOn θ univ ∧
      ∀ x : stdSimplex ℝ (Fin (l + 1)), θ (x.1, (stdSimplex.map s x).1) = x.1 ∧
        ∀ c : stdSimplex ℝ (Fin (k + 1)), (∀ a, ε * stdSimplex.map s x a ≤ c a) →
          ∃ x' : stdSimplex ℝ (Fin (l + 1)), x'.1 = θ (x.1, c.1) ∧ stdSimplex.map s x' = c ∧
            ∀ z : stdSimplex ℝ (Fin (l + 1)), stdSimplex.map s z = stdSimplex.map s x →
              θ (z.1, c.1) = θ (x.1, c.1) → z = x := by
  classical
  choose σ hσ using hs
  let L := FunOnFinite.linearMap ℝ ℝ s
  let S := FunOnFinite.linearMap ℝ ℝ σ
  have hLS (v) : L (S v) = v := by
    have h := FunOnFinite.linearMap_comp ℝ ℝ σ s
    rw [show s ∘ σ = id from funext hσ, FunOnFinite.linearMap_id] at h
    exact (LinearMap.congr_fun h v).symm
  have hL (x a) : L x a = ∑ r with s r = a, x r := FunOnFinite.linearMap_apply_apply ℝ ℝ s x a
  have hS (v a) : S v (σ a) = v a := by
    refine (FunOnFinite.linearMap_apply_apply ℝ ℝ σ v (σ a)).trans ?_
    simp [(LeftInverse.injective hσ).eq_iff, Finset.filter_eq']
  have hS' (v r) (hr : r ∉ range σ) : S v r = 0 := by
    refine (FunOnFinite.linearMap_apply_apply ℝ ℝ σ v r).trans (Finset.sum_eq_zero fun a ha => ?_)
    exact (hr ⟨a, (Finset.mem_filter.1 ha).2⟩).elim
  -- all coordinates are shrunk, and the last one in every block is corrected
  let g (p : (Fin (l + 1) → ℝ) × (Fin (k + 1) → ℝ)) (r : Fin (l + 1)) : ℝ :=
    max (ε * p.1 r) (p.1 r - max (L p.1 (s r) - p.2 (s r)) 0)
  let θ (p : (Fin (l + 1) → ℝ) × (Fin (k + 1) → ℝ)) : Fin (l + 1) → ℝ := g p + S (p.2 - L (g p))
  have hg : IsPLOn g univ := by
    refine isPLOn_pi fun r => ?_
    let u : (Fin (l + 1) → ℝ) × (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj r).comp (LinearMap.fst ℝ _ _)
    let v : (Fin (l + 1) → ℝ) × (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (s r)).comp (L.comp (LinearMap.fst ℝ _ _) - LinearMap.snd ℝ _ _)
    exact (isPLOn_affine (ε • u).toAffineMap univ).max ((isPLOn_affine u.toAffineMap univ).sub
      ((isPLOn_affine v.toAffineMap univ).max (isPLOn_const 0 univ)))
  have hθ : IsPLOn θ univ := by
    let A : (Fin (l + 1) → ℝ) × ((Fin (l + 1) → ℝ) × (Fin (k + 1) → ℝ)) →ₗ[ℝ] Fin (l + 1) → ℝ :=
      LinearMap.fst ℝ _ _ + S.comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _) -
        L.comp (LinearMap.fst ℝ _ _))
    exact (isPLOn_affine A.toAffineMap univ).comp (hg.prodMk (isPLOn_id univ)) (mapsTo_univ _ _)
  have hLθ (p) : L (θ p) = p.2 := by simp [θ, hLS]
  refine ⟨θ, hθ, fun x => ⟨?_, fun c hc => ⟨⟨θ (x.1, c.1), fun r => ?_, ?_⟩, rfl,
    Subtype.ext (hLθ _), fun z hz h => ?_⟩⟩⟩
  · have h : g (x.1, (stdSimplex.map s x).1) = x.1 := funext fun r => by
      have h0 : L x.1 (s r) - (stdSimplex.map s x).1 (s r) = 0 := sub_self _
      simp only [g, h0, max_self, sub_zero]
      exact max_eq_right (mul_le_of_le_one_left (x.2.1 r) hε1)
    have h0 : (stdSimplex.map s x).1 - L x.1 = 0 := sub_self _
    simp only [θ, h, h0, map_zero, add_zero]
  · by_cases hr : r ∈ range σ
    · obtain ⟨a, rfl⟩ := hr
      have ha : σ a ∈ Finset.univ.filter fun r => s r = a := by simp [hσ]
      have h1 := sum_max_le ((Finset.univ.filter fun r => s r = a).erase (σ a)) x.2.1
        (le_max_right (L x.1 a - c.1 a) 0) hε1
      have h2 := Finset.add_sum_erase _ (g (x.1, c.1)) ha
      have h3 := Finset.add_sum_erase _ x.1 ha
      rw [← hL] at h2 h3
      have h4 : ∑ r ∈ (Finset.univ.filter fun r => s r = a).erase (σ a), g (x.1, c.1) r =
          ∑ r ∈ (Finset.univ.filter fun r => s r = a).erase (σ a),
            max (ε * x.1 r) (x.1 r - max (L x.1 a - c.1 a) 0) := Finset.sum_congr rfl fun r hr => by
        rw [← (Finset.mem_filter.1 (Finset.mem_of_mem_erase hr)).2]
      have h5 : 0 ≤ x.1 (σ a) := x.2.1 _
      have h6 : ε * L x.1 a ≤ c.1 a := hc a
      have h7 := h1.trans (max_le (c := c.1 a) (by nlinarith)
        (by linarith [le_max_left (L x.1 a - c.1 a) 0]))
      simp only [θ, Pi.add_apply, hS, Pi.sub_apply]
      linarith
    · simp only [θ, Pi.add_apply, hS' _ _ hr, add_zero]
      exact le_max_of_le_left (mul_nonneg hε.le (x.2.1 r))
  · rw [← c.2.2, ← Finset.sum_fiberwise _ s]
    exact Finset.sum_congr rfl fun a _ => (hL _ a).symm.trans (congrFun (hLθ _) a)
  · refine eq_of_map_eq hσ hz fun r hr => ?_
    have h1 := congrFun h r
    simp only [θ, Pi.add_apply, hS' _ _ hr, add_zero, g] at h1
    have h2 : L z.1 = L x.1 := congrArg Subtype.val hz
    rw [h2] at h1
    have h3 : StrictMono fun t => max (ε * t) (t - max (L x.1 (s r) - c.1 (s r)) 0) :=
      fun t t' ht => max_lt_max (mul_lt_mul_of_pos_left ht hε) (sub_lt_sub_right ht _)
    exact h3.injective h1

/-! ### Charts -/

/-- Every neighbourhood of a point of a simplex contains one that is a polytope. -/
theorem exists_polytope_nhds (b : stdSimplex ℝ (Fin (k + 1)))
    {O : Set (stdSimplex ℝ (Fin (k + 1)))} (hO : O ∈ 𝓝 b) :
    ∃ K ⊆ stdSimplex ℝ (Fin (k + 1)), IsPolytope K ∧ Subtype.val ⁻¹' K ∈ 𝓝 b ∧
      Subtype.val ⁻¹' K ⊆ O := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hO
  have h : IsPolyhedron (Metric.closedBall b.1 r) := by
    let p (a : Fin (k + 1)) : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj a
    convert isPolyhedron_biInter Finset.univ fun a _ =>
      (isPolyhedron_halfSpace (.const ℝ _ (b.1 a + r) - p a)).inter
        (isPolyhedron_halfSpace (p a - .const ℝ _ (b.1 a - r))) using 1
    ext x
    simp [p, closedBall_pi _ hr.le, Real.closedBall_eq_Icc, Pi.le_def, forall_and, and_comm]
  exact ⟨_, inter_subset_left, (isPolytope_stdSimplex k).inter h,
    Filter.mem_of_superset (Metric.closedBall_mem_nhds b hr) fun c hc => ⟨c.2, hc⟩,
    fun c hc => hrO hc.2⟩

/-- There are piecewise-linear functions with small support. -/
theorem exists_bump {Y : Manifold k} (y : Y) {N : Set Y} (hN : N ∈ 𝓝 y) {t : ℝ} (ht : 0 < t) :
    ∃ T : Y → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) T ∧ 0 < T y ∧ ∀ z, 0 ≤ T z ∧ T z ≤ t ∧ (T z ≠ 0 → z ∈ N) := by
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN
  let D (z : Fin Y.ambientDim → ℝ) : ℝ := ∑ a, |z a - y.1 a|
  have hD : IsPLOn D univ := by
    let A : (Fin Y.ambientDim → ℝ) →ₗ[ℝ] ℝ := ∑ a, LinearMap.proj a
    have h : IsPLOn (fun (z : Fin Y.ambientDim → ℝ) a => |z a - y.1 a|) univ := by
      refine isPLOn_pi fun a => ?_
      have h := (isPLOn_apply a univ).sub (isPLOn_const (y.1 a) univ)
      have h' := (isPLOn_const (y.1 a) univ).sub (isPLOn_apply a univ)
      exact (h.max h').congr fun z _ => by simp [abs_eq_max_neg]
    exact ((isPLOn_affine A.toAffineMap univ).comp h (mapsTo_univ _ _)).congr fun z _ => by
      simp [D, A]
  have hD0 (z) : 0 ≤ D z := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine ⟨fun z => max 0 (min t δ - D z), ?_, ?_, fun z => ⟨le_max_left _ _, ?_, fun h => ?_⟩⟩
  · exact (isPL_iff_isPLOn (Q := univ) (f := fun z : Y => ⟨_, trivial⟩)
      (f' := fun z => max 0 (min t δ - D z)) fun _ => rfl).2 fun _ _ => ⟨_, self_mem_nhdsWithin,
        ((isPLOn_const 0 univ).max ((isPLOn_const _ univ).sub hD)).mono (subset_univ _)⟩
  · simp [D, ht, hδ]
  · exact max_le ht.le (by linarith [min_le_left t δ, hD0 z])
  · have h1 : D z < δ := by
      by_contra! h'
      exact h (max_eq_left (by linarith [min_le_right t δ]))
    refine hδN (((dist_pi_le_iff (hD0 z)).2 fun a => ?_).trans_lt h1)
    exact Finset.single_le_sum (f := fun a => |z.1 a - y.1 a|) (fun a _ => abs_nonneg _)
      (Finset.mem_univ a)

/-- A map is piecewise linear if it is so on an embedded manifold, and elsewhere agrees with a
piecewise-linear map. -/
theorem isPL_of_comp_of_eqOn {d : ℕ} {M : Manifold d} {E : Manifold l} {q : M → E} (hq : IsPL q)
    (hqi : Injective q) {A : Set E} (hA : IsClosed A) (hqA : ∀ x, x ∉ A → x ∈ range q) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Q : Set W} {h f : E → Q} (hf : IsPL f)
    (hfA : EqOn h f A) (hh : IsPL (h ∘ q)) : IsPL h := by
  obtain ⟨H, hH⟩ := exists_extension h
  obtain ⟨F, hF⟩ := exists_extension f
  obtain ⟨e, he⟩ := exists_plHomeo_range hq hqi
  obtain ⟨G, hG⟩ := exists_extension (h ∘ q ∘ e.symm)
  have hc := (isCompact_range hq.continuous).image continuous_subtype_val
  have : CompactSpace E := isCompact_iff_compactSpace.1 E.isCompact
  refine (isPL_iff_isPLOn hH).2 fun z _ => ⟨_, self_mem_nhdsWithin, (IsPLOn.union hc.isClosed
    (hA.isCompact.image continuous_subtype_val).isClosed ((isPLOn_of_isCompact hc
      ((isPL_iff_isPLOn hG).1 (hh.comp e.symm.isPL))).congr ?_) (((isPLOn_of_isCompact E.isCompact
        ((isPL_iff_isPLOn hF).1 hf)).mono (Subtype.coe_image_subset _ _)).congr ?_)).mono
          fun x hx => ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [hH, ← he x, hG, comp_apply, comp_apply, e.symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩
    rw [hH, hF, hfA hx]
  · exact (em (⟨x, hx⟩ ∈ A)).elim (fun h => .inr ⟨_, h, rfl⟩) fun h => .inl ⟨_, hqA _ h, rfl⟩

/-! ### Lifting flows -/

variable {Y : Manifold k} {E : Manifold l} {π : E → Y} {s : Fin (l + 1) → Fin (k + 1)}
  {b : stdSimplex ℝ (Fin (k + 1))} {i : stdSimplex ℝ (Fin (k + 1)) → Y}
  {j : stdSimplex ℝ (Fin (l + 1)) → E} {B : Set (stdSimplex ℝ (Fin (k + 1)))}

/-- A part of a simplex that is embedded in a manifold as a neighbourhood of a point contains
neighbourhoods. -/
theorem image_mem_nhds_of_injOn (hi : Continuous i) (hB : B ∈ 𝓝 b) (hBc : IsClosed B)
    (hiB : InjOn i B) (hBb : i '' B ∈ 𝓝 (i b)) {K : Set (stdSimplex ℝ (Fin (k + 1)))}
    (hK : K ∈ 𝓝 b) : i '' K ∈ 𝓝 (i b) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBc.isCompact
  have hf := ((hi.comp continuous_subtype_val).isClosedEmbedding
    (injOn_iff_injective.1 hiB)).isEmbedding.map_nhds_of_mem ⟨b, mem_of_mem_nhds hB⟩
      (by rwa [range_comp, Subtype.range_coe])
  refine Filter.mem_of_superset (hf ▸ Filter.image_mem_map
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hK)) ?_
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨c, hc, rfl⟩

/-- The part of the total space over a polytope in a chart, as an embedded manifold. -/
theorem exists_part (hs : Surjective s) (hiB : InjOn i B)
    (hij : ∀ c ∈ B, BijOn j (stdSimplex.map s ⁻¹' {c}) (π ⁻¹' {i c})) {K : Set (Fin (k + 1) → ℝ)}
    (hK : IsPolytope K) (hbK : b.1 ∈ K) (hKB : Subtype.val ⁻¹' K ⊆ B) :
    ∃ (d : ℕ) (M : Manifold d) (m : M → stdSimplex ℝ (Fin (l + 1))), IsPL m ∧
      (∀ x, (stdSimplex.map s (m x)).1 ∈ K) ∧ Injective (j ∘ m) ∧
        ∀ e, π e ∈ i '' (Subtype.val ⁻¹' K) → e ∈ range (j ∘ m) := by
  obtain ⟨x, hx⟩ : ∃ x, stdSimplex.map s x = b :=
    let ⟨_, F, hF, _⟩ := exists_polytope_fibre hs b
    F.nonempty.elim fun _ hx => let ⟨x, hx, _⟩ := hF.subset hx; ⟨x, hx⟩
  let M : Polytope (l + 1) _ := ⟨stdSimplex ℝ (Fin (l + 1)) ∩
    (FunOnFinite.linearMap ℝ ℝ s).toAffineMap ⁻¹' K, (isPolytope_stdSimplex l).inter
      (hK.isPolyhedron.preimage _), ⟨x.1, x.2, (congrArg (·.1 ∈ K) hx).mpr hbK⟩, rfl⟩
  have hMB (x : M.toManifold) : stdSimplex.map s ⟨x.1, x.2.1⟩ ∈ B := hKB x.2.2
  refine ⟨_, M.toManifold, inclusion inter_subset_left, isPL_inclusion _, fun x => x.2.2,
    fun x z h => ?_, ?_⟩
  · have h1 := hiB (hMB x) (hMB z) (((hij _ (hMB x)).mapsTo rfl).symm.trans
      ((congrArg π h).trans ((hij _ (hMB z)).mapsTo rfl)))
    exact inclusion_injective _ ((hij _ (hMB x)).injOn rfl h1.symm h)
  · rintro e ⟨c, hc, hce⟩
    obtain ⟨x, hx, rfl⟩ := (hij c (hKB hc)).surjOn hce.symm
    exact ⟨⟨x.1, x.2, show (stdSimplex.map s x).1 ∈ K from (show _ = c from hx) ▸ hc⟩, rfl⟩

/-- A map that is near every fibre an iterated degeneracy map is piecewise linear. -/
theorem isPL_proj (hπ : ∀ y, ∃ (s : Fin (l + 1) → Fin (k + 1)) (b : stdSimplex ℝ (Fin (k + 1))),
    Surjective s ∧ ∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y) (j : stdSimplex ℝ (Fin (l + 1)) → E),
      IsPL i ∧ IsPL j ∧ i b = y ∧ ∃ B ∈ 𝓝 b, IsClosed B ∧ InjOn i B ∧ i '' B ∈ 𝓝 y ∧
        ∀ c ∈ B, BijOn j (stdSimplex.map s ⁻¹' {c}) (π ⁻¹' {i c})) : IsPL π := by
  have key (y : Y) : ∃ U ∈ 𝓝 y, ∃ (d : ℕ) (M : Manifold d) (q : M → E), IsPL q ∧ Injective q ∧
      π ⁻¹' U ⊆ range q ∧ IsPL (π ∘ q) := by
    obtain ⟨s, b, hs, i, j, hi, hj, rfl, B, hB, hBc, hiB, hBb, hij⟩ := hπ y
    obtain ⟨K, -, hK, hKb, hKB⟩ := exists_polytope_nhds b hB
    obtain ⟨d, M, m, hm, hmK, hq, hqr⟩ :=
      exists_part hs hiB hij hK (mem_of_mem_nhds (s := Subtype.val ⁻¹' K) hKb) hKB
    refine ⟨_, image_mem_nhds_of_injOn hi.continuous hB hBc hiB hBb hKb, d, M, j ∘ m, hj.comp hm,
      hq, hqr, ?_⟩
    exact (funext fun x => (hij _ (hKB (hmK x))).mapsTo rfl : π ∘ j ∘ m = i ∘ _) ▸
      hi.comp ((isPL_map s).comp hm)
  have : CompactSpace Y := isCompact_iff_compactSpace.1 Y.isCompact
  choose U hU d M q hq hqi hr hπq using key
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U fun y _ => hU y
  refine isPL_of_cover (ι := t) (fun y => hq y) (fun y => hqi y) (fun x => ?_) fun y => hπq y
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ (π x)))
  exact ⟨⟨y, hy⟩, hr y hx⟩

/-- In a chart, a flow that moves the boundary to the interior shrinks no coordinate too much for
some time. -/
theorem exists_flow_chart {F : (Y.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) → Y} (hF : IsPL F)
    (hF0 : ∀ p, p.1.2 = 0 → (F p).1 = p.1.1) (hF1 : ∀ p, F p ∈ Y.rim → p.1.2 = 0) (hi : IsPL i)
    (hB : B ∈ 𝓝 b) (hBc : IsClosed B) (hiB : InjOn i B) (hBb : i '' B ∈ 𝓝 (i b)) :
    ∃ K ⊆ stdSimplex ℝ (Fin (k + 1)), IsPolytope K ∧ Subtype.val ⁻¹' K ∈ 𝓝 b ∧
      Subtype.val ⁻¹' K ⊆ B ∧ ∃ t ∈ Ioc (0 : ℝ) 1, ∃ ε ∈ Ioc (0 : ℝ) 1,
      ∃ G : (K ×ˢ Icc (0 : ℝ) t : Set _) → stdSimplex ℝ (Fin (k + 1)), IsPL G ∧
        (∀ p, G p ∈ B) ∧ ∀ (c : stdSimplex ℝ (Fin (k + 1))) (hc : c.1 ∈ K) (u : ℝ)
          (hu : u ∈ Icc 0 t) (hu' : u ∈ Icc (0 : ℝ) 1), i (G ⟨(c.1, u), hc, hu⟩) =
            F ⟨((i c).1, u), (i c).2, hu'⟩ ∧ ∀ a, ε * c a ≤ G ⟨(c.1, u), hc, hu⟩ a := by
  have hO : interior B ∩ i ⁻¹' interior (i '' B) ∈ 𝓝 b :=
    Filter.inter_mem (interior_mem_nhds.2 hB)
      (hi.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hBb))
  obtain ⟨K₀, hK₀Δ, hK₀, hK₀b, hK₀O⟩ := exists_polytope_nhds b hO
  -- the chart
  let i₀ : K₀ → Y := i ∘ inclusion hK₀Δ
  have hi₀ : IsPL i₀ := hi.comp (isPL_inclusion hK₀Δ)
  have hK₀B (c : K₀) : inclusion hK₀Δ c ∈ B := interior_subset (hK₀O c.2).1
  have hi₀' : Injective i₀ := fun c c' h =>
    inclusion_injective hK₀Δ (hiB (hK₀B c) (hK₀B c') h)
  have hbK₀ : b.1 ∈ K₀ := mem_of_mem_nhds (s := Subtype.val ⁻¹' K₀) hK₀b
  obtain ⟨e, he⟩ := exists_plHomeo_range (X := Polytope.toManifold (n := k + 1)
    { carrier := K₀, isPolytope := hK₀, nonempty := ⟨_, hbK₀⟩, finrank_eq := rfl }) hi₀ hi₀'
  -- a smaller neighbourhood
  let Φ (p : stdSimplex ℝ (Fin (k + 1)) × Icc (0 : ℝ) 1) : Y :=
    F ⟨((i p.1).1, p.2.1), (i p.1).2, p.2.2⟩
  have hΦ : Continuous Φ := by
    have := hi.continuous
    have := hF.continuous
    fun_prop
  have hΦ0 (c) : Φ (c, 0) = i c := Subtype.ext (hF0 _ rfl)
  have hN : Φ ⁻¹' (i '' (Subtype.val ⁻¹' K₀)) ∈ 𝓝 (b, (0 : Icc (0 : ℝ) 1)) := by
    refine hΦ.continuousAt.preimage_mem_nhds ?_
    rw [hΦ0]
    exact image_mem_nhds_of_injOn hi.continuous hB hBc hiB hBb hK₀b
  obtain ⟨O, hO, S, hS, hOS⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨K, hKΔ, hK, hKb, hKO⟩ := exists_polytope_nhds b (Filter.inter_mem hO hK₀b)
  obtain ⟨t, ht, htS⟩ : ∃ t ∈ Ioc (0 : ℝ) 1, ∀ u : Icc (0 : ℝ) 1, u.1 ≤ t → u ∈ S := by
    obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS
    refine ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩, fun u hu => hδS ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |u.1 - 0| < δ
    rw [sub_zero, abs_of_nonneg u.2.1]
    linarith [hu.trans (min_le_left _ _)]
  have hΔ1 {u : ℝ} (hu : u ∈ Icc 0 t) : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans ht.2⟩
  let R (p : (K ×ˢ Icc (0 : ℝ) t : Set _)) : Y :=
    F ⟨((i ⟨p.1.1, hKΔ p.2.1⟩).1, p.1.2), (i ⟨p.1.1, hKΔ p.2.1⟩).2, hΔ1 p.2.2⟩
  have hR : IsPL R := hF.comp ((hi.comp ((isPL_inclusion hKΔ).comp isPL_prod_fst)).prodMk
    ((isPL_inclusion fun _ => hΔ1).comp isPL_prod_snd))
  have hRN (p) : (R p).1 ∈ Subtype.val '' range i₀ := by
    obtain ⟨c, hc, h⟩ : R p ∈ i '' (Subtype.val ⁻¹' K₀) :=
      hOS (mk_mem_prod (hKO (a := ⟨p.1.1, hKΔ p.2.1⟩) p.2.1).1 (htS ⟨p.1.2, hΔ1 p.2.2⟩ p.2.2.2))
    exact ⟨_, ⟨⟨c.1, hc⟩, rfl⟩, congrArg Subtype.val h⟩
  let G (p : (K ×ˢ Icc (0 : ℝ) t : Set _)) : stdSimplex ℝ (Fin (k + 1)) :=
    inclusion hK₀Δ (e.symm ⟨R p, hRN p⟩)
  have hG : IsPL G := (isPL_inclusion hK₀Δ).comp (e.symm.isPL.comp hR)
  have hGi (p) : i (G p) = R p :=
    Subtype.ext ((he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _)))
  have hGB (p) : G p ∈ interior B ∩ i ⁻¹' interior (i '' B) := hK₀O (e.symm _).2
  -- no coordinate is shrunk too much
  let p₁ : (Fin (k + 1) → ℝ) × ℝ →ᵃ[ℝ] Fin (k + 1) → ℝ := AffineMap.fst
  let p₂ : (Fin (k + 1) → ℝ) × ℝ →ᵃ[ℝ] ℝ := AffineMap.snd
  have hP : IsPolytope (K ×ˢ Icc (0 : ℝ) t) := by
    have h : IsPolytope (Icc (0 : ℝ) t) :=
      ⟨{0, t}, by simp [convexHull_pair, segment_eq_Icc ht.1.le]⟩
    exact isPolytope_iff.2 ⟨(hK.isPolyhedron.preimage p₁).inter (h.isPolyhedron.preimage p₂),
      hK.isCompact.prod isCompact_Icc⟩
  obtain ⟨G', hG'⟩ := exists_extension G
  have hG'P := isPLOn_of_isCompact hP.isCompact ((isPL_iff_isPLOn hG').1 hG)
  have hG0 (p) (h : p.1.2 = 0) : (G p).1 = p.1.1 := by
    refine congrArg Subtype.val (hiB (interior_subset (hGB p).1)
      (interior_subset (hK₀O (a := ⟨p.1.1, hKΔ p.2.1⟩) (hKO (a := ⟨p.1.1, hKΔ p.2.1⟩) p.2.1).2).1)
        ((hGi p).trans (Subtype.ext (hF0 _ h))))
  have hC (a : Fin (k + 1)) : ∃ C : ℝ, ∀ p ∈ K ×ˢ Icc (0 : ℝ) t, p.1 a ≤ C * G' p a := by
    refine hP.exists_forall_le_mul ((isPLOn_apply a univ).comp hG'P (mapsTo_univ _ _))
      ((isPLOn_apply a univ).comp (isPLOn_affine p₁ _) (mapsTo_univ _ _))
      (fun p hp => ?_) fun p hp h => ?_
    · exact ((G ⟨p, hp⟩).2.1 a).trans_eq (congrFun (hG' ⟨p, hp⟩) a).symm
    · have h0 : (G ⟨p, hp⟩).1 a = 0 := (congrFun (hG' ⟨p, hp⟩) a).symm.trans h
      have h1 : i (G ⟨p, hp⟩) ∈ Y.rim := (mem_rim_iff_of_injOn (L := simplex k) hi
        (mem_interior_iff_mem_nhds.1 (hGB _).1) hBc hiB
        (mem_interior_iff_mem_nhds.1 (hGB _).2)).2 (mem_rim_simplex_iff.2 ⟨a, h0⟩)
      rw [hGi] at h1
      exact ((congrFun (hG0 ⟨p, hp⟩ (hF1 _ h1)) a).symm.trans h0).le
  choose C hC using hC
  obtain ⟨D, hD⟩ := (finite_range C).bddAbove
  have hD1 : 0 < max D 1 := one_pos.trans_le (le_max_right D 1)
  refine ⟨K, hKΔ, hK, hKb, fun c hc => interior_subset (hK₀O (hKO hc).2).1, t, ht, (max D 1)⁻¹,
    ⟨inv_pos.2 hD1, inv_le_one_of_one_le₀ (le_max_right D 1)⟩, G, hG,
      fun p => interior_subset (hGB p).1, fun c hc u hu hu' => ⟨hGi _, fun a => ?_⟩⟩
  have h1 := hC a (c.1, u) ⟨hc, hu⟩
  have h2 : G' (c.1, u) a = (G ⟨(c.1, u), hc, hu⟩).1 a := congrFun (hG' ⟨(c.1, u), hc, hu⟩) a
  have h3 : 0 ≤ (G ⟨(c.1, u), hc, hu⟩).1 a := (G _).2.1 a
  rw [h2] at h1
  refine (inv_mul_le_iff₀ hD1).2 (h1.trans (mul_le_mul_of_nonneg_right ?_ h3))
  exact (hD ⟨a, rfl⟩).trans (le_max_left D 1)

/-- **Flows can be lifted**: if a flow moves the boundary to the interior, then near a point, for a
short time, it is covered by a map that embeds the fibres in each other. -/
theorem exists_lift (hπ : Continuous π) {F : (Y.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) → Y}
    (hF : IsPL F) (hF0 : ∀ p, p.1.2 = 0 → (F p).1 = p.1.1) (hF1 : ∀ p, F p ∈ Y.rim → p.1.2 = 0)
    (hs : Surjective s) (hi : IsPL i) (hj : IsPL j) (hB : B ∈ 𝓝 b) (hBc : IsClosed B)
    (hiB : InjOn i B) (hBb : i '' B ∈ 𝓝 (i b))
    (hij : ∀ c ∈ B, BijOn j (stdSimplex.map s ⁻¹' {c}) (π ⁻¹' {i c})) :
    ∃ T : Y → Icc (0 : ℝ) 1, Continuous T ∧ (T (i b)).1 ≠ 0 ∧ ∃ J : E → E, IsPL J ∧
      (∀ x, π (J x) = F ⟨((π x).1, (T (π x)).1), (π x).2, (T (π x)).2⟩) ∧
        ∀ y, InjOn J (π ⁻¹' {y}) := by
  classical
  obtain ⟨K, -, hK, hKb, hKB, t, ht, ε, hε, G, hG, hGB, hGi⟩ :=
    exists_flow_chart hF hF0 hF1 hi hB hBc hiB hBb
  obtain ⟨θ, hθ, hθ'⟩ := exists_transport hs hε.1 hε.2
  obtain ⟨T, hT, hTb, hT'⟩ := exists_bump (i b)
    (image_mem_nhds_of_injOn hi.continuous hB hBc hiB hBb hKb) ht.1
  have hT1 (y) : T y ∈ Icc (0 : ℝ) 1 := ⟨(hT' y).1, (hT' y).2.1.trans ht.2⟩
  have hTt (y) : T y ∈ Icc (0 : ℝ) t := ⟨(hT' y).1, (hT' y).2.1⟩
  refine ⟨fun y => ⟨T y, hT1 y⟩, hT.1.subtype_mk _, hTb.ne', ?_⟩
  -- the part of `E` over `K`
  obtain ⟨_, M, m, hm, hdK, hqi, hqr⟩ :=
    exists_part hs hiB hij hK (mem_of_mem_nhds (s := Subtype.val ⁻¹' K) hKb) hKB
  let d (x : M) : stdSimplex ℝ (Fin (k + 1)) := stdSimplex.map s (m x)
  have hd : IsPL d := (isPL_map s).comp hm
  let g (x : M) : (K ×ˢ Icc (0 : ℝ) t : Set _) := ⟨((d x).1, T (i (d x))), hdK x, hTt _⟩
  have hg : IsPL g := by
    have h1 : IsPL fun x => (⟨(d x).1, hdK x⟩ : K) := (isPL_iff_val fun _ => rfl).1 hd
    have h2 : IsPL fun y : Y => (⟨T y, hTt y⟩ : Icc 0 t) := hT
    exact h1.prodMk (h2.comp (hi.comp hd))
  have hGd (x) := hGi (d x) (hdK x) _ (hTt (i (d x))) (hT1 _)
  choose Θ hΘ hΘs hΘi using fun x : M => (hθ' (m x)).2 (G (g x)) (hGd x).2
  have hΘP : IsPL Θ := by
    have h : IsPL fun p : (stdSimplex ℝ (Fin (l + 1)) ×ˢ stdSimplex ℝ (Fin (k + 1)) : Set _) =>
        (⟨θ p.1, trivial⟩ : (univ : Set (Fin (l + 1) → ℝ))) :=
      (isPL_iff_isPLOn (f' := θ) fun _ => rfl).2 fun _ _ =>
        ⟨_, self_mem_nhdsWithin, hθ.mono (subset_univ _)⟩
    exact (isPL_iff_val hΘ).2 (h.comp (hm.prodMk (hG.comp hg)))
  let q : M → E := j ∘ m
  have hqπ (x) : π (q x) = i (d x) := (hij _ (hKB (hdK x))).mapsTo rfl
  have hTq {e : E} (he : T (π e) ≠ 0) : e ∈ range q := hqr e ((hT' (π e)).2.2 he)
  let J (e : E) : E := if h : e ∈ range q then j (Θ h.choose) else e
  have hJq (x) : J (q x) = j (Θ x) := by
    have h : q x ∈ range q := ⟨x, rfl⟩
    exact (dif_pos h).trans (congrArg (j ∘ Θ) (hqi h.choose_spec))
  have hJ0 {e : E} (he : T (π e) = 0) : J e = e := by
    by_cases h : e ∈ range q
    · obtain ⟨x, rfl⟩ := h
      rw [hqπ] at he
      have h1 : G (g x) = d x :=
        hiB (hGB _) (hKB (hdK x)) ((hGd x).1.trans (Subtype.ext (hF0 _ he)))
      refine (hJq x).trans (congrArg j (Subtype.ext ((hΘ x).trans ?_)))
      rw [h1]
      exact (hθ' (m x)).1
    · exact dif_neg h
  refine ⟨J, ?_, fun e => ?_, fun y e he e' he' h => ?_⟩
  · refine isPL_of_comp_of_eqOn (hj.comp hm) hqi (A := {e | T (π e) = 0})
      (isClosed_eq (hT.1.comp hπ) continuous_const) (fun e => hTq) isPL_id (fun e he => hJ0 he) ?_
    exact (funext hJq : J ∘ q = j ∘ Θ) ▸ hj.comp hΘP
  · by_cases he : T (π e) = 0
    · exact (congrArg π (hJ0 he)).trans
        (Subtype.ext (hF0 ⟨((π e).1, T (π e)), (π e).2, hT1 _⟩ he).symm)
    · obtain ⟨x, rfl⟩ := hTq he
      rw [hJq, (hij _ (hGB _)).mapsTo (hΘs x), (hGd x).1]
      simp only [hqπ]
  · by_cases hy : T y = 0
    · rwa [hJ0 (by rwa [he]), hJ0 (by rwa [he'])] at h
    · obtain ⟨x, rfl⟩ := hTq (by rwa [he])
      obtain ⟨x', rfl⟩ := hTq (by rwa [he'])
      have h1 : d x' = d x := hiB (hKB (hdK x')) (hKB (hdK x))
        ((hqπ x').symm.trans (he'.trans (he.symm.trans (hqπ x))))
      have h2 : G (g x') = G (g x) := by simp only [g, h1]
      rw [hJq, hJq] at h
      have h3 := (hij _ (hGB _)).injOn (hΘs x) ((hΘs x').trans h2) h
      refine congrArg j (hΘi x (m x') h1 ?_).symm
      rw [← hΘ, h3, hΘ, h2]

end PLBlob.PLProducts

end
