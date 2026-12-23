import Canon.Lemmas.StatementNotions.PLManifold.Descent
import Canon.Lemmas.StatementNotions.PLProducts.SimplexFibres

/-!
# Products with cubes and degeneracy maps

The degeneracy map of simplices that collapses the first `m + 1` vertices has cubes as fibres over
the points whose first coordinate is positive, and this identification is piecewise linear.  So the
projection of a product with a cube looks like a degeneracy map near every fibre.

## Main definitions

* `PLBlob.PLProducts.collapse k m`: the map of vertices.

## Main results

* `PLBlob.PLProducts.exists_bijOn_cube`: the fibres are cubes.
* `PLBlob.PLProducts.exists_isDegeneracy_prod`: products with a cube look like degeneracy maps.
* `PLBlob.PLProducts.exists_isDegeneracy_of_chart`: so do locally trivial maps with cubes as fibres.
-/

open Set Function Topology
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace PLBlob.PLProducts

variable {k m : ℕ}

/-- Every point of a manifold has a neighbourhood that is a simplex, in which the first coordinate
of the point is positive. -/
theorem exists_simplex_chart (Y : Manifold k) (y : Y) :
    ∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y) (b : stdSimplex ℝ (Fin (k + 1))),
      IsPL i ∧ Injective i ∧ i b = y ∧ range i ∈ 𝓝 y ∧ 0 < b 0 := by
  obtain ⟨B, hB, hBy, ⟨e⟩⟩ := Y.isLocallyCube _ y.2
  obtain ⟨g⟩ := (isPolytope_stdSimplex k).nonempty_plHomeo_cube ⟨_, single_mem_stdSimplex ℝ 0⟩
    (finrank_vectorSpan_stdSimplex k)
  let b := g.symm (e ⟨y, mem_of_mem_nhdsWithin y.2 hBy⟩)
  obtain ⟨l, hl⟩ : ∃ l, 0 < b l := by
    by_contra! h
    have := Finset.sum_nonpos fun l (_ : l ∈ Finset.univ) => h l
    rw [stdSimplex.sum_eq_one] at this
    exact this.not_gt one_pos
  let τ : stdSimplex ℝ (Fin (k + 1)) → stdSimplex ℝ (Fin (k + 1)) :=
    stdSimplex.map (Equiv.swap 0 l)
  have hτ (x) : τ (τ x) = x := by
    refine (stdSimplex.map_comp_apply _ _ x).trans (Eq.trans ?_ (stdSimplex.map_id_apply x))
    exact congrArg (stdSimplex.map · x) (funext fun a => Equiv.swap_apply_self _ _ a)
  refine ⟨inclusion hB ∘ e.symm ∘ g ∘ τ, τ b,
    (isPL_inclusion hB).comp (e.symm.isPL.comp (g.isPL.comp (isPL_map _))), ?_, ?_, ?_, ?_⟩
  · exact (inclusion_injective hB).comp ((EquivLike.injective e.symm).comp
      ((EquivLike.injective g).comp (LeftInverse.injective hτ)))
  · simp [hτ, b]
  · rw [range_comp, (((EquivLike.surjective e.symm).comp ((EquivLike.surjective g).comp
      (RightInverse.surjective hτ))).range_eq), image_univ, range_inclusion]
    exact preimage_coe_mem_nhds_subtype.2 hBy
  · refine hl.trans_eq (Eq.trans ?_
      (FunOnFinite.linearMap_apply_apply ℝ ℝ (Equiv.swap 0 l) b.1 0).symm)
    have : (Finset.univ.filter fun a => Equiv.swap 0 l a = 0) = {l} := by
      ext a
      rw [Finset.mem_filter, Finset.mem_singleton, ← Equiv.eq_symm_apply]
      simp
    rw [this, Finset.sum_singleton]
    rfl

/-! ### Chains of numbers -/

/-- The chains of `m` numbers between `0` and `1`. -/
def chains (m : ℕ) : Set (Fin m → ℝ) := {t | Monotone t ∧ ∀ r, t r ∈ Icc 0 1}

theorem isPolytope_chains (m : ℕ) : IsPolytope (chains m) := by
  let p (r : Fin m) : (Fin m → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj r
  have h := isPolyhedron_biInter (Finset.univ.filter fun q : Fin m × Fin m => q.1 ≤ q.2)
    fun q _ => isPolyhedron_halfSpace (p q.2 - p q.1)
  convert (isPolytope_cube m).inter h using 1
  ext t
  simp [chains, Monotone, Pi.le_def, p, and_comm, forall_and]

theorem finrank_vectorSpan_chains (m : ℕ) : Module.finrank ℝ (vectorSpan ℝ (chains m)) = m := by
  have h : (interior (chains m)).Nonempty := by
    have ho : IsOpen {t : Fin m → ℝ | (∀ r r', r < r' → t r < t r') ∧ ∀ r, 0 < t r ∧ t r < 1} := by
      simp only [ofPred_and, ofPred_forall]
      refine .inter (isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun r' =>
        isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply r) (continuous_apply r'))
        (isOpen_iInter_of_finite fun r => .inter (isOpen_lt continuous_const (continuous_apply r))
          (isOpen_lt (continuous_apply r) continuous_const))
    refine ⟨fun r => (r + 1) / (m + 1), interior_maximal (fun t ht => ?_) ho
      ⟨fun r r' h => ?_, fun r => ⟨by positivity, ?_⟩⟩⟩
    · exact ⟨StrictMono.monotone fun r r' => ht.1 r r', fun r => ⟨(ht.2 r).1.le, (ht.2 r).2.le⟩⟩
    · have : (r : ℝ) < r' := by exact_mod_cast h
      dsimp only
      gcongr
    · rw [div_lt_one (by positivity)]
      gcongr
      exact_mod_cast r.2
  rw [← direction_affineSpan,
    ((isPolytope_chains m).convex.interior_nonempty_iff_affineSpan_eq_top.1 h),
    AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

/-! ### Partial sums -/

section PartialSum

variable {N : ℕ}

/-- The sum of the coordinates up to the `r`-th one. -/
def partialSum (x : Fin N → ℝ) (r : ℕ) : ℝ := ∑ a with a.val ≤ r, x a

theorem partialSum_zero (x : Fin (N + 1) → ℝ) : partialSum x 0 = x 0 := by
  rw [partialSum, Finset.sum_eq_single 0]
  · exact fun a ha h => (h (Fin.ext (Nat.le_zero.1 (Finset.mem_filter.1 ha).2))).elim
  · exact fun h => (h (by simp)).elim

theorem partialSum_succ (x : Fin N → ℝ) {r : ℕ} (hr : r + 1 < N) :
    partialSum x (r + 1) = partialSum x r + x ⟨r + 1, hr⟩ := by
  have : (Finset.univ.filter fun a : Fin N => a.val ≤ r + 1) =
      insert ⟨r + 1, hr⟩ (Finset.univ.filter fun a : Fin N => a.val ≤ r) := by
    ext a
    simp [Fin.ext_iff, Nat.le_succ_iff, or_comm]
  rw [partialSum, this, Finset.sum_insert (by simp), add_comm]
  rfl

theorem monotone_partialSum {x : Fin N → ℝ} (hx : 0 ≤ x) : Monotone (partialSum x) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ h' => h'.trans h) fun a _ _ => hx a

theorem isPiecewiseAffine_partialSum (r : ℕ) :
    IsPiecewiseAffine fun x : Fin N → ℝ => partialSum x r := by
  let a : (Fin N → ℝ) →ₗ[ℝ] ℝ := ∑ a with a.val ≤ r, LinearMap.proj a
  convert IsPiecewiseAffine.of_affine a.toAffineMap a.toAffineMap.continuous_of_finiteDimensional
  simp [partialSum, a]

end PartialSum

/-! ### Collapsing the first vertices -/

/-- The monotone map that takes the first `m + 1` vertices to the first one. -/
def collapse (k m : ℕ) : Fin (k + m + 1) →o Fin (k + 1) :=
  ⟨fun a => ⟨a - m, by omega⟩, fun _ _ h => Nat.sub_le_sub_right h m⟩

theorem surjective_collapse (k m : ℕ) : Surjective (collapse k m) :=
  fun l => ⟨⟨l + m, by omega⟩, Fin.ext (Nat.add_sub_cancel _ _)⟩

theorem linearMap_collapse_zero (x : Fin (k + m + 1) → ℝ) :
    FunOnFinite.linearMap ℝ ℝ (collapse k m) x 0 = partialSum x m := by
  refine (FunOnFinite.linearMap_apply_apply ℝ ℝ (collapse k m) x 0).trans ?_
  refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
  exact Fin.ext_iff.trans Nat.sub_eq_zero_iff_le

theorem linearMap_collapse_of_lt (x : Fin (k + m + 1) → ℝ) {a : Fin (k + m + 1)} (h : m < a) :
    FunOnFinite.linearMap ℝ ℝ (collapse k m) x (collapse k m a) = x a := by
  refine (FunOnFinite.linearMap_apply_apply ℝ ℝ (collapse k m) x _).trans ?_
  refine Finset.sum_eq_single a (fun a' ha' h' => (h' (Fin.ext ?_)).elim)
    fun h => (h (by simp)).elim
  have := Fin.ext_iff.1 (Finset.mem_filter.1 ha').2
  change a'.val - m = a.val - m at this
  omega

/-- The partial sums of the first coordinates, stretched to the unit interval. -/
def heights (a : ℝ) (x : Fin (k + m + 1) → ℝ) (r : Fin m) : ℝ :=
  min (a⁻¹ * partialSum x r) (1 - partialSum x m + partialSum x r)

theorem isPiecewiseAffine_heights (a : ℝ) :
    IsPiecewiseAffine (heights a : (Fin (k + m + 1) → ℝ) → Fin m → ℝ) :=
  .pi fun r => ((isPiecewiseAffine_partialSum r).const_mul a⁻¹).min
    (((IsPiecewiseAffine.const 1).sub (isPiecewiseAffine_partialSum m)).add
      (isPiecewiseAffine_partialSum r))

variable {a : ℝ} (ha : 0 < a)

include ha

theorem mapsTo_heights :
    MapsTo (heights a) (stdSimplex ℝ (Fin (k + m + 1))) (chains m) := by
  intro x hx
  have h0 : Monotone (partialSum x) := monotone_partialSum hx.1
  have h1 (r) : 0 ≤ partialSum x r := Finset.sum_nonneg fun a _ => hx.1 a
  have h2 : partialSum x m ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun a _ _ => hx.1 a).trans_eq hx.2
  refine ⟨fun r r' h => min_le_min (mul_le_mul_of_nonneg_left (h0 h) (inv_pos.2 ha).le)
    (add_le_add_right (h0 h) _), fun r => ⟨le_min (mul_nonneg (inv_pos.2 ha).le (h1 _)) ?_,
      min_le_of_right_le ?_⟩⟩
  · exact add_nonneg (sub_nonneg.2 h2) (h1 _)
  · linarith [h0 r.2.le]

variable {c : stdSimplex ℝ (Fin (k + 1))} (hc : a ≤ c 0)

include hc

theorem bijOn_heights : BijOn (fun x : stdSimplex ℝ (Fin (k + m + 1)) => heights a x.1)
    (stdSimplex.map (collapse k m) ⁻¹' {c}) (chains m) := by
  refine ⟨fun x _ => mapsTo_heights ha x.2, fun x hx z hz h => ?_, fun t ht => ?_⟩
  · have h0 : FunOnFinite.linearMap ℝ ℝ (collapse k m) x.1 =
        FunOnFinite.linearMap ℝ ℝ (collapse k m) z.1 :=
      congrArg Subtype.val ((show _ = c from hx).trans (show _ = c from hz).symm)
    have hm : partialSum x.1 m = partialSum z.1 m := by
      rw [← linearMap_collapse_zero, ← linearMap_collapse_zero, h0]
    have hr (r) (hr : r ≤ m) : partialSum x.1 r = partialSum z.1 r := by
      rcases hr.eq_or_lt with rfl | hr
      · exact hm
      have h1 := congrFun h ⟨r, hr⟩
      simp only [heights, hm] at h1
      have h2 : StrictMono fun t => min (a⁻¹ * t) (1 - partialSum z.1 m + t) := fun s t hst =>
        min_lt_min (mul_lt_mul_of_pos_left hst (inv_pos.2 ha)) (add_lt_add_right hst _)
      exact h2.injective h1
    refine Subtype.ext (funext fun i => ?_)
    rcases lt_or_ge m i with hi | hi
    · rw [← linearMap_collapse_of_lt x.1 hi, h0, linearMap_collapse_of_lt z.1 hi]
    · obtain ⟨_ | i, hi'⟩ := i
      · exact (partialSum_zero x.1).symm.trans ((hr 0 (Nat.zero_le m)).trans (partialSum_zero z.1))
      · have h1 := hr _ hi
        rwa [partialSum_succ _ hi', partialSum_succ _ hi', hr i (Nat.le_of_succ_le hi),
          add_right_inj] at h1
  · let G (t : ℝ) : ℝ := max (a * t) (t - 1 + c 0)
    have hG : Monotone G := fun s t h =>
      max_le_max (mul_le_mul_of_nonneg_left h ha.le) (by linarith)
    have hG0 : G 0 = 0 := by simp [G]
    have hG1 : G 1 = c 0 := by simp [G, hc]
    let U : ℕ → ℝ := Nat.rec 0 fun n _ => if h : n < m then G (t ⟨n, h⟩) else c 0
    have hU (n) (hn : n < m) : U (n + 1) = G (t ⟨n, hn⟩) := dif_pos hn
    have hUm : U (m + 1) = c 0 := dif_neg (lt_irrefl m)
    have hU' (n) (hn : n ≤ m) : U n ≤ U (n + 1) := by
      obtain _ | n := n
      · rcases hn.eq_or_lt with rfl | hn
        · exact (stdSimplex.zero_le c 0).trans_eq hUm.symm
        · exact (hG0.symm.trans_le (hG (ht.2 ⟨0, hn⟩).1)).trans_eq (hU 0 hn).symm
      · rw [hU n hn]
        rcases hn.eq_or_lt with rfl | hn
        · exact (hG (ht.2 _).2).trans_eq (hG1.trans hUm.symm)
        · exact (hG (ht.1 (Nat.le_succ n))).trans_eq (hU _ hn).symm
    let x (i : Fin (k + m + 1)) : ℝ := if i.val ≤ m then U (i + 1) - U i else c (collapse k m i)
    have hx (r) (hr : r ≤ m) : partialSum x r = U (r + 1) := by
      induction r with
      | zero => exact (partialSum_zero x).trans ((if_pos hr).trans (sub_zero _))
      | succ r ih =>
        rw [partialSum_succ x (by omega), ih (Nat.le_of_succ_le hr),
          show x ⟨r + 1, _⟩ = _ from if_pos hr, add_sub_cancel]
    have hxc : FunOnFinite.linearMap ℝ ℝ (collapse k m) x = c.1 := funext fun l => by
      obtain ⟨i, rfl⟩ := surjective_collapse k m l
      rcases lt_or_ge m i with hi | hi
      · exact (linearMap_collapse_of_lt x hi).trans (if_neg hi.not_ge)
      · have : collapse k m i = 0 := Fin.ext (Nat.sub_eq_zero_of_le hi)
        rw [this, linearMap_collapse_zero, hx m le_rfl, hUm]
        rfl
    have hxs : x ∈ stdSimplex ℝ (Fin (k + m + 1)) := by
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i.val ≤ m
        · exact (sub_nonneg.2 (hU' i hi)).trans_eq (if_pos hi).symm
        · exact (stdSimplex.zero_le c _).trans_eq (if_neg hi).symm
      · rw [← c.2.2, ← hxc, ← Finset.sum_fiberwise _ (collapse k m)]
        exact Finset.sum_congr rfl fun l _ =>
          (FunOnFinite.linearMap_apply_apply ℝ ℝ (collapse k m) x l).symm
    refine ⟨⟨x, hxs⟩, Subtype.ext hxc, funext fun r => ?_⟩
    show min (a⁻¹ * partialSum x r) (1 - partialSum x m + partialSum x r) = t r
    rw [hx r r.2.le, hx m le_rfl, hU r r.2, hUm]
    refine le_antisymm ?_ (le_min ?_ ?_)
    · rcases max_choice (a * t r) (t r - 1 + c 0) with h | h
      · exact min_le_of_left_le ((congrArg _ h).trans (inv_mul_cancel_left₀ ha.ne' _)).le
      · exact min_le_of_right_le ((congrArg _ h).trans (by ring)).le
    · exact (le_inv_mul_iff₀ ha).2 (le_max_left _ _)
    · linarith [le_max_right (a * t r) (t r - 1 + c 0)]

omit hc

/-- **The fibres are cubes**: over the part of the simplex where the first coordinate is at least
`a`, the fibres of the degeneracy map that collapses the first `m + 1` vertices are identified with
a cube by a piecewise-linear map. -/
theorem exists_bijOn_cube (k m : ℕ) :
    ∃ T : stdSimplex ℝ (Fin (k + m + 1)) → cube m, IsPL T ∧
      ∀ c : stdSimplex ℝ (Fin (k + 1)), a ≤ c 0 →
        BijOn T (stdSimplex.map (collapse k m) ⁻¹' {c}) univ := by
  obtain ⟨g⟩ := (isPolytope_chains m).nonempty_plHomeo_cube
    ⟨0, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩ (finrank_vectorSpan_chains m)
  refine ⟨g ∘ (mapsTo_heights ha).restrict,
    g.isPL.comp (isPL_of_isPiecewiseAffine (isPiecewiseAffine_heights a) _), fun c hc => ?_⟩
  have h := bijOn_heights (m := m) ha hc
  refine ⟨mapsTo_univ _ _, fun x hx z hz hxz => h.injOn hx hz
    (congrArg Subtype.val (EquivLike.injective g hxz)), fun t _ => ?_⟩
  obtain ⟨x, hx, hxt⟩ := h.surjOn (g.symm t).2
  exact ⟨x, hx, (congrArg g (Subtype.ext hxt)).trans (g.apply_symm_apply t)⟩

omit ha

/-- **Products with a cube look like degeneracy maps** near every fibre. -/
theorem exists_isDegeneracy_prod {Y : Manifold k} {E : Manifold (k + m)}
    (e : PLHomeo E.carrier (Y.carrier ×ˢ cube m)) (y : Y) :
    ∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y) (j : stdSimplex ℝ (Fin (k + m + 1)) → E)
      (b : stdSimplex ℝ (Fin (k + 1))), IsPL i ∧ IsPL j ∧ i b = y ∧ 0 < b 0 ∧
        ∃ B ∈ 𝓝 b, IsClosed B ∧ InjOn i B ∧ i '' B ∈ 𝓝 y ∧
          ∀ c ∈ B, BijOn j (stdSimplex.map (collapse k m) ⁻¹' {c}) {x | (e x).1.1 = i c} := by
  obtain ⟨i, b, hi, hi', rfl, hy, hb⟩ := exists_simplex_chart Y y
  obtain ⟨T, hT, h⟩ := exists_bijOn_cube (half_pos hb) k m
  have hc : Continuous fun c : stdSimplex ℝ (Fin (k + 1)) => c 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  let d : stdSimplex ℝ (Fin (k + m + 1)) → stdSimplex ℝ (Fin (k + 1)) :=
    stdSimplex.map (collapse k m)
  have hB : {c | b 0 / 2 ≤ c 0} ∈ 𝓝 b :=
    (hc.tendsto b).eventually (eventually_ge_nhds (half_lt_self hb))
  refine ⟨i, e.symm ∘ fun x => ⟨(i (d x), T x), (i (d x)).2, (T x).2⟩, b, hi,
    e.symm.isPL.comp ((hi.comp (isPL_map (collapse k m))).prodMk hT), rfl, hb,
    {c | b 0 / 2 ≤ c 0}, hB, isClosed_le continuous_const hc, hi'.injOn, ?_, fun c hcB => ?_⟩
  · have h1 := (hi.continuous.isClosedEmbedding hi').isEmbedding.map_nhds_eq b
    rw [nhdsWithin_eq_nhds.2 hy] at h1
    exact h1 ▸ Filter.image_mem_map hB
  · have h' := h c hcB
    refine ⟨fun x hx => ?_, fun x hx z hz hxz => h'.injOn hx hz (Subtype.ext
      (congrArg (fun p => p.1.2) (EquivLike.injective e.symm hxz))), fun p hp => ?_⟩
    · show (e (e.symm _)).1.1 = _
      rw [e.apply_symm_apply]
      exact congrArg (fun c => (i c).1) hx
    · obtain ⟨x, hx, hxp⟩ := h'.surjOn (mem_univ ⟨(e p).1.2, (e p).2.2⟩)
      refine ⟨x, hx, (congrArg e.symm (Subtype.ext (Prod.ext ?_ ?_))).trans
        (e.symm_apply_apply p)⟩
      · exact (congrArg (fun c => (i c).1) hx).trans hp.symm
      · exact congrArg Subtype.val hxp

/-- **Locally trivial maps look like degeneracy maps** near a fibre over which there is a chart. -/
theorem exists_isDegeneracy_of_chart {k m : ℕ} {Y X : Manifold k} {E Z : Manifold (k + m)}
    {π : E → Y} (e : PLHomeo Z.carrier (X.carrier ×ˢ cube m)) {f : X → Y} (hf : IsPL f)
    (hfi : Injective f) {g : Z → E} (hg : IsPL g)
    (h : ∀ x : X, BijOn g {z | (e z).1.1 = x} (π ⁻¹' {f x})) {y : Y} (hy : range f ∈ 𝓝 y) :
    ∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y) (j : stdSimplex ℝ (Fin (k + m + 1)) → E)
      (b : stdSimplex ℝ (Fin (k + 1))), IsPL i ∧ IsPL j ∧ i b = y ∧ 0 < b 0 ∧
        ∃ B ∈ 𝓝 b, IsClosed B ∧ InjOn i B ∧ i '' B ∈ 𝓝 y ∧
          ∀ c ∈ B, BijOn j (stdSimplex.map (collapse k m) ⁻¹' {c}) (π ⁻¹' {i c}) := by
  obtain ⟨x, rfl⟩ := mem_of_mem_nhds hy
  obtain ⟨i, j, b, hi, hj, rfl, hb, B, hB, hBc, hiB, hiB', h'⟩ := exists_isDegeneracy_prod e x
  refine ⟨f ∘ i, g ∘ j, b, hf.comp hi, hg.comp hj, rfl, hb, B, hB, hBc,
    hfi.comp_injOn hiB, ?_, fun c hc => (h (i c)).comp (h' c hc)⟩
  have h1 := (hf.continuous.isClosedEmbedding hfi).isEmbedding.map_nhds_eq (i b)
  rw [nhdsWithin_eq_nhds.2 hy] at h1
  rw [image_comp]
  exact h1 ▸ Filter.image_mem_map hiB'

end PLBlob.PLProducts

end
