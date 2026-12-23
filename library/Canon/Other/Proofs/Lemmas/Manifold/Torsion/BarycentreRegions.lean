import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Manifold.Triangulation.Smooth
import Mathlib.Analysis.Convex.Contractible

/-!
# Regions about the barycentres of a triangulation

Finitely many linear functions that equal one at the barycentre of a simplex cut out a star-shaped
region of the realisation about it. Such regions are contractible, and in a manifold of dimension
at least two each of their superlevel sets is a compact set with connected complement in the region.
So the compact parts of the open simplices, and those of the open dual blocks, lie in disjoint
regions of this kind.

## Main results

* `Canon.Triangulation.exists_regions_collar`;
* `Canon.Triangulation.exists_regions_dualCollar`;
* `Canon.Triangulation.barycentreStar`: the open star of a barycentre in the barycentric
  subdivision.
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The barycentre of a simplex is a point of the simplex. -/
theorem simplexBarycentre_mem_closedSimplex {s : Finset V} (hs : s.Nonempty) :
    simplexBarycentre s ∈ closedSimplex s := by
  have hne : (s.card : ℝ) ≠ 0 := by simpa [Finset.card_eq_zero] using hs.ne_empty
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩
  · simp only [simplexBarycentre]; split_ifs <;> positivity
  · simp [simplexBarycentre, Finset.sum_ite_mem, hne]

/-- A point whose coordinates are at least those of the barycentre on its simplex is the
barycentre. -/
theorem eq_simplexBarycentre {s : Finset V} (hs : s.Nonempty) {x : V → ℝ}
    (hx : x ∈ stdSimplex ℝ V) (h : ∀ i ∈ s, (s.card : ℝ)⁻¹ ≤ x i) :
    x = simplexBarycentre s := by
  have hb := (simplexBarycentre_mem_closedSimplex hs).1.2
  have hle : ∀ i, simplexBarycentre s i ≤ x i := fun i => by
    simp only [simplexBarycentre]
    split_ifs with hi
    exacts [h i hi, hx.1 i]
  funext i
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (hle i)
  have := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
  rw [hx.2, hb] at this
  exact lt_irrefl _ this

namespace Triangulation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- Linear functions equal to one at the barycentre of a simplex cut out a contractible open
region; in a manifold of dimension at least two its superlevel sets are compact and have connected
complements in it. -/
theorem region_of_linearMaps [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (hn : 2 ≤ n)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) {ι : Type*} [Finite ι] [Nonempty ι]
    (ℓ : ι → (Fin T.numVertices → ℝ) →L[ℝ] ℝ) (h1 : ∀ k, ℓ k (simplexBarycentre s) = 1)
    (hmax : ∀ x ∈ stdSimplex ℝ _, (∀ k, 1 ≤ ℓ k x) → x = simplexBarycentre s)
    (hpos : ∀ x : Fin T.numVertices → ℝ, ∑ i, x i = 1 → (∀ j ∉ s, 0 ≤ x j) →
      (∀ k, 0 < ℓ k x) → ∀ i ∈ s, 0 < x i) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    let U := T.homeo '' {x | ∀ k, 0 < ℓ k x}
    let A := T.homeo '' {x | ∀ k, θ ≤ ℓ k x}
    IsOpen U ∧ ContractibleSpace U ∧ IsCompact A ∧ A ⊆ U ∧ IsPreconnected (U \ A) ∧
      (∃ p ∈ A, Nonempty (↥(U \ A) ≃ₜ ↥(U \ {p}))) ∧
      ∀ x y : geometricRealization T.complex, T.homeo x ∈ A → ∀ t ∈ Icc (0 : ℝ) 1,
        (y : Fin T.numVertices → ℝ) = t • simplexBarycentre s + (1 - t) • x.1 → T.homeo y ∈ A := by
  intro U A
  set b := simplexBarycentre s
  have hbs : b ∈ closedSimplex s :=
    simplexBarycentre_mem_closedSimplex (T.complex.isRelLowerSet_faces hs).1
  let bK : geometricRealization T.complex := ⟨b, mem_iUnion₂.2 ⟨s, hs, hbs⟩⟩
  -- the region in coordinates
  set S := {x ∈ geometricRealization T.complex | ∀ k, 0 < ℓ k x}
  have hUS : U = T.homeo '' (Subtype.val ⁻¹' S) := by
    show T.homeo '' _ = T.homeo '' _
    congr 1; ext x; simp [S]
  have hsupp : ∀ x ∈ stdSimplex ℝ _, (∀ k, 0 < ℓ k x) → ∀ i ∈ s, 0 < x i := fun x hx =>
    hpos x hx.2 fun j _ => hx.1 j
  have hstar : StarConvex ℝ b S := by
    rintro x ⟨hxK, hx⟩ p q hp hq hpq
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hxK
    have hsr : s ⊆ r := fun i hi => by
      by_contra h
      exact (hsupp x hxr.1 hx i hi).ne' (hxr.2 i h)
    refine ⟨mem_iUnion₂.2 ⟨r, hr, convex_stdSimplex ℝ _ hbs.1 hxr.1 hp hq hpq, fun v hv => ?_⟩,
      fun k => ?_⟩
    · simp [hxr.2 v hv, hbs.2 v fun h => hv (hsr h)]
    · rw [map_add, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one]
      rcases hp.eq_or_lt with rfl | hp'
      · rw [zero_add] at hpq; subst hpq; simpa using hx k
      · have := mul_nonneg hq (hx k).le; linarith
  have hbS : b ∈ S := ⟨bK.2, fun k => by rw [h1]; exact one_pos⟩
  have hopen : IsOpen U := by
    refine T.homeo.isOpenMap _ ?_
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((ℓ k).continuous.comp continuous_subtype_val)
  have hSc : ContractibleSpace S := hstar.contractibleSpace ⟨b, hbS⟩
  let eS : (Subtype.val ⁻¹' S : Set (geometricRealization T.complex)) ≃ₜ S :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcontr : ContractibleSpace U := by
    have := eS.contractibleSpace
    rw [hUS]
    exact (T.homeo.image _).symm.contractibleSpace
  refine ⟨hopen, hcontr, ?_, ?_, ?_⟩
  · have : CompactSpace (geometricRealization T.complex) := isCompact_iff_compactSpace.1
      (T.complex.faces.toFinite.isCompact_biUnion fun r _ => (isCompact_stdSimplex ℝ _
        ).of_isClosed_subset (isClosed_closedSimplex r) fun _ h => h.1)
    refine (IsClosed.isCompact ?_).image T.homeo.continuous
    rw [ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_le continuous_const ((ℓ k).continuous.comp continuous_subtype_val)
  · exact image_mono fun x hx k => hθ.trans_le (hx k)
  -- pushing out from the barycentre
  have := Fintype.ofFinite ι
  let f : (Fin T.numVertices → ℝ) → ℝ := fun x =>
    Finset.univ.inf' Finset.univ_nonempty fun k => ℓ k x
  have hf : ∀ x c, c ≤ f x ↔ ∀ k, c ≤ ℓ k x := fun x c => by simp [f, Finset.le_inf'_iff]
  have hf' : ∀ x c, c < f x ↔ ∀ k, c < ℓ k x := fun x c => by simp [f, Finset.lt_inf'_iff]
  have hfaff : ∀ x : Fin T.numVertices → ℝ, ∀ a c : ℝ, 0 ≤ a →
      f (a • x + c • b) = a * f x + c := fun x a c ha => by
    have e : ∀ k, ℓ k (a • x + c • b) = a * ℓ k x + c := fun k => by
      rw [map_add, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one]
    refine le_antisymm ?_ ((hf _ _).2 fun k => ?_)
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => ℓ k x
      have := (hf (a • x + c • b) _).1 le_rfl k
      rw [e] at this
      exact this.trans_eq (by rw [show f x = ℓ k x from hk])
    · rw [e]; gcongr; exact (hf x _).1 le_rfl k
  have hlt1 : ∀ x : geometricRealization T.complex, x ≠ bK → f x < 1 := fun x hx => by
    by_contra h
    obtain ⟨r, -, hxr⟩ := mem_iUnion₂.1 x.2
    exact hx (Subtype.ext (hmax x hxr.1 ((hf _ _).1 (not_lt.1 h))))
  set W : Set (geometricRealization T.complex) := {x | ∀ k, 0 < ℓ k x} \ {bK}
  have hW : IsPreconnected (T.homeo '' W) := by
    have hc : IsPreconnected U := by
      have := hcontr
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hn
    have := isPreconnected_diff_singleton hrank hopen hc (T.homeo bK)
    rwa [image_sdiff T.homeo.injective, image_singleton]
  let φ : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) := fun x =>
    ((1 - θ * f x) / (1 - f x)) • x - ((f x - θ * f x) / (1 - f x)) • b
  have hφK : ∀ x ∈ W, φ x.1 ∈ geometricRealization T.complex ∧ f (φ x.1) = θ * f x.1 := by
    intro x hx
    obtain ⟨hxU, hxb⟩ := hx
    have h0 : 0 < f x.1 := (hf' _ _).2 hxU
    have h1' : 0 < 1 - f x.1 := sub_pos.2 (hlt1 x hxb)
    set a := (1 - θ * f x.1) / (1 - f x.1)
    set c := (f x.1 - θ * f x.1) / (1 - f x.1)
    have ha : 0 ≤ a := div_nonneg (by nlinarith) h1'.le
    have hφ : φ x.1 = a • x.1 + (-c) • b := by simp [φ, a, c, neg_smul, sub_eq_add_neg]
    have hfφ : f (φ x.1) = θ * f x.1 := by
      rw [hφ, hfaff _ _ _ ha]
      simp only [a, c]
      field_simp
      ring
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 x.2
    have hsr : s ⊆ r := fun i hi => by
      by_contra h
      exact (hsupp x.1 hxr.1 hxU i hi).ne' (hxr.2 i h)
    have hsum : ∑ i, φ x.1 i = 1 := by
      simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hxr.1.2, hbs.1.2, mul_one, a, c]
      field_simp
      ring
    have hout : ∀ j ∉ s, φ x.1 j = a * x.1 j := fun j hj => by simp [hφ, hbs.2 j hj]
    have hout' : ∀ j ∉ s, 0 ≤ φ x.1 j := fun j hj => by
      rw [hout j hj]; exact mul_nonneg ha (hxr.1.1 j)
    refine ⟨mem_iUnion₂.2 ⟨r, hr, ⟨fun i => ?_, hsum⟩, fun v hv => ?_⟩, hfφ⟩
    · by_cases hi : i ∈ s
      · exact (hpos _ hsum hout' ((hf' _ _).1 (hfφ ▸ mul_pos hθ h0)) i hi).le
      · exact hout' i hi
    · simp [hout v fun h => hv (hsr h), hxr.2 v hv]
  have hfc : Continuous f := Continuous.finset_inf'_apply _ fun k _ => (ℓ k).continuous
  -- the points pushed out of the compact set
  set W' : Set (geometricRealization T.complex) := {x | ∀ k, 0 < ℓ k x} \ {x | ∀ k, θ ≤ ℓ k x}
  have hlt : ∀ y : W', 0 < f y.1.1 ∧ f y.1.1 < θ := fun y =>
    ⟨(hf' _ _).2 y.2.1, not_le.1 fun h => y.2.2 ((hf _ _).1 h)⟩
  let t : W' → ℝ := fun y => (f y.1.1 / θ - f y.1.1) / (1 - f y.1.1)
  have ht : ∀ y, 0 ≤ t y ∧ t y < 1 := fun y => by
    obtain ⟨h0, h1'⟩ := hlt y
    refine ⟨div_nonneg (sub_nonneg.2 (le_div_self h0.le hθ hθ1.le)) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith [(div_lt_one hθ).2 h1']
  have hback : ∀ y, t y • b + (1 - t y) • y.1.1 ∈ S := fun y =>
    hstar ⟨y.1.2, y.2.1⟩ (ht y).1 (sub_nonneg.2 (ht y).2.le) (add_sub_cancel _ 1)
  have hfx : ∀ y, f (t y • b + (1 - t y) • y.1.1) = f y.1.1 / θ := fun y => by
    obtain ⟨h0, h1'⟩ := hlt y
    rw [add_comm, hfaff _ _ _ (sub_nonneg.2 (ht y).2.le)]
    have : (1 : ℝ) - f y.1.1 ≠ 0 := by linarith
    simp only [t]
    field_simp
    ring
  have hfb : f b = 1 := le_antisymm (by
    obtain ⟨k⟩ := ‹Nonempty ι›
    exact ((hf b _).1 le_rfl k).trans_eq (h1 k)) ((hf b 1).2 fun k => (h1 k).ge)
  let e : W' ≃ₜ W :=
    { toFun := fun y => ⟨⟨_, (hback y).1⟩, (hback y).2, fun he => by
        have := (hfx y).symm.trans ((congrArg (fun x => f x.1) he).trans hfb)
        exact ((div_lt_one hθ).2 (hlt y).2).ne this⟩
      invFun := fun x => ⟨⟨φ x.1.1, (hφK x.1 x.2).1⟩,
        (hf' _ _).1 ((mul_pos hθ ((hf' _ _).2 x.2.1)).trans_eq (hφK x.1 x.2).2.symm), fun h => by
          have := (hf _ _).2 h
          rw [(hφK x.1 x.2).2] at this
          nlinarith [hlt1 x.1 x.2.2]⟩
      left_inv := fun y => by
        obtain ⟨h0, h1'⟩ := hlt y
        refine Subtype.ext (Subtype.ext (funext fun i => ?_))
        have hθ' : θ - f y.1.1 ≠ 0 := by linarith
        have h1y : (1 : ℝ) - f y.1.1 ≠ 0 := by linarith
        have h1x : (1 : ℝ) - f y.1.1 / θ ≠ 0 := by
          rw [sub_ne_zero]; exact ((div_lt_one hθ).2 h1').ne'
        simp only [φ, hfx, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, t]
        field_simp
        ring
      right_inv := fun x => by
        refine Subtype.ext (Subtype.ext (funext fun i => ?_))
        have hF := (hφK x.1 x.2).2
        have h1x : (1 : ℝ) - f x.1.1 ≠ 0 := (sub_pos.2 (hlt1 x.1 x.2.2)).ne'
        have h1y : (1 : ℝ) - θ * f x.1.1 ≠ 0 := by nlinarith [hlt1 x.1 x.2.2]
        simp only [t, hF]
        simp only [φ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp
        ring
      continuous_toFun := by
        have hfW : Continuous fun y : W' => f y.1.1 := hfc.comp (by fun_prop)
        have htc : Continuous t := ((hfW.div_const θ).sub hfW).div (continuous_const.sub hfW)
          fun y => by linarith [(hlt y).2]
        exact ((htc.smul continuous_const).add ((continuous_const.sub htc).smul
          (by fun_prop))).subtype_mk _ |>.subtype_mk _
      continuous_invFun := by
        have hne : ∀ x : W, 1 - f x.1.1 ≠ 0 := fun x => (sub_pos.2 (hlt1 x.1 x.2.2)).ne'
        have hfW : Continuous fun x : W => f x.1.1 := hfc.comp (by fun_prop)
        exact (((((continuous_const.sub (hfW.const_mul θ)).div (continuous_const.sub hfW) hne).smul
          (by fun_prop)).sub (((hfW.sub (hfW.const_mul θ)).div (continuous_const.sub hfW) hne).smul
            continuous_const))).subtype_mk _ |>.subtype_mk _ }
  have hUA : U \ A = T.homeo '' W' := (image_sdiff T.homeo.injective _ _).symm
  have hUb : U \ {T.homeo bK} = T.homeo '' W := by
    rw [image_sdiff T.homeo.injective, image_singleton]
  let g : ↥(U \ A) ≃ₜ ↥(U \ {T.homeo bK}) :=
    (Homeomorph.setCongr hUA).trans ((T.homeo.image W').symm.trans (e.trans
      ((T.homeo.image W).trans (Homeomorph.setCongr hUb.symm))))
  refine ⟨?_, ⟨T.homeo bK, mem_image_of_mem _ fun k => (h1 k).symm ▸ hθ1.le, ⟨g⟩⟩,
    fun x y hx t ht hy => ?_⟩
  swap
  · obtain ⟨x', hx', he⟩ := hx
    rw [T.homeo.injective he] at hx'
    refine mem_image_of_mem _ ((hf _ _).1 ?_)
    rw [hy, add_comm, hfaff _ _ _ (sub_nonneg.2 ht.2)]
    nlinarith [(hf _ _).2 hx', ht.1, ht.2]
  rw [← hUb] at hW
  rw [isPreconnected_iff_preconnectedSpace] at hW ⊢
  exact g.symm.surjective.denseRange.preconnectedSpace g.symm.continuous

/-- Outside the superlevel set a point is avoided by a smaller such region about it. -/
theorem exists_region_notMem [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (hn : 2 ≤ n)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) {ι : Type*} [Finite ι] [Nonempty ι]
    (ℓ : ι → (Fin T.numVertices → ℝ) →L[ℝ] ℝ) (h1 : ∀ k, ℓ k (simplexBarycentre s) = 1)
    (hmax : ∀ x ∈ stdSimplex ℝ _, (∀ k, 1 ≤ ℓ k x) → x = simplexBarycentre s)
    (hpos : ∀ x : Fin T.numVertices → ℝ, ∑ i, x i = 1 → (∀ j ∉ s, 0 ≤ x j) →
      (∀ k, 0 < ℓ k x) → ∀ i ∈ s, 0 < x i) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    let U := T.homeo '' {x | ∀ k, 0 < ℓ k x}
    let A := T.homeo '' {x | ∀ k, θ ≤ ℓ k x}
    ∀ q ∉ A, ∃ U' ⊆ U, IsOpen U' ∧ ContractibleSpace U' ∧ A ⊆ U' ∧ q ∉ U' ∧
      ∃ p ∈ A, Nonempty (↥(U' \ A) ≃ₜ ↥(U' \ {p})) := by
  intro U A q hq
  set y := T.homeo.symm q
  obtain ⟨k₀, hk₀⟩ : ∃ k, ℓ k y < θ := by
    by_contra! h
    exact hq ⟨y, h, T.homeo.apply_symm_apply q⟩
  set η := max 0 (ℓ k₀ y)
  have hη0 : 0 ≤ η := le_max_left _ _
  have hηθ : η < θ := max_lt hθ hk₀
  have hη1 : 0 < 1 - η := by linarith
  let σ : (Fin T.numVertices → ℝ) →L[ℝ] ℝ :=
    ∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.numVertices => ℝ) i
  let ℓ' := fun k => (1 - η)⁻¹ • (ℓ k - η • σ)
  have hv : ∀ k, ∀ x : Fin T.numVertices → ℝ, ∑ i, x i = 1 →
      ℓ' k x = (ℓ k x - η) / (1 - η) := fun k x hx => by
    simp [ℓ', σ, hx, inv_mul_eq_div]
  have hb := simplexBarycentre_mem_closedSimplex (T.complex.isRelLowerSet_faces hs).1
  have hval : ∀ (c : ℝ) (x : geometricRealization T.complex) k,
      c ≤ ℓ' k x.1 ↔ η + c * (1 - η) ≤ ℓ k x.1 := fun c x k => by
    obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 x.2
    rw [hv k _ hr.1.2, le_div_iff₀ hη1]
    constructor <;> intro h <;> linarith
  obtain ⟨h1', h2', -, h4', -, h6', -⟩ := T.region_of_linearMaps (n := n) hn hs ℓ'
    (fun k => by rw [hv k _ hb.1.2, h1, div_self hη1.ne'])
    (fun x hx h => hmax x hx fun k => by
      have := h k
      rw [hv k _ hx.2, le_div_iff₀ hη1] at this
      linarith)
    (fun x hx hj h => hpos x hx hj fun k => by
      have := h k
      rw [hv k _ hx, lt_div_iff₀ hη1] at this
      linarith)
    (θ := (θ - η) / (1 - η)) (div_pos (by linarith) hη1) ((div_lt_one hη1).2 (by linarith))
  have hA : T.homeo '' {x | ∀ k, (θ - η) / (1 - η) ≤ ℓ' k x} = A := by
    refine congrArg (T.homeo '' ·) (Set.ext fun x => forall_congr' fun k => ?_)
    rw [hval, div_mul_cancel₀ _ hη1.ne', add_sub_cancel]
  rw [hA] at h4' h6'
  refine ⟨_, image_mono fun x hx k => ?_, h1', h2', h4', ?_, h6'⟩
  · by_contra h
    have hle := (hval 0 x k).1 (hx k).le
    have heq : η = 0 := by linarith
    obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 x.2
    have := hx k
    rw [hv k _ hr.1.2, heq, sub_zero, sub_zero, div_one] at this
    exact h this
  · rintro ⟨x, hx, hxq⟩
    obtain rfl : x = y := T.homeo.injective (hxq.trans (T.homeo.apply_symm_apply q).symm)
    obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 y.2
    have := hx k₀
    rw [hv k₀ _ hr.1.2, lt_div_iff₀ hη1, zero_mul] at this
    linarith [le_max_right 0 (ℓ k₀ y)]

/-- The open star of the barycentre of a simplex in the barycentric subdivision: the points whose
coordinates on the simplex are positive and exceed all the others. -/
def barycentreStar (s : Finset (Fin T.numVertices)) : Set M :=
  T.homeo '' {x | ∀ i ∈ s, 0 < (x : Fin T.numVertices → ℝ) i ∧
    ∀ j ∉ s, (x : Fin T.numVertices → ℝ) j < (x : Fin T.numVertices → ℝ) i}

/-- A margin below a given one and below the barycentric coordinates of all the simplices. -/
theorem exists_small_margin {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ c < δ ∧
    c * T.numVertices < 1 ∧
    ∀ s ∈ T.complex.faces, 0 < (s.card : ℝ) ∧ c < (s.card : ℝ)⁻¹ := by
  obtain ⟨c, hc, hcδ, hcN⟩ : ∃ c : ℝ, 0 < c ∧ c < δ ∧ c * T.numVertices < 1 := by
    refine ⟨min (δ / 2) (1 / (T.numVertices + 1)), lt_min (by linarith) (by positivity),
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    calc min (δ / 2) (1 / (T.numVertices + 1 : ℝ)) * T.numVertices
        ≤ 1 / (T.numVertices + 1 : ℝ) * T.numVertices :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  refine ⟨c, hc, hcδ, hcN, fun s hs => ?_⟩
  have h0 : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (T.complex.isRelLowerSet_faces hs).1
  refine ⟨h0, ?_⟩
  rw [← one_div, lt_div_iff₀ h0]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc.le) hcN
  exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)

/-- The compact parts of the open simplices lie in disjoint regions about the barycentres, each
with a compact subset containing that part and with connected complement in the region. -/
theorem exists_regions_collar [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (hn : 2 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U A : Finset (Fin T.numVertices) → Set M,
      (∀ s ∈ T.complex.faces, IsOpen (U s) ∧ ContractibleSpace (U s) ∧ IsCompact (A s) ∧
        A s ⊆ U s ∧ IsPreconnected (U s \ A s) ∧
        (∃ p ∈ A s, Nonempty (↥(U s \ A s) ≃ₜ ↥(U s \ {p}))) ∧
        (∀ x y : geometricRealization T.complex, T.homeo x ∈ A s → ∀ t ∈ Icc (0 : ℝ) 1,
          (y : Fin T.numVertices → ℝ) = t • simplexBarycentre s + (1 - t) • x.1 →
            T.homeo y ∈ A s) ∧ U s ⊆ T.barycentreStar s ∧
        ∀ q ∉ A s, ∃ U' ⊆ U s, IsOpen U' ∧ ContractibleSpace U' ∧ A s ⊆ U' ∧ q ∉ U' ∧
          ∃ p ∈ A s, Nonempty (↥(U' \ A s) ≃ₜ ↥(U' \ {p}))) ∧
      T.complex.faces.PairwiseDisjoint U ∧
      ∀ x : geometricRealization T.complex,
        (∀ i, ¬(0 < (x : Fin T.numVertices → ℝ) i ∧ (x : Fin T.numVertices → ℝ) i < δ)) →
        ∃ s ∈ T.complex.faces, (x : Fin T.numVertices → ℝ) ∈ closedSimplex s ∧
          T.homeo x ∈ A s := by
  classical
  obtain ⟨c, hc, hcδ, hcN, hcard⟩ := T.exists_small_margin hδ
  set θ := min (δ - c) (1 / 2)
  have hθ : 0 < θ := lt_min (by linarith) (by norm_num)
  let pr := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.numVertices => ℝ) i
  let σ : (Fin T.numVertices → ℝ) →L[ℝ] ℝ := ∑ i, pr i
  let ℓ : Finset (Fin T.numVertices) → Fin T.numVertices → (Fin T.numVertices → ℝ) →L[ℝ] ℝ :=
    fun s k => if k ∈ s then ((s.card : ℝ)⁻¹ - c)⁻¹ • (pr k - c • σ)
      else c⁻¹ • (c • σ - pr k)
  have hσ : ∀ x : Fin T.numVertices → ℝ, σ x = ∑ i, x i := fun x => by simp [σ, pr]
  refine ⟨fun s => T.homeo '' {x | ∀ k, 0 < ℓ s k x}, fun s => T.homeo '' {x | ∀ k, θ ≤ ℓ s k x},
    fun s hs => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨h0, hcs⟩ := hcard s hs
    have hd : 0 < (s.card : ℝ)⁻¹ - c := sub_pos.2 hcs
    obtain ⟨i₀, hi₀⟩ := (T.complex.isRelLowerSet_faces hs).1
    have : Nonempty (Fin T.numVertices) := ⟨i₀⟩
    have hb := (simplexBarycentre_mem_closedSimplex ⟨i₀, hi₀⟩).1.2
    have hgt : ∀ x : Fin T.numVertices → ℝ, ∑ i, x i = 1 → (∀ k, 0 < ℓ s k x) →
        (∀ i ∈ s, c < x i) ∧ ∀ j ∉ s, x j < c := fun x hx h =>
      ⟨fun i hi => by simpa [ℓ, pr, hi, hσ, hx, hd] using h i,
        fun j hj => by simpa [ℓ, pr, hj, hσ, hx, hc] using h j⟩
    have h1ℓ : ∀ k, ℓ s k (simplexBarycentre s) = 1 := fun k => by
      by_cases hk : k ∈ s
      · simp only [ℓ, hk, if_true, smul_apply, sub_apply, pr, ContinuousLinearMap.proj_apply,
          hσ, hb, smul_eq_mul, mul_one]
        simp [simplexBarycentre, hk, hd.ne']
      · simp only [ℓ, hk, if_false, smul_apply, sub_apply, pr, ContinuousLinearMap.proj_apply,
          hσ, hb, smul_eq_mul, mul_one]
        simp [simplexBarycentre, hk, hc.ne']
    have hmaxℓ : ∀ x ∈ stdSimplex ℝ _, (∀ k, 1 ≤ ℓ s k x) → x = simplexBarycentre s :=
      fun x hx h => eq_simplexBarycentre ⟨i₀, hi₀⟩ hx fun i hi => by
        have := h i
        simp only [ℓ, hi, if_true, smul_apply, sub_apply,
          pr, ContinuousLinearMap.proj_apply, hσ, hx.2, smul_eq_mul, mul_one] at this
        rw [le_inv_mul_iff₀ hd] at this
        linarith
    have hposℓ : ∀ x : Fin T.numVertices → ℝ, ∑ i, x i = 1 → (∀ j ∉ s, 0 ≤ x j) →
        (∀ k, 0 < ℓ s k x) → ∀ i ∈ s, 0 < x i :=
      fun x hx _ h i hi => hc.trans ((hgt x hx h).1 i hi)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := T.region_of_linearMaps (n := n) hn hs (ℓ s) h1ℓ hmaxℓ
      hposℓ hθ ((min_le_right _ _).trans_lt (by norm_num))
    refine ⟨h1, h2, h3, h4, h5, h6, h7, image_mono fun x h i hi => ?_,
      T.exists_region_notMem (n := n) hn hs (ℓ s) h1ℓ hmaxℓ hposℓ hθ
        ((min_le_right _ _).trans_lt (by norm_num))⟩
    obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 x.2
    obtain ⟨hin, hout⟩ := hgt x hr.1.2 h
    exact ⟨hc.trans (hin i hi), fun j hj => (hout j hj).trans (hin i hi)⟩
  · intro s _ r _ hsr
    rw [Function.onFun, disjoint_image_iff T.homeo.injective, Set.disjoint_left]
    intro x hs' hr'
    obtain ⟨t, -, ht⟩ := mem_iUnion₂.1 x.2
    refine hsr (Finset.ext fun k => ?_)
    have h1 := hs' k
    have h2 := hr' k
    simp only [ℓ] at h1 h2
    by_cases hk : k ∈ s <;> by_cases hk' : k ∈ r <;>
      simp only [hk, hk', if_true, if_false, smul_apply,
        sub_apply, hσ, ht.1.2, smul_eq_mul, mul_one] at h1 h2 ⊢
    · obtain ⟨-, hcs⟩ := hcard s ‹_›
      rw [mul_pos_iff_of_pos_left (inv_pos.2 (sub_pos.2 hcs))] at h1
      rw [mul_pos_iff_of_pos_left (inv_pos.2 hc)] at h2
      linarith
    · obtain ⟨-, hcr⟩ := hcard r ‹_›
      rw [mul_pos_iff_of_pos_left (inv_pos.2 hc)] at h1
      rw [mul_pos_iff_of_pos_left (inv_pos.2 (sub_pos.2 hcr))] at h2
      linarith
  · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
    set s := Finset.univ.filter fun i => (x : Fin T.numVertices → ℝ) i ≠ 0
    have hst : s ⊆ t := fun i hi => by
      by_contra h
      exact (Finset.mem_filter.1 hi).2 (hxt.2 i h)
    have hs : s ∈ T.complex.faces := (T.complex.isRelLowerSet_faces ht).2 hst (by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (hxt.1.2.trans_ne one_ne_zero)
      exact ⟨i, by simp [s, hi]⟩)
    refine ⟨s, hs, ⟨hxt.1, fun i hi => by simpa [s] using hi⟩, mem_image_of_mem _ fun k => ?_⟩
    obtain ⟨h0, hcs⟩ := hcard s hs
    by_cases hk : k ∈ s
    · have hk' : δ ≤ (x : Fin T.numVertices → ℝ) k := not_lt.1 fun h => hx k
        ⟨(hxt.1.1 k).lt_of_ne' (by simpa [s] using hk), h⟩
      simp only [ℓ, hk, if_true, smul_apply, sub_apply,
        pr, ContinuousLinearMap.proj_apply, hσ, hxt.1.2, smul_eq_mul, mul_one]
      rw [le_inv_mul_iff₀ (sub_pos.2 hcs)]
      have hle : (s.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h0)
      nlinarith [min_le_left (δ - c) (1 / 2 : ℝ)]
    · have hk' : (x : Fin T.numVertices → ℝ) k = 0 := by simpa [s] using hk
      simp only [ℓ, hk, if_false, smul_apply, sub_apply, pr, ContinuousLinearMap.proj_apply, hσ,
        hxt.1.2, smul_eq_mul, mul_one, hk', sub_zero, inv_mul_cancel₀ hc.ne']
      exact (min_le_right _ _).trans (by norm_num)

/-- The compact parts of the open dual blocks lie in disjoint regions about the barycentres, each
with a compact subset containing that part and with connected complement in the region. -/
theorem exists_regions_dualCollar [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U A : Finset (Fin T.numVertices) → Set M,
      (∀ s ∈ T.complex.faces, IsOpen (U s) ∧ ContractibleSpace (U s) ∧ IsCompact (A s) ∧
        A s ⊆ U s ∧ IsPreconnected (U s \ A s) ∧
        (∃ p ∈ A s, Nonempty (↥(U s \ A s) ≃ₜ ↥(U s \ {p}))) ∧
        (∀ x y : geometricRealization T.complex, T.homeo x ∈ A s → ∀ t ∈ Icc (0 : ℝ) 1,
          (y : Fin T.numVertices → ℝ) = t • simplexBarycentre s + (1 - t) • x.1 →
            T.homeo y ∈ A s) ∧ U s ⊆ T.barycentreStar s ∧
        ∀ q ∉ A s, ∃ U' ⊆ U s, IsOpen U' ∧ ContractibleSpace U' ∧ A s ⊆ U' ∧ q ∉ U' ∧
          ∃ p ∈ A s, Nonempty (↥(U' \ A s) ≃ₜ ↥(U' \ {p}))) ∧
      T.complex.faces.PairwiseDisjoint U ∧
      ∀ x : geometricRealization T.complex,
        (∀ i j, (∀ w, (x : Fin T.numVertices → ℝ) w ≤ (x : Fin T.numVertices → ℝ) i) →
          (x : Fin T.numVertices → ℝ) j < (x : Fin T.numVertices → ℝ) i →
          δ ≤ (x : Fin T.numVertices → ℝ) i - (x : Fin T.numVertices → ℝ) j) →
        ∃ s ∈ T.complex.faces, (∀ i, i ∈ s ↔ ∀ j, (x : Fin T.numVertices → ℝ) j ≤
            (x : Fin T.numVertices → ℝ) i) ∧ T.homeo x ∈ A s := by
  classical
  obtain ⟨c, hc, hcδ, hcN, hcard⟩ := T.exists_small_margin hδ
  set θ := min (δ - c) (1 / 2)
  have hθ : 0 < θ := lt_min (by linarith) (by norm_num)
  let pr := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.numVertices => ℝ) i
  let σ : (Fin T.numVertices → ℝ) →L[ℝ] ℝ := ∑ i, pr i
  let ℓ : Finset (Fin T.numVertices) → Fin T.numVertices × Fin T.numVertices →
      (Fin T.numVertices → ℝ) →L[ℝ] ℝ := fun s p => if p.1 ∈ s then
        (if p.2 ∈ s then c⁻¹ • (c • σ - (pr p.2 - pr p.1))
          else ((s.card : ℝ)⁻¹ - c)⁻¹ • (pr p.1 - pr p.2 - c • σ))
      else σ
  have hσ : ∀ x : Fin T.numVertices → ℝ, σ x = ∑ i, x i := fun x => by simp [σ, pr]
  have hval : ∀ (s : Finset (Fin T.numVertices)) (x : Fin T.numVertices → ℝ), ∑ i, x i = 1 →
      ∀ i j, i ∈ s →
      (j ∈ s → ℓ s (i, j) x = c⁻¹ * (c - (x j - x i))) ∧
        (j ∉ s → ℓ s (i, j) x = ((s.card : ℝ)⁻¹ - c)⁻¹ * (x i - x j - c)) :=
    fun s x hx i j hi => ⟨fun hj => by simp [ℓ, pr, hi, hj, hσ, hx],
      fun hj => by simp [ℓ, pr, hi, hj, hσ, hx]⟩
  have hgt : ∀ s ∈ T.complex.faces, ∀ x : Fin T.numVertices → ℝ, ∑ i, x i = 1 →
      (∀ p, 0 < ℓ s p x) → ∀ i ∈ s, ∀ j, (j ∈ s → x j - x i < c) ∧ (j ∉ s → c < x i - x j) :=
    fun s hs x hx h i hi j => ⟨fun hj => by
      have := h (i, j)
      rw [(hval s x hx i j hi).1 hj, mul_pos_iff_of_pos_left (inv_pos.2 hc)] at this
      linarith, fun hj => by
      have := h (i, j)
      rw [(hval s x hx i j hi).2 hj,
        mul_pos_iff_of_pos_left (inv_pos.2 (sub_pos.2 (hcard s hs).2))] at this
      linarith⟩
  have hp : ∀ s ∈ T.complex.faces, ∀ x : Fin T.numVertices → ℝ, ∑ i, x i = 1 →
      (∀ p, 0 < ℓ s p x) → ∀ i ∈ s, 0 < x i := fun s hs x hx h i hi => by
    have hle : ∀ j, x j ≤ x i + c := fun j => by
      by_cases hj : j ∈ s
      · linarith [(hgt s hs x hx h i hi j).1 hj]
      · linarith [(hgt s hs x hx h i hi j).2 hj]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle j
    rw [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    by_contra h0
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h0) (Nat.cast_nonneg (α := ℝ) T.numVertices)]
  refine ⟨fun s => T.homeo '' {x | ∀ p, 0 < ℓ s p x}, fun s => T.homeo '' {x | ∀ p, θ ≤ ℓ s p x},
    fun s hs => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨h0, hcs⟩ := hcard s hs
    have hd : 0 < (s.card : ℝ)⁻¹ - c := sub_pos.2 hcs
    obtain ⟨i₀, hi₀⟩ := (T.complex.isRelLowerSet_faces hs).1
    have : Nonempty (Fin T.numVertices) := ⟨i₀⟩
    have hb := (simplexBarycentre_mem_closedSimplex ⟨i₀, hi₀⟩).1.2
    have h1ℓ : ∀ k, ℓ s k (simplexBarycentre s) = 1 := fun p => by
      obtain ⟨i, j⟩ := p
      by_cases hi : i ∈ s
      · by_cases hj : j ∈ s
        · rw [(hval s _ hb i j hi).1 hj]; simp [simplexBarycentre, hi, hj, hc.ne']
        · rw [(hval s _ hb i j hi).2 hj]; simp [simplexBarycentre, hi, hj, hd.ne']
      · simpa [ℓ, hi, hσ] using hb
    have hmaxℓ : ∀ x ∈ stdSimplex ℝ _, (∀ k, 1 ≤ ℓ s k x) → x = simplexBarycentre s :=
      fun x hx h => eq_simplexBarycentre ⟨i₀, hi₀⟩ hx fun i hi => by
        have hin : ∀ j ∈ s, x j ≤ x i := fun j hj => by
          have := h (i, j)
          rw [(hval s x hx.2 i j hi).1 hj, le_inv_mul_iff₀ hc] at this
          linarith
        have hout : ∀ j ∉ s, x j + (s.card : ℝ)⁻¹ ≤ x i := fun j hj => by
          have := h (i, j)
          rw [(hval s x hx.2 i j hi).2 hj, le_inv_mul_iff₀ hd] at this
          linarith
        by_cases hall : ∀ j, j ∈ s
        · have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hin j (hall j)
          rw [hx.2, Finset.sum_const, nsmul_eq_mul, ← Finset.eq_univ_of_forall hall] at this
          rwa [inv_le_iff_one_le_mul₀' h0]
        · push Not at hall
          obtain ⟨j, hj⟩ := hall
          linarith [hout j hj, hx.1 j]
    have hposℓ : ∀ x : Fin T.numVertices → ℝ, ∑ i, x i = 1 → (∀ j ∉ s, 0 ≤ x j) →
        (∀ k, 0 < ℓ s k x) → ∀ i ∈ s, 0 < x i :=
      fun x hx _ h => hp s hs x hx h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := T.region_of_linearMaps (n := n) hn hs (ℓ s) h1ℓ hmaxℓ
      hposℓ hθ ((min_le_right _ _).trans_lt (by norm_num))
    refine ⟨h1, h2, h3, h4, h5, h6, h7, image_mono fun x h i hi => ?_,
      T.exists_region_notMem (n := n) hn hs (ℓ s) h1ℓ hmaxℓ hposℓ hθ
        ((min_le_right _ _).trans_lt (by norm_num))⟩
    obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 x.2
    exact ⟨hp s hs _ hr.1.2 h i hi, fun j hj => by linarith [(hgt s hs _ hr.1.2 h i hi j).2 hj]⟩
  · intro s hs r hr hsr
    rw [Function.onFun, disjoint_image_iff T.homeo.injective, Set.disjoint_left]
    intro x hs' hr'
    obtain ⟨t, -, ht⟩ := mem_iUnion₂.1 x.2
    have key : ∀ {s r : Finset (Fin T.numVertices)}, s ∈ T.complex.faces → r ∈ T.complex.faces →
        (∀ p, 0 < ℓ s p x.1) → (∀ p, 0 < ℓ r p x.1) → r ⊆ s := fun {s r} hs hr hs' hr' j hj => by
      by_contra hjs
      obtain ⟨i, hi⟩ := (T.complex.isRelLowerSet_faces hs).1
      have h1 := (hgt s hs _ ht.1.2 hs' i hi j).2 hjs
      by_cases hir : i ∈ r
      · linarith [(hgt r hr _ ht.1.2 hr' j hj i).1 hir]
      · linarith [(hgt r hr _ ht.1.2 hr' j hj i).2 hir]
    exact hsr ((key hr hs hr' hs').antisymm (key hs hr hs' hr'))
  · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
    obtain ⟨i₀, hi₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxt.1.2.trans_ne one_ne_zero)
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (x : Fin T.numVertices → ℝ) ⟨i₀, hi₀⟩
    set s := Finset.univ.filter fun i => (x : Fin T.numVertices → ℝ) i = (x : _ → ℝ) m
    have hmax : ∀ i ∈ s, ∀ j, (x : Fin T.numVertices → ℝ) j ≤ (x : _ → ℝ) i := fun i hi j =>
      (hm j (Finset.mem_univ j)).trans_eq (Finset.mem_filter.1 hi).2.symm
    have hm0 : (x : Fin T.numVertices → ℝ) m ≠ 0 := fun h => by
      have := Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) => (hm j (Finset.mem_univ j)).trans_eq h
      linarith [hxt.1.2]
    have hst : s ⊆ t := fun i hi => by
      by_contra h
      exact hm0 ((Finset.mem_filter.1 hi).2.symm.trans (hxt.2 i h))
    have hs : s ∈ T.complex.faces :=
      (T.complex.isRelLowerSet_faces ht).2 hst ⟨m, by simp [s]⟩
    refine ⟨s, hs, fun i => ⟨hmax i, fun h => Finset.mem_filter.2
      ⟨Finset.mem_univ i, (hm i (Finset.mem_univ i)).antisymm (h m)⟩⟩,
      mem_image_of_mem _ fun p => ?_⟩
    obtain ⟨i, j⟩ := p
    obtain ⟨h0, hcs⟩ := hcard s hs
    have hθ1 : θ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · rw [(hval s _ hxt.1.2 i j hi).1 hj, (Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2,
          sub_self, sub_zero, inv_mul_cancel₀ hc.ne']
        exact hθ1
      · have hlt : (x : Fin T.numVertices → ℝ) j < (x : _ → ℝ) i :=
          (hmax i hi j).lt_of_ne fun e => hj (Finset.mem_filter.2
            ⟨Finset.mem_univ j, e.trans (Finset.mem_filter.1 hi).2⟩)
        have := hx i j (hmax i hi) hlt
        rw [(hval s _ hxt.1.2 i j hi).2 hj, le_inv_mul_iff₀ (sub_pos.2 hcs)]
        have hle : (s.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h0)
        nlinarith [min_le_left (δ - c) (1 / 2 : ℝ)]
    · simpa [ℓ, hi, hσ, hxt.1.2] using hθ1

end Triangulation

end Canon
