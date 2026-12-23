/-
The pieces of a branched family over the necks and the outside of a cluster tree.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble
import Canon.Lemmas.StableMappingClass.Moduli.Compact.ClusterBody
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Summands
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Extension

/-!
# The pieces over necks and ends

At a member of a branched family where the cluster tree separates, the part over the neck below a
child with two or more points is a union of round annuli continuing the ends of the parent at that
child, and they are also the ends at infinity of the child, turned by roots of unity; the part
over the neck below a child with one point, and over the outside of the largest zone with the
poles, are unions of discs continuing the ends there.

## Main definitions

* `StableMappingClass.Moduli.Cluster.neckModulus`: the inner radius of a neck in the parameter of
  the parent's end.
* `StableMappingClass.Moduli.Cluster.IsSeparated`: the cluster tree separates at a member.

## Main results

* `StableMappingClass.Moduli.Cluster.eventually_isSeparated`
* `StableMappingClass.Moduli.IsBranchedFamily.exists_neck_pieces`,
  `StableMappingClass.Moduli.IsBranchedFamily.exists_leaf_pieces`,
  `StableMappingClass.Moduli.IsBranchedFamily.exists_root_pieces`,
  `StableMappingClass.Moduli.IsBranchedFamily.exists_child_match`.
-/

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace Cluster

variable {α : Type*} {m : ℕ} (l : Ultrafilter α) (z : Fin m → α → ℂ)

/-- The inner radius of the neck below `T`, in the parameter of the end of `S` at `T`. -/
def neckModulus (δ : ℝ) (S T : Finset (Fin m)) (D : α) : ℝ :=
  radius z T D / (δ ^ 2 * radius z S D)

/-- At `D` the bodies and necks of the cluster tree are disjoint and cover the largest zone, the
points are in the discs of their children, the radii are positive and the necks are long. -/
structure IsSeparated (δ : ℝ) (d : ℕ) (D : α) : Prop where
  /-- The bodies and necks cover the largest zone. -/
  cover : ∀ w ∈ zone z δ Finset.univ D, ∃ S, IsCluster l z S ∧ 1 < S.card ∧
    (w ∈ body l z δ S D ∨ ∃ T ∈ children l z S, w ∈ neck z δ S T D)
  /-- They lie in it and are disjoint. -/
  owner : ∀ S, IsCluster l z S → 1 < S.card → ∀ w,
    (w ∈ body l z δ S D ∨ ∃ T ∈ children l z S, w ∈ neck z δ S T D) →
    w ∈ zone z δ Finset.univ D ∧
      (∀ S', IsCluster l z S' → 1 < S'.card → (w ∈ body l z δ S' D ∨
        ∃ T ∈ children l z S', w ∈ neck z δ S' T D) → S' = S) ∧
      ∀ T ∈ children l z S, w ∈ disc z δ S T D → w ∉ body l z δ S D ∧
        ∀ T' ∈ children l z S, w ∈ disc z δ S T' D → T' = T
  /-- Where the points are. -/
  points : ∀ S, IsCluster l z S → 1 < S.card → ∀ i,
    (z i D ∈ zone z δ S D ↔ i ∈ S) ∧ (i ∈ S → z i D ∈ disc z δ S (child l z S i) D)
  /-- The radii are positive. -/
  radius_pos : ∀ S, IsCluster l z S → 1 < S.card → 0 < radius z S D
  /-- The necks are long. -/
  modulus_lt : ∀ S, IsCluster l z S → 1 < S.card → ∀ T ∈ children l z S,
    neckModulus z δ S T D < (1 / 16) ^ d

variable {l z}

/-- Eventually the cluster tree separates. -/
theorem eventually_isSeparated [NeZero m] (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    (hm : 1 < m) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖) (d : ℕ) :
    ∀ᶠ D in l, IsSeparated l z δ d D := by
  have hmod : ∀ S, IsCluster l z S → 1 < S.card → ∀ T ∈ children l z S,
      ∀ᶠ D in l, neckModulus z δ S T D < (1 / 16) ^ d := by
    intro S hS hcard T hT
    obtain ⟨hTc, hTS, -⟩ := isCluster_of_mem_children hz hS hcard hT
    have h := (hTc.tendsto_radius_div_radius hz hTS).div_const (δ ^ 2)
    rw [zero_div] at h
    filter_upwards [h.eventually_lt_const (show (0 : ℝ) < (1 / 16) ^ d by positivity)] with D hD
    rwa [neckModulus, mul_comm, ← div_div]
  have h1 : ∀ᶠ D in l, ∀ S, IsCluster l z S → 1 < S.card → 0 < radius z S D := by
    simp only [eventually_all]
    exact fun S _ hcard => eventually_radius_pos hz hcard
  have h2 : ∀ᶠ D in l, ∀ S, IsCluster l z S → 1 < S.card → ∀ T ∈ children l z S,
      neckModulus z δ S T D < (1 / 16) ^ d := by
    simp only [eventually_all]
    exact hmod
  filter_upwards [eventually_cells hz hm hδ hδ' hsep, eventually_points hz hδ hδ', h1, h2]
    with D ⟨hc, ho⟩ hp hr ht using ⟨hc, ho, hp, hr, ht⟩

/-- The center of one label is its point. -/
theorem center_singleton (i : Fin m) (D : α) : center z {i} D = z i D := by
  simp [center]

variable {δ : ℝ} {D : α} {S : Finset (Fin m)}

/-- The parameter of the end at a child is in the unit disc exactly on its disc. -/
theorem norm_endCoord_some_lt_iff (hδ : 0 < δ) (T : children l z S) (w : ℂ) :
    ‖endCoord (childCenter l z S D) δ (1 / δ) (some T) (coord z S D w)‖ < 1 ↔
      w ∈ disc z δ S T.1 D := by
  simp only [endCoord, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  rw [div_lt_one hδ]
  rfl

/-- The parameter of the end at infinity is on the punctured disc exactly outside the zone. -/
theorem endCoord_none_mem_ring_iff (hδ : 0 < δ) (w : ℂ) :
    endCoord (childCenter l z S D) δ (1 / δ) none (coord z S D w) ∈ ring 0 1 ↔
      w ∉ zone z δ S D := by
  simp only [endCoord, ring, mem_ofPred, zone, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (one_div_nonneg.2 hδ.le), not_le]
  constructor
  · rintro ⟨h0, h1⟩
    have hv : 0 < ‖coord z S D w‖ := by
      by_contra hv
      rw [le_antisymm (not_lt.1 hv) (norm_nonneg _), div_zero] at h0
      exact lt_irrefl _ h0
    exact (div_lt_one hv).1 h1
  · intro h
    have hv : 0 < ‖coord z S D w‖ := lt_trans (one_div_pos.2 hδ) h
    exact ⟨div_pos (one_div_pos.2 hδ) hv, (div_lt_one hv).2 h⟩

/-- The two parameters of a neck multiply to its modulus. -/
theorem endCoord_none_eq_div (hδ : 0 < δ) (hS : 0 < radius z S D) (T : children l z S)
    (hT : 0 < radius z T.1 D) (w : ℂ) :
    endCoord (childCenter l z T.1 D) δ (1 / δ) none (coord z T.1 D w) =
      (neckModulus z δ S T.1 D : ℂ) /
        endCoord (childCenter l z S D) δ (1 / δ) (some T) (coord z S D w) := by
  have hS' : (radius z S D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.ne'
  have hT' : (radius z T.1 D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  simp only [endCoord, childCenter, coord_sub]
  simp only [coord, neckModulus, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one]
  rcases eq_or_ne (w - center z T.1 D) 0 with h | h
  · simp [h]
  · field_simp

/-- The parameter of the end at a child is on the neck's annulus exactly on the neck. -/
theorem endCoord_some_mem_ring_iff (hδ : 0 < δ) (hS : 0 < radius z S D) (T : children l z S)
    (hcard : 1 < T.1.card) (hT : 0 < radius z T.1 D) (w : ℂ) :
    endCoord (childCenter l z S D) δ (1 / δ) (some T) (coord z S D w) ∈
        ring (neckModulus z δ S T.1 D) 1 ↔ w ∈ neck z δ S T.1 D := by
  have ht : 0 < neckModulus z δ S T.1 D := div_pos hT (by positivity)
  have hprod := endCoord_none_eq_div hδ hS T hT w
  have hout := endCoord_none_mem_ring_iff (l := l) (S := T.1) (D := D) (z := z) hδ w
  set G := endCoord (childCenter l z S D) δ (1 / δ) (some T) (coord z S D w)
  rw [hprod] at hout
  simp only [ring, mem_ofPred, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le] at hout
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨(norm_endCoord_some_lt_iff hδ T w).1 h1, fun _ => hout.1 ⟨?_, ?_⟩⟩
    · exact div_pos ht (ht.trans h0)
    · exact (div_lt_one (ht.trans h0)).2 h0
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := hout.2 (h2 hcard)
    have hG : 0 < ‖G‖ := by
      by_contra hG
      rw [le_antisymm (not_lt.1 hG) (norm_nonneg _), div_zero] at h3
      exact lt_irrefl _ h3
    exact ⟨(div_lt_one hG).1 h4, (norm_endCoord_some_lt_iff hδ T w).2 h1⟩

/-- The only moving point of a neck is that of a child with one label, at its center. -/
theorem IsSeparated.eq_singleton_of_mem_neck [NeZero m]
    (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D) (hm : 1 < m) {d : ℕ}
    (hD : IsSeparated l z δ d D) (hS : IsCluster l z S) (hcard : 1 < S.card) {T : Finset (Fin m)}
    (hT : T ∈ children l z S) {i : Fin m} (h : z i D ∈ neck z δ S T D) : T = {i} := by
  obtain ⟨S', hS', hcard', hi'⟩ := exists_mem_children hz (isCluster_singleton (z := z) (l := l) i)
    fun he => by
      have := congrArg Finset.card he
      simp at this
      omega
  have hii : i ∈ S' := (isCluster_of_mem_children hz hS' hcard' hi').2.1.subset
    (Finset.mem_singleton_self i)
  have hdisc : z i D ∈ disc z δ S' {i} D := by
    rw [← (isCluster_of_mem_children hz hS' hcard' hi').2.2 i (Finset.mem_singleton_self i)]
    exact (hD.points S' hS' hcard' i).2 hii
  have h' : z i D ∈ neck z δ S' {i} D := ⟨hdisc, fun h1 => by simp at h1⟩
  obtain ⟨-, huniq, hch⟩ := hD.owner S hS hcard (z i D) (Or.inr ⟨T, hT, h⟩)
  obtain rfl := huniq S' hS' hcard' (Or.inr ⟨_, hi', h'⟩)
  exact (hch {i} hi' hdisc).2 T hT h.1

end Cluster

variable {α : Type*} {g n m : ℕ} {D : α → StableNodalCurve g n} {f : ∀ a, (D a).carrier → ℂ}
  {P : ∀ a, Finset (D a).carrier} {z : Fin m → α → ℂ} {d : ℕ} {l : Ultrafilter α} {δ : ℝ}
  {S : Finset (Fin m)} {a : α} {X : Type*} [TopologicalSpace X] {M : ℕ}
  {o : Fin M → Option (Cluster.children l z S)} {k : Fin M → ℕ}
  {e : Fin M → OpenPartialHomeomorph X ℂ} {h : X → offFinset (P a)}

open Cluster

/-- The part over a compact set of the plane, off the poles, is compact. -/
theorem IsBranchedFamily.isCompact_preimage (hf : IsBranchedFamily D f P z d) (a : α) {K : Set ℂ}
    (hK : IsCompact K) : IsCompact ((P a : Set (D a).carrier)ᶜ ∩ f a ⁻¹' K) :=
  have := (D a).compactSpace
  isCompact_compl_inter_preimage (hf.mdifferentiableAt a) (hf.order_neg a) hK

/-- A finite set is no neighbourhood. -/
theorem notMem_nhds_of_finite {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {s : Set Y}
    (hs : s.Finite) (y : Y) : s ∉ 𝓝 y := fun h => by
  have h' := (chartAt ℂ y).image_mem_nhds (mem_chart_source ℂ y) h
  exact infinite_of_mem_nhds _ h' (hs.image _)

/-- **The ends of a body at one label, in its parameter.**  They fill the points off the poles
with parameter between the cut and one. -/
theorem IsBranchedFamily.end_fills (hf : IsBranchedFamily D f P z d) (hδ : 0 < δ)
    (hb : IsBodyMap (childCenter l z S a) δ (1 / δ) (bodyRadius d) d o k e
      (fun x : offFinset (P a) => coord z S a (f a x)) h)
    (hk : ∀ b, 0 < k b) (he : ∀ b, (e b).target = ball 0 1)
    (hed : Pairwise (Disjoint on fun b => (e b).source))
    (hsum : ∀ c, ∑ b with o b = c, k b = d) (c : Option (children l z S)) :
    let t₀ := bodyRadius d
    let G : (D a).carrier → ℂ := fun y =>
      endCoord (childCenter l z S a) δ (1 / δ) c (coord z S a (f a y))
    let β : {b // o b = c} → ℂ → (D a).carrier := fun b u => (h ((e b.1).symm u) : (D a).carrier)
    (∀ b, ∀ u ∈ ring (t₀ ^ ((k b.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k b.1 : ℝ)⁻¹)),
      β b u ∉ P a ∧ G (β b u) = u ^ k b.1) ∧
    (∀ b, ContinuousOn (β b) (ring (t₀ ^ ((k b.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k b.1 : ℝ)⁻¹)))) ∧
    (∀ b, InjOn (β b) (ring (t₀ ^ ((k b.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k b.1 : ℝ)⁻¹)))) ∧
    Pairwise (Disjoint on fun b =>
      β b '' ring (t₀ ^ ((k b.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k b.1 : ℝ)⁻¹))) ∧
    (∀ b, IsOpen (β b '' ring (t₀ ^ ((k b.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k b.1 : ℝ)⁻¹)))) ∧
    ∀ y, (∃ b, y ∈ β b '' ring (t₀ ^ ((k b.1 : ℝ)⁻¹)) ((1 : ℝ) ^ ((k b.1 : ℝ)⁻¹))) ↔
      y ∉ P a ∧ G y ∈ ring t₀ 1 := by
  classical
  intro t₀ G β
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb.end_fills hδ.ne' (one_div_pos.2 hδ).ne'
    (bodyRadius_mem hf.pos).1.le hk he hed hsum
    (i := (Subtype.val : offFinset (P a) → (D a).carrier))
    (offFinset (P a)).2.isOpenEmbedding_subtypeVal c
  refine ⟨fun b u hu => ⟨(h ((e b.1).symm u)).2, h1 b u hu⟩, h2, h3, h4, h5,
    fun y => (h6 y).trans ⟨?_, fun hy => ⟨⟨y, hy.1⟩, rfl, hy.2⟩⟩⟩
  rintro ⟨x, rfl, hx⟩
  exact ⟨x.2, hx⟩

/-- An almost conformal end reaches down to a quarter. -/
theorem mem_ring_bodyRadius {k d : ℕ} (hk : 0 < k) (hkd : k ≤ d) {u : ℂ}
    (hu : u ∈ ring (1 / 4) 1) : u ∈ ring (bodyRadius d ^ ((k : ℝ)⁻¹)) 1 := by
  refine ⟨?_, hu.2⟩
  have h := bodyRadius_lt_pow hk hkd hu.1
  have ht : 0 ≤ bodyRadius d := (pow_pos (by norm_num) _).le
  have hs : (bodyRadius d ^ ((k : ℝ)⁻¹)) ^ k = bodyRadius d :=
    Real.rpow_inv_natCast_pow ht hk.ne'
  exact lt_of_pow_lt_pow_left₀ k (norm_nonneg u) (hs.symm ▸ h)

variable [NeZero m]

/-- **The pieces over a neck** below a child with two or more points. -/
theorem IsBranchedFamily.exists_neck_pieces (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) (hδ : 0 < δ)
    (hD : IsSeparated l z δ d a) (hS : IsCluster l z S) (hcard : 1 < S.card)
    (hb : IsBodyMap (childCenter l z S a) δ (1 / δ) (bodyRadius d) d o k e
      (fun x : offFinset (P a) => coord z S a (f a x)) h)
    (hk : ∀ b, 0 < k b ∧ k b ≤ d) (he : ∀ b, (e b).target = ball 0 1)
    (hed : Pairwise (Disjoint on fun b => (e b).source))
    (hsum : ∀ c, ∑ b with o b = c, k b = d) (T : children l z S) (hT : 1 < T.1.card) :
    ∃ Γ : {b // o b = some T} → ℂ → (D a).carrier,
      (∀ b, ∀ u ∈ ring (neckModulus z δ S T.1 a ^ ((k b.1 : ℝ)⁻¹)) 1,
        endCoord (childCenter l z S a) δ (1 / δ) (some T) (coord z S a (f a (Γ b u))) =
          u ^ k b.1) ∧
      (∀ b, ∀ u ∈ ring (neckModulus z δ S T.1 a ^ ((k b.1 : ℝ)⁻¹)) 1,
        IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Γ b) u) ∧
      (∀ b, InjOn (Γ b) (ring (neckModulus z δ S T.1 a ^ ((k b.1 : ℝ)⁻¹)) 1)) ∧
      Pairwise (Disjoint on fun b =>
        Γ b '' ring (neckModulus z δ S T.1 a ^ ((k b.1 : ℝ)⁻¹)) 1) ∧
      ⋃ b, Γ b '' ring (neckModulus z δ S T.1 a ^ ((k b.1 : ℝ)⁻¹)) 1 =
        {y | y ∉ P a ∧ f a y ∈ neck z δ S T.1 a} ∧
      ∀ b, ∀ u ∈ ring (1 / 4) 1, (h ((e b.1).symm u) : (D a).carrier) = Γ b u := by
  obtain ⟨hTc, -, -⟩ := isCluster_of_mem_children hz hS hcard T.2
  have hrS := hD.radius_pos S hS hcard
  have hrT := hD.radius_pos T.1 hTc hT
  set t := neckModulus z δ S T.1 a
  have ht : 0 < t := div_pos hrT (by positivity)
  have ht16 : t < (1 / 16) ^ d := hD.modulus_lt S hS hcard T.1 T.2
  have htt : t ≤ bodyRadius d := ht16.le.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
  set ψ : ℂ → ℂ := fun w => endCoord (childCenter l z S a) δ (1 / δ) (some T) (coord z S a w)
  set G : (D a).carrier → ℂ := fun y => ψ (f a y)
  have hψ : ∀ w, ψ w = (w - center z S a - childCenter l z S a T * (radius z S a : ℂ)) /
      ((δ : ℂ) * (radius z S a : ℂ)) := fun w => by
    have h1 : (radius z S a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrS.ne'
    simp only [ψ, endCoord, coord]
    field_simp
  have hneck : ∀ w, ψ w ∈ ring t 1 ↔ w ∈ neck z δ S T.1 a :=
    endCoord_some_mem_ring_iff hδ hrS T hT hrT
  have hreg : ∀ x ∈ ((P a : Set (D a).carrier))ᶜ, G x ∈ ring t 1 →
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω G x := by
    intro x hx hxG
    refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (hf.regular a x hx ?_)
      (isLocalDiffeomorphAt_of_deriv_ne_zero (h := ψ) ?_ ?_)
    · rintro ⟨i, hi : z i a = f a x⟩
      have h1 := hD.eq_singleton_of_mem_neck hz hm hS hcard T.2 (hi ▸ (hneck _).1 hxG)
      rw [h1] at hT
      simp at hT
    · rw [funext hψ]
      exact Eventually.of_forall fun v =>
        ((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const).div_const _
    · rw [funext hψ]
      simp [hδ.ne', hrS.ne']
  have hK : ∀ K ⊆ ring t 1, IsCompact K →
      IsCompact ((P a : Set (D a).carrier)ᶜ ∩ G ⁻¹' K) := by
    intro K _ hKc
    have := hf.isCompact_preimage a (hKc.image (f := fun v : ℂ =>
      center z S a + childCenter l z S a T * (radius z S a : ℂ) +
        (δ : ℂ) * (radius z S a : ℂ) * v) (by fun_prop))
    convert this using 1
    ext y
    simp only [mem_inter_iff, mem_preimage, G, hψ, mem_image]
    refine and_congr_right fun _ => ⟨fun hy => ⟨_, hy, ?_⟩, ?_⟩
    · rw [mul_div_cancel₀ _ (by simp [hδ.ne', hrS.ne'])]
      ring
    · rintro ⟨v, hv, hvy⟩
      convert hv
      rw [← hvy, div_eq_iff (by simp [hδ.ne', hrS.ne'])]
      ring
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    hf.end_fills hδ hb (fun b => (hk b).1) he hed hsum (some T)
  obtain ⟨Γ, hΓG, hΓd, hΓi, hΓdisj, hΓU, hΓh⟩ := exists_end_annuli (Y := (D a).carrier) (G := G)
    (S := (P a : Set (D a).carrier)ᶜ) (offFinset (P a)).2 ht.le htt
    (bodyRadius_mem hf.pos).2 hreg hK (κ := fun b : {b // o b = some T} => k b.1)
    (fun b => (hk b.1).1) h2 (fun b u hu => (h1 b u hu).2) h3 h4 h5 h6
  refine ⟨Γ, hΓG, hΓd, hΓi, hΓdisj, hΓU.trans ?_, fun b u hu =>
    hΓh b u (mem_ring_bodyRadius (hk b.1).1 (hk b.1).2 hu)⟩
  ext y
  exact and_congr_right fun _ => hneck (f a y)

/-- **The pieces over the disc of a child with one point.** -/
theorem IsBranchedFamily.exists_leaf_pieces (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) (hδ : 0 < δ)
    (hD : IsSeparated l z δ d a) (hS : IsCluster l z S) (hcard : 1 < S.card)
    (hb : IsBodyMap (childCenter l z S a) δ (1 / δ) (bodyRadius d) d o k e
      (fun x : offFinset (P a) => coord z S a (f a x)) h)
    (hk : ∀ b, 0 < k b ∧ k b ≤ d) (he : ∀ b, (e b).target = ball 0 1)
    (hed : Pairwise (Disjoint on fun b => (e b).source))
    (hsum : ∀ c, ∑ b with o b = c, k b = d) (T : children l z S) (hT : T.1.card ≤ 1) :
    ∃ Γ : {b // o b = some T} → ℂ → (D a).carrier,
      (∀ b, ∀ u ∈ ball (0 : ℂ) 1,
        endCoord (childCenter l z S a) δ (1 / δ) (some T) (coord z S a (f a (Γ b u))) =
          u ^ k b.1) ∧
      (∀ b, ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Γ b) u) ∧
      (∀ b, InjOn (Γ b) (ball 0 1)) ∧
      Pairwise (Disjoint on fun b => Γ b '' ball 0 1) ∧
      ⋃ b, Γ b '' ball 0 1 = {y | y ∉ P a ∧ f a y ∈ neck z δ S T.1 a} ∧
      ∀ b, ∀ u ∈ ring (1 / 4) 1, (h ((e b.1).symm u) : (D a).carrier) = Γ b u := by
  have hrS := hD.radius_pos S hS hcard
  set ψ : ℂ → ℂ := fun w => endCoord (childCenter l z S a) δ (1 / δ) (some T) (coord z S a w)
  set G : (D a).carrier → ℂ := fun y => ψ (f a y)
  have hψ : ∀ w, ψ w = (w - center z T.1 a) / ((δ : ℂ) * (radius z S a : ℂ)) := fun w => by
    simp only [ψ, endCoord, childCenter, coord_sub, div_div]
    rw [mul_comm]
  have hne' : (δ : ℂ) * (radius z S a : ℂ) ≠ 0 := by simp [hδ.ne', hrS.ne']
  have hneck : ∀ w, ‖ψ w‖ < 1 ↔ w ∈ neck z δ S T.1 a := fun w =>
    (norm_endCoord_some_lt_iff hδ T w).trans
      ⟨fun h => ⟨h, fun h' => absurd h' (not_lt.2 hT)⟩, And.left⟩
  have hψd : ∀ w, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω ψ w := fun w => by
    refine isLocalDiffeomorphAt_of_deriv_ne_zero ?_ ?_
    · rw [funext hψ]
      exact Eventually.of_forall fun v => (contDiffAt_id.sub contDiffAt_const).div_const _
    · rw [funext hψ]
      simp [hδ.ne', hrS.ne']
  have hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (P a : Set (D a).carrier)ᶜ := fun x hx =>
    (((hψd _).mdifferentiableAt (by simp)).comp x
      (hf.mdifferentiableAt a x hx)).mdifferentiableWithinAt
  have hreg : ∀ x ∈ ((P a : Set (D a).carrier))ᶜ, G x ∈ ring 0 1 →
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω G x := by
    intro x hx hxG
    refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (hf.regular a x hx ?_) (hψd _)
    rintro ⟨i, hi : z i a = f a x⟩
    have h1 := hD.eq_singleton_of_mem_neck hz hm hS hcard T.2 (hi ▸ (hneck _).1 hxG.2)
    have h2 : G x = 0 := by
      simp only [G, hψ]
      rw [h1, center_singleton, hi, sub_self, zero_div]
    have h3 := hxG.1
    rw [h2, norm_zero] at h3
    exact lt_irrefl _ h3
  have hne : ∀ x ∈ ((P a : Set (D a).carrier))ᶜ, G x = 0 → ¬∀ᶠ y in 𝓝 x, G y = G x := by
    refine fun x hx _ hc => hf.not_const a x hx (hc.mono fun y hy => ?_)
    simp only [G, hψ] at hy
    exact sub_left_injective (div_left_inj' hne' |>.1 hy)
  have hK : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K →
      IsCompact ((P a : Set (D a).carrier)ᶜ ∩ G ⁻¹' K) := by
    intro K _ hKc
    have := hf.isCompact_preimage a (hKc.image (f := fun v : ℂ =>
      center z T.1 a + (δ : ℂ) * (radius z S a : ℂ) * v) (by fun_prop))
    convert this using 1
    ext y
    simp only [mem_inter_iff, mem_preimage, G, hψ, mem_image]
    refine and_congr_right fun _ => ⟨fun hy => ⟨_, hy, ?_⟩, ?_⟩
    · rw [mul_div_cancel₀ _ hne']
      ring
    · rintro ⟨v, hv, hvy⟩
      convert hv
      rw [← hvy, div_eq_iff hne']
      ring
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    hf.end_fills hδ hb (fun b => (hk b).1) he hed hsum (some T)
  have := (hf.nonempty a).elim fun p _ => (⟨p⟩ : Nonempty (D a).carrier)
  obtain ⟨Γ, hΓG, hΓd, hΓi, hΓdisj, hΓU, hΓh⟩ := exists_end_discs (Y := (D a).carrier) (G := G)
    (S := (P a : Set (D a).carrier)ᶜ) (offFinset (P a)).2 (bodyRadius_mem hf.pos).1.le
    (bodyRadius_mem hf.pos).2 hG hreg hne hK (κ := fun b : {b // o b = some T} => k b.1)
    (fun b => (hk b.1).1) h2 (fun b u hu => (h1 b u hu).2) h3 h4 h5 h6
  refine ⟨Γ, hΓG, hΓd, hΓi, hΓdisj, hΓU.trans ?_, fun b u hu =>
    hΓh b u (mem_ring_bodyRadius (hk b.1).1 (hk b.1).2 hu)⟩
  ext y
  exact and_congr_right fun _ => mem_ball_zero_iff.trans (hneck (f a y))

/-- **The pieces outside the largest zone**, with the poles. -/
theorem IsBranchedFamily.exists_root_pieces (hf : IsBranchedFamily D f P z d) (hm : 1 < m)
    (hδ : 0 < δ) (hD : IsSeparated l z δ d a) (hS : S = Finset.univ)
    (hb : IsBodyMap (childCenter l z S a) δ (1 / δ) (bodyRadius d) d o k e
      (fun x : offFinset (P a) => coord z S a (f a x)) h)
    (hk : ∀ b, 0 < k b ∧ k b ≤ d) (he : ∀ b, (e b).target = ball 0 1)
    (hed : Pairwise (Disjoint on fun b => (e b).source))
    (hsum : ∀ c, ∑ b with o b = c, k b = d) :
    ∃ Γ : {b // o b = none} → ℂ → (D a).carrier,
      (∀ b, Γ b 0 ∈ P a ∧ ∀ u ∈ ring 0 1, Γ b u ∉ P a ∧
        endCoord (childCenter l z S a) δ (1 / δ) none (coord z S a (f a (Γ b u))) =
          u ^ k b.1) ∧
      (∀ b, ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Γ b) u) ∧
      (∀ b, InjOn (Γ b) (ball 0 1)) ∧
      Pairwise (Disjoint on fun b => Γ b '' ball 0 1) ∧
      ⋃ b, Γ b '' ball 0 1 = {y | y ∈ P a ∨ f a y ∉ zone z δ S a} ∧
      ∀ b, ∀ u ∈ ring (1 / 4) 1, (h ((e b.1).symm u) : (D a).carrier) = Γ b u := by
  classical
  have hcard : 1 < S.card := by rw [hS, Finset.card_univ, Fintype.card_fin]; exact hm
  have hSc : IsCluster l z S := hS ▸ isCluster_univ
  have hrS := hD.radius_pos S hSc hcard
  set ψ : ℂ → ℂ := fun w => endCoord (childCenter l z S a) δ (1 / δ) none (coord z S a w)
  set G : (D a).carrier → ℂ := fun y => if y ∈ P a then 0 else ψ (f a y)
  have hR : ((1 / δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_div_pos.2 hδ).ne'
  have hψout : ∀ w, ψ w ∈ ring 0 1 ↔ w ∉ zone z δ S a := endCoord_none_mem_ring_iff hδ
  have hψd : ∀ w, coord z S a w ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω ψ w := fun w hw => by
    refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (isLocalDiffeomorphAt_of_deriv_ne_zero
      (h := coord z S a) (Eventually.of_forall fun v =>
        (contDiffAt_id.sub contDiffAt_const).div_const _) ?_)
      (isLocalDiffeomorphAt_const_div hR hw)
    change deriv (fun v => (v - center z S a) / (radius z S a : ℂ)) _ ≠ 0
    simp [hrS.ne']
  have hzone0 : ∀ w, w ∉ zone z δ S a → coord z S a w ≠ 0 := fun w hw h0 =>
    hw (show ‖coord z S a w‖ ≤ 1 / δ by rw [h0, norm_zero]; positivity)
  set V : Set (D a).carrier := {y | y ∈ P a ∨ f a y ∉ zone z δ S a}
  -- preimages of bounded parts of the coordinate
  have hpre : ∀ r : ℝ, IsCompact ((P a : Set (D a).carrier)ᶜ ∩
      f a ⁻¹' {w | ‖coord z S a w‖ ≤ r}) := fun r => by
    refine hf.isCompact_preimage a (Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by unfold coord; fun_prop) continuous_const)
      ((isBounded_iff_forall_norm_le.2 ⟨‖center z S a‖ + r * radius z S a, fun w hw => ?_⟩)))
    have h1 : ‖w - center z S a‖ ≤ r * radius z S a := by
      have := hw
      simp only [mem_ofPred, coord, norm_div, Complex.norm_real, Real.norm_of_nonneg hrS.le] at this
      rwa [div_le_iff₀ hrS] at this
    linarith [norm_le_insert' w (center z S a)]
  have hVo : IsOpen V := by
    have : V = ((P a : Set (D a).carrier)ᶜ ∩ f a ⁻¹' {w | ‖coord z S a w‖ ≤ 1 / δ})ᶜ := by
      ext y
      simp [V, zone, imp_iff_not_or]
    rw [this]
    exact (hpre _).isClosed.isOpen_compl
  have hGoff : ∀ x, x ∉ P a → G =ᶠ[𝓝 x] fun y => ψ (f a y) := fun x hx => by
    filter_upwards [(P a).finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact if_neg hy
  have hGc : ∀ p ∈ P a, ContinuousAt G p := fun p hp => by
    have h0 : G p = 0 := if_pos hp
    rw [ContinuousAt, h0]
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [(hpre (1 / δ / η)).isClosed.isOpen_compl.mem_nhds fun h => h.1 hp] with y hy
    rw [dist_zero_right]
    by_cases hyP : y ∈ P a
    · simpa [G, hyP] using hη
    · have h1 : 1 / δ / η < ‖coord z S a (f a y)‖ := not_le.1 fun h => hy ⟨hyP, h⟩
      have h2 : 0 < ‖coord z S a (f a y)‖ := lt_trans (by positivity) h1
      simp only [G, if_neg hyP, ψ, endCoord, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (one_div_nonneg.2 hδ.le)]
      rw [div_lt_iff₀ h2]
      rw [div_lt_iff₀ hη] at h1
      linarith [mul_comm η ‖coord z S a (f a y)‖]
  have hoff : ∀ x ∈ V, x ∉ P a → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x := fun x hx hxP =>
    (((hψd _ (hzone0 _ (hx.resolve_left hxP))).mdifferentiableAt (by simp)).comp x
      (hf.mdifferentiableAt a x hxP)).congr_of_eventuallyEq (hGoff x hxP)
  have hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G V := fun x hx => by
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    by_cases hxP : x ∈ P a
    · refine mdifferentiableAt_of_eventually (hGc x hxP) ?_
      filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hx), nhdsWithin_le_nhds
        ((((P a).finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds
          (fun h => h.2 rfl : x ∉ (P a : Set (D a).carrier) \ {x})), self_mem_nhdsWithin]
        with y hy hy' hyx
      exact hoff y hy fun hyP => hy' ⟨hyP, hyx⟩
    · exact hoff x hx hxP
  have hreg : ∀ x ∈ V, G x ∈ ring 0 1 → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω G x := by
    intro x hx hxG
    have hxP : x ∉ P a := fun h => by simp [G, h, ring] at hxG
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (hGoff x hxP).symm
    refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (hf.regular a x hxP ?_)
      (hψd _ (hzone0 _ (hx.resolve_left hxP)))
    rintro ⟨i, hi : z i a = f a x⟩
    exact (hx.resolve_left hxP) (hi ▸ ((hD.points S hSc hcard i).1.2 (hS ▸ Finset.mem_univ i)))
  have hne : ∀ x ∈ V, G x = 0 → ¬∀ᶠ y in 𝓝 x, G y = G x := by
    intro x hx hx0 hc
    refine notMem_nhds_of_finite (P a).finite_toSet x ?_
    filter_upwards [hc, hVo.mem_nhds hx] with y hy hyV
    by_contra hyP
    have h1 := (hψout _).2 (hyV.resolve_left hyP)
    rw [show ψ (f a y) = 0 from (if_neg hyP).symm.trans (hy.trans hx0)] at h1
    simp [ring] at h1
  have hK : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → IsCompact (V ∩ G ⁻¹' K) := by
    intro K hKb hKc
    have := (D a).compactSpace
    refine (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)).isCompact
    by_cases hxV : x ∈ V
    · have hcx : ContinuousAt G x := (hG x hxV).continuousWithinAt.continuousAt (hVo.mem_nhds hxV)
      filter_upwards [hcx.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds
        fun h => hx ⟨hxV, h⟩)] with y hy h using hy h.2
    · simp only [V, mem_ofPred, not_or, not_not] at hxV
      obtain ⟨hxP, hxz⟩ := hxV
      have hcx : ContinuousAt (fun y => coord z S a (f a y)) x :=
        ((continuous_id.sub continuous_const).div_const _).continuousAt.comp
          (hf.mdifferentiableAt a x hxP).continuousAt
      by_cases h0 : coord z S a (f a x) = 0
      · filter_upwards [hcx.norm.eventually_lt_const
          (show ‖coord z S a (f a x)‖ < 1 / δ by simpa [h0] using hδ),
          (P a).finite_toSet.isClosed.isOpen_compl.mem_nhds hxP] with y hy hyP h
        exact (h.1.resolve_left hyP) hy.le
      · have hxG : G x ∉ K := fun h => by
          have h1 := mem_ball_zero_iff.1 (hKb h)
          simp only [G, if_neg hxP, ψ, endCoord, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (one_div_nonneg.2 hδ.le)] at h1
          rw [div_lt_one (norm_pos_iff.2 h0)] at h1
          exact absurd hxz (not_le.2 h1)
        have hcG : ContinuousAt G x :=
          (((hψd _ h0).mdifferentiableAt (by simp)).comp x
            (hf.mdifferentiableAt a x hxP)).continuousAt.congr (hGoff x hxP).symm
        filter_upwards [hcG.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds hxG)]
          with y hy h using hy h.2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf.end_fills hδ hb (fun b => (hk b).1) he hed hsum none
  have := (hf.nonempty a).elim fun p _ => (⟨p⟩ : Nonempty (D a).carrier)
  obtain ⟨Γ, hΓG, hΓd, hΓi, hΓdisj, hΓU, hΓh⟩ := exists_end_discs (Y := (D a).carrier) (G := G)
    (S := V) hVo (bodyRadius_mem hf.pos).1.le (bodyRadius_mem hf.pos).2 hG hreg hne hK
    (κ := fun b : {b // o b = none} => k b.1) (fun b => (hk b.1).1) h2
    (fun b u hu => (if_neg (h1 b u hu).1).trans (h1 b u hu).2) h3 h4 h5
    (fun y => (h6 y).trans ⟨fun hy => ⟨Or.inr ((hψout _).1
      ⟨(bodyRadius_mem hf.pos).1.trans hy.2.1, hy.2.2⟩),
      by simpa only [G, if_neg hy.1] using hy.2⟩, fun hy => by
        have hyP : y ∉ P a := fun h => by
          have h1 := hy.2.1
          simp only [G, if_pos h, norm_zero] at h1
          linarith [(bodyRadius_mem hf.pos).1]
        exact ⟨hyP, by simpa only [G, if_neg hyP] using hy.2⟩⟩)
  have hmem : ∀ b, ∀ u ∈ ball (0 : ℂ) 1, Γ b u ∈ V := fun b u hu =>
    (hΓU.subset (mem_iUnion.2 ⟨b, mem_image_of_mem _ hu⟩)).1
  refine ⟨Γ, fun b => ⟨?_, fun u hu => ?_⟩, hΓd, hΓi, hΓdisj, hΓU.trans ?_, fun b u hu =>
    hΓh b u (mem_ring_bodyRadius (hk b.1).1 (hk b.1).2 hu)⟩
  · by_contra hP
    have h0 := hΓG b 0 (mem_ball_self one_pos)
    rw [zero_pow (hk b.1).1.ne'] at h0
    simp only [G, if_neg hP] at h0
    have h1 := (hψout _).2 ((hmem b 0 (mem_ball_self one_pos)).resolve_left hP)
    rw [h0] at h1
    simp [ring] at h1
  · have hg := hΓG b u (mem_ball_zero_iff.2 hu.2)
    have hP : Γ b u ∉ P a := fun h => by
      simp only [G, if_pos h] at hg
      exact pow_ne_zero _ (ne_zero_of_mem_ring le_rfl hu) hg.symm
    exact ⟨hP, by simpa only [G, if_neg hP] using hg⟩
  · refine Subset.antisymm inter_subset_left fun y hy => ⟨hy, mem_ball_zero_iff.2 ?_⟩
    by_cases hyP : y ∈ P a
    · simp [G, hyP]
    · simpa only [G, if_neg hyP] using ((hψout _).2 (hy.resolve_left hyP)).2

omit [NeZero m] in
/-- **The ends at infinity of a child are the pieces of its neck**, turned by roots of unity. -/
theorem IsBranchedFamily.exists_child_match (hf : IsBranchedFamily D f P z d) (hδ : 0 < δ)
    (hD : IsSeparated l z δ d a) (hS : IsCluster l z S) (hcard : 1 < S.card)
    (T : children l z S) (hT : 1 < T.1.card) (hTc : IsCluster l z T.1) {J : Type*} {κ : J → ℕ}
    (hκ : ∀ c, 0 < κ c) {Γ : J → ℂ → (D a).carrier}
    (hΓG : ∀ c, ∀ u ∈ ring (neckModulus z δ S T.1 a ^ ((κ c : ℝ)⁻¹)) 1,
      endCoord (childCenter l z S a) δ (1 / δ) (some T) (coord z S a (f a (Γ c u))) = u ^ κ c)
    (hΓd : ∀ c, ∀ u ∈ ring (neckModulus z δ S T.1 a ^ ((κ c : ℝ)⁻¹)) 1,
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Γ c) u)
    (hΓi : ∀ c, InjOn (Γ c) (ring (neckModulus z δ S T.1 a ^ ((κ c : ℝ)⁻¹)) 1))
    (hΓdisj : Pairwise (Disjoint on fun c =>
      Γ c '' ring (neckModulus z δ S T.1 a ^ ((κ c : ℝ)⁻¹)) 1))
    (hΓU : ⋃ c, Γ c '' ring (neckModulus z δ S T.1 a ^ ((κ c : ℝ)⁻¹)) 1 =
      {y | y ∉ P a ∧ f a y ∈ neck z δ S T.1 a})
    {X' : Type*} [TopologicalSpace X'] {M' : ℕ} {o' : Fin M' → Option (children l z T.1)}
    {k' : Fin M' → ℕ} {e' : Fin M' → OpenPartialHomeomorph X' ℂ} {h' : X' → offFinset (P a)}
    (hb : IsBodyMap (childCenter l z T.1 a) δ (1 / δ) (bodyRadius d) d o' k' e'
      (fun x : offFinset (P a) => coord z T.1 a (f a x)) h')
    (hk : ∀ b, 0 < k' b ∧ k' b ≤ d) (he : ∀ b, (e' b).target = ball 0 1)
    (hed : Pairwise (Disjoint on fun b => (e' b).source))
    (hsum : ∀ c, ∑ b with o' b = c, k' b = d) :
    ∃ π : {b // o' b = none} → J, Bijective π ∧ (∀ b, κ (π b) = k' b.1) ∧
      ∃ ξ : {b // o' b = none} → ℂ, (∀ b, ξ b ^ k' b.1 = 1) ∧
        ∀ b, ∀ w ∈ ring (1 / 4) 1, (h' ((e' b.1).symm w) : (D a).carrier) = Γ (π b)
          (((neckModulus z δ S T.1 a ^ ((κ (π b) : ℝ)⁻¹) : ℝ) : ℂ) / (ξ b * w)) := by
  have hrS := hD.radius_pos S hS hcard
  have hrT := hD.radius_pos T.1 hTc hT
  set t := neckModulus z δ S T.1 a
  have ht : 0 < t := div_pos hrT (by positivity)
  have htt : t ≤ bodyRadius d := (hD.modulus_lt S hS hcard T.1 T.2).le.trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
  set τ : J → ℝ := fun c => t ^ ((κ c : ℝ)⁻¹)
  have hτ : ∀ c, 0 < τ c ∧ τ c ^ κ c = t := fun c =>
    ⟨Real.rpow_pos_of_pos ht _, Real.rpow_inv_natCast_pow ht.le (hκ c).ne'⟩
  have hflip : ∀ c, ∀ v ∈ ring (τ c) 1, (τ c : ℂ) / v ∈ ring (τ c) 1 := fun c v hv => by
    have hv0 : 0 < ‖v‖ := (hτ c).1.trans hv.1
    simp only [ring, mem_ofPred, norm_div, Complex.norm_real, Real.norm_of_nonneg (hτ c).1.le]
    exact ⟨(lt_div_iff₀ hv0).2 (mul_lt_of_lt_one_right (hτ c).1 hv.2), (div_lt_one hv0).2 hv.1⟩
  have himg : ∀ c, (fun v => Γ c ((τ c : ℂ) / v)) '' ring (τ c) 1 = Γ c '' ring (τ c) 1 :=
    fun c => Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact mem_image_of_mem _ (hflip c v hv))
      (by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨(τ c : ℂ) / v, hflip c v hv,
          by simp only [div_div_cancel₀ (Complex.ofReal_ne_zero.2 (hτ c).1.ne')]⟩)
  set G' : (D a).carrier → ℂ := fun y =>
    endCoord (childCenter l z T.1 a) δ (1 / δ) none (coord z T.1 a (f a y))
  have hG' : ∀ y, G' y = (t : ℂ) /
      endCoord (childCenter l z S a) δ (1 / δ) (some T) (coord z S a (f a y)) := fun y =>
    endCoord_none_eq_div hδ hrS T hrT _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf.end_fills hδ hb (fun b => (hk b).1) he hed hsum none
  obtain ⟨π, hπ, hdeg, ξ, hξ, hmatch⟩ := exists_match (G := G')
    (V := (P a : Set (D a).carrier)ᶜ) (k := κ) (A := fun c v => Γ c ((τ c : ℂ) / v)) ht.le htt
    (bodyRadius_mem hf.pos).2 le_rfl hκ
    (fun c v hv => by
      rw [hG', hΓG c _ (hflip c v hv), div_pow]
      have : ((τ c : ℂ)) ^ κ c = (t : ℂ) := by exact_mod_cast (hτ c).2
      rw [this, div_div_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne')])
    (fun c v hv => IsLocalDiffeomorphAt.comp 𝓘(ℂ) _
      (isLocalDiffeomorphAt_const_div (Complex.ofReal_ne_zero.2 (hτ c).1.ne')
        (ne_zero_of_mem_ring (hτ c).1.le hv)) (hΓd c _ (hflip c v hv)))
    (fun c u hu v hv huv => inv_injective (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (hτ c).1.ne')
      (by simpa [div_eq_mul_inv] using hΓi c (hflip c u hu) (hflip c v hv) huv)))
    (fun i j hij => (hΓdisj hij).mono (himg i).le (himg j).le)
    (fun y hy => by
      refine ⟨fun hyP => (mem_iUnion.1 (hΓU.symm.subset ⟨hyP,
        (endCoord_some_mem_ring_iff hδ hrS T hT hrT _).1 ?_⟩)).imp fun c hc => (himg c).ge hc,
        fun ⟨c, hc⟩ => (hΓU.subset (mem_iUnion.2 ⟨c, (himg c).le hc⟩)).1⟩
      rw [hG'] at hy
      obtain ⟨hy1, hy2⟩ := hy
      set v := endCoord (childCenter l z S a) δ (1 / δ) (some T) (coord z S a (f a y))
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le] at hy1 hy2
      have hv : 0 < ‖v‖ := by
        by_contra hv
        rw [le_antisymm (not_lt.1 hv) (norm_nonneg _), div_zero] at hy1
        linarith [(bodyRadius_mem hf.pos).1]
      refine ⟨(div_lt_one hv).1 hy2, ?_⟩
      rw [lt_div_iff₀ hv] at hy1
      by_contra hv1
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hv1) (bodyRadius_mem hf.pos).1.le])
    (fun b : {b // o' b = none} => k' b.1) (fun b => (hk b.1).1)
    (fun b w => (h' ((e' b.1).symm w) : (D a).carrier))
    h2 (fun b u hu => (h1 b u hu).2) h3 h4 h5 (fun y => (h6 y).trans Iff.rfl)
  exact ⟨π, hπ, hdeg, ξ, hξ, fun b w hw => hmatch b w
    (by rw [Real.one_rpow]; exact mem_ring_bodyRadius (hk b.1).1 (hk b.1).2 hw)⟩

end StableMappingClass.Moduli
