import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PL.GeneralPosition

/-!
# Faces in general position cross transversally

Two open faces with a common point, one with a vertex in general position, span the space. Where
their directions meet in one line, the closed faces meet near the point in that line, or in one
ray of it when one of the open faces is a facet of its closed face.

## Main results

* `Canon.affineSpan_erase_union_eq_top`
* `Canon.finrank_inf_vectorSpan_add`
* `Canon.exists_ray_of_transversal`
* `Canon.exists_line_of_transversal`
-/

open Set Module
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {P s s' t : Finset E} {a x y : E}

/-- A vertex in general position of one of two meeting open faces makes the other vertices of
both span the space. -/
theorem affineSpan_erase_union_eq_top [FiniteDimensional ℝ E]
    (hgen : ∀ A ⊆ P, a ∉ A → A.card ≤ finrank ℝ E → a ∉ affineSpan ℝ (A : Set E))
    (hs : s ⊆ P) (ht : t ⊆ P) (ha : a ∈ s) (hat : a ∉ t) (hxs : x ∈ openFace s)
    (hxt : x ∈ openFace t) : affineSpan ℝ (↑(s.erase a ∪ t) : Set E) = ⊤ := by
  have hS : a ∈ affineSpan ℝ (↑(s.erase a ∪ t) : Set E) := by
    by_contra hout
    obtain ⟨w, hw, hw₁, hwx⟩ := hxs
    obtain ⟨v, -, hv₁, hvx⟩ := hxt
    refine (hw a ha).ne' (weight_eq_zero_of_generalPosition (f := id) (P := s ∪ t)
      (n := s.card + t.card) (fun A hA haA _ hmem => hout ?_) Finset.subset_union_left
      Finset.subset_union_right (Nat.le_succ _) ha hat hw₁ hv₁ (hwx.trans hvx.symm))
    rw [image_id] at hmem
    refine affineSpan_mono ℝ (fun z hz => ?_) hmem
    have hzs : z ∈ s ∪ t := hA hz
    have hne : z ≠ a := fun e => haA (e ▸ hz)
    simp only [Finset.mem_union] at hzs
    simp [hne, hzs]
  by_contra htop
  obtain ⟨b, hb, hbspan, hbind⟩ := exists_affineIndependent ℝ E (↑(s.erase a ∪ t) : Set E)
  lift b to Finset E using (Finset.finite_toSet _).subset hb
  have hbne : b.Nonempty := Finset.coe_nonempty.1
    ((affineSpan_nonempty ℝ).1 (by rw [hbspan]; exact ⟨a, hS⟩))
  refine hgen b (fun z hz => ?_) (fun h => ?_) ?_ (hbspan ▸ hS)
  · exact (Finset.union_subset ((Finset.erase_subset _ _).trans hs) ht) (hb hz)
  · have := hb h
    simp [hat] at this
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 hbne.card_pos
    have h := hbind.finrank_vectorSpan (n := n) (by simp [hn])
    have hr : range ((↑) : ↥(b : Set E) → E) = (b : Set E) := Subtype.range_coe
    rw [hr] at h
    have hlt : finrank ℝ (vectorSpan ℝ (b : Set E)) < finrank ℝ E := by
      refine Submodule.finrank_lt fun hd => htop ?_
      rw [← hbspan]
      exact (AffineSubspace.direction_eq_top_iff_of_nonempty
        ((affineSpan_nonempty ℝ).2 (Finset.coe_nonempty.2 hbne))).1
        (by rw [direction_affineSpan, hd])
    omega

omit [DecidableEq E] in
/-- Points which span the space are more than its dimension. -/
theorem finrank_lt_card_of_affineSpan_eq_top [FiniteDimensional ℝ E]
    (h : affineSpan ℝ (s : Set E) = ⊤) : finrank ℝ E < s.card := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
  · refine h0 ▸ Finset.card_pos.2 (Finset.coe_nonempty.1 ((affineSpan_nonempty ℝ).1 ?_))
    rw [h]
    exact univ_nonempty
  · refine not_le.1 fun hle => affineSpan_image_ne_top id s hle h0 ?_
    rwa [image_id]

/-- The direction of a simplex through a common point: with a point in each of two spanning
simplices, the dimensions of their directions add up to that of the space and that of the common
directions. -/
theorem finrank_inf_vectorSpan_add [FiniteDimensional ℝ E]
    (hxs : x ∈ affineSpan ℝ (s : Set E)) (hxt : x ∈ affineSpan ℝ (t : Set E))
    (htop : affineSpan ℝ (↑(s ∪ t) : Set E) = ⊤) :
    finrank ℝ ↥(vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E)) + finrank ℝ E =
      finrank ℝ (vectorSpan ℝ (s : Set E)) + finrank ℝ (vectorSpan ℝ (t : Set E)) := by
  rw [Finset.coe_union, AffineSubspace.span_union] at htop
  have h := congrArg AffineSubspace.direction htop
  rw [AffineSubspace.direction_top, AffineSubspace.direction_sup hxs hxt,
    vsub_self, Submodule.span_zero_singleton, sup_bot_eq, direction_affineSpan,
    direction_affineSpan] at h
  have := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (s : Set E))
    (vectorSpan ℝ (t : Set E))
  rw [h, finrank_top] at this
  omega

omit [DecidableEq E] in
/-- A direction of a simplex written with weights of sum zero. -/
theorem exists_weights_of_mem_vectorSpan {u : E} (hu : u ∈ vectorSpan ℝ (s : Set E)) :
    ∃ d : E → ℝ, ∑ z ∈ s, d z = 0 ∧ ∑ z ∈ s, d z • z = u := by
  rw [vectorSpan_def] at hu
  refine Submodule.span_induction (fun v hv => ?_) ?_ ?_ ?_ hu
  · classical
    obtain ⟨p, hp, q, hq, rfl⟩ := hv
    exact ⟨fun z => (if z = p then 1 else 0) - if z = q then 1 else 0,
      by simp [Finset.sum_sub_distrib, Finset.mem_coe.1 hp, Finset.mem_coe.1 hq],
      by simp [sub_smul, Finset.sum_sub_distrib, Finset.mem_coe.1 hp, Finset.mem_coe.1 hq]⟩
  · exact ⟨0, by simp, by simp⟩
  · rintro _ _ - - ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩
    exact ⟨d + d', by simp [Finset.sum_add_distrib, hd, hd'],
      by simp [add_smul, Finset.sum_add_distrib]⟩
  · rintro c _ - ⟨d, hd, rfl⟩
    exact ⟨c • d, by simp [← Finset.mul_sum, hd], by simp [mul_smul, Finset.smul_sum]⟩

/-- From a point of an open face one moves a little along a direction with non-negative weights
on the other vertices and stays in the closed face. -/
theorem eventually_add_smul_mem_convexHull (hxs : x ∈ openFace s) (hss : s ⊆ s') {d : E → ℝ}
    (hd : ∑ z ∈ s', d z = 0) (hout : ∀ z ∈ s', z ∉ s → 0 ≤ d z) :
    ∀ᶠ e in 𝓝[≥] (0 : ℝ), x + e • ∑ z ∈ s', d z • z ∈ convexHull ℝ (s' : Set E) := by
  obtain ⟨w, hw, hw₁, hwx⟩ := hxs
  have hpos : ∀ᶠ e in 𝓝[≥] (0 : ℝ), ∀ z ∈ s, 0 ≤ w z + e * d z := by
    rw [Finset.eventually_all]
    intro z hz
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    refine ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)).eventually
      (eventually_ge_nhds ?_)
    simpa using hw z hz
  filter_upwards [hpos, self_mem_nhdsWithin] with e he (he0 : 0 ≤ e)
  refine Finset.mem_convexHull'.2
    ⟨fun z => (if z ∈ s then w z else 0) + e * d z, fun z hz => ?_, ?_, ?_⟩
  · by_cases hzs : z ∈ s
    · simpa [hzs] using he z hzs
    · simpa [hzs] using mul_nonneg he0 (hout z hz hzs)
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hd, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hss, hw₁]
  · simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 hss, hwx]

/-- A point of a closed simplex gives non-negative weight on a vertex off the face of a given
point, hence also the direction towards it does. -/
theorem nonneg_of_add_smul_mem_convexHull (hs : AffineIndependent ℝ ((↑) : s' → E))
    (hxs : x ∈ openFace s) (hss : s ⊆ s') {d : E → ℝ} (hd : ∑ z ∈ s', d z = 0) {e : ℝ}
    (hy : x + e • ∑ z ∈ s', d z • z ∈ convexHull ℝ (s' : Set E)) :
    ∀ z ∈ s', z ∉ s → 0 ≤ e * d z := by
  obtain ⟨w, hw, hw₁, hwx⟩ := hxs
  obtain ⟨v, hv, hv₁, hvy⟩ := Finset.mem_convexHull'.1 hy
  intro z hz hzs
  have := weights_unique hs (w := fun z => (if z ∈ s then w z else 0) + e * d z) (w' := v)
    (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hd, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hss, hw₁, hv₁])
    (by simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 hss, hwx, hvy]) z hz
  simpa [hzs, ← this] using hv z hz

/-- Where a simplex crosses an open face transversally in a point, it crosses each closed face of
one dimension more in a ray. -/
theorem exists_ray_of_transversal (ht : AffineIndependent ℝ ((↑) : ↥(insert a t) → E))
    (hat : a ∉ t) (hxs : x ∈ openFace s) (hxt : x ∈ openFace t)
    (hbot : vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) = ⊥)
    (hone : finrank ℝ ↥(vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (↑(insert a t) : Set E)) = 1) :
    ∃ u : E, u ≠ 0 ∧
      (∀ y ∈ convexHull ℝ (s : Set E) ∩ convexHull ℝ (↑(insert a t) : Set E),
        ∃ e : ℝ, 0 ≤ e ∧ y = x + e • u) ∧
      ∀ᶠ e in 𝓝[≥] (0 : ℝ),
        x + e • u ∈ convexHull ℝ (s : Set E) ∩ convexHull ℝ (↑(insert a t) : Set E) := by
  obtain ⟨⟨u₀, hu₀s, hu₀t⟩, hu₀ne, hu₀span⟩ := finrank_eq_one_iff'.1 hone
  obtain ⟨d₀, hd₀, hd₀u⟩ := exists_weights_of_mem_vectorSpan hu₀t
  have hp : d₀ a ≠ 0 := fun h => hu₀ne <| Subtype.ext <| by
    have hmem : u₀ ∈ vectorSpan ℝ (t : Set E) := by
      rw [Finset.sum_insert hat, h] at hd₀
      rw [Finset.sum_insert hat, h, zero_smul, zero_add] at hd₀u
      rw [zero_add] at hd₀
      rcases t.eq_empty_or_nonempty with rfl | ⟨p, hp'⟩
      · simp [← hd₀u]
      have : u₀ = ∑ z ∈ t, d₀ z • (z - p) := by
        simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hd₀, hd₀u]
      rw [this]
      exact Submodule.sum_mem _ fun z hz =>
        Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hz hp')
    exact (Submodule.mem_bot ℝ).1 (hbot ▸ Submodule.mem_inf.2 ⟨hu₀s, hmem⟩)
  set u := (d₀ a)⁻¹ • u₀ with hu
  let d : E → ℝ := (d₀ a)⁻¹ • d₀
  have hd : ∑ z ∈ insert a t, d z = 0 := by simp [d, ← Finset.mul_sum, hd₀]
  have hdu : ∑ z ∈ insert a t, d z • z = u := by
    simp [d, u, mul_smul, ← Finset.smul_sum, hd₀u]
  have hda : d a = 1 := by simp [d, inv_mul_cancel₀ hp]
  have hus : u ∈ vectorSpan ℝ (s : Set E) := Submodule.smul_mem _ _ hu₀s
  have hune : u ≠ 0 := smul_ne_zero (inv_ne_zero hp) fun h => hu₀ne (Subtype.ext h)
  refine ⟨u, hune, fun y hy => ?_, ?_⟩
  · have hts : t ⊆ insert a t := Finset.subset_insert _ _
    obtain ⟨c, hc⟩ := hu₀span ⟨y - x,
      sub_mem_vectorSpan_of_mem_convexHull hy.1 (openFace_subset_convexHull _ hxs),
      sub_mem_vectorSpan_of_mem_convexHull hy.2 (convexHull_mono (Finset.coe_subset.2 hts)
        (openFace_subset_convexHull _ hxt))⟩
    have hc' : c • u₀ = y - x := congrArg Subtype.val hc
    have hy' : y = x + (c * d₀ a) • u := by
      rw [hu, smul_smul, mul_assoc, mul_inv_cancel₀ hp, mul_one, hc', add_sub_cancel]
    refine ⟨c * d₀ a, ?_, hy'⟩
    simpa [hda] using nonneg_of_add_smul_mem_convexHull ht hxt hts hd
      (e := c * d₀ a) (by rw [hdu, ← hy']; exact hy.2) a (Finset.mem_insert_self _ _) hat
  · obtain ⟨ds, hds, hdsu⟩ := exists_weights_of_mem_vectorSpan hus
    filter_upwards [eventually_add_smul_mem_convexHull hxs subset_rfl hds
        (fun z hz hz' => absurd hz hz'),
      eventually_add_smul_mem_convexHull hxt (Finset.subset_insert a t) hd
        (fun z hz hz' => by
          rcases Finset.mem_insert.1 hz with rfl | hz
          · rw [hda]; exact zero_le_one
          · exact absurd hz hz')] with e h₁ h₂
    exact ⟨hdsu ▸ h₁, hdu ▸ h₂⟩

/-- Where two open faces cross transversally in a line, so do their closed faces, on both sides of
each of their common points. -/
theorem exists_line_of_transversal (hxs : x ∈ openFace s) (hxt : x ∈ openFace t)
    (hone : finrank ℝ ↥(vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E)) = 1) :
    ∃ u : E, u ≠ 0 ∧
      (∀ y ∈ convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E), ∃ e : ℝ, y = x + e • u) ∧
      ∀ᶠ e in 𝓝 (0 : ℝ), x + e • u ∈ convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) := by
  obtain ⟨⟨u, hus, hut⟩, hune, huspan⟩ := finrank_eq_one_iff'.1 hone
  refine ⟨u, fun h => hune (Subtype.ext h), fun y hy => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := huspan ⟨y - x,
      sub_mem_vectorSpan_of_mem_convexHull hy.1 (openFace_subset_convexHull _ hxs),
      sub_mem_vectorSpan_of_mem_convexHull hy.2 (openFace_subset_convexHull _ hxt)⟩
    exact ⟨c, by rw [show c • u = y - x from congrArg Subtype.val hc, add_sub_cancel]⟩
  · have side : ∀ {r : Finset E}, x ∈ openFace r → ∀ v ∈ vectorSpan ℝ (r : Set E),
        ∀ᶠ e in 𝓝[≥] (0 : ℝ), x + e • v ∈ convexHull ℝ (r : Set E) := fun {r} hr v hv => by
      obtain ⟨d, hd, hdv⟩ := exists_weights_of_mem_vectorSpan hv
      exact hdv ▸ eventually_add_smul_mem_convexHull hr subset_rfl hd
        fun z hz hz' => absurd hz hz'
    have hge := (side hxs u hus).and (side hxt u hut)
    have hle := (side hxs (-u) (neg_mem hus)).and (side hxt (-u) (neg_mem hut))
    rw [← nhdsLE_sup_nhdsGE (0 : ℝ), Filter.eventually_sup]
    refine ⟨?_, hge⟩
    have hneg : Filter.Tendsto Neg.neg (𝓝[≤] (0 : ℝ)) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun e (he : e ≤ 0) => neg_nonneg.2 he⟩
    exact (hneg.eventually hle).mono fun e he => by
      simpa only [Set.mem_inter_iff, neg_smul_neg] using he

end Canon
