import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Small displacements of simplices

A finite family of simplices is moved by a short displacement of the vertices. Simplices which
meet only in their common face go on doing so. Two simplices whose common points come from
distinct vertices fall apart when, on the common part of their faces, an affine function becomes
positive on the vertices of one and negative on those of the other.
-/

open Set Topology Filter

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*}

/-- The position of a vertex moved by `δ` times its direction. -/
def displace (g u : α → E) (δ : ℝ) (x : α) : E :=
  g x + δ • u x

/-- Moving by nothing changes nothing. -/
theorem displace_zero (g u : α → E) : displace g u 0 = g := by
  funext x
  simp [displace]

/-- The moved position is continuous in the amount of the move. -/
theorem continuous_displace (g u : α → E) (x : α) : Continuous fun δ : ℝ ↦ displace g u δ x :=
  continuous_const.add (continuous_id.smul continuous_const)

/-- A closed cone of weights which holds no relation between given points holds none between
nearby points. -/
theorem eventually_weights_eq_zero {ι X : Type*} [Fintype ι] [TopologicalSpace X] {P : X → ι → E}
    {x₀ : X} (hP : ∀ i, ContinuousAt (fun x ↦ P x i) x₀) {C : Set (ι → ℝ)} (hC : IsClosed C)
    (hcone : ∀ d ∈ C, ∀ c : ℝ, 0 ≤ c → c • d ∈ C)
    (h : ∀ d ∈ C, ∑ i, d i = 0 → ∑ i, d i • P x₀ i = 0 → d = 0) :
    ∀ᶠ x in 𝓝 x₀, ∀ d ∈ C, ∑ i, d i = 0 → ∑ i, d i • P x i = 0 → d = 0 := by
  have hK : IsCompact (Metric.sphere (0 : ι → ℝ) 1 ∩ (C ∩ {d | ∑ i, d i = 0})) :=
    (isCompact_sphere 0 1).inter_right
      (hC.inter (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const))
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ d ∈ Metric.sphere (0 : ι → ℝ) 1 ∩ (C ∩ {d | ∑ i, d i = 0}),
      ∑ i, d i • P x i ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun d hd ↦ ?_
    have hcont : ContinuousAt (fun z : X × (ι → ℝ) ↦ ∑ i, z.2 i • P z.1 i) (x₀, d) :=
      tendsto_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_snd).continuousAt.smul
          ((hP i).comp (f := Prod.fst) (x := (x₀, d)) continuousAt_fst)
    refine hcont.eventually_ne fun h0 ↦ ?_
    have := h d hd.2.1 hd.2.2 h0
    simpa [this] using hd.1
  filter_upwards [hev] with x hx d hd hsum hrel
  by_contra hne
  have hn : 0 < ‖d‖ := norm_pos_iff.2 hne
  refine hx (‖d‖⁻¹ • d) ⟨?_, hcone d hd _ (inv_nonneg.2 hn.le), ?_⟩ ?_
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · show ∑ i, (‖d‖⁻¹ • d) i = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hrel, smul_zero]

variable [DecidableEq α]

/-- A point in the hull of the images of finitely many points, written with weights. -/
theorem exists_weights_of_mem_convexHull_image {f : α → E} {a : Finset α} {y : E}
    (hy : y ∈ convexHull ℝ (f '' a)) : ∃ w : α → ℝ,
      (∀ x ∈ a, 0 ≤ w x) ∧ ∑ x ∈ a, w x = 1 ∧ ∑ x ∈ a, w x • f x = y := by
  have hsub : f '' (a : Set α) ⊆ range fun x : a ↦ f x := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hy' := convexHull_mono hsub hy
  rw [convexHull_range_eq_exists_affineCombination] at hy'
  obtain ⟨s, w, hw₀, hw₁, hwy⟩ := hy'
  rw [s.affineCombination_eq_linear_combination _ w hw₁] at hwy
  refine ⟨fun x ↦ if h : x ∈ a then (if ⟨x, h⟩ ∈ s then w ⟨x, h⟩ else 0) else 0, fun x hx ↦ ?_,
    ?_, ?_⟩
  · simp only [hx, ↓reduceDIte]
    split_ifs with h
    exacts [hw₀ _ h, le_rfl]
  · rw [← Finset.sum_coe_sort]
    simpa [Finset.sum_ite_mem, Finset.inter_eq_right.2
      (fun x _ ↦ Finset.mem_attach a x : s ⊆ a.attach)] using hw₁
  · rw [← Finset.sum_coe_sort]
    simpa [ite_smul, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (fun x _ ↦ Finset.mem_attach a x : s ⊆ a.attach)] using hwy

omit [DecidableEq α] in
/-- Weights on some of the vertices give a point in the hull of their images. -/
theorem sum_smul_mem_convexHull_image {f : α → E} {a : Finset α} {w : α → ℝ}
    (hw₀ : ∀ x ∈ a, 0 ≤ w x) (hw₁ : ∑ x ∈ a, w x = 1) :
    ∑ x ∈ a, w x • f x ∈ convexHull ℝ (f '' a) :=
  (convex_convexHull ℝ _).sum_mem hw₀ hw₁ fun x hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩

omit [DecidableEq α] in
/-- Vertices of a simplex which depend continuously on a parameter stay affinely independent
near a parameter at which they are. -/
theorem eventually_affineIndependent [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
    {f : X → α → E} {x₀ : X} (hf : ∀ x, ContinuousAt (fun δ ↦ f δ x) x₀) {s : Finset α}
    (hs : AffineIndependent ℝ fun x : s ↦ f x₀ x) :
    ∀ᶠ δ in 𝓝 x₀, AffineIndependent ℝ fun x : s ↦ f δ x := by
  have h := eventually_weights_eq_zero (P := fun δ (x : s) ↦ f δ x) (x₀ := x₀)
    (fun x ↦ hf x) (C := univ) isClosed_univ
    (fun _ _ _ _ ↦ trivial) fun d _ hsum hrel ↦ funext fun x ↦ ?_
  · filter_upwards [h] with δ hδ
    refine (affineIndependent_iff_of_fintype _ _).2 fun w hw hw' x ↦ ?_
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hw'
    exact congrFun (hδ w trivial hw hw') x
  · exact (affineIndependent_iff_of_fintype _ _).1 hs d hsum
      (by rw [Finset.weightedVSub_eq_linear_combination _ hsum]; exact hrel) x

/-- Two simplices which meet only in their common vertices go on doing so near a parameter on
which the vertices depend continuously. -/
theorem eventually_inter_subset {X : Type*} [TopologicalSpace X] {f : X → α → E} {x₀ : X}
    (hf : ∀ x, ContinuousAt (fun δ ↦ f δ x) x₀) {s t : Finset α}
    (hs : AffineIndependent ℝ fun x : s ↦ f x₀ x) (ht : AffineIndependent ℝ fun x : t ↦ f x₀ x)
    (h : convexHull ℝ (f x₀ '' s) ∩ convexHull ℝ (f x₀ '' t) ⊆
      convexHull ℝ (f x₀ '' ↑(s ∩ t))) :
    ∀ᶠ δ in 𝓝 x₀, convexHull ℝ (f δ '' s) ∩ convexHull ℝ (f δ '' t) ⊆
      convexHull ℝ (f δ '' ↑(s ∩ t)) := by
  let C : Set (↥(s ∪ t) → ℝ) :=
    {d | ∀ x : ↥(s ∪ t), ((x : α) ∉ t → 0 ≤ d x) ∧ ((x : α) ∉ s → d x ≤ 0)}
  have hC : IsClosed C := by
    simp only [C, ofPred_forall, ofPred_and]
    exact isClosed_iInter fun x ↦
      (isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_apply x)).inter
        (isClosed_iInter fun _ ↦ isClosed_le (continuous_apply x) continuous_const)
  have key := eventually_weights_eq_zero (P := fun δ (x : ↥(s ∪ t)) ↦ f δ x)
    (x₀ := x₀) (fun x ↦ hf x) hC
    (fun d hd c hc x ↦ ⟨fun hx ↦ mul_nonneg hc ((hd x).1 hx),
      fun hx ↦ mul_nonpos_of_nonneg_of_nonpos hc ((hd x).2 hx)⟩) fun d hd hsum hrel ↦ ?_
  · filter_upwards [key] with δ hδ y hy
    obtain ⟨w, hw₀, hw₁, hwy⟩ := exists_weights_of_mem_convexHull_image hy.1
    obtain ⟨w', hw₀', hw₁', hwy'⟩ := exists_weights_of_mem_convexHull_image hy.2
    let W : α → ℝ := fun x ↦ if x ∈ s then w x else 0
    let W' : α → ℝ := fun x ↦ if x ∈ t then w' x else 0
    have hd := hδ (fun x ↦ W x - W' x) (fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩) ?_ ?_
    · have heq : ∀ x ∈ s, x ∉ t → w x = 0 := fun x hx hxt ↦ by
        simpa [W, W', hx, hxt] using congrFun hd ⟨x, Finset.mem_union_left _ hx⟩
      rw [← hwy, ← Finset.sum_subset Finset.inter_subset_left
        fun x hx hx' ↦ by rw [heq x hx fun h ↦ hx' (Finset.mem_inter.2 ⟨hx, h⟩), zero_smul]]
      refine sum_smul_mem_convexHull_image (fun x hx ↦ hw₀ x (Finset.mem_inter.1 hx).1) ?_
      rw [Finset.sum_subset Finset.inter_subset_left
        fun x hx hx' ↦ heq x hx fun h ↦ hx' (Finset.mem_inter.2 ⟨hx, h⟩), hw₁]
    · by_cases hxs : (x : α) ∈ s <;> simp [W, W', hx, hxs, hw₀]
    · by_cases hxt : (x : α) ∈ t <;> simp [W, W', hx, hxt, hw₀']
    · rw [Finset.sum_coe_sort (s ∪ t) fun x ↦ W x - W' x]
      simp [W, W', Finset.sum_ite_mem, Finset.inter_eq_right.2, hw₁, hw₁']
    · rw [Finset.sum_coe_sort (s ∪ t) fun x ↦ (W x - W' x) • f δ x]
      simp [W, W', sub_smul, ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2, hwy, hwy']
  · let D : α → ℝ := fun x ↦ if h : x ∈ s ∪ t then d ⟨x, h⟩ else 0
    have hD : ∀ x : ↥(s ∪ t), D x = d x := fun x ↦ dif_pos x.2
    have hpos : ∀ x ∈ s ∪ t, x ∉ s → max (D x) 0 = 0 := fun x hx hxs ↦
      max_eq_right (by rw [hD ⟨x, hx⟩]; exact (hd ⟨x, hx⟩).2 hxs)
    have hneg : ∀ x ∈ s ∪ t, x ∉ t → max (-D x) 0 = 0 := fun x hx hxt ↦
      max_eq_right (by rw [neg_nonpos, hD ⟨x, hx⟩]; exact (hd ⟨x, hx⟩).1 hxt)
    have hsplit : ∀ x, max (D x) 0 - max (-D x) 0 = D x := fun x ↦ max_zero_sub_eq_self _
    set M := ∑ x ∈ s, max (D x) 0 with hM
    have hM' : M = ∑ x ∈ t, max (-D x) 0 := by
      rw [hM, Finset.sum_subset Finset.subset_union_left hpos,
        Finset.sum_subset Finset.subset_union_right hneg, ← sub_eq_zero, ← Finset.sum_sub_distrib,
        ← Finset.sum_coe_sort]
      simp only [hsplit]
      simpa only [hD] using hsum
    have hmean : ∑ x ∈ s, max (D x) 0 • f x₀ x = ∑ x ∈ t, max (-D x) 0 • f x₀ x := by
      have e₁ : ∑ x ∈ s, max (D x) 0 • f x₀ x = ∑ x ∈ s ∪ t, max (D x) 0 • f x₀ x :=
        Finset.sum_subset Finset.subset_union_left fun x hx h ↦ by rw [hpos x hx h, zero_smul]
      have e₂ : ∑ x ∈ t, max (-D x) 0 • f x₀ x = ∑ x ∈ s ∪ t, max (-D x) 0 • f x₀ x :=
        Finset.sum_subset Finset.subset_union_right fun x hx h ↦ by rw [hneg x hx h, zero_smul]
      rw [e₁, e₂, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort]
      simp only [← sub_smul, hsplit]
      simpa only [hD] using hrel
    have hzero : M = 0 → d = 0 := fun h0 ↦ funext fun x ↦ by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ le_max_right (D x) 0).1 h0
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ le_max_right (-D x) 0).1 (hM' ▸ h0)
      have hp : max (D x) 0 = 0 := if hx : (x : α) ∈ s then h1 _ hx else hpos _ x.2 hx
      have hn : max (-D x) 0 = 0 := if hx : (x : α) ∈ t then h2 _ hx else hneg _ x.2 hx
      rw [Pi.zero_apply, ← hD, ← hsplit, hp, hn, sub_zero]
    by_contra hne
    have hMpos : 0 < M := (Finset.sum_nonneg fun x _ ↦ le_max_right (D x) 0).lt_of_ne
      fun h0 ↦ hne (hzero h0.symm)
    have hys : ∑ x ∈ s, (max (D x) 0 / M) • f x₀ x ∈ convexHull ℝ (f x₀ '' s) :=
      sum_smul_mem_convexHull_image (fun x _ ↦ div_nonneg (le_max_right _ _) hMpos.le)
        (by rw [← Finset.sum_div, div_self hMpos.ne'])
    have hyt : ∑ x ∈ t, (max (-D x) 0 / M) • f x₀ x = ∑ x ∈ s, (max (D x) 0 / M) • f x₀ x := by
      simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hmean]
    obtain ⟨ν, -, hν₁, hνy⟩ := exists_weights_of_mem_convexHull_image (h ⟨hys, hyt ▸
      sum_smul_mem_convexHull_image (fun x _ ↦ div_nonneg (le_max_right _ _) hMpos.le)
        (by rw [← Finset.sum_div, ← hM', div_self hMpos.ne'])⟩)
    let N : α → ℝ := fun x ↦ if x ∈ s ∩ t then ν x else 0
    have huniq : ∀ (a : Finset α), s ∩ t ⊆ a → AffineIndependent ℝ (fun x : a ↦ f x₀ x) →
        ∀ v : α → ℝ, ∑ x ∈ a, v x = 1 → ∑ x ∈ a, v x • f x₀ x = ∑ x ∈ s ∩ t, ν x • f x₀ x →
        ∀ x ∈ a, v x = N x := by
      intro a hsa ha v hv hvy x hx
      refine sub_eq_zero.1
        ((affineIndependent_iff_of_fintype _ _).1 ha (fun z ↦ v z - N z) ?_ ?_ ⟨x, hx⟩)
      · rw [Finset.sum_coe_sort a fun z ↦ v z - N z]
        simp only [N, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsa, hv,
          hν₁, sub_self]
      · rw [Finset.weightedVSub_eq_linear_combination]
        · rw [Finset.sum_coe_sort a fun z ↦ (v z - N z) • f x₀ z]
          simp only [N, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hsa, hvy, sub_self]
        · rw [Finset.sum_coe_sort a fun z ↦ v z - N z]
          simp only [N, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsa, hv,
          hν₁, sub_self]
    have e₁ := huniq s Finset.inter_subset_left hs (fun x ↦ max (D x) 0 / M)
      (by rw [← Finset.sum_div, div_self hMpos.ne']) hνy.symm
    have e₂ := huniq t Finset.inter_subset_right ht (fun x ↦ max (-D x) 0 / M)
      (by rw [← Finset.sum_div, ← hM', div_self hMpos.ne']) (hyt.trans hνy.symm)
    refine hne (funext fun x ↦ ?_)
    have hp : max (D x) 0 / M = N x := by
      by_cases hx : (x : α) ∈ s
      · exact e₁ _ hx
      · simp [hpos _ x.2 hx, N, hx]
    have hn : max (-D x) 0 / M = N x := by
      by_cases hx : (x : α) ∈ t
      · exact e₂ _ hx
      · simp [hneg _ x.2 hx, N, hx]
    have := hp.trans hn.symm
    rw [div_left_inj' hMpos.ne'] at this
    rw [Pi.zero_apply, ← hD, ← hsplit, this, sub_self]

omit [DecidableEq α] in
/-- Moved vertices of a simplex stay affinely independent when the move is short. -/
theorem eventually_affineIndependent_displace [FiniteDimensional ℝ E] (g u : α → E) {s : Finset α}
    (hs : AffineIndependent ℝ fun x : s ↦ g x) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), AffineIndependent ℝ fun x : s ↦ displace g u δ x :=
  eventually_affineIndependent (fun x ↦ (continuous_displace g u x).continuousAt)
    (by simpa only [displace_zero] using hs)

/-- Two simplices which meet only in their common vertices go on doing so under a short move. -/
theorem eventually_inter_subset_displace (g u : α → E) {s t : Finset α}
    (hs : AffineIndependent ℝ fun x : s ↦ g x) (ht : AffineIndependent ℝ fun x : t ↦ g x)
    (h : convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆ convexHull ℝ (g '' ↑(s ∩ t))) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), convexHull ℝ (displace g u δ '' s) ∩ convexHull ℝ (displace g u δ '' t) ⊆
      convexHull ℝ (displace g u δ '' ↑(s ∩ t)) :=
  eventually_inter_subset (fun x ↦ (continuous_displace g u x).continuousAt)
    (by simpa only [displace_zero] using hs) (by simpa only [displace_zero] using ht)
    (by simpa only [displace_zero] using h)

variable {K : Geometry.SimplicialComplex ℝ E}

omit [DecidableEq α] in
/-- Moves along the open face of a point stay in it when they are short. -/
theorem eventually_displace_mem_openFace {g u : α → E} {x : α} {f : Finset E}
    (hx : g x ∈ openFace f) (hu : u x ∈ vectorSpan ℝ (openFace f)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), displace g u δ x ∈ openFace f := by
  obtain ⟨e, he, hmem, -⟩ := (isRelOpenConvex_openFace f).exists_add_smul_mem hx hu
  filter_upwards [Ioo_mem_nhdsGT he] with δ hδ
  have := (convex_openFace f).add_smul_mem hx hmem (t := δ / e)
    ⟨(div_pos hδ.1 he).le, (div_le_one he).2 hδ.2.le⟩
  rwa [smul_smul, div_mul_cancel₀ _ he.ne'] at this

/-- After a short move inside open faces, a vertex lies in the same closed faces as before. -/
theorem mem_convexHull_iff_of_mem_openFace {f τ : Finset E} (hf : f ∈ K.faces) (hτ : τ ∈ K.faces)
    {x y : E} (hx : x ∈ openFace f) (hy : y ∈ openFace f) :
    x ∈ convexHull ℝ (τ : Set E) ↔ y ∈ convexHull ℝ (τ : Set E) :=
  ⟨fun h ↦ convexHull_mono (Finset.coe_subset.2 (face_subset_of_mem hf hτ hx h))
      (openFace_subset_convexHull f hy),
    fun h ↦ convexHull_mono (Finset.coe_subset.2 (face_subset_of_mem hf hτ hy h))
      (openFace_subset_convexHull f hx)⟩

omit [DecidableEq α] in
/-- A mean of points of a simplex which lies in a face uses only points of that face. -/
theorem mem_face_of_weight_pos {τ κ : Finset E} (hτ : AffineIndependent ℝ ((↑) : τ → E))
    (hκ : κ ⊆ τ) {p : α → E} {a : Finset α} {w : α → ℝ} (hw₀ : ∀ z ∈ a, 0 ≤ w z)
    (hw₁ : ∑ z ∈ a, w z = 1) (hp : ∀ z ∈ a, p z ∈ convexHull ℝ (τ : Set E))
    (hy : ∑ z ∈ a, w z • p z ∈ convexHull ℝ (κ : Set E)) {x : α} (hx : x ∈ a) (hwx : 0 < w x) :
    p x ∈ convexHull ℝ (κ : Set E) := by
  classical
  rw [← Finset.add_sum_erase a _ hx] at hy hw₁
  set r := ∑ z ∈ a.erase x, w z with hr
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun z hz ↦ hw₀ z (Finset.mem_of_mem_erase hz)
  rcases hr0.eq_or_lt with hr0 | hr0
  · have h := (Finset.sum_eq_zero_iff_of_nonneg
      fun z hz ↦ hw₀ z (Finset.mem_of_mem_erase hz)).1 (hr ▸ hr0.symm)
    rw [Finset.sum_eq_zero fun z hz ↦ by rw [h z hz, zero_smul], add_zero,
      show w x = 1 by linarith, one_smul] at hy
    exact hy
  · have hrest : ∑ z ∈ a.erase x, (w z / r) • p z ∈ convexHull ℝ (τ : Set E) :=
      (convex_convexHull ℝ _).sum_mem
        (fun z hz ↦ div_nonneg (hw₀ z (Finset.mem_of_mem_erase hz)) hr0.le)
        (by rw [← Finset.sum_div, ← hr, div_self hr0.ne'])
        fun z hz ↦ hp z (Finset.mem_of_mem_erase hz)
    refine (isExtreme_convexHull_face hτ hκ).2 (hp x hx) hrest hy ⟨w x, r, hwx, hr0, hw₁, ?_⟩
    simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hr0.ne']

/-- Two simplices in faces of a complex come apart under a short move along open faces if on the
common part of the two faces an affine function becomes positive on the vertices of one and
negative on those of the other. -/
theorem eventually_disjoint_displace {g u : α → E} {s t : Finset α} {τ τ' : Finset E}
    (hτ : τ ∈ K.faces) (hτ' : τ' ∈ K.faces)
    (hs : ∀ x ∈ s, g x ∈ convexHull ℝ (τ : Set E)) (ht : ∀ x ∈ t, g x ∈ convexHull ℝ (τ' : Set E))
    (hcar : ∀ x ∈ s ∪ t, ∃ f ∈ K.faces, g x ∈ openFace f ∧ u x ∈ vectorSpan ℝ (openFace f))
    [DecidableEq E] (hsep : (τ ∩ τ').Nonempty → ∃ ψ : E →ᴬ[ℝ] ℝ,
      (∀ x ∈ s, g x ∈ convexHull ℝ (↑(τ ∩ τ') : Set E) →
        0 < ψ (g x) ∨ ψ (g x) = 0 ∧ 0 < ψ.contLinear (u x)) ∧
      ∀ x ∈ t, g x ∈ convexHull ℝ (↑(τ ∩ τ') : Set E) →
        ψ (g x) < 0 ∨ ψ (g x) = 0 ∧ ψ.contLinear (u x) < 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Disjoint (convexHull ℝ (displace g u δ '' s)) (convexHull ℝ (displace g u δ '' t)) := by
  by_cases hκ : (τ ∩ τ').Nonempty
  swap
  · have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ s ∪ t, ∃ f ∈ K.faces,
        g x ∈ openFace f ∧ displace g u δ x ∈ openFace f := by
      rw [Finset.eventually_all]
      intro x hx
      obtain ⟨f, hf, hxf, huf⟩ := hcar x hx
      exact (eventually_displace_mem_openFace hxf huf).mono fun δ h ↦ ⟨f, hf, hxf, h⟩
    filter_upwards [hmem] with δ hδ
    have hin : ∀ {a : Finset α} {σ : Finset E}, σ ∈ K.faces → a ⊆ s ∪ t →
        (∀ x ∈ a, g x ∈ convexHull ℝ (σ : Set E)) →
        convexHull ℝ (displace g u δ '' a) ⊆ convexHull ℝ (σ : Set E) := by
      intro a σ hσ ha h
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨f, hf, hxf, hxf'⟩ := hδ x (ha hx)
      exact (mem_convexHull_iff_of_mem_openFace hf hσ hxf hxf').1 (h x hx)
    rw [Set.disjoint_left]
    intro y hy hy'
    have := K.inter_subset_convexHull hτ hτ'
      ⟨hin hτ Finset.subset_union_left hs hy, hin hτ' Finset.subset_union_right ht hy'⟩
    rw [← Finset.coe_inter, Finset.not_nonempty_iff_eq_empty.1 hκ, Finset.coe_empty,
      convexHull_empty] at this
    exact this
  have hκK : τ ∩ τ' ∈ K.faces := K.down_closed hτ Finset.inter_subset_left hκ
  obtain ⟨ψ, hψs, hψt⟩ := hsep hκ
  have hval : ∀ δ x, ψ (displace g u δ x) = ψ (g x) + δ * ψ.contLinear (u x) := fun δ x ↦ by
    rw [displace, congrFun ψ.decomp (g x + _), congrFun ψ.decomp (g x)]
    simp
    ring
  have hsign : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ s ∪ t, (∃ f ∈ K.faces, g x ∈ openFace f ∧
      displace g u δ x ∈ openFace f) ∧ (g x ∈ convexHull ℝ (↑(τ ∩ τ') : Set E) →
        (x ∈ s → 0 < ψ (displace g u δ x)) ∧ (x ∈ t → ψ (displace g u δ x) < 0)) := by
    rw [Finset.eventually_all]
    intro x hx
    obtain ⟨f, hf, hxf, huf⟩ := hcar x hx
    have hc : Continuous fun δ ↦ ψ (displace g u δ x) :=
      ψ.continuous.comp (continuous_displace g u x)
    by_cases hxκ : g x ∈ convexHull ℝ (↑(τ ∩ τ') : Set E)
    swap
    · exact (eventually_displace_mem_openFace hxf huf).mono fun δ h ↦
        ⟨⟨f, hf, hxf, h⟩, fun h' ↦ absurd h' hxκ⟩
    have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ∈ s → 0 < ψ (displace g u δ x) := by
      by_cases hxs : x ∈ s
      swap
      · exact Eventually.of_forall fun _ h ↦ absurd h hxs
      rcases hψs x hxs hxκ with h | ⟨h₁, h₂⟩
      · exact ((hc.tendsto 0).eventually_const_lt
          (by simpa [displace] using h)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h _ ↦ h
      · filter_upwards [self_mem_nhdsWithin] with δ hδ _
        rw [hval, h₁, zero_add]
        exact mul_pos hδ h₂
    have hn : ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ∈ t → ψ (displace g u δ x) < 0 := by
      by_cases hxt : x ∈ t
      swap
      · exact Eventually.of_forall fun _ h ↦ absurd h hxt
      rcases hψt x hxt hxκ with h | ⟨h₁, h₂⟩
      · exact ((hc.tendsto 0).eventually_lt_const
          (by simpa [displace] using h)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h _ ↦ h
      · filter_upwards [self_mem_nhdsWithin] with δ hδ _
        rw [hval, h₁, zero_add]
        exact mul_neg_of_pos_of_neg hδ h₂
    filter_upwards [hp, hn, eventually_displace_mem_openFace hxf huf] with δ h₁ h₂ h₃
    exact ⟨⟨f, hf, hxf, h₃⟩, fun _ ↦ ⟨h₁, h₂⟩⟩
  filter_upwards [hsign] with δ hδ
  rw [Set.disjoint_left]
  intro y hys hyt
  have hin : ∀ {a : Finset α} {σ : Finset E}, σ ∈ K.faces → a ⊆ s ∪ t →
      (∀ x ∈ a, g x ∈ convexHull ℝ (σ : Set E)) →
      ∀ x ∈ a, displace g u δ x ∈ convexHull ℝ (σ : Set E) := fun hσ ha h x hx ↦ by
    obtain ⟨f, hf, hxf, hxf'⟩ := (hδ x (ha hx)).1
    exact (mem_convexHull_iff_of_mem_openFace hf hσ hxf hxf').1 (h x hx)
  obtain ⟨w, hw₀, hw₁, hwy⟩ := exists_weights_of_mem_convexHull_image hys
  obtain ⟨w', hw₀', hw₁', hwy'⟩ := exists_weights_of_mem_convexHull_image hyt
  have hs' := hin hτ Finset.subset_union_left hs
  have ht' := hin hτ' Finset.subset_union_right ht
  have hyκ : y ∈ convexHull ℝ (↑(τ ∩ τ') : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hτ hτ' ⟨hwy ▸ (convex_convexHull ℝ _).sum_mem hw₀ hw₁ hs',
      hwy' ▸ (convex_convexHull ℝ _).sum_mem hw₀' hw₁' ht'⟩
  have hback : ∀ x ∈ s ∪ t, displace g u δ x ∈ convexHull ℝ (↑(τ ∩ τ') : Set E) →
      g x ∈ convexHull ℝ (↑(τ ∩ τ') : Set E) := fun x hx h ↦ by
    obtain ⟨f, hf, hxf, hxf'⟩ := (hδ x hx).1
    exact (mem_convexHull_iff_of_mem_openFace hf hκK hxf hxf').2 h
  have hpos : 0 < ψ y := by
    rw [← hwy, affine_map_finsetSum ψ s hw₁]
    obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw₁.symm ▸ one_ne_zero)
    have hwx : 0 < w x := (hw₀ x hx).lt_of_ne' hx'
    have hterm : ∀ z ∈ s, 0 < w z → 0 < ψ (displace g u δ z) := fun z hz hwz ↦
      ((hδ z (Finset.mem_union_left _ hz)).2 (hback z (Finset.mem_union_left _ hz)
        (mem_face_of_weight_pos (K.indep hτ) Finset.inter_subset_left hw₀ hw₁ hs'
          (hwy.symm ▸ hyκ) hz hwz))).1 hz
    refine Finset.sum_pos' (fun z hz ↦ ?_) ⟨x, hx, mul_pos hwx (hterm x hx hwx)⟩
    rcases (hw₀ z hz).eq_or_lt with h | h
    · rw [← h, zero_smul]
    · exact (mul_pos h (hterm z hz h)).le
  have hneg : ψ y < 0 := by
    rw [← hwy', affine_map_finsetSum ψ t hw₁']
    obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw₁'.symm ▸ one_ne_zero)
    have hwx : 0 < w' x := (hw₀' x hx).lt_of_ne' hx'
    have hterm : ∀ z ∈ t, 0 < w' z → ψ (displace g u δ z) < 0 := fun z hz hwz ↦
      ((hδ z (Finset.mem_union_right _ hz)).2 (hback z (Finset.mem_union_right _ hz)
        (mem_face_of_weight_pos (K.indep hτ') Finset.inter_subset_right hw₀' hw₁' ht'
          (hwy'.symm ▸ hyκ) hz hwz))).2 hz
    refine Finset.sum_neg' (fun z hz ↦ ?_) ⟨x, hx, mul_neg_of_pos_of_neg hwx (hterm x hx hwx)⟩
    rcases (hw₀' z hz).eq_or_lt with h | h
    · rw [← h, zero_smul]
    · exact (mul_neg_of_pos_of_neg h (hterm z hz h)).le
  exact lt_asymm hpos hneg

/-- A point of a simplex moved along open faces which lies in some face of the complex lies in the
hull of the vertices that were in that face. -/
theorem eventually_mem_convexHull_filter {g u : α → E} {s : Finset α} {τ β : Finset E}
    (hτ : τ ∈ K.faces) (hβ : β ∈ K.faces) (hs : ∀ x ∈ s, g x ∈ convexHull ℝ (τ : Set E))
    (hcar : ∀ x ∈ s, ∃ f ∈ K.faces, g x ∈ openFace f ∧ u x ∈ vectorSpan ℝ (openFace f))
    [DecidablePred fun x ↦ g x ∈ convexHull ℝ (β : Set E)] :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), convexHull ℝ (displace g u δ '' s) ⊆ convexHull ℝ (τ : Set E) ∧
      convexHull ℝ (displace g u δ '' s) ∩ convexHull ℝ (β : Set E) ⊆
        convexHull ℝ (displace g u δ '' ↑(s.filter fun x ↦ g x ∈ convexHull ℝ (β : Set E))) := by
  classical
  have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ s, ∃ f ∈ K.faces,
      g x ∈ openFace f ∧ displace g u δ x ∈ openFace f := by
    rw [Finset.eventually_all]
    intro x hx
    obtain ⟨f, hf, hxf, huf⟩ := hcar x hx
    exact (eventually_displace_mem_openFace hxf huf).mono fun δ h ↦ ⟨f, hf, hxf, h⟩
  filter_upwards [hmem] with δ hδ
  have hs' : ∀ x ∈ s, displace g u δ x ∈ convexHull ℝ (τ : Set E) := fun x hx ↦ by
    obtain ⟨f, hf, hxf, hxf'⟩ := hδ x hx
    exact (mem_convexHull_iff_of_mem_openFace hf hτ hxf hxf').1 (hs x hx)
  have hsub : convexHull ℝ (displace g u δ '' s) ⊆ convexHull ℝ (τ : Set E) :=
    convexHull_min (image_subset_iff.2 hs') (convex_convexHull ℝ _)
  refine ⟨hsub, fun y hy ↦ ?_⟩
  obtain ⟨w, hw₀, hw₁, hwy⟩ := exists_weights_of_mem_convexHull_image hy.1
  have hyκ : y ∈ convexHull ℝ (↑(τ ∩ β) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hτ hβ ⟨hsub hy.1, hy.2⟩
  have hzero : ∀ x ∈ s, ¬ g x ∈ convexHull ℝ (β : Set E) → w x = 0 := fun x hx hxβ ↦
    le_antisymm (not_lt.1 fun hwx ↦ by
      have h1 := mem_face_of_weight_pos (K.indep hτ) Finset.inter_subset_left hw₀ hw₁ hs'
        (hwy.symm ▸ hyκ) hx hwx
      obtain ⟨f, hf, hxf, hxf'⟩ := hδ x hx
      exact hxβ ((mem_convexHull_iff_of_mem_openFace hf hβ hxf hxf').2
        (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_right) h1))) (hw₀ x hx)
  rw [← hwy, ← Finset.sum_filter_of_ne
    fun x hx hne ↦ by_contra fun h ↦ hne (by rw [hzero x hx h, zero_smul])]
  refine sum_smul_mem_convexHull_image (fun x hx ↦ hw₀ x (Finset.mem_filter.1 hx).1) ?_
  rw [Finset.sum_filter_of_ne fun x hx hne ↦ by_contra fun h ↦ hne (hzero x hx h), hw₁]

omit [DecidableEq α] in
/-- A simplex moved along open faces stays with its old place in a convex part of the open sets
and closed faces around it. -/
theorem eventually_convexHull_displace_subset {g u : α → E} {a : Finset α} {β : Finset E}
    (hβ : β ∈ K.faces) {O : Set E} (hO : IsOpen O) (ha : ∀ x ∈ a, g x ∈ convexHull ℝ (β : Set E))
    (haO : convexHull ℝ (g '' a) ⊆ O)
    (hcar : ∀ x ∈ a, ∃ f ∈ K.faces, g x ∈ openFace f ∧ u x ∈ vectorSpan ℝ (openFace f)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ C, Convex ℝ C ∧ C ⊆ O ∩ convexHull ℝ (β : Set E) ∧
      ∀ x ∈ a, g x ∈ C ∧ displace g u δ x ∈ C := by
  classical
  obtain ⟨ε, hε, hεO⟩ :=
    ((a.finite_toSet.image g).isCompact_convexHull (𝕜 := ℝ)).exists_thickening_subset_open hO haO
  have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ a,
      displace g u δ x ∈ Metric.thickening ε (convexHull ℝ (g '' a)) ∧
        displace g u δ x ∈ convexHull ℝ (β : Set E) := by
    rw [Finset.eventually_all]
    intro x hx
    obtain ⟨f, hf, hxf, huf⟩ := hcar x hx
    have h0 : displace g u 0 x ∈ Metric.thickening ε (convexHull ℝ (g '' a)) := by
      rw [displace_zero]
      exact Metric.self_subset_thickening hε _ (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
    filter_upwards [eventually_displace_mem_openFace hxf huf,
      ((continuous_displace g u x).tendsto 0 |>.eventually_mem
        (Metric.isOpen_thickening.mem_nhds h0)).filter_mono nhdsWithin_le_nhds] with δ h₁ h₂
    exact ⟨h₂, (mem_convexHull_iff_of_mem_openFace hf hβ hxf h₁).1 (ha x hx)⟩
  filter_upwards [hmem] with δ hδ
  exact ⟨Metric.thickening ε (convexHull ℝ (g '' a)) ∩ convexHull ℝ (β : Set E),
    ((convex_convexHull ℝ _).thickening ε).inter (convex_convexHull ℝ _),
    inter_subset_inter_left _ hεO, fun x hx ↦
      ⟨⟨Metric.self_subset_thickening hε _ (subset_convexHull ℝ _ ⟨x, hx, rfl⟩), ha x hx⟩, hδ x hx⟩⟩

end Canon
