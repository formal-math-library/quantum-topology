/-
Tuples of fibres of converging covers of the disc.
-/
import Canon.Lemmas.SymmetricProduct.Count
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Tuples of fibres of converging covers

Maps of a compact space to the closed disc that converge uniformly, each with a continuous tuple
of its fibres, have converging tuples, if over a dense set of points the tuple of the limit has
no repeats.  The number of points of the tuple in an open set is constant over a small disc whose
fibres miss the frontier, and over a point without repeats every point of the limiting fibre has
a nearby point in the tuples, so the numbers are those of the limit.

## Main results

* `DiscBranchedCover.tendsto_fibreTuples`: the tuples converge jointly in index and point.
-/

open Set Metric Filter Topology SymmetricProductSpace

noncomputable section

namespace DiscBranchedCover

variable {X α : Type*} [TopologicalSpace X] {d : ℕ} {g : α → X → ℂ} {f : X → ℂ} {l : Filter α}

/-- Over a small disc about a point whose fibre lies in an open set the fibres of the limit and of
the late maps do so too. -/
theorem exists_nhds_fibres_mem [CompactSpace X] (hf : Continuous f)
    (hg : TendstoUniformly g f l) {O : Set X} (hO : IsOpen O) {z₀ : closedBall (0 : ℂ) 1}
    (hfib : ∀ x, f x = z₀ → x ∈ O) :
    ∃ W ∈ 𝓝 z₀, IsPreconnected W ∧ (∀ z ∈ W, ∀ x, f x = (z : ℂ) → x ∈ O) ∧
      ∀ᶠ a in l, ∀ z ∈ W, ∀ x, g a x = (z : ℂ) → x ∈ O := by
  obtain ⟨ε, hε, hεO⟩ := hO.isClosed_compl.isCompact.exists_forall_le'
    (f := fun x => dist (f x) z₀) (hf.dist continuous_const).continuousOn (a := 0)
    fun x hx => dist_pos.2 fun e => hx (hfib x e)
  refine ⟨Subtype.val ⁻¹' ball (z₀ : ℂ) (ε / 2),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε)), ?_,
    fun z hz x hx => by_contra fun hO' => ?_, ?_⟩
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    exact ((convex_closedBall (0 : ℂ) 1).inter (convex_ball _ _)).isPreconnected
  · have h := hεO x hO'
    rw [hx] at h
    have hz' : dist (z : ℂ) z₀ < ε / 2 := hz
    linarith
  · filter_upwards [Metric.tendstoUniformly_iff.1 hg (ε / 2) (half_pos hε)]
      with a ha z hz x hx
    by_contra hO'
    have h1 := dist_triangle (f x) (g a x) z₀
    rw [hx] at h1
    have h2 : dist (f x) (z : ℂ) < ε / 2 := hx ▸ ha x
    have hz' : dist (z : ℂ) z₀ < ε / 2 := hz
    linarith [hεO x hO']

/-- A continuous tuple with all points in two disjoint open sets over a preconnected set has a
constant number of points in the first. -/
theorem countP_eq_of_isPreconnected {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) [DecidablePred (· ∈ U)] {Z : Type*} [TopologicalSpace Z] {W : Set Z}
    (hW : IsPreconnected W) (F : C(Z, SymmetricProductSpace X d))
    (hF : ∀ z ∈ W, ∀ x ∈ points (F z), x ∈ U ∪ V) {z z' : Z} (hz : z ∈ W) (hz' : z' ∈ W) :
    (points (F z)).countP (· ∈ U) = (points (F z')).countP (· ∈ U) :=
  hW.constant (fun y hy => (tendsto_nhds_of_eventually_eq
    ((F.continuous.continuousAt (x := y)).eventually
      (eventually_countP_eq hU hV hUV (hF y hy)))).mono_left nhdsWithin_le_nhds) hz hz'

variable [CompactSpace X] [T2Space X] {F : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
  {G : α → C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
  (hf : Continuous f) (hF : ∀ z x, x ∈ points (F z) ↔ f x = (z : ℂ))
  (hG : ∀ᶠ a in l, ∀ z x, x ∈ points (G a z) ↔ g a x = (z : ℂ))
  (hle : ∀ᶠ a in l, ∀ x, ‖g a x‖ ≤ 1) (hg : TendstoUniformly g f l)
include hf hF hG hle hg

/-- Near every point of the limiting fibre there is a point of the tuples. -/
theorem eventually_exists_mem_fibreTuple {z₁ : closedBall (0 : ℂ) 1}
    {r : X} (hr : r ∈ points (F z₁)) {O : Set X} (hO : O ∈ 𝓝 r) :
    ∀ᶠ a in l, ∃ x ∈ points (G a z₁), x ∈ O := by
  classical
  obtain ⟨A, hA, hdisj⟩ := (points (F z₁)).toFinset.finite_toSet.t2_separation
  set U := A r ∩ interior O
  set V := ⋃ x ∈ {x | x ∈ points (F z₁) ∧ x ≠ r}, A x
  have hrU : r ∈ U := ⟨(hA r).1, mem_interior_iff_mem_nhds.2 hO⟩
  have hU : IsOpen U := (hA r).2.inter isOpen_interior
  have hV : IsOpen V := isOpen_biUnion fun x _ => (hA x).2
  have hUV : Disjoint U V := disjoint_left.2 fun x hx hxV => by
    obtain ⟨y, ⟨hy, hne⟩, hxy⟩ := mem_iUnion₂.1 hxV
    exact disjoint_left.1 (hdisj (show r ∈ _ from Finset.mem_coe.2 (Multiset.mem_toFinset.2 hr))
      (Finset.mem_coe.2 (Multiset.mem_toFinset.2 hy)) hne.symm) hx.1 hxy
  obtain ⟨W, hW, hWc, -, hev⟩ := exists_nhds_fibres_mem hf hg (hU.union hV) (z₀ := z₁)
    fun x hx => by
      by_cases hxr : x = r
      · exact .inl (hxr ▸ hrU)
      · exact .inr (mem_iUnion₂.2 ⟨x, ⟨(hF z₁ x).2 hx, hxr⟩, (hA x).1⟩)
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
  filter_upwards [hev, hG, hle, Metric.tendstoUniformly_iff.1 hg δ hδ] with a ha hGa hlea hga
  let z : closedBall (0 : ℂ) 1 := ⟨g a r, mem_closedBall_zero_iff.2 (hlea r)⟩
  have hzW : z ∈ W := hδW (by
    rw [mem_ball, Subtype.dist_eq, dist_comm, ← (hF z₁ r).1 hr]
    exact hga r)
  have hc := countP_eq_of_isPreconnected hU hV hUV hWc (G a)
    (fun y hy x hx => ha y hy x ((hGa y x).1 hx)) hzW (mem_of_mem_nhds hW)
  obtain ⟨x, hx, hxU⟩ := Multiset.countP_pos.1
    (hc ▸ Multiset.countP_pos.2 ⟨r, (hGa z r).2 rfl, hrU⟩)
  exact ⟨x, hx, interior_subset hxU.2⟩

/-- **The numbers of points are those of the limit.** -/
theorem eventually_countP_fibreTuple
    (hdense : Dense {z | (points (F z)).Nodup}) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) [DecidablePred (· ∈ U)] {z₀ : closedBall (0 : ℂ) 1}
    (hfib : ∀ x ∈ points (F z₀), x ∈ U ∪ V) :
    ∀ᶠ b in l ×ˢ 𝓝 z₀,
      (points (G b.1 b.2)).countP (· ∈ U) = (points (F z₀)).countP (· ∈ U) := by
  classical
  obtain ⟨W, hW, hWc, hWF, hev⟩ := exists_nhds_fibres_mem hf hg (hU.union hV) (z₀ := z₀)
    fun x hx => hfib x ((hF z₀ x).2 hx)
  obtain ⟨z₁, hnd, hz₁⟩ := hdense.exists_mem_open isOpen_interior
    ⟨z₀, mem_interior_iff_mem_nhds.2 hW⟩
  obtain ⟨A, hA, hdisj⟩ := (points (F z₁)).toFinset.finite_toSet.t2_separation
  set s := (points (F z₁)).toFinset
  set O : X → Set X := fun r => A r ∩ if r ∈ U then U else V
  have hO : ∀ r ∈ s, O r ∈ 𝓝 r := fun r hr => inter_mem ((hA r).2.mem_nhds (hA r).1) <| by
    rcases hWF z₁ (interior_subset hz₁) r
      ((hF z₁ r).1 (Multiset.mem_toFinset.1 hr)) with h | h
    · rw [if_pos h]
      exact hU.mem_nhds h
    · rw [if_neg fun h' => disjoint_left.1 hUV h' h]
      exact hV.mem_nhds h
  have hFs : points (F z₁) = s.val := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have h₁ : ∀ᶠ a in l, ∀ r ∈ s, ∃ x ∈ points (G a z₁), x ∈ O r :=
    (eventually_all_finset s).2 fun r hr => eventually_exists_mem_fibreTuple hf hF hG hle hg
      (Multiset.mem_toFinset.1 hr) (hO r hr)
  rw [countP_eq_of_isPreconnected hU hV hUV hWc F (fun y hy x hx => hWF y hy x ((hF y x).1 hx))
    (mem_of_mem_nhds hW) (interior_subset hz₁), eventually_prod_iff]
  refine ⟨_, (hev.and hG).and h₁, (· ∈ W), hW, fun {a} ha {z} hz => ?_⟩
  obtain ⟨⟨ha, hGa⟩, hex⟩ := ha
  rw [countP_eq_of_isPreconnected hU hV hUV hWc (G a)
    (fun y hy x hx => ha y hy x ((hGa y x).1 hx)) hz (interior_subset hz₁)]
  -- the tuple has one point near each point of the limit
  choose! x hx hxO using hex
  have hinj : InjOn x s := fun r hr r' hr' e => by
    by_contra hne
    exact disjoint_left.1 (hdisj hr hr' hne) (hxO r hr).1 (e ▸ (hxO r' hr').1)
  have himg : (s.image x).val = points (G a z₁) := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (s.image x).nodup).2
      fun y hy => ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
      exact hx r hr
    · rw [card_points, ← Finset.card_def, Finset.card_image_of_injOn hinj, Finset.card_def,
        ← hFs, card_points]
  rw [← himg, Finset.image_val_of_injOn hinj, hFs, Multiset.countP_map,
    Multiset.countP_eq_card_filter]
  refine congrArg Multiset.card (Multiset.filter_congr fun r hr => ?_)
  have h := (hxO r hr).2
  by_cases hrU : r ∈ U
  · rw [if_pos hrU] at h
    exact iff_of_true h hrU
  · rw [if_neg hrU] at h
    exact iff_of_false (fun h' => disjoint_left.1 hUV h' h) hrU

/-- **The tuples converge**, jointly in the index and the point. -/
theorem tendsto_fibreTuples (hdense : Dense {z | (points (F z)).Nodup})
    (z₀ : closedBall (0 : ℂ) 1) :
    Tendsto (fun b : α × closedBall (0 : ℂ) 1 => G b.1 b.2) (l ×ˢ 𝓝 z₀) (𝓝 (F z₀)) := by
  classical
  have : CompactSpace (SymmetricProductSpace X d) :=
    mk_surjective.compactSpace mk.continuous
  refine tendsto_nhds_of_unique_mapClusterPt fun M hM => SymmetricProductSpace.ext ?_
  refine Multiset.ext.2 fun x => ?_
  set T := (points M + points (F z₀)).toFinset
  obtain ⟨A, hA, hdisj⟩ := (insert x T).finite_toSet.t2_separation
  set V := ⋃ y ∈ T.erase x, A y
  have hU : IsOpen (A x) := (hA x).2
  have hV : IsOpen V := isOpen_biUnion fun y _ => (hA y).2
  have hUV : Disjoint (A x) V := disjoint_left.2 fun y hy hyV => by
    obtain ⟨y', hy', hyy⟩ := mem_iUnion₂.1 hyV
    exact disjoint_left.1 (hdisj (Finset.mem_coe.2 (Finset.mem_insert_self x T))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy')))
      (Finset.ne_of_mem_erase hy').symm) hy hyy
  have hmemT : ∀ y ∈ T, y ∈ A x ∪ V := fun y hy => by
    by_cases hyx : y = x
    · exact .inl (hyx ▸ (hA y).1)
    · exact .inr (mem_iUnion₂.2 ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩, (hA y).1⟩)
  have hcount : ∀ N : SymmetricProductSpace X d, (∀ y ∈ points N, y ∈ T) →
      (points N).countP (· ∈ A x) = (points N).count x := fun N hN => by
    rw [Multiset.count]
    refine Multiset.countP_congr rfl fun y hy =>
      propext ⟨fun hyA => ?_, fun h => h ▸ (hA x).1⟩
    by_contra hne
    exact disjoint_left.1 hUV hyA (mem_iUnion₂.2
      ⟨y, Finset.mem_erase.2 ⟨fun e => hne e.symm, hN y hy⟩, (hA y).1⟩)
  have hMT : ∀ y ∈ points M, y ∈ T := fun y hy => by simp [T, hy]
  have hFT : ∀ y ∈ points (F z₀), y ∈ T := fun y hy => by simp [T, hy]
  have h1 := eventually_countP_fibreTuple hf hF hG hle hg hdense hU hV hUV (z₀ := z₀)
    fun y hy => hmemT y (hFT y hy)
  obtain ⟨b, hb, hb'⟩ := ((hM.frequently (eventually_countP_eq hU hV hUV
    fun y hy => hmemT y (hMT y hy))).and_eventually h1).exists
  rw [← hcount M hMT, ← hcount _ hFT, ← hb', hb]

end DiscBranchedCover
