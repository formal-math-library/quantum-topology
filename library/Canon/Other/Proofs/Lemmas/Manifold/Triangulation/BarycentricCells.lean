import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Manifold.Triangulation.Smooth
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# The barycentric cell structure of a triangulation

An open simplex is the image of the open cube of its dimension under a continuous injective map of
the closed cube into the closed simplex that takes the centre to the barycentre. These maps give
every smoothly triangulated Hausdorff manifold a finite CW structure whose cells are the open
simplices, centred at their barycentres.
-/

noncomputable section

open Set Metric Topology Bornology
open scoped Manifold

namespace Canon

variable {V : Type*} [Fintype V]

theorem convex_openSimplex (s : Finset V) : Convex ℝ (openSimplex s) := by
  rintro x ⟨⟨hx, hx'⟩, hxs⟩ y ⟨⟨hy, hy'⟩, hys⟩ a b ha hb hab
  refine ⟨⟨convex_stdSimplex ℝ _ hx hy ha hb hab, fun v hv => by simp [hx' v hv, hy' v hv]⟩,
    fun v hv => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · rw [show b = 1 by linarith]
    simpa using hys v hv
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hxs v hv)) (mul_nonneg hb (hys v hv).le)

theorem simplexBarycentre_mem_openSimplex [DecidableEq V] {s : Finset V} (hs : s.Nonempty) :
    simplexBarycentre s ∈ openSimplex s := by
  have hn := Finset.card_ne_zero.2 hs
  refine ⟨⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩, fun v hv => ?_⟩
  · simp only [simplexBarycentre]; split_ifs <;> positivity
  · simp [simplexBarycentre, Finset.sum_ite_mem, hn]
  · rw [simplexBarycentre, if_pos hv]; positivity

/-- The open simplex is the set of points of the closed simplex off the smaller closed simplices,
so it determines the vertices. -/
theorem eq_of_mem_openSimplex {s t : Finset V} {x : V → ℝ} (hs : x ∈ openSimplex s)
    (ht : x ∈ openSimplex t) : s = t :=
  Finset.ext fun v => ⟨fun h => by_contra fun h' => (hs.2 v h).ne' (ht.1.2 v h'),
    fun h => by_contra fun h' => (ht.2 v h).ne' (hs.1.2 v h')⟩

/-- A point of a closed simplex lies in the open simplex of its support. -/
theorem exists_subset_mem_openSimplex {s : Finset V} {x : V → ℝ} (hx : x ∈ closedSimplex s) :
    ∃ t ⊆ s, t.Nonempty ∧ x ∈ openSimplex t := by
  refine ⟨s.filter fun v => x v ≠ 0, Finset.filter_subset _ _, ?_, ⟨hx.1, fun v hv => ?_⟩,
    fun v hv => (hx.1.1 v).lt_of_ne (Ne.symm (Finset.mem_filter.1 hv).2)⟩
  · rw [Finset.filter_nonempty_iff]
    by_contra! h
    refine zero_ne_one (α := ℝ) (Eq.trans (Finset.sum_eq_zero fun v _ => ?_).symm hx.1.2)
    by_cases hv : v ∈ s
    exacts [h v hv, hx.2 v hv]
  · by_cases hvs : v ∈ s
    · simpa [hvs] using hv
    · exact hx.2 v hvs

/-- An open simplex on `k + 1` vertices is the image of the open cube of dimension `k` under a
continuous injective map which sends the closed cube into the closed simplex and the centre to the
barycentre. -/
theorem exists_barycentricCellMap [DecidableEq V] {s : Finset V} {k : ℕ} (hs : s.card = k + 1) :
    ∃ χ : (Fin k → ℝ) → V → ℝ, Continuous χ ∧ Function.Injective χ ∧
      χ '' ball 0 1 = openSimplex s ∧ MapsTo χ (closedBall 0 1) (closedSimplex s) ∧
        χ 0 = simplexBarycentre s := by
  classical
  let e : Fin (k + 1) ≃ s := (Finset.equivFinOfCardEq hs).symm
  let b := simplexBarycentre s
  let π : (Fin k → ℝ) → V → ℝ := fun w =>
    b + ∑ i, w i • ((Pi.single ((e i.succ : s) : V) (1 : ℝ) : V → ℝ) - Pi.single ((e 0 : s) : V) 1)
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  have hb := simplexBarycentre_mem_openSimplex hne
  have hval : ∀ {i j : Fin (k + 1)}, ((e i : s) : V) = e j ↔ i = j := fun {i j} =>
    ⟨fun h => e.injective (Subtype.ext h), fun h => by rw [h]⟩
  have hzero : ∀ w v, v ∉ s → π w v = 0 := fun w v hv => by
    have h : ∀ i : Fin (k + 1), v ≠ e i := fun i h => hv (h ▸ (e i).2)
    simp [π, b, hb.1.2 v hv, Finset.sum_apply, h]
  have hsum : ∀ w, ∑ v, π w v = 1 := fun w => by
    simp only [π, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
    rw [hb.1.1.2, Finset.sum_comm, Finset.sum_eq_zero fun i _ => ?_, add_zero]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [Pi.single_apply]
  have hsucc : ∀ w (i : Fin k), π w (e i.succ) = b (e i.succ) + w i := fun w i => by
    simp [π, Finset.sum_apply, Pi.single_apply, hval, Finset.sum_ite_eq]
  have hinj : Function.Injective π := fun u w h => funext fun i => by
    have := congrFun h (e i.succ)
    rwa [hsucc, hsucc, add_right_inj] at this
  have hcont : Continuous π := by fun_prop
  let Ω := π ⁻¹' openSimplex s
  have hΩ : Ω = ⋂ v ∈ s, {w | 0 < π w v} := by
    ext w
    simp only [mem_preimage, mem_iInter₂, Ω]
    refine ⟨fun h => h.2, fun h => ⟨⟨⟨fun v => ?_, hsum w⟩, hzero w⟩, h⟩⟩
    by_cases hv : v ∈ s
    exacts [(h v hv).le, (hzero w v hv).ge]
  have hopen : IsOpen Ω := hΩ ▸ isOpen_biInter_finset fun v _ =>
    isOpen_lt continuous_const ((continuous_apply v).comp hcont)
  have hconv : Convex ℝ Ω := fun u hu w hw a c ha hc hac => by
    have : π (a • u + c • w) = a • π u + c • π w := by
      simp only [π, Pi.add_apply, Pi.smul_apply, smul_add, Finset.smul_sum, smul_smul,
        smul_eq_mul, add_smul, Finset.sum_add_distrib]
      rw [add_add_add_comm, ← add_smul, hac, one_smul]
    show π _ ∈ openSimplex s
    rw [this]
    exact convex_openSimplex s hu hw ha hc hac
  have h0 : π 0 = b := by simp [π]
  have hnhds : Ω ∈ 𝓝 (0 : Fin k → ℝ) := hopen.mem_nhds
    (show π 0 ∈ openSimplex s by rw [h0]; exact hb)
  have hbdd : IsBounded Ω := (isBounded_iff_subset_closedBall 0).2 ⟨2, fun w hw => by
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => ?_)
    have h1 := hw.1.1.1 (e i.succ)
    have h2 : π w (e i.succ) ≤ 1 := by
      rw [← hw.1.1.2]
      exact Finset.single_le_sum (fun v _ => hw.1.1.1 v) (Finset.mem_univ _)
    have h3 := hb.1.1.1 (e i.succ)
    have h4 : b (e i.succ) ≤ 1 := by
      rw [← hb.1.1.2]
      exact Finset.single_le_sum (fun v _ => hb.1.1.1 v) (Finset.mem_univ _)
    rw [hsucc] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith⟩
  let h := gaugeRescaleHomeomorph (ball (0 : Fin k → ℝ) 1) Ω (convex_ball _ _)
    (ball_mem_nhds _ one_pos) ((NormedSpace.isVonNBounded_iff' ℝ).2 ⟨1, fun x hx =>
      (mem_ball_zero_iff.1 hx).le⟩) hconv hnhds ((NormedSpace.isVonNBounded_iff ℝ).2 hbdd)
  have hball : h '' ball 0 1 = Ω := by
    have := image_gaugeRescaleHomeomorph_interior (convex_ball (0 : Fin k → ℝ) 1)
      (ball_mem_nhds _ one_pos) ((NormedSpace.isVonNBounded_iff' ℝ).2 ⟨1, fun x hx =>
        (mem_ball_zero_iff.1 hx).le⟩) hconv hnhds ((NormedSpace.isVonNBounded_iff ℝ).2 hbdd)
    rwa [isOpen_ball.interior_eq, hopen.interior_eq] at this
  refine ⟨π ∘ h, hcont.comp h.continuous, hinj.comp h.injective, ?_, fun v hv => ?_, ?_⟩
  · rw [image_comp, hball]
    refine Subset.antisymm (image_preimage_subset π _) fun x hx => ?_
    refine ⟨fun i => x (e i.succ) - b (e i.succ), ?_⟩
    have hπ : π (fun i => x (e i.succ) - b (e i.succ)) = x := by
      set w : Fin k → ℝ := fun i => x (e i.succ) - b (e i.succ)
      have hs' : ∀ i : Fin k, π w (e i.succ) = x (e i.succ) := fun i => by
        rw [hsucc]; simp [w]
      funext v
      by_cases hv : v ∈ s
      · obtain ⟨j, rfl⟩ : ∃ j, v = e j := ⟨e.symm ⟨v, hv⟩, by simp⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · have key : ∀ y : V → ℝ, (∀ u ∉ s, y u = 0) → ∑ u, y u = 1 →
              y (e 0) = 1 - ∑ i : Fin k, y (e i.succ) := fun y hy h1 => by
            rw [eq_sub_iff_add_eq, ← Fin.sum_univ_succ fun j => y (e j), ← h1,
              ← Finset.sum_subset (Finset.subset_univ s) fun u _ hu => hy u hu,
              ← Finset.sum_coe_sort s y]
            exact e.sum_comp fun u => y u
          rw [key _ (hzero w) (hsum w), key x hx.1.2 hx.1.1.2,
            Finset.sum_congr rfl fun i _ => hs' i]
        · exact hs' i
      · rw [hzero w v hv, hx.1.2 v hv]
    exact ⟨show π _ ∈ openSimplex s by rw [hπ]; exact hx, hπ⟩
  · have hcl : h v ∈ closure Ω := by
      rw [← hball]
      exact image_closure_subset_closure_image h.continuous
        ⟨v, by rwa [closure_ball _ one_ne_zero], rfl⟩
    have hΩs : MapsTo π Ω (closedSimplex s) := fun x hx => hx.1
    exact (isClosed_closedSimplex s).closure_subset (map_mem_closure (f := π) hcont hcl hΩs)
  · show π (h 0) = b
    rw [show h 0 = 0 from gaugeRescale_zero _ _, h0]

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [T2Space M] (T : SmoothTriangulation n M)

/-- Every smooth triangulation of a Hausdorff manifold has a finite cell structure centred at the
barycentres. -/
theorem exists_isBarycentricCellStructure :
    ∃ C : CWComplex (univ : Set M), RelCWComplex.Finite (univ : Set M) ∧
      T.IsBarycentricCellStructure := by
  classical
  let cell : ℕ → Type := fun k => {s : Finset (Fin T.numVertices) // s ∈ T.complex.faces ∧
    s.card = k + 1}
  have hfin : ∀ k, _root_.Finite (cell k) := fun k =>
    _root_.Finite.of_injective (fun s : cell k => s.1) Subtype.val_injective
  have hevent : ∀ᶠ k in Filter.atTop, IsEmpty (cell k) :=
    Filter.eventually_atTop.2 ⟨T.numVertices, fun k hk => ⟨fun s => by
      have := s.1.card_le_univ
      rw [Fintype.card_fin, s.2.2] at this
      omega⟩⟩
  choose χ hχc hχi hχball hχmaps hχ0 using
    fun k (s : cell k) => exists_barycentricCellMap s.2.2
  have hsub : ∀ s ∈ T.complex.faces, closedSimplex s ⊆ geometricRealization T.complex :=
    fun s hs x hx => mem_iUnion₂.2 ⟨s, hs, hx⟩
  let ψ : ∀ k, cell k → (Fin k → ℝ) → M := fun k s v =>
    T.homeo (if h : χ k s v ∈ geometricRealization T.complex then ⟨_, h⟩
      else ⟨_, hsub s.1 s.2.1 (hχmaps k s (mem_closedBall_self zero_le_one))⟩)
  have hψ : ∀ k (s : cell k) v, v ∈ closedBall (0 : Fin k → ℝ) 1 →
      ((T.homeo.symm (ψ k s v) : geometricRealization T.complex) : Fin T.numVertices → ℝ) =
        χ k s v := fun k s v hv => by
    simp only [ψ, dif_pos (hsub s.1 s.2.1 (hχmaps k s hv)), Homeomorph.symm_apply_apply]
  have hψinj : ∀ k (s : cell k), InjOn (ψ k s) (closedBall 0 1) := fun k s u hu v hv huv =>
    hχi k s (by rw [← hψ k s u hu, ← hψ k s v hv, huv])
  have hψball : ∀ k (s : cell k), ψ k s '' ball 0 1 = T.openSimplexImage s.1 := fun k s => by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨T.homeo.symm (ψ k s v), ?_, T.homeo.apply_symm_apply _⟩
      rw [mem_preimage, hψ k s v (ball_subset_closedBall hv), ← hχball k s]
      exact mem_image_of_mem _ hv
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨v, hv, hvx⟩ := (hχball k s).symm.subset hx
      refine ⟨v, hv, T.homeo.symm.injective (Subtype.ext ?_)⟩
      rw [hψ k s v (ball_subset_closedBall hv), hvx, Homeomorph.symm_apply_apply]
  have hψcont : ∀ k (s : cell k), ContinuousOn (ψ k s) (closedBall 0 1) := fun k s =>
    T.homeo.continuous.comp_continuousOn (IsInducing.subtypeVal.continuousOn_iff.2
      ((hχc k s).continuousOn.congr fun v hv => by
        simp only [Function.comp_apply, dif_pos (hsub s.1 s.2.1 (hχmaps k s hv))]))
  -- a point in an open simplex is the image of a point of the cube of that simplex
  have hcover : ∀ (z : M) (t : Finset (Fin T.numVertices)), t ∈ T.complex.faces →
      z ∈ T.openSimplexImage t → ∃ k, ∃ s : cell k, s.1 = t ∧ z ∈ ψ k s '' ball 0 1 := by
    intro z t ht hz
    obtain ⟨k, hk⟩ : ∃ k, t.card = k + 1 :=
      ⟨t.card - 1, by have := ((T.complex.isRelLowerSet_faces ht).1).card_pos; omega⟩
    exact ⟨k, ⟨t, ht, hk⟩, rfl, by rwa [hψball]⟩
  have hface : ∀ x : geometricRealization T.complex, ∀ s ∈ T.complex.faces,
      x.1 ∈ closedSimplex s → ∃ t ⊆ s, t ∈ T.complex.faces ∧ T.homeo x ∈ T.openSimplexImage t := by
    intro x s hs hx
    obtain ⟨t, hts, htne, hxt⟩ := exists_subset_mem_openSimplex hx
    exact ⟨t, hts, (T.complex.isRelLowerSet_faces hs).2 hts htne, ⟨x, hxt, rfl⟩⟩
  let C : CWComplex (univ : Set M) := CWComplex.mkFinite univ cell
    (fun k s => ((hψinj k s).mono ball_subset_closedBall).toPartialEquiv (ψ k s) (ball 0 1))
    hevent hfin (fun _ _ => rfl) hψcont (fun k s => ?_) ?_ (fun k s v hv => ?_) ?_
  case refine_1 =>
    -- the inverse is continuous, being the inverse of an injective map of a compact cube
    show ContinuousOn (Function.invFunOn (ψ k s) (ball 0 1)) (ψ k s '' ball 0 1)
    have hemb : IsEmbedding ((closedBall (0 : Fin k → ℝ) 1).domRestrict (ψ k s)) :=
      ((hψcont k s).domRestrict.isClosedEmbedding (hψinj k s).injective).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    let g : ψ k s '' ball 0 1 → closedBall (0 : Fin k → ℝ) 1 := fun y =>
      ⟨Function.invFunOn (ψ k s) (ball 0 1) y, ball_subset_closedBall (Function.invFunOn_mem y.2)⟩
    have hg : Continuous g := hemb.continuous_iff.2 <| continuous_subtype_val.congr fun y =>
      (Function.invFunOn_eq y.2).symm
    exact continuous_subtype_val.comp hg
  case refine_2 =>
    rintro ⟨k, s⟩ - ⟨l, t⟩ - hne
    refine disjoint_left.2 fun z hzs hzt => ?_
    change z ∈ ψ k s '' ball 0 1 at hzs
    change z ∈ ψ l t '' ball 0 1 at hzt
    rw [hψball] at hzs hzt
    obtain ⟨x, hx, rfl⟩ := hzs
    obtain ⟨y, hy, hxy⟩ := hzt
    obtain rfl : y = x := T.homeo.injective hxy
    have hst : s.1 = t.1 := eq_of_mem_openSimplex hx hy
    obtain rfl : k = l := by
      have h₁ := s.2.2
      rw [hst, t.2.2] at h₁
      omega
    exact hne (by rw [Subtype.ext hst])
  case refine_3 =>
    have hv' : v ∈ closedBall (0 : Fin k → ℝ) 1 := sphere_subset_closedBall hv
    obtain ⟨t, hts, ht, hzt⟩ := hface (T.homeo.symm (ψ k s v)) s.1 s.2.1
      (by rw [hψ k s v hv']; exact hχmaps k s hv')
    rw [Homeomorph.apply_symm_apply] at hzt
    obtain ⟨m, t', rfl, htv⟩ := hcover _ t ht hzt
    have hne : t'.1 ≠ s.1 := fun h => by
      obtain ⟨w, hw, hwv⟩ : ψ k s v ∈ ψ k s '' ball 0 1 := by rw [hψball, ← h]; exact hzt
      obtain rfl := hψinj k s (ball_subset_closedBall hw) hv' hwv
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hw
      exact lt_irrefl _ hw
    have hmk : m < k := by
      have := Finset.card_lt_card (hts.ssubset_of_ne hne)
      rw [t'.2.2, s.2.2] at this
      omega
    exact mem_iUnion₂.2 ⟨m, hmk, mem_iUnion.2 ⟨t', image_mono ball_subset_closedBall htv⟩⟩
  case refine_4 =>
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (T.homeo.symm z).2
    obtain ⟨t, -, ht, hzt⟩ := hface _ u hu hxu
    rw [Homeomorph.apply_symm_apply] at hzt
    obtain ⟨k, s, -, hz⟩ := hcover z t ht hzt
    exact mem_iUnion₂.2 ⟨k, s, image_mono ball_subset_closedBall hz⟩
  refine ⟨C, CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _,
    ⟨⟨fun a => ⟨a.2.1, a.2.2.1⟩, fun s => ⟨s.1.card - 1, s.1, s.2, by
      have := ((T.complex.isRelLowerSet_faces s.2).1).card_pos
      omega⟩, ?_, fun s => rfl⟩, fun a => ⟨a.2.2.2, hψball a.1 a.2⟩⟩, fun a => ?_⟩
  · rintro ⟨k, s, hs, hk⟩
    obtain rfl : s.card - 1 = k := by omega
    rfl
  · refine ⟨T.homeo.symm (ψ a.1 a.2 0), ⟨a.2.1, a.2.2.1, ?_⟩, T.homeo.apply_symm_apply _⟩
    rw [hψ _ _ _ (mem_closedBall_self zero_le_one), hχ0]

end SmoothTriangulation

end Canon

end
