/-
A thin window around the circles of a decomposing surface in one annulus.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.CircleSqueeze
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.FingerPaths
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.FingerProfile
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneChain
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneWindow
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.TubeBox

/-!
# The window of the circle case

Bad circles in an annulus are squeezed above the suture.  There they form a chain from the upper
edge to the suture, and below the suture the annulus is free of the surface.  The gaps between
consecutive circles are different regions off the walls, as each circle separates the edges, so one
lane crosses the upper edge, every circle once, the suture and the lower edge, and becomes a window
in which each circle has one level.

## Main results

* `Sutured.GoodSurface.exists_circleWindow`: the window, when the circles are above the suture.
* `Sutured.GoodSurface.exists_finger_window_of_circle`: the window for the finger move.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

attribute [local instance] boundaryCharts isManifold_boundaryCharts curveCharts
  isManifold_curveCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- On one side of the level of a box all small points are joined to a point joined to the axis. -/
theorem eventually_joinedIn_side {B : EuclideanHalfSpace 3 → M} (hB : IsBox B) {U : Set M} {a : M}
    {I : Set ℝ} (hI : Convex ℝ I)
    (hU : ∀ᶠ q : ℝ × ℝ in 𝓝 0, q.2 ∈ I → B (point 0 q.1 q.2) ∈ U)
    (ha : ∃ᶠ b in 𝓝[I] (0 : ℝ), JoinedIn U a (B (point 0 0 b))) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, q.2 ∈ I → JoinedIn U a (B (point 0 q.1 q.2)) := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨b, hb, hbI, hbr⟩ := (ha.and_eventually (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hr)))).exists
  have hb0 : ((0 : ℝ), b) ∈ Metric.closedBall (0 : ℝ × ℝ) r ∩ LinearMap.snd ℝ ℝ ℝ ⁻¹' I := by
    refine ⟨?_, hbI⟩
    rw [Real.dist_eq, sub_zero] at hbr
    simpa [Prod.norm_def, hr.le] using hbr
  have hpc := (((convex_closedBall (0 : ℝ × ℝ) r).inter
    (hI.linear_preimage (LinearMap.snd ℝ ℝ ℝ))).isPathConnected ⟨_, hb0⟩).image'
    (f := fun q : ℝ × ℝ => B (point 0 q.1 q.2)) (hB.contMDiff.continuous.comp
      (continuous_point.comp (continuous_const.prodMk
        (continuous_fst.prodMk continuous_snd)))).continuousOn
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) hr] with q hq hqI
  refine hb.trans ((hpc.joinedIn _ (mem_image_of_mem _ hb0) _
    (mem_image_of_mem _ ⟨hq, hqI⟩)).mono ?_)
  rintro _ ⟨q', hq', rfl⟩
  exact hball hq'.1 hq'.2

/-- An open half of an annulus is the boundary without the rest. -/
theorem mem_openHalf_of_notMem_offHalf (hT : γ.tori = ∅) {i : Fin γ.numAnnuli} {σ : ℤˣ} {q : M}
    (hq : q ∈ (𝓡∂ 3).boundary M) (h : q ∉ offHalf γ i σ) : q ∈ openHalf γ i σ := by
  rw [γ.boundary_eq, hT, union_empty] at hq
  rcases hq with hq | hq
  · exact absurd (Or.inl (Or.inl hq)) h
  obtain ⟨j, ⟨w, t⟩, ⟨ht : -1 < t, ht' : t < 1⟩, rfl⟩ := mem_iUnion.1 hq
  rcases eq_or_ne j i with rfl | hji
  · refine collar_mem_openHalf_iff.2 ⟨?_, ?_⟩
    · by_contra hle
      refine h (Or.inl (Or.inr (collar_mem_closedHalf_iff.2 ?_)))
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at hle ⊢ <;>
        constructor <;> linarith
    · rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> linarith
  · refine absurd (show γ.collar j (w, t) ∈ offHalf γ i σ from
      Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, mem_image_of_mem _ ?_⟩)) h
    exact ⟨ht.le, ht'.le⟩

variable (S : DecomposingSurface γ) (i : Fin γ.numAnnuli)

/-- **The window of the circles above the suture.**  When an annulus has a bad curve and all of
the trace there lies strictly between the suture and the upper edge, a thin window of the surface
with shortened fibres has one level on each of these circles and no other. -/
theorem exists_circleWindow (hT : γ.tori = ∅)
    (hne : ∃ C ∈ badCurves S, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})
    (habove : ∀ p : Circle × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → γ.collar i p ∈ S.carrier →
      p.2 ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : 0 < w) :
    ∃ (κ : ℝ) (hκ : κ ∈ Ioc (0 : ℝ) 1) (W : Window (S.shrink hT hκ)),
      W.width ≤ w ∧ W.levels.Nonempty ∧ (∀ c ∈ W.levels, c ∈ Icc (1 / 4 : ℝ) (3 / 4)) ∧
      (∀ x y, W.chart y = curvePoint (S.shrink hT hκ) x →
        curve (S.shrink hT hκ) x ∈ badCurves (S.shrink hT hκ) ∧
          ∃ i, curve (S.shrink hT hκ) x ⊆ γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1}) ∧
      ∀ x x' y y', W.chart y = curvePoint (S.shrink hT hκ) x →
        W.chart y' = curvePoint (S.shrink hT hκ) x' →
        curve (S.shrink hT hκ) x = curve (S.shrink hT hκ) x' → y.1 2 = y'.1 2 := by
  classical
  have hinjc := (γ.collar_isEmbedding i).injective
  have hpos : ∀ C ∈ badCurves S, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} →
      C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1} := fun C hC hCi q hq => by
    obtain ⟨x, rfl, -⟩ := hC
    obtain ⟨p, hp, rfl⟩ := hCi hq
    exact ⟨p, habove p (Ioo_subset_Icc_self hp) (curve_subset S x hq).1, rfl⟩
  obtain ⟨n, x, hxi, hxr, -, -, hev⟩ := exists_circle_chain S i hne hpos
  set U : Set M := (𝓡∂ 3).boundary M \ walls S with hU
  set O : Set M := γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1} with hO
  have hOeq : openHalf γ i 1 = O := by simp [openHalf, hO]
  have hlow : openHalf γ i (-1) = γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 0} := by
    refine congrArg (γ.collar i '' ·) (ext fun p => ?_)
    simp only [mem_ofPred_eq, mem_Ioo, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hOU : O \ S.carrier ⊆ U := hOeq ▸ openHalf_sdiff_subset S i 1
  set xm : ℕ → (𝓡∂ 2).boundary S.Surface := fun m =>
    x ⟨min m n, Nat.lt_succ_of_le (min_le_right m n)⟩ with hxm
  have hxe : ∀ m (hm : m < n + 1), xm m = x ⟨m, hm⟩ := fun m hm =>
    congrArg x (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 hm)))
  have hbad : ∀ m, curve S (xm m) ∈ badCurves S ∧ curve S (xm m) ⊆ O := fun m => by
    obtain ⟨hb, hs⟩ := hxr.subset
      (mem_range_self (f := fun j => curve S (x j)) ⟨min m n, _⟩)
    exact ⟨hb, hpos _ hb hs⟩
  have hxinj : ∀ j ≤ n, ∀ k ≤ n, curve S (xm j) = curve S (xm k) → j = k := fun j hj k hk h => by
    rw [hxe j (Nat.lt_succ_of_le hj), hxe k (Nat.lt_succ_of_le hk)] at h
    exact congrArg Fin.val (hxi h)
  have hinjT := S.isDecomposingTube.2.1.injective
  have hcar : ∀ p t, S.tube (p, t) ∈ S.carrier → t = 0 := by
    rintro p t ⟨⟨p', t'⟩, (rfl : t' = 0), h⟩
    exact (congrArg Prod.snd (hinjT h)).symm
  have hOA' : O ⊆ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨by linarith [hp.1], hp.2.le⟩, rfl⟩
  have hOline : ∀ {q : M}, q ∈ O → ∀ j, q ∉ γ.collar j '' {q | q.2 ∈ ({-1, 0, 1} : Set ℝ)} := by
    rintro _ ⟨p, hp, rfl⟩ j ⟨p', hp', he⟩
    obtain rfl : j = i := by
      by_contra hne'
      exact disjoint_left.1 (γ.collar_disjoint hne') ⟨p', he⟩ (mem_range_self p)
    rw [hinjc he] at hp'
    rcases hp' with h | h | (h : p.2 = 1) <;> linarith [hp.1, hp.2]
  have hOev : ∀ {X : Type} [TopologicalSpace X] {F : X → M}, Continuous F →
      (∀ y, F y ∈ (𝓡∂ 3).boundary M) → ∀ {y₀}, F y₀ ∈ O → ∀ᶠ y in 𝓝 y₀, F y ∈ O := by
    intro X _ F hF hb y₀ hy₀
    have h0 : F y₀ ∉ offHalf γ i 1 := by
      obtain ⟨⟨w₀, t⟩, ⟨ht : 0 < t, ht' : t < 1⟩, he⟩ := hy₀
      rw [← he]
      rintro (((h | h) | h) | h)
      · rw [γ.mem_rPlus_iff] at h; linarith
      · rw [γ.mem_rMinus_iff] at h; linarith
      · obtain ⟨h₁, -⟩ := collar_mem_closedHalf_iff.1 h
        push_cast at h₁
        linarith
      · obtain ⟨⟨j, hji⟩, p, -, h'⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (γ.collar_disjoint hji) ⟨p, h'⟩ (mem_range_self _)
    filter_upwards [hF.continuousAt.eventually ((isClosed_offHalf i 1).isOpen_compl.mem_nhds h0)]
      with y hy
    exact hOeq ▸ mem_openHalf_of_notMem_offHalf hT (hb y) hy
  -- short fibres and the joins of the chain
  obtain ⟨ε, hε, hfib, hjoins⟩ : ∃ ε > (0 : ℝ),
      (∀ m ≤ n, ∀ t, |t| < ε → S.tube ((xm m).1, t) ∈ O) ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
        JoinedIn ((O \ S.carrier) ∪ {γ.collar i (1, (1 : ℝ))}) (γ.collar i (1, (1 : ℝ)))
          (S.tube ((xm 0).1, t)) ∧
        (∀ m < n, JoinedIn (O \ S.carrier) (S.tube ((xm m).1, -t)) (S.tube ((xm (m + 1)).1, t))) ∧
        JoinedIn ((O \ S.carrier) ∪ {γ.collar i (1, (0 : ℝ))})
          (S.tube ((xm n).1, -t)) (γ.collar i (1, (0 : ℝ))) := by
    have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ m ∈ Finset.range (n + 1), S.tube ((xm m).1, t) ∈ O :=
      (Finset.eventually_all _).2 fun m _ => hOev
        (S.isDecomposingTube.1.continuous.comp (continuous_const.prodMk continuous_id))
        (fun t => tube_mem_boundary S (xm m) t) ((hbad m).2 (mem_curve_self S (xm m)))
    obtain ⟨e₁, he₁, h₁'⟩ := Metric.eventually_nhds_iff.1 h₁
    obtain ⟨e₂, he₂, h₂'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun m hm t ht => h₁' (by
      rw [Real.dist_eq, sub_zero]; exact ht.trans_le (min_le_left _ _)) m
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm)), fun t ht => ?_⟩
    obtain ⟨a, b, c⟩ := h₂' ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    refine ⟨by rwa [hxe 0 n.succ_pos], fun m hm => ?_, by rwa [hxe n n.lt_succ_self]⟩
    rw [hxe m (by omega), hxe (m + 1) (by omega)]
    exact b ⟨m, hm⟩
  set t₀ : ℝ := ε / 2 with ht₀
  have ht₀I : t₀ ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  obtain ⟨hfirst, hmid, hlast⟩ := hjoins t₀ ht₀I
  set g : ℕ → M := fun m => if m ≤ n then S.tube ((xm m).1, t₀)
    else if m = n + 1 then S.tube ((xm n).1, -t₀) else γ.collar i (1, -1 / 2) with hg
  have hgle : ∀ m ≤ n, g m = S.tube ((xm m).1, t₀) := fun m hm => by simp [hg, hm]
  have hgn : g (n + 1) = S.tube ((xm n).1, -t₀) := by simp [hg]
  have hgl : g (n + 2) = γ.collar i (1, -1 / 2) := by simp [hg]
  have hOS : ∀ m ≤ n, ∀ t, |t| < ε → t ≠ 0 → S.tube ((xm m).1, t) ∈ O \ S.carrier :=
    fun m hm t ht h0 => ⟨hfib m hm t ht, fun h => h0 (hcar _ _ h)⟩
  have hgU : ∀ m ≤ n + 1, g m ∈ O \ S.carrier := fun m hm => by
    rcases Nat.lt_or_eq_of_le hm with h | rfl
    · rw [hgle m (by omega)]
      exact hOS m (by omega) _ (by rw [abs_of_pos ht₀I.1]; exact ht₀I.2) ht₀I.1.ne'
    · rw [hgn]
      exact hOS n le_rfl _ (by rw [abs_neg, abs_of_pos ht₀I.1]; exact ht₀I.2)
        (neg_ne_zero.2 ht₀I.1.ne')
  have hnext : ∀ m ≤ n, JoinedIn (O \ S.carrier) (S.tube ((xm m).1, -t₀)) (g (m + 1)) :=
    fun m hm => by
      rcases Nat.lt_or_eq_of_le hm with h | rfl
      · rw [hgle (m + 1) h]
        exact hmid m h
      · rw [← hgn]
        exact JoinedIn.refl (hgU _ le_rfl)
  have hseg : ∀ m ≤ n, ∀ (J : Set ℝ), Convex ℝ J → J ⊆ Ioo (-ε) ε → ∀ t ∈ J, ∀ t' ∈ J,
      JoinedIn ((fun r => S.tube ((xm m).1, r)) '' J) (S.tube ((xm m).1, t))
        (S.tube ((xm m).1, t')) := fun m _ J hJ _ t ht t' ht' =>
    ((hJ.isPathConnected ⟨t, ht⟩).image' (S.isDecomposingTube.1.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn).joinedIn _
      (mem_image_of_mem _ ht) _ (mem_image_of_mem _ ht')
  have hupper : ∀ m ≤ n, ∀ t ∈ Ioo (0 : ℝ) ε, JoinedIn U (g m) (S.tube ((xm m).1, t)) :=
    fun m hm t ht => by
      rw [hgle m hm]
      refine (hseg m hm (Ioo 0 ε) (convex_Ioo 0 ε) (Ioo_subset_Ioo_left (by linarith)) _ ht₀I _
        ht).mono ?_
      rintro _ ⟨r, hr, rfl⟩
      exact hOU (hOS m hm r (by rw [abs_of_pos hr.1]; exact hr.2) hr.1.ne')
  have hunder : ∀ m ≤ n, ∀ t ∈ Ioo (-ε) (0 : ℝ),
      JoinedIn U (g (m + 1)) (S.tube ((xm m).1, t)) := fun m hm t ht => by
    refine ((hnext m hm).mono hOU).symm.trans ((hseg m hm (Ioo (-ε) 0) (convex_Ioo _ _)
      (Ioo_subset_Ioo_right hε.le) (-t₀) ⟨by linarith [ht₀I.2], by linarith [ht₀I.1]⟩ _ ht).mono ?_)
    rintro _ ⟨r, hr, rfl⟩
    exact hOU (hOS m hm r (by rw [abs_of_neg hr.2]; linarith [hr.1]) hr.2.ne)
  -- the boxes
  obtain ⟨B₁, ζ₁, hB₁, hζ₁, hf₁⟩ :=
    exists_wallBox (γ := γ) i 1 (1 : ℝ) (s := -1) (Or.inr rfl)
  obtain ⟨B₀, ζ₀, hB₀, hζ₀, hf₀⟩ :=
    exists_wallBox (γ := γ) i 1 (0 : ℝ) (s := -1) (Or.inr rfl)
  obtain ⟨B₂, ζ₂, hB₂, hζ₂, hf₂⟩ :=
    exists_wallBox (γ := γ) i 1 (-1 : ℝ) (s := -1) (Or.inr rfl)
  choose T Q hTb hQ₀ hTf using fun j => exists_tubeBox S (xm j)
  set B : ℕ → EuclideanHalfSpace 3 → M := fun m =>
    if m = 0 then B₁ else if m ≤ n + 1 then T (m - 1) ∘ reflect
    else if m = n + 2 then B₀ else B₂ with hB
  have hb1 : B 0 = B₁ := by simp [hB]
  have hbt : ∀ j ≤ n, B (j + 1) = T j ∘ reflect := fun j hj => by simp [hB, hj]
  have hb0 : B (n + 2) = B₀ := by simp [hB]
  have hb2 : B (n + 3) = B₂ := by simp [hB]
  have hcases : ∀ m ≤ n + 3, m = 0 ∨ (∃ j ≤ n, m = j + 1) ∨ m = n + 2 ∨ m = n + 3 := fun m hm => by
    rcases m with - | m
    · exact Or.inl rfl
    · rcases le_or_gt m n with h | h
      · exact Or.inr (Or.inl ⟨m, h, rfl⟩)
      · omega
  have hp0 : ∀ {B' : EuclideanHalfSpace 3 → M} {ζ : ℝ → Circle} {c : ℝ},
      (∀ y, y.1 0 = 0 → B' y = γ.collar i (ζ (y.1 1), c + -1 * y.1 2)) →
      ∀ u v, B' (point 0 u v) = γ.collar i (ζ u, c - v) := fun hf u v => by
    rw [hf _ (by simp)]
    simp [sub_eq_add_neg]
  have hTp : ∀ j y, T j (reflect y) = S.tube (Q j (y.1 0, y.1 1), -y.1 2) := fun j y => by
    rw [hTf, reflect_apply, val_point]
    simp [max_eq_left y.2]
  have hTp0 : ∀ j u v, T j (reflect (point 0 u v)) = S.tube (Q j (0, u), -v) := fun j u v => by
    rw [hTp]
    simp
  have hTcurve : ∀ j u, T j (reflect (point 0 u 0)) ∈ curve S (xm j) := fun j u => by
    refine subset_curve S (isPreconnected_range (f := fun u => T j (reflect (point 0 u 0)))
      ((hTb j).contMDiff.continuous.comp (reflect.continuous.comp (continuous_point.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))))) ?_ ⟨0, ?_⟩ ⟨u, rfl⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨?_, ((hTb j).comp_reflect).boundary _ (by simp)⟩
      show T j (reflect (point 0 v 0)) ∈ S.carrier
      rw [hTp0, neg_zero]
      exact mem_image_of_mem S.tube rfl
    · show T j (reflect (point 0 0 0)) = S.tube ((xm j).1, 0)
      rw [hTp0, neg_zero, hQ₀]
  have hoffc : ∀ (z : Circle) (c : ℝ), c ∈ ({-1, 0, 1} : Set ℝ) →
      γ.collar i (z, c) ∉ S.carrier := fun z c hc h => by
    have h' := habove (z, c) ⟨by rcases hc with e | e | (e : c = 1) <;> norm_num [e],
      by rcases hc with e | e | (e : c = 1) <;> norm_num [e]⟩ h
    rcases hc with e | e | (e : c = 1) <;> linarith [h'.1, h'.2]
  have hwallQ : ∀ {B' : EuclideanHalfSpace 3 → M} {ζ : ℝ → Circle} {c : ℝ},
      c ∈ ({-1, 0, 1} : Set ℝ) → IsBox B' →
      (∀ y, y.1 0 = 0 → B' y = γ.collar i (ζ (y.1 1), c + -1 * y.1 2)) →
      ∀ᶠ q : ℝ × ℝ in 𝓝 0, B' (point 0 q.1 q.2) ∈ walls S ↔ q.2 = 0 := fun hc hB' hf =>
    eventually_mem_walls_iff S hc (Or.inr rfl) hB' hf (by rw [hp0 hf, sub_zero]; exact hoffc _ _ hc)
  have hIsBox : ∀ m ≤ n + 3, IsBox (B m) := fun m hm => by
    rcases hcases m hm with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · rwa [hb1]
    · rw [hbt j hj]; exact (hTb j).comp_reflect
    · rwa [hb0]
    · rwa [hb2]
  have hQ : ∀ m ≤ n + 3, ∀ᶠ q : ℝ × ℝ in 𝓝 0, B m (point 0 q.1 q.2) ∈ walls S ↔ q.2 = 0 := by
    intro m hm
    rcases hcases m hm with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · rw [hb1]; exact hwallQ (by simp) hB₁ hf₁
    · rw [hbt j hj]
      have hc : Continuous fun q : ℝ × ℝ => T j (reflect (point 0 q.1 q.2)) :=
        (hTb j).contMDiff.continuous.comp (reflect.continuous.comp (continuous_point.comp
          (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))
      filter_upwards [hOev hc (fun q => (hTb j).comp_reflect.boundary _ (by simp))
        (y₀ := (0 : ℝ × ℝ)) ((hbad j).2 (hTcurve j 0))] with q hq
      refine ⟨fun h => ?_, fun h => Or.inl ?_⟩
      · rcases h with h | h
        · rw [comp_apply, hTp0] at h
          exact neg_eq_zero.1 (hcar _ _ h)
        · obtain ⟨k, hk⟩ := mem_iUnion.1 h
          exact absurd hk (hOline hq k)
      · rw [comp_apply, hTp0, h, neg_zero]
        exact mem_image_of_mem S.tube rfl
    · rw [hb0]; exact hwallQ (by simp) hB₀ hf₀
    · rw [hb2]; exact hwallQ (by simp) hB₂ hf₂
  -- different gaps
  have hgcl : ∀ k < n + 3, ∃ σ, g k ∈ U ∧ g k ∈ openHalf γ i σ ∧ (k = n + 2 ↔ σ = -1) := by
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with h | rfl
    · exact ⟨1, hOU (hgU k (by omega)), hOeq ▸ (hgU k (by omega)).1,
        iff_of_false (by omega) (by decide)⟩
    · rw [hgl]
      have h : γ.collar i ((1 : Circle), (-1 / 2 : ℝ)) ∈ openHalf γ i (-1) :=
        hlow ▸ ⟨(1, -1 / 2), by constructor <;> norm_num, rfl⟩
      refine ⟨-1, openHalf_sdiff_subset S i (-1) ⟨h, fun hc => ?_⟩, h, iff_of_true rfl rfl⟩
      linarith [(habove ((1 : Circle), (-1 / 2 : ℝ)) (by constructor <;> norm_num) hc).1]
  have hhalf : ∀ {σ : ℤˣ}, openHalf γ i σ ⊆ closedHalf γ i σ := by
    rintro σ _ ⟨p, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨p, ⟨h₁.le, h₂.le⟩, rfl⟩
  have hPhalf : ∀ {a : M} {σ : ℤˣ}, a ∈ U → a ∈ closedHalf γ i σ →
      pathComponentIn U a ⊆ closedHalf γ i σ := fun haU hac =>
    subset_closedHalf S hT i _ (isPathConnected_pathComponentIn haU).isConnected.isPreconnected
      (fun q hq => (JoinedIn.mem hq).2) ⟨_, mem_pathComponentIn_self haU, hac⟩
  have hsep : ∀ j k, j < k → k < n + 3 → ¬JoinedIn U (g j) (g k) := by
    intro j k hjk hk hJ
    obtain ⟨σ, hU', hσ, hσi⟩ := hgcl j (by omega)
    obtain rfl : σ = 1 := (Int.units_eq_one_or σ).resolve_right fun h => by
      have := hσi.2 h; omega
    have hP := hPhalf hU' (hhalf hσ)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hk' | rfl
    swap
    · have := hP hJ
      rw [hgl, collar_mem_closedHalf_iff] at this
      norm_num at this
    set A : Set M := γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ curve S (xm j)
    have hOA : O \ S.carrier ⊆ A := fun q ⟨hq, hqS⟩ =>
      ⟨hOA' hq,
        fun h => hqS (curve_subset S _ h).1⟩
    have hedge : ∀ c ∈ Icc (-1 : ℝ) 1, (c ≤ 0 ∨ c = 1) → γ.collar i ((1 : Circle), c) ∈ A :=
      fun c hc hc' => ⟨mem_image_of_mem _ hc, fun h => by
        have h' := hinjc.mem_set_image.1 ((hbad j).2 h)
        rcases hc' with hc' | hc' <;> linarith [h'.1, h'.2]⟩
    have hcross : ∀ m ≤ n, m ≠ j → JoinedIn A (g m) (g (m + 1)) := fun m hm hmj => by
      rw [hgle m hm]
      refine ((hseg m hm (Ioo (-ε) ε) (convex_Ioo _ _) Subset.rfl t₀
        ⟨by linarith [ht₀I.1], ht₀I.2⟩ (-t₀)
        ⟨by linarith [ht₀I.2], by linarith [ht₀I.1]⟩).mono ?_).trans ((hnext m hm).mono hOA)
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨hOA' (hfib m hm r (abs_lt.2 hr)),
        fun h => ?_⟩
      obtain rfl := hcar _ _ (curve_subset S _ h).1
      exact hmj (hxinj m hm j (by omega) (curve_eq_of_mem S h))
    have htop : ∀ m ≤ j, JoinedIn A (γ.collar i ((1 : Circle), (1 : ℝ))) (g m) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [hgle 0 n.zero_le]
        refine hfirst.mono (union_subset hOA (singleton_subset_iff.2 ?_))
        exact hedge 1 (by norm_num) (Or.inr rfl)
      | succ m ih => exact fun hm => (ih (by omega)).trans (hcross m (by omega) (by omega))
    have hbot : ∀ d m, j < m → m + d = n + 1 →
        JoinedIn A (g m) (γ.collar i ((1 : Circle), (-1 : ℝ))) := by
      intro d
      induction d with
      | zero =>
        intro m _ hm
        obtain rfl : m = n + 1 := hm
        rw [hgn]
        refine (hlast.mono (union_subset hOA (singleton_subset_iff.2
          (hedge 0 (by norm_num) (Or.inl le_rfl))))).trans ?_
        refine ((((convex_Icc (-1 : ℝ) 0).isPathConnected ⟨0, by norm_num⟩).image'
          (f := fun c : ℝ => γ.collar i ((1 : Circle), c))
          ((γ.collar i).contMDiff.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousOn).joinedIn _
          ⟨0, by norm_num, rfl⟩ _ ⟨-1, by norm_num, rfl⟩).mono ?_
        rintro _ ⟨c, hc, rfl⟩
        exact hedge c ⟨hc.1, hc.2.trans zero_le_one⟩ (Or.inl hc.2)
      | succ d ih =>
        exact fun m hm hd =>
          (hcross m (by omega) (by omega)).trans (ih (m + 1) (by omega) (by omega))
    have hPA : pathComponentIn U (g j) ⊆ A := fun q hq => by
      obtain ⟨p, ⟨h₁, h₂⟩, rfl⟩ := hP hq
      push_cast at h₁ h₂
      exact ⟨mem_image_of_mem _ ⟨by linarith, by linarith⟩,
        fun h => (JoinedIn.mem hq).2.2 (Or.inl (curve_subset S _ h).1)⟩
    have htb := ((htop j le_rfl).trans
      (((isPathConnected_pathComponentIn hU').joinedIn _ (mem_pathComponentIn_self hU') _ hJ).mono
        hPA)).trans (hbot (n + 1 - k) k hjk (by omega))
    refine (isSutureLikeCircle_curve S i (x := xm j) ?_).2.1 1 1
      ((isPathConnected_pathComponentIn htb.mem.1).isConnected.isPreconnected
        |>.subset_connectedComponentIn (mem_pathComponentIn_self htb.mem.1)
          (fun q hq => (JoinedIn.mem hq).2) htb)
    exact (hbad j).2.trans (image_mono fun p hp => ⟨by linarith [hp.1], hp.2⟩)
  have hdist : ∀ j ≤ n + 3, ∀ k ≤ n + 3, j ≠ k → B j (point 0 0 0) ≠ B k (point 0 0 0) := by
    have hval : ∀ m ≤ n + 3, (∃ j ≤ n, m = j + 1 ∧ B m (point 0 0 0) ∈ curve S (xm j)) ∨
        ∃ c, B m (point 0 0 0) = γ.collar i (1, c) ∧
          ((m = 0 ∧ c = 1) ∨ (m = n + 2 ∧ c = 0) ∨ (m = n + 3 ∧ c = -1)) := fun m hm => by
      rcases hcases m hm with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
      · exact Or.inr ⟨1, by rw [hb1, hp0 hf₁, hζ₁, sub_zero], Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨j, hj, rfl, by rw [hbt j hj]; exact hTcurve j 0⟩
      · exact Or.inr ⟨0, by rw [hb0, hp0 hf₀, hζ₀, sub_zero], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact Or.inr ⟨-1, by rw [hb2, hp0 hf₂, hζ₂, sub_zero], Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    intro j hj k hk hjk h
    rcases hval j hj with ⟨a, ha, rfl, hja⟩ | ⟨c, hjc, hc⟩ <;>
      rcases hval k hk with ⟨b, hb', rfl, hkb⟩ | ⟨d, hkd, hd⟩
    · obtain ⟨y, -, hy⟩ := id hja
      rw [← hy] at hja h
      exact hjk (congrArg (· + 1) (hxinj a ha b hb'
        ((curve_eq_of_mem S hja).symm.trans (curve_eq_of_mem S (h ▸ hkb)))))
    · have h' := hinjc.mem_set_image.1 ((hbad a).2 (show γ.collar i (1, d) ∈ _ by
        rw [← hkd, ← h]; exact hja))
      rcases hd with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith [h'.1, h'.2]
    · have h' := hinjc.mem_set_image.1 ((hbad b).2 (show γ.collar i (1, c) ∈ _ by
        rw [← hjc, h]; exact hkb))
      rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith [h'.1, h'.2]
    · have hcd : c = d := congrArg Prod.snd (hinjc (hjc.symm.trans (h.trans hkd)))
      rcases hc with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ <;> rcases hd with ⟨b, e'⟩ | ⟨b, e'⟩ | ⟨b, e'⟩ <;>
        first | exact hjk (a.trans b.symm) | (rw [e, e'] at hcd; norm_num at hcd)
  -- one side of each box
  have hside : ∀ m ≤ n + 3, ∀ (I : Set ℝ), Convex ℝ I → (0 : ℝ) ∉ I → ∀ a,
      (∃ᶠ b in 𝓝[I] (0 : ℝ), JoinedIn U a (B m (point 0 0 b))) →
      ∀ᶠ q : ℝ × ℝ in 𝓝 0, q.2 ∈ I → JoinedIn U a (B m (point 0 q.1 q.2)) := by
    intro m hm I hI h0 a ha
    refine eventually_joinedIn_side (hIsBox m hm) hI ((hQ m hm).mono fun q hq hqI => ?_) ha
    exact ⟨(hIsBox m hm).boundary _ (by simp), fun h => h0 (hq.1 h ▸ hqI)⟩
  have hbent : ∀ {B' : EuclideanHalfSpace 3 → M} {ζ : ℝ → Circle} {c s : ℝ} {a : M},
      IsBox B' → (∀ u v, B' (point 0 u v) = γ.collar i (ζ u, c + s * v)) → ζ 0 = 1 →
      c ∈ ({-1, 0, 1} : Set ℝ) →
      (∀ᶠ v in 𝓝 (0 : ℝ), c + s * v ∈ Ioo (0 : ℝ) 1 ↔ v < 0) → a ∈ O \ S.carrier →
      JoinedIn ((O \ S.carrier) ∪ {γ.collar i (1, c)}) a (γ.collar i (1, c)) →
      ∀ᶠ b in 𝓝[<] (0 : ℝ), JoinedIn U a (B' (point 0 0 b)) := by
    intro B' ζ c s a hB' hf hζ hc hnear ha hj
    have hcl : IsClosed S.carrier := by
      have : ({p | p.2 = 0} : Set (S.Surface × ℝ)) = univ ×ˢ {0} := by ext p; simp
      exact ((this ▸ isCompact_univ.prod isCompact_singleton).image
        S.isDecomposingTube.1.continuous).isClosed
    have hcont : Continuous fun q : ℝ × ℝ => B' (point 0 q.1 q.2) :=
      hB'.contMDiff.continuous.comp (continuous_point.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    have hoff : B' (point 0 (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2) ∉ S.carrier := by
      simpa [hf] using hoffc (ζ 0) c hc
    refine (eventually_joinedIn_box hB' (hOU.trans sdiff_subset) ?_
      (show JoinedIn _ a (B' (point 0 0 0)) by simpa [hf, hζ] using hj) ha).mono
        fun b hb => hb.mono hOU
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hoff),
      (continuous_snd.tendsto (0 : ℝ × ℝ)).eventually hnear] with q hq hq'
    simp only [mem_preimage, mem_compl_iff, hf] at hq ⊢
    exact ⟨fun h => hq'.1 (hinjc.mem_set_image.1 h.1),
      fun h => ⟨mem_image_of_mem _ (hq'.2 h), hq⟩⟩
  have hlowseg : ∀ c ∈ Ioo (-1 : ℝ) 0,
      JoinedIn U (g (n + 2)) (γ.collar i ((1 : Circle), c)) := fun c hc => by
    rw [hgl]
    refine ((((convex_Ioo (-1 : ℝ) 0).isPathConnected ⟨c, hc⟩).image'
      (f := fun c : ℝ => γ.collar i ((1 : Circle), c)) ((γ.collar i).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn).joinedIn _
      ⟨-1 / 2, by constructor <;> norm_num, rfl⟩ _ ⟨c, hc, rfl⟩).mono ?_
    rintro _ ⟨d, hd, rfl⟩
    refine openHalf_sdiff_subset S i (-1) ⟨hlow ▸ ⟨(1, d), hd, rfl⟩, fun h => ?_⟩
    linarith [(habove ((1 : Circle), d) ⟨hd.1.le, hd.2.le.trans zero_le_one⟩ h).1, hd.2]
  have hup : ∀ m < n + 3, ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.2 →
      JoinedIn U (g m) (B m (point 0 q.1 q.2)) := fun m hm => by
    refine hside m hm.le (Ioi 0) (convex_Ioi 0) (lt_irrefl (0 : ℝ)) _ (Eventually.frequently ?_)
    rcases hcases m hm.le with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · have h := hbent (B' := B₁ ∘ reflect) (s := 1) hB₁.comp_reflect
        (fun u v => by rw [comp_apply, reflect_apply]; simp [hp0 hf₁]) hζ₁ (c := 1) (by simp)
        (by filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with v hv
            constructor
            · intro h; linarith [h.2]
            · intro h; constructor <;> linarith [hv.1])
        (hgU 0 (Nat.zero_le _)) (by rw [hgle 0 n.zero_le]; exact hfirst.symm)
      refine ((tendsto_neg_nhdsGT (a := (0 : ℝ))).eventually (by rwa [neg_zero])).mono
        fun b hb => ?_
      simpa [hb1, reflect_apply] using hb
    · filter_upwards [Ioo_mem_nhdsGT hε] with b hb
      rw [hbt j hj, comp_apply, hTp0, hQ₀]
      exact hunder j hj _ ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with b hb
      rw [hb0, hp0 hf₀, hζ₀]
      exact hlowseg _ ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · exact absurd hm (lt_irrefl _)
  have hdown : ∀ m < n + 3, ∀ᶠ q : ℝ × ℝ in 𝓝 0, q.2 < 0 →
      JoinedIn U (g m) (B (m + 1) (point 0 q.1 q.2)) := fun m hm => by
    refine hside (m + 1) hm (Iio 0) (convex_Iio 0) (lt_irrefl (0 : ℝ)) _ (Eventually.frequently ?_)
    rcases hcases (m + 1) hm with h | ⟨j, hj, h⟩ | h | h
    · exact absurd h (Nat.succ_ne_zero m)
    · obtain rfl : m = j := Nat.succ.inj h
      filter_upwards [Ioo_mem_nhdsLT (show -ε < (0 : ℝ) by linarith)] with b hb
      rw [hbt m hj, comp_apply, hTp0, hQ₀]
      exact hupper m hj _ ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · obtain rfl : m = n + 1 := by omega
      have := hbent (B' := B₀) (s := -1) hB₀ (fun u v => by rw [hp0 hf₀]; congr 2; ring) hζ₀
        (c := 0) (by simp)
        (by filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with v hv
            constructor
            · intro h; linarith [h.1]
            · intro h; constructor <;> linarith [hv.1])
        (hgU (n + 1) le_rfl) (by rw [hgn]; exact hlast)
      exact this.mono fun b hb => by rwa [hb0]
    · obtain rfl : m = n + 2 := by omega
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with b hb
      rw [hb2, hp0 hf₂, hζ₂]
      exact hlowseg _ ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hstart : ∀ k < n + 3, ∀ᶠ q : ℝ × ℝ in 𝓝 0, q.2 < 0 →
      ¬JoinedIn U (g k) (B 0 (point 0 q.1 q.2)) := fun k hk =>
    Eventually.of_forall fun q hq hJ => by
      obtain ⟨σ, hU', hσ, -⟩ := hgcl k hk
      have h := hPhalf hU' (hhalf hσ) hJ
      rw [hb1, hp0 hf₁, collar_mem_closedHalf_iff] at h
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at h <;> linarith [h.1, h.2]
  obtain ⟨L, A, T', p, θ, s, hL, hA, hp, hmono, hnode, hoff⟩ :=
    exists_lane_chain (isClosed_walls S) hIsBox hQ hdist hup hdown hsep hstart one_pos
  -- the heights of the nodes
  set h : ℕ → ℝ := fun m => if m = 0 then 1
    else if m ≤ n + 1 then 3 / 4 - (m : ℝ) / (2 * (n + 2))
    else if m = n + 2 then 0 else -1 with hh
  have hh1 : h 0 = 1 := by simp [hh]
  have hht : ∀ j ≤ n, h (j + 1) = 3 / 4 - ((j : ℝ) + 1) / (2 * (n + 2)) := fun j hj => by
    simp [hh, hj]
  have hh0 : h (n + 2) = 0 := by simp [hh]
  have hh2 : h (n + 3) = -1 := by simp [hh]
  have hlv : ∀ j ≤ n, h (j + 1) ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun j hj => by
    have hd : (0 : ℝ) < 2 * (n + 2) := by positivity
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h₁ : ((j : ℝ) + 1) / (2 * (n + 2)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hd]; linarith
    have h₂ : 0 ≤ ((j : ℝ) + 1) / (2 * (n + 2)) := by positivity
    rw [hht j hj]
    constructor <;> linarith
  have hlvZ : ∀ j ≤ n, h (j + 1) ∉ ({-1, 0, 1} : Set ℝ) := fun j hj hc => by
    obtain ⟨a, b⟩ := hlv j hj
    rcases hc with e | e | (e : h (j + 1) = 1) <;> linarith
  have hdec : ∀ k < n + 3, h (k + 1) < h k := fun k hk => by
    rcases hcases k hk.le with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · linarith [(hlv 0 n.zero_le).2, hh1]
    · rcases Nat.lt_or_eq_of_le hj with hj' | rfl
      · rw [hht (j + 1) hj', hht j hj]
        push_cast
        gcongr
        linarith
      · linarith [(hlv j le_rfl).1, hh0]
    · rw [hh2, hh0]; norm_num
    · omega
  have hh3 : ∀ k ≤ n + 3, |h k| ≤ 3 := fun k hk => by
    rcases hcases k hk with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · norm_num [hh1]
    · obtain ⟨a, b⟩ := hlv j hj
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · norm_num [hh0]
    · norm_num [hh2]
  have hzero : ∀ k, (point 0 (θ k + s k * (point 0 0 (p k)).1 1) ((point 0 0 (p k)).1 2 - p k)) =
      point 0 (θ k) 0 := fun k => by simp
  have hwall : ∀ k ≤ n + 3, h k ∈ ({-1, 0, 1} : Set ℝ) →
      IsWallAt γ L (p k) (h k) ∧ L (point 0 0 (p k)) ∉ S.carrier := fun k hk hkZ => by
    have key : ∀ {B' : EuclideanHalfSpace 3 → M} {ζ : ℝ → Circle} {c : ℝ}, B k = B' →
        c ∈ ({-1, 0, 1} : Set ℝ) →
        (∀ y, y.1 0 = 0 → B' y = γ.collar i (ζ (y.1 1), c + -1 * y.1 2)) →
        IsWallAt γ L (p k) c ∧ L (point 0 0 (p k)) ∉ S.carrier := by
      intro B' ζ c hBk hc hf
      refine ⟨⟨i, fun u => ζ (θ k + s k * u), (hnode k hk).2.2.mono fun y hy hy0 => ?_⟩, ?_⟩
      · rw [hy, hy0, hBk, hp0 hf]
      · rw [(hnode k hk).2.2.self_of_nhds, show (point 0 0 (p k)).1 0 = 0 by simp, hzero, hBk,
          hp0 hf, sub_zero]
        exact hoffc _ _ hc
    rcases hcases k hk with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · rw [hh1]; exact key hb1 (by simp) hf₁
    · exact absurd hkZ (hlvZ j hj)
    · rw [hh0]; exact key hb0 (by simp) hf₀
    · rw [hh2]; exact key hb2 (by simp) hf₂
  have hLp : ∀ j ≤ n, L (point 0 0 (p (j + 1))) ∈ curve S (xm j) := fun j hj => by
    rw [(hnode (j + 1) (by omega)).2.2.self_of_nhds, show (point 0 0 (p (j + 1))).1 0 = 0 by simp,
      hzero, hbt j hj]
    exact hTcurve j _
  have hlevel : ∀ k ≤ n + 3, h k ∉ ({-1, 0, 1} : Set ℝ) → IsLevelAt S L (p k) ∧
      ∀ j, L (point 0 0 (p k)) ∉ γ.collar j '' {q | q.2 ∈ ({-1, 0, 1} : Set ℝ)} := by
    intro k hk hkZ
    rcases hcases k hk with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · exact absurd (by simp [hh1]) hkZ
    · refine ⟨⟨fun a => Q j (a.1, θ (j + 1) + s (j + 1) * a.2),
        (hnode (j + 1) hk).2.2.mono fun y hy => ?_⟩, hOline ((hbad j).2 (hLp j hj))⟩
      rw [hy, hbt j hj, comp_apply, hTp]
      simp [max_eq_left y.2]
    · exact absurd (by simp [hh0]) hkZ
    · exact absurd (by simp [hh2]) hkZ
  obtain ⟨κ, hκ, W, hlevels, hwidth, hcurve⟩ := exists_window S hT hL hmono hA hp hdec hh3
    (fun c hc => by
      rcases hc with rfl | rfl | rfl
      exacts [⟨n + 3, le_rfl, hh2⟩, ⟨n + 2, by omega, hh0⟩, ⟨0, Nat.zero_le _, hh1⟩])
    hwall hlevel (fun v hv hne' hvK => by
      obtain ⟨k, hk, rfl⟩ := hoff v hv hvK
      exact hne' k hk rfl) hw
  have hmem : ∀ {c}, c ∈ W.levels → ∃ j ≤ n, h (j + 1) = c := fun {c} hc => by
    obtain ⟨⟨k, hk, rfl⟩, hkZ⟩ := hlevels.subset hc
    rcases hcases k hk with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · exact absurd (by simp [hh1]) hkZ
    · exact ⟨j, hj, rfl⟩
    · exact absurd (by simp [hh0]) hkZ
    · exact absurd (by simp [hh2]) hkZ
  have key : ∀ y' y, W.chart y = curvePoint (S.shrink hT hκ) y' →
      ∃ j ≤ n, y.1 2 = h (j + 1) ∧ curve (S.shrink hT hκ) y' = curve S (xm j) := fun y' y hy => by
    obtain ⟨j, hj, hjy⟩ := hmem ((W.mem_carrier_iff y).1 (hy ▸ ⟨(y'.1, 0), rfl, rfl⟩))
    refine ⟨j, hj, hjy.symm, ?_⟩
    have h₁ := hcurve (j + 1) (by omega) y' y hy hjy.symm
    replace h₁ := (curve_shrink S hT hκ y').subset h₁
    obtain ⟨z, -, hz⟩ := id h₁
    refine (curve_shrink S hT hκ y').trans ?_
    exact (curve_eq_of_mem S (hz.symm ▸ h₁)).symm.trans (curve_eq_of_mem S (hz.symm ▸ hLp j hj))
  refine ⟨κ, hκ, W, hwidth, ⟨h 1, ?_⟩, fun c hc => ?_, fun y' y hy => ?_,
    fun y₁ y₂ z₁ z₂ h₁ h₂ he => ?_⟩
  · exact hlevels.superset ⟨⟨1, Nat.succ_le_succ (Nat.zero_le _), rfl⟩, hlvZ 0 n.zero_le⟩
  · obtain ⟨j, hj, rfl⟩ := hmem hc
    exact hlv j hj
  · obtain ⟨j, -, -, he⟩ := key y' y hy
    rw [he, badCurves_shrink]
    exact ⟨(hbad j).1, i, (hbad j).2⟩
  · obtain ⟨j₁, hj₁, e₁, he₁⟩ := key y₁ z₁ h₁
    obtain ⟨j₂, hj₂, e₂, he₂⟩ := key y₂ z₂ h₂
    rw [e₁, e₂, hxinj j₁ hj₁ j₂ hj₂ (he₁.symm.trans (he.trans he₂))]

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'}

/-- **The circle case.**  A surface with reaching curves and a bad curve in an open annulus has,
after a preserving isotopy and a shortening of its fibres, a window for a finger move. -/
theorem exists_finger_window_of_circle (hT : γ.tori = ∅) (hR : HasReachingCurves S)
    (hne : ∃ i, ∃ C ∈ badCurves S, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})
    (h : S.IsDecomposition γ') :
    ∃ (S₁ : DecomposingSurface γ) (W : Window S₁),
      ((∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty) →
        ∀ x : S₁.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S₁.Surface).Nonempty) ∧
      (badCurves S₁).ncard ≤ (badCurves S).ncard ∧ HasReachingCurves S₁ ∧
      S₁.IsDecomposition γ' ∧ (∀ s, S₁.IsOuter s ↔ S.IsOuter s) ∧
      W.width ≤ fingerWidth ∧
      ((W.levels = {2} ∧ ∀ x y, W.chart y = curvePoint S₁ x →
          curve S₁ x ∈ badCurves S₁ ∧ curve S₁ x ⊆ γ.rPlus \ γ.annuli) ∨
        (W.levels = {-2} ∧ ∀ x y, W.chart y = curvePoint S₁ x →
          curve S₁ x ∈ badCurves S₁ ∧ curve S₁ x ⊆ γ.rMinus \ γ.annuli) ∨
        (W.levels.Nonempty ∧ (∀ c ∈ W.levels, c ∈ Icc (1 / 4 : ℝ) (3 / 4)) ∧
          (∀ x y, W.chart y = curvePoint S₁ x → curve S₁ x ∈ badCurves S₁ ∧
            ∃ i, curve S₁ x ⊆ γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1}) ∧
          ∀ x x' y y', W.chart y = curvePoint S₁ x → W.chart y' = curvePoint S₁ x' →
            curve S₁ x = curve S₁ x' → y.1 2 = y'.1 2)) := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨T, hTube, hcard, hR', hdec, hout, hne', habove⟩ := exists_squeezed S hT i hi hR
  obtain ⟨κ, hκ, W, hW, hcase⟩ :=
    exists_circleWindow (S.withTube T hTube) i hT hne' habove fingerWidth_pos
  refine ⟨_, W, fun hb => hb, ?_, (hasReachingCurves_shrink_iff _ hT hκ).2 hR',
    ((S.withTube T hTube).isDecomposition_shrink_iff hT hκ).2 (hdec.2 h),
    fun s => ((S.withTube T hTube).isOuter_shrink_iff hT hκ).trans (hout s), hW,
    Or.inr (Or.inr hcase)⟩
  rw [badCurves_shrink, hcard]

end Sutured.GoodSurface
