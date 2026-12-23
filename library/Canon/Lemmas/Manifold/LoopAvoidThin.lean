/-
Cocycles off thin sets.
-/
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.Manifold.PathAvoidThin
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Join

/-!
# Cocycles off thin sets

Let the complement of an open set `O` of a space of dimension `n` be covered by countably many
smooth images of open subsets of a space of dimension less than `n - 2`.  A loop inside `O` is a
polygon up to homotopy inside `O`, and the cone over the polygon with a generic apex lies in `O`:
every cocycle on the paths inside `O` is trivial on the loops.  In a manifold this holds for the
loops in a coordinate ball.

## Main results

* `VanKampen.IsCocycleOn.eq_one_of_thin`: loops in a finite-dimensional space;
* `VanKampen.IsCocycleOn.eq_one_of_mem_chartBall_thin`: loops in a coordinate ball.
* `VanKampen.IsCocycleOn.eq_one_of_mem_chartBall`: loops in a coordinate ball inside the set.
-/

noncomputable section

open Set Function Metric unitInterval
open scoped Manifold ContDiff Topology

namespace VanKampen

variable {H : Type*} [Group H] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {ι : Type*} [Countable ι] {W : ι → Set P}

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g : ι → P → E} {O : Set E} {Φ : ∀ a b : E, Path a b → H}

/-- **Loops off a thin set are filled in.**  A cocycle on the paths inside an open set whose
complement is covered by countably many images of open sets of codimension at least three is
trivial on the loops inside the set. -/
theorem IsCocycleOn.eq_one_of_thin (hdim : Module.finrank ℝ P + 2 < Module.finrank ℝ E)
    (hW : ∀ i, IsOpen (W i)) (hg : ∀ i, ContDiffOn ℝ 1 (g i) (W i)) (hO : IsOpen O)
    (hthin : Oᶜ ⊆ ⋃ i, g i '' W i) (h : IsCocycleOn O Φ) {a : E} (p : Path a a)
    (hp : ∀ t, p t ∈ O) : Φ _ _ p = 1 := by
  set F : ℝ → E := fun s => p.extend s with hFdef
  have hF : Continuous F := p.extend.continuous
  have hFO : ∀ s, F s ∈ O := fun s => hp _
  -- pieces in balls inside the set
  choose r hr hrO using fun x : O => Metric.mem_nhds_iff.1 (hO.mem_nhds x.2)
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x : O => p ⁻¹' ball (x : E) (r x)) (fun x => isOpen_ball.preimage p.continuous)
    fun s _ => mem_iUnion.2 ⟨⟨p s, hp s⟩, mem_ball_self (hr _)⟩
  choose x hx using hsub
  have hle : ∀ k, (t k : ℝ) ≤ t (k + 1) := fun k => hmono (Nat.le_succ k)
  have hFball : ∀ k, MapsTo F (uIcc (t k : ℝ) (t (k + 1))) (ball (x k : E) (r (x k))) := by
    intro k s hs
    rw [uIcc_of_le (hle k)] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨(t k).2.1.trans hs.1, hs.2.trans (t (k + 1)).2.2⟩
    show p.extend s ∈ _
    rw [p.extend_apply hs']
    exact hx k (show (⟨s, hs'⟩ : I) ∈ Icc (t k) (t (k + 1)) from hs)
  set v : ℕ → E := fun k => F (t k) with hv
  -- the apex
  set cone : ι × ℕ → ℝ × ℝ × P → E := fun k q =>
    AffineMap.lineMap (v k.2) (v (k.2 + 1)) q.1 +
      q.2.1 • (g k.1 q.2.2 - AffineMap.lineMap (v k.2) (v (k.2 + 1)) q.1) with hcone
  have hline : ∀ k, ContDiff ℝ 1 fun q : ℝ × ℝ × P =>
      AffineMap.lineMap (v k) (v (k + 1)) q.1 := fun k => by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  obtain ⟨c, hc⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn (f := cone)
    (D := fun k => univ ×ˢ univ ×ˢ W k.1) (fun k => isOpen_univ.prod (isOpen_univ.prod (hW k.1)))
    (fun k => ((hline k.2).contDiffOn).add ((contDiff_snd.fst).contDiffOn.smul
      (((hg k.1).comp contDiff_snd.snd.contDiffOn fun q hq => hq.2.2).sub (hline k.2).contDiffOn)))
    (by simp only [Module.finrank_prod, Module.finrank_self]; omega)).nonempty
  have hseg : ∀ k, segment ℝ (v k) (v (k + 1)) ⊆ ball (x k : E) (r (x k)) := fun k =>
    (convex_ball _ _).segment_subset (hFball k left_mem_uIcc) (hFball k right_mem_uIcc)
  have htri : ∀ k, convexHull ℝ {c, v k, v (k + 1)} ⊆ O := by
    intro k
    rw [convexHull_insert (insert_nonempty _ _), convexHull_pair]
    intro w hw
    obtain ⟨c', hc', z, hz, hwz⟩ := mem_convexJoin.1 hw
    rw [mem_singleton_iff] at hc'
    subst hc'
    rw [segment_symm, segment_eq_image_lineMap] at hwz
    obtain ⟨τ, hτ, rfl⟩ := hwz
    by_contra hwO
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · rw [AffineMap.lineMap_apply_zero] at hwO
      exact hwO (hrO _ (hseg k hz))
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨u, -, rfl⟩ := hz
    obtain ⟨i, y, hy, hgy⟩ := mem_iUnion.1 (hthin hwO)
    refine hc (mem_iUnion.2 ⟨(i, k), (u, τ⁻¹, y), ⟨mem_univ _, mem_univ _, hy⟩, ?_⟩)
    simp only [hcone, hgy, AffineMap.lineMap_apply_module']
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hτ0.ne', one_smul, add_sub_cancel]
  -- the potential on the vertices
  set f : ℕ → H := fun k => segOn Φ (fun s => AffineMap.lineMap c (v k) s) 0 1 with hf
  have hlc : ∀ a b : E, Continuous fun s : ℝ => AffineMap.lineMap a b s := fun a b => by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hlm : ∀ (k : ℕ) (a b : E), a ∈ ({c, v k, v (k + 1)} : Set E) →
      b ∈ ({c, v k, v (k + 1)} : Set E) → MapsTo (fun s : ℝ => AffineMap.lineMap a b s)
        (uIcc 0 1) (convexHull ℝ {c, v k, v (k + 1)}) := fun k a b ha hb s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ha)
      (subset_convexHull ℝ _ hb) (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ hs)
  have hstep : ∀ k, segOn Φ F (t k) (t (k + 1)) = (f k)⁻¹ * f (k + 1) := by
    intro k
    have h1 : segOn Φ F (t k) (t (k + 1)) =
        segOn Φ (fun s => AffineMap.lineMap (v k) (v (k + 1)) s) 0 1 :=
      h.segOn_comp_eq_of_convex (g := id) (c₁ := F) (convex_ball (x k : E) _) continuousOn_id
        (hrO _) hF.continuousOn (hlc _ _).continuousOn (hFball k)
        (fun s hs => hseg k (segment_eq_image_lineMap ℝ (v k) (v (k + 1)) ▸
          mem_image_of_mem _ (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)))
        (AffineMap.lineMap_apply_zero _ _).symm (AffineMap.lineMap_apply_one _ _).symm
    have h2 : f k * segOn Φ (fun s => AffineMap.lineMap (v k) (v (k + 1)) s) 0 1 = f (k + 1) :=
      h.segOn_comp_mul_segOn_comp (g := id) (convex_convexHull ℝ {c, v k, v (k + 1)})
        continuousOn_id (htri k) (hlc c (v k)).continuousOn (hlc (v k) (v (k + 1))).continuousOn
        (hlc c (v (k + 1))).continuousOn (hlm k _ _ (by simp) (by simp))
        (hlm k _ _ (by simp) (by simp)) (hlm k _ _ (by simp) (by simp)) (by simp) (by simp)
        (by simp)
    rw [h1, ← h2, inv_mul_cancel_left]
  have htotal : ∀ k, segOn Φ F (t 0) (t k) = (f 0)⁻¹ * f k := by
    intro k
    induction k with
    | zero => rw [h.segOn_self (hFO _), inv_mul_cancel]
    | succ k ih =>
      rw [← h.segOn_mul_segOn ordConnected_univ hF.continuousOn (fun s _ => hFO s)
        (b := (t k : ℝ)) trivial trivial trivial, ih, hstep k]
      group
  have hends : v N = v 0 := by
    simp [hv, hFdef, ht0, hN N le_rfl]
  have hone := htotal N
  rw [show f N = f 0 by simp only [hf, hends], inv_mul_cancel, ht0, hN N le_rfl, Icc.coe_zero,
    Icc.coe_one, segOn_zero_one_eq Φ p fun s => (p.extend_apply s.2).symm] at hone
  exact hone

end Linear

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {g : ι → P → M} {O : Set M} {Φ : ∀ a b : M, Path a b → H}

omit [IsManifold (𝓡 n) ∞ M] in
/-- A cocycle is trivial on the loops in a coordinate ball on whose paths it is a cocycle. -/
theorem IsCocycleOn.eq_one_of_mem_chartBall {s : Set M} (h : IsCocycleOn s Φ) {b a : M} {r : ℝ}
    (hr : ball (extChartAt (𝓡 n) b b) r ⊆ (extChartAt (𝓡 n) b).target)
    (hs : Manifold.chartBall n b r ⊆ s) (p : Path a a) (hp : ∀ t, p t ∈ Manifold.chartBall n b r) :
    Φ _ _ p = 1 := by
  set e := extChartAt (𝓡 n) b
  set K := ball (e b) r
  have := (convex_ball (e b) r).contractibleSpace ⟨e a, p.source ▸ (hp 0).2⟩
  let g : C(↥K, M) := ⟨fun z => e.symm z, (continuousOn_extChartAt_symm b).comp_continuous
    continuous_subtype_val fun z => hr z.2⟩
  have hg : ∀ z, g z ∈ s := fun z => hs ⟨e.map_target (hr z.2), by
    show e (e.symm z) ∈ K
    rw [e.right_inv (hr z.2)]
    exact z.2⟩
  let q : Path (⟨e a, p.source ▸ (hp 0).2⟩ : ↥K) ⟨e a, p.source ▸ (hp 0).2⟩ :=
    { toFun := fun t => ⟨e (p t), (hp t).2⟩
      continuous_toFun := ((continuousOn_extChartAt b).comp_continuous p.continuous
        fun t => (hp t).1).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  rw [congr_of_forall_eq Φ p (q.map g.continuous) fun t => (e.left_inv (hp t).1).symm,
    h.map_eq g hg q (Path.refl _)]
  exact h.of_forall_eq_const (hg _) _ fun t => rfl

/-- A cocycle on the paths inside an open set of a manifold whose complement is covered by
countably many smooth images of open sets of codimension at least three is trivial on the loops
of the set which lie in a coordinate ball. -/
theorem IsCocycleOn.eq_one_of_mem_chartBall_thin (hdim : Module.finrank ℝ P + 2 < n)
    (hW : ∀ i, IsOpen (W i)) (hg : ∀ i, ContMDiffOn 𝓘(ℝ, P) (𝓡 n) ∞ (g i) (W i))
    (hO : IsOpen O) (hthin : Oᶜ ⊆ ⋃ i, g i '' W i) (h : IsCocycleOn O Φ) {b a : M} {r : ℝ}
    (hr : ball (extChartAt (𝓡 n) b b) r ⊆ (extChartAt (𝓡 n) b).target) (p : Path a a)
    (hp : ∀ t, p t ∈ Manifold.chartBall n b r ∩ O) : Φ _ _ p = 1 := by
  set e := extChartAt (𝓡 n) b with he
  have hr0 : 0 < r := dist_nonneg.trans_lt (p.source ▸ (hp 0).1).2
  set T := OpenPartialHomeomorph.univBall (e b) r with hT
  have hTt : T.target = ball (e b) r := OpenPartialHomeomorph.univBall_target _ hr0
  have hTs : T.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hTball : ∀ z, T z ∈ ball (e b) r := fun z => hTt ▸ T.map_source (hTs ▸ mem_univ z)
  set f : EuclideanSpace ℝ (Fin n) → M := fun z => e.symm (T z) with hf
  have hfc : Continuous f := (continuousOn_extChartAt_symm b).comp_continuous
    (OpenPartialHomeomorph.continuous_univBall _ _) fun z => hr (hTball z)
  have hback : ∀ {w : M}, w ∈ Manifold.chartBall n b r → f (T.symm (e w)) = w := fun {w} hw => by
    simp only [hf]
    rw [T.right_inv (hTt ▸ hw.2), e.left_inv hw.1]
  have hfball : ∀ z, f z ∈ Manifold.chartBall n b r := fun z => ⟨e.map_target (hr (hTball z)), by
    show e (e.symm (T z)) ∈ ball (e b) r
    rw [e.right_inv (hr (hTball z))]
    exact hTball z⟩
  have hfront : ∀ z, T.symm (e (f z)) = z := fun z => by
    simp only [hf]
    rw [e.right_inv (hr (hTball z)), T.left_inv (hTs ▸ mem_univ z)]
  set V : ι → Set P := fun i => W i ∩ g i ⁻¹' Manifold.chartBall n b r with hV
  have hsmooth : ∀ i, ContDiffOn ℝ 1 (fun y => T.symm (e (g i y))) (V i) := fun i => by
    have h1 : ContDiffOn ℝ 1 (fun y => e (g i y)) (V i) := by
      refine (contMDiffOn_iff_contDiffOn.1 (?_ : ContMDiffOn 𝓘(ℝ, P)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun y => e (g i y)) (V i))).of_le (by simp)
      exact (contMDiffOn_extChartAt (x := b)).comp ((hg i).mono inter_subset_left)
        fun q hq => (by simpa [he, extChartAt_source] using hq.2.1)
    exact (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).comp h1 fun y hy => hy.2.2
  have hthin' : (f ⁻¹' O)ᶜ ⊆ ⋃ i, (fun y => T.symm (e (g i y))) '' V i := by
    intro z hz
    obtain ⟨i, y, hy, hgy⟩ := mem_iUnion.1 (hthin (show f z ∈ Oᶜ from hz))
    refine mem_iUnion.2 ⟨i, y, ⟨hy, show g i y ∈ _ from hgy ▸ hfball z⟩, ?_⟩
    simp only [hgy, hfront]
  have hqc : Continuous fun t => T.symm (e (p t)) :=
    (OpenPartialHomeomorph.continuousOn_univBall_symm _ _).comp_continuous
      ((continuousOn_extChartAt b).comp_continuous p.continuous fun t => (hp t).1.1)
      fun t => (hp t).1.2
  let q : Path (T.symm (e a)) (T.symm (e a)) :=
    { toFun := fun t => T.symm (e (p t))
      continuous_toFun := hqc
      source' := by simp
      target' := by simp }
  have h1 := (h.comap hfc).eq_one_of_thin
    (by simpa [finrank_euclideanSpace_fin] using hdim)
    (fun i => (hg i).continuousOn.isOpen_inter_preimage (hW i) (Manifold.isOpen_chartBall b r))
    hsmooth (hO.preimage hfc) hthin' q fun t => by
      show f (T.symm (e (p t))) ∈ O
      rw [hback (hp t).1]
      exact (hp t).2
  rw [← h1]
  exact congr_of_forall_eq Φ _ _ fun t => (hback (hp t).1).symm

end VanKampen

end
