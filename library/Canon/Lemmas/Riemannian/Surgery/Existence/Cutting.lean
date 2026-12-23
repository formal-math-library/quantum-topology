/-
Cutting a three-manifold along the necks of surgery.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.Spheres
import Canon.Lemmas.Riemannian.Surgery.Necks.Inversion
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature

/-!
# Cutting along surgery necks

Let `a < c < b` be values of the scalar curvature, far apart, and suppose that a point with `R = c`
that is reached both from `{R ≤ a}` through `{R < c}` and from `{b ≤ R}` inside `{a < R}` is the
centre of a good neck.  Then finitely many such necks cut the manifold in a part to keep, where
`R < b`, and a part to discard, where `a < R`, each neck having its outer half kept and its inner
half discarded.  The part kept consists of the components of the complement of the spheres that
reach `{R ≤ a}`; a sphere with both sides alike is not cut.

* `Riemannian.Surgery.exists_cutting`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open EuclideanGeometry (inversion)

set_option maxSynthPendingDepth 6

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)

universe u

/-- The part of a shell outside the closed unit ball is preconnected. -/
theorem isPreconnected_shell_inter_one_lt (L : ℝ) :
    IsPreconnected (shell 3 L ∩ {z | 1 < ‖z‖}) := by
  have : PreconnectedSpace (sphere (0 : Space 3) 1) := Subtype.preconnectedSpace <|
    isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
  have h : shell 3 L ∩ {z | 1 < ‖z‖} = polar 1 '' (univ ×ˢ Ioo 0 L) := by
    ext z
    constructor
    · rintro ⟨hz, hz1⟩
      obtain ⟨hz0, hzL⟩ := mem_shell_iff.1 hz
      obtain ⟨θ, hθ⟩ := exists_polar_eq (σ := 1) (one_mul 1) hz0
      rw [one_mul] at hθ
      exact ⟨_, ⟨trivial, Real.log_pos hz1, (le_abs_self _).trans_lt hzL⟩, hθ⟩
    · rintro ⟨⟨θ, t⟩, ⟨-, ht0, htL⟩, rfl⟩
      have hlog : Real.log ‖polar 1 (θ, t)‖ = t := by rw [log_norm_polar, one_mul]
      refine ⟨mem_shell_iff.2 ⟨polar_ne_zero _ _, ?_⟩, ?_⟩
      · rw [hlog, abs_lt]
        constructor <;> linarith
      · exact (Real.log_pos_iff (norm_nonneg _)).1 (by rw [hlog]; exact ht0)
  rw [h]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ (continuous_polar 1).continuousOn

/-- **Cutting along surgery necks.** Let `2 a ≤ c` and `2 c ≤ b` be positive, let `b ≤ R`
somewhere, and let a point with `R = c` lie on the middle sphere of a `δ`-neck, with `δ` small
enough for the prescribed quality `δ'`, if it is in the closures of a component of `{R < c}` that
meets `{R ≤ a}` and of a connected set that meets `{b ≤ R}` and avoids the closures of all these
components.  Then there are finitely many
`δ'`-necks with scales within the factor `4/3` of `c` and disjoint shells, and disjoint open sets
`K` and `D` filling the complement of their middle spheres, with `R < b` on `K`, `a < R` on `D`,
`D` non-empty, the outer halves of the necks in `K` and the inner ones in `D`, and `R ≤ a`
somewhere in each component of `K`. -/
theorem exists_cutting {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ δ₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)} {δ a b c : ℝ},
      0 < δ → δ ≤ δ₀ → 0 < a → 2 * a ≤ c → 2 * c ≤ b → (∃ x, b ≤ scal g x) →
      (∀ x z (B : Set M), scal g x = c → scal g z ≤ a →
        x ∈ closure (connectedComponentIn {y | scal g y < c} z) → IsPreconnected B →
        (∀ z', scal g z' ≤ a →
          Disjoint (closure (connectedComponentIn {y | scal g y < c} z')) B) →
        (∃ y ∈ B, b ≤ scal g y) → x ∈ closure B →
        ∃ Q φ, IsNeck g δ Q φ ∧ ∃ y : Space 3, ‖y‖ = 1 ∧ φ y = x) →
      ∃ (N : ℕ) (Q : Fin N → ℝ) (φ : Fin N → Space 3 → M) (K D : Set M),
        (∀ i, IsNeck g δ' (Q i) (φ i) ∧ 3 / 4 * c ≤ Q i ∧ Q i ≤ 4 / 3 * c) ∧
        InjOn (fun p : Fin N × Space 3 => φ p.1 p.2) (univ ×ˢ shell 3 δ'⁻¹) ∧
        IsOpen K ∧ IsOpen D ∧ Disjoint K D ∧ K ∪ D = (⋃ i, φ i '' sphere 0 1)ᶜ ∧
        (∀ i, ∀ z ∈ shell 3 δ'⁻¹, (1 < ‖z‖ → φ i z ∈ K) ∧ (‖z‖ < 1 → φ i z ∈ D)) ∧
        (∀ x ∈ K, scal g x < b) ∧ (∀ x ∈ D, a < scal g x) ∧ D.Nonempty ∧
        ∀ x ∈ K, ∃ y ∈ connectedComponentIn K x, scal g y ≤ a := by
  obtain ⟨ε₁, hε₁, hsep⟩ := exists_separating_necks.{u}
  obtain ⟨ε₂, hε₂, hscal⟩ := exists_scal_near_neck.{u} (show (0 : ℝ) < 1 / 5 by norm_num)
  obtain ⟨ε₃, hε₃, hflip⟩ := exists_isNeck_inversion.{u} hδ'
  set L := max 10 δ'⁻¹
  have hL : 10 ≤ L := le_max_left _ _
  have hLδ' : δ'⁻¹ ≤ L := le_max_right _ _
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ δ')) (1000 * L)⁻¹,
    lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hδ')) (by positivity), ?_⟩
  intro M _ _ _ _ _ g δ a b c hδ hδ₀ ha hac hcb hhigh hneck
  classical
  simp only [le_min_iff] at hδ₀
  obtain ⟨⟨⟨hδ1, hδ2⟩, hδ3, hδ4⟩, hδ5⟩ := hδ₀
  have hroom : 1000 * L ≤ δ⁻¹ := (le_inv_comm₀ hδ (by positivity)).1 hδ5
  have hδlt : δ < 2 := by
    rw [← inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) hδ]
    linarith
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Space 3) M
  set R : M → ℝ := scal g
  have hR : Continuous R := (Global.contMDiff_scal g).continuous
  set low := {y | R y ≤ a}
  set high := {y | b ≤ R y}
  -- a component of an open set holds the points of the set in its closure
  have hcomp : ∀ {U : Set M}, IsOpen U → ∀ {x z : M}, x ∈ U →
      x ∈ closure (connectedComponentIn U z) → x ∈ connectedComponentIn U z := by
    intro U hU x z hxU hx
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hx _ hU.connectedComponentIn
      (mem_connectedComponentIn hxU)
    rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hxU
  -- the part reached from below and the part reached from above
  set V := {y | R y < c} with hV
  have hVo : IsOpen V := isOpen_lt hR continuous_const
  have hlowV : low ⊆ V := fun y (hy : R y ≤ a) => show R y < c by linarith
  obtain ⟨s, hslow, hs⟩ := (isClosed_le hR continuous_const).isCompact.elim_nhds_subcover
    (connectedComponentIn V) fun y hy =>
      hVo.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hlowV hy))
  set Nlow := ⋃ y ∈ s, connectedComponentIn V y
  have hNlowV : Nlow ⊆ V := iUnion₂_subset fun y _ => connectedComponentIn_subset _ _
  have hNlowo : IsOpen Nlow := isOpen_biUnion fun y _ => hVo.connectedComponentIn
  set W := (closure Nlow)ᶜ
  have hWo : IsOpen W := isClosed_closure.isOpen_compl
  have hWlow : ∀ y ∈ W, a < R y := fun y hy => not_le.1 fun h => hy (subset_closure (hs h))
  have hNle : closure Nlow ⊆ {y | R y ≤ c} :=
    closure_minimal (fun y hy => show R y ≤ c from (show R y < c from hNlowV hy).le) (isClosed_le hR continuous_const)
  have hhighW : high ⊆ W := fun y (hy : b ≤ R y) h => by
    have : R y ≤ c := hNle h
    linarith
  obtain ⟨t, hthigh, ht⟩ := (isClosed_le continuous_const hR).isCompact.elim_nhds_subcover
    (connectedComponentIn W) fun y hy =>
      hWo.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hhighW hy))
  set P := ⋃ y ∈ t, connectedComponentIn W y
  have hPW : P ⊆ W := iUnion₂_subset fun y _ => connectedComponentIn_subset _ _
  have hPo : IsOpen P := isOpen_biUnion fun y _ => hWo.connectedComponentIn
  have hfront : ∀ x ∈ frontier P, R x = c ∧
      ∃ Q φ, IsNeck g δ Q φ ∧ ∃ y : Space 3, ‖y‖ = 1 ∧ φ y = x := by
    intro x hx
    rw [hPo.frontier_eq] at hx
    obtain ⟨hxP, hxP'⟩ := hx
    have hxc := hxP
    rw [Finset.closure_biUnion] at hxc
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxc
    have hxN : x ∈ closure Nlow := by_contra fun h =>
      hxP' (mem_biUnion hy (hcomp hWo h hxy))
    have hxN' : x ∉ Nlow := fun h => by
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hxP _ hNlowo h
      exact hPW hw' (subset_closure hw)
    have hxN'' := hxN
    rw [Finset.closure_biUnion] at hxN''
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxN''
    have hxc : R x = c := le_antisymm (hNle hxN)
      (not_lt.1 fun h => hxN' (mem_biUnion hz (hcomp hVo h hxz)))
    refine ⟨hxc, hneck x z (connectedComponentIn W y) hxc (hslow z hz) hxz
      isPreconnected_connectedComponentIn (fun z' hz' => ?_)
      ⟨y, mem_connectedComponentIn (hhighW (hthigh y hy)), hthigh y hy⟩ hxy⟩
    obtain ⟨v, hv, hv'⟩ := mem_iUnion₂.1 (hs hz')
    exact disjoint_left.2 fun w hw hw' => connectedComponentIn_subset _ _ hw'
      (closure_mono (subset_biUnion_of_mem (u := connectedComponentIn V) hv)
        (connectedComponentIn_eq hv' ▸ hw))
  -- the scalar curvature on the necks
  have hRneck : ∀ {Q : ℝ} {φ : Space 3 → M}, IsNeck g δ Q φ →
      (∃ y : Space 3, ‖y‖ = 1 ∧ φ y ∈ frontier P) →
      3 / 4 * c ≤ Q ∧ Q ≤ 4 / 3 * c ∧ ∀ z ∈ shell 3 δ⁻¹, a < R (φ z) ∧ R (φ z) < b := by
    intro Q φ hφ ⟨y, hy, hyP⟩
    have h1 := abs_le.1 (hscal g hφ hδ2 y
      (mem_shell_of_norm_eq_one (inv_pos.2 hδ) hy))
    have h2 : R (φ y) = c := (hfront _ hyP).1
    refine ⟨by linarith, by linarith, fun z hz => ?_⟩
    have h3 := abs_le.1 (hscal g hφ hδ2 z hz)
    constructor <;> linarith
  obtain ⟨N, Q, φ, hφ, hinj, hsides⟩ := hsep (g := g) (ε := δ) (L := L) (P := P) (F := low ∪ high)
    hδ1 hL hroom fun x hx => by
      obtain ⟨-, Q, φ, hφ, y, hy, hyx⟩ := hfront x hx
      refine ⟨Q, φ, hφ, ⟨y, hy, hyx⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨z, hz, rfl⟩ hF
      obtain ⟨h1, h2⟩ := (hRneck hφ ⟨y, hy, hyx ▸ hx⟩).2.2 z hz
      rcases hF with hF | hF
      · exact (not_le.2 h1) hF
      · exact (not_le.2 h2) hF
  have hLsub : shell 3 L ⊆ shell 3 δ⁻¹ := shell_mono (by linarith)
  have hcont : ∀ i, ContinuousOn (φ i) (shell 3 L) := fun i =>
    (hφ i).1.contMDiffOn.continuousOn.mono hLsub
  have hsph : ∀ {z : Space 3}, z ∈ sphere (0 : Space 3) 1 → z ∈ shell 3 L := fun hz =>
    mem_shell_of_norm_eq_one (by linarith) (mem_sphere_zero_iff_norm.1 hz)
  have hRsph : ∀ i, ∀ z ∈ shell 3 L, a < R (φ i z) ∧ R (φ i z) < b := fun i z hz =>
    (hRneck (hφ i).1 (hφ i).2.1).2.2 z (hLsub hz)
  set S := ⋃ i, φ i '' sphere 0 1
  have hSc : IsClosed S := isClosed_spheres fun i => (hcont i).mono fun z hz => hsph hz
  -- the components that reach `low`
  set K₀ := {p | p ∈ Sᶜ ∧ ∃ q ∈ connectedComponentIn Sᶜ p, R q ≤ a}
  set D₀ := Sᶜ \ K₀
  have hK₀o : IsOpen K₀ := isOpen_iff_mem_nhds.2 fun p hp =>
    mem_of_superset (hSc.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp.1))
      fun w hw => ⟨connectedComponentIn_subset _ _ hw, connectedComponentIn_eq hw ▸ hp.2⟩
  have hD₀o : IsOpen D₀ := isOpen_iff_mem_nhds.2 fun p hp =>
    mem_of_superset (hSc.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp.1))
      fun w hw => ⟨connectedComponentIn_subset _ _ hw, fun h =>
        hp.2 ⟨hp.1, (connectedComponentIn_eq hw).symm ▸ h.2⟩⟩
  have hK₀R : ∀ p ∈ K₀, R p < b := by
    rintro p ⟨hp, q, hq, hqa⟩
    refine not_le.1 fun hb => ?_
    have hqP := hsides _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      q ⟨hq, Or.inl hqa⟩ p ⟨mem_connectedComponentIn hp, Or.inr hb⟩
    exact not_lt.2 hqa (hWlow q (hPW (hqP.2 (ht hb))))
  have hD₀R : ∀ p ∈ D₀, a < R p := fun p hp =>
    not_le.1 fun h => hp.2 ⟨hp.1, p, mem_connectedComponentIn hp.1, h⟩
  -- the two halves of a neck
  set top : Fin N → Set M := fun i => φ i '' (shell 3 L ∩ {z | 1 < ‖z‖})
  set bot : Fin N → Set M := fun i =>
    φ i '' (inversion 0 1 '' (shell 3 L ∩ {z | 1 < ‖z‖}))
  have hinvn : ∀ z : Space 3, ‖inversion (0 : Space 3) 1 z‖ = ‖z‖⁻¹ := fun z => by
    simpa [dist_zero_right] using EuclideanGeometry.dist_inversion_center (0 : Space 3) z 1
  have hinv2 : ∀ z : Space 3, inversion (0 : Space 3) 1 (inversion 0 1 z) = z := fun z =>
    EuclideanGeometry.inversion_inversion _ one_ne_zero z
  have hbotmem : ∀ i, ∀ z ∈ shell 3 L, ‖z‖ < 1 → φ i z ∈ bot i := fun i z hz h1 =>
    mem_image_of_mem _ ⟨inversion 0 1 z, ⟨inversion_mem_shell hz, show (1 : ℝ) < _ by
      rw [hinvn]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 (ne_zero_of_mem_shell hz), h1⟩⟩, hinv2 z⟩
  have hoff : ∀ i, ∀ z ∈ shell 3 L, ‖z‖ ≠ 1 → φ i z ∈ Sᶜ := fun i z hz h1 h => by
    obtain ⟨j, w, hw, hwz⟩ := mem_iUnion.1 h
    have := hinj (mk_mem_prod (mem_univ j) (hsph hw)) (mk_mem_prod (mem_univ i) hz) hwz
    exact h1 (congrArg (fun p => ‖p.2‖) this ▸ mem_sphere_zero_iff_norm.1 hw)
  have hdich : ∀ T : Set M, IsPreconnected T → T ⊆ Sᶜ → T ⊆ K₀ ∨ T ⊆ D₀ := fun T hT hTS =>
    hT.subset_or_subset hK₀o hD₀o (disjoint_sdiff_right)
      fun w hw => (em (w ∈ K₀)).imp_right fun h => ⟨hTS hw, h⟩
  have htop : ∀ i, top i ⊆ K₀ ∨ top i ⊆ D₀ := fun i =>
    hdich _ ((isPreconnected_shell_inter_one_lt L).image _ ((hcont i).mono inter_subset_left))
      (image_subset_iff.2 fun z hz => hoff i z hz.1 hz.2.ne')
  have hbot : ∀ i, bot i ⊆ K₀ ∨ bot i ⊆ D₀ := fun i => by
    refine hdich _ (((isPreconnected_shell_inter_one_lt L).image _ fun z hz =>
      (contDiffAt_const.inversion contDiffAt_const contDiffAt_id (n := 0)
        (ne_zero_of_mem_shell hz.1)).continuousAt.continuousWithinAt).image _ ((hcont i).mono ?_))
      (image_subset_iff.2 ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact inversion_mem_shell hz.1
    · rintro _ ⟨z, hz, rfl⟩
      exact hoff i _ (inversion_mem_shell hz.1) (by
        rw [hinvn]; exact (inv_lt_one_of_one_lt₀ hz.2).ne)
  have hnot : ∀ T : Set M, T.Nonempty → T ⊆ K₀ → ¬T ⊆ D₀ := fun T ⟨w, hw⟩ h h' =>
    (h' hw).2 (h hw)
  -- the spheres that are cut, and those put back
  set both : Set (Fin N) := {i | top i ⊆ K₀ ∧ bot i ⊆ K₀}
  set none' : Set (Fin N) := {i | top i ⊆ D₀ ∧ bot i ⊆ D₀}
  set cut := {i : Fin N // i ∉ both ∧ i ∉ none'}
  set K := K₀ ∪ ⋃ i ∈ both, φ i '' sphere 0 1
  set D := D₀ ∪ ⋃ i ∈ none', φ i '' sphere 0 1
  have hopen : ∀ (T : Set M) (I : Set (Fin N)), IsOpen T →
      (∀ i ∈ I, top i ⊆ T ∧ bot i ⊆ T) → IsOpen (T ∪ ⋃ i ∈ I, φ i '' sphere 0 1) := by
    intro T I hT hI
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    rcases hp with hp | hp
    · exact mem_of_superset (hT.mem_nhds hp) subset_union_left
    obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.1 hp
    refine mem_of_superset (((hφ i).1.isOpen_image hδlt (isOpen_shell _ _) hLsub).mem_nhds
      (mem_image_of_mem _ (hsph hz))) ?_
    rintro _ ⟨w, hw, rfl⟩
    rcases lt_trichotomy ‖w‖ 1 with h | h | h
    · exact Or.inl ((hI i hi).2 (hbotmem i w hw h))
    · exact Or.inr (mem_biUnion hi (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h)))
    · exact Or.inl ((hI i hi).1 (mem_image_of_mem _ ⟨hw, h⟩))
  have hspheq : ∀ i j, ∀ p, p ∈ φ i '' sphere 0 1 → p ∈ φ j '' sphere 0 1 → i = j := by
    rintro i j p ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact (congrArg Prod.fst
      (hinj (mk_mem_prod (mem_univ j) (hsph hw)) (mk_mem_prod (mem_univ i) (hsph hz)) hwz)).symm
  have htopne : ∀ i, (top i).Nonempty := fun i => by
    obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space 3))).2 (zero_le_one' ℝ)
    refine ⟨_, polar 1 (⟨θ, hθ⟩, L / 2), ⟨mem_shell_iff.2 ⟨polar_ne_zero _ _, ?_⟩, ?_⟩, rfl⟩
    · rw [log_norm_polar, one_mul, abs_of_nonneg (by linarith)]
      linarith
    · exact (Real.log_pos_iff (norm_nonneg _)).1 (by rw [log_norm_polar]; linarith)
  -- orientation
  let e : Fin (Fintype.card cut) ≃ cut := (Fintype.equivFin cut).symm
  let o : Fin (Fintype.card cut) → Space 3 → Space 3 := fun k =>
    if top (e k).1 ⊆ K₀ then id else inversion 0 1
  have hosh : ∀ k, ∀ z ∈ shell 3 L, o k z ∈ shell 3 L := fun k z hz => by
    simp only [o]
    split <;> [exact hz; exact inversion_mem_shell hz]
  have hoo : ∀ k z, o k (o k z) = z := fun k z => by
    simp only [o]
    split <;> [rfl; exact hinv2 z]
  have hosph : ∀ k, o k '' sphere (0 : Space 3) 1 = sphere 0 1 := fun k => by
    have hmaps : MapsTo (o k) (sphere (0 : Space 3) 1) (sphere 0 1) := fun z hz => by
      simp only [o, mem_sphere_zero_iff_norm] at hz ⊢
      split <;> simp [hinvn, hz]
    exact hmaps.image_subset.antisymm fun z hz => ⟨o k z, hmaps hz, hoo k z⟩
  refine ⟨Fintype.card cut, fun k => Q (e k).1, fun k z => φ (e k).1 (o k z), K, D,
    fun k => ⟨?_, (hRneck (hφ _).1 (hφ _).2.1).1, (hRneck (hφ _).1 (hφ _).2.1).2.1⟩,
    ?_, hopen K₀ both hK₀o fun i hi => hi, hopen D₀ none' hD₀o fun i hi => hi, ?_, ?_,
    fun k z hz => ⟨fun h1 => ?_, fun h1 => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [o]
    split
    · exact (hφ _).1.mono hδ4
    · exact hflip g hδ3 (hφ _).1
  · rintro ⟨k, z⟩ ⟨-, hz⟩ ⟨l, w⟩ ⟨-, hw⟩ h
    have h' := hinj (mk_mem_prod (mem_univ _) (hosh k z (shell_mono hLδ' hz)))
      (mk_mem_prod (mem_univ _) (hosh l w (shell_mono hLδ' hw))) h
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h'
    obtain rfl : k = l := e.injective (Subtype.ext h1)
    exact Prod.ext rfl (by simpa [hoo] using congrArg (o k) h2)
  · refine disjoint_left.2 fun p hpK hpD => ?_
    rcases hpK with hp | hp <;> rcases hpD with hp' | hp'
    · exact hp'.2 hp
    · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hp'
      exact hp.1 (mem_iUnion.2 ⟨i, hi⟩)
    · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hp
      exact hp'.1 (mem_iUnion.2 ⟨i, hi⟩)
    · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp
      obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp'
      obtain rfl := hspheq i j p hpi hpj
      exact hnot _ (htopne i) hi.1 hj.1
  · have hsimp : ∀ k, (fun z => φ (e k).1 (o k z)) '' sphere 0 1 = φ (e k).1 '' sphere 0 1 :=
      fun k => by rw [← image_image, hosph]
    ext p
    simp only [mem_compl_iff, mem_iUnion, hsimp]
    constructor
    · rintro hp ⟨k, hk⟩
      rcases hp with (hp | hp) | (hp | hp)
      · exact hp.1 (mem_iUnion.2 ⟨_, hk⟩)
      · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp
        exact (e k).2.1 (hspheq i _ p hpi hk ▸ hi)
      · exact hp.1 (mem_iUnion.2 ⟨_, hk⟩)
      · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp
        exact (e k).2.2 (hspheq i _ p hpi hk ▸ hi)
    · intro hp
      by_cases hS : p ∈ S
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hS
        by_cases h1 : i ∈ both
        · exact Or.inl (Or.inr (mem_biUnion h1 hi))
        · by_cases h2 : i ∈ none'
          · exact Or.inr (Or.inr (mem_biUnion h2 hi))
          · exact absurd ⟨e.symm ⟨i, h1, h2⟩, by rw [Equiv.apply_symm_apply]; exact hi⟩ hp
      · exact (em (p ∈ K₀)).imp Or.inl fun h => Or.inl ⟨hS, h⟩
  · have hz' := shell_mono hLδ' hz
    simp only [o]
    split
    · next h => exact Or.inl (h (mem_image_of_mem _ ⟨hz', h1⟩))
    · next h =>
      have hbK : bot (e k).1 ⊆ K₀ := (hbot _).resolve_right fun hb =>
        (e k).2.2 ⟨(htop _).resolve_left h, hb⟩
      exact Or.inl (hbK (mem_image_of_mem _ (mem_image_of_mem _ ⟨hz', h1⟩)))
  · have hz' := shell_mono hLδ' hz
    simp only [o]
    split
    · next h =>
      have hbD : bot (e k).1 ⊆ D₀ := (hbot _).resolve_left fun hb => (e k).2.1 ⟨h, hb⟩
      exact Or.inl (hbD (hbotmem _ z hz' h1))
    · next h =>
      refine Or.inl ((htop _).resolve_left h (mem_image_of_mem _ ⟨inversion_mem_shell hz', ?_⟩))
      show 1 < ‖inversion (0 : Space 3) 1 z‖
      rw [hinvn]
      exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 (ne_zero_of_mem_shell hz), h1⟩
  · rintro p (hp | hp)
    · exact hK₀R p hp
    · obtain ⟨i, -, z, hz, rfl⟩ := mem_iUnion₂.1 hp
      exact (hRsph i z (hsph hz)).2
  · rintro p (hp | hp)
    · exact hD₀R p hp
    · obtain ⟨i, -, z, hz, rfl⟩ := mem_iUnion₂.1 hp
      exact (hRsph i z (hsph hz)).1
  · obtain ⟨x, hx⟩ := hhigh
    refine ⟨x, Or.inl ⟨fun h => ?_, fun h => not_lt.2 hx (hK₀R x h)⟩⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
    exact not_lt.2 hx (hRsph i z (hsph hz)).2
  · -- every component of `K` reaches `low`
    have h₀ : ∀ p ∈ K₀, ∃ q ∈ connectedComponentIn K p, R q ≤ a := by
      rintro p ⟨hp, q, hq, hqa⟩
      refine ⟨q, isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hp) (fun w hw => Or.inl ⟨connectedComponentIn_subset _ _ hw,
          connectedComponentIn_eq hw ▸ ⟨q, hq, hqa⟩⟩) hq, hqa⟩
    rintro p (hp | hp)
    · exact h₀ p hp
    obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.1 hp
    -- the sphere lies in the closure of the outer half
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hcl : φ i z ∈ closure (top i) := by
      refine mem_closure_of_tendsto (f := fun s : ℝ => φ i (Real.exp s • z)) (b := 𝓝[>] 0) ?_ ?_
      · have hc : ContinuousAt (φ i) z :=
          (hcont i z (hsph hz)).continuousAt ((isOpen_shell 3 L).mem_nhds (hsph hz))
        have he : Tendsto (fun s : ℝ => Real.exp s • z) (𝓝 0) (𝓝 z) := by
          simpa using ((show Continuous fun s : ℝ => Real.exp s • z by fun_prop).tendsto 0)
        exact (hc.tendsto.comp he).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < L by linarith)] with s hs
        have hn : ‖Real.exp s • z‖ = Real.exp s := by
          rw [norm_smul, hz1, mul_one, Real.norm_of_nonneg (Real.exp_pos s).le]
        refine mem_image_of_mem _ ⟨mem_shell_iff.2 ⟨smul_ne_zero (Real.exp_ne_zero s)
          (ne_zero_of_mem_unit_sphere ⟨z, hz⟩), ?_⟩, ?_⟩
        · rw [hn, Real.log_exp, abs_of_pos hs.1]
          exact hs.2
        · show 1 < ‖Real.exp s • z‖
          rw [hn]
          exact Real.one_lt_exp_iff.2 hs.1
    have hpre : IsPreconnected (insert (φ i z) (top i)) :=
      ((isPreconnected_shell_inter_one_lt L).image _ ((hcont i).mono inter_subset_left))
        |>.subset_closure (subset_insert _ _) (insert_subset_iff.2 ⟨hcl, subset_closure⟩)
    obtain ⟨w, hw⟩ := htopne i
    obtain ⟨q, hq, hqa⟩ := h₀ w (hi.1 hw)
    refine ⟨q, ?_, hqa⟩
    have hwc : w ∈ connectedComponentIn K (φ i z) :=
      hpre.subset_connectedComponentIn (mem_insert _ _)
        (insert_subset_iff.2 ⟨Or.inr (mem_biUnion hi (mem_image_of_mem _ hz)), fun v hv => Or.inl (hi.1 hv)⟩) (mem_insert_of_mem _ hw)
    rwa [connectedComponentIn_eq hwc]

end Riemannian.Surgery
