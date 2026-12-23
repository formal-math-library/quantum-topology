/-
The number of zeros of a many-valued map does not change along a segment of maps.
-/
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Count

/-!
# Many-valued maps: the number of zeros along a segment

Two smooth `N`-valued maps `g` and `g'` near the same map `F` have the same signed number of zeros
in a compact set, if these are regular and the maps `g + s (g' - g)` have no zeros on the frontier.
The map `g` is changed into `g'` by finitely many steps, each in one ball, where both split into
branches.

## Main result

* `SignedZeros.IsOrientedAtlas.manyCount_eq_of_segment`: the number along a segment.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
  {κ : X → OpenPartialHomeomorph X E} {F : X → Fin N → E} {g g' : E → X → E} {K : Set X} {x x₀ : X}

/-- Bump functions interpolate between adapted maps. -/
theorem IsAdapted.interpolation {σ : X → ℝ} (hσ : ∀ x, SmoothAt κ σ x) (hg : IsAdapted κ F g x)
    (hg' : IsAdapted κ F g' x) (v : E) :
    IsAdapted κ F (fun w x => g w x + σ x • (g' w x - g w x) - v) x := fun k => by
  refine ⟨?_, ?_⟩
  · filter_upwards [(hg k).1, (hg' k).1] with y hy hy' using (hσ y).interpolation hy hy' v
  · filter_upwards [(hg k).2, (hg' k).2] with q hq hq'
    simp only [hq, hq']

/-- The segments through zero form a closed set. -/
theorem isClosed_setOf_segment :
    IsClosed {q : E × E | ∃ s ∈ Icc (0 : ℝ) 1, q.1 + s • (q.2 - q.1) = 0} := by
  have h : IsClosed {p : Icc (0 : ℝ) 1 × (E × E) | p.2.1 + (p.1 : ℝ) • (p.2.2 - p.2.1) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  convert isClosedMap_snd_of_compactSpace _ h using 1
  ext q
  exact ⟨fun ⟨s, hs, h⟩ => ⟨(⟨s, hs⟩, q), h, rfl⟩, fun ⟨p, hp, h⟩ => ⟨p.1, p.1.2, h ▸ hp⟩⟩

namespace IsOrientedAtlas

variable [FiniteDimensional ℝ E] [T2Space X] (hκ : IsOrientedAtlas κ)
include hκ

/-- **A change in one ball** keeps the number. -/
theorem manyCount_eq_of_eqOn_compl (hK : IsCompact K) (hF : ∀ x ∈ K, IsManyContinuousAt F x)
    {r : ℝ} (hr : 0 < r) (hr' : closedBall (κ x₀ x₀) r ⊆ (κ x₀).target)
    (hg : ∀ x ∈ K, IsAdapted κ F g x) (hg' : ∀ x ∈ K, IsAdapted κ F g' x)
    (hs : ∀ x ∈ (κ x₀).symm '' closedBall (κ x₀ x₀) r, x ∈ K ∧
      (∃ π : Equiv.Perm (Fin N), ∀ k, g (F x (π k)) =ᶠ[𝓝 x] g (F x₀ k)) ∧
      ∃ π : Equiv.Perm (Fin N), ∀ k, g' (F x (π k)) =ᶠ[𝓝 x] g' (F x₀ k))
    (heq : ∀ w, ∀ x ∉ (κ x₀).symm '' closedBall (κ x₀ x₀) (r / 2), g' w x = g w x)
    (h0 : ∀ p ∈ sphere (κ x₀ x₀) r, ∀ k, g (F x₀ k) ((κ x₀).symm p) ≠ 0)
    (hgr : ∀ x ∈ K, ∀ k, g (F x k) x = 0 → jacobianSign κ (g (F x k)) x ≠ 0)
    (hgr' : ∀ x ∈ K, ∀ k, g' (F x k) x = 0 → jacobianSign κ (g' (F x k)) x ≠ 0) :
    manyCount κ F g K = manyCount κ F g' K := by
  set C := (κ x₀).symm '' closedBall (κ x₀ x₀) r
  have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    ((κ x₀).continuousOn_symm.mono hr')
  have hL : IsClosed ((κ x₀).symm '' closedBall (κ x₀ x₀) (r / 2)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn ((κ x₀).continuousOn_symm.mono
      ((closedBall_subset_closedBall (by linarith)).trans hr'))).isClosed
  have hCK : C ⊆ K := fun x hx => (hs x hx).1
  -- the sum over a map in two parts
  have key : ∀ f : E → X → E, (∀ x ∈ K, IsAdapted κ F f x) →
      (∀ x ∈ K, ∀ k, f (F x k) x = 0 → jacobianSign κ (f (F x k)) x ≠ 0) →
      (∀ x ∈ C, ∃ π : Equiv.Perm (Fin N), ∀ k, f (F x (π k)) =ᶠ[𝓝 x] f (F x₀ k)) →
      (∀ k, ∀ x ∈ C, f (F x₀ k) x = 0 → jacobianSign κ (f (F x₀ k)) x ≠ 0) ∧
      manyCount κ F f K = ∑ k, count κ (f (F x₀ k)) C +
        ∑ᶠ x ∈ K \ C, ∑ k, zeroSign κ (f (F x k)) x := by
    intro f hf hfr hfs
    have hfin := hκ.finite_zeros_many hK hF hf hfr
    refine ⟨fun k x hx h => ?_, ?_⟩
    · obtain ⟨π, hπ⟩ := hfs x hx
      rw [← hκ.jacobianSign_congr (hπ k)]
      exact hfr x (hCK hx) _ ((hπ k).eq_of_nhds.trans h)
    rw [← hκ.manyCount_eq_sum_count hfs, manyCount, manyCount, ← finsum_mem_inter_add_sdiff' C,
      inter_eq_self_of_subset_right hCK]
    · refine hfin.subset fun x hx => ⟨hx.1, ?_⟩
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.2
      exact ⟨k, by_contra fun h => hk (zeroSign_of_ne h)⟩
    · refine fun k => hfin.subset fun x hx => ⟨hCK hx.1, ?_⟩
      obtain ⟨π, hπ⟩ := hfs x hx.1
      exact ⟨π k, (hπ k).eq_of_nhds.trans hx.2⟩
  obtain ⟨h1, h2⟩ := key g hg hgr fun x hx => (hs x hx).2.1
  obtain ⟨h3, h4⟩ := key g' hg' hgr' fun x hx => (hs x hx).2.2
  rw [h2, h4]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => hκ.count_eq_of_eqOn_compl hC hr hr'
      (fun p hp => mem_image_of_mem _ hp)
      (fun x hx => hκ.smoothAt_branch (hg x (hCK hx)) (hs x hx).2.1 k)
      (fun x hx => hκ.smoothAt_branch (hg' x (hCK hx)) (hs x hx).2.2 k) (heq _)
      (fun p hp => h0 p hp k) (h1 k) (h3 k)
  · refine finsum_mem_congr rfl fun x hx => Finset.sum_congr rfl fun k _ =>
      (hκ.zeroSign_congr ?_).symm
    have hxL : x ∉ (κ x₀).symm '' closedBall (κ x₀ x₀) (r / 2) := fun h =>
      hx.2 (image_mono (closedBall_subset_closedBall (by linarith)) h)
    filter_upwards [hL.isOpen_compl.mem_nhds hxL] with y hy using heq _ y hy

/-- **From `g` to `g'` ball by ball**: some function `σ` with values in `[0, 1]` is one near the
centres of given balls, and `g` and `g + σ (g' - g)` take almost every value equally often. -/
theorem exists_interpolation_many [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hK : IsCompact K) (hF : ∀ x ∈ K, IsManyContinuousAt F x)
    (hg : ∀ x ∈ K, IsAdapted κ F g x) (hg' : ∀ x ∈ K, IsAdapted κ F g' x) {ρ : X → X → ℝ}
    {r : X → ℝ} (T : Finset X)
    (hr : ∀ a ∈ T, 0 < r a ∧ closedBall (κ a a) (r a) ⊆ (κ a).target ∧
      ∀ x ∈ (κ a).symm '' closedBall (κ a a) (r a), x ∈ K ∧ ∃ π : Equiv.Perm (Fin N), ∀ k,
        g (F x (π k)) =ᶠ[𝓝 x] g (F a k) ∧ g' (F x (π k)) =ᶠ[𝓝 x] g' (F a k))
    (hρ : ∀ a ∈ T, (∀ x, SmoothAt κ (ρ a) x) ∧ (∀ x, ρ a x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∉ (κ a).symm '' closedBall (κ a a) (r a / 2), ρ a x = 0) :
    ∃ σ : X → ℝ, (∀ x, SmoothAt κ σ x) ∧ (∀ x, σ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ a ∈ T, ∀ x, ρ a x = 1 → σ x = 1) ∧
        ∀ᵐ v ∂μ, manyCount κ F (fun w x => g w x - v) K =
          manyCount κ F (fun w x => g w x + σ x • (g' w x - g w x) - v) K := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun x => contDiffAt_const, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    obtain ⟨σ, hσ, hσI, hσ1, hσv⟩ := ih (fun b hb => hr b (Finset.mem_insert_of_mem hb))
      fun b hb => hρ b (Finset.mem_insert_of_mem hb)
    obtain ⟨hra, hrt, hrs⟩ := hr a (Finset.mem_insert_self a T)
    obtain ⟨hρa, hρI, hρ0⟩ := hρ a (Finset.mem_insert_self a T)
    let τ : X → ℝ := fun x => σ x + ρ a x * (1 - σ x)
    have hτ : ∀ x, SmoothAt κ τ x := fun x =>
      ContDiffAt.add (hσ x) (ContDiffAt.mul (hρa x) (ContDiffAt.sub contDiffAt_const (hσ x)))
    refine ⟨τ, hτ, fun x => ?_, fun b hb x hx => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hσI x
      obtain ⟨h3, h4⟩ := hρI x
      exact ⟨by simp only [τ]; nlinarith, by simp only [τ]; nlinarith⟩
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · simp only [τ, hx]
        ring
      · simp only [τ, hσ1 b hb x hx]
        ring
    have hh : ∀ θ : X → ℝ, (∀ x, SmoothAt κ θ x) → ∀ v, ∀ x ∈ K,
        IsAdapted κ F (fun w x => g w x + θ x • (g' w x - g w x) - v) x := fun θ hθ v x hx =>
      (hg x hx).interpolation hθ (hg' x hx) v
    have hh0 : ∀ θ : X → ℝ, (∀ x, SmoothAt κ θ x) → ∀ x ∈ K,
        IsAdapted κ F (fun w x => g w x + θ x • (g' w x - g w x)) x := fun θ hθ x hx => by
      simpa using hh θ hθ 0 x hx
    have hsphere (k : Fin N) := hκ.ae_ne_of_mem_sphere μ (f := fun x => g (F a k) x +
      σ x • (g' (F a k) x - g (F a k) x)) hra hrt fun p hp => by
        have hp' := mem_image_of_mem (κ a).symm hp
        obtain ⟨hpK, π, hπ⟩ := hrs _ hp'
        simpa using (hσ _).interpolation
          (hκ.smoothAt_branch (hg _ hpK) ⟨π, fun k => (hπ k).1⟩ k)
          (hκ.smoothAt_branch (hg' _ hpK) ⟨π, fun k => (hπ k).2⟩ k) 0
    filter_upwards [hσv, hκ.ae_regular_many μ hK hF (hh0 σ hσ),
      hκ.ae_regular_many μ hK hF (hh0 τ hτ), ae_all_iff.2 hsphere] with v h1 h2 h3 h4
    rw [h1]
    refine hκ.manyCount_eq_of_eqOn_compl hK hF hra hrt (hh σ hσ v) (hh τ hτ v)
      (fun x hx => ⟨(hrs x hx).1, ?_, ?_⟩) (fun w x hx => ?_)
      (fun p hp k => sub_ne_zero.2 (h4 k p hp)) (fun x hx k h0 => ?_) fun x hx k h0 => ?_
    · obtain ⟨-, π, hπ⟩ := hrs x hx
      refine ⟨π, fun k => ?_⟩
      filter_upwards [(hπ k).1, (hπ k).2] with y hy hy'
      rw [hy, hy']
    · obtain ⟨-, π, hπ⟩ := hrs x hx
      refine ⟨π, fun k => ?_⟩
      filter_upwards [(hπ k).1, (hπ k).2] with y hy hy'
      rw [hy, hy']
    · simp [τ, hρ0 x hx]
    · rw [jacobianSign_sub_const]
      exact h2 x hx k (sub_eq_zero.1 h0)
    · rw [jacobianSign_sub_const]
      exact h3 x hx k (sub_eq_zero.1 h0)

/-- **The number along a segment**: if the zeros of the maps `g + s (g' - g)` in a compact set lie
in its interior, and those of `g` and `g'` are regular, both have as many, with signs. -/
theorem manyCount_eq_of_segment (hK : IsCompact K) (hF : ∀ x ∈ K, IsManyContinuousAt F x)
    (hg : ∀ x ∈ K, IsAdapted κ F g x) (hg' : ∀ x ∈ K, IsAdapted κ F g' x)
    (hseg : ∀ x ∈ K, ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      g (F x k) x + s • (g' (F x k) x - g (F x k) x) = 0 → x ∈ interior K)
    (hgr : ∀ x ∈ K, ∀ k, g (F x k) x = 0 → jacobianSign κ (g (F x k)) x ≠ 0)
    (hgr' : ∀ x ∈ K, ∀ k, g' (F x k) x = 0 → jacobianSign κ (g' (F x k)) x ≠ 0) :
    manyCount κ F g K = manyCount κ F g' K := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let G (w : E) (x : X) : E × E := (g w x, g' w x)
  have hG : ∀ x ∈ K, ∀ k, ∀ᶠ q in 𝓝 (F x k, x), G q.1 q.2 = G (F x k) q.2 := fun x hx k => by
    filter_upwards [(hg x hx k).2, (hg' x hx k).2] with q h h' using Prod.ext h h'
  -- the zeros of all maps of the segment
  set Z : Set X := {x ∈ K | ∃ k, G (F x k) x ∈
    {q : E × E | ∃ s ∈ Icc (0 : ℝ) 1, q.1 + s • (q.2 - q.1) = 0}} with hZdef
  have hZmem : ∀ x ∈ K, ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      g (F x k) x + s • (g' (F x k) x - g (F x k) x) = 0 → x ∈ Z :=
    fun x hx k s hs h => ⟨hx, k, s, hs, h⟩
  have hZK : ∀ x ∈ Z, x ∈ interior K := fun x ⟨hx, k, s, hs, h⟩ => hseg x hx k s hs h
  have hZ : IsCompact Z := isCompact_setOf_exists_mem isClosed_setOf_segment hK fun x hx =>
    (hF x hx).comp_adapted (hG x hx) fun k =>
      (hκ.continuousAt (hg x hx k).1.self_of_nhds).prodMk
        (hκ.continuousAt (hg' x hx k).1.self_of_nhds)
  -- balls and bump functions
  have hball : ∀ z ∈ Z, ∃ r, 0 < r ∧ closedBall (κ z z) r ⊆ (κ z).target ∧
      ∀ x ∈ (κ z).symm '' closedBall (κ z z) r, x ∈ K ∧ ∃ π : Equiv.Perm (Fin N), ∀ k,
        g (F x (π k)) =ᶠ[𝓝 x] g (F z k) ∧ g' (F x (π k)) =ᶠ[𝓝 x] g' (F z k) := fun z hz => by
    have h1 := (κ z).open_target.mem_nhds ((κ z).map_source (hκ.mem_source z))
    have h2 := (κ z).tendsto_symm (hκ.mem_source z) (inter_mem
      (mem_interior_iff_mem_nhds.1 (hZK z hz)) ((hF z hz.1).eventually_split (hG z hz.1)))
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem h1 h2)
    refine ⟨r, hr, fun p hp => (h hp).1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, hpK, π, hπ⟩ := h hp
    exact ⟨hpK, π, fun k => ⟨(hπ k).fun_comp Prod.fst, (hπ k).fun_comp Prod.snd⟩⟩
  choose! r hr using hball
  choose! ρ hρ using fun z (hz : z ∈ Z) => hκ.exists_bump (hr z hz).1 (hr z hz).2.1
  obtain ⟨T, hTZ, hT⟩ := hZ.elim_nhds_subcover (fun z => interior {x | ρ z x = 1})
    fun z hz => interior_mem_nhds.2 (hρ z hz).2.2.1
  obtain ⟨σ, hσ, hσI, hσ1, hσv⟩ := hκ.exists_interpolation_many μ hK hF hg hg' T
    (fun a ha => hr a (hTZ a ha)) fun a ha => ⟨(hρ a (hTZ a ha)).1, (hρ a (hTZ a ha)).2.1,
      (hρ a (hTZ a ha)).2.2.2⟩
  set h : E → X → E := fun w x => g w x + σ x • (g' w x - g w x) with hh
  have hhK : ∀ x ∈ K, IsAdapted κ F h x := fun x hx => by
    simpa using (hg x hx).interpolation hσ (hg' x hx) 0
  have hgerm : ∀ x ∈ Z, ∀ w, h w =ᶠ[𝓝 x] g' w := fun x hx w => by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT hx)
    filter_upwards [isOpen_interior.mem_nhds hxa] with y hy
    have hy1 : y ∈ {x | ρ a x = 1} := interior_subset hy
    simp [hh, hσ1 a ha y hy1]
  have hhZ : ∀ x ∈ K, ∀ k, h (F x k) x = 0 → x ∈ Z := fun x hx k h0 => hZmem x hx k _ (hσI x) h0
  have hgZ : ∀ x ∈ K, ∀ k, g' (F x k) x = 0 → x ∈ Z := fun x hx k h0 =>
    hZmem x hx k 1 (right_mem_Icc.2 zero_le_one) (by simp [h0])
  have hcount : manyCount κ F h K = manyCount κ F g' K := by
    refine finsum_mem_congr rfl fun x hx => Finset.sum_congr rfl fun k _ => ?_
    by_cases hxZ : x ∈ Z
    · exact hκ.zeroSign_congr (hgerm x hxZ _)
    · rw [zeroSign_of_ne fun h0 => hxZ (hhZ x hx k h0),
        zeroSign_of_ne fun h0 => hxZ (hgZ x hx k h0)]
  have hhr : ∀ x ∈ K, ∀ k, h (F x k) x = 0 → jacobianSign κ (h (F x k)) x ≠ 0 := fun x hx k h0 => by
    have hxZ := hhZ x hx k h0
    rw [hκ.jacobianSign_congr (hgerm x hxZ _)]
    exact hgr' x hx k ((hgerm x hxZ _).eq_of_nhds ▸ h0)
  have h1 := hκ.eventually_manyCount_sub_eq hK hF hg (fun x hx k h0 => hseg x hx k 0
    (left_mem_Icc.2 zero_le_one) (by simp [h0])) hgr
  have h2 := hκ.eventually_manyCount_sub_eq hK hF hhK
    (fun x hx k h0 => hseg x hx k _ (hσI x) h0) hhr
  obtain ⟨v, hv, h3⟩ := (Measure.dense_of_ae (hσv.and ((hκ.ae_regular_many μ hK hF hg).and
    (hκ.ae_regular_many μ hK hF hhK)))).inter_nhds_nonempty (h1.and h2)
  rw [← h3.1 hv.2.1, ← hcount, ← h3.2 hv.2.2]
  exact hv.1

end IsOrientedAtlas

end SignedZeros
