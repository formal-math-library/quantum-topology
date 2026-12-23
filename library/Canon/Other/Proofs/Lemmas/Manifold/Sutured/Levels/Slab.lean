import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Switch
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Monotone slabs

In a slab of levels of `z` a zero set is monotone of sign `σ` when at each of its points in the
slab some vector raises `z` at unit speed and `σ g` at positive speed. The condition is convex, so
then a field does so at all these points and may be prescribed near a closed set off them. The
flow of such a field, cut off near the ends of the slab, crosses the zero set once at most along
each of its moving orbits: in the sphere it brings a level down to a lower one and moves no point
of the set to another.

## Main definitions

* `Canon.Sutured.IsMonotoneSlab`

## Main results

* `Canon.Sutured.IsMonotoneSlab.exists_field`
* `Canon.Sutured.exists_levelDrop_of_field`
-/

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {z g : N → ℝ} {σ a b : ℝ}

/-- At each zero of `g` in the slab `a ≤ z ≤ b` some vector raises `z` at unit speed and `σ g` at
positive speed. -/
def IsMonotoneSlab (z g : N → ℝ) (σ a b : ℝ) : Prop :=
  ∀ x, g x = 0 → z x ∈ Icc a b → ∃ w : TangentSpace (𝓡 3) x,
    mvfderiv (𝓡 3) z x w = 1 ∧ 0 < σ * mvfderiv (𝓡 3) g x w

theorem IsMonotoneSlab.mono (h : IsMonotoneSlab z g σ a b) {a' b' : ℝ}
    (hab : Icc a' b' ⊆ Icc a b) : IsMonotoneSlab z g σ a' b' :=
  fun x hg hx => h x hg (hab hx)

variable [IsManifold (𝓡 3) ∞ N]

/-- The derivative of a function along a smooth field on an open set is continuous. -/
private theorem continuousOn_mfderiv_field_of_open {U : Set N} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U) {Y : (y : N) → TangentSpace (𝓡 3) y}
    (hY : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U) :
    ContinuousOn (fun y => mvfderiv (𝓡 3) g y (Y y)) U := by
  refine (((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn
    ((hg.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp hY
      fun y hy => hy)).congr fun y hy => ?_).continuousOn
  show _ = (tangentMapWithin (𝓡 3) 𝓘(ℝ, ℝ) g U ⟨y, Y y⟩).2
  rw [tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt hy)
    ((hg.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
  rfl

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of two functions as a pair. -/
private theorem mfderiv_pair_apply {f : N → ℝ} {x : N} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (w : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x w =
      (mvfderiv (𝓡 3) f x w, mvfderiv (𝓡 3) g x w) := by
  have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x
      ((mvfderiv (𝓡 3) f x).prod (mvfderiv (𝓡 3) g x)) :=
    ⟨hf.continuousAt.prodMk hg.continuousAt, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  exact DFunLike.congr_fun h.mfderiv w

/-- About a zero in the slab a field does what is asked of it there. -/
private theorem exists_local_monotone_field (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {O : Set N}
    (hO : IsOpen O) (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g O) {x : N} (hx : x ∈ O)
    {w : TangentSpace (𝓡 3) x} (hwz : mvfderiv (𝓡 3) z x w = 1)
    (hwg : 0 < σ * mvfderiv (𝓡 3) g x w) :
    ∃ (U : Set N) (Y : (y : N) → TangentSpace (𝓡 3) y), IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, mvfderiv (𝓡 3) z y (Y y) = 1 ∧
        0 < σ * mvfderiv (𝓡 3) g y (Y y) := by
  have hσ : σ ≠ 0 := fun h => by simp [h] at hwg
  -- either both functions are coordinates, or all vectors of unit speed agree on `g`
  have hgd : ∀ y ∈ O, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y := fun y hy =>
    (hg.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
  by_cases hk : ∃ u, mvfderiv (𝓡 3) z x u = 0 ∧ mvfderiv (𝓡 3) g x u ≠ 0
  · obtain ⟨u, hu, hu'⟩ := hk
    have hsur : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (z y, g y)) x) := by
      rintro ⟨s, t⟩
      refine ⟨s • w + ((t - s * mvfderiv (𝓡 3) g x w) / mvfderiv (𝓡 3) g x u) • u, ?_⟩
      rw [mfderiv_pair_apply (hz.mdifferentiableAt (by simp)) (hgd x hx)]
      simp only [map_add, map_smul, hu, hwz, smul_eq_mul]
      refine Prod.ext (by simp) ?_
      field_simp
      ring
    obtain ⟨U, Y, hU, hxU, hUO, hY, hYv⟩ := exists_local_field_mfderiv_eq hO
      (hz.contMDiffOn.prodMk_space hg) hx hsur ((1 : ℝ), σ)
    refine ⟨U, Y, hU, hxU, hUO, hY, fun y hy => ?_⟩
    have h :=
      (mfderiv_pair_apply (hz.mdifferentiableAt (by simp)) (hgd y (hUO hy)) (Y y)).symm.trans
      (hYv y hy)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact ⟨h1, lt_of_lt_of_eq (mul_self_pos.2 hσ) (congrArg (σ * ·) h2).symm⟩
  · push Not at hk
    obtain ⟨U, Y, hU, hxU, hUO, hY, hYv⟩ := exists_local_field_mfderiv_eq_one hO hz.contMDiffOn hx
      (fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (hwz.symm.trans (DFunLike.congr_fun h w)))
    have hYz : mvfderiv (𝓡 3) z x (Y x) = 1 := hYv x hxU
    have hYx : mvfderiv (𝓡 3) g x (Y x) = mvfderiv (𝓡 3) g x w := by
      have := hk (Y x - w) (by rw [map_sub, hYz, hwz, sub_self])
      rwa [map_sub, sub_eq_zero] at this
    have hc := continuousOn_mfderiv_field_of_open hU (hg.mono hUO) hY
    refine ⟨U ∩ (fun y => σ * mvfderiv (𝓡 3) g y (Y y)) ⁻¹' Ioi 0, Y,
      (continuousOn_const.mul hc).isOpen_inter_preimage hU isOpen_Ioi,
      ⟨hxU, ?_⟩, inter_subset_left.trans hUO, hY.mono inter_subset_left,
      fun y hy => ⟨hYv y hy.1, hy.2⟩⟩
    exact lt_of_lt_of_eq hwg (congrArg (σ * ·) hYx).symm

variable [T2Space N] [SigmaCompactSpace N]

/-- In a monotone slab a field raises `z` at unit speed and `σ g` at positive speed on its zeros,
and is a given one on a closed set. -/
theorem IsMonotoneSlab.exists_field (h : IsMonotoneSlab z g σ a b)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hzreg : ∀ x, z x ∈ Icc a b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0)
    {C W : Set N} (hC : IsClosed C) (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g Cᶜ)
    (hW : IsOpen W) (hCW : C ∩ z ⁻¹' Icc a b ⊆ W) {X₀ : (x : N) → TangentSpace (𝓡 3) x}
    (hX₀ : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X₀ x⟩ : TangentBundle (𝓡 3) N)) W)
    (hX₀z : ∀ x ∈ W, z x ∈ Icc a b → mvfderiv (𝓡 3) z x (X₀ x) = 1)
    (hX₀g : ∀ x ∈ W, x ∉ C → g x = 0 → z x ∈ Icc a b →
      0 < σ * mvfderiv (𝓡 3) g x (X₀ x)) :
    ∃ v : (x : N) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) N)) ∧
      (∀ x, z x ∈ Icc a b → mvfderiv (𝓡 3) z x (v x) = 1) ∧
      (∀ x, x ∉ C → g x = 0 → z x ∈ Icc a b →
        0 < σ * mvfderiv (𝓡 3) g x (v x)) ∧
      ∀ x ∈ C, z x ∈ Icc a b → v x = X₀ x := by
  classical
  let t : (x : N) → Set (TangentSpace (𝓡 3) x) := fun x => {Y |
    (z x ∈ Icc a b → mvfderiv (𝓡 3) z x Y = 1) ∧
    (x ∉ C → g x = 0 → z x ∈ Icc a b → 0 < σ * mvfderiv (𝓡 3) g x Y) ∧
    (x ∈ C → z x ∈ Icc a b → Y = X₀ x)}
  have ht : ∀ x, Convex ℝ (t x) := fun x Y hY Z hZ p q hp hq hpq => by
    refine ⟨fun h => ?_, fun hc hg hx => ?_, fun hc hx => ?_⟩
    · rw [map_add, map_smul, map_smul, hY.1 h, hZ.1 h, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        hpq]
    · exact (convex_halfSpace_gt ((σ • mvfderiv (𝓡 3) g x).isLinear) 0)
        (hY.2.1 hc hg hx) (hZ.2.1 hc hg hx) hp hq hpq
    · rw [hY.2.2 hc hx, hZ.2.2 hc hx, ← add_smul, hpq, one_smul]
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := (⊤ : ℕ∞))
    (TangentSpace (𝓡 3) : N → Type _) t ht fun x => by
    by_cases hx : z x ∈ Icc a b
    swap
    · exact ⟨(z ⁻¹' Icc a b)ᶜ, (isClosed_Icc.preimage hz.continuous).isOpen_compl.mem_nhds hx,
        fun _ => 0, (Bundle.contMDiff_zeroSection (n := ∞) (IB := 𝓡 3)
          (F := EuclideanSpace ℝ (Fin 3)) ℝ (TangentSpace (𝓡 3) : N → Type _)).contMDiffOn,
        fun y hy => ⟨fun h => absurd h hy, fun _ _ h => absurd h hy, fun _ h => absurd h hy⟩⟩
    by_cases hxC : x ∈ C
    · exact ⟨W, hW.mem_nhds (hCW ⟨hxC, hx⟩), X₀, hX₀, fun y hy =>
        ⟨hX₀z y hy, hX₀g y hy, fun _ _ => rfl⟩⟩
    by_cases hgx : g x = 0
    · obtain ⟨w, hwz, hwg⟩ := h x hgx hx
      obtain ⟨U, Y, hU, hxU, hUC, hY, hYv⟩ :=
        exists_local_monotone_field hz hC.isOpen_compl hg hxC hwz hwg
      exact ⟨U, hU.mem_nhds hxU, Y, hY, fun y hy =>
        ⟨fun _ => (hYv y hy).1, fun _ _ _ => (hYv y hy).2, fun h => absurd h (hUC hy)⟩⟩
    · have hO : IsOpen (Cᶜ ∩ g ⁻¹' {0}ᶜ) :=
        hg.continuousOn.isOpen_inter_preimage hC.isOpen_compl isOpen_compl_singleton
      obtain ⟨U, Y, hU, hxU, hUO, hY, hYv⟩ :=
        exists_local_field_mfderiv_eq_one hO hz.contMDiffOn ⟨hxC, hgx⟩ (hzreg x hx)
      exact ⟨U, hU.mem_nhds hxU, Y, hY, fun y hy =>
        ⟨fun _ => hYv y hy, fun _ h => absurd h (hUO hy).2, fun h => absurd h (hUO hy).1⟩⟩
  exact ⟨fun x => v x, v.contMDiff, fun x => (hv x).1, fun x => (hv x).2.1, fun x => (hv x).2.2⟩

/-- A monotone slab may be widened a little at both ends. -/
theorem IsMonotoneSlab.exists_widen [CompactSpace N] (h : IsMonotoneSlab z g σ a b)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hzreg : ∀ x, z x ∈ Icc a b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0) (hab : a ≤ b) :
    ∃ δ > (0 : ℝ), IsMonotoneSlab z g σ (a - δ) (b + δ) := by
  obtain ⟨v, hv, hvz, hvg, -⟩ := h.exists_field hz hzreg (C := ∅) (W := ∅) isClosed_empty
    hg.contMDiffOn isOpen_empty (by simp) (X₀ := fun _ => 0) (fun _ h => absurd h (notMem_empty _))
    (fun _ h => absurd h (notMem_empty _)) fun _ h => absurd h (notMem_empty _)
  have hdz := continuousOn_univ.1 (continuousOn_mfderiv_field_of_open isOpen_univ hz.contMDiffOn
    hv.contMDiffOn)
  have hdg := continuousOn_univ.1 (continuousOn_mfderiv_field_of_open isOpen_univ hg.contMDiffOn
    hv.contMDiffOn)
  set G := {x | 0 < mvfderiv (𝓡 3) z x (v x) ∧
    (g x ≠ 0 ∨ 0 < σ * mvfderiv (𝓡 3) g x (v x))} with hG
  have hGo : IsOpen G := (isOpen_lt continuous_const hdz).inter
    ((isOpen_ne_fun hg.continuous continuous_const).union
      (isOpen_lt continuous_const (continuous_const.mul hdg)))
  have hband : ∀ x, z x ∈ Icc a b → x ∈ G := fun x hx => by
    refine ⟨by rw [hvz x hx]; exact one_pos, ?_⟩
    by_cases h0 : g x = 0
    · exact .inr (hvg x (notMem_empty x) h0 hx)
    · exact .inl h0
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > (0 : ℝ), Metric.cthickening δ (Icc a b) ⊆ (z '' Gᶜ)ᶜ :=
    isCompact_Icc.exists_cthickening_subset_open
      (hGo.isClosed_compl.isCompact.image hz.continuous).isClosed.isOpen_compl
      fun c hc ⟨x, hx, hxc⟩ => hx (hband x (hxc ▸ hc))
  refine ⟨δ, hδ, fun x h0 hx => ?_⟩
  have hxG : x ∈ G := by
    by_contra hxG
    refine hsub ?_ ⟨x, hxG, rfl⟩
    obtain ⟨c, hc, hd⟩ : ∃ c ∈ Icc a b, |z x - c| ≤ δ := by
      rcases lt_or_ge (z x) a with ha | ha
      · exact ⟨a, left_mem_Icc.2 hab, abs_le.2 ⟨by linarith [hx.1], by linarith⟩⟩
      rcases lt_or_ge b (z x) with hb | hb
      · exact ⟨b, right_mem_Icc.2 hab, abs_le.2 ⟨by linarith, by linarith [hx.2]⟩⟩
      · exact ⟨z x, ⟨ha, hb⟩, by simp [hδ.le]⟩
    exact Metric.mem_cthickening_of_dist_le (z x) c δ _ hc (Real.dist_eq _ _ ▸ hd)
  refine ⟨(mvfderiv (𝓡 3) z x (v x))⁻¹ • v x, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hxG.1.ne']
  · rw [map_smul, smul_eq_mul, mul_left_comm]
    exact mul_pos (inv_pos.2 hxG.1) (hxG.2.resolve_left (absurd h0))

/-- Before a point where a function that increases at each of its zeros is not positive, it is
negative. -/
private theorem neg_of_deriv_pos_at_zeros {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, f t = 0 → 0 < f' t) {s t : ℝ} (hlt : s < t) (ht : f t ≤ 0) : f s < 0 := by
  have hright : ∀ {u}, f u = 0 → ∀ᶠ y in 𝓝[>] u, 0 < f y := fun {u} hu => by
    filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi u)
      (fun h : u < u => lt_irrefl u h)).1 (hf u).hasDerivWithinAt).eventually
        (eventually_gt_nhds (h u hu)), self_mem_nhdsWithin] with y hy hyu
    rw [slope_def_field, hu, sub_zero] at hy
    exact (div_pos_iff_of_pos_right (sub_pos.2 hyu)).1 hy
  have hleft : ∀ {u}, f u = 0 → ∀ᶠ y in 𝓝[<] u, f y < 0 := fun {u} hu => by
    filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' (s := Iio u)
      (fun h : u < u => lt_irrefl u h)).1 (hf u).hasDerivWithinAt).eventually
        (eventually_gt_nhds (h u hu)), self_mem_nhdsWithin] with y hy hyu
    rw [slope_def_field, hu, sub_zero] at hy
    by_contra hc
    exact (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hc) (sub_nonpos.2 (le_of_lt hyu))).not_gt hy
  by_contra! hs
  obtain ⟨p, hps, hpt, hp⟩ : ∃ p, s ≤ p ∧ p < t ∧ 0 < f p := by
    rcases hs.eq_or_lt with e | hs'
    · obtain ⟨p, hp, hpst⟩ := ((hright e.symm).and (Ioo_mem_nhdsGT hlt)).exists
      exact ⟨p, hpst.1.le, hpst.2, hp⟩
    · exact ⟨s, le_rfl, hlt, hs'⟩
  -- the first zero after `p`
  have hc : Continuous f := continuous_iff_continuousAt.2 fun u => (hf u).continuousAt
  set Z := Icc p t ∩ f ⁻¹' Iic 0
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  obtain ⟨u, ⟨hu, hu0⟩, humin⟩ := hZ.exists_isMinOn ⟨t, right_mem_Icc.2 hpt.le, ht⟩
    continuous_id.continuousOn
  have hpu : p < u := lt_of_le_of_ne hu.1 fun e => hp.not_ge (e ▸ hu0)
  have hpos : ∀ᶠ y in 𝓝[<] u, 0 < f y := by
    filter_upwards [Ioo_mem_nhdsLT hpu] with y hy
    by_contra hc
    exact hy.2.not_ge (humin ⟨⟨hy.1.le, hy.2.le.trans hu.2⟩, not_lt.1 hc⟩)
  have hu0' : f u = 0 :=
    le_antisymm hu0 (ge_of_tendsto (hc.continuousAt.continuousWithinAt (s := Iio u))
      (hpos.mono fun y hy => hy.le))
  obtain ⟨y, hy, hy'⟩ := (hpos.and (hleft hu0')).exists
  exact lt_asymm hy hy'

/-- The sphere drops a level: a field that raises the height at unit speed in a slab, keeps a
function cutting out the knot and raises `σ g` on the zeros of `g` off the knot. What the drop
moves from the side `σ g ≤ 0` it moves to `σ g < 0`. -/
theorem exists_levelDrop_of_field {K : Knot} {T : Set SphereThree} {r r' : ℝ}
    {v : (x : SphereThree) → TangentSpace (𝓡 3) x}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) SphereThree)))
    (hvz : ∀ x : SphereThree, x.1 3 ∈ Icc a b →
      mvfderiv (𝓡 3) (fun y : SphereThree => y.1 3) x (v x) = 1)
    {W : Set SphereThree} {q : SphereThree → ℝ} (hW : IsOpen W) (hKW : K.1.sphereImage ⊆ W)
    (hq : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ q W) (hq0 : ∀ x ∈ W, q x = 0 ↔ x ∈ K.1.sphereImage)
    (hqv : ∀ x ∈ W, x.1 3 ∈ Icc a b → mvfderiv (𝓡 3) q x (v x) = 0)
    {g : SphereThree → ℝ} (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g K.1.sphereImageᶜ)
    (hgv : ∀ x ∉ K.1.sphereImage, g x = 0 → x.1 3 ∈ Icc a b →
      0 < σ * mvfderiv (𝓡 3) g x (v x))
    (hσ : σ ≠ 0) (hT : T ⊆ g ⁻¹' {0} \ K.1.sphereImage) (har : a < r) (hrr : r ≤ r')
      (hrb : r' < b) :
    ∃ d : ThinPosition.LevelDrop K T r r', ∀ x ∉ K.1.sphereImage, σ * g x ≤ 0 →
      d.toDiffeomorph x = x ∨ σ * g (d.toDiffeomorph x) < 0 := by
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ)
    (isOpen_Ioo (a := a) (b := b)).isClosed_compl (isClosed_Icc (a := r) (b := r'))
    (disjoint_left.2 fun s hs hs' => hs ⟨har.trans_le hs'.1, hs'.2.trans_lt hrb⟩)
  set Z : SphereThree → ℝ := fun y => y.1 3
  have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Z := PropertyR.SurgerySphere.contMDiff_sphereHeight
  have hρab : ∀ {s}, ρ s ≠ 0 → s ∈ Icc a b := fun {s} hs =>
    Ioo_subset_Icc_self (by_contra fun h => hs (hρ0 h))
  -- the cut-off field and its flow
  let X : (x : SphereThree) → TangentSpace (𝓡 3) x := fun x => ρ (Z x) • v x
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) SphereThree)) :=
    (ρ.contMDiff.comp hZ).smul_section hv
  obtain ⟨Φ, -, hΦ0, hΦadd, hΦ⟩ := exists_diffeomorph_flow hX
  have hd : ∀ {f : SphereThree → ℝ} {x t}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (Φ t x) →
      HasDerivAt (fun t => f (Φ t x))
        (ρ (Z (Φ t x)) * mvfderiv (𝓡 3) f (Φ t x) (v (Φ t x))) t := fun {f x t} hf => by
    let A : ℝ →L[ℝ] ℝ := (mvfderiv (𝓡 3) f (Φ t x)).comp (mfderiv 𝓘(ℝ) (𝓡 3) (fun t => Φ t x) t)
    have h : HasFDerivAt (fun t => f (Φ t x)) A t :=
      (hf.hasMFDerivAt.comp t (hΦ x t).mdifferentiableAt.hasMFDerivAt).hasFDerivAt
    refine h.hasDerivAt.congr_deriv ?_
    show mvfderiv (𝓡 3) f (Φ t x) (mfderiv 𝓘(ℝ) (𝓡 3) (fun t => Φ t x) t (1 : ℝ)) = _
    rw [(hΦ x t).mfderiv]
    exact (congrArg _ (one_smul ℝ (X (Φ t x)))).trans ((map_smul _ _ _).trans (smul_eq_mul _ _))
  -- the height runs at a speed between zero and one, and at speed one between the levels
  have hdz : ∀ x t, HasDerivAt (fun t => Z (Φ t x)) (ρ (Z (Φ t x))) t := fun x t => by
    refine (hd (hZ.mdifferentiableAt (by simp))).congr_deriv ?_
    rcases eq_or_ne (ρ (Z (Φ t x))) 0 with h | h
    · rw [h, zero_mul]
    · rw [hvz _ (hρab h), mul_one]
  have hmono : ∀ x, Monotone fun t => Z (Φ t x) := fun x =>
    monotone_of_hasDerivAt_nonneg (hdz x) fun t => (hρI _).1
  have hlip : ∀ x {t}, t ≤ 0 → Z x + t ≤ Z (Φ t x) := fun x {t} ht => by
    have h : Antitone fun t => Z (Φ t x) - t :=
      antitone_of_hasDerivAt_nonpos (fun t => (hdz x t).sub (hasDerivAt_id t))
        fun t => sub_nonpos.2 (hρI _).2
    have := h ht
    simp only [hΦ0, sub_zero] at this
    linarith
  have hlevel : ∀ x, Z x = r' → Z (Φ (-(r' - r)) x) = r := fun x hx => by
    have hon : ∀ t ∈ Icc (-(r' - r)) 0, ρ (Z (Φ t x)) = 1 := fun t ht => hρ1
      ⟨le_trans (by linarith [ht.1]) (hlip x ht.2), by simpa [hΦ0, hx] using hmono x ht.2⟩
    have hc : ∀ t ∈ Icc (-(r' - r)) 0,
        HasDerivWithinAt (fun t => Z (Φ t x) - t) 0 (Icc (-(r' - r)) 0) t := fun t ht =>
      (((hdz x t).sub (hasDerivAt_id t)).congr_deriv (by rw [hon t ht, sub_self])).hasDerivWithinAt
    have h0 := constant_of_derivWithin_zero (fun t ht => (hc t ht).differentiableWithinAt)
      (fun t ht => (hc t (Ico_subset_Icc_self ht)).derivWithin
        (uniqueDiffOn_Icc (ht.1.trans_lt ht.2) t (Ico_subset_Icc_self ht)))
      0 (right_mem_Icc.2 (by linarith))
    simp only [hΦ0, hx] at h0
    linarith
  -- the knot is kept
  have hkeep : ∀ x ∈ K.1.sphereImage, ∀ t, Φ t x ∈ K.1.sphereImage := fun x hx => by
    have hcl : IsClosed {t | Φ t x ∈ K.1.sphereImage} :=
      (Link.isClosed_sphereImage K.1).preimage (hΦ x).continuous
    have hop : IsOpen {t | Φ t x ∈ K.1.sphereImage} := isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
        ((hW.preimage (hΦ x).continuous).mem_nhds (hKW ht))
      refine Metric.mem_nhds_iff.2 ⟨δ, hδ, fun s hs => (hq0 _ (hsub hs)).1 ?_⟩
      have h : ∀ u ∈ Metric.ball t δ, HasDerivWithinAt (fun u => q (Φ u x)) 0 (Metric.ball t δ) u :=
        fun u hu => ((hd ((hq.contMDiffAt (hW.mem_nhds (hsub hu))).mdifferentiableAt
          (by simp))).congr_deriv (by
            rcases eq_or_ne (ρ (Z (Φ u x))) 0 with h | h
            · rw [h, zero_mul]
            · rw [hqv _ (hsub hu) (hρab h), mul_zero])).hasDerivWithinAt
      have h' := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h
        (fun _ _ => le_of_eq norm_zero) (Metric.mem_ball_self hδ) hs
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, (hq0 _ (hsub (Metric.mem_ball_self hδ))).2 ht]
        at h'
      exact h'
    intro t
    exact ((IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, by simpa [hΦ0] using hx⟩).symm ▸ mem_univ t :)
  have hback : ∀ x t, Φ (-t) (Φ t x) = x := fun x t => by rw [← hΦadd, neg_add_cancel, hΦ0]
  have hside : ∀ x ∉ K.1.sphereImage, σ * g x ≤ 0 →
      Φ (-(r' - r)) x = x ∨ σ * g (Φ (-(r' - r)) x) < 0 := fun x hxK hxle => by
    by_cases hne : ρ (Z x) = 0
    · left
      exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ))
        (hX.of_le (by simp)) (hΦ x) (isMIntegralCurve_const (by simp [X, hne])) (hΦ0 x)) _
    rcases hrr.eq_or_lt with rfl | hlt
    · exact .inl (by rw [sub_self, neg_zero, hΦ0])
    -- a moving orbit crosses the zeros once, upwards
    right
    have hoff : ∀ t, Φ t x ∉ K.1.sphereImage := fun t h => hxK (hback x t ▸ hkeep _ h (-t))
    have hρpos : ∀ t, 0 < ρ (Z (Φ t x)) := fun t => lt_of_le_of_ne (hρI _).1 fun h => hne <| by
      have hk : IsMIntegralCurve (fun _ : ℝ => Φ t x) X := isMIntegralCurve_const (by simp [X, ← h])
      have he := congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ))
        (hX.of_le (by simp)) (hΦ (Φ t x)) hk (hΦ0 _)) (-t)
      rw [hback] at he
      rw [he, ← h]
    refine neg_of_deriv_pos_at_zeros (f := fun t => σ * g (Φ t x))
      (fun t => (hd ((hg.contMDiffAt ((Link.isClosed_sphereImage K.1).isOpen_compl.mem_nhds
        (hoff t))).mdifferentiableAt (by simp))).const_mul σ)
      (fun t ht => ?_) (show -(r' - r) < 0 by linarith) (by simpa [hΦ0] using hxle)
    rw [mul_left_comm]
    refine mul_pos (hρpos t) (hgv _ (hoff t) ?_ (hρab (hρpos t).ne'))
    exact (mul_eq_zero.1 ht).resolve_left hσ
  refine ⟨⟨Φ (-(r' - r)), fun x => ⟨fun h => ?_, fun h => hkeep x h _⟩, hlevel,
    fun x _ hx => by have := hlip x (t := -(r' - r)) (by linarith); linarith, fun x hxT => ?_⟩,
    hside⟩
  · simpa only [hback] using hkeep _ h (-(-(r' - r)))
  · refine (hside x (hT hxT).2 (le_of_eq (mul_eq_zero_of_right _ (hT hxT).1))).imp_right
      fun hneg hxT' => hneg.ne (mul_eq_zero_of_right _ (hT hxT').1)

end Canon.Sutured

end
