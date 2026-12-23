/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Wall.NeedleBox
import Canon.Lemmas.Skein.Wall.ParamDiffeo
import Canon.Lemmas.Skein.Wall.TransverseParam

/-!
# A path of shears across the wall is a wall isotopy

A shear of `ℝ³` along the first coordinate, implanted through a wall chart, moves the points of
the thickened surface across the wall without changing their heights, and it carries a vertical
ribbon to a vertical ribbon as long as its profile does not depend on the height along the
transversals of the ribbon.  So a smooth path of such shears, applied to a boundary tangle in
vertical position at the wall one of whose bands is a vertical ribbon along the only strand which
the shears move, is an isotopy through tangles in vertical position, provided that at all times
the first coordinate of the sheared strand has only simple zeros and the heights of the new wall
points stay away from each other and from those of the wall points which do not move.

## Main results

* `Skein.KRel.IsWallChart.isWallIsotopic_xShear`: the statement for a parametrisation of a
  boundary tangle by bands.
* `Skein.KRel.isWallIsotopic_xShear_thinBand`: the same for the thin bands of a germ of a tangle,
  the strand being given in an affine parameter.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {n m : ℕ}

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A point of the bands of a parametrisation is a point of a transversal of a component. -/
theorem exists_of_mem_bandSystemSet {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    {x : S × ℝ} (hx : x ∈ bandSystemSet cl a) :
    ∃ k, ∃ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k ∧ p.2 ∈ Icc (-1 : ℝ) 1 ∧
      Sum.elim cl a k p = x := by
  rcases hx with ⟨i, s, t, ht, rfl⟩ | hx
  · exact ⟨Sum.inl i, (s, t), mem_univ _, abs_le.1 ht, rfl⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, rfl⟩ := hj
    exact ⟨Sum.inr j, p, hp.1, hp.2, rfl⟩

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A point of a transversal of a component is a point of the bands. -/
theorem sumElim_mem_bandSystemSet (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin n ⊕ Fin m) {p : ℝ × ℝ} (hp1 : p.1 ∈ coreDom (n := n) (m := m) k)
    (hp2 : p.2 ∈ Icc (-1 : ℝ) 1) : Sum.elim cl a k p ∈ bandSystemSet cl a := by
  rcases k with i | j
  · exact Or.inl ⟨i, p.1, p.2, abs_le.2 hp2, rfl⟩
  · exact Or.inr (mem_iUnion.2 ⟨j, p, ⟨hp1, hp2⟩, rfl⟩)

/-- **A path of shears of a vertical ribbon is a wall isotopy.**  Let `(cl, a)` be a
parametrisation of a boundary tangle in vertical position at the wall, whose band of the
component `k₀` is, along the window `[s₁, s₂]`, the vertical ribbon of half-width `w` over the
curve `s ↦ (X s, Y s, Z s)` of the wall chart `ψ`.  Let `Ξ v` be diffeomorphisms of the
thickened surface, depending smoothly on `v`, which in the chart are the shears along the first
coordinate with the profiles `g (v, ·)` and which fix the points outside the image of the
compact set `K` and the points over the boundary.  Suppose that

* `hiso`: the points of the bands in the image of `K` are points of the ribbon, at parameters
  of the open window;
* `hz`: on the ribbon the profiles do not depend on the height;
* `hzero`: at all times of `[0, 1]` the zeros of the first coordinate
  `s ↦ g (v, (X s, Y s, Z s))` of the sheared strand lie in the open window and are simple;
* `hsep`: two different zeros have heights which differ by more than `2 w`;
* `hother`: the points of the bands over the wall, off the window, over the component of the
  wall through the chart, have heights which differ by more than `w` from the height of the
  strand at a zero.

Then the images of the tangle under `Ξ 0` and `Ξ 1`, with the same states, are joined by a wall
isotopy. -/
theorem IsWallChart.isWallIsotopic_xShear [T2Space S] (hψ : IsWallChart o W e ψ)
    (hW : Disjoint W (I.boundary S))
    {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hp : IsTangleParam I (I.boundary S) cl a) (hv : IsWallVertical I W cl a)
    {k₀ : Fin n ⊕ Fin m} {s₁ s₂ w : ℝ} (hw : 0 < w) {X Y Z : ℝ → ℝ}
    (hrib : ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim cl a k₀ (s, t) = ψ !₂[X s, Y s, Z s + w * t])
    {g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K)
    (Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hΞs : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × S × ℝ => Ξ z.1 z.2))
    (hΞ : ∀ v q, Ξ v (ψ q) = ψ (xShear (fun q => g (v, q)) q))
    (hΞK : ∀ v x, x ∉ ψ '' K → Ξ v x = x) (hfix : ∀ v x, x.1 ∈ I.boundary S → Ξ v x = x)
    (hiso : ∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
      Sum.elim cl a k p ∈ ψ '' K → ∃ s ∈ Ioo s₁ s₂, SameParam k k₀ p.1 s)
    (hz : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc (-1 : ℝ) 1,
      g (v, !₂[X s, Y s, Z s + w * t]) = g (v, !₂[X s, Y s, Z s]))
    (hzero : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, g (v, !₂[X s, Y s, Z s]) = 0 →
      s ∈ Ioo s₁ s₂ ∧ deriv (fun s' => g (v, !₂[X s', Y s', Z s'])) s ≠ 0)
    (hsep : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, ∀ s' ∈ Icc s₁ s₂,
      g (v, !₂[X s, Y s, Z s]) = 0 → g (v, !₂[X s', Y s', Z s']) = 0 →
      |Z s - Z s'| ≤ 2 * w → s = s')
    (hother : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, g (v, !₂[X s, Y s, Z s]) = 0 →
      ∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
      (¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ p.1 s') → (Sum.elim cl a k p).1 ∈ W →
      connectedComponentIn W (Sum.elim cl a k p).1 = connectedComponentIn W (e.symm 0) →
      w < |(Sum.elim cl a k p).2 - Z s|)
    (σ : Fin m → Bool → ℤˣ) {T T' : StatedSurfaceTangle I S}
    (h0 : T.1 = (bandSystemSet (fun i q => Ξ 0 (cl i q)) (fun j q => Ξ 0 (a j q)),
      bandEnds (fun j q => Ξ 0 (a j q)) σ))
    (h1 : T'.1 = (bandSystemSet (fun i q => Ξ 1 (cl i q)) (fun j q => Ξ 1 (a j q)),
      bandEnds (fun j q => Ξ 1 (a j q)) σ)) :
    StatedTangle.IsWallIsotopic W T T' := by
  have hF := hψ.isFibreChart
  obtain ⟨hvc, hva, hdist⟩ := hv
  have hKc : IsClosed (ψ '' K) := (hK.image hF.contMDiff.continuous).isClosed
  -- the points over the wall, in the chart
  have hwall : ∀ q : EuclideanSpace ℝ (Fin 3), (ψ q).1 ∈ W ↔ q 0 = 0 := by
    intro q
    rw [hF.proj q, hψ.symm_mem_wall_iff]
    simp
  -- parameters which are the same point have the same transversal
  have hsame : ∀ {k : Fin n ⊕ Fin m} {s s' : ℝ}, SameParam k k₀ s s' →
      ∃ δ : ℝ, s + δ = s' ∧ ∀ σ' τ, Sum.elim cl a k (σ', τ) = Sum.elim cl a k₀ (σ' + δ, τ) := by
    rintro k s s' ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩
    · exact ⟨0, add_zero _, fun σ' τ => by rw [add_zero]⟩
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      exact ⟨z, rfl, fun σ' τ => (apply_add_int_of_periodic (hp.1.1.2.1 i) z σ' τ).symm⟩
  -- the sheared ribbon
  have hribΞ : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc (-1 : ℝ) 1,
      Ξ v (Sum.elim cl a k₀ (s, t)) = ψ !₂[g (v, !₂[X s, Y s, Z s]), Y s, Z s + w * t] := by
    intro v hv s hs t ht
    rw [hrib s hs t ht, hΞ, xShear, hz v hv s hs t ht]
    simp
  -- off the window the maps are the identity on the bands
  have hoff : ∀ v k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
      (¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ p.1 s') → Sum.elim cl a k p ∉ ψ '' K ∧
        Ξ v (Sum.elim cl a k p) = Sum.elim cl a k p := by
    intro v k p hp1 hp2 hn
    have hx : Sum.elim cl a k p ∉ ψ '' K := fun hx => by
      obtain ⟨s, hs, hs'⟩ := hiso k p hp1 hp2 hx
      exact hn ⟨s, Ioo_subset_Icc_self hs, hs'⟩
    exact ⟨hx, hΞK v _ hx⟩
  -- on the window a point of the sheared bands over the wall lies over a zero
  have hon : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 →
      ∀ s' ∈ Icc s₁ s₂, SameParam k k₀ p.1 s' → (Ξ v (Sum.elim cl a k p)).1 ∈ W →
      g (v, !₂[X s', Y s', Z s']) = 0 ∧
        Ξ v (Sum.elim cl a k p) = ψ !₂[0, Y s', Z s' + w * p.2] := by
    intro v hv k p hp2 s' hs' hsp hWp
    obtain ⟨δ, rfl, hδ⟩ := hsame hsp
    have h1 : Ξ v (Sum.elim cl a k p) =
        ψ !₂[g (v, !₂[X (p.1 + δ), Y (p.1 + δ), Z (p.1 + δ)]), Y (p.1 + δ),
          Z (p.1 + δ) + w * p.2] := by
      rw [show p = (p.1, p.2) from rfl, hδ]
      exact hribΞ v hv _ hs' _ hp2
    have h2 : g (v, !₂[X (p.1 + δ), Y (p.1 + δ), Z (p.1 + δ)]) = 0 := by
      rw [h1, hwall] at hWp
      simpa using hWp
    exact ⟨h2, by rw [h1, h2]⟩
  -- vertical crossings of the sheared bands
  have key : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k →
      p.2 ∈ Icc (-1 : ℝ) 1 →
      ((Sum.elim cl a k p).1 ∈ W → IsVerticalCrossing I W (Sum.elim cl a k) p) →
      ContinuousAt (fun σ' : ℝ => Sum.elim cl a k (σ', p.2)) p.1 →
      (Ξ v (Sum.elim cl a k p)).1 ∈ W →
      IsVerticalCrossing I W (fun q => Ξ v (Sum.elim cl a k q)) p := by
    intro v hv k p hp1 hp2 hbase hcont hWp
    by_cases hwin : ∃ s' ∈ Icc s₁ s₂, SameParam k k₀ p.1 s'
    · obtain ⟨s', hs', hsp⟩ := hwin
      obtain ⟨h0', -⟩ := hon v hv k p hp2 s' hs' hsp hWp
      obtain ⟨hs'o, hd⟩ := hzero v hv s' hs' h0'
      obtain ⟨δ, rfl, hδ⟩ := hsame hsp
      have hev : ∀ᶠ σ' in 𝓝 p.1, σ' + δ ∈ Ioo s₁ s₂ :=
        (continuous_id.add continuous_const).continuousAt.eventually (isOpen_Ioo.mem_nhds hs'o)
      refine hψ.isVerticalCrossing_ribbon (b := fun q => Ξ v (Sum.elim cl a k q)) hp2
        (Xf := fun σ' => g (v, !₂[X (σ' + δ), Y (σ' + δ), Z (σ' + δ)]))
        (Yf := fun σ' => Y (σ' + δ)) (Hf := fun σ' => Z (σ' + δ)) hw ?_ hd
        ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.comp_add_const p.1 δ)
      filter_upwards [hev] with σ' hσ' τ hτ
      rw [hδ]
      exact hribΞ v hv _ (Ioo_subset_Icc_self hσ') τ hτ
    · have hfixT : ∀ τ ∈ Icc (-1 : ℝ) 1,
          Ξ v (Sum.elim cl a k (p.1, τ)) = Sum.elim cl a k (p.1, τ) := fun τ hτ =>
        (hoff v k (p.1, τ) hp1 hτ hwin).2
      have hpp : Ξ v (Sum.elim cl a k p) = Sum.elim cl a k p := hfixT p.2 hp2
      rw [hpp] at hWp
      refine (hbase hWp).congr hp2 hfixT ?_
      have hx : Sum.elim cl a k (p.1, p.2) ∉ ψ '' K := (hoff v k p hp1 hp2 hwin).1
      filter_upwards [hcont.eventually (hKc.isOpen_compl.mem_nhds hx)] with σ' hσ'
      rw [hΞK v _ hσ']
  -- the smooth deformation
  have hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) (fun u i q => Ξ u (cl i q))
      (fun u j q => Ξ u (a j q)) := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · exact hΞs.comp (contDiff_fst.contMDiff.prodMk ((hp.1.1.1 i).comp contDiff_snd.contMDiff))
    · exact hΞs.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((hp.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  refine ⟨n, m, fun u i q => Ξ u (cl i q), fun u j q => Ξ u (a j q), σ, hsm,
    fun u hu => ⟨hp.comp_diffeomorph (Ξ u) (hfix u), fun i p hp2 hWp => ?_,
      fun j p hpr hWp => ?_, ?_⟩, h0, h1⟩
  · -- closed bands
    refine key u hu (Sum.inl i) p (mem_univ _) hp2 (hvc i p hp2) ?_ hWp
    exact ((hp.1.1.1 i).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  · -- bands with ends: a point over the wall is not an end
    have hint : p.1 ∈ Ioo (0 : ℝ) 1 := by
      by_contra hne
      have hend : p.1 ∈ ({0, 1} : Set ℝ) := by
        rcases hpr.1.1.eq_or_lt with h | h
        · exact Or.inl h.symm
        · rcases hpr.1.2.eq_or_lt with h' | h'
          · exact Or.inr h'
          · exact absurd ⟨h, h'⟩ hne
      have hb : (a j (p.1, p.2)).1 ∈ I.boundary S := (hp.2.1 j p.1 hend p.2 hpr.2).1
      have hWp' : (Ξ u (a j p)).1 ∈ W := hWp
      rw [hfix u _ hb] at hWp'
      exact Set.disjoint_left.1 hW hWp' hb
    refine key u hu (Sum.inr j) p hpr.1 hpr.2 (hva j p hpr) ?_ hWp
    have h1 : ContinuousWithinAt (a j) bandRect (p.1, p.2) := (hp.1.2.1 j).continuousOn _ hpr
    have h2 : Filter.Tendsto (fun σ' : ℝ => ((σ', p.2) : ℝ × ℝ)) (𝓝 p.1)
        (𝓝[bandRect] (p.1, p.2)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(continuous_id.prodMk continuous_const).continuousAt, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds hint] with σ' hσ'
      exact ⟨Ioo_subset_Icc_self hσ', hpr.2⟩
    exact h1.tendsto.comp h2
  · -- distinct heights
    have hset : bandSystemSet (fun i q => Ξ u (cl i q)) (fun j q => Ξ u (a j q)) =
        Ξ u '' bandSystemSet cl a := TangleStack.bandSystemSet_comp (Ξ u) cl a
    rw [hset]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxW hyW hcomp hheight
    obtain ⟨k, p, hp1, hp2, rfl⟩ := exists_of_mem_bandSystemSet hx
    obtain ⟨k', p', hp1', hp2', rfl⟩ := exists_of_mem_bandSystemSet hy
    have hcompψ : ∀ y' z' : ℝ, connectedComponentIn W (ψ !₂[0, y', z']).1 =
        connectedComponentIn W (e.symm 0) := by
      intro y' z'
      rw [hF.proj]
      exact hψ.connectedComponentIn_symm_eq (by simp)
    by_cases hwin : ∃ s' ∈ Icc s₁ s₂, SameParam k k₀ p.1 s'
    · obtain ⟨s', hs', hsp⟩ := hwin
      obtain ⟨hz0, hpt⟩ := hon u hu k p hp2 s' hs' hsp hxW
      by_cases hwin' : ∃ t' ∈ Icc s₁ s₂, SameParam k' k₀ p'.1 t'
      · obtain ⟨t', ht', hsp'⟩ := hwin'
        obtain ⟨hz0', hpt'⟩ := hon u hu k' p' hp2' t' ht' hsp' hyW
        rw [hpt, hpt', hψ.height, hψ.height] at hheight
        have hh : Z s' + w * p.2 = Z t' + w * p'.2 := by simpa using hheight
        have hle : |Z s' - Z t'| ≤ 2 * w := by
          have h3 : Z s' - Z t' = w * (p'.2 - p.2) := by linarith
          rw [h3, abs_mul, abs_of_pos hw]
          have h4 : |p'.2 - p.2| ≤ 2 := by
            rw [abs_le]
            constructor <;> linarith [hp2.1, hp2.2, hp2'.1, hp2'.2]
          nlinarith
        have hst : s' = t' := hsep u hu s' hs' t' ht' hz0 hz0' hle
        subst hst
        have hpp : p.2 = p'.2 := by
          have h3 : w * p.2 = w * p'.2 := by linarith
          exact mul_left_cancel₀ hw.ne' h3
        rw [hpt, hpt', hpp]
      · obtain ⟨-, hfix'⟩ := hoff u k' p' hp1' hp2' hwin'
        rw [hfix'] at hyW hcomp hheight
        rw [hpt] at hcomp hheight
        have hc : connectedComponentIn W (Sum.elim cl a k' p').1 =
            connectedComponentIn W (e.symm 0) := hcomp.symm.trans (hcompψ _ _)
        have hgt := hother u hu s' hs' hz0 k' p' hp1' hp2' hwin' hyW hc
        rw [← hheight, hψ.height] at hgt
        have h3 : (!₂[(0 : ℝ), Y s', Z s' + w * p.2] : EuclideanSpace ℝ (Fin 3)) 2 - Z s' =
            w * p.2 := by simp
        rw [h3, abs_mul, abs_of_pos hw] at hgt
        have h4 : |p.2| ≤ 1 := abs_le.2 hp2
        nlinarith
    · obtain ⟨-, hfixp⟩ := hoff u k p hp1 hp2 hwin
      rw [hfixp] at hxW hcomp hheight ⊢
      by_cases hwin' : ∃ t' ∈ Icc s₁ s₂, SameParam k' k₀ p'.1 t'
      · obtain ⟨t', ht', hsp'⟩ := hwin'
        obtain ⟨hz0', hpt'⟩ := hon u hu k' p' hp2' t' ht' hsp' hyW
        rw [hpt'] at hcomp hheight
        have hc : connectedComponentIn W (Sum.elim cl a k p).1 =
            connectedComponentIn W (e.symm 0) := hcomp.trans (hcompψ _ _)
        have hgt := hother u hu t' ht' hz0' k p hp1 hp2 hwin hxW hc
        rw [hheight, hψ.height] at hgt
        have h3 : (!₂[(0 : ℝ), Y t', Z t' + w * p'.2] : EuclideanSpace ℝ (Fin 3)) 2 - Z t' =
            w * p'.2 := by simp
        rw [h3, abs_mul, abs_of_pos hw] at hgt
        have h4 : |p'.2| ≤ 1 := abs_le.2 hp2'
        nlinarith
      · obtain ⟨-, hfixp'⟩ := hoff u k' p' hp1' hp2' hwin'
        rw [hfixp'] at hyW hcomp hheight ⊢
        exact hdist _ (sumElim_mem_bandSystemSet cl a k hp1 hp2) _
          (sumElim_mem_bandSystemSet cl a k' hp1' hp2') hxW hyW hcomp hheight

/-- **A path of shears across the wall, applied to a thin band, is a wall isotopy.**  Let the
thin bands of width `w` of `(c, a)` be a tangle in vertical position at the wall, and let the
band of the component `k₀` be, at the parameters `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, the vertical ribbon
over the curve `x ↦ (Xs x, Ys x, z₀ + Zs x)` of the wall chart.  Let `Ξ v` be the diffeomorphisms
of a family of shears along the first coordinate with support in `K`
(`Skein.KRel.IsWallChart.exists_diffeomorph_family_xShear`), such that

* `hiso`: the points of the thin bands in the image of `K` are points of the ribbon, at
  parameters of the open window;
* `hz`: on the ribbon the profiles do not depend on the height, so that vertical segments go to
  vertical segments;
* `hzero`: at all times of `[0, 1]` the zeros of the first coordinate
  `x ↦ g (v, (Xs x, Ys x, z₀ + Zs x))` of the sheared strand lie in the open window and are
  simple;
* `hsep`: two different zeros have heights which differ by more than `2 w`;
* `hother`: the points of the thin bands over the wall, off the window, over the component of
  the wall through the chart, have heights which differ by more than `w` from the height of the
  strand at a zero.

Then the images of the thin bands under `Ξ 0` and `Ξ 1`, with the same states, are joined by a
wall isotopy. -/
theorem isWallIsotopic_xShear_thinBand [T2Space S] (hW : IsWallCurve I W)
    (hψ : IsWallChart o W e ψ) {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    {w : ℝ} (hw : 0 < w)
    (hp : IsTangleParam I (I.boundary S) (thinBand w c) (thinBand w a))
    (hv : IsWallVertical I W (thinBand w c) (thinBand w a))
    {k₀ : Fin n ⊕ Fin m} {s₀ ℓ x₁ x₂ z₀ : ℝ} (hℓ : 0 < ℓ) {Xs Ys Zs : ℝ → ℝ}
    (hrib : ∀ x ∈ Icc x₁ x₂, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a k₀ (s₀ + ℓ * x, w * t) = ψ !₂[Xs x, Ys x, z₀ + Zs x + w * t])
    {g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hgK : IsXShearFamily g K)
    (Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hΞs : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × S × ℝ => Ξ z.1 z.2))
    (hΞ : ∀ v q, Ξ v (ψ q) = ψ (xShear (fun q => g (v, q)) q))
    (hΞK : ∀ v x, x ∉ ψ '' K → Ξ v x = x) (hfix : ∀ v x, x.1 ∈ I.boundary S → Ξ v x = x)
    (hiso : ∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
      Sum.elim (thinBand w c) (thinBand w a) k p ∈ ψ '' K →
      ∃ x ∈ Ioo x₁ x₂, SameParam k k₀ p.1 (s₀ + ℓ * x))
    (hz : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, ∀ t ∈ Icc (-1 : ℝ) 1,
      g (v, !₂[Xs x, Ys x, z₀ + Zs x + w * t]) = g (v, !₂[Xs x, Ys x, z₀ + Zs x]))
    (hzero : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂,
      g (v, !₂[Xs x, Ys x, z₀ + Zs x]) = 0 →
      x ∈ Ioo x₁ x₂ ∧ deriv (fun x' => g (v, !₂[Xs x', Ys x', z₀ + Zs x'])) x ≠ 0)
    (hsep : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, ∀ x' ∈ Icc x₁ x₂,
      g (v, !₂[Xs x, Ys x, z₀ + Zs x]) = 0 → g (v, !₂[Xs x', Ys x', z₀ + Zs x']) = 0 →
      |Zs x - Zs x'| ≤ 2 * w → x = x')
    (hother : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂,
      g (v, !₂[Xs x, Ys x, z₀ + Zs x]) = 0 →
      ∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
      (¬∃ x' ∈ Icc x₁ x₂, SameParam k k₀ p.1 (s₀ + ℓ * x')) →
      (Sum.elim (thinBand w c) (thinBand w a) k p).1 ∈ W →
      connectedComponentIn W (Sum.elim (thinBand w c) (thinBand w a) k p).1 =
        connectedComponentIn W (e.symm 0) →
      w < |(Sum.elim (thinBand w c) (thinBand w a) k p).2 - (z₀ + Zs x)|)
    (σ : Fin m → Bool → ℤˣ) {T T' : StatedSurfaceTangle I S}
    (h0 : T.1 = (bandSystemSet (fun i q => Ξ 0 (thinBand w c i q))
        (fun j q => Ξ 0 (thinBand w a j q)),
      bandEnds (fun j q => Ξ 0 (thinBand w a j q)) σ))
    (h1 : T'.1 = (bandSystemSet (fun i q => Ξ 1 (thinBand w c i q))
        (fun j q => Ξ 1 (thinBand w a j q)),
      bandEnds (fun j q => Ξ 1 (thinBand w a j q)) σ)) :
    StatedTangle.IsWallIsotopic W T T' := by
  -- the affine parameter of the window
  have hξ : ∀ s : ℝ, s₀ + ℓ * ((s - s₀) / ℓ) = s := fun s => by
    field_simp
    ring
  have hIcc : ∀ s ∈ Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂), (s - s₀) / ℓ ∈ Icc x₁ x₂ := by
    intro s hs
    rw [mem_Icc, le_div_iff₀ hℓ, div_le_iff₀ hℓ]
    constructor <;> nlinarith [hs.1, hs.2]
  have hIoo : ∀ x ∈ Ioo x₁ x₂, s₀ + ℓ * x ∈ Ioo (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hIcc' : ∀ x ∈ Icc x₁ x₂, s₀ + ℓ * x ∈ Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have helim : ∀ (k : Fin n ⊕ Fin m) (s t : ℝ),
      Sum.elim (thinBand w c) (thinBand w a) k (s, t) = Sum.elim c a k (s, w * t) := by
    intro k s t
    rcases k with i | j
    · exact thinBand_apply w c i s t
    · exact thinBand_apply w a j s t
  refine hψ.isWallIsotopic_xShear hW.disjoint_boundary hp hv (k₀ := k₀)
    (s₁ := s₀ + ℓ * x₁) (s₂ := s₀ + ℓ * x₂) hw (X := fun s => Xs ((s - s₀) / ℓ))
    (Y := fun s => Ys ((s - s₀) / ℓ)) (Z := fun s => z₀ + Zs ((s - s₀) / ℓ))
    (fun s hs t ht => ?_) hgK.isCompact Ξ hΞs hΞ hΞK hfix (fun k p hp1 hp2 hK => ?_)
    (fun v hv s hs t ht => hz v hv _ (hIcc s hs) t ht) (fun v hv s hs h => ?_)
    (fun v hv s hs s' hs' h h' hle => ?_)
    (fun v hv s hs h k p hp1 hp2 hn hpW hc => ?_) σ h0 h1
  · rw [helim]
    have h := hrib _ (hIcc s hs) t ht
    rwa [hξ] at h
  · obtain ⟨x, hx, hsame⟩ := hiso k p hp1 hp2 hK
    exact ⟨s₀ + ℓ * x, hIoo x hx, hsame⟩
  · obtain ⟨hxo, hd⟩ := hzero v hv _ (hIcc s hs) h
    refine ⟨?_, ?_⟩
    · have h2 := hIoo _ hxo
      rwa [hξ] at h2
    · have hξd : HasDerivAt (fun s' : ℝ => (s' - s₀) / ℓ) (1 / ℓ) s :=
        ((hasDerivAt_id s).sub_const s₀).div_const ℓ
      have hG : HasDerivAt (fun x' => g (v, !₂[Xs x', Ys x', z₀ + Zs x']))
          (deriv (fun x' => g (v, !₂[Xs x', Ys x', z₀ + Zs x'])) ((s - s₀) / ℓ))
          ((s - s₀) / ℓ) := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
      have hcomp := hG.comp s hξd
      have hderiv : deriv (fun s' : ℝ => g (v, !₂[Xs ((s' - s₀) / ℓ), Ys ((s' - s₀) / ℓ),
          z₀ + Zs ((s' - s₀) / ℓ)])) s =
          deriv (fun x' => g (v, !₂[Xs x', Ys x', z₀ + Zs x'])) ((s - s₀) / ℓ) * (1 / ℓ) :=
        hcomp.deriv
      rw [hderiv]
      exact mul_ne_zero hd (one_div_ne_zero hℓ.ne')
  · have hle' : |Zs ((s - s₀) / ℓ) - Zs ((s' - s₀) / ℓ)| ≤ 2 * w := by
      have h3 : z₀ + Zs ((s - s₀) / ℓ) - (z₀ + Zs ((s' - s₀) / ℓ)) =
          Zs ((s - s₀) / ℓ) - Zs ((s' - s₀) / ℓ) := by ring
      rwa [h3] at hle
    have h4 := hsep v hv _ (hIcc s hs) _ (hIcc s' hs') h h' hle'
    rw [← hξ s, ← hξ s', h4]
  · exact hother v hv _ (hIcc s hs) h k p hp1 hp2
      (fun ⟨x', hx', hs'⟩ => hn ⟨s₀ + ℓ * x', hIcc' x' hx', hs'⟩) hpW hc

end Skein.KRel
