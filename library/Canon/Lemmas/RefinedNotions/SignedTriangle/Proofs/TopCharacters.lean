/-
Characters that tell the two triangles at the tops of the surgery triangle apart exist.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopValues
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple.Basic
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.TurnedCharacters
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.LoopTwists
import Canon.Lemmas.RefinedNotions.SignedTriangle.EdgeJumps
import Canon.Lemmas.RefinedNotions.SignedTriangle.TopCharacter
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DualCircles
import Canon.Lemmas.Surface.TypeCompact

/-!
# Characters for the tops of the surgery triangle exist

The dual class of the longitude has a map to the circle that turns once round the meridian, but not
round the tunnels.  On the windings that the first two upper families have in common it vanishes.
The character counts its turns along the edge on the first upper family.  The two triangles at the
tops pass the meridian once more than one another, so their signs differ.

## Main result

* `RefinedNotions.SignedNaturality.exists_isTopCharacter`: the characters.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
open Bruschlinsky Manifold3 FurtherProofs.FloerNaturality
open FloerTheory.AbsoluteGrading hiding cross
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : ε ≤ F.radius)

omit [RiemannSurface S] in
/-- The circles of the tunnels are disjoint from the meridian and the longitude. -/
theorem disjoint_tunnels (hε' : ε < 1) (i : Fin t) :
    Disjoint (range (F.meridianSystem i.castSucc)) (range (F.longitudeSystem ε (Fin.last t))) ∧
      Disjoint (range (F.middleSystem hε hε'.le i.castSucc))
        (range (F.longitudeSystem ε (Fin.last t))) ∧
      Disjoint (range (F.middleSystem hε hε'.le i.castSucc))
        (range (F.meridianSystem (Fin.last t))) := by
  have key {c : Fin t → Circle → S} {γ : Circle → S}
      (hc : ∀ i u, ∃ p : ℝ × ℝ, |p.2| < 1 ∧ c i u = F.band i p)
      (hγ : ∀ u, ∃ x ∈ cross F.radius, γ u = F.torus x) : Disjoint (range (c i)) (range γ) := by
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
      F.disjoint_snoc hc hγ (Fin.castSucc_lt_last i).ne
  have hl (u : Circle) : ∃ x ∈ cross F.radius, graphCircle F.longitudeChart 0 u = F.torus x :=
    ⟨(Complex.arg (u : ℂ) / (2 * π), 0), F.longitude_mem_cross _, rfl⟩
  have hd (i : Fin t) (u : Circle) : ∃ p : ℝ × ℝ, |p.2| < 1 ∧
      graphCircle (F.band i) (fun s => ε * Real.sin s) u = F.band i p :=
    ⟨(_, _), TriangleFrame.abs_middleGraph_lt hε hε' _, rfl⟩
  simp only [TriangleFrame.meridianSystem, TriangleFrame.middleSystem,
    TriangleFrame.longitudeSystem, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨key (c := fun i => graphCircle (F.band i) 0) (fun _ _ => ⟨(_, 0), by simp, rfl⟩) hl,
    key hd hl, key hd fun u => ⟨(0, Complex.arg (u : ℂ) / (2 * π)), F.meridian_mem_cross _, rfl⟩⟩

omit [RiemannSurface S] in
include hε hε' hr in
/-- The meridian meets the middle curve and the longitude once. -/
theorem exists_meridian_inter :
    (∃ p, range (F.meridianSystem (Fin.last t)) ∩
        range (F.middleSystem hε (by linarith) (Fin.last t)) = {p}) ∧
      ∃ p, range (F.longitudeSystem ε (Fin.last t)) ∩
        range (F.meridianSystem (Fin.last t)) = {p} := by
  have hm : range (F.meridianSystem (Fin.last t)) = range fun v => F.torus (0, v) := by
    simpa only [TriangleFrame.meridianSystem, Fin.snoc_last] using F.range_meridian
  have hl : range (F.longitudeSystem ε (Fin.last t)) = range fun u => F.torus (u, 0) := by
    simpa only [TriangleFrame.longitudeSystem, Fin.snoc_last] using F.range_longitude
  have key {p : S} (hp : p ∈ range (F.meridianSystem (Fin.last t))) (i : Fin t) (s : ℝ) :
      p ≠ F.band i (s, 0) := by
    obtain ⟨v, rfl⟩ := hm ▸ hp
    exact (F.band_ne_torus i (s, 0) (by simp) _ (F.meridian_mem_cross v)).symm
  refine ⟨⟨F.torus (0, 3 / 10 * ε), Subset.antisymm (fun p ⟨h₁, h₂⟩ => ?_) (singleton_subset_iff.2
    ⟨hm ▸ ⟨_, rfl⟩, (F.torus_mem_middle hε _).1⟩)⟩, F.torus (0, 0),
    Subset.antisymm (fun p ⟨h₂, h₁⟩ => ?_) (singleton_subset_iff.2 ⟨hl ▸ ⟨_, rfl⟩, hm ▸ ⟨_, rfl⟩⟩)⟩
  · have := F.mem_meridian_middle hε hε' hr ⟨mem_iUnion.2 ⟨_, h₁⟩, mem_iUnion.2 ⟨_, h₂⟩⟩
    exact this.resolve_left fun ⟨i, s, _, e⟩ => key h₁ i s e
  · have := F.mem_meridian_longitude ⟨mem_iUnion.2 ⟨_, h₁⟩, mem_iUnion.2 ⟨_, h₂⟩⟩ hε hε'
    exact this.resolve_left fun ⟨i, s, _, e⟩ => key h₁ i s e

include hε hε' hr in
/-- **A map round the meridian.**  Some map to the circle turns once round the meridian, not along
the cores of the tunnels, and not on the windings that the first two upper families have in
common. -/
theorem exists_meridian_map [CompactSpace S] :
    ∃ W : C(S, Circle),
      Odd (degree (circleMap (F.isSmoothEmbedding_meridianSystem (Fin.last t))) (cls W)) ∧
      (∀ i : Fin t,
        degree (circleMap (F.isSmoothEmbedding_meridianSystem i.castSucc)) (cls W) = 0) ∧
      ∀ l ∈ windingSpan (range (range ∘ F.meridianSystem)) ⊓
        windingSpan (range (range ∘ F.middleSystem hε (by linarith))), l (cls W) = 0 := by
  have hm := F.isSmoothEmbedding_meridianSystem
  have hd := F.isSmoothEmbedding_middleSystem hε (by linarith) hr
  have hl := F.isSmoothEmbedding_longitudeSystem hε hε'
  obtain ⟨h₁, h₂, -⟩ := F.crosses_upper hε hε' hr
  obtain ⟨⟨p, hp⟩, p', hp'⟩ := exists_meridian_inter F hε hε' hr
  obtain ⟨u, hu, -⟩ := exists_isDualClass (hl (Fin.last t))
  obtain ⟨W, rfl⟩ := cls_surjective u
  obtain ⟨v, hv, hv0⟩ := exists_isDualClass (hm (Fin.last t))
  have hdis := disjoint_tunnels F hε (by linarith)
  have h₂' (s s') (e : F.longitudeSystem ε (Fin.last t) s = F.meridianSystem (Fin.last t) s') :
      crossingSign (F.longitudeSystem ε (Fin.last t)) (F.meridianSystem (Fin.last t)) s s' ≠ 0 :=
    fun h0 => SmallTranslate.crossingSign_ne_zero (h₂ _ _ s' s e.symm)
      (by rw [Reflection.crossingSign_swap, h0, neg_zero])
  have e₁ := hu _ (hm (Fin.last t)) h₂'
  have e₂ := hv _ (hd (Fin.last t)) fun s s' e => SmallTranslate.crossingSign_ne_zero
    (h₁ _ _ s s' e)
  have o₁ := algebraicIntersection_mul_self_of_meet_once (hl (Fin.last t)).isEmbedding.injective
    (hm (Fin.last t)).isEmbedding.injective hp' h₂'
  have o₂ := algebraicIntersection_mul_self_of_meet_once (hm (Fin.last t)).isEmbedding.injective
    (hd (Fin.last t)).isEmbedding.injective hp fun s s' e => SmallTranslate.crossingSign_ne_zero
      (h₁ _ _ s s' e)
  refine ⟨W, ?_, fun i => degree_eq_zero_of_disjoint hu (hm _) (hdis i).1.symm, ?_⟩
  · rw [e₁]
    exact Int.Odd.of_mul_left (o₁ ▸ odd_one)
  rintro l ⟨hl₁, hl₂⟩
  obtain ⟨n, hn⟩ := (mem_windingSpan_iff_exists_sum hm).1 hl₁
  obtain ⟨q, rfl⟩ := (mem_windingSpan_iff_exists_sum hd).1 hl₂
  have hv' (k) : degree (circleMap (hm k)) v = 0 := by
    induction k using Fin.lastCases with
    | last => exact hv0
    | cast i =>
      exact degree_eq_zero_of_disjoint hv (hm _) (F.disjoint_meridianSystem
        (Fin.castSucc_lt_last i).ne')
  have hq : q (Fin.last t) = 0 := by
    have e := LinearMap.congr_fun hn v
    simp only [Fin.sum_univ_castSucc, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, hv', degree_eq_zero_of_disjoint hv (hd _) (hdis _).2.2.symm, smul_zero,
      Finset.sum_const_zero, zero_add] at e
    refine (smul_eq_zero.1 e.symm).resolve_right fun h0 => ?_
    rw [e₂] at h0
    rw [h0, mul_zero] at o₂
    exact zero_ne_one o₂
  simp only [Fin.sum_univ_castSucc, LinearMap.sum_apply, LinearMap.smul_apply, hq, zero_smul,
    degree_eq_zero_of_disjoint hu (hd _) (hdis _).2.1.symm, smul_zero, Finset.sum_const_zero,
    add_zero]

/-- **The jump across the meridian** between the second triangle and the basepoint. -/
theorem exists_meridian_jump (hr : ε ≤ F.radius) (hε8 : ε < 1 / 8) :
    ∃ θ : ℝ, (∀ j, F.meridianSystem (Fin.last t) (Circle.exp θ) ∉
        range (F.middleSystem hε (by linarith) j)) ∧
      (∀ j, F.meridianSystem (Fin.last t) (Circle.exp θ) ∉ range (F.longitudeSystem ε j)) ∧
      ∀ {x y v : SymmetricProductSpace S (t + 1)} {f : S → ℤ} {n : ℤ},
        HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε (by linarith))
          (F.longitudeSystem ε) x y v f → HasJump f (F.meridianSystem (Fin.last t)) θ n →
            n = f (F.squeezedTorus ε (7 / 10, 7 / 10)) - f F.base := by
  have hε1 : ε ≤ 1 := by linarith
  have hε2 : ε < 1 / 2 := by linarith
  have hpi := Real.pi_pos
  have hm := F.isCurveFamily_meridianSystem
  have hd := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε (by linarith) hr)
    (F.disjoint_middleSystem hε (by linarith) hr)
  have hl := Diag.isCurveFamily_of_isSmoothEmbedding (F.isSmoothEmbedding_longitudeSystem hε hε2)
    (F.disjoint_longitudeSystem hε hε2)
  -- the squeeze near the axis
  have hsq {r : ℝ} (h : |r| < 3 / 8) : squeeze (1 / 8) ε r = ε * r := by
    have := squeeze_eighth_of_abs_lt (ε := ε) (m := 0) (s := r) (by simpa using h)
    simpa using this
  have hcross {r s : ℝ} (h : |r| < 3 / 8) : squeezePair ε (r, s) ∈ cross F.radius := by
    refine mem_cross.2 (Or.inl ⟨0, ?_⟩)
    simp only [squeezePair, hsq h, Int.cast_zero, sub_zero, abs_mul, abs_of_pos hε]
    nlinarith
  have hint {m : ℤ} (h₁ : (-1 : ℝ) < m) (h₂ : (m : ℝ) < 1) : m = 0 := by
    have h₁' : (-1 : ℤ) < m := by exact_mod_cast h₁
    have h₂' : m < 1 := by exact_mod_cast h₂
    omega
  have hoff {r : ℝ} (h : |r| < 1 / 20) (h0 : r ≠ 0) :
      F.squeezedTorus ε (r, 7 / 20) ∉ F.upperSet hε hε1 := by
    rw [F.squeezedTorus_mem_upperSet_iff hε hε2 hr (hcross (h.trans (by norm_num)))]
    obtain ⟨h₁, h₂⟩ := abs_lt.1 h
    rintro ⟨m, e⟩
    simp only at e
    obtain rfl : m = 0 := hint (by rcases e with e | e | e <;> linarith)
      (by rcases e with e | e | e <;> linarith)
    rcases e with e | e | e <;> push_cast at e
    exacts [h0 e, by linarith, by linarith]
  have hline {r : ℝ} (h : |r| < 3 / 8) : F.meridianSystem (Fin.last t)
      (Circle.exp (r * (2 * π * ε))) = F.squeezedTorus ε (0, r) := by
    have := (F.line_exp hε hε1 r 0).1
    rwa [hsq h, Int.cast_zero, show ε * r * (2 * π) = r * (2 * π * ε) by ring] at this
  have h720 : |(7 / 20 : ℝ)| < 3 / 8 := by norm_num [abs_lt]
  have hc0 : squeezePair ε (0, 7 / 20) ∈ cross F.radius := hcross (by norm_num)
  have h2π : (2 * π * ε) ≠ 0 := by positivity
  have hmd (j) : F.meridianSystem (Fin.last t) (Circle.exp (7 / 20 * (2 * π * ε))) ∉
      range (F.middleSystem hε hε1 j) := fun hj => by
    rw [hline h720] at hj
    obtain ⟨m, e⟩ := (F.squeezedTorus_mem_middleSystem_iff hε hε1 hr hc0).1 (mem_iUnion.2 ⟨j, hj⟩)
    simp only at e
    obtain rfl := hint (m := m) (by linarith) (by linarith)
    norm_num at e
  have hml (j) : F.meridianSystem (Fin.last t) (Circle.exp (7 / 20 * (2 * π * ε))) ∉
      range (F.longitudeSystem ε j) := fun hj => by
    rw [hline h720] at hj
    obtain ⟨m, e⟩ := (F.squeezedTorus_mem_longitudeSystem_iff hε hε2 hc0).1 (mem_iUnion.2 ⟨j, hj⟩)
    simp only at e
    obtain rfl := hint (m := m) (by linarith) (by linarith)
    norm_num at e
  refine ⟨7 / 20 * (2 * π * ε), hmd, hml, fun {x y v f n} hf hn => ?_⟩
  have hcont (r : ℝ) (h : |r| < 3 / 8) : ContinuousAt (F.squeezedTorus ε) (r, 7 / 20) :=
    (F.squeezedTorus_pos hε hε1 (hcross h)).1.contMDiffAt.continuousAt
  have h0 : (7 / 20 * (2 * π * ε)) / (2 * π * ε) = 7 / 20 := mul_div_cancel_right₀ _ h2π
  have hclosed {c : Fin (t + 1) → Circle → S} (hc : IsCurveFamily c) (s : Set (Fin (t + 1))) :
      IsClosed (⋃ j ∈ s, range (c j)) :=
    (toFinite s).isClosed_biUnion fun j _ => (isCompact_range (hc.continuous j)).isClosed
  have hC {c : Fin (t + 1) → Circle → S} (hc : IsCurveFamily c) : IsClosed (circleSet c) := by
    simpa [circleSet] using hclosed hc univ
  have hpoint (r : ℝ) : ((0 : ℝ), 7 / 20 * (2 * π * ε) / (2 * π * ε)) + r • ((-1 : ℝ), (0 : ℝ)) =
      (-r, 7 / 20) := by
    rw [h0]
    simp
  have hpos := F.squeezedTorus_pos hε hε1
    (hcross (r := 0) (s := 7 / 20 * (2 * π * ε) / (2 * π * ε)) (by norm_num))
  have key := Plus.sub_eq_of_hasJump_coords_near (P := F.squeezedTorus ε)
    (C := circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε1) ∪
      circleSet (F.longitudeSystem ε)) (((hC hm).union (hC hd)).union (hC hl))
    (Plus.constant_of_isTriangleDomain hf) (hm.injective (Fin.last t)) (hm.contMDiff (Fin.last t))
    (hm.velocity_ne_zero (Fin.last t)) hn ?_ (γ := fun φ => (0, φ / (2 * π * ε)))
    (v := (0, 1 / (2 * π * ε))) ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).div_const _))
    ?_ (hpos.1.mdifferentiableAt (by simp)) hpos.2 (e := (-1, 0)) (by simp; positivity)
    (τ := 1 / 40) (by norm_num) ?_ ?_
  · obtain ⟨-, h₁, -⟩ := TriangleFrame.eq_of_isTriangleDomain_torus hr hε8 hf
      (p := (39 / 40, 7 / 20))
    obtain ⟨-, -, h₂, -⟩ := TriangleFrame.eq_of_isTriangleDomain_torus hr hε8 hf
      (p := (1 / 40, 7 / 20))
    have h₃ := F.squeezedTorus_periodic (ε := ε) (-(1 / 40), 7 / 20) 1 0
    simp only [hpoint, neg_neg] at key
    rw [← key, ← h₁ (by norm_num) (by norm_num) (by norm_num), ← h₂ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ← h₃]
    norm_num
  · have hK := ((hclosed hm {j | j ≠ Fin.last t}).union ((hC hd).union (hC hl))).isOpen_compl
    have hother : F.meridianSystem (Fin.last t) (Circle.exp (7 / 20 * (2 * π * ε))) ∉
        ⋃ j ∈ {j | j ≠ Fin.last t}, range (F.meridianSystem j) := fun h => by
      obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hm.disjoint hj) h (mem_range_self _)
    filter_upwards [hK.mem_nhds fun h => h.elim hother fun h => h.elim
      (fun h => (mem_iUnion.1 h).elim hmd) fun h => (mem_iUnion.1 h).elim hml] with y hy hy'
    by_contra hn'
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((hy'.resolve_right fun h => hy (.inr (.inr h))).resolve_right
      fun h => hy (.inr (.inl h)))
    exact hy (.inl (mem_biUnion (fun e : j = Fin.last t => hn' (e ▸ hj)) hj))
  · have hev : ∀ᶠ φ in 𝓝 (7 / 20 * (2 * π * ε)), |φ / (2 * π * ε)| < 3 / 8 :=
      (by fun_prop : Continuous fun φ : ℝ => |φ / (2 * π * ε)|).continuousAt.eventually_lt_const
        (by simpa only [h0] using h720)
    filter_upwards [hev] with φ hφ
    rw [← hline hφ, div_mul_cancel₀ _ h2π]
  · simp only [hpoint]
    intro r hr'
    have h := abs_le.2 ⟨by linarith [hr'.1], hr'.2⟩
    exact ((hcont (-r) (by rw [abs_neg]; linarith)).comp (f := fun r : ℝ => (-r, (7 / 20 : ℝ)))
      (by fun_prop)).continuousWithinAt
  · intro r hr' h
    rw [hpoint]
    exact hoff (by rw [abs_neg, abs_lt]; constructor <;> linarith [hr'.1, hr'.2]) (neg_ne_zero.2 h)

variable [Nonempty S] {F} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {hε : 0 < ε}

/-- **Characters for the tops exist.**  They are trivial where the first upper family does not
occur.  On the discs of the lower and the first upper family they are products of signs of the ends
when some map to the circle winds around the meridian, but around no lower circle and no tunnel. -/
theorem exists_isTopCharacter {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hε8 : ε < 1 / 8) (hS : _root_.Surface.IsOfType S (t + 1) 0 0) :
    ∃ χ : ClassCharacter S (t + 1), IsTopCharacter F hε hε' χ ∧
      (∀ {x x'} (φ : Cls F.lower (F.middleSystem hε hε') x x'), χ.disc φ = 1) ∧
      (∀ {x x'} (φ : Cls F.lower (F.longitudeSystem ε) x x'), χ.disc φ = 1) ∧
      (∀ (x : Gen F.lower (F.middleSystem hε hε'))
        (y : Gen (F.middleSystem hε hε') (F.longitudeSystem ε))
        (v : Gen F.lower (F.longitudeSystem ε))
        (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.middleSystem hε hε'))
          (torus (range ∘ F.longitudeSystem ε)) x.1 y.1 v.1),
        χ.triangle (x := x) (y := y) (v := v) ψ = 1) ∧
      ∀ V : C(S, Circle), (∀ l ∈ windingSpan (range (range ∘ F.lower)), l (cls V) = 0) →
        (∀ l ∈ windingSpan (range fun i => range (graphCircle (F.band i) 0)), l (cls V) = 0) →
        (∃ l ∈ windingSpan {range (graphCircle F.meridianChart 0)}, l (cls V) ≠ 0) →
        ∃ e : Gen F.lower F.meridianSystem → ℤˣ,
          ∀ {x x'} (φ : Cls F.lower F.meridianSystem x x'), χ.disc φ = e x * e x' := by
  have : CompactSpace S := hS.compactSpace
  have hr := h.le_radius
  have hm := F.isCurveFamily_meridianSystem
  have hd := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε (by linarith) hr)
    (F.disjoint_middleSystem hε (by linarith) hr)
  have hl := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_longitudeSystem hε h.lt_half) (F.disjoint_longitudeSystem hε h.lt_half)
  obtain ⟨W, hodd, hcore, hW⟩ := exists_meridian_map F hε h.lt_half hr
  obtain ⟨θ, hθd, hθl, hjump⟩ := exists_meridian_jump F hε hr hε8
  have hdA : F.middleSystem hε hε' ∉ ({F.meridianSystem} : Set (Fin (t + 1) → Circle → S)) :=
    fun e => hθd (Fin.last t) ⟨Circle.exp θ, by rw [mem_singleton_iff.1 e]⟩
  have hlA : F.longitudeSystem ε ∉ ({F.meridianSystem} : Set (Fin (t + 1) → Circle → S)) :=
    fun e => hθl (Fin.last t) ⟨Circle.exp θ, by rw [mem_singleton_iff.1 e]⟩
  have haA : F.lower ∉ ({F.meridianSystem} : Set (Fin (t + 1) → Circle → S)) := fun e => by
    refine F.lower_avoids (0, 0) (by simp [F.radius_pos.le]) (by simp [F.radius_pos.le]) ?_
    rw [mem_singleton_iff.1 e, F.circleSet_meridianSystem]
    exact Or.inr ⟨0, rfl⟩
  refine ⟨classTwist W {F.meridianSystem}, ⟨?_, ⟨1, fun φ => ?_⟩, ?_⟩,
    fun φ => disc_classTwist_eq_one (iff_of_false haA hdA) φ,
    fun φ => disc_classTwist_eq_one (iff_of_false haA hlA) φ,
    fun x y v ψ => triangle_classTwist_eq_one (iff_of_false haA hdA) (iff_of_false haA hlA) ψ, ?_⟩
  · exact exists_disc_classTwist_of_even hm hd (fun l hl => hW l hl ▸ Even.zero) rfl hdA
  · rw [disc_classTwist_eq_one (iff_of_false hdA hlA)]
    simp
  · intro x y v ψ ψ' h₀ h₀' _ _ h₂ h₂'
    obtain ⟨f, hf, hfm⟩ := Plus.exists_triangleDomain hm hd hl ψ
    obtain ⟨f', hf', hfm'⟩ := Plus.exists_triangleDomain hm hd hl ψ'
    obtain ⟨-, b₁, b₂, b₃⟩ := h.base_notMem
    have hB : F.squeezedTorus ε (7 / 10, 7 / 10) ∉ F.upperSet hε hε' := by
      rw [F.squeezedTorus_mem_upperSet_iff hε h.lt_half hr
        (TriangleFrame.squeezePair_mem_cross_of_sides hε hr (by norm_num))]
      exact TriangleFrame.notMem_curves_of_square (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have c₁ := fun e => hB (.inl (.inl e))
    have c₂ := fun e => hB (.inl (.inr e))
    have c₃ := fun e => hB (.inr e)
    have hoff : F.meridianSystem (Fin.last t) (Circle.exp θ) ∉
        circleSet (F.middleSystem hε hε') ∪ circleSet (F.longitudeSystem ε) := fun e =>
      e.elim (fun e => (mem_iUnion.1 e).elim hθd) fun e => (mem_iUnion.1 e).elim hθl
    obtain ⟨s, u, -, -, hj⟩ := hf.lower
    obtain ⟨s', u', -, -, hj'⟩ := hf'.lower
    have e := hjump hf (hj _ θ hoff)
    have e' := hjump hf' (hj' _ θ hoff)
    rw [← (hfm _ b₁ b₂ b₃ _).1 h₀, ← (hfm _ c₁ c₂ c₃ _).1 h₂] at e
    rw [← (hfm' _ b₁ b₂ b₃ _).1 h₀', ← (hfm' _ c₁ c₂ c₃ _).1 h₂'] at e'
    have key := triangle_classTwist_eq_of_hasJump (W := W) (A := {F.meridianSystem}) hm hd hl
      (fun w k₁ k₂ k₃ => (hfm' w (fun e => (mem_iUnion.1 e).elim k₁)
        (fun e => (mem_iUnion.1 e).elim k₂) (fun e => (mem_iUnion.1 e).elim k₃) _).2 rfl)
      (fun w k₁ k₂ k₃ => (hfm w (fun e => (mem_iUnion.1 e).elim k₁)
        (fun e => (mem_iUnion.1 e).elim k₂) (fun e => (mem_iUnion.1 e).elim k₃) _).2 rfl)
      hθd hθl (hj' _ θ hoff) (hj _ θ hoff) ?_ rfl hdA hlA (x := x) (y := y) (v := v)
    · rw [key, e, e', ← degree_cls, show ∀ z : ℤ, z * (1 - 0 - (0 - 0)) = z by simp,
        Int.negOnePow_odd _ hodd, neg_one_mul]
    · intro j hj
      rw [← degree_cls]
      induction j using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast i => exact hcore i
  · intro V hV₁ hV₂ hV₃
    have hms := F.isSmoothEmbedding_meridianSystem
    have hμ : degree (circleMap (hms (Fin.last t))) (cls V) ≠ 0 := fun h0 => by
      obtain ⟨l, hl, hlV⟩ := hV₃
      rw [show ({range (graphCircle F.meridianChart 0)} : Set (Set S)) =
        range (range ∘ fun _ : Fin 1 => F.meridianSystem (Fin.last t)) by
          simp [TriangleFrame.meridianSystem, Function.comp_def, range_const]] at hl
      obtain ⟨p, rfl⟩ := (mem_windingSpan_iff_exists_sum fun _ => hms (Fin.last t)).1 hl
      exact hlV (by simp [h0])
    have hcoreV (i : Fin t) : degree (circleMap (hms i.castSucc)) (cls V) = 0 :=
      hV₂ _ (degree_mem_windingSpan (hms i.castSucc).isEmbedding ⟨i, by
        simp [TriangleFrame.meridianSystem]⟩)
    have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
    have heven : ∀ l ∈ windingSpan (range (range ∘ F.meridianSystem)) ⊓
        windingSpan (range (range ∘ F.lower)), Even (l (cls W)) := by
      rintro l ⟨h₁, h₂⟩
      obtain ⟨p, rfl⟩ := (mem_windingSpan_iff_exists_sum hms).1 h₁
      have e := hV₁ _ h₂
      simp only [Fin.sum_univ_castSucc, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, hcoreV, smul_zero, Finset.sum_const_zero, zero_add] at e
      simp [Fin.sum_univ_castSucc, LinearMap.sum_apply, (smul_eq_zero.1 e).resolve_right hμ, hcore]
    obtain ⟨e, he⟩ := exists_disc_classTwist_of_even hm ha heven (mem_singleton _) haA
    refine ⟨fun x => e ⟨x.1, x.2.symm⟩, fun {x x'} φ => ?_⟩
    rw [← disc_classTwist_classEquiv φ, he, mul_comm]

end RefinedNotions.SignedNaturality
