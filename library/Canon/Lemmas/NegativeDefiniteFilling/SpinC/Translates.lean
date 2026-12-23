/-
Classes of triangles translated by triply periodic domains.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.FloerAnalysis.HS.EdgeMatching
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates.Basic

/-!
# Translates of classes of triangles

The domain of a class of triangles plus a triply periodic domain is constant on the regions and
jumps across the three families by the passages of its edges followed by whole turns.  The
additive invariants of paths of the punctured surface do not see such boundary paths, so on a
closed surface with two or more curves in each family they bound a triangle that misses a divisor.
Its domain has the same jumps, hence differs from the sum by a constant: periodic domains act on
the classes of triangles (Ozsváth and Szabó, Proposition 8.5).

## Main results

* `FloerAnalysis.Translates.sum_curvePath_eq_zero_of_families`: the boundary paths are invisible.
* `FloerAnalysis.Translates.exists_isWhitneyTriangle_of_sum_eq_zero`: the filling.
* `FloerAnalysis.exists_isTranslatedBy`, `FloerAnalysis.IsPointedTriple.exists_isTranslatedBy`:
  translates exist.
-/

open scoped Manifold Topology Real
open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

namespace Translates

omit [RiemannSurface S] [Nonempty S] in
/-- A jump of a periodic domain next to one circle, read at an angle. -/
theorem hasJump_of_hasCircleJump {P : S → ℤ} {others : Set S} {γ : Circle → S} {k : ℤ}
    (h : HasCircleJump P others γ k) {θ : ℝ} (hθ : γ (Circle.exp θ) ∉ others) :
    HasJump P γ θ k := by
  filter_upwards [h _ hθ] with ε hε
  simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hε

omit [Nonempty S] in
/-- On a closed surface a function that is constant on the regions of families meeting in finitely
many points and jumps by the passages of paths on them makes these paths invisible to the
additive invariants of paths of the surface without a point off the families. -/
theorem sum_curvePath_eq_zero_of_families [CompactSpace S] {N : ℕ}
    {C : Fin N → Fin d → Circle → S} (hC : ∀ l, IsCurveFamily (C l))
    (hfin : ∀ l m, l ≠ m → (circleSet (C l) ∩ circleSet (C m)).Finite) {o : S}
    (hne : ∀ l k z, C l k z ≠ o) {f : S → ℤ}
    (hf : ∀ p ∈ (⋃ l, circleSet (C l))ᶜ,
      ∀ w ∈ connectedComponentIn (⋃ l, circleSet (C l))ᶜ p, f w = f p)
    {s t : Fin N → Fin d → ℝ}
    (hjump : ∀ l k θ, (∀ m, m ≠ l → C l k (Circle.exp θ) ∉ circleSet (C m)) →
      HasJump f (C l k) θ (crossCount θ (s l k) (t l k)))
    {G : Type u} [AddCommGroup G] {Θ : ∀ ⦃p q : puncture o⦄, Path p q → G}
    (hΘ : IsPathInvariant Θ) :
    ∑ l, ∑ k, Θ (curvePath (avoid o (C l k) (hne l k))
      (((hC l).continuous k).subtype_mk _) (s l k) (t l k)) = 0 := by
  set g : Fin N × Fin d → Circle → puncture o := fun i => avoid o (C i.1 i.2) (hne i.1 i.2)
  have hcl : IsClosed (⋃ l, circleSet (C l)) := isClosed_iUnion_of_finite fun l =>
    isClosed_iUnion_of_finite fun k => (isCompact_range ((hC l).continuous k)).isClosed
  have ho : o ∈ (⋃ l, circleSet (C l))ᶜ := by
    simp only [circleSet, mem_compl_iff, mem_iUnion, not_exists]
    rintro l k ⟨z, hz⟩
    exact hne l k z hz
  have hoff : ∀ p : puncture o, p ∉ ⋃ i, range (g i) → (p : S) ∈ (⋃ l, circleSet (C l))ᶜ := by
    intro p hp h
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    obtain ⟨k, z, hz⟩ := mem_iUnion.1 hl
    exact hp (mem_iUnion.2 ⟨(l, k), z, Subtype.ext hz⟩)
  have hinter : ∀ i j, i ≠ j → (range (g i) ∩ range (g j)).Finite := by
    rintro ⟨l, k⟩ ⟨m, j⟩ hij
    have hS : (range (C l k) ∩ range (C m j)).Finite := by
      by_cases h : l = m
      · subst h
        have h' : range (C l k) ∩ range (C l j) = ∅ :=
          ((hC l).disjoint fun h => hij (by rw [h])).inter_eq
        rw [h']
        exact finite_empty
      · exact (hfin l m h).subset (inter_subset_inter (subset_iUnion (fun k => range (C l k)) k)
          (subset_iUnion (fun k => range (C m k)) j))
    refine (hS.preimage Subtype.val_injective.injOn).subset ?_
    rintro _ ⟨⟨z, rfl⟩, w, hw⟩
    exact ⟨⟨z, rfl⟩, w, congrArg Subtype.val hw⟩
  have hga : IsArrangement g :=
    ⟨fun i z w h => (hC i.1).injective i.2 (congrArg Subtype.val h),
      fun i => contMDiff_avoid _ ((hC i.1).contMDiff i.2),
      fun i z => (hC i.1).velocity_ne_zero i.2 z, hinter⟩
  obtain ⟨U, hUf, hU, hoU⟩ := eventually_nhds_iff.1 (HS.eventually_eq_of_components hcl hf ho)
  have h := hga.sum_curvePath_eq_zero hΘ (f := fun p : puncture o => f p - f o) (fun p hp => ?_)
    (isCompact_closure_puncture hU hoU fun p hp hpU => hp.2 (sub_eq_zero.2 (hUf p hpU)))
    (s := fun i => s i.1 i.2) (t := fun i => t i.1 i.2) fun i θ hθ _ _ => ?_
  · rw [Fintype.sum_prod_type] at h
    exact h
  · filter_upwards [continuous_subtype_val.continuousAt.eventually
      (HS.eventually_eq_of_components hcl hf (hoff p hp))] with z hz
    rw [hz]
  · have h := (hjump i.1 i.2 θ fun m hm hmem => by
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 hmem
      exact hθ (m, j) (fun e => hm (congrArg Prod.fst e)) ⟨z, Subtype.ext hz⟩).sub
        (hasJump_const (c := C i.1 i.2) (θ := θ) (f o))
    rw [sub_zero] at h
    exact (hasJump_avoid_iff _ _ θ _).2 h

variable {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}

omit [Nonempty S] in
/-- Boundary paths on three families from `x` to `v`, on to `y` and back to `x`, invisible to the
additive invariants of paths of the punctured surface, bound a triangle, whose edges run through
them at constant speed. -/
theorem exists_isWhitneyTriangle_of_sum_eq_zero [ConnectedSpace S] (hd : 2 ≤ d) {o : S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hao : ∀ k z, a k z ≠ o) (hbo : ∀ k z, b k z ≠ o) (hco : ∀ k z, c k z ≠ o)
    {s t s₂ t₂ s₃ t₃ : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = v)
    (hs₂ : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s₂ k))) = y)
    (ht₂ : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t₂ k))) = x)
    (hs₃ : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s₃ k))) = v)
    (ht₃ : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t₃ k))) = y)
    (h : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ ⦃p q : puncture o⦄, Path p q → G),
      IsPathInvariant Θ →
      (∑ k, Θ (curvePath (avoid o (a k) (hao k)) ((ha.continuous k).subtype_mk _) (s k) (t k))) +
        (∑ k, Θ (curvePath (avoid o (b k) (hbo k)) ((hb.continuous k).subtype_mk _) (s₂ k) (t₂ k)))
        + ∑ k, Θ (curvePath (avoid o (c k) (hco k)) ((hc.continuous k).subtype_mk _) (s₃ k) (t₃ k))
          = 0) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u ∧
      IsBoundaryLift a u (-(π / 2)) (π / 2) (fun k τ => s k + (τ / π + 1 / 2) * (t k - s k)) ∧
      IsBoundaryLift c u (π / 2) π (fun k τ => s₃ k + (2 * τ / π - 1) * (t₃ k - s₃ k)) ∧
      IsBoundaryLift b u π (3 * π / 2) (fun k τ => s₂ k + (2 * τ / π - 2) * (t₂ k - s₂ k)) := by
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (ht₃.trans hs₂.symm)
  replace hσ : ∀ k, b k (Circle.exp (s₂ k)) = c (σ k) (Circle.exp (t₃ (σ k))) := congrFun hσ
  have hmk : ∀ p p' : Fin d → puncture o, SymmetricProductSpace.mk (fun k => (p k : S)) =
      SymmetricProductSpace.mk (fun k => (p' k : S)) →
      SymmetricProductSpace.mk p = SymmetricProductSpace.mk p' := fun p p' e => by
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨τ, funext fun k => Subtype.ext (congrFun hτ k)⟩
  have hperm : ∀ p : Fin d → S,
      SymmetricProductSpace.mk (fun k => p (σ k)) = SymmetricProductSpace.mk p := fun p =>
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩).symm
  set P := fun k => curvePath (avoid o (a k) (hao k)) ((ha.continuous k).subtype_mk _) (s k) (t k)
  set Q := fun k => (curvePath (avoid o (b k) (hbo k)) ((hb.continuous k).subtype_mk _) (t₂ k)
    (s₂ k)).trans ((curvePath (avoid o (c (σ k)) (hco (σ k)))
      ((hc.continuous (σ k)).subtype_mk _) (t₃ (σ k)) (s₃ (σ k))).cast
        (Subtype.ext (hσ k)) rfl) with hQdef
  have hQb : ∀ (r : unitInterval) k, (r : ℝ) ≤ 1 / 2 →
      (Q k r : S) = b k (Circle.exp ((1 - 2 * (r : ℝ)) * t₂ k + 2 * r * s₂ k)) := fun r k hr => by
    simp only [hQdef, Path.trans_apply, dif_pos hr]
    rfl
  have hQc : ∀ (r : unitInterval) k, 1 / 2 ≤ (r : ℝ) → (Q k r : S) = c (σ k)
      (Circle.exp ((2 - 2 * (r : ℝ)) * t₃ (σ k) + (2 * r - 1) * s₃ (σ k))) := fun r k hr => by
    rcases hr.eq_or_lt with hr | hr
    · rw [hQb r k hr.symm.le, ← hr]
      norm_num
      exact hσ k
    · simp only [hQdef, Path.trans_apply, dif_neg (not_le.2 hr)]
      show c (σ k) (Circle.exp ((1 - (2 * (r : ℝ) - 1)) * t₃ (σ k) + (2 * r - 1) * s₃ (σ k))) = _
      ring_nf
  obtain ⟨u, hu, -, hbd⟩ := exists_isWhitneyDisk_avoiding hd o
    (a := range ∘ a) (b := fun k => range (b k) ∪ range (c (σ k))) P Q
    (hmk _ _ (hs.trans ht₂.symm))
    (hmk _ _ (ht.trans ((hperm fun j => c j (Circle.exp (s₃ j))).trans hs₃).symm))
    hs ht (fun _ k => ⟨_, rfl⟩)
    (fun r k => (le_total (r : ℝ) (1 / 2)).elim (fun h => Or.inl ⟨_, (hQb r k h).symm⟩)
      fun h => Or.inr ⟨_, (hQc r k h).symm⟩)
    fun G _ Θ hadd hinv => by
      have hΘ : IsPathInvariant fun ⦃p q⦄ γ => Θ p q γ :=
        ⟨fun γ δ => hadd _ _ _ γ δ, fun hγ => hinv _ _ _ _ hγ⟩
      have h' := h G _ hΘ
      have hrev : ∀ {g : Circle → puncture o} (hg : Continuous g) (p q : ℝ),
          Θ _ _ (curvePath g hg q p) = -Θ _ _ (curvePath g hg p q) := fun hg p q => by
        rw [curvePath_eq_primitive hg hΘ, curvePath_eq_primitive hg hΘ, neg_sub]
      have hQ : ∀ k, Θ _ _ (Q k) =
          -Θ _ _ (curvePath (avoid o (b k) (hbo k)) ((hb.continuous k).subtype_mk _) (s₂ k) (t₂ k))
            + -Θ _ _ (curvePath (avoid o (c (σ k)) (hco (σ k)))
              ((hc.continuous (σ k)).subtype_mk _) (s₃ (σ k)) (t₃ (σ k))) := fun k => by
        rw [hQdef]
        refine (hadd _ _ _ _ _).trans (congrArg₂ (· + ·) (hrev _ _ _) ?_)
        set γ := curvePath (avoid o (c (σ k)) (hco (σ k))) ((hc.continuous (σ k)).subtype_mk _)
          (t₃ (σ k)) (s₃ (σ k)) with hγ
        exact (IsPathInvariant.congr (fun ⦃p q⦄ γ => Θ p q γ)
          (γ.cast (Subtype.ext (hσ k)) rfl :
            Path (avoid o (b k) (hbo k) (Circle.exp (s₂ k))) _) γ fun _ => rfl).trans (hrev _ _ _)
      rw [Finset.sum_congr rfl fun k _ => hQ k, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_neg_distrib, Equiv.sum_comp σ (fun j => Θ _ _ (curvePath (avoid o (c j) (hco j))
          ((hc.continuous j).subtype_mk _) (s₃ j) (t₃ j))), ← neg_add, ← sub_eq_zero,
        sub_neg_eq_add, ← add_assoc]
      exact h'
  have hπ := Real.pi_pos
  have hla : IsBoundaryLift a u (-(π / 2)) (π / 2)
      (fun k τ => s k + (τ / π + 1 / 2) * (t k - s k)) := by
    refine ⟨fun k => by fun_prop, fun τ hτ => ?_⟩
    have h1 : τ / π + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, div_add_div _ _ hπ.ne' two_ne_zero, le_div_iff₀ (by positivity),
        div_le_one (by positivity)]
      constructor <;> nlinarith [hτ.1, hτ.2]
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 1) : ℂ) := by
      rw [coe_strip_right]
      congr 3
      field_simp
      ring
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).1]
    refine congrArg _ (funext fun k => congrArg (a k) (congrArg Circle.exp ?_))
    ring
  have hleft : ∀ τ ∈ Icc (π / 2) (3 * π / 2), ∀ (h1 : 3 / 2 - τ / π ∈ Icc (0 : ℝ) 1),
      diskExtension u (Complex.exp (τ * Complex.I)) =
        SymmetricProductSpace.mk fun k => (Q k ⟨3 / 2 - τ / π, h1⟩ : S) := fun τ _ h1 => by
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 0) : ℂ) := by
      rw [coe_strip_left]
      congr 3
      field_simp
      ring
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).2]
  have hmem : ∀ τ ∈ Icc (π / 2) (3 * π / 2), 3 / 2 - τ / π ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    rw [mem_Icc, sub_nonneg, div_le_iff₀ hπ, sub_le_iff_le_add, ← sub_le_iff_le_add',
      le_div_iff₀ hπ]
    constructor <;> linarith [hτ.1, hτ.2]
  have hlc : IsBoundaryLift c u (π / 2) π
      (fun k τ => s₃ k + (2 * τ / π - 1) * (t₃ k - s₃ k)) := by
    refine ⟨fun k => by fun_prop, fun τ hτ => ?_⟩
    have hτ' : τ ∈ Icc (π / 2) (3 * π / 2) := ⟨hτ.1, by linarith [hτ.2]⟩
    have hhalf : 1 / 2 ≤ 3 / 2 - τ / π := by
      linarith [(div_le_one hπ).2 hτ.2]
    rw [hleft τ hτ' (hmem τ hτ'), ← hperm fun j => c j (Circle.exp _)]
    refine congrArg _ (funext fun k => ?_)
    rw [hQc _ k hhalf]
    congr 2
    ring
  have hlb : IsBoundaryLift b u π (3 * π / 2)
      (fun k τ => s₂ k + (2 * τ / π - 2) * (t₂ k - s₂ k)) := by
    refine ⟨fun k => by fun_prop, fun τ hτ => ?_⟩
    have hτ' : τ ∈ Icc (π / 2) (3 * π / 2) := ⟨by linarith [hτ.1], hτ.2⟩
    have hhalf : 3 / 2 - τ / π ≤ 1 / 2 := by
      linarith [(one_le_div hπ).2 hτ.1]
    rw [hleft τ hτ' (hmem τ hτ')]
    refine congrArg _ (funext fun k => ?_)
    rw [hQb _ k hhalf]
    congr 2
    ring
  refine ⟨u, ?_, hla, hlc, hlb⟩
  -- a point of the circle at an angle, and the torus of an edge there
  have hval : ∀ {g : Fin d → Circle → S} {t₀ t₁ : ℝ} {w : Fin d → ℝ → ℝ},
      IsBoundaryLift g u t₀ t₁ w → ∀ (z : closedBall (0 : ℂ) 1) (τ : ℝ), τ ∈ Icc t₀ t₁ →
        Complex.exp (τ * Complex.I) = z → u z ∈ torus (range ∘ g) := by
    intro g t₀ t₁ w hw z τ hτ hz
    refine ⟨_, fun k => mem_range_self _, (hw.2 τ hτ).trans ?_⟩
    rw [hz, diskExtension, dif_pos z.2]
  have hre : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Complex.exp (Real.arcsin z.im * Complex.I) = z := by
    intro z hz hr
    have h2 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin,
        show 1 - z.im ^ 2 = z.re ^ 2 by linarith [sq z.im, sq z.re], Real.sqrt_sq hr]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin] <;> nlinarith
  have hre' : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 →
      Complex.exp ((π - Real.arcsin z.im : ℝ) * Complex.I) = z := by
    intro z hz hr
    have h := congrArg (fun w : ℂ => -starRingEnd ℂ w)
      (hre (-starRingEnd ℂ z) (by simpa using hz) (by simpa using hr))
    simp only [Complex.neg_im, Complex.conj_im, neg_neg, map_neg, Complex.conj_conj] at h
    refine Eq.trans ?_ h
    rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      Complex.exp_pi_mul_I, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
    ring
  have hasin := fun z : closedBall (0 : ℂ) 1 => Real.arcsin_mem_Icc (z : ℂ).im
  refine ⟨hu.1, fun z hz => ?_, hu.2.1, fun z hn hr => ?_, fun z hn hr hi => ?_,
    fun z hn hr hi => ?_⟩
  · have hτ : Complex.exp (π * Complex.I) = z := by rw [Complex.exp_pi_mul_I, hz]
    have e := hlb.2 π (left_mem_Icc.2 (by linarith))
    rw [hτ, diskExtension, dif_pos z.2, Subtype.coe_eta] at e
    rw [← e]
    simpa [show 2 * π / π - 2 = 0 by field_simp; ring] using hs₂
  · exact hval hla z _ (hasin z) (hre _ hn hr)
  · exact hval hlb z _ ⟨by linarith [Real.arcsin_nonpos.2 hi], by linarith [(hasin z).1]⟩
      (hre' _ hn hr)
  · exact hval hlc z _ ⟨by linarith [(hasin z).2], by linarith [Real.arcsin_nonneg.2 hi]⟩
      (hre' _ hn hr)

end Translates

open Translates

/-- **Translates exist**: on a closed connected surface with two or more curves in each family
every triply periodic domain moves every class of triangles to some class. -/
theorem exists_isTranslatedBy [ConnectedSpace S] [CompactSpace S] (hd : 2 ≤ d)
    {a b c : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {x y v : SymmetricProductSpace S d} {z : S}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) : ∃ ψ', IsTranslatedBy ψ ψ' P := by
  obtain ⟨ja, jb, jc, hPc, -, hPa, hPb, hPd⟩ := hP
  induction ψ using Quot.ind with
  | mk u =>
  obtain ⟨u, hu⟩ := u
  obtain ⟨f, hf, hfc, ⟨sa, ta, hsa, hta, hja⟩, ⟨sb, tb, hsb, htb, hjb⟩,
    ⟨sc, tc, hsc, htc, hjc⟩⟩ := HS.exists_isTriangleDomain ha hb hc hu
  -- the three families as one
  set C : Fin 3 → Fin d → Circle → S := ![a, b, c] with hCdef
  have hC : ∀ l, IsCurveFamily (C l) := fun l => by fin_cases l <;> assumption
  have hUeq : (⋃ l, circleSet (C l)) = circleSet a ∪ circleSet b ∪ circleSet c := by
    ext p
    simp only [hCdef, mem_iUnion, mem_union, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    simp [or_assoc]
  have hfin : ∀ l m, l ≠ m → (circleSet (C l) ∩ circleSet (C m)).Finite := by
    have e : ∀ {g g' : Fin d → Circle → S}, IsCurveFamily g → IsCurveFamily g' → Crosses g g' →
        (circleSet g ∩ circleSet g').Finite ∧ (circleSet g' ∩ circleSet g).Finite :=
      fun hg hg' h => ⟨finite_curves_inter hg hg' h, inter_comm _ _ ▸ finite_curves_inter hg hg' h⟩
    intro l m h
    fin_cases l <;> fin_cases m <;>
      first
        | exact absurd rfl h
        | exact (e ha hb hab).1
        | exact (e ha hb hab).2
        | exact (e hb hc hbc).1
        | exact (e hb hc hbc).2
        | exact (e ha hc hac).1
        | exact (e ha hc hac).2
  have hUset : (⋃ l, circleSet (C l))ᶜ = (univ \ (circleSet a ∪ circleSet b)) \ circleSet c := by
    rw [hUeq, sdiff_sdiff, ← compl_eq_univ_sdiff]
  have hg : ∀ p ∈ (⋃ l, circleSet (C l))ᶜ, ∀ w ∈ connectedComponentIn (⋃ l, circleSet (C l))ᶜ p,
      (f + P) w = (f + P) p := fun p hp w hw => by
    show f w + P w = f p + P p
    rw [hfc p (hUset ▸ hp) w (hUset ▸ hw)]
    rw [hUeq] at hp hw
    rw [hPc p hp w hw]
  -- the jumps of the sum
  have key : ∀ {g : Fin d → Circle → S} {s t : Fin d → ℝ} {j : Fin d → ℤ} {others : Set S},
      IsCurveFamily g →
      (∀ k θ, g k (Circle.exp θ) ∉ others → HasJump f (g k) θ (crossCount θ (s k) (t k))) →
      (∀ k, HasCircleJump P (otherCircles g others k) (g k) (j k)) →
      ∀ k θ, g k (Circle.exp θ) ∉ others →
        HasJump (f + P) (g k) θ (crossCount θ (s k) (t k + j k * (2 * π))) := by
    intro g s t j others hgf h₁ h₂ k θ hθ
    have hot : g k (Circle.exp θ) ∉ otherCircles g others k := by
      rintro (h | h)
      · exact hθ h
      · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
        exact Set.disjoint_left.1 (hgf.disjoint hi) h (mem_range_self _)
    have := (h₁ k θ hθ).add (hasJump_of_hasCircleJump (h₂ k) hot)
    rw [← crossCount_add θ (s k) (t k) (t k + j k * (2 * π)),
      DomainDetermines.crossCount_add_int_mul]
    exact this
  set s' : Fin 3 → Fin d → ℝ := ![sa, sb, sc] with hs'def
  set t' : Fin 3 → Fin d → ℝ := ![fun k => ta k + ja k * (2 * π), fun k => tb k + jb k * (2 * π),
    fun k => tc k + jc k * (2 * π)] with ht'def
  have hjump : ∀ l k θ, (∀ m, m ≠ l → C l k (Circle.exp θ) ∉ circleSet (C m)) →
      HasJump (f + P) (C l k) θ (crossCount θ (s' l k) (t' l k)) := by
    intro l k θ h
    fin_cases l
    · exact key ha hja hPa k θ fun h' =>
        h'.elim (h 1 (by decide)) (h 2 (by decide))
    · exact key hb hjb hPb k θ fun h' =>
        h'.elim (h 0 (by decide)) (h 2 (by decide))
    · exact key hc hjc hPd k θ fun h' =>
        h'.elim (h 0 (by decide)) (h 1 (by decide))
  have hcl : ∀ l, IsClosed (circleSet (C l)) := fun l =>
    isClosed_iUnion_of_finite fun k => (isCompact_range ((hC l).continuous k)).isClosed
  obtain ⟨o, ho⟩ : ∃ o : S, o ∉ ⋃ l, circleSet (C l) := by
    have k₀ : Fin d := ⟨0, by omega⟩
    obtain ⟨θ, hθa, hθc⟩ := HS.exists_angle_notMem_two ha hb hc (Duality.crosses_symm hab) hbc k₀
    refine closure_nonempty_iff.1 ⟨_, (HS.exists_eventually_eq_of_hasJump_zero (g := fun _ => 0)
      (C' := circleSet a ∪ circleSet c) (isClosed_iUnion_of_finite hcl) (fun _ _ _ _ => rfl) hb
      ((hcl 0).union (hcl 2)) (subset_iUnion (fun l => circleSet (C l)) 1) ?_ (k := k₀) (θ := θ)
      (fun h => ?_) (hasJump_const 0)).1⟩
    · rw [hUeq]
      intro p hp
      rcases hp with (h | h) | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    · rcases h with h | h <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exacts [hθa j hj, hθc j hj]
  have hne : ∀ l k z, C l k z ≠ o := fun l k z e =>
    ho (mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨k, z, e⟩⟩)
  have hexp : ∀ (r : ℝ) (j : ℤ), Circle.exp (r + j * (2 * π)) = Circle.exp r := fun r j => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  obtain ⟨u', hu', hla, hlc, hlb⟩ := exists_isWhitneyTriangle_of_sum_eq_zero hd ha hb hc
    (hne 0) (hne 1) (hne 2) (s := sa) (t := t' 0) (s₂ := sb) (t₂ := t' 1) (s₃ := sc) (t₃ := t' 2)
    hsa (by simpa [ht'def, hexp] using hta) hsb (by simpa [ht'def, hexp] using htb)
    hsc (by simpa [ht'def, hexp] using htc) fun G _ Θ hΘ => by
      have := sum_curvePath_eq_zero_of_families hC hfin hne hg hjump hΘ
      rw [Fin.sum_univ_three] at this
      exact this
  obtain ⟨f', hf', hfc', -, -, -⟩ := HS.exists_isTriangleDomain ha hb hc hu'
  -- the two functions differ by a constant
  set F := Polygon.triangleFamilies a b c with hFdef
  set V : ℕ → Fin d → ℝ → ℝ := Polygon.triangleFamilies
    (fun k τ => sa k + (τ / π + 1 / 2) * (t' 0 k - sa k))
    (fun k τ => sb k + (2 * τ / π - 2) * (t' 1 k - sb k))
    (fun k τ => sc k + (2 * τ / π - 1) * (t' 2 k - sc k)) with hVdef
  have hF : ∀ i < 3, IsCurveFamily (F i) := fun i hi => by
    match i, hi with
    | 0, _ => exact ha
    | 1, _ => exact hc
    | 2, _ => exact hb
  have hV : ∀ i < 3, IsBoundaryLift (F i) u' (Polygon.triangleTimes i)
      (Polygon.triangleTimes (i + 1)) (V i) := fun i hi => by
    match i, hi with
    | 0, _ => exact hla
    | 1, _ => exact hlc
    | 2, _ => exact hlb
  have hwind : ∀ w, (∀ i < 3, ∀ k, w ∉ range (F i k)) → HasWindingAt w u' (f' w) := fun w hw =>
    hf' w (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hw 0 (by omega) k hk)
      (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hw 2 (by omega) k hk)
      fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hw 1 (by omega) k hk
  have hjump' : ∀ l k θ, (∀ m, m ≠ l → C l k (Circle.exp θ) ∉ circleSet (C m)) →
      HasJump f' (C l k) θ (crossCount θ (s' l k) (t' l k)) := by
    intro l k θ h
    have e₀ : -(π / 2) / π + 1 / 2 = 0 := by field_simp; ring
    have e₁ : π / 2 / π + 1 / 2 = 1 := by field_simp; ring
    have e₂ : 2 * π / π - 2 = 0 := by field_simp; ring
    have e₃ : 2 * (3 * π / 2) / π - 2 = 1 := by field_simp; ring
    have e₄ : 2 * (π / 2) / π - 1 = 0 := by field_simp; ring
    have e₅ : 2 * π / π - 1 = 1 := by field_simp; ring
    have poly := fun i₀ hi₀ hp =>
      hasJump_polygon (m := 3) (by omega) Polygon.triangleTimes_le Polygon.triangleTimes_three
        hF hV hwind (i₀ := i₀) hi₀ k θ hp
    fin_cases l
    · have := poly 0 (by omega) fun i hi hne' j hj => by
        match i, hi, hne' with
        | 0, _, h' => exact h' rfl
        | 1, _, _ => exact h 2 (by decide) (mem_iUnion.2 ⟨j, hj⟩)
        | 2, _, _ => exact h 1 (by decide) (mem_iUnion.2 ⟨j, hj⟩)
      simp only [hVdef, hFdef, Polygon.triangleFamilies, Polygon.triangleTimes, e₀, e₁, zero_mul,
        one_mul, add_zero, add_sub_cancel] at this
      exact this
    · have := poly 2 (by omega) fun i hi hne' j hj => by
        match i, hi, hne' with
        | 0, _, _ => exact h 0 (by decide) (mem_iUnion.2 ⟨j, hj⟩)
        | 1, _, _ => exact h 2 (by decide) (mem_iUnion.2 ⟨j, hj⟩)
        | 2, _, h' => exact h' rfl
      simp only [hVdef, hFdef, Polygon.triangleFamilies, Polygon.triangleTimes, e₂, e₃, zero_mul,
        one_mul, add_zero, add_sub_cancel] at this
      exact this
    · have := poly 1 (by omega) fun i hi hne' j hj => by
        match i, hi, hne' with
        | 0, _, _ => exact h 0 (by decide) (mem_iUnion.2 ⟨j, hj⟩)
        | 1, _, h' => exact h' rfl
        | 2, _, _ => exact h 1 (by decide) (mem_iUnion.2 ⟨j, hj⟩)
      simp only [hVdef, hFdef, Polygon.triangleFamilies, Polygon.triangleTimes, e₄, e₅, zero_mul,
        one_mul, add_zero, add_sub_cancel] at this
      exact this
  set K := f' o - (f o + P o) with hK
  set Z : Set S := ⋃ (l) (m) (_ : l ≠ m), circleSet (C l) ∩ circleSet (C m) with hZdef
  have hoffZ : ∀ p ∉ ⋃ l, circleSet (C l), p ∉ Z := fun p hp hZ => by
    obtain ⟨l, m, _, h, -⟩ := by simpa only [hZdef, mem_iUnion] using hZ
    exact hp (mem_iUnion.2 ⟨l, h⟩)
  have hzero := HS.eq_zero_of_hasJump_zero hC (Z := Z)
    (finite_iUnion fun l => finite_iUnion fun m => finite_iUnion fun h => hfin l m h)
    (fun l m h => subset_iUnion_of_subset l (subset_iUnion_of_subset m
      (subset_iUnion_of_subset h Subset.rfl)))
    (g := fun p => f' p - (f + P) p - K) (fun p hp w hw => ?_) (fun l k θ hZθ => ?_) ho
    (hoffZ o ho) (sub_self K)
  · refine ⟨Quot.mk _ ⟨u', hu'⟩, K, fun p hp => ⟨f p, ?_, ?_⟩⟩ <;>
      simp only [offTriple, mem_compl_iff, mem_union, not_or] at hp
    · exact (isTriangleMultiplicity_mk_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
        (fun k h => hp.1.1 (mem_iUnion.2 ⟨k, h⟩)) (fun k h => hp.1.2 (mem_iUnion.2 ⟨k, h⟩))
        (fun k h => hp.2 (mem_iUnion.2 ⟨k, h⟩)) hu).2 (hf p hp.1.1 hp.1.2 hp.2)
    · have hp' : p ∉ ⋃ l, circleSet (C l) := by
        rw [hUeq]
        rintro ((h | h) | h)
        exacts [hp.1.1 h, hp.1.2 h, hp.2 h]
      have e := hzero p fun h => h.elim hp' (hoffZ p hp')
      simp only [Pi.add_apply] at e
      rw [show f p + P p + K = f' p by omega]
      exact (isTriangleMultiplicity_mk_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
        (fun k h => hp.1.1 (mem_iUnion.2 ⟨k, h⟩)) (fun k h => hp.1.2 (mem_iUnion.2 ⟨k, h⟩))
        (fun k h => hp.2 (mem_iUnion.2 ⟨k, h⟩)) hu').2 (hf' p hp.1.1 hp.1.2 hp.2)
  · have h₁ := hg p hp w hw
    have h₂ := hfc' p (hUset ▸ hp) w (hUset ▸ hw)
    show f' w - (f + P) w - K = f' p - (f + P) p - K
    rw [h₁, h₂]
  · have h : ∀ m, m ≠ l → C l k (Circle.exp θ) ∉ circleSet (C m) := fun m hm h' => hZθ
      (mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm.symm,
        mem_iUnion.2 ⟨k, mem_range_self _⟩, h'⟩⟩⟩)
    have := ((hjump' l k θ h).sub (hjump l k θ h)).sub
      (hasJump_const (c := C l k) (θ := θ) K)
    simp only [sub_self] at this
    exact this

/-- The classes of triangles of a pointed triple of genus at least two have translates. -/
theorem IsPointedTriple.exists_isTranslatedBy (hd : 2 ≤ d) {a b c : Fin d → Circle → S}
    {x y v : SymmetricProductSpace S d} {z : S} (h : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) : ∃ ψ', IsTranslatedBy ψ ψ' P :=
  haveI := h.1.compactSpace
  haveI := h.1.connectedSpace
  FloerAnalysis.exists_isTranslatedBy hd h.2.1.isCurveFamily h.2.2.1.isCurveFamily
    h.2.2.2.1.isCurveFamily h.2.2.2.2.1.crosses h.2.2.2.2.2.2.1.crosses h.2.2.2.2.2.1.crosses ψ hP

end FloerAnalysis
