/-
Surfaces in a sutured manifold and maps to the circle that pass across them.
-/
import Canon.Lemmas.Checks.Manifold3.Passage
import Canon.Sutured.Basic

/-!
# Passages across surfaces in a sutured manifold

A compact surface `S` in a sutured manifold `(M, γ)` has the class of `R(γ)` when it is a fibre of a
map to the circle whose turns along paths are those of `R(γ)`.  The map can be taken to pass across
`S` in a collar of `S` and to be constant elsewhere.

## Main definition

* `Sutured.SuturedManifold.IsDualTurn γ F`: the turns of the map `F` to the circle are those of
  `R(γ)`.

## Main results

* `Checks.DualSurface.exists_forall_isTurn`: the turns of all maps that pass across `S` agree.
* `Sutured.SuturedManifold.isHomologousToR_iff_exists_isPassage`
-/

open Set Topology unitInterval Real Checks.DualSurface Checks.SurfaceDuality
open scoped Manifold ContDiff

noncomputable section

namespace Checks.DualSurface

variable {N : Type} [TopologicalSpace N] {S : Set N} {c : ↥S × ℝ → N}

/-- The angles along homotopic paths grow by the same amount. -/
theorem IsTurn.of_homotopic {f : C(N, Circle)} {x y : N} {p q : Path x y} {d : ℝ}
    (hp : IsTurn f p d) (h : p.Homotopic q) : IsTurn f q d := by
  obtain ⟨e, he⟩ := exists_isTurn f q
  obtain ⟨n, hn⟩ := exists_isTurn_loop f (p.trans q.symm)
  have h1 := hn.windingNumber_eq
  have h2 : Path.Homotopic.Quotient.mk (p.trans q.symm) = Path.Homotopic.Quotient.refl x := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  rw [h2] at h1
  have h3 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd n := by
    rw [← h1]
    exact (map_one ((Circle.windingNumber (f x)).comp (FundamentalGroup.map f x))).symm
  have h4 : n = 0 := (congrArg Multiplicative.toAdd h3).symm
  have h5 := (hp.trans he.symm).eq hn
  rw [h4, Int.cast_zero, zero_mul] at h5
  rwa [show d = e by linarith]

/-- Along a path that is closed or has its ends off `S`, the angle of every map to the circle that
takes the value `exp a` on `S` alone, with an angle that increases across `S`, grows by the
difference of the angles from `exp a` at the ends and one and the same number of full turns. -/
theorem exists_forall_isTurn (hc : IsTwoSidedCollar c) (hS : IsClosed S) {x y : N} (p : Path x y)
    (hxy : x = y ∨ x ∉ S ∧ y ∉ S) :
    ∃ n : ℤ, ∀ (f : C(N, Circle)) (a : ℝ) (ψ : ℝ → ℝ), Continuous ψ →
      (∀ r, 0 < r → ψ r ∈ Ioo 0 π) → (∀ r, r < 0 → ψ r ∈ Ioo (-π) 0) →
      (∀ z, z ∉ S → f z ≠ Circle.exp a) → (∀ s r, f (c (s, r)) = Circle.exp (a + ψ r)) →
        IsTurn f p (angleFrom a (f y) - angleFrom a (f x) + n * (2 * π)) := by
  choose b d hb hd hd' using exists_leg hc
  obtain ⟨q, n, hq, hpq⟩ := exists_crosses_of_legs hc hS d hb hd hd' (Path.Homotopic.Quotient.mk p)
  refine ⟨n, fun f a ψ hψ hpos hneg hf hfc => ?_⟩
  have h1 := hq.isTurn hψ hpos hneg hf hfc
  have h2 : p.Homotopic (((d x).trans q).trans (d y).symm) := by
    rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, hpq, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨u, hu⟩ := exists_isTurn f (d x)
  obtain ⟨v, hv⟩ := exists_isTurn f (d y)
  have h3 := ((hu.trans h1).trans hv.symm).of_homotopic h2.symm
  -- the legs of points off the surface are constant
  have hleg : ∀ {z : N} {e : ℝ}, z ∉ S → IsTurn f (d z) e → e = 0 ∧ b z = z := fun {z e} hz he => by
    refine ⟨he.eq ⟨.const _ (Complex.arg (f z)), fun t => ?_, by simp⟩, ?_⟩
    · rw [hd z hz, ContinuousMap.const_apply, Circle.exp_arg]
    · rw [← (d z).target, hd z hz]
  rcases hxy with rfl | ⟨hx, hy⟩
  · rw [hu.eq hv] at h3
    convert h3 using 1
    ring
  · obtain ⟨rfl, hbx⟩ := hleg hx hu
    obtain ⟨rfl, hby⟩ := hleg hy hv
    rw [hbx, hby] at h3
    convert h3 using 1
    ring

end Checks.DualSurface

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The map `F` to the circle turns as `R(γ)` does: not along closed paths, and along a path between
two points of `R(γ)` by twice the change of the indicator of `R₊(γ)`. -/
def IsDualTurn (F : C(M, Circle)) : Prop :=
  ∀ (x y : M) (p : Path x y) (d : ℝ), IsTurn F p d → (x = y → d = 0) ∧
    (x ∈ γ.surfaceR → y ∈ γ.surfaceR →
      d = 2 * π * (2 * (γ.rPlus.indicator 1 y - γ.rPlus.indicator 1 x)))

variable {γ} {S : Set M}

/-- **The class of `R(γ)`.**  A compact surface has the class of `R(γ)` exactly when it has a collar
off `R(γ)` such that the map to the circle that passes across the surface in this collar, and is
constant elsewhere, turns as `R(γ)` does. -/
theorem isHomologousToR_iff_exists_isPassage (hS : IsCompact S) :
    γ.IsHomologousToR S ↔ ∃ (c : ↥S × ℝ → M) (F : C(M, Circle)), IsTwoSidedCollar c ∧
      (∀ q, c q ∉ γ.surfaceR) ∧ IsPassage c univ F ∧ γ.IsDualTurn F := by
  classical
  have hind : ∀ z, (if z ∈ γ.rPlus then 1 else 0 : ℝ) = γ.rPlus.indicator 1 z := fun z =>
    (Set.indicator_apply γ.rPlus 1 z).symm
  constructor
  · rintro ⟨f, p, U, h, hR, hp1, hU, hp, hf, hfst, hw⟩
    obtain ⟨c, a, k, hc, ha, hk, hk1, hfc, hcU⟩ := exists_isTwoSidedCollar_of_fibre h hU
      (hU.inter isOpen_compl_singleton) inter_subset_left ⟨hp, hp1⟩ hf hfst
    have hcR : ∀ q, c q ∉ γ.surfaceR := fun q hq => (hcU q).2 (hR _ hq)
    obtain ⟨F, hF⟩ := exists_isPassage hS hc isClopen_univ
    refine ⟨c, F, hc, hcR, hF, fun x y q d hd => ?_⟩
    have hSR : ∀ x ∈ γ.surfaceR, x ∉ S := fun x hx hxS => hcR (⟨x, hxS⟩, 0) (by
      rwa [hc.apply_zero])
    -- the two maps turn by the same amount
    have key : ∀ e, IsTurn f q e → (x = y ∨ x ∈ γ.surfaceR ∧ y ∈ γ.surfaceR) → d = e := by
      intro e he hxy
      obtain ⟨n, hn⟩ := exists_forall_isTurn hc hS.isClosed q
        (hxy.imp_right fun h => ⟨hSR _ h.1, hSR _ h.2⟩)
      have h1 := he.eq (hn f a (fun r => k * arctan r) (by fun_prop)
        (fun r hr => ⟨mul_pos hk (arctan_pos.2 hr), by
          nlinarith [arctan_pos.2 hr, arctan_lt_pi_div_two r]⟩)
        (fun r hr => ⟨by nlinarith [arctan_lt_zero.2 hr, neg_pi_div_two_lt_arctan r],
          mul_neg_of_pos_of_neg hk (arctan_lt_zero.2 hr)⟩)
        (fun z hz h => hz (hf ▸ h.trans ha)) hfc)
      have h2 := hd.eq (hn F π (fun r => 2 * arctan r) (by fun_prop)
        (fun r hr => ⟨mul_pos two_pos (arctan_pos.2 hr), by linarith [arctan_lt_pi_div_two r]⟩)
        (fun r hr => ⟨by linarith [neg_pi_div_two_lt_arctan r],
          mul_neg_of_pos_of_neg two_pos (arctan_lt_zero.2 hr)⟩)
        (fun z hz => hF.apply_ne hc (by rwa [image_univ, Subtype.range_coe]))
        fun s r => hF.apply s (mem_univ s) r)
      have h3 : f x = f y ∧ F x = F y := by
        rcases hxy with rfl | ⟨hx, hy⟩
        · exact ⟨rfl, rfl⟩
        · have hF1 : ∀ z ∈ γ.surfaceR, F z = 1 := fun z hz => hF.eq_one z <| by
            rintro ⟨q, -, rfl⟩
            exact hcR q hz
          rw [hR x hx, hR y hy, hF1 x hx, hF1 y hy]
          exact ⟨rfl, rfl⟩
      rw [h1, h2, h3.1, h3.2]
      ring
    obtain ⟨θ, hθ⟩ := Circle.exists_lift_exp (q.map f.continuous)
    have h1 := hw q.toContinuousMap θ hθ
    have h2 : IsTurn f q (θ 1 - θ 0) := ⟨θ, hθ, rfl⟩
    simp only [hind, show q.toContinuousMap 0 = x from q.source,
      show q.toContinuousMap 1 = y from q.target] at h1
    exact ⟨fun h => by rw [key _ h2 (Or.inl h), h1.1 h, sub_self],
      fun hx hy => (key _ h2 (Or.inr ⟨hx, hy⟩)).trans (h1.2 hx hy)⟩
  · rintro ⟨c, F, hc, hcR, hF, hw⟩
    have e2 : Circle.exp (π + π) = 1 := by rw [← two_mul, Circle.exp_two_pi]
    have hF1 : ∀ z, z ∉ range c → F z = 1 := fun z hz => hF.eq_one z fun ⟨q, _, h⟩ => hz ⟨q, h⟩
    obtain ⟨hFS, h, hfst⟩ := exists_homeomorph_of_collapse hc (fun s r => hF.apply s (mem_univ s) r)
      fun x hx => (hF1 x hx).trans e2.symm
    refine ⟨F, Circle.exp π, _, h, fun x hx => hF1 x ?_, Circle.exp_pi_ne_one,
      isOpen_compl_singleton, fun h => Circle.exp_pi_ne_one (h.trans e2), hFS, hfst,
      fun q θ hθ => ?_⟩
    · rintro ⟨q, rfl⟩
      exact hcR q hx
    · have h1 := hw (q 0) (q 1) ⟨q, rfl, rfl⟩ _ ⟨θ, hθ, rfl⟩
      simp only [hind]
      exact ⟨fun h => sub_eq_zero.1 (h1.1 h), h1.2⟩

end Sutured.SuturedManifold
