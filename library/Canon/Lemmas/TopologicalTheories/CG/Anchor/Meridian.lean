/-
A unit meridian at one point of a connected flat surface gives nilpotency near all of it.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.LiftSum
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.CyclicCover.GermSphere
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.TubePropagation
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.Topology.LogChange

/-!
# The meridians of a connected flat surface

Let an infinite cyclic covering of the complement of a connected flat surface send one meridian to
a generator.  Then near every point of the surface some point is joined to its translate, so in
the logarithmic coordinates of every chart tube the period shifts by a generator: all meridians
have this monodromy, and a power of `t - 1` is zero near the surface.

## Main results

* `FarTopology.CG.Anchor.exists_isShiftNilpotentNear_of_meridian`
* `FarTopology.CG.Anchor.exists_isShiftNilpotentNear_of_meridian_value`: read through a cocycle.
-/

open Set Metric Topology Filter TopManifold unitInterval SingularSimplex CassonGordon
  CyclicCovering AlgebraicTopology
open Knot.CassonGordon (IsCocycleCover)
open scoped Real

noncomputable section

namespace FarTopology.CG.Anchor

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E] [AddAction ℤ E] {S : Set M}

section Complement

variable {p : E → ↥Sᶜ}

/-- The deck transformations are the powers of the translation by one. -/
theorem zpow_vadd_apply [ContinuousConstVAdd ℤ E] (k : ℤ) (e : E) :
    (Homeomorph.vadd (1 : ℤ) ^ k : E ≃ₜ E) e = k +ᵥ e := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, Homeomorph.vadd_apply, vadd_vadd]
  | pred k ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih,
      show (Homeomorph.vadd (1 : ℤ) : E ≃ₜ E)⁻¹ e = (-1 : ℤ) +ᵥ e from rfl, vadd_vadd,
      sub_eq_add_neg]

/-- A meridian with monodromy a generator gives a point joined to its translate over every
neighbourhood of its centre. -/
theorem exists_joinedIn_of_meridian (hp : IsAddQuotientCoveringMap p ℤ)
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hΦ : Φ '' (Φ.source ∩ S) = Φ.target ∩ coordPlane 4 2) (b : EuclideanSpace ℝ (Fin 2)) (ζ : ℂ)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord 2 (b, z) ∈ Φ.target) (y : E)
    (c : Path (p y) (p y))
    (hc : ∀ s : I, ((c s : ↥Sᶜ) : M) =
      Φ.symm (FoxMilnor.flatCoord 2 (b, ζ * (Circle.exp (2 * π * s) : ℂ))))
    (hy : hp.isCoveringMap.liftPath c y c.source 1 = (1 : ℤ) +ᵥ y ∨
      hp.isCoveringMap.liftPath c y c.source 1 = (-1 : ℤ) +ᵥ y) :
    ∃ z ∈ S, ∀ U ∈ 𝓝 z, ∃ e, JoinedIn (p ⁻¹' (Subtype.val ⁻¹' U)) e ((1 : ℤ) +ᵥ e) := by
  have := hp.toContinuousConstVAdd
  -- a tube round the disc
  let Ψ := FoxMilnor.flatCoord 2
  obtain ⟨u, v, huo, hvo, hbu, hζv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0 : ℂ) ‖ζ‖) (Φ.open_target.preimage Ψ.continuous)
    (fun w hw => by
      obtain ⟨h1, h2⟩ := hw
      rw [show w = (b, w.2) from Prod.ext (mem_singleton_iff.1 h1) rfl]
      exact hdisc _ (mem_closedBall_zero_iff.1 h2))
  obtain ⟨δ, hδ, hδv⟩ := (isCompact_closedBall (0 : ℂ) ‖ζ‖).exists_thickening_subset_open hvo hζv
  rw [thickening_closedBall hδ (norm_nonneg _)] at hδv
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 huo b (hbu rfl)
  set r : ℝ := δ + ‖ζ‖
  have hr : 0 < r := add_pos_of_pos_of_nonneg hδ (norm_nonneg _)
  have : ContractibleSpace ↥(ball b ε) :=
    (convex_ball b ε).contractibleSpace ⟨b, mem_ball_self hε⟩
  let j : ↥(ball b ε) × ↥(ball (0 : ℂ) r) → EuclideanSpace ℝ (Fin 4) := fun w =>
    Ψ ((w.1 : EuclideanSpace ℝ (Fin 2)), (w.2 : ℂ))
  have hj : IsOpenEmbedding j := Ψ.isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.prodMap isOpen_ball.isOpenEmbedding_subtypeVal)
  have hjt : ∀ w, j w ∈ Φ.target := fun w => huv ⟨hεu w.1.2, hδv w.2.2⟩
  let ι : ↥(ball b ε) × ↥(ball (0 : ℂ) r) → M := fun w => Φ.symm (j w)
  have hι : IsOpenEmbedding ι := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (Φ.continuousOn_symm.comp_continuous hj.continuous hjt)
      (fun w w' h => hj.injective (Φ.symm.injOn (hjt w) (hjt w') h)) fun O hO => ?_
    rw [show ι '' O = Φ.symm '' (j '' O) from image_comp Φ.symm j O]
    exact Φ.symm.isOpen_image_of_subset_source (hj.isOpenMap _ hO)
      (by rintro _ ⟨w, -, rfl⟩; exact hjt w)
  have hιS : ∀ w, ι w ∈ S ↔ (w.2 : ℂ) = 0 := fun w => by
    rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target (hjt w)), Φ.right_inv (hjt w)]
    exact FoxMilnor.flatCoord_mem_coordPlane
  -- the lifted meridian
  let γ := hp.isCoveringMap.liftPath c y c.source
  have hγ : ∀ t, p (γ t) = c t := congrFun (hp.isCoveringMap.liftPath_lifts c y c.source)
  have hγW : ∀ t, ((p (γ t) : ↥Sᶜ) : M) ∈ range ι := fun t => by
    rw [hγ, hc]
    refine ⟨(⟨b, mem_ball_self hε⟩, ⟨ζ * (Circle.exp (2 * π * t) : ℂ), ?_⟩), rfl⟩
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one]
    exact lt_add_of_pos_left _ hδ
  have hj₁ : JoinedIn (p ⁻¹' (Subtype.val ⁻¹' range ι)) y (γ 1) :=
    ⟨⟨γ, hp.isCoveringMap.liftPath_zero _ _ _, rfl⟩, hγW⟩
  let T : E ≃ₜ E := Homeomorph.vadd (1 : ℤ)
  obtain ⟨e, he⟩ : ∃ e, JoinedIn (p ⁻¹' (Subtype.val ⁻¹' range ι)) e (T e) := by
    rcases hy with h | h
    · exact ⟨y, show JoinedIn _ y ((1 : ℤ) +ᵥ y) from h ▸ hj₁⟩
    · refine ⟨γ 1, ?_⟩
      rw [show T (γ 1) = y from (congrArg ((1 : ℤ) +ᵥ ·) h).trans (by rw [vadd_vadd]; simp)]
      exact hj₁.symm
  refine ⟨ι (⟨b, mem_ball_self hε⟩, ⟨0, mem_ball_self hr⟩), (hιS _).2 rfl, fun U hU => ?_⟩
  obtain ⟨e', he'⟩ := exists_joinedIn_of_tube hp.isCoveringMap
    (fun a => hp.apply_eq_iff_mem_orbit.2 ⟨1, rfl⟩) hr hι hιS he ((hιS _).2 rfl) hU
  exact ⟨e', he'.mono (preimage_mono (preimage_mono inter_subset_left))⟩

/-- Where some point over a chart tube is joined to its translate, every meridian of the tube has
monodromy a generator. -/
theorem liftPath_meridian_eq_of_joinedIn (hp : IsAddQuotientCoveringMap p ℤ)
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hΦ : Φ '' (Φ.source ∩ S) = Φ.target ∩ coordPlane 4 2) {b₀ : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hT : FoxMilnor.flatCoord 2 '' (ball b₀ r ×ˢ ball 0 r) ⊆ Φ.target) {e : E}
    (he : JoinedIn (p ⁻¹' (Subtype.val ⁻¹'
      (Φ.source ∩ Φ ⁻¹' (FoxMilnor.flatCoord 2 '' (ball b₀ r ×ˢ ball 0 r))))) e ((1 : ℤ) +ᵥ e))
    (b : EuclideanSpace ℝ (Fin 2)) (ζ : ℂ) (hζ : ζ ≠ 0) (hb : b ∈ ball b₀ r) (hζr : ‖ζ‖ < r)
    (y : E) (c : Path (p y) (p y))
    (hc : ∀ s : I, ((c s : ↥Sᶜ) : M) =
      Φ.symm (FoxMilnor.flatCoord 2 (b, ζ * (Circle.exp (2 * π * s) : ℂ)))) :
    hp.isCoveringMap.liftPath c y c.source 1 = (1 : ℤ) +ᵥ y ∨
      hp.isCoveringMap.liftPath c y c.source 1 = (-1 : ℤ) +ᵥ y := by
  have := hp.toContinuousConstVAdd
  have hr : 0 < r := (norm_nonneg ζ).trans_lt hζr
  let Ψ := FoxMilnor.flatCoord 2
  -- logarithmic coordinates of the punctured tube
  let D : Set (EuclideanSpace ℝ (Fin 2) × ℂ) := ball b₀ r ×ˢ {w : ℂ | w.re < Real.log r}
  have hDc : Convex ℝ D :=
    (convex_ball b₀ r).prod (convex_halfSpace_lt Complex.reLm.isLinear _)
  have hDo : IsOpen D := isOpen_ball.prod (isOpen_lt Complex.continuous_re continuous_const)
  have hd₀ : (b, Complex.log ζ) ∈ D := ⟨hb, by
    show (Complex.log ζ).re < _
    rw [Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 hζ) hζr⟩
  have : ContractibleSpace ↥D := hDc.contractibleSpace ⟨_, hd₀⟩
  have : LocallyPathConnectedSpace ↥D := hDo.locallyPathConnectedSpace
  have hexp : ∀ d : ↥D, Ψ (d.1.1, Complex.exp d.1.2) ∈ Φ.target := fun d => by
    refine hT ⟨(d.1.1, Complex.exp d.1.2), ⟨d.2.1, mem_ball_zero_iff.2 ?_⟩, rfl⟩
    rw [Complex.norm_exp, ← Real.exp_log hr]
    exact Real.exp_lt_exp.2 d.2.2
  have hnS : ∀ d : ↥D, Φ.symm (Ψ (d.1.1, Complex.exp d.1.2)) ∉ S := fun d h => by
    rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target (hexp d)), Φ.right_inv (hexp d)] at h
    exact Complex.exp_ne_zero _ (FoxMilnor.flatCoord_mem_coordPlane.1 h)
  let κ : C(↥D, ↥Sᶜ) := ⟨fun d => ⟨Φ.symm (Ψ (d.1.1, Complex.exp d.1.2)), hnS d⟩,
    (Φ.continuousOn_symm.comp_continuous (Ψ.continuous.comp (by fun_prop)) hexp).subtype_mk _⟩
  let τ : ℤ → C(↥D, ↥D) := fun n =>
    ⟨fun d => ⟨(d.1.1, d.1.2 + (n : ℂ) * (2 * π * Complex.I)), d.2.1, by
      show (d.1.2 + (n : ℂ) * (2 * π * Complex.I)).re < Real.log r
      simpa using d.2.2⟩, by fun_prop⟩
  have hκτ : ∀ n d, κ (τ n d) = κ d := fun n d => Subtype.ext (by
    show Φ.symm (Ψ (d.1.1, Complex.exp (d.1.2 + (n : ℂ) * (2 * π * Complex.I)))) = _
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rfl)
  let d₀ : ↥D := ⟨(b, Complex.log ζ), hd₀⟩
  have hy0 : p y = κ d₀ := Subtype.ext <| by
    show ((p y : ↥Sᶜ) : M) = Φ.symm (Ψ (b, Complex.exp (Complex.log ζ)))
    rw [← c.source, hc, Complex.exp_log hζ]
    simp [Ψ]
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts κ d₀ y hy0
  have hFκ : ∀ d, p (F d) = κ d := congrFun hF
  have hvadd : ∀ (g : ℤ) (a : E), p (g +ᵥ a) = p a := fun g a =>
    hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  -- a period shifts by `k`
  obtain ⟨k, hk⟩ := hp.apply_eq_iff_mem_orbit.1 (show p (F (τ 1 d₀)) = p (F d₀) by
    rw [hFκ, hFκ, hκτ])
  have hstep : ∀ d, F (τ 1 d) = k +ᵥ F d := congrFun (hp.isCoveringMap.eq_of_comp_eq
    (F.continuous.comp (τ 1).continuous) ((hp.continuous_const_vadd k).comp F.continuous)
    (funext fun d => by
      show p (F (τ 1 d)) = p (k +ᵥ F d)
      rw [hFκ, hκτ, hvadd, hFκ]) d₀ hk.symm)
  have hτ : ∀ (m n : ℤ) d, τ m (τ n d) = τ (m + n) d := fun m n d => by
    refine Subtype.ext (Prod.ext rfl ?_)
    show d.1.2 + (n : ℂ) * (2 * π * Complex.I) + (m : ℂ) * (2 * π * Complex.I) =
      d.1.2 + ((m + n : ℤ) : ℂ) * (2 * π * Complex.I)
    push_cast
    ring
  have hshift : ∀ (n : ℤ) d, F (τ n d) = (n * k) +ᵥ F d := by
    intro n
    induction n with
    | zero =>
      intro d
      rw [zero_mul, zero_vadd, show τ 0 d = d from Subtype.ext (Prod.ext rfl (by simp [τ]))]
    | succ n ih =>
      intro d
      rw [add_comm, ← hτ, hstep, ih, vadd_vadd, add_mul, one_mul]
    | pred n ih =>
      intro d
      have h1 := hstep (τ (-(n : ℤ) - 1) d)
      rw [hτ, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring, ih] at h1
      rw [← (neg_vadd_vadd k (F (τ (-(n : ℤ) - 1) d))), ← h1, vadd_vadd]
      congr 1
      ring
  -- the given path in logarithmic coordinates
  obtain ⟨γ, hγ⟩ := he
  let w : I → EuclideanSpace ℝ (Fin 2) × ℂ := fun t => Ψ.symm (Φ ((p (γ t) : ↥Sᶜ) : M))
  have hwc : Continuous w := Ψ.symm.continuous.comp (Φ.continuousOn.comp_continuous
    (continuous_subtype_val.comp (hp.continuous.comp γ.continuous)) fun t => (hγ t).1)
  have hwT : ∀ t, w t ∈ ball b₀ r ×ˢ ball (0 : ℂ) r := fun t => by
    obtain ⟨v, hv, hve⟩ := (hγ t).2
    simp only [w, ← hve, Ψ, Homeomorph.symm_apply_apply]
    exact hv
  have hw0 : ∀ t, (w t).2 ≠ 0 := fun t h => (p (γ t)).2 <| by
    rw [mem_iff_of_image_source_inter_eq Φ hΦ (hγ t).1, ← Ψ.apply_symm_apply (Φ _)]
    exact FoxMilnor.flatCoord_mem_coordPlane.2 h
  obtain ⟨L, hL, hLexp⟩ :=
    Complex.exists_continuous_log_of_ne_zero (continuous_snd.comp hwc) hw0
  have hLD : ∀ t, ((w t).1, L t) ∈ D := fun t => ⟨(hwT t).1, by
    show (L t).re < Real.log r
    rw [← Real.exp_lt_exp, Real.exp_log hr, ← Complex.norm_exp, hLexp]
    exact mem_ball_zero_iff.1 (hwT t).2⟩
  let δ : C(I, ↥D) := ⟨fun t => ⟨((w t).1, L t), hLD t⟩,
    ((continuous_fst.comp hwc).prodMk hL).subtype_mk _⟩
  have hκδ : ∀ t, κ (δ t) = p (γ t) := fun t => Subtype.ext <| by
    show Φ.symm (Ψ ((w t).1, Complex.exp (L t))) = _
    rw [hLexp]
    show Φ.symm (Ψ (w t)) = _
    rw [Ψ.apply_symm_apply, Φ.left_inv (hγ t).1]
  obtain ⟨j, hj⟩ := hp.apply_eq_iff_mem_orbit.1 (show p (γ 0) = p (F (δ 0)) by rw [hFκ, hκδ])
  have hγF : ∀ t, γ t = j +ᵥ F (δ t) := congrFun (hp.isCoveringMap.eq_of_comp_eq γ.continuous
    ((hp.continuous_const_vadd j).comp (F.continuous.comp δ.continuous))
    (funext fun t => by
      show p (γ t) = p (j +ᵥ F (δ t))
      rw [hvadd, hFκ, hκδ]) 0 hj.symm)
  have hpe : p (γ 1) = p (γ 0) := by rw [γ.source, γ.target, hvadd]
  have hw1 : w 1 = w 0 := by simp only [w, hpe]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (L 1) = Complex.exp (L 0) by
      rw [hLexp, hLexp]; simp only [Function.comp, hw1])
  have hδ1 : δ 1 = τ n (δ 0) := Subtype.ext (Prod.ext (by show (w 1).1 = (w 0).1; rw [hw1]) hn)
  have key : γ 1 = (n * k) +ᵥ γ 0 := by
    rw [hγF 1, hδ1, hshift, hγF 0, vadd_comm]
  rw [γ.source, γ.target] at key
  have hnk : n * k = 1 := by
    obtain ⟨O, hO, hfree⟩ := hp.disjoint e
    refine sub_eq_zero.1 (hfree _ ⟨e, ⟨e, mem_of_mem_nhds hO, ?_⟩, mem_of_mem_nhds hO⟩)
    show (n * k - 1) +ᵥ e = e
    rw [sub_eq_add_neg, add_comm, ← vadd_vadd, ← key, neg_vadd_vadd]
  -- the meridian
  let μ : C(I, ↥D) := ⟨fun s => ⟨(b, Complex.log ζ + ((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I),
    hb, by
      show (Complex.log ζ + ((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I).re < Real.log r
      simpa using hd₀.2⟩, by fun_prop⟩
  have hμ : F.comp μ = hp.isCoveringMap.liftPath c y c.source := by
    refine (hp.isCoveringMap.eq_liftPath_iff' _).2 ⟨funext fun s => Subtype.ext ?_, ?_⟩
    · show ((p (F (μ s)) : ↥Sᶜ) : M) = (c s : M)
      rw [hFκ, hc]
      show Φ.symm (Ψ (b, Complex.exp (Complex.log ζ + ((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I))) = _
      rw [Complex.exp_add, Complex.exp_log hζ, ← Circle.coe_exp]
    · show F (μ 0) = y
      rw [show μ 0 = d₀ from Subtype.ext (Prod.ext rfl (by simp [μ, d₀]))]
      exact hF0
  have hend : hp.isCoveringMap.liftPath c y c.source 1 = k +ᵥ y := by
    rw [← hμ]
    show F (μ 1) = _
    rw [show μ 1 = τ 1 d₀ from Subtype.ext (Prod.ext rfl (by simp [μ, τ, d₀])), hstep, hF0]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rwa [mul_comm] at hnk) with rfl | rfl
  · exact Or.inl hend
  · exact Or.inr hend

end Complement

/-- **A unit meridian gives nilpotency at the end.**  In a Hausdorff space let a compact connected
set have flat charts of codimension two, and let an infinite cyclic covering of its complement
send one chart meridian to a generator.  Then a power of `t - 1` is zero near the set. -/
theorem exists_isShiftNilpotentNear_of_meridian [T2Space M] (hS : IsCompact S)
    (hSc : IsPreconnected S) (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x)
    {p : E → ↥(univ : Set ↥Sᶜ)} (hp : IsAddQuotientCoveringMap p ℤ)
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hΦ : Φ '' (Φ.source ∩ S) = Φ.target ∩ coordPlane 4 2) (b : EuclideanSpace ℝ (Fin 2)) (ζ : ℂ)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord 2 (b, z) ∈ Φ.target) (y : E)
    (c : Path (p y) (p y))
    (hc : ∀ s : I, ((c s : ↥Sᶜ) : M) =
      Φ.symm (FoxMilnor.flatCoord 2 (b, ζ * (Circle.exp (2 * π * s) : ℂ))))
    (hy : hp.isCoveringMap.liftPath c y c.source 1 = (1 : ℤ) +ᵥ y ∨
      hp.isCoveringMap.liftPath c y c.source 1 = (-1 : ℤ) +ᵥ y) :
    ∃ l, IsShiftNilpotentNear hp (fun y => ((y : ↥Sᶜ) : M)) S l := by
  have := hp.toContinuousConstVAdd
  -- the covering read over the complement
  let g := Homeomorph.Set.univ ↥Sᶜ
  have hp' : IsAddQuotientCoveringMap (fun e => (p e : ↥Sᶜ)) ℤ :=
    { toIsQuotientMap := g.isQuotientMap.comp hp.toIsQuotientMap
      toContinuousConstVAdd := hp.toContinuousConstVAdd
      apply_eq_iff_mem_orbit := Subtype.val_injective.eq_iff.trans hp.apply_eq_iff_mem_orbit
      disjoint := hp.disjoint }
  have hlift : hp'.isCoveringMap.liftPath (c.map continuous_subtype_val) y
      (c.map continuous_subtype_val).source = hp.isCoveringMap.liftPath c y c.source := by
    refine ((hp'.isCoveringMap.eq_liftPath_iff' _).2
      ⟨funext fun s => ?_, hp.isCoveringMap.liftPath_zero _ _ _⟩).symm
    exact congrArg Subtype.val (congrFun (hp.isCoveringMap.liftPath_lifts c y c.source) s)
  let T : E ≃ₜ E := Homeomorph.vadd (1 : ℤ)
  obtain ⟨z₀, hz₀, hgood⟩ := exists_joinedIn_of_meridian hp' hΦ b ζ hdisc y
    (c.map continuous_subtype_val) hc (by rw [hlift]; exact hy)
  have hbr : IsTotallyBranched (fun e => (p e : ↥Sᶜ)) T :=
    isTotallyBranched_of_isPreconnected hp'.isCoveringMap
      (fun a => hp'.apply_eq_iff_mem_orbit.2 ⟨1, rfl⟩)
      (fun a a' h => by
        obtain ⟨k, hk⟩ := hp'.apply_eq_iff_mem_orbit.1 h.symm
        exact ⟨k, (zpow_vadd_apply k a).trans hk⟩)
      (fun z hz => Or.inl (hflat z hz)) hSc hz₀ hgood
  refine exists_isShiftNilpotentNear_of_liftPath_meridian (k := 2) hS hp' fun x hx => ?_
  obtain ⟨Φ', hxs, hΦ'⟩ := hflat x hx
  obtain ⟨⟨b₀, v⟩, hbv⟩ := (FoxMilnor.flatCoord 2).surjective (Φ' x)
  obtain rfl : v = 0 := FoxMilnor.flatCoord_mem_coordPlane.1
    (hbv ▸ (mem_iff_of_image_source_inter_eq Φ' hΦ' hxs).1 hx)
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1
    ((Φ'.open_target.preimage (FoxMilnor.flatCoord 2).continuous).mem_nhds
      (show FoxMilnor.flatCoord 2 (b₀, (0 : ℂ)) ∈ Φ'.target from
        hbv.symm ▸ Φ'.map_source hxs))
  rw [← ball_prod_same] at hrT
  set A := FoxMilnor.flatCoord 2 '' (ball b₀ r ×ˢ ball (0 : ℂ) r)
  have hAo : IsOpen A :=
    (FoxMilnor.flatCoord 2).isOpenMap _ (isOpen_ball.prod isOpen_ball)
  have hxA : Φ' x ∈ A := ⟨(b₀, 0), ⟨mem_ball_self hr, mem_ball_self hr⟩, hbv⟩
  have hAt : A ⊆ Φ'.target := image_subset_iff.2 hrT
  refine ⟨Φ', hxs, hΦ', A, hAo, hxA, hAt, fun b' ζ' hζ' hd y' c' hc' => ?_⟩
  obtain ⟨e, he⟩ := hbr.2.2 x hx (Φ'.source ∩ Φ' ⁻¹' A)
    ((Φ'.isOpen_inter_preimage hAo).mem_nhds ⟨hxs, hxA⟩)
  obtain ⟨⟨b'', z''⟩, ⟨hb'', hz''⟩, heq⟩ := hd ζ' le_rfl
  obtain ⟨hbb, hzz⟩ := Prod.mk.inj ((FoxMilnor.flatCoord 2).injective heq)
  exact liftPath_meridian_eq_of_joinedIn hp' hΦ' hAt he b' ζ' hζ' (hbb ▸ hb'')
    (mem_ball_zero_iff.1 (hzz ▸ hz'')) y' c' hc'

/-- **A meridian of degree one.**  For the covering of a cocycle whose translations shift the
second component, it is enough that this component be `1` or `-1` on one chart meridian. -/
theorem exists_isShiftNilpotentNear_of_meridian_value [T2Space M] (hS : IsCompact S)
    (hSc : IsPreconnected S) (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x)
    {p : E → ↥(univ : Set ↥Sᶜ)} (hp : IsAddQuotientCoveringMap p ℤ) {m : ℕ}
    {a : singularCochain ↥Sᶜ (ZMod m × ℤ) 1} {f : E → ZMod m × ℤ}
    (hf : IsCocycleCover a (coverProj hp) f)
    (hft : ∀ (j : ℤ) (e : E), f (j +ᵥ e) = (0, j) + f e)
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hΦ : Φ '' (Φ.source ∩ S) = Φ.target ∩ coordPlane 4 2) (b : EuclideanSpace ℝ (Fin 2)) (ζ : ℂ)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord 2 (b, z) ∈ Φ.target)
    {x₀ : ↥Sᶜ} (c : Path x₀ x₀)
    (hc : ∀ s : I, ((c s : ↥Sᶜ) : M) =
      Φ.symm (FoxMilnor.flatCoord 2 (b, ζ * (Circle.exp (2 * π * s) : ℂ))))
    (hdeg : (a (SingularSimplex.ofPath c)).2 = 1 ∨ (a (SingularSimplex.ofPath c)).2 = -1) :
    ∃ l, IsShiftNilpotentNear hp (fun y => ((y : ↥Sᶜ) : M)) S l := by
  obtain ⟨y, hy⟩ := hp.surjective ⟨x₀, trivial⟩
  let c' : Path (p y) (p y) :=
    { toFun := fun s => ⟨c s, trivial⟩
      continuous_toFun := c.continuous.subtype_mk _
      source' := by rw [hy]; exact Subtype.ext c.source
      target' := by rw [hy]; exact Subtype.ext c.target }
  refine exists_isShiftNilpotentNear_of_meridian hS hSc hflat hp hΦ b ζ hdisc y c' hc ?_
  let γ := hp.isCoveringMap.liftPath c' y c'.source
  have hγ : ∀ s, p (γ s) = c' s := congrFun (hp.isCoveringMap.liftPath_lifts c' y c'.source)
  obtain ⟨j, hj⟩ := hp.apply_eq_iff_mem_orbit.1
    (show p (γ 1) = p y by rw [hγ, c'.target])
  let P : Path y (γ 1) := ⟨γ, hp.isCoveringMap.liftPath_zero _ _ _, rfl⟩
  have he := hf.edge (ofPath P)
  rw [show singularSimplexMap 1 (coverProj hp) (ofPath P) = ofPath c from ext_toMap fun s => by
      rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
      exact congrArg Subtype.val (hγ _),
    show toMap (ofPath P) (stdSimplex.vertex 0) = y by simp [toMap_ofPath],
    show toMap (ofPath P) (stdSimplex.vertex 1) = γ 1 by simp [toMap_ofPath, P],
    ← hj, hft, add_comm] at he
  have hj' : (a (ofPath c)).2 = j := congrArg Prod.snd (add_right_cancel he)
  rw [hj'] at hdeg
  rcases hdeg with rfl | rfl
  · exact Or.inl hj.symm
  · exact Or.inr hj.symm

end FarTopology.CG.Anchor
