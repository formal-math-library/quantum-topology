import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.Fibration
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Lifting fibred solid tori to a regular covering

For a family of fibres covering a set `A` by fibred solid tori and a regular covering of the
ambient space, the deck transformations of which a positive power carries a point along its lifted
fibre are the same for all points of a connected preimage of `A`, and are stable under conjugation.

## Main results

* `Canon.SeifertCovering.fibreRoots_eq`: the roots are the same at all points.
* `Canon.SeifertCovering.fibreRoots_smul`: their behaviour under deck transformations.
-/

noncomputable section

open Set Topology Function Filter

namespace Canon.SeifertCovering

variable {X N Γ : Type*} [TopologicalSpace X] [TopologicalSpace N] [Group Γ] [MulAction Γ X]
  {q : X → N} {F : Set (Set N)} {A : Set N}

/-- The deck transformations a positive power of which carries `x` along the lifted fibre. -/
def fibreRoots (q : X → N) (F : Set (Set N)) (x : X) : Set Γ :=
  {γ | ∃ n : ℕ, 0 < n ∧ ∃ C ∈ F, q x ∈ C ∧ JoinedIn (q ⁻¹' C) x (γ ^ n • x)}

/-- A deck transformation conjugates the roots. -/
theorem fibreRoots_smul (hq : IsQuotientCoveringMap q Γ) (g : Γ) (x : X) {γ : Γ} :
    γ ∈ fibreRoots q F x → g * γ * g⁻¹ ∈ fibreRoots q F (g • x) := by
  rintro ⟨n, hn, C, hC, hx, hj⟩
  refine ⟨n, hn, C, hC, by rwa [hq.map_smul], ?_⟩
  have := hq.toContinuousConstSMul
  obtain ⟨β, hβ⟩ := hj
  refine ⟨(β.map (continuous_const_smul g)).cast rfl ?_, fun t => ?_⟩
  · rw [conj_pow, mul_smul, mul_smul, inv_smul_smul]
  · show q (g • β t) ∈ C
    rw [hq.map_smul]
    exact hβ t

/-- The universal covering of the solid torus. -/
def torusCover (v : ℝ × ClosedDisc) : SolidTorus := (Circle.exp v.1, v.2)

theorem continuous_torusCover : Continuous torusCover :=
  (Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd

theorem isCoveringMap_torusCover_fst (s : ℝ) :
    ∃ e : OpenPartialHomeomorph ℝ Circle, s ∈ e.source ∧ ⇑e = Circle.exp := by
  obtain ⟨e, he, h⟩ := isLocalHomeomorph_circleExp s
  exact ⟨e, he, h.symm⟩

instance : ContractibleSpace ClosedDisc :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

instance : LocallyPathConnectedSpace ClosedDisc :=
  (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace

/-- A fibred solid torus mapped into the base lifts along a regular covering, one turn being a
deck transformation, and the roots at the points of the lift are the roots of its powers. -/
theorem exists_lift_turn (hq : IsQuotientCoveringMap q Γ)
    (huniq : ∀ C ∈ F, ∀ C' ∈ F, ∀ z ∈ C, z ∈ C' → C = C') {x : X} {p : ℤ} {k : ℕ}
    {φ : SolidTorus → N} (hk : 0 < k) (hφ : IsEmbedding φ) {t₀ : SolidTorus}
    (hzw : φ t₀ = q x) (hfib : ∀ t, φ '' fibredSolidTorusFiber p k t ∈ F) :
    ∃ (L : C(ℝ × ClosedDisc, X)) (γ₀ : Γ) (s : ℝ), torusCover (s, t₀.2) = t₀ ∧
      L (s, t₀.2) = x ∧ (∀ v, q (L v) = φ (torusCover v)) ∧
      (∀ (j : ℤ) s w, L (s + j * (2 * Real.pi), w) = γ₀ ^ j • L (s, w)) ∧
      ∀ v, (fibreRoots q F (L v) : Set Γ) = {γ | ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, γ ^ n = γ₀ ^ j} := by
  have := hq.toContinuousConstSMul
  have := hq.isCancelSMul
  have hcov := hq.isCoveringMap
  obtain ⟨z₀, w₀⟩ := t₀
  obtain ⟨s₀, rfl⟩ : ∃ s, Circle.exp s = z₀ := ⟨_, Circle.exp_arg z₀⟩
  obtain ⟨L, ⟨hL0, hLq⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨φ ∘ torusCover, hφ.continuous.comp continuous_torusCover⟩ (s₀, w₀) x hzw.symm
  have hLv : ∀ v, q (L v) = φ (torusCover v) := fun v => congrFun hLq v
  -- one turn along the torus is a deck transformation
  let turn (v : ℝ × ClosedDisc) : ℝ × ClosedDisc := (v.1 + 2 * Real.pi, v.2)
  have hturn : ∀ v, torusCover (turn v) = torusCover v := fun v => by
    simp [turn, torusCover]
  obtain ⟨γ₀, hγ₀⟩ := hq.apply_eq_iff_mem_orbit.1
    (show q (L (turn (s₀, w₀))) = q x by rw [hLv, hturn]; exact hzw)
  have hstep : ∀ v, L (turn v) = γ₀ • L v := fun v => by
    refine congrFun (hcov.eq_of_comp_eq (g₁ := L ∘ turn) (g₂ := fun v => γ₀ • L v)
      (L.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
      (L.continuous.const_smul γ₀) (funext fun v => ?_) (s₀, w₀) ?_) v
    · simp only [Function.comp_apply, hq.map_smul, hLv, hturn]
    · simp only [Function.comp_apply]
      rw [hL0]
      exact hγ₀.symm
  have hint : ∀ (j : ℤ) s w, L (s + j * (2 * Real.pi), w) = γ₀ ^ j • L (s, w) := by
    intro j
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro s w
      rw [zpow_add_one, mul_smul, ← hstep, ← ih]
      congr 2
      simp
      ring
    | pred i ih =>
      intro s w
      have h := hstep (s + (-(i : ℤ) - 1 : ℤ) * (2 * Real.pi), w)
      rw [show turn (s + (-(i : ℤ) - 1 : ℤ) * (2 * Real.pi), w) =
        (s + (-(i : ℤ) : ℤ) * (2 * Real.pi), w) by simp [turn]; ring, ih] at h
      rw [← inv_smul_eq_iff.2 h, ← mul_smul, ← zpow_neg_one, ← zpow_add]
      congr 2
      ring
  have hroots : ∀ v, (fibreRoots q F (L v) : Set Γ) =
      {γ | ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, γ ^ n = γ₀ ^ j} := by
    intro v
    obtain ⟨s, w⟩ := v
    let C := φ '' fibredSolidTorusFiber p k (torusCover (s, w))
    have hC : C ∈ F := hfib _
    have hvC : q (L (s, w)) ∈ C :=
      ⟨_, self_mem_fibredSolidTorusFiber _, (hLv _).symm⟩
    ext γ
    constructor
    · rintro ⟨n, hn, C', hC', hy, hj⟩
      obtain rfl : C' = C := huniq C' hC' C hC _ hy hvC
      refine ⟨n, hn, ?_⟩
      obtain ⟨β, hβ⟩ := hj
      have hr : ∀ t, q (β t) ∈ range φ := fun t => image_subset_range φ _ (hβ t)
      let b : C(unitInterval, SolidTorus) := ⟨fun t => hφ.toHomeomorph.symm ⟨q (β t), hr t⟩,
        hφ.toHomeomorph.symm.continuous.comp ((hcov.continuous.comp β.continuous).subtype_mk _)⟩
      have hb : ∀ t, φ (b t) = q (β t) := fun t =>
        congrArg Subtype.val (hφ.toHomeomorph.apply_symm_apply ⟨q (β t), hr t⟩)
      have hb0 : Circle.exp s = (b 0).1 := by
        refine congrArg Prod.fst (hφ.injective ?_ : torusCover (s, w) = b 0)
        rw [hb, β.source, hLv]
      obtain ⟨r, hr₁, hr0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
        ⟨fun t => (b t).1, continuous_fst.comp b.continuous⟩ s hb0.symm
      let bl : unitInterval → ℝ × ClosedDisc := fun t => (r t, (b t).2)
      have hbl : ∀ t, torusCover (bl t) = b t := fun t =>
        Prod.ext (congrFun hr₁ t) rfl
      have hLb : (fun t => L (bl t)) = β := by
        refine hcov.eq_of_comp_eq
          (L.continuous.comp (r.continuous.prodMk (continuous_snd.comp b.continuous)))
          β.continuous (funext fun t => ?_) 0 ?_
        · simp only [Function.comp_apply, hLv, hbl, hb]
        · have hw : (b 0).2 = w := by
            refine congrArg Prod.snd (hφ.injective ?_ : b 0 = torusCover (s, w))
            rw [hb, β.source, hLv]
          simp only [bl, hr0, hw, β.source]
      have h1 : L (bl 1) = γ ^ n • L (s, w) := (congrFun hLb 1).trans β.target
      have hb1 : torusCover (bl 1) = torusCover (s, w) := by
        refine hφ.injective ?_
        rw [← hLv, ← hLv, h1, hq.map_smul]
      obtain ⟨hf, hw1⟩ := Prod.ext_iff.1 hb1
      obtain ⟨j, hjs⟩ := Circle.exp_eq_exp.1 hf
      refine ⟨j, IsCancelSMul.right_cancel _ _ (L (s, w)) ?_⟩
      rw [← h1, show bl 1 = (s + j * (2 * Real.pi), w) from Prod.ext hjs hw1, hint]
    · rintro ⟨n, hn, j, hj⟩
      refine ⟨n * k, Nat.mul_pos hn hk, C, hC, hvC, ?_⟩
      let line : ℝ → ℝ × ClosedDisc := fun θ =>
        (s + k * θ, rotateDisc (Circle.exp θ ^ (-p)) w)
      have hline : Continuous line :=
        (continuous_const.add (continuous_const.mul continuous_id)).prodMk
          (continuous_rotateDisc.comp
            (((continuous_zpow (-p)).comp Circle.exp.continuous).prodMk continuous_const))
      have hmem : ∀ θ, L (line θ) ∈ q ⁻¹' C := fun θ => by
        refine ⟨torusCover (line θ), mem_fibredSolidTorusFiber.2 ⟨Circle.exp θ, ?_, rfl⟩,
          (hLv _).symm⟩
        simp only [torusCover, line, Circle.exp_add]
        rw [mul_comm (Circle.exp s), ← Circle.exp_nsmul, nsmul_eq_mul]
      have h0 : line 0 = (s, w) := by simp [line, rotateDisc_one]
      have h1 : line (j * (2 * Real.pi)) = (s + ((j * k : ℤ) : ℝ) * (2 * Real.pi), w) := by
        simp only [line, Circle.exp_int_mul_two_pi, one_zpow, rotateDisc_one]
        push_cast
        congr 1
        ring
      have hend : L (line (j * (2 * Real.pi))) = γ ^ (n * k) • L (s, w) := by
        rw [h1, hint, zpow_mul, ← hj, zpow_natCast, ← pow_mul]
      have hp : IsPathConnected (range fun θ => L (line θ)) :=
        isPathConnected_range (L.continuous.comp hline)
      refine ((hp.joinedIn _ ⟨0, ?_⟩ _ ⟨_, hend⟩)).mono (range_subset_iff.2 hmem)
      exact congrArg L h0
  exact ⟨L, γ₀, s₀, rfl, hL0, hLv, hint, hroots⟩

/-- A fibred solid torus mapped into the base lifts along a regular covering; all roots on the
lifted torus agree, and the lift is a neighbourhood in the preimage. -/
theorem fibreRoots_locally_eq (hq : IsQuotientCoveringMap q Γ)
    (huniq : ∀ C ∈ F, ∀ C' ∈ F, ∀ z ∈ C, z ∈ C' → C = C') {x : X} {p : ℤ} {k : ℕ}
    {φ : SolidTorus → N} (hk : 0 < k) (hφ : IsEmbedding φ) (hx : q x ∈ range φ)
    (hA : range φ ∈ 𝓝[A] q x) (hfib : ∀ t, φ '' fibredSolidTorusFiber p k t ∈ F) :
    ∀ᶠ y in 𝓝[q ⁻¹' A] x, (fibreRoots q F y : Set Γ) = fibreRoots q F x := by
  have hcov := hq.isCoveringMap
  obtain ⟨⟨z₀, w₀⟩, hzw⟩ := hx
  obtain ⟨L, γ₀, s₀, hs₀, hL0, hLv, -, hroots⟩ := exists_lift_turn hq huniq hk hφ hzw hfib
  obtain rfl : Circle.exp s₀ = z₀ := congrArg Prod.fst hs₀
  -- near `x` every point of the preimage is on the lifted torus
  obtain ⟨e, hex, heq⟩ := hcov.isLocalHomeomorph x
  obtain ⟨d, hds, hd⟩ := isCoveringMap_torusCover_fst s₀
  have hev : ∀ᶠ y in 𝓝[q ⁻¹' A] x, y ∈ range L := by
    have h1 : ∀ᶠ y in 𝓝[q ⁻¹' A] x, q y ∈ range φ :=
      (hcov.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ h => h).eventually hA
    let back : range φ → ℝ × ClosedDisc := fun z =>
      (d.symm (hφ.toHomeomorph.symm z).1, (hφ.toHomeomorph.symm z).2)
    have hz : hφ.toHomeomorph.symm ⟨q x, ⟨_, hzw⟩⟩ = (Circle.exp s₀, w₀) :=
      hφ.toHomeomorph.symm_apply_eq.2 (Subtype.ext hzw.symm)
    have hback : back ⟨q x, ⟨_, hzw⟩⟩ = (s₀, w₀) := by
      simp only [back, hz, ← hd, d.left_inv hds]
    have hcont : ContinuousAt back ⟨q x, ⟨_, hzw⟩⟩ := by
      refine ContinuousAt.prodMk (ContinuousAt.comp ?_ ?_)
        (continuous_snd.comp hφ.toHomeomorph.symm.continuous).continuousAt
      · rw [hz]
        exact d.symm.continuousAt (by simpa [← hd] using d.map_source hds)
      · exact (continuous_fst.comp hφ.toHomeomorph.symm.continuous).continuousAt
    have hU : {z : range φ | (hφ.toHomeomorph.symm z).1 ∈ d.target ∧ L (back z) ∈ e.source} ∈
        𝓝 ⟨q x, ⟨_, hzw⟩⟩ := by
      refine inter_mem ?_ ?_
      · exact (continuous_fst.comp hφ.toHomeomorph.symm.continuous).continuousAt.preimage_mem_nhds
          (d.open_target.mem_nhds (by
            show (hφ.toHomeomorph.symm _).1 ∈ _
            rw [hz, ← hd]; exact d.map_source hds))
      · exact (L.continuous.continuousAt.comp hcont).preimage_mem_nhds
          (e.open_source.mem_nhds (by rw [Function.comp_apply, hback, hL0]; exact hex))
    obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
    filter_upwards [h1, nhdsWithin_le_nhds (hcov.continuous.continuousAt.preimage_mem_nhds hV),
      nhdsWithin_le_nhds (e.open_source.mem_nhds hex)] with y hy hyV hye
    obtain ⟨ht, hLe⟩ := hVU (show (⟨q y, hy⟩ : range φ) ∈ Subtype.val ⁻¹' V from hyV)
    refine ⟨back ⟨q y, hy⟩, e.injOn hLe hye ?_⟩
    rw [← heq, hLv]
    have hinv : torusCover (back ⟨q y, hy⟩) = hφ.toHomeomorph.symm ⟨q y, hy⟩ :=
      Prod.ext (by show Circle.exp (d.symm _) = _; rw [← hd, d.right_inv ht]) rfl
    rw [hinv]
    exact congrArg Subtype.val (hφ.toHomeomorph.apply_symm_apply ⟨q y, hy⟩)
  filter_upwards [hev] with y ⟨v, hv⟩
  rw [← hv, ← hL0, hroots, hroots]

/-- On a preconnected preimage the roots are the same at all points. -/
theorem fibreRoots_eq (hq : IsQuotientCoveringMap q Γ)
    (huniq : ∀ C ∈ F, ∀ C' ∈ F, ∀ z ∈ C, z ∈ C' → C = C')
    (htube : ∀ z ∈ A, ∃ (p : ℤ) (k : ℕ) (φ : SolidTorus → N), 0 < k ∧ IsEmbedding φ ∧
      z ∈ range φ ∧ range φ ∈ 𝓝[A] z ∧ ∀ t, φ '' fibredSolidTorusFiber p k t ∈ F)
    (hA : IsPreconnected (q ⁻¹' A)) {x y : X} (hx : q x ∈ A) (hy : q y ∈ A) :
    (fibreRoots q F x : Set Γ) = fibreRoots q F y := by
  have := isPreconnected_iff_preconnectedSpace.1 hA
  have h : IsLocallyConstant fun z : q ⁻¹' A => (fibreRoots q F z.1 : Set Γ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    obtain ⟨p, k, φ, hk, hφ, hzφ, hn, hfib⟩ := htube _ z.2
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact (fibreRoots_locally_eq hq huniq hk hφ hzφ hn hfib).comap _
  exact h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end Canon.SeifertCovering

end
