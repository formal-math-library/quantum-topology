/-
Boundary loops are unique up to order and conjugation.
-/
import Canon.Lemmas.Surface.StandardGenerators.Basic
import Canon.Lemmas.Surface.StandardGenerators.BoundedSigns
import Canon.Lemmas.Surface.StandardGenerators.DiscSign
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Uniqueness of the boundary loops

Two positive parametrisations of one boundary circle differ by a lift of degree one, because an
outward vector followed by either velocity is a positive basis. Hence two families of boundary
loops of an oriented surface agree up to order and conjugation in the fundamental group.

## Main results

* `Surface.IsPositiveBoundaryCircle.exists_lift_of_range_eq`: the change of parameter.
* `Surface.IsPositiveBoundaryCircle.isConj_of_range_eq`: loops round one circle are conjugate.
* `Surface.IsStandardGeneratorSystem.exists_perm_isConj_boundary`: uniqueness of boundary loops.
* `Surface.IsStandardGeneratorSystem.not_boundaryLoop_one_inv`: for positive genus and one
  circle neither the trivial loop nor the inverse loop is a boundary loop.
-/

open Set Function Filter Topology Module
open FundamentalGroup (Concat)
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Surface

/-- The further generator of a group with one relation of positive genus is not conjugate to
its inverse: some homomorphism sends it to an element of order three that is central in the
image. -/
theorem IsPresentedBySurfaceRelation.not_isConj_inv {π : Type*} [Group π] {g : ℕ} (hg : 0 < g)
    {a b : Fin g → π} {c : Fin 1 → π} (h : IsPresentedBySurfaceRelation a b c) :
    ¬ IsConj (c 0)⁻¹ (c 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  let p : Equiv.Perm (ZMod 3 × ZMod 3) :=
    ⟨fun v => (v.1 + 1, v.2), fun v => (v.1 - 1, v.2), fun v => by simp, fun v => by simp⟩
  let q : Equiv.Perm (ZMod 3 × ZMod 3) :=
    ⟨fun v => (v.1, v.2 + v.1), fun v => (v.1, v.2 - v.1), fun v => by simp, fun v => by simp⟩
  let z : Equiv.Perm (ZMod 3 × ZMod 3) := (⁅p, q⁆)⁻¹
  let A : Fin (k + 1) → Equiv.Perm (ZMod 3 × ZMod 3) := fun i => if i = 0 then p else 1
  let B : Fin (k + 1) → Equiv.Perm (ZMod 3 × ZMod 3) := fun i => if i = 0 then q else 1
  obtain ⟨f, hf⟩ := h.exists_hom (A := A) (B := B) (C := fun _ => z)
    (by simp [A, B, z, List.ofFn_succ, Fin.succ_ne_zero, -commutatorElement_inv])
  have hp : Commute z p := by rw [commute_iff_eq]; decide
  have hq : Commute z q := by rw [commute_iff_eq]; decide
  have hcomm : ∀ u, Commute z (f u) := fun u => by
    obtain ⟨w, rfl⟩ := h.1 u
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      rw [FreeGroup.lift_apply_of, hf]
      rcases i with (i | i) | i
      · show Commute z (if i = 0 then p else 1)
        split_ifs
        exacts [hp, Commute.one_right z]
      · show Commute z (if i = 0 then q else 1)
        split_ifs
        exacts [hq, Commute.one_right z]
      · exact Commute.refl z
    | inv_of i hi => simpa using hi.inv_right
    | mul u v hu hv => simpa using hu.mul_right hv
  intro hconj
  obtain ⟨u, hu⟩ := isConj_iff.1 hconj
  have hfu := congrArg f hu
  rw [map_mul, map_mul, map_inv, map_inv, show f (c 0) = z from hf (Sum.inr 0),
    ← ((hcomm u).inv_left).eq, mul_inv_cancel_right] at hfu
  exact (by decide : z⁻¹ ≠ z) hfu

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {γ γ' : ℝ → S}

/-- A boundary circle passes through a point once in each period. -/
theorem IsPositiveBoundaryCircle.exists_int_of_eq (h : IsPositiveBoundaryCircle o γ) {s t : ℝ}
    (he : γ s = γ t) : ∃ k : ℤ, s - t = k := by
  refine Int.fract_eq_fract.1 (h.2.2.1 ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ?_)
  have hper : ∀ u : ℝ, γ (Int.fract u) = γ u := fun u => by
    rw [← Int.self_sub_floor]
    simpa using h.2.1.sub_int_mul_eq ⌊u⌋ (x := u)
  rw [hper, hper, he]

/-- A positive boundary circle with a moved starting point is one again. -/
theorem IsPositiveBoundaryCircle.shift (h : IsPositiveBoundaryCircle o γ) (t₀ : ℝ) :
    IsPositiveBoundaryCircle o fun t => γ (t + t₀) := by
  have hadd : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => t + t₀ :=
    (contDiff_id.add contDiff_const).contMDiff
  have hmem : γ t₀ ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (γ 0) :=
    h.2.2.2.2.1 ▸ mem_range_self t₀
  refine ⟨h.1.comp hadd, fun t => ?_, fun s hs t ht he => ?_, ?_, ?_, fun t => ?_⟩
  · show γ (t + 1 + t₀) = γ (t + t₀)
    rw [add_right_comm]
    exact h.2.1 _
  · obtain ⟨k, hk⟩ := h.exists_int_of_eq he
    have h1 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.1, ht.2]
    have hk0 : k = 0 := le_antisymm (by exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast h1))
      (Int.add_one_le_iff.2 (Int.cast_lt.1 h2))
    rw [hk0] at hk
    push_cast at hk
    linarith
  · show γ (0 + t₀) ∈ _
    rw [zero_add]
    exact connectedComponentIn_subset _ _ hmem
  · show range (fun t => γ (t + t₀)) = _
    beta_reduce
    rw [zero_add, ← connectedComponentIn_eq hmem,
      show range (fun t => γ (t + t₀)) = range γ from
        (Equiv.addRight t₀).surjective.range_comp γ]
    exact h.2.2.2.2.1
  · have hd : mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => γ (t + t₀)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ) (𝓡∂ 2) γ (t + t₀) (1 : ℝ) := by
      have hd' := ((hasFDerivAt_id (𝕜 := ℝ) t).add_const t₀).hasMFDerivAt
      have hc := ((h.1.mdifferentiableAt (x := t + t₀) (by simp)).hasMFDerivAt.comp t hd').mfderiv
      exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) hc
    obtain ⟨e, he0, he1, heo⟩ := h.2.2.2.2.2 (t + t₀)
    exact ⟨e, he0, he1.trans hd.symm, heo⟩

/-- Two positive boundary circles through a point move in the same direction there. -/
theorem IsPositiveBoundaryCircle.eventually_pos (h : IsPositiveBoundaryCircle o γ)
    (h' : IsPositiveBoundaryCircle o γ') {ψ : ℝ → ℝ} (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0 = 0)
    (he : ∀ t, γ' t = γ (ψ t)) : ∀ᶠ t in 𝓝[>] 0, 0 < ψ t := by
  have h00 : γ' 0 = γ 0 := by rw [he, hψ0]
  obtain ⟨v, hv, hvs⟩ := exists_hasDerivAt_positiveBoundaryCircle h
  obtain ⟨v', hv', hvs'⟩ := exists_hasDerivAt_positiveBoundaryCircle h'
  rw [h00] at hv' hvs'
  set c := -o.sign (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation) (γ 0)
  let f : (ℝ → S) → ℝ → ℝ := fun δ t => c * extChartAt (𝓡∂ 2) (γ 0) (δ t) 1
  have hf : ∀ (δ : ℝ → S) (w : EuclideanSpace ℝ (Fin 2)),
      HasDerivAt (fun t => extChartAt (𝓡∂ 2) (γ 0) (δ t)) w 0 →
      0 < c * w 1 → ∀ᶠ s in 𝓝 (0 : ℝ),
        (0 < s → f δ 0 < f δ s) ∧ (s < 0 → f δ s < f δ 0) := by
    intro δ w hw hpos
    have hd : HasDerivAt (f δ) (c * w 1) 0 :=
      (((EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt).comp_hasDerivAt 0 hw).const_mul c
    have he := eventually_nhdsWithin_iff.1
      ((hasDerivAt_iff_tendsto_slope.1 hd).eventually (eventually_gt_nhds hpos))
    filter_upwards [he] with s hs
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have := hs h0.ne'
      rw [slope_def_field, sub_zero] at this
      linarith [(div_pos_iff_of_pos_right h0).1 this]
    · have := hs h0.ne
      rw [slope_def_field, sub_zero] at this
      rcases div_pos_iff.1 this with ⟨-, h1⟩ | ⟨h1, -⟩ <;> linarith
  have h1 := hf γ v hv (by linarith [hvs])
  have h2 := hf γ' v' hv' (by linarith [hvs'])
  have h3 := (show Tendsto ψ (𝓝 0) (𝓝 0) by simpa only [hψ0] using hψ.tendsto).eventually h1
  filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3, self_mem_nhdsWithin]
    with t ht2 ht3 ht
  have hlt := ht2.1 ht
  have hft : f γ' t = f γ (ψ t) := by simp only [f, he t]
  have hf0 : f γ' 0 = f γ 0 := by simp only [f, h00]
  rcases lt_trichotomy (ψ t) 0 with hn | hz | hp
  · linarith [ht3.2 hn]
  · rw [hz] at hft
    linarith
  · exact hp

/-- **Two positive parametrisations of one boundary circle differ by a lift of degree one.** -/
theorem IsPositiveBoundaryCircle.exists_lift_of_range_eq [T2Space S]
    (h : IsPositiveBoundaryCircle o γ) (h' : IsPositiveBoundaryCircle o γ')
    (hr : range γ' = range γ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 1 = φ 0 + 1 ∧ ∀ t, γ' t = γ (φ t) := by
  obtain ⟨t₀, ht₀⟩ : γ' 0 ∈ range γ := hr ▸ mem_range_self 0
  let γ₀ : ℝ → S := fun t => γ (t + t₀)
  have h₀ : IsPositiveBoundaryCircle o γ₀ := h.shift t₀
  have hr₀ : range γ₀ = range γ := (Equiv.addRight t₀).surjective.range_comp γ
  let L : AddCircle (1 : ℝ) → S := h₀.2.1.lift
  have hL : Continuous L :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 h₀.1.continuous
  have hLi : Injective L := by
    intro a b hab
    induction a using QuotientAddGroup.induction_on with
    | H s =>
    induction b using QuotientAddGroup.induction_on with
    | H t =>
    obtain ⟨k, hk⟩ := h₀.exists_int_of_eq hab
    exact (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp [hk]⟩)
  have hmem : ∀ t, γ' t ∈ range L := fun t => by
    obtain ⟨s, hs⟩ : γ' t ∈ range γ₀ := hr₀ ▸ hr ▸ mem_range_self t
    exact ⟨s, hs⟩
  let E := (hL.isClosedEmbedding hLi).isEmbedding.toHomeomorph
  let u : C(ℝ, AddCircle (1 : ℝ)) := ⟨fun t => E.symm ⟨γ' t, hmem t⟩,
    E.symm.continuous.comp (h'.1.continuous.subtype_mk hmem)⟩
  have hu : ∀ t, L (u t) = γ' t := fun t => congrArg Subtype.val (E.apply_symm_apply ⟨γ' t, hmem t⟩)
  have hbase : ((0 : ℝ) : AddCircle (1 : ℝ)) = u 0 := hLi <| by
    rw [hu]
    show γ (0 + t₀) = γ' 0
    rw [zero_add, ht₀]
  obtain ⟨Φ, ⟨hΦ0, hΦ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    u 0 0 hbase
  have hΦt : ∀ t, γ' t = γ₀ (Φ t) := fun t => by
    rw [← hu t, ← congrFun hΦ t]
    rfl
  -- an integer value is taken only at integers
  have hint : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, Φ s ≠ k := fun s hs k hk => by
    have h1 : γ' s = γ' 0 := by
      rw [hΦt, hΦt, hk, hΦ0]
      simpa using h₀.2.1.int_mul_eq k
    exact hs.1.ne' (h'.2.2.1 ⟨hs.1.le, hs.2⟩ ⟨le_rfl, one_pos⟩ h1)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Φ 1 = k := by
    have h1 : γ₀ (Φ 1) = γ₀ 0 := by
      rw [← hΦt, ← hΦ0, ← hΦt, show γ' 1 = γ' 0 by simpa using h'.2.1 0]
    simpa using h₀.exists_int_of_eq h1
  obtain ⟨t, ht0, htI⟩ := ((h₀.eventually_pos h' Φ.continuous.continuousAt hΦ0 hΦt).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hivt : ∀ a b, a ≤ b → ∀ y ∈ uIcc (Φ a) (Φ b), ∃ s ∈ Icc a b, Φ s = y :=
    fun a b hab y hy => by
      obtain ⟨s, hs, hsy⟩ := intermediate_value_uIcc Φ.continuous.continuousOn hy
      exact ⟨s, uIcc_of_le hab ▸ hs, hsy⟩
  have ht1 : Φ t < 1 := by
    by_contra hge
    obtain ⟨s, hs, hs1⟩ := hivt 0 t htI.1.le 1 (mem_uIcc.2 (Or.inl
      ⟨by rw [hΦ0]; norm_num, not_lt.1 hge⟩))
    refine hint s ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, hs.2.trans_lt htI.2⟩ 1 (by simpa using hs1)
    rw [← h0, hΦ0] at hs1
    exact one_ne_zero hs1.symm
  have hk1 : k = 1 := by
    rcases lt_trichotomy k 0 with hk' | hk' | hk'
    · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hk'
      obtain ⟨s, hs, hs1⟩ := hivt t 1 htI.2.le 0 (mem_uIcc.2 (Or.inr
        ⟨by rw [hk]; linarith, ht0.le⟩))
      refine absurd (by simpa using hs1) (hint s ⟨htI.1.trans_le hs.1,
        lt_of_le_of_ne hs.2 fun h1 => ?_⟩ 0)
      rw [h1, hk] at hs1
      linarith
    · rw [hk', Int.cast_zero] at hk
      obtain ⟨s₁, hs₁, e₁⟩ := hivt 0 t htI.1.le (Φ t / 2) (mem_uIcc.2 (Or.inl
        ⟨by rw [hΦ0]; linarith, by linarith⟩))
      obtain ⟨s₂, hs₂, e₂⟩ := hivt t 1 htI.2.le (Φ t / 2) (mem_uIcc.2 (Or.inr
        ⟨by rw [hk]; linarith, by linarith⟩))
      have hs : s₁ = s₂ := h'.2.2.1 ⟨hs₁.1, hs₁.2.trans_lt htI.2⟩
        ⟨htI.1.le.trans hs₂.1, lt_of_le_of_ne hs₂.2 fun h1 => by
          rw [h1, hk] at e₂; linarith⟩ (by rw [hΦt, hΦt, e₁, e₂])
      have hst : s₁ = t := le_antisymm hs₁.2 (hs ▸ hs₂.1)
      rw [hst] at e₁
      linarith
    · by_contra hne
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
      obtain ⟨s, hs, hs1⟩ := hivt t 1 htI.2.le 1 (mem_uIcc.2 (Or.inl
        ⟨ht1.le, by rw [hk]; linarith⟩))
      refine hint s ⟨htI.1.trans_le hs.1, lt_of_le_of_ne hs.2 fun h1 => ?_⟩ 1 (by simpa using hs1)
      rw [h1, hk] at hs1
      linarith
  refine ⟨fun t => Φ t + t₀, Φ.continuous.add continuous_const, ?_, hΦt⟩
  show Φ 1 + t₀ = Φ 0 + t₀ + 1
  rw [hk, hk1, hΦ0]
  push_cast
  ring

/-- **Loops round one positively oriented boundary circle are conjugate.** -/
theorem IsPositiveBoundaryCircle.isConj_of_range_eq [T2Space S]
    (h : IsPositiveBoundaryCircle o γ) (h' : IsPositiveBoundaryCircle o γ')
    (hr : range γ' = range γ) {x : S} {p : Path x (γ 0)} {l : Path (γ 0) (γ 0)}
    {p' : Path x (γ' 0)} {l' : Path (γ' 0) (γ' 0)} (hl : ∀ t : unitInterval, l t = γ t)
    (hl' : ∀ t : unitInterval, l' t = γ' t) :
    IsConj (Concat.mk (p'.trans (l'.trans p'.symm))) (Concat.mk (p.trans (l.trans p.symm))) := by
  obtain ⟨φ, hφ, hφ1, he⟩ := h.exists_lift_of_range_eq h' hr
  let t₀ := φ 0
  have hper : ∀ s, γ (s + 1) = γ s := h.2.1
  let A : Path t₀ (t₀ + 1) := ⟨⟨fun s => φ s, hφ.comp continuous_subtype_val⟩, by simp [t₀],
    by simpa using hφ1⟩
  let Q₀ : Path (0 : ℝ) t₀ := ⟨⟨fun s => (s : ℝ) * t₀, by fun_prop⟩, by simp, by simp⟩
  let U : Path (0 : ℝ) 1 := ⟨⟨fun s => (s : ℝ), by fun_prop⟩, by simp, by simp⟩
  let Q₁ : Path (1 : ℝ) (t₀ + 1) := ⟨⟨fun s => (s : ℝ) * t₀ + 1, by fun_prop⟩, by simp, by simp⟩
  let q : Path (γ 0) (γ' 0) := (Q₀.map h.1.continuous).cast rfl (he 0)
  have key : l'.Homotopic (q.symm.trans (l.trans q)) := by
    have H : (A.map h.1.continuous).Homotopic
        ((Q₀.symm.trans (U.trans Q₁)).map h.1.continuous) :=
      (SimplyConnectedSpace.paths_homotopic A _).map ⟨γ, h.1.continuous⟩
    have e0 : γ' 0 = γ t₀ := he 0
    have e1 : γ' 0 = γ (t₀ + 1) := (he 0).trans (hper t₀).symm
    have hA : l' = (A.map h.1.continuous).cast e0 e1 :=
      Path.ext (funext fun s => (hl' s).trans (he s))
    have hR : q.symm.trans (l.trans q) =
        ((Q₀.symm.trans (U.trans Q₁)).map h.1.continuous).cast e0 e1 := by
      refine Path.ext (funext fun s => ?_)
      simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs
      · rfl
      · exact hl _
      · exact (hper _).symm
    rw [hA, hR]
    exact H
  refine isConj_iff.2 ⟨Concat.mk (p.trans (q.trans p'.symm)), ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  simp only [FundamentalGroup.Concat.mk_mul_mk]
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
  have hcancel' : ∀ {a b d : S} (u : Path.Homotopic.Quotient a b) (w : Path.Homotopic.Quotient a d),
      u.trans (u.symm.trans w) = w := fun u w => by
    simp [← Path.Homotopic.Quotient.trans_assoc]
  have hcancel : ∀ {a b d : S} (u : Path.Homotopic.Quotient a b) (w : Path.Homotopic.Quotient b d),
      u.symm.trans (u.trans w) = w := fun u w => by
    simp [← Path.Homotopic.Quotient.trans_assoc]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.eq.2 key, Path.Homotopic.Quotient.trans_assoc, hcancel', hcancel]

namespace IsStandardGeneratorSystem

variable [T2Space S] {x : S} {g r : ℕ} {a b : Fin g → Concat S x}

/-- **Boundary loops are unique up to order and conjugation.** -/
theorem exists_perm_isConj_boundary {c m : Fin r → Concat S x}
    (h : IsStandardGeneratorSystem o x a b c)
    (hl : ∃ γ : Fin r → ℝ → S, (∀ j, IsPositiveBoundaryCircle o (γ j)) ∧
      (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, ∃ (p : Path x (γ j 0)) (q : Path (γ j 0) (γ j 0)),
        (∀ t : unitInterval, q t = γ j t) ∧
          m j = Concat.mk (p.trans (q.trans p.symm))) :
    ∃ s : Equiv.Perm (Fin r), ∀ j, IsConj (m j) (c (s j)) := by
  obtain ⟨γ', hγ', hd', -, hloop'⟩ := hl
  obtain ⟨γ, hγ, -, hU, hloop⟩ := h.exists_boundaryLoops
  have hex : ∀ j, ∃ i, range (γ' j) = range (γ i) := fun j => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.ge (hγ' j).2.2.2.1)
    refine ⟨i, ?_⟩
    rw [(hγ' j).2.2.2.2.1, (hγ i).2.2.2.2.1]
    exact (connectedComponentIn_eq ((hγ i).2.2.2.2.1 ▸ hi)).symm
  choose s hs using hex
  have hinj : Injective s := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hd' hne) (mem_range_self 0)
      (by rw [hs j, ← hij, ← hs i]; exact mem_range_self 0)
  refine ⟨Equiv.ofBijective s ⟨hinj, Finite.surjective_of_injective hinj⟩, fun j => ?_⟩
  obtain ⟨p', l', hl', hlj⟩ := hloop' j
  obtain ⟨p, l, hl, hcj⟩ := hloop (s j)
  show IsConj (m j) (c (s j))
  rw [hlj, hcj]
  exact (hγ (s j)).isConj_of_range_eq (hγ' j) (hs j) hl hl'

/-- For positive genus and one circle neither the trivial loop nor the inverse of the boundary
loop goes positively round the boundary. -/
theorem not_boundaryLoop_one_inv (hg : 0 < g) {c : Fin 1 → Concat S x}
    (h : IsStandardGeneratorSystem o x a b c) {w : Concat S x} (hw : w = 1 ∨ w = (c 0)⁻¹) :
    ¬ ∃ γ : Fin 1 → ℝ → S, (∀ j, IsPositiveBoundaryCircle o (γ j)) ∧
      (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, ∃ (p : Path x (γ j 0)) (q : Path (γ j 0) (γ j 0)),
        (∀ t : unitInterval, q t = γ j t) ∧
          w = Concat.mk (p.trans (q.trans p.symm)) := fun hl => by
  obtain ⟨s, hs⟩ := h.exists_perm_isConj_boundary (m := fun _ => w) hl
  have h0 : IsConj w (c 0) := by simpa [Subsingleton.elim (s 0) 0] using hs 0
  rcases hw with rfl | rfl
  · exact (isStandardGeneratorSystem_bounded_sign o x hg h).2.1 (isConj_one_right.1 h0)
  · exact h.isPresentedBySurfaceRelation.not_isConj_inv hg h0

end IsStandardGeneratorSystem

end Surface

end
