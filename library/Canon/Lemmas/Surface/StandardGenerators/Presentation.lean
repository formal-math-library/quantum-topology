/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Surface.BoundaryGluing.Presentation
import Canon.Lemmas.Surface.StandardGenerators.LonePath
import Canon.Lemmas.Surface.StandardGenerators.SimpleCurves
import Canon.Lemmas.Surface.TypeCompact

/-!
# Standard generators of a compact surface with boundary circles

The fundamental group, in the order of concatenation, of a compact orientable surface of genus
`g` with boundary circles `γ₀, …, γ_{n-1}` is presented by generators `aᵢ`, `bᵢ`, `cₖ` and the
relator `[a₀, b₀] ⋯ [a_{g-1}, b_{g-1}] c₀ ⋯ c_{n-1}`, in such a way that `cₖ` is a loop that goes
to the circle `γₖ`, once around it in one of the two directions, and back the same way.

## Main statements

* `Surface.IsOfType.exists_standardCurves`: the presentation, with generators that come from simple
  curves with only their ends in common.
* `Surface.IsOfType.exists_standardGenerators`: the presentation.
-/

open Set Function Metric MulOpposite Topology

noncomputable section

namespace Surface

namespace BandModel

/-- The disc with crossed and lone bands is compact. -/
theorem isCompact_loneCarrier (g n : ℕ) : IsCompact (loneCarrier g n) :=
  (isCompact_range disc.continuous).union
    (isCompact_iUnion fun x => isCompact_range (loneBand g n x).continuous)

end BandModel

open BandModel

/-- The loop along a composite path, around a loop and back is the loop along the first path, around
the loop along the second one, and back. -/
theorem concatMk_trans_trans_symm {X : Type*} [TopologicalSpace X] {x y z : X} (q : Path x y)
    (p : Path y z) (l : Path z z) :
    FundamentalGroup.Concat.mk ((q.trans p).trans (l.trans (q.trans p).symm)) =
      .mk (q.trans ((p.trans (l.trans p.symm)).trans q.symm)) := by
  have h1 : (FundamentalGroup.fundamentalGroupMulEquivOfPath (q.trans p)).symm
      (FundamentalGroup.fromPath (.mk l)) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
          (FundamentalGroup.fromPath (.mk l))) := by
    rw [MulEquiv.symm_apply_eq, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact congrArg op h1

/-- The loop along a path to a free loop, once around it, and back, represents the free loop. -/
theorem representsLoop_of_forall_eq {X : Type*} [TopologicalSpace X] {x z : X} (p : Path x z)
    {l : Path z z} {d : C(Circle, X)}
    (hl : ∀ t : unitInterval, l t = d (Circle.exp (2 * Real.pi * t))) :
    FundamentalGroup.RepresentsLoop
      (unop (FundamentalGroup.Concat.mk (p.trans (l.trans p.symm)))) d := by
  obtain rfl : z = d 1 := by simpa using hl 0
  obtain rfl : l = FundamentalGroup.circleLoop d := Path.ext (funext hl)
  have h : unop (FundamentalGroup.Concat.mk
      (p.trans ((FundamentalGroup.circleLoop d).trans p.symm))) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
        (FundamentalGroup.circleClass d) := rfl
  exact ⟨p, h ▸ MulEquiv.apply_symm_apply _ _⟩

/-- **Standard generators of a surface with boundary, from simple curves.**  Let `S` be a surface of
type `(g, n, 0)` with `g + n > 0` and let `γ k`, `k < n`, parametrise its boundary circles.  From a
point `y` run simple loops `α` and simple arcs `p k` to the points `γ k 1`, no two of which have
more than their ends in common, and which meet the boundary only where the arcs end.  Along a path
`q` to `y`, the loops and the loops that go along `p k` to `γ k`, once around it in one of the two
directions, given by the sign `ε k`, and back the same way, are generators `aᵢ`, `bᵢ`, `cₖ` of the
fundamental group, in the order of concatenation, that present it with the relator
`[a₀, b₀] ⋯ [a_{g-1}, b_{g-1}] c₀ ⋯ c_{n-1}`.  The signs are read on one embedded closed disc `j`:
near an angle `θ` its unit circle, run counterclockwise, runs along `γ k` with speed a positive
multiple of `-ε k`. -/
theorem IsOfType.exists_standardCurves {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (hG : 0 < g + n) {γ : Fin n → C(Circle, S)}
    (hγi : ∀ k, Injective (γ k)) (hγb : ∀ k z, ¬ IsPlanarAt (γ k z))
    (hγd : Pairwise fun j k => Disjoint (range (γ j)) (range (γ k))) (x : S) :
    ∃ (e : FundamentalGroup.Concat S x ≃* PresentedGroup {boundedRelator g n})
      (ε : Fin n → ℤˣ) (j : ℂ → S) (y : S) (q : Path x y) (α : Fin g ⊕ Fin g → Path y y)
      (p : ∀ k, Path y (γ k 1)),
      (∀ i, e (.mk (q.trans ((α i).trans q.symm))) = PresentedGroup.of (Sum.inl i)) ∧
      (∀ k, ∃ l : Path (γ k 1) (γ k 1),
        (∀ t : unitInterval, l t = γ k (Circle.exp (2 * Real.pi * t) ^ ((ε k : ℤˣ) : ℤ))) ∧
        e (.mk ((q.trans (p k)).trans (l.trans (q.trans (p k)).symm))) =
          PresentedGroup.of (Sum.inr k)) ∧
      (∀ τ, τ = Sum.elim (fun i s => α i s) (fun k s => p k s) →
        (∀ a b s t, τ a s = τ b t → a = b ∧ s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
        ∀ a s k, τ a s ∈ range (γ k) → a.isRight ∧ s = 1) ∧
      ContinuousOn j (closedBall 0 1) ∧ InjOn j (closedBall 0 1) ∧
      ∀ k, ∃ θ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ t : ℝ, |t| < r →
        j (Circle.exp (θ + t)) =
          γ k (Circle.exp (2 * Real.pi * (-(((ε k : ℤˣ) : ℤ) : ℝ) * c * t))) := by
  classical
  obtain ⟨Q, _, _, _, inc₀, cap₀, Φ, ε, δ, hinc₀, hcap₀, hrange₀, hout₀, hhole, hΦ⟩ :=
    BandModel.exists_loneModel hG hS (γ := fun k => γ k) (fun k => (γ k).continuous) hγi hγb hγd
  have : T2Space S := Φ.symm.t2Space
  have : CompactSpace S := Φ.symm.compactSpace
  have : CompactSpace ↥(loneCarrier g n) :=
    isCompact_iff_compactSpace.1 (isCompact_loneCarrier g n)
  have : PathConnectedSpace ↥(loneCarrier g n) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_loneCarrier g n)
  -- the model lies in the surface
  let inc : C(↥(loneCarrier g n), S) := (Φ.symm : C(Q, S)).comp inc₀
  let cap : EuclideanSpace ℝ (Fin 2) → S := Φ.symm ∘ cap₀
  have hinc : Injective inc := Φ.symm.injective.comp hinc₀
  have hcap : IsOpenEmbedding cap := Φ.symm.isOpenEmbedding.comp hcap₀
  have hrange : range inc = (cap '' ball 0 1)ᶜ := by
    rw [show range inc = Φ.symm '' range inc₀ from range_comp Φ.symm inc₀, hrange₀,
      image_compl_eq Φ.symm.bijective, image_comp]
  have hout : ∀ (i : ℕ) (hi : i < (outerChain g n).length) (s : unitInterval)
      (hs : (outerChain g n)[i] s ∈ loneCarrier g n),
      inc ⟨(outerChain g n)[i] s, hs⟩ = cap (circlePlane
        (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / (outerChain g n).length))) :=
    fun i hi s hs => congrArg Φ.symm (hout₀ i hi s hs)
  have hγδ : ∀ k z, γ k z = inc (δ k (z ^ ((ε k : ℤˣ) : ℤ))) := fun k z =>
    (Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm (hΦ k z))
  have hemb : IsEmbedding inc := (inc.continuous.isClosedEmbedding hinc).isEmbedding
  -- the circle along which the disc is glued
  have hmem : ∀ z : Circle, cap (circlePlane z) ∈ range inc := by
    intro z
    rw [hrange]
    rintro ⟨v, hv, hvz⟩
    rw [hcap.injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  let c : C(Circle, ↥(loneCarrier g n)) :=
    ⟨fun z => hemb.toHomeomorph.symm ⟨cap (circlePlane z), hmem z⟩,
      hemb.toHomeomorph.symm.continuous.comp
        ((hcap.continuous.comp continuous_circlePlane).subtype_mk _)⟩
  have hc : ∀ z, inc (c z) = cap (circlePlane z) := fun z => by
    have h := hemb.toHomeomorph.apply_symm_apply ⟨cap (circlePlane z), hmem z⟩
    exact congrArg Subtype.val h
  have hmk := isMarked_loneCarrier_outerChain (g := g) (n := n) hG
  have hcl : ∀ (i : ℕ) (hi : i < (outerChain g n).length) (s : unitInterval),
      (c (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / (outerChain g n).length)) : ℂ × ℝ) =
        (outerChain g n)[i] s := by
    intro i hi s
    have hs : (outerChain g n)[i] s ∈ loneCarrier g n :=
      hmk.subset _ (List.getElem_mem hi) ⟨s, rfl⟩
    exact congrArg Subtype.val (hinc ((hc _).trans (hout i hi s hs).symm) :
      c _ = ⟨(outerChain g n)[i] s, hs⟩)
  -- the base point lies on the disc
  have hbase : (c 1 : ℂ × ℝ) ∈ range disc := by
    have hlen : 0 < (outerChain g n).length :=
      lt_of_lt_of_le two_pos hmk.isClosedChain.two_le
    have h1 := hcl 0 hlen 0
    simp only [Nat.cast_zero, Icc.coe_zero, add_zero, mul_zero, zero_div, Circle.exp_zero] at h1
    rw [h1]
    exact outerChain_apply_zero_mem _ (List.getElem_mem hlen)
  obtain ⟨ψ, Ψ, hmul, hhom, hdisc, hψ, hband, hW, hδval⟩ := exists_pathValue_loneCarrier g n hbase
  have hψc : ψ (FundamentalGroup.Concat.mk (FundamentalGroup.circleLoop c)) =
      boundedRelator g n := (hψ _).trans (hW hG c hcl)
  -- filling the disc
  let J : FundamentalGroup.Concat ↥(loneCarrier g n) (c 1) →*
      FundamentalGroup.Concat S (inc (c 1)) := MonoidHom.op (FundamentalGroup.map inc (c 1))
  have hfill := existsUnique_monoidHom_of_compl_disc cap hcap inc hemb hrange c hc
    (FundamentalGroup.circleLoop c) fun _ => rfl
  have hkill : J (FundamentalGroup.Concat.mk (FundamentalGroup.circleLoop c)) = 1 :=
    congrArg op (existsUnique_monoidHom_of_compl_disc.{_, _, 0} cap hcap inc hemb hrange c hc
      (FundamentalGroup.circleLoop c) fun _ => rfl).1
  obtain ⟨e₀, he₀⟩ : ∃ e : FundamentalGroup.Concat S (inc (c 1)) ≃*
      PresentedGroup {boundedRelator g n},
      ∀ a, e (J a) = PresentedGroup.mk {boundedRelator g n} (ψ a) :=
    hψc ▸ exists_mulEquiv_presentedGroup_of_existsUnique ψ J
      (FundamentalGroup.Concat.mk (FundamentalGroup.circleLoop c)) hkill
      (fun f hf => by
        let f' : FundamentalGroup ↥(loneCarrier g n) (c 1) →*
            (PresentedGroup {ψ (FundamentalGroup.Concat.mk (FundamentalGroup.circleLoop c))})ᵐᵒᵖ :=
          MonoidHom.op.symm ((MulEquiv.opOp _).toMonoidHom.comp f)
        obtain ⟨Ψ', hΨ', -⟩ := hfill.2 f' (congrArg op hf)
        refine ⟨(MulEquiv.opOp _).symm.toMonoidHom.comp (MonoidHom.op Ψ'), ?_⟩
        refine MonoidHom.ext fun l => ?_
        exact congrArg unop (DFunLike.congr_fun hΨ' (unop l)))
      (fun Ψ₁ Ψ₂ h => by
        have h' : (MonoidHom.op.symm Ψ₁).comp (FundamentalGroup.map inc (c 1)) =
            (MonoidHom.op.symm Ψ₂).comp (FundamentalGroup.map inc (c 1)) :=
          MonoidHom.ext fun l => congrArg unop (DFunLike.congr_fun h (op l))
        refine MonoidHom.op.symm.injective (((existsUnique_monoidHom_of_compl_disc cap hcap inc
          hemb hrange c hc (FundamentalGroup.circleLoop c) fun _ => rfl).2 _ ?_).unique h' rfl)
        exact (congrArg (fun w => (MonoidHom.op.symm Ψ₂) w) (congrArg unop hkill)).trans
          (map_one _))
  -- the circles of the lone bands
  have hδc : ∀ k, Continuous (δ k) := fun k => by
    refine hemb.continuous_iff.2 (((γ k).continuous.comp
      (continuous_zpow ((ε k : ℤˣ) : ℤ))).congr fun z => ?_)
    show γ k (z ^ ((ε k : ℤˣ) : ℤ)) = inc (δ k z)
    rw [hγδ, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  let d : Fin n → C(Circle, ↥(loneCarrier g n)) := fun k => ⟨δ k, hδc k⟩
  have hd : ∀ k, Ψ _ _ (FundamentalGroup.circleLoop (d k)) = (FreeGroup.of (Sum.inr k))⁻¹ :=
    fun k => hδval k (d k) fun j hj s => by
      simp only [length_holeChain8, Nat.cast_ofNat]
      exact hhole k j (by rwa [length_holeChain8] at hj) s
  have hw : ∀ k : Fin n, (d k 1 : ℂ × ℝ) =
      ((Circle.exp (step (g + n) * (8 * (g + k) + 5 / 2)) : ℂ), 0) := fun k => by
    have h1 := hhole k 0 (by norm_num) 0
    simp only [Nat.cast_zero, Icc.coe_zero, add_zero, mul_zero, zero_div, Circle.exp_zero] at h1
    refine h1.trans ?_
    simp only [holeChain8, List.cons_append, List.getElem_cons_zero]
    show ((Circle.exp _ : ℂ), (0 : ℝ)) = _
    congr 3
    simp
  have hdrange : ∀ k z, (δ k z : ℂ × ℝ) ∈ ⋃ d ∈ holeChain8 (g + n) (Fin.natAdd g k), range d := by
    intro k z
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨a, ha, s, rfl⟩ := exists_subInterval_eq (m := 8) (by norm_num) t
    rw [coe_subInterval, ← mul_div_assoc]
    exact mem_iUnion₂.2 ⟨_, List.getElem_mem (by rwa [length_holeChain8]), s, (hhole k a ha s).symm⟩
  obtain ⟨o, b, b', ρ, m, ρ', p', ho, hρ, hρ', hp', hmH, hmV, hsimple⟩ :=
    exists_simpleCurves g n (fun k => d k 1) hw
  -- a path on the disc to the common point of the curves
  obtain ⟨r₀, hr₀⟩ := (isSimplyConnected_range_disc.isPathConnected.joinedIn _ hbase _ ho :
    JoinedIn (range disc) (c 1 : ℂ × ℝ) o)
  let r : Path (c 1) o :=
    { toFun := fun t => ⟨r₀ t, Or.inl (hr₀ t)⟩
      continuous_toFun := r₀.continuous.subtype_mk _
      source' := Subtype.ext r₀.source
      target' := Subtype.ext r₀.target }
  have : PathConnectedSpace S := by
    rw [pathConnectedSpace_iff_univ]
    have h1 : IsPathConnected (cap '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
        ⟨0, mem_closedBall_self zero_le_one⟩).image hcap.continuous
    have h2 := (isPathConnected_range inc.continuous).union h1 ⟨cap (circlePlane 1), hmem 1,
      circlePlane 1, by rw [mem_closedBall_zero_iff, norm_circlePlane], rfl⟩
    convert h2
    refine (eq_univ_of_forall fun y => ?_).symm
    by_cases hy : y ∈ cap '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · exact Or.inr (image_mono ball_subset_closedBall hy)
    · exact Or.inl (hrange ▸ hy)
  obtain ⟨q₁⟩ := PathConnectedSpace.joined x (inc (c 1))
  let q : Path x (inc o) := q₁.trans (r.map inc.continuous)
  let e : FundamentalGroup.Concat S x ≃* PresentedGroup {boundedRelator g n} :=
    (MulEquiv.op (FundamentalGroup.fundamentalGroupMulEquivOfPath q₁)).trans e₀
  -- the value of a loop of the model
  have key : ∀ l : Path o o, e (.mk (q.trans ((l.map inc.continuous).trans q.symm))) =
      PresentedGroup.mk _ (Ψ _ _ l) := fun l => by
    have h1 : FundamentalGroup.fundamentalGroupMulEquivOfPath q₁
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
          (FundamentalGroup.fromPath (.mk (l.map inc.continuous)))) =
        FundamentalGroup.map inc (c 1) ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm
          (FundamentalGroup.fromPath (.mk l))) := by
      apply (FundamentalGroup.fundamentalGroupMulEquivOfPath (r.map inc.continuous)).injective
      rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
        ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply]
      rfl
    refine (congrArg (fun z => e₀ (op z)) h1).trans
      ((he₀ (.mk (r.trans (l.trans r.symm)))).trans ?_)
    rw [hψ, hmul, hmul, hdisc r hr₀, hdisc r.symm fun t => hr₀ _, one_mul, mul_one]
  have hΨsymm : ∀ {a b : ↥(loneCarrier g n)} (l : Path a b), Ψ _ _ l.symm = (Ψ _ _ l)⁻¹ :=
    fun l => VanKampen.map_symm_of_mul hmul hhom l
  have hm : ∀ i, Ψ _ _ (m i) = FreeGroup.of (Sum.inl i) := by
    rintro (i | i)
    · rw [hband _ 1 _ (hmH i)]
      simp [crossedBandsBasis]
    · have h1 : ∀ t, ((m (Sum.inr i)).symm t : ℂ × ℝ) = loneBand g n (Sum.inl (Sum.inl i)) (1, t) :=
        fun t => (hmV i _).trans (by rw [unitInterval.symm_symm])
      rw [← inv_inj, ← hΨsymm, hband _ 1 _ h1]
      simp [crossedBandsBasis]
  have hγ1 : ∀ k, γ k 1 = inc (d k 1) := fun k => by
    rw [hγδ, one_zpow]
    rfl
  have harcs : ∀ (k : Fin n) (z : S) (_ : z = inc (d k 1)) (P : Path (inc o) z)
      (_ : ∀ t, P t = inc (p' k t)), ∃ l : Path z z,
        (∀ t : unitInterval, l t = inc (d k (Circle.exp (2 * Real.pi * t))⁻¹)) ∧
        e (.mk ((q.trans P).trans (l.trans (q.trans P).symm))) =
          PresentedGroup.of (Sum.inr k) := by
    rintro k _ rfl P hP
    obtain rfl : P = (p' k).map inc.continuous := Path.ext (funext hP)
    refine ⟨(FundamentalGroup.circleLoop (d k)).symm.map inc.continuous, fun t => ?_, ?_⟩
    · show inc (d k (Circle.exp (2 * Real.pi * (1 - t)))) = _
      rw [mul_sub, mul_one, sub_eq_neg_add, Circle.exp_add_two_pi, Circle.exp_neg]
    have h1 : FundamentalGroup.Concat.mk ((q.trans ((p' k).map inc.continuous)).trans
        (((FundamentalGroup.circleLoop (d k)).symm.map inc.continuous).trans
          (q.trans ((p' k).map inc.continuous)).symm)) =
        .mk (q.trans ((((p' k).trans ((FundamentalGroup.circleLoop (d k)).symm.trans
          (p' k).symm)).map inc.continuous).trans q.symm)) := by
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm (p' k)]
      exact concatMk_trans_trans_symm _ _ _
    rw [h1, key, hmul, hmul, hdisc (p' k) (hp' k), hdisc (p' k).symm fun t => hp' k _, hΨsymm, hd,
      one_mul, mul_one, inv_inv]
    rfl
  -- the disc of the model and the middle of its arc on each small circle
  let jd : ℂ → S := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then
    inc ⟨disc ⟨z, h⟩, Or.inl ⟨_, rfl⟩⟩ else x
  have hjc : ContinuousOn jd (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (inc.continuous.comp (disc.continuous.subtype_mk
      fun z => (Or.inl ⟨z, rfl⟩ : disc z ∈ loneCarrier g n))).congr fun z => ?_
    simp only [domRestrict_apply, jd, dif_pos z.2, comp_apply]
  have hji : InjOn jd (closedBall 0 1) := fun z hz w hw h => by
    simp only [jd, dif_pos hz, dif_pos hw] at h
    exact congrArg Subtype.val (injective_disc (congrArg Subtype.val (hinc h)))
  have harc : ∀ k, ∃ θ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ t : ℝ, |t| < r → jd (Circle.exp (θ + t)) =
      γ k (Circle.exp (2 * Real.pi * (-((((ε k * -1 : ℤˣ)) : ℤ) : ℝ) * c * t))) := by
    intro k
    set i := Fin.natAdd g k with hi
    have hstep : 0 < step (g + n) := div_pos Real.pi_pos (by positivity)
    set Δ := 3 / 2 * step (g + n) with hΔdef
    have hΔ : 0 < Δ := by positivity
    refine ⟨step (g + n) * (8 * (i : ℕ) + 5 / 2), 1 / (8 * Δ), Δ, by positivity, hΔ,
      fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    -- the point of the small circle over the angle
    have key : (δ k (Circle.exp (2 * Real.pi * (1 / (8 * Δ) * t))) : ℂ × ℝ) =
        disc ⟨(Circle.exp (step (g + n) * (8 * (i : ℕ) + 5 / 2) + t) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ := by
      rcases le_or_gt 0 t with h0 | h0
      · have hs : t / Δ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg h0 hΔ.le, (div_le_one hΔ).2 h2.le⟩
        have h3 := hhole k 0 (by norm_num) ⟨t / Δ, hs⟩
        rw [show 2 * Real.pi * (((0 : ℕ) : ℝ) + t / Δ) / 8 =
          2 * Real.pi * (1 / (8 * Δ) * t) by push_cast; field_simp; ring] at h3
        rw [h3]
        simp only [holeChain8, List.cons_append, List.getElem_cons_zero]
        show disc ⟨(Circle.exp _ : ℂ), _⟩ = _
        congr 3
        refine congrArg Circle.exp ?_
        simp only [hΔdef]
        field_simp
        ring
      · have hs : 1 + t / Δ ∈ Icc (0 : ℝ) 1 := by
          constructor
          · rw [one_add_div hΔ.ne']; exact div_nonneg (by linarith) hΔ.le
          · linarith [div_neg_of_neg_of_pos h0 hΔ]
        have h3 := hhole k 7 (by norm_num) ⟨1 + t / Δ, hs⟩
        rw [show 2 * Real.pi * (((7 : ℕ) : ℝ) + (1 + t / Δ)) / 8 =
          2 * Real.pi * (1 / (8 * Δ) * t) + 2 * Real.pi by push_cast; field_simp; ring,
          Circle.exp_add_two_pi] at h3
        rw [h3]
        simp only [holeChain8]
        rw [List.getElem_append_right (by simp [length_subdivideArc])]
        simp only [List.length_append, List.length_cons, List.length_nil, length_subdivideArc,
          Nat.reduceAdd, Nat.sub_self, List.getElem_cons_zero]
        show disc ⟨(Circle.exp _ : ℂ), _⟩ = _
        congr 3
        refine congrArg Circle.exp ?_
        simp only [hΔdef]
        field_simp
        ring
    have hmemb : (Circle.exp (step (g + n) * (8 * (i : ℕ) + 5 / 2) + t) : ℂ) ∈
        closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
    simp only [jd, dif_pos hmemb]
    rw [hγδ]
    refine congrArg inc (Subtype.ext ?_)
    show disc ⟨_, hmemb⟩ = (δ k _ : ℂ × ℝ)
    rw [← key]
    congr 2
    rcases Int.units_eq_one_or (ε k) with hε | hε
    · simp [hε, mul_neg]
    · simp [hε, neg_mul, mul_neg, Circle.exp_neg]
  refine ⟨e, fun k => ε k * -1, jd, inc o, q,
    fun i => ((ρ i).trans ((m i).trans (ρ' i).symm)).map inc.continuous,
    fun k => ((p' k).map inc.continuous).cast rfl (hγ1 k), fun i => ?_, fun k => ?_, ?_, hjc, hji,
    harc⟩
  · rw [key, hmul, hmul, hdisc (ρ i) (hρ i), hdisc (ρ' i).symm fun t => hρ' i _, hm, one_mul,
      mul_one]
    rfl
  · obtain ⟨l, hl, hle⟩ := harcs k (γ k 1) (hγ1 k)
      (((p' k).map inc.continuous).cast rfl (hγ1 k)) fun t => rfl
    refine ⟨l, fun t => ?_, hle⟩
    rw [hl, hγδ, ← zpow_mul]
    show inc (δ k _) = _
    rcases Int.units_eq_one_or (ε k) with hε | hε <;> simp [hε]
  · rintro τ hτ
    obtain ⟨h1, h2⟩ := hsimple _ rfl
    have h3 : ∀ a s, τ a s = inc (Sum.elim
        (fun k s => (ρ k).trans ((m k).trans (ρ' k).symm) s) (fun i s => p' i s) a s) := by
      subst hτ
      rintro (a | a) s <;> rfl
    refine ⟨fun a b s t h => h1 a b s t (hinc ((h3 a s).symm.trans (h.trans (h3 b t)))),
      fun a s k h => h2 a s k ?_⟩
    obtain ⟨z, hz⟩ := h
    rw [hinc ((h3 a s).symm.trans (hz.symm.trans (hγδ k z)))]
    exact hdrange k _

/-- **Standard generators of a surface with boundary.**  Let `S` be a surface of type `(g, n, 0)`
with `g + n > 0` and let `γ k`, `k < n`, parametrise its boundary circles.  The fundamental group
of `S`, in the order of concatenation, is presented by the generators `aᵢ`, `bᵢ`, `cₖ` and the
relator `[a₀, b₀] ⋯ [a_{g-1}, b_{g-1}] c₀ ⋯ c_{n-1}` so that `cₖ` represents the free loop
`z ↦ γ k (z ^ ε k)`, for some signs `ε k`.  The signs are read on one embedded closed disc `j`:
near an angle `θ` its unit circle, run counterclockwise, runs along `γ k` with speed a positive
multiple of `-ε k`. -/
theorem IsOfType.exists_standardGenerators {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (hG : 0 < g + n) {γ : Fin n → C(Circle, S)}
    (hγi : ∀ k, Injective (γ k)) (hγb : ∀ k z, ¬ IsPlanarAt (γ k z))
    (hγd : Pairwise fun j k => Disjoint (range (γ j)) (range (γ k))) (x : S) :
    ∃ (e : FundamentalGroup.Concat S x ≃* PresentedGroup {boundedRelator g n})
      (ε : Fin n → ℤˣ) (j : ℂ → S),
      (∀ k, FundamentalGroup.RepresentsLoop (unop (e.symm (PresentedGroup.of (Sum.inr k))))
          ((γ k).comp ⟨fun z : Circle => z ^ ((ε k : ℤˣ) : ℤ), continuous_zpow _⟩)) ∧
      ContinuousOn j (closedBall 0 1) ∧ InjOn j (closedBall 0 1) ∧
      ∀ k, ∃ θ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ t : ℝ, |t| < r →
        j (Circle.exp (θ + t)) =
          γ k (Circle.exp (2 * Real.pi * (-(((ε k : ℤˣ) : ℤ) : ℝ) * c * t))) := by
  obtain ⟨e, ε, j, y, q, α, p, -, hc, -, hjc, hji, harc⟩ :=
    hS.exists_standardCurves hG hγi hγb hγd x
  refine ⟨e, ε, j, fun k => ?_, hjc, hji, harc⟩
  obtain ⟨l, hl, hle⟩ := hc k
  rw [← hle, MulEquiv.symm_apply_apply]
  exact representsLoop_of_forall_eq _ hl

end Surface
