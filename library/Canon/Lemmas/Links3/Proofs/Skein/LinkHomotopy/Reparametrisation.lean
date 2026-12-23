/-
Diagrams on a marked surface with the same points differ by changes of parameter.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.ChangeOfParameter
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.DirectionLift
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.Order.Monotone

/-!
# Two parametrisations of the points of a diagram

Diagrams with the same points, with or without crossings, differ by the numbering of their curves
and by smooth changes of parameter.

## Main results

* `Published3.Links.MarkedLink.exists_reparam`: the changes of parameter.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface
open _root_.Skein.MulticurveLink (revParam)

/-- A path into a Hausdorff space which is injective between its ends and runs inside a second
such path that leaves a set `U` at its ends only is a continuous change of parameter of it. -/
theorem exists_continuousOn_reparam {X : Type*} [TopologicalSpace X] [T2Space X] {γ γ' : ℝ → X}
    {U : Set X} (hγ : ContinuousOn γ (Icc 0 1)) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hinj : InjOn γ (Ioo 0 1)) (hinj' : InjOn γ' (Ioo 0 1))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ U ↔ t ∈ Ioo 0 1) (h : γ '' Ioo 0 1 ⊆ γ' '' Ioo 0 1) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) ∧ MapsTo u (Icc 0 1) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ' (u t) = γ t := by
  have hmem : ∀ t : ℝ, ∃ w : ℝ, t ∈ Ioo (0 : ℝ) 1 → w ∈ Ioo (0 : ℝ) 1 ∧ γ' w = γ t := fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · obtain ⟨w, hw⟩ := h (mem_image_of_mem γ ht)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose f hf using hmem
  have hfc : ContinuousOn f (Ioo 0 1) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    obtain ⟨V, hV, hV'⟩ := continuousOn_iff_isClosed.1 (hγ.mono Ioo_subset_Icc_self)
      (γ' '' (Icc 0 1 ∩ C)) ((isCompact_Icc.inter_right hC).image_of_continuousOn
        (hγ'.mono inter_subset_left)).isClosed
    refine ⟨V, hV, hV' ▸ Set.ext fun t => and_congr_left fun ht => ?_⟩
    constructor
    · exact fun hc => ⟨f t, ⟨Ioo_subset_Icc_self (hf t ht).1, hc⟩, (hf t ht).2⟩
    · rintro ⟨w, ⟨hw, hwC⟩, hwt⟩
      have hwI : w ∈ Ioo (0 : ℝ) 1 := (hU w hw).1 (by
        rw [hwt, ← (hf t ht).2]
        exact (hU _ (Ioo_subset_Icc_self (hf t ht).1)).2 (hf t ht).1)
      rwa [mem_preimage, ← hinj' hwI (hf t ht).1 (hwt.trans (hf t ht).2.symm)]
  have hfi : InjOn f (Ioo 0 1) := fun a ha b hb e =>
    hinj ha hb ((hf a ha).2.symm.trans ((congrArg γ' e).trans (hf b hb).2))
  have himg : f '' Ioo 0 1 ⊆ Icc 0 1 := image_subset_iff.2 fun t ht =>
    Ioo_subset_Icc_self (hf t ht).1
  obtain ⟨x, y, hx, hy⟩ : ∃ x y, Tendsto f (𝓝[>] 0) (𝓝 x) ∧ Tendsto f (𝓝[<] 1) (𝓝 y) := by
    have hne : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.2 one_pos
    rcases hfc.strictMonoOn_of_injOn_Ioo zero_lt_one hfi with hm | hm
    · exact ⟨_, _, hm.monotoneOn.tendsto_nhdsWithin_Ioo_right hne (bddBelow_Icc.mono himg),
        hm.monotoneOn.tendsto_nhdsWithin_Ioo_left hne (bddAbove_Icc.mono himg)⟩
    · exact ⟨_, _, hm.antitoneOn.tendsto_nhdsWithin_Ioo_right hne (bddAbove_Icc.mono himg),
        hm.antitoneOn.tendsto_nhdsWithin_Ioo_left hne (bddBelow_Icc.mono himg)⟩
  have huc := continuousOn_Icc_extendFrom_Ioo hfc hx hy
  have hue : ∀ t ∈ Ioo (0 : ℝ) 1, extendFrom (Ioo 0 1) f t = f t := fun t ht =>
    extendFrom_eq (subset_closure ht) (hfc t ht)
  have hcl := closure_Ioo (zero_ne_one (α := ℝ))
  have hmaps : MapsTo (extendFrom (Ioo 0 1) f) (Icc 0 1) (Icc 0 1) := by
    have h1 : MapsTo (extendFrom (Ioo 0 1) f) (Ioo 0 1) (Ioo 0 1) := fun t ht =>
      hue t ht ▸ (hf t ht).1
    have := h1.closure_of_continuousOn (hcl ▸ huc)
    rwa [hcl] at this
  refine ⟨extendFrom (Ioo 0 1) f, huc, hmaps, ?_⟩
  have heq : EqOn (fun t => γ' (extendFrom (Ioo 0 1) f t)) γ (Ioo 0 1) := fun t ht => by
    simp [hue t ht, (hf t ht).2]
  exact heq.of_subset_closure (hγ'.comp huc hmaps) hγ Ioo_subset_Icc_self hcl.ge

section Diagrams

variable {S : Canon.MarkedSurface} {m : ℕ} {ι : S.carrier → EuclideanSpace ℝ (Fin m)}
  (hι : ContMDiff (𝓡∂ 2) (𝓡 m) ∞ ι) (hι' : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 m) ι x))
  {D D' : CurveDiagram S}

include hι hι'

/-- A curve with its tangent lines is continuous. -/
theorem continuousOn_lift (i : Fin D.numCurves) :
    ContinuousOn (lift ι D i) (paramDomain (D.isArc i)) := by
  refine (D.isTransverse.continuousOn i).prodMk fun t ht => ?_
  exact (contDiffAt_lineEntries
    (derivWithin_comp_curve_ne_zero hι hι' ht)).continuousAt.comp_continuousWithinAt
    ((contDiffOn_comp_curve hι).continuousOn_derivWithin (uniqueDiffOn_paramDomain _) (by simp)
      t ht)

/-- Away from the ends the lifts of the curves of a diagram meet nowhere. -/
theorem eq_of_lift_eq {i k : Fin D.numCurves} {t u : ℝ} (ht : t ∈ innerDomain (D.isArc i))
    (hu : u ∈ innerDomain (D.isArc k)) (h : lift ι D i t = lift ι D k u) :
    i = k ∧ ∃ z : ℤ, u = t + z := by
  obtain ⟨he, r, hr⟩ := (lift_eq_iff hι hι' (innerDomain_subset _ ht)
    (innerDomain_subset _ hu)).1 h
  by_contra hne
  have := LinearIndependent.pair_iff.1 (D.isTransverse.2.2.2.2.2.1 i k t ht u hu he hne) 1 (-r)
    (by rw [hr, one_smul, neg_smul, add_neg_cancel])
  exact one_ne_zero this.1

/-- The lift of a loop has period one. -/
theorem periodic_lift {i : Fin D.numCurves} (hi : D.isArc i = false) :
    Function.Periodic (lift ι D i) 1 := fun t => by
  have hd : ∀ t, t ∈ paramDomain (D.isArc i) := fun t => by rw [hi]; trivial
  refine (lift_eq_iff hι hι' (hd _) (hd _)).2 ⟨D.isTransverse.periodic hi t, 1, ?_⟩
  rw [hi, one_smul]
  simpa using D.curveVelocityWithin_add_int hi t 1

/-- The points of the lift of a curve form a compact set. -/
theorem isCompact_lift (i : Fin D.numCurves) :
    IsCompact (lift ι D i '' paramDomain (D.isArc i)) := by
  have h : lift ι D i '' paramDomain (D.isArc i) = lift ι D i '' Icc 0 1 := by
    cases hi : D.isArc i
    · have := (periodic_lift hι hι' hi).image_Icc one_pos 0
      rw [zero_add] at this
      rw [this]
      exact image_univ
    · rfl
  exact h ▸ isCompact_Icc.image_of_continuousOn
    ((continuousOn_lift hι hι' i).mono (D.Icc_subset_paramDomain i))

/-- A lifted curve that meets a lifted curve of a diagram with the same points runs inside it. -/
theorem image_lift_subset (h : D.image = D'.image) {i : Fin D.numCurves} {j : Fin D'.numCurves}
    (hne : (lift ι D i '' innerDomain (D.isArc i) ∩
      lift ι D' j '' innerDomain (D'.isArc j)).Nonempty) :
    lift ι D i '' innerDomain (D.isArc i) ⊆ lift ι D' j '' innerDomain (D'.isArc j) := by
  -- a point of the second diagram off the marked points is not an end
  have hin : ∀ k, ∀ p ∈ lift ι D' k '' paramDomain (D'.isArc k), p.1 ∉ S.marked →
      p ∈ lift ι D' k '' innerDomain (D'.isArc k) := by
    rintro k _ ⟨t, ht, rfl⟩ hm
    exact ⟨t, (mem_innerDomain_or_eq_endParam ht).resolve_right fun he =>
      hm ((D'.isTransverse.mem_marked_iff ht).2 he), rfl⟩
  have hm : ∀ p ∈ lift ι D i '' innerDomain (D.isArc i), p.1 ∉ S.marked := by
    rintro _ ⟨t, ht, rfl⟩
    exact D.isTransverse.notMem_marked ht
  have hcov : lift ι D i '' innerDomain (D.isArc i) ⊆ lift ι D' j '' paramDomain (D'.isArc j) ∪
      ⋃ k ∈ {k | k ≠ j}, lift ι D' k '' paramDomain (D'.isArc k) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, u, hu, he, hr⟩ := CurveDiagram.exists_parallel_of_image_subset h.le ht
    have hl : lift ι D i t ∈ lift ι D' k '' paramDomain (D'.isArc k) :=
      ⟨u, innerDomain_subset _ hu, ((lift_eq_iff hι hι' (innerDomain_subset _ ht)
        (innerDomain_subset _ hu)).2 ⟨he.symm, hr⟩).symm⟩
    by_cases hk : k = j
    · exact .inl (hk ▸ hl)
    · exact .inr (mem_iUnion₂.2 ⟨k, hk, hl⟩)
  have hdis : lift ι D i '' innerDomain (D.isArc i) ∩ (lift ι D' j '' paramDomain (D'.isArc j) ∩
      ⋃ k ∈ {k | k ≠ j}, lift ι D' k '' paramDomain (D'.isArc k)) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp.2.2
    obtain ⟨t, ht, rfl⟩ := hin j p hp.2.1 (hm _ hp.1)
    obtain ⟨u, hu, he⟩ := hin k _ hpk (hm _ hp.1)
    exact hk (eq_of_lift_eq hι hι' hu ht he).1
  have hcl : IsClosed (⋃ k ∈ {k | k ≠ j}, lift ι D' k '' paramDomain (D'.isArc k)) :=
    (Set.toFinite _).isClosed_biUnion fun k _ => (isCompact_lift hι hι' k).isClosed
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 ((isPreconnected_innerDomain _).image _
    ((continuousOn_lift hι hι' i).mono (innerDomain_subset _))) _ _
    (isCompact_lift hι hι' j).isClosed hcl hcov hdis with hs | hs
  · exact fun p hp => hin j p (hs hp) (hm p hp)
  · obtain ⟨p, hp, hpj⟩ := hne
    exact absurd (hdis.le ⟨hp, image_mono (innerDomain_subset _) hpj, hs hp⟩) (by simp)

/-- A curve whose lift holds that of an arc is an arc. -/
theorem isArc_of_image_lift_subset {i : Fin D.numCurves} {j : Fin D'.numCurves}
    (h : lift ι D i '' innerDomain (D.isArc i) ⊆ lift ι D' j '' innerDomain (D'.isArc j))
    (hi : D.isArc i = true) : D'.isArc j = true := by
  have h0 : (0 : ℝ) ∈ paramDomain (D.isArc i) := hi ▸ endParam_mem_paramDomain false
  have hcl : lift ι D i 0 ∈ closure (lift ι D i '' innerDomain (D.isArc i)) := by
    refine ((continuousOn_lift hι hι' i _ h0).mono (innerDomain_subset _)).mem_closure_image ?_
    rw [hi, show innerDomain true = Ioo (0 : ℝ) 1 from rfl, closure_Ioo zero_ne_one]
    exact left_mem_Icc.2 zero_le_one
  obtain ⟨u, hu, he⟩ := closure_minimal (h.trans (image_mono (innerDomain_subset _)))
    (isCompact_lift hι hι' j).isClosed hcl
  refine ((D'.isTransverse.mem_marked_iff hu).1 ?_).1
  rw [show D'.curve j u = D.curve i 0 from congrArg Prod.fst he]
  exact D.isTransverse.end_mem_marked hi false

/-- The lifted curves of diagrams with the same points are the same. -/
theorem exists_equiv_lift (h : D.image = D'.image) :
    ∃ e : Fin D.numCurves ≃ Fin D'.numCurves, ∀ i, D'.isArc (e i) = D.isArc i ∧
      lift ι D i '' innerDomain (D.isArc i) = lift ι D' (e i) '' innerDomain (D'.isArc (e i)) := by
  have hhalf : ∀ {D : CurveDiagram S} (i : Fin D.numCurves),
      (2⁻¹ : ℝ) ∈ innerDomain (D.isArc i) := fun {D} i => by
    cases D.isArc i
    · trivial
    · constructor <;> norm_num
  have key : ∀ {D D' : CurveDiagram S}, D.image = D'.image → ∀ i, ∃ j,
      lift ι D i '' innerDomain (D.isArc i) = lift ι D' j '' innerDomain (D'.isArc j) := by
    intro D D' h i
    obtain ⟨j, u, hu, he, hr⟩ := CurveDiagram.exists_parallel_of_image_subset h.le (hhalf i)
    have hl := (lift_eq_iff hι hι' (innerDomain_subset _ (hhalf i)) (innerDomain_subset _ hu)).2
      ⟨he.symm, hr⟩
    exact ⟨j, (image_lift_subset hι hι' h ⟨_, ⟨_, hhalf i, rfl⟩, u, hu, hl.symm⟩).antisymm
      (image_lift_subset hι hι' h.symm ⟨_, ⟨u, hu, rfl⟩, _, hhalf i, hl⟩)⟩
  choose f hf using key h
  choose g hg using key h.symm
  have inj : ∀ {D : CurveDiagram S} {i k : Fin D.numCurves}, lift ι D i '' innerDomain (D.isArc i) =
      lift ι D k '' innerDomain (D.isArc k) → i = k := fun {D i k} e => by
    obtain ⟨u, hu, he⟩ := e.le ⟨_, hhalf i, rfl⟩
    exact (eq_of_lift_eq hι hι' hu (hhalf i) he).1.symm
  exact ⟨⟨f, g, fun i => inj ((hg _).symm.trans (hf i).symm),
    fun j => inj ((hf _).symm.trans (hg j).symm)⟩, fun i => ⟨Bool.eq_iff_iff.2
      ⟨isArc_of_image_lift_subset hι hι' (hf i).ge, isArc_of_image_lift_subset hι hι' (hf i).le⟩,
      hf i⟩⟩

/-- Loops with one lift differ by a change of parameter. -/
theorem exists_reparam_loop {i : Fin D.numCurves} {j : Fin D'.numCurves} (hi : D.isArc i = false)
    (hj : D'.isArc j = false)
    (h : lift ι D i '' innerDomain (D.isArc i) = lift ι D' j '' innerDomain (D'.isArc j)) :
    ∃ (r : Bool) (u : ℝ → ℝ), ContDiff ℝ ∞ u ∧ (∀ t, 0 < deriv u t) ∧
      (∀ t, u (t + 1) = u t + 1) ∧ ∀ t, D'.curve j (revParam r (u t)) = D.curve i t := by
  have hP : ∀ {X : CurveDiagram S} {k}, X.isArc k = false → paramDomain (X.isArc k) = univ :=
    fun hk => by rw [hk]; rfl
  have hc : ∀ {X : CurveDiagram S} {k}, X.isArc k = false →
      ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (X.curve k) := fun {X k} hk =>
    contMDiffOn_univ.1 (hP hk ▸ X.isTransverse.contMDiffOn k)
  have hsm : ∀ {X : CurveDiagram S} {k}, X.isArc k = false →
      ContMDiff 𝓘(ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, Fin m → Fin m → ℝ)) ∞ (lift ι X k) := fun {X k} hk => by
    refine (hc hk).prodMk (contMDiff_iff_contDiff.2 (contDiff_iff_contDiffAt.2 fun t => ?_))
    have h1 : ContDiff ℝ ∞ (derivWithin (ι ∘ X.curve k) (paramDomain (X.isArc k))) := by
      rw [hP hk, derivWithin_univ]
      exact (contDiff_infty_iff_deriv.1 (contDiffOn_univ.1 (hP hk ▸ contDiffOn_comp_curve hι))).2
    exact (contDiffAt_lineEntries
      (derivWithin_comp_curve_ne_zero hι hι' (by rw [hk]; trivial))).comp t h1.contDiffAt
  have hvel : ∀ {X : CurveDiagram S} {k}, X.isArc k = false → ∀ t,
      Canon.curveVelocity ((𝓡∂ 2).prod 𝓘(ℝ, Fin m → Fin m → ℝ)) (lift ι X k) t ≠ 0 := by
    intro X k hk t h0
    have h1 := X.isTransverse.2.2.1 k t (hP hk ▸ trivial)
    rw [curveVelocityWithin, hP hk, mfderivWithin_univ] at h1
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, Fin m → Fin m → ℝ))
      (I'' := 𝓡∂ 2) (f := lift ι X k) (g := Prod.fst) t mdifferentiableAt_fst
      ((hsm hk).mdifferentiableAt (by simp))
    exact h1 ((DFunLike.congr_fun h2 (1 : ℝ)).trans ((congrArg (mfderiv
      ((𝓡∂ 2).prod 𝓘(ℝ, Fin m → Fin m → ℝ)) (𝓡∂ 2) Prod.fst (lift ι X k t)) h0).trans
        (map_zero _)))
  have hinj : ∀ {X : CurveDiagram S} {k}, X.isArc k = false → ∀ s t,
      lift ι X k s = lift ι X k t → ∃ z : ℤ, t = s + z := fun {X k} hk s t e =>
    (eq_of_lift_eq hι hι' (by rw [hk]; trivial) (by rw [hk]; trivial) e).2
  have hrange : range (lift ι D i) ⊆ range (lift ι D' j) := by
    have h' := h.le
    rwa [hi, hj, show innerDomain false = univ from rfl, image_univ, image_univ] at h'
  obtain ⟨u, d, hu, husm, hd, hshift⟩ := Canon.exists_reparam_of_range_subset (hsm hi) (hsm hj)
    (periodic_lift hι hι' hi) (periodic_lift hι hι' hj) (hvel hi) (hvel hj) (hinj hi) (hinj hj)
    hrange
  rcases hd with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · exact ⟨false, u, husm, hd, hshift, fun t => congrArg Prod.fst (hu t)⟩
  · refine ⟨true, fun t => 1 - u t, contDiff_const.sub husm, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [deriv_const_sub]
      linarith [hd t]
    · show 1 - u (t + 1) = 1 - u t + 1
      rw [hshift]
      ring
    · show D'.curve j (1 - (1 - u t)) = D.curve i t
      rw [sub_sub_cancel]
      exact congrArg Prod.fst (hu t)

/-- Arcs with one lift differ by a change of parameter. -/
theorem exists_reparam_arc {i : Fin D.numCurves} {j : Fin D'.numCurves} (hi : D.isArc i = true)
    (hj : D'.isArc j = true)
    (h : lift ι D i '' innerDomain (D.isArc i) = lift ι D' j '' innerDomain (D'.isArc j)) :
    ∃ (r : Bool) (u : ℝ → ℝ), ContDiffOn ℝ ∞ u (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin u (Icc 0 1) t) ∧ u 0 = 0 ∧ u 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, D'.curve j (revParam r (u t)) = D.curve i t := by
  have hinj : ∀ {X : CurveDiagram S} {k}, X.isArc k = true → InjOn (lift ι X k) (Ioo 0 1) :=
    fun {X k} hk s hs t ht e => by
      obtain ⟨-, z, hz⟩ := eq_of_lift_eq hι hι' (by rw [hk]; exact hs) (by rw [hk]; exact ht) e
      have h1 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
      have h2 : (((-1 : ℤ)) : ℝ) < z := by push_cast; linarith [hs.2, ht.1]
      rw [Int.cast_lt] at h1 h2
      obtain rfl : z = 0 := by omega
      simpa using hz.symm
  have hP : ∀ {X : CurveDiagram S} {k}, X.isArc k = true → paramDomain (X.isArc k) = Icc 0 1 :=
    fun hk => by rw [hk]; rfl
  have hm : ∀ {X : CurveDiagram S} {k}, X.isArc k = true → ∀ t ∈ Icc (0 : ℝ) 1,
      X.curve k t ∉ S.marked ↔ t ∈ Ioo 0 1 := fun {X k} hk t ht => by
    have hP : t ∈ paramDomain (X.isArc k) := by rw [hk]; exact ht
    refine ⟨fun hm => ?_, fun h => X.isTransverse.notMem_marked (i := k) (by rw [hk]; exact h)⟩
    rcases mem_innerDomain_or_eq_endParam hP with h | h
    · rwa [hk] at h
    · exact absurd ((X.isTransverse.mem_marked_iff hP).2 h) hm
  obtain ⟨u, huc, hu, hue⟩ := exists_continuousOn_reparam
    (U := {p : S.carrier × (Fin m → Fin m → ℝ) | p.1 ∉ S.marked})
    (hP hi ▸ continuousOn_lift hι hι' i) (hP hj ▸ continuousOn_lift hι hι' j) (hinj hi) (hinj hj)
    (hm hj) (by have := h.le; rwa [hi, hj] at this)
  have hue' : ∀ t ∈ Icc (0 : ℝ) 1, D'.curve j (u t) = D.curve i t := fun t ht =>
    congrArg Prod.fst (hue t ht)
  obtain ⟨husm, hud⟩ := (D.isRegularPath i).contDiffOn_reparam (D'.isRegularPath j) huc hu hue'
  have hsign : (∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin u (Icc 0 1) t) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t < 0 := by
    by_contra! hcon
    obtain ⟨⟨a, ha, hda⟩, b, hb, hdb⟩ := hcon
    obtain ⟨c, hc, hc0⟩ := isPreconnected_Icc.intermediate_value ha hb
      (husm.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) (by simp)) ⟨hda, hdb⟩
    exact hud c hc hc0
  have hends : ∀ b, u (endParam b) = 0 ∨ u (endParam b) = 1 := fun b => by
    have h1 := hu (endParam_mem_paramDomain b)
    have h2 : D'.curve j (u (endParam b)) ∈ S.marked :=
      hue' _ (endParam_mem_paramDomain b) ▸ D.isTransverse.end_mem_marked hi b
    obtain ⟨-, c, hc⟩ := (D'.isTransverse.mem_marked_iff (hP hj ▸ h1)).1 h2
    rw [hc]
    cases c <;> simp [endParam]
  have h0 := hends false
  have h1 := hends true
  simp only [endParam, Bool.cond_false, Bool.cond_true] at h0 h1
  have hder : ∀ t ∈ interior (Icc (0 : ℝ) 1), derivWithin u (Icc 0 1) t = deriv u t := fun t ht =>
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)
  rcases hsign with hs | hs
  · have hlt := strictMonoOn_of_deriv_pos (convex_Icc 0 1) huc
      (fun t ht => hder t ht ▸ hs t (interior_subset ht)) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) one_pos
    refine ⟨false, u, husm, hs, ?_, ?_, hue'⟩
    · rcases h0 with h0 | h0
      · exact h0
      · rcases h1 with h1 | h1 <;> linarith
    · rcases h1 with h1 | h1
      · rcases h0 with h0 | h0 <;> linarith
      · exact h1
  · have hlt := strictAntiOn_of_deriv_neg (convex_Icc 0 1) huc
      (fun t ht => hder t ht ▸ hs t (interior_subset ht)) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) one_pos
    refine ⟨true, fun t => 1 - u t, contDiffOn_const.sub husm, fun t ht => ?_, ?_, ?_,
      fun t ht => ?_⟩
    · rw [derivWithin_const_sub]
      linarith [hs t ht]
    · rcases h0 with h0 | h0
      · rcases h1 with h1 | h1 <;> linarith
      · simp [h0]
    · rcases h1 with h1 | h1
      · simp [h1]
      · rcases h0 with h0 | h0 <;> linarith
    · show D'.curve j (1 - (1 - u t)) = D.curve i t
      rw [sub_sub_cancel]
      exact hue' t ht

omit hι hι' in
/-- **Diagrams with the same points differ by numbering and parameters.** The parameters of `D'`
are those of `D` after an increasing change, run backwards on some curves. -/
theorem exists_reparam (h : D.image = D'.image) :
    ∃ (e : Fin D.numCurves ≃ Fin D'.numCurves) (r : Fin D.numCurves → Bool)
      (u : Fin D.numCurves → ℝ → ℝ), ∀ i, D'.isArc (e i) = D.isArc i ∧
      IsParamChange (D.isArc i) (u i) ∧
      ∀ t ∈ paramDomain (D.isArc i), D'.curve (e i) (revParam (r i) (u i t)) = D.curve i t := by
  obtain ⟨m, ι, hι, -, hι'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 2) (M := S.carrier)
  obtain ⟨e, he⟩ := exists_equiv_lift hι hι' h
  suffices key : ∀ i, ∃ (r : Bool) (u : ℝ → ℝ), IsParamChange (D.isArc i) u ∧
      ∀ t ∈ paramDomain (D.isArc i), D'.curve (e i) (revParam r (u t)) = D.curve i t by
    choose r u hu using key
    exact ⟨e, r, u, fun i => ⟨(he i).1, hu i⟩⟩
  intro i
  cases hi : D.isArc i
  · obtain ⟨r, u, h1, h2, h3, h4⟩ := exists_reparam_loop hι hι' hi ((he i).1.trans hi) (he i).2
    exact ⟨r, u, ⟨h1.contDiffOn, fun t _ => by
      rw [show paramDomain false = univ from rfl, derivWithin_univ]; exact h2 t,
      fun h => by simp at h, fun _ => h3⟩, fun t _ => h4 t⟩
  · obtain ⟨r, u, h1, h2, h3, h4, h5⟩ :=
      exists_reparam_arc hι hι' hi ((he i).1.trans hi) (he i).2
    exact ⟨r, u, ⟨h1, h2, fun _ => ⟨h3, h4⟩, fun h => by simp at h⟩, h5⟩

end Diagrams

end Published3.Links.MarkedLink
