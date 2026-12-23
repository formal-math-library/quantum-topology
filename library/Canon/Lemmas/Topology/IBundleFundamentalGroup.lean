/-
The fundamental group of the total space of an interval bundle.
-/
import Canon.Lemmas.Topology.CompactTransport
import Canon.Topology.IBundle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Interval bundles and fundamental groups

The projection of an interval bundle is a Serre fibration with simply connected fibres, so it
induces an isomorphism of fundamental groups.

* `IsIBundle.isSerreFibration`: the projection is a Serre fibration.
* `IsIBundle.simplyConnectedSpace_fiber`: the fibres are simply connected.
* `IsIBundle.bijective_fundamentalGroup_map`: the isomorphism of fundamental groups.

This file contains auxiliary lemmas only.
-/

open Set Bundle
open scoped unitInterval Topology.Homotopy

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

namespace IsIBundle

/-- The projection of an interval bundle is continuous. -/
theorem continuous_proj (hp : IsIBundle p) : Continuous p :=
  continuous_iff_continuousAt.2 fun x => by
    obtain ⟨e, he⟩ := hp (p x)
    exact e.continuousAt_proj (e.mem_source.2 he)

/-- The projection of an interval bundle is a Serre fibration. -/
theorem isSerreFibration (hp : IsIBundle p) :
    ContinuousMap.IsSerreFibration (⟨p, hp.continuous_proj⟩ : C(E, B)) := by
  refine Topology.isSerreFibration_of_hasCompactTransport _ fun L _ x _ => ?_
  obtain ⟨T, hT⟩ := hp x
  refine ⟨T.baseSet, T.open_baseSet, hT, Topology.HasCompactTransport.mono ?_ inter_subset_left⟩
  refine ⟨fun u e => T.toOpenPartialHomeomorph.symm (u, (T e).2), fun u hu e _ =>
    T.proj_symm_apply' hu, fun e he => T.symm_apply_mk_proj (T.mem_source.2 he), ?_⟩
  intro Z _ _ _ u e hu he
  have h1 : Continuous fun z => T (e z) :=
    T.toOpenPartialHomeomorph.continuousOn.comp_continuous e.continuous fun z => T.mem_source.2 (he z)
  exact T.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (u.continuous.prodMk (continuous_snd.comp h1)) fun z => T.mem_target.2 (hu z)

/-- The fibres of an interval bundle are simply connected. -/
theorem simplyConnectedSpace_fiber (hp : IsIBundle p) (b : B) :
    SimplyConnectedSpace (p ⁻¹' {b}) := by
  obtain ⟨T, hT⟩ := hp b
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have h : ∀ t : I, T.toOpenPartialHomeomorph.symm (b, t) ∈ p ⁻¹' {b} := fun t =>
    T.proj_symm_apply' hT
  have hs : ∀ x : p ⁻¹' {b}, (x : E) ∈ T.source := fun x => T.mem_source.2 (x.2.symm ▸ hT)
  let φ : p ⁻¹' {b} ≃ₜ I :=
    { toFun := fun x => (T x).2
      invFun := fun t => ⟨_, h t⟩
      left_inv := fun x => Subtype.ext <| by
        have := T.symm_apply_mk_proj (hs x)
        rwa [show p (x : E) = b from x.2] at this
      right_inv := fun t => congrArg Prod.snd (T.apply_symm_apply (T.mem_target.2 hT))
      continuous_toFun := continuous_snd.comp
        (T.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_subtype_val hs)
      continuous_invFun := (T.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (continuous_const.prodMk continuous_id) fun _ => T.mem_target.2 hT).subtype_mk _ }
  have := φ.contractibleSpace
  infer_instance

/-- **An interval bundle induces an isomorphism of fundamental groups.** -/
theorem bijective_fundamentalGroup_map (hp : IsIBundle p) (x : E) :
    Function.Bijective (FundamentalGroup.map (⟨p, hp.continuous_proj⟩ : C(E, B)) x) := by
  let pC : C(E, B) := ⟨p, hp.continuous_proj⟩
  have hF := hp.isSerreFibration
  have := hp.simplyConnectedSpace_fiber (p x)
  let j : C(p ⁻¹' {p x}, E) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨(injective_iff_map_eq_one _).2 fun g hg => ?_, fun g => ?_⟩
  · induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact (p := l.map pC.continuous)
      (q := Path.refl (pC x)) hg
    let H' : C((Fin 1 → I) × I, B) := ⟨fun q => H (q.2, q.1 0), by fun_prop⟩
    obtain ⟨G, hG0, hGp⟩ := hF 1 ⟨fun c => l (c 0), by fun_prop⟩ H' fun c => by
      simp [H']
      rfl
    let G' : C(I × I, E) := ⟨fun q => G (fun _ => q.1, q.2), by fun_prop⟩
    have hG' : ∀ s t, p (G' (s, t)) = H (t, s) := fun s t =>
      congrArg (fun f : C((Fin 1 → I) × I, B) => f (fun _ => s, t)) hGp
    have hl : ∀ s, G' (s, 0) = l s := fun s => hG0 fun _ => s
    -- the three sides in the fibre
    let e₀ : p ⁻¹' {p x} := ⟨x, rfl⟩
    have hside : ∀ q : I × I, q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 1 → G' q ∈ p ⁻¹' {p x} := by
      rintro ⟨s, t⟩ (h | h | h) <;> simp only [mem_preimage, mem_singleton_iff, hG'] <;>
        simp only at h <;> subst h <;> simp [pC]
    -- a path round them in the square
    let up : ∀ s : I, Path ((s, 0) : I × I) (s, 1) := fun s =>
      (Path.refl s).prod ⟨ContinuousMap.id I, rfl, rfl⟩
    let top : Path ((0, 1) : I × I) (1, 1) := Path.prod ⟨ContinuousMap.id I, rfl, rfl⟩ (Path.refl 1)
    let bot : Path ((0, 0) : I × I) (1, 0) := Path.prod ⟨ContinuousMap.id I, rfl, rfl⟩ (Path.refl 0)
    let rd : Path ((0, 0) : I × I) (1, 0) := (up 0).trans (top.trans (up 1).symm)
    have hrd : ∀ r, G' (rd r) ∈ p ⁻¹' {p x} := fun r => by
      refine hside _ ?_
      have : rd r ∈ range rd := mem_range_self r
      simp only [rd, Path.trans_range, Path.symm_range, mem_union] at this
      rcases this with ⟨t, h⟩ | ⟨t, h⟩ | ⟨t, h⟩
      · exact .inl (h ▸ rfl)
      · exact .inr (.inr (h ▸ rfl))
      · exact .inr (.inl (h ▸ rfl))
    have hx0 : G' (0, 0) = x := (hl 0).trans l.source
    have hx1 : G' (1, 0) = x := (hl 1).trans l.target
    let rF : Path e₀ e₀ :=
      { toFun := fun r => ⟨G' (rd r), hrd r⟩
        continuous_toFun := (G'.continuous.comp rd.continuous).subtype_mk _
        source' := Subtype.ext ((congrArg G' rd.source).trans hx0)
        target' := Subtype.ext ((congrArg G' rd.target).trans hx1) }
    have h1 : (rF.map j.continuous).Homotopic (Path.refl x) := by
      have := (SimplyConnectedSpace.paths_homotopic rF (Path.refl e₀)).map j
      exact this
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have h2 : (bot.map G'.continuous).Homotopic (rd.map G'.continuous) :=
      (SimplyConnectedSpace.paths_homotopic bot rd).map G'
    have h3 : ((bot.map G'.continuous).cast hx0.symm hx1.symm).Homotopic
        ((rd.map G'.continuous).cast hx0.symm hx1.symm) := h2.pathCast hx0.symm hx1.symm
    refine Path.Homotopic.Quotient.eq.2 ?_
    rw [show l = (bot.map G'.continuous).cast hx0.symm hx1.symm from
      Path.ext (funext fun s => (hl s).symm)]
    refine h3.trans ?_
    rwa [show (rd.map G'.continuous).cast hx0.symm hx1.symm = rF.map j.continuous from
      Path.ext (funext fun r => rfl)]
  · induction g using Path.Homotopic.Quotient.ind with | mk w => ?_
    obtain ⟨G, hG0, hGp⟩ := hF 0 (.const _ x) (w.toContinuousMap.comp .snd) fun c => w.source
    have hG : ∀ t, p (G (default, t)) = w t := fun t =>
      congrArg (fun f : C((Fin 0 → I) × I, B) => f (default, t)) hGp
    let l : Path x (G (default, 1)) := ⟨⟨fun t => G (default, t), by fun_prop⟩, hG0 default, rfl⟩
    let r : Path (⟨G (default, 1), (hG 1).trans w.target⟩ : p ⁻¹' {p x}) ⟨x, rfl⟩ :=
      PathConnectedSpace.somePath _ _
    refine ⟨Path.Homotopic.Quotient.mk (l.trans (r.map j.continuous)), ?_⟩
    have hr : (r.map j.continuous).map pC.continuous =
        (Path.refl (p x)).cast ((hG 1).trans w.target) rfl :=
      Path.ext (funext fun t => (r t).2)
    have hl : l.map pC.continuous = w.cast rfl ((hG 1).trans w.target) :=
      Path.ext (funext fun t => hG t)
    show Path.Homotopic.Quotient.mk ((l.trans (r.map j.continuous)).map pC.continuous) = _
    rw [Path.map_trans, hr, hl, Path.Homotopic.Quotient.eq]
    have h4 : (w.cast rfl ((hG 1).trans w.target)).trans
        ((Path.refl (p x)).cast ((hG 1).trans w.target) rfl) = w.trans (Path.refl (p x)) :=
      Path.ext (funext fun t => by simp [Path.trans_apply])
    rw [h4]
    exact ⟨Path.Homotopy.transRefl w⟩

end IsIBundle
