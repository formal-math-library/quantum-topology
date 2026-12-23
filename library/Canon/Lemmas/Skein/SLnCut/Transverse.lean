/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.LiftsDrawing
import Canon.Lemmas.Skein.SLnCut.LiftsTransverseDefs

/-!
# Transversality of webs passes to their lifts

A web is transverse to a subset `A` of the surface when it has a drawing transverse to it
(`Skein.FramedWeb.IsTransverse`).  This only depends on the oriented framed points over `A`, so
when the surface is cut along a part `A₁` of `A` every lift of such a web is transverse to the
preimage of the rest: this is what makes successive cuts possible.

## Main statements

* `Skein.IsTransverseDrawing.mono`: a part of the wall.
* `Skein.IsCutMap.isTransverse_of_mem_lifts`: the lifts are transverse to the rest of the wall.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ} {A A₁ : Set S}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The web `W` has a drawing transverse to `A`. -/
def FramedWeb.IsTransverse (A : Set S) (W : FramedWeb I S n) : Prop :=
  ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n),
    IsWebParam n c e ∧ W.frames = webFrames c e ∧ W.vertices = webVertices e ∧
      W.states = webStates e s ∧ IsTransverseDrawing A c e

omit [IsManifold I ∞ S] in
/-- Transversality to a wall is transversality to every part of it whose complement is closed. -/
theorem IsTransverseDrawing.mono (h : IsTransverseDrawing A c e) (hsub : A₁ ⊆ A)
    (hcl : IsClosed (A \ A₁)) : IsTransverseDrawing A₁ c e := by
  have key : ∀ {γ : ℝ → S} {t : ℝ}, γ t ∈ A₁ → IsTransverseAtB I A γ t →
      IsTransverseAtB I A₁ γ t := by
    rintro γ t ht ⟨U, hU, φ, hφ, hAU, hd⟩
    refine ⟨U ∩ (A \ A₁)ᶜ, Filter.inter_mem hU (hcl.isOpen_compl.mem_nhds fun hx => hx.2 ht), φ,
      hφ.mono inter_subset_left, ?_, hd⟩
    ext z
    constructor
    · rintro ⟨hz, hzU, hzA⟩
      exact ⟨⟨hzU, hzA⟩, ((Set.ext_iff.1 hAU z).1 ⟨hsub hz, hzU⟩).2⟩
    · rintro ⟨⟨hzU, hzA⟩, hz⟩
      have hzA' : z ∈ A := ((Set.ext_iff.1 hAU z).2 ⟨hzU, hz⟩).1
      exact ⟨by_contra fun hz1 => hzA ⟨hzA', hz1⟩, hzU, hzA⟩
  refine ⟨fun x hx => h.end_notMem x (hsub hx), fun i t ht => ?_, fun j t ht hA => ?_,
    fun p hp q hq hpA hqA hcc h2 => h.heights p hp q hq (hsub hpA) (hsub hqA) ?_ h2⟩
  · exact ⟨key ht (h.circle i t (hsub ht)).1, (h.circle i t (hsub ht)).2⟩
  · exact ⟨key hA (h.edge j t ht (hsub hA)).1, (h.edge j t ht (hsub hA)).2⟩
  · refine connectedComponentIn_eq (connectedComponentIn_mono _ hsub ?_)
    rw [hcc]
    exact mem_connectedComponentIn hqA

omit [IsManifold I ∞ S] in
/-- The derivative of a function of the surface along a framed curve. -/
theorem hasDerivAt_comp_velocity {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ}
    {t : ℝ} (hs : s ∈ 𝓝 t) {φ : S → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ) φ (F t).proj.1)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun r => (F r).proj) s) :
    HasDerivAt (φ ∘ fun r => (F r).proj.1)
      (show ℝ from mfderiv I 𝓘(ℝ) φ (F t).proj.1 (show E × ℝ from curveVelocity F s t).1) t := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun r => (F r).proj) t :=
    ((hF t (mem_of_mem_nhds hs)).mdifferentiableWithinAt (by simp)).mdifferentiableAt hs
  have h1 := hφ.hasMFDerivAt.comp t ((hasMFDerivAt_fst (F t).proj).comp t hd.hasMFDerivAt)
  have h2 : @Eq (E × ℝ) (curveVelocity F s t)
      (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun r => (F r).proj) t (1 : ℝ)) := by
    unfold curveVelocity
    rw [mfderivWithin_of_mem_nhds hs]
  have h3 : ∀ L : ℝ →L[ℝ] ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (φ ∘ fun r => (F r).proj.1) t L →
      HasDerivAt (φ ∘ fun r => (F r).proj.1) (L 1) t := fun L hL => by
    have h4 : HasFDerivAt (φ ∘ fun r => (F r).proj.1) L t := hasMFDerivAt_iff_hasFDerivAt.1 hL
    exact h4.hasDerivAt
  refine (h3 _ h1).congr_deriv ?_
  rw [h2]
  rfl

/-- Over a transverse wall the directions of a drawing are transverse and the framings are
vertical up to multiples of the directions. -/
theorem IsTransverseDrawing.exists_of_mem_frames (h : IsTransverseDrawing A c e)
    (hp : IsWebParam n c e) {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ webFrames c e)
    (hA : x.1.1 ∈ A) :
    ∃ U ∈ 𝓝 x.1.1, ∃ φ : S → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ φ U ∧ A ∩ U = {z ∈ U | φ z = 0} ∧
      mfderiv I 𝓘(ℝ) φ x.1.1 (show E × ℝ from x.2.1).1 ≠ 0 ∧
      ∃ a r : ℝ, 0 < r ∧ @Eq (E × ℝ) x.2.2 (a • (show E × ℝ from x.2.1) + ((0 : E), r)) := by
  have key : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ) (t : ℝ),
      IsFramedCurve F s → s ∈ 𝓝 t → IsTransverseAtB I A (fun r => (F r).proj.1) t →
      (∃ a r : ℝ, 0 < r ∧
        @Eq (E × ℝ) (F t).2 (a • (show E × ℝ from curveVelocity F s t) + ((0 : E), r))) →
      ∀ α β γ : ℝ, 0 < α → 0 < β →
      ∃ U ∈ 𝓝 (F t).proj.1, ∃ φ : S → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ φ U ∧
        A ∩ U = {z ∈ U | φ z = 0} ∧
        mfderiv I 𝓘(ℝ) φ (F t).proj.1 (α • (show E × ℝ from curveVelocity F s t)).1 ≠ 0 ∧
        ∃ a r : ℝ, 0 < r ∧
          @Eq (E × ℝ) (β • (show E × ℝ from (F t).2) + γ • (show E × ℝ from curveVelocity F s t))
            (a • (α • (show E × ℝ from curveVelocity F s t)) + ((0 : E), r)) := by
    rintro F s t hF hs ⟨U, hU, φ, hφ, hAU, d, hd0, hd⟩ ⟨a, r, hr, ha⟩ α β γ hα hβ
    have hφd : MDifferentiableAt I 𝓘(ℝ) φ (F t).proj.1 :=
      (hφ.contMDiffAt hU).mdifferentiableAt (by simp)
    refine ⟨U, hU, φ, hφ, hAU, ?_, (β * a + γ) / α, β * r, mul_pos hβ hr, ?_⟩
    · have he := (hasDerivAt_comp_velocity hs hφd hF.1).unique hd
      intro h0
      have h1 : α * d = 0 := by
        rw [← he]
        exact ((map_smul (mfderiv I 𝓘(ℝ) φ (F t).proj.1) α _).symm.trans h0 :)
      exact mul_ne_zero hα.ne' hd0 h1
    · rw [ha]
      have : ((0 : E), β * r) = β • ((0 : E), r) := by simp
      rw [this, smul_smul, div_mul_cancel₀ _ hα.ne']
      module
  obtain ⟨hc, he, -⟩ := hp
  rcases hx with hx | hx <;> obtain ⟨i, t, ht, α, β, γ, hα, hβ, rfl⟩ := mem_iUnion.1 hx
  · exact key (c i) univ t (hc i).1 Filter.univ_mem (h.circle i t hA).1 (h.circle i t hA).2 α β γ
      hα hβ
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact absurd hA (h0 ▸ h.end_notMem (i, false))
      · rcases eq_or_lt_of_le ht.2 with h1 | h1
        · exact absurd hA (h1.symm ▸ h.end_notMem (i, true))
        · exact ⟨h0, h1⟩
    exact key (e i) (Icc 0 1) t (he i).1 (Icc_mem_nhds ht'.1 ht'.2) (h.edge i t ht' hA).1
      (h.edge i t ht' hA).2 α β γ hα hβ

namespace IsCutMap

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {pr : S₀ → S} {A A₁ : Set S} {n : ℕ}
  {W : FramedWeb (𝓡∂ 2) S n} {U : FramedWeb (𝓡∂ 2) S₀ n}

/-- **The lifts of a transverse web are transverse** to the preimage of the rest of the wall. -/
theorem isTransverse_of_mem_lifts (hj : IsCutMap pr A₁)
    (hAb : Disjoint A ((𝓡∂ 2).boundary S)) (hW : W.IsTransverse A) (hU : U ∈ W.lifts pr) :
    U.IsTransverse (pr ⁻¹' (A \ A₁)) := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, -, hT⟩ := hW
  obtain ⟨mC, mE, c', e', s', hp', hf', hv', hs'⟩ := U.exists_param
  refine ⟨mC, mE, c', e', s', hp', hf', hv', hs', ?_⟩
  have hpr : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) pr x := fun x =>
    hj.contMDiff.mdifferentiableAt (by simp)
  have hend : ∀ x, pr (endFrame e' x).proj.1 ∉ A \ A₁ := by
    rintro x ⟨hxA, hxA₁⟩
    have hint : (endFrame e' x).proj.1 ∈ (𝓡∂ 2).interior S₀ := by
      rw [← (𝓡∂ 2).compl_boundary]
      exact fun hb => ((hj.mem_boundary_iff _).1 hb).elim (disjoint_left.1 hAb hxA) hxA₁
    have hvx : (endFrame e' x).proj ∈ U.vertices := by
      rw [hv']
      exact ⟨hint, x, rfl⟩
    rw [hU.2.1, mem_preimage, hv] at hvx
    obtain ⟨-, y, hy⟩ := hvx
    exact hT.end_notMem y (by rw [hy]; exact hxA)
  have key : ∀ (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)) (S' : Set ℝ) (t : ℝ),
      framedPoints F S' ⊆ webFrames c' e' → IsFramedCurve F S' → S' ∈ 𝓝 t →
      pr (F t).proj.1 ∈ A \ A₁ →
      IsTransverseAtB (𝓡∂ 2) (pr ⁻¹' (A \ A₁)) (fun r => (F r).proj.1) t ∧
      ∃ a r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (F t).2
        (a • (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity F S' t) + (0, r)) := by
    intro F S' t hFW hF hS' hA
    let v : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity F S' t
    let w : EuclideanSpace ℝ (Fin 2) × ℝ := (F t).2
    have hx : (⟨(F t).proj, v, w⟩ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)) ∈
        webFrames c' e' :=
      hFW ⟨t, mem_of_mem_nhds hS', 1, 1, 0, one_pos, one_pos,
        tangentPair_ext rfl (one_smul ℝ v).symm
          (show w = (1 : ℝ) • w + (0 : ℝ) • v by simp)⟩
    rw [← hf', hU.1, mem_preimage, hf] at hx
    obtain ⟨O, hO, φ, hφ, hAO, hd, a, r, hr, hfr⟩ := hT.exists_of_mem_frames hp hx hA.1
    have hfst : ∀ u : EuclideanSpace ℝ (Fin 2) × ℝ,
        (show EuclideanSpace ℝ (Fin 2) × ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) (F t).proj u).1 =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) pr (F t).proj.1 u.1 := fun u => by
      rw [mfderiv_prodMap (hpr _) mdifferentiableAt_id]
      rfl
    refine ⟨?_, a, r, hr, ?_⟩
    · have hφd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) φ (pr (F t).proj.1) :=
        (hφ.contMDiffAt hO).mdifferentiableAt (by simp)
      refine ⟨pr ⁻¹' O ∩ pr ⁻¹' A₁ᶜ, ?_, φ ∘ pr, ?_, ?_,
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ) (φ ∘ pr) (F t).proj.1 v.1), ?_,
        hasDerivAt_comp_velocity hS' (hφd.comp _ (hpr _)) hF.1⟩
      · exact Filter.inter_mem (hj.continuous.continuousAt.preimage_mem_nhds hO)
          ((hj.isClosed_wall.isOpen_compl.preimage hj.continuous).mem_nhds hA.2)
      · exact (hφ.comp hj.contMDiff.contMDiffOn fun z hz => hz.1)
      · ext z
        constructor
        · rintro ⟨⟨hzA, -⟩, hzO, hz₁⟩
          exact ⟨⟨hzO, hz₁⟩, ((Set.ext_iff.1 hAO (pr z)).1 ⟨hzA, hzO⟩).2⟩
        · rintro ⟨⟨hzO, hz₁⟩, hz⟩
          exact ⟨⟨((Set.ext_iff.1 hAO (pr z)).2 ⟨hzO, hz⟩).1, hz₁⟩, hzO, hz₁⟩
      · rw [mfderiv_comp _ hφd (hpr _)]
        intro h0
        refine hd ?_
        exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ) φ (pr (F t).proj.1)) (hfst v) :).trans h0
    · refine hj.injective_mfderiv_prodMap (F t).proj ?_
      refine (hfr :).trans ((map_add _ _ _).trans ?_).symm
      exact congrArg₂ _ (map_smul _ _ _) (hj.mfderiv_prodMap_vertical _ r)
  refine ⟨fun x hx => hend x hx, fun i t ht => key (c' i) univ t ?_ (hp'.1 i).1 Filter.univ_mem ht,
    fun i t ht hA => key (e' i) (Icc 0 1) t ?_ (hp'.2.1 i).1 (Icc_mem_nhds ht.1 ht.2) hA,
    fun p hp₁ q hq₁ hpA hqA hcc h2 => ?_⟩
  · exact fun x hx => Or.inl (mem_iUnion.2 ⟨i, hx⟩)
  · exact fun x hx => Or.inr (mem_iUnion.2 ⟨i, hx⟩)
  · have hc : ∀ z : S₀ × ℝ, z ∈ Sigma.fst '' webFrames c' e' →
        Prod.map pr id z ∈ Sigma.fst '' webFrames c e := fun z hz => by
      rw [← hf]
      exact (hj.mem_carrier_of_mem_lifts hU).1 (by rw [FramedWeb.carrier, hf']; exact hz)
    have h3 := hT.heights _ (hc p hp₁) _ (hc q hq₁) hpA.1 hqA.1
      (connectedComponentIn_eq <| by
        refine (isPreconnected_connectedComponentIn.image pr hj.continuous.continuousOn
          |>.subset_connectedComponentIn ⟨p.1, mem_connectedComponentIn hpA, rfl⟩ ?_)
          ⟨q.1, hcc ▸ mem_connectedComponentIn hqA, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        exact (connectedComponentIn_subset _ _ hz).1) h2
    exact Prod.ext (hj.eq_of_notMem_wall (congrArg Prod.fst h3) hpA.2) h2

end IsCutMap

end Skein
