/-
Links of a marked surface with a diagram without crossings.
-/
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.MixedLemmas.Skein.Band
import Canon.Lemmas.MixedLemmas.Skein.DrawnBands
import Canon.Lemmas.MixedLemmas.Skein.ProjectedBands
import Canon.Lemmas.MixedLemmas.Skein.UntwistedFamily

/-!
# Links with a diagram without crossings

A link of a marked surface with a diagram without crossings is isotopic to one that is pushed onto
the curves of the diagram: its bands are made thin, so that they project injectively to the surface,
and then the heights over the surface are lowered to zero.

## Main results

* `MixedLemmas.Skein.IsDrawnBy.exists_isFlatlyDrawnBy`: links with a diagram without crossings.
-/

open scoped Manifold ContDiff Topology
open Set Function _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

section FixedEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n m : ℕ}

/-- A link of a marked surface whose bands move with their ends fixed remains a link of the marked
surface. -/
theorem isMarkedLinkParam_of_fixed_ends {B : Set F} {C : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → F × ℝ} (hs : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) C A)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (C u) (A u))
    (he : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → A u j p = A 0 j p)
    (h0 : IsMarkedLinkParam I B (C 0) (A 0)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsMarkedLinkParam I B (C u) (A u) := by
  refine ⟨hb u hu, fun j p hp q hq hpq h1 => ?_, fun j t ht => ?_, fun j => ?_⟩
  · rw [he u hu j p hp h1, he u hu j q hq (hpq ▸ h1)]
    exact h0.2.1 j p hp q hq hpq h1
  · obtain ⟨p, ⟨hp, hpt, hpB⟩, hpu⟩ := h0.2.2.1 j t ht
    refine ⟨p, ⟨hp, hpt, by rwa [he u hu j p hp (hpt ▸ ht)]⟩, fun q ⟨hq, hqt, hqB⟩ =>
      hpu q ⟨hq, hqt, by rwa [← he u hu j q hq (hqt ▸ ht)]⟩⟩
  · have hv : ∀ v ∈ Icc (0 : ℝ) 1, u * (1 - v) ∈ Icc (0 : ℝ) 1 := fun v hv =>
      ⟨mul_nonneg hu.1 (sub_nonneg.2 hv.2), mul_le_one₀ hu.2 (sub_nonneg.2 hv.2)
        (sub_le_self _ hv.1)⟩
    have h1 := isUntwistedBand_of_fixed_ends (I := I) (G := fun v => A (u * (1 - v)) j) ?_
      (fun v hv1 => ?_) (fun v hv1 p hp h1 => ?_) (by simpa using h0.2.2.2 j)
    · simpa using h1
    · have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          fun q : ℝ × ℝ × ℝ => ((u * (1 - q.1), q.2) : ℝ × ℝ × ℝ) :=
        ContDiff.contMDiff (by fun_prop)
      exact (hs.2 j).comp h2.contMDiffOn fun q hq => ⟨trivial, hq.2⟩
    · have h2 := hb _ (hv v hv1)
      exact HalfPlaneBand.isBandSystem_single (h2.2.1 j) (h2.2.2.1 j)
        (fun p hp q hq e => (h2.2.2.2.1 j j p hp q hq e).2) (h2.2.2.2.2.1 j)
    · exact (he _ (hv v hv1) j p hp h1).trans (he _ (hv 0 ⟨le_rfl, zero_le_one⟩) j p hp h1).symm

end FixedEnds

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {φ : ℝ → F → F}

/-- The push along a forward flow, with the heights lowered by a smooth function, as a
diffeomorphism of the thickened surface. -/
def IsForwardFlow.fibreDiffeo (h : IsForwardFlow o B φ) {η : F → ℝ}
    (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) :
    (F × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ) where
  toFun := fibrePush φ η
  invFun x := (φ (-Real.exp (x.2 + η x.1)) x.1, x.2 + η x.1)
  left_inv x := by
    have h1 : x.2 - η (push φ x) + η (push φ x) = x.2 := sub_add_cancel _ _
    simp only [fibrePush, h1]
    exact Prod.ext (h.apply_neg_apply _ _) rfl
  right_inv x := by
    have h1 : push φ (φ (-Real.exp (x.2 + η x.1)) x.1, x.2 + η x.1) = x.1 := by
      simpa [push] using h.apply_neg_apply (-Real.exp (x.2 + η x.1)) x.1
    simp only [fibrePush, h1, add_sub_cancel_right]
  contMDiff_toFun := by
    have h1 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (push φ) :=
      h.1.comp ((Real.contDiff_exp.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)
    exact h1.prodMk (contMDiff_snd.sub (hη.comp h1))
  contMDiff_invFun := by
    have h1 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun x : F × ℝ => x.2 + η x.1 :=
      contMDiff_snd.add (hη.comp contMDiff_fst)
    exact (h.1.comp ((Real.contDiff_exp.contMDiff.comp h1).neg.prodMk contMDiff_fst)).prodMk h1

/-- **A link with a diagram without crossings is isotopic to a flat one**: one that the push along
the boundary carries injectively onto flat bands about the curves of the diagram. -/
theorem IsDrawnBy.exists_isFlatlyDrawnBy [T2Space F] {L : MarkedLink (𝓡∂ 2) B}
    {D : SurfaceDiagram B} (h : IsDrawnBy o L D) (hD : D.crossings = ∅) :
    ∃ L' : MarkedLink (𝓡∂ 2) B, IsFlatlyDrawnBy o L' D.carrier ∧
      MarkedLinkClass.mk L' = MarkedLinkClass.mk L := by
  obtain ⟨φ, η, n, m, c, a, hφ, hη, hp, hL, hends, hdia⟩ := h
  obtain ⟨hcf, haf, he0, hDc, -⟩ := id hdia
  set Ψ := hφ.fibreDiffeo hη
  have hs := hp.1.comp_diffeomorph Ψ
  obtain ⟨δ, hδ, hinj⟩ := exists_injOn_fst_scaleSnd hs hcf haf (hdia.injOn_fst hD)
  -- the thin part of the link
  have hsub : ∀ T, IsSubStrip T (scaleSnd δ) := isSubStrip_scaleSnd hδ
  have h0 : ∀ t, scaleSnd δ (t, 0) = (t, 0) := fun t => Prod.ext rfl (mul_zero δ)
  have h₁ : IsMarkedLinkParam (𝓡∂ 2) B (fun i => c i ∘ scaleSnd δ) fun j => a j ∘ scaleSnd δ :=
    isMarkedLinkParam_comp hp hends (fun _ => (scaleSnd δ).contDiff) (fun _ => hsub _)
      (fun _ x => by ext <;> simp [scaleSnd]) id injective_id (fun _ => (scaleSnd δ).contDiff)
      (fun _ => hsub _) fun _ _ _ => Iff.rfl
  have hL₁ := mk_eq_mk_of_subset (L := ⟨_, n, m, _, _, h₁, rfl⟩) h₁ hp rfl hL hends
    (by simp only [relCoreSet, comp_apply, h0]) (by
      rw [hL]
      rintro _ (⟨i, s, t, ht, rfl⟩ | hx)
      · exact Or.inl ⟨i, s, δ * t, abs_le.2 ((hsub univ).mapsTo ⟨trivial, abs_le.1 ht⟩ :
          scaleSnd δ (s, t) ∈ univ ×ˢ Icc (-1) 1).2, rfl⟩
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨j, _, (hsub _).mapsTo hp, rfl⟩))
  have hproj := isBandSystem_fst (h₁.1.comp_diffeomorph Ψ)
    (fun i => isFlatBand_comp_scaleSnd (hs.1.1 i).contMDiffOn (hcf i) hδ)
    (fun j => isFlatBand_comp_scaleSnd (hs.2.1 j) (haf j) hδ) hinj
  -- the heights over the surface are lowered to zero
  let G : ℝ → F × ℝ → F × ℝ := fun u x => Ψ.symm ((Ψ x).1, (1 - u) * (Ψ x).2)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × F × ℝ => G q.1 q.2 :=
    Ψ.symm.contMDiff.comp ((contMDiff_fst.comp (Ψ.contMDiff.comp contMDiff_snd)).prodMk
      ((contMDiff_const.sub contMDiff_fst).mul
        (contMDiff_snd.comp (Ψ.contMDiff.comp contMDiff_snd))))
  have hG0 : ∀ x, G 0 x = x := fun x => by
    show Ψ.symm ((Ψ x).1, (1 - 0) * (Ψ x).2) = x
    rw [sub_zero, one_mul]
    exact Ψ.symm_apply_apply x
  have hGe : ∀ u x, (Ψ x).2 = 0 → G u x = x := fun u x hx => by
    show Ψ.symm ((Ψ x).1, (1 - u) * (Ψ x).2) = x
    rw [hx, mul_zero, ← hx]
    exact Ψ.symm_apply_apply x
  have hdef : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun u i p => G u (c i (scaleSnd δ p))) fun u j p => G u (a j (scaleSnd δ p)) :=
    ⟨fun i => hG.comp (contDiff_fst.contMDiff.prodMk ((h₁.1.1.1 i).comp contDiff_snd.contMDiff)),
      fun j => hG.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((h₁.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))⟩
  have hh : ∀ u, ContDiff ℝ ∞ fun h : ℝ => (1 - u) * h := fun u => by fun_prop
  have hbs : ∀ u, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i p => G u (c i (scaleSnd δ p)))
      fun j p => G u (a j (scaleSnd δ p)) := fun u =>
    (isBandSystem_of_fst (c := fun i p => ((Ψ (c i (scaleSnd δ p))).1,
      (1 - u) * (Ψ (c i (scaleSnd δ p))).2)) (a := fun j p => ((Ψ (a j (scaleSnd δ p))).1,
      (1 - u) * (Ψ (a j (scaleSnd δ p))).2)) hproj
      (fun i => (hh u).contMDiff.comp (contMDiff_snd.comp (Ψ.contMDiff.comp (h₁.1.1.1 i))))
      (fun i s t => congrArg (fun x => (1 - u) * (Ψ x).2) (h₁.1.1.2.1 i s t))
      fun j => (hh u).contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn
        (Ψ.contMDiff.comp_contMDiffOn (h₁.1.2.1 j)))).comp_diffeomorph Ψ.symm
  have hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B
      (fun i p => G u (c i (scaleSnd δ p))) fun j p => G u (a j (scaleSnd δ p)) := fun u hu => by
    refine isMarkedLinkParam_of_fixed_ends hdef (fun u _ => hbs u) (fun u _ j p hp h1 => ?_)
      (by simp only [hG0]; exact h₁) hu
    rw [hG0]
    exact hGe u _ (he0 j _ ((hsub _).mapsTo hp) h1)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hG1 : ∀ x, Ψ (G 1 x) = ((Ψ x).1, 0) := fun x => by
    rw [Ψ.apply_symm_apply, sub_self, zero_mul]
  refine ⟨⟨_, n, m, _, _, hpar 1 h1, rfl⟩, ⟨φ, η, n, m, _, _, hφ, hη, hpar 1 h1, rfl, fun j => ?_,
    fun x hx => ?_, ?_⟩, (Quot.sound ⟨n, m, _, _, hdef, hpar, ?_, rfl⟩).symm.trans hL₁⟩
  · have h2 : ∀ t, t = 0 ∨ t = 1 → G 1 (a j (scaleSnd δ (t, 0))) = a j (t, 0) := fun t ht => by
      rw [h0, hGe 1 _ (he0 j _ (mem_bandRect_end ht ⟨by norm_num, zero_le_one⟩) ht)]
    rw [h2 0 (.inl rfl), h2 1 (.inr rfl)]
    exact hends j
  · obtain ⟨z, -, rfl⟩ := (TangleStack.bandSystemSet_comp (G 1) (fun i => c i ∘ scaleSnd δ)
      fun j => a j ∘ scaleSnd δ).subset hx
    exact sub_eq_zero.1 (congrArg Prod.snd (hG1 z))
  · have h2 : relCoreSet (fun i p => G 1 (c i (scaleSnd δ p)))
      (fun j p => G 1 (a j (scaleSnd δ p))) =
        G 1 '' relCoreSet c a := by
      rw [← relCoreSet_comp]
      simp only [relCoreSet, h0]
    rw [h2, hDc, image_image]
    exact (congrArg _ (relCoreSet_comp Ψ c a)).trans ((image_image _ _ _).trans
      (image_congr fun x _ => (congrArg Prod.fst (hG1 x)).symm))
  · simp only [hG0]
    rfl

end MixedLemmas.Skein
