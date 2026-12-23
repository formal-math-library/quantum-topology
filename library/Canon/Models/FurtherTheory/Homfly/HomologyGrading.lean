/-
The grading of the framed HOMFLYPT skein by first homology.
-/
import Canon.Lemmas.Goldman.Turaev.CoreHomotopy
import Canon.Lemmas.Skein.Fibred.SkeinPosition
import Canon.Models.FurtherTheory.Homfly.HomologyGrading.RunsAlong
import Mathlib.Algebra.DirectSum.Module

/-!
# The grading of the framed HOMFLYPT skein by first homology

The three relations of the skein involve only links of one class in the first homology of the
three-manifold, the sum of the classes of the components: a crossing and its smoothing differ inside
a ball.  So the skein is the direct sum of the spans of the links of each class.  The classes may
also be read in another space, as for a thickened surface in the surface.

## Main definitions and results

* `FurtherTheory.SkeinHomology.sum_clsMap_eq_of_triple`: smoothing keeps the total class.
* `FurtherTheory.SkeinHomology.homologyPiece`: the span of the links of one class.
* `FurtherTheory.SkeinHomology.isInternal_homologyPiece`: the skein is the direct sum of these
  pieces.
-/

noncomputable section

namespace FurtherTheory.SkeinHomology

open scoped Manifold ContDiff
open FirstHomology FirstHomology.Singular Set Function Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}

/-- The oriented smoothing of a crossing keeps the total class in homology. -/
theorem sum_clsMap_eq_of_triple {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M} {bz : Fin m → ℝ × ℝ → M}
    (h : IsFramedSkeinTriple o bp bm bz) (hp : IsBandFamily I bp) (hz : IsBandFamily I bz) :
    ∑ i, clsMap ℤ (hp.coreLoop i) = ∑ j, clsMap ℤ (hz.coreLoop j) := by
  obtain ⟨φ, hφ, -, -, -, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, h₁⟩, ⟨i₂, t₂, c₂, e₂, hc₂, he₂, h₂⟩,
    hP, -, -, -, hpz, hzp⟩ := h
  set ψ := Function.invFunOn φ standardBall with hψ
  have hψl : ∀ q ∈ standardBall, ψ (φ q) = q := hφ.2.2.leftInvOn_invFunOn
  have hψc : ContinuousOn ψ (φ '' standardBall) := by
    refine continuousOn_iff_isClosed.2 fun t ht =>
      ⟨φ '' (standardBall ∩ t),
        ((isCompact_standardBall.inter_right ht).image hφ.1.continuous).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      exact ⟨⟨q, ⟨hq, by rwa [mem_preimage, hψl q hq] at hx⟩, rfl⟩, q, hq, rfl⟩
    · rintro ⟨⟨q, ⟨hq, hqt⟩, rfl⟩, hx⟩
      exact ⟨by rwa [mem_preimage, hψl q hq], hx⟩
  obtain ⟨f, hf⟩ := exists_potential ⟨φ, hφ.1.continuous⟩ hψc hψl
  refine toOpc_injective ?_
  rw [map_sum, map_sum, Finset.sum_congr rfl fun i _ => toOpc_clsMap (hp.coreLoop i)
    (γ := centre hp i) (hp.coreLoop_exp i), Finset.sum_congr rfl fun j _ =>
    toOpc_clsMap (hz.coreLoop j) (γ := centre hz j) (hz.coreLoop_exp j)]
  refine sum_arc_eq_of_runsAlong hp hz (isCompact_standardBall.image hφ.1.continuous).isClosed hf
    hpz hzp ![i₁, i₂] ![t₁ + c₁ * (-3), t₂ + c₂ * (-3)] ![t₁ + c₁ * 3, t₂ + c₂ * 3] fun i s => ?_
  have hs : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  constructor
  · rintro ⟨x, hx, hxe⟩
    rcases Fibred.exists_strand_of_core_eq hp hφ.2.2 he₁ he₂
      (fun x hx s hs => (h₁ x hx s hs).1) (fun y hy s hs => (h₂ y hy s hs).1) hP hx hxe.symm with
      ⟨u, hu, -, rfl, k, hk⟩ | ⟨u, hu, -, rfl, k, hk⟩
    · refine ⟨0, rfl, -k, ?_, ?_⟩ <;> simp <;> nlinarith [hu.1, hu.2]
    · refine ⟨1, rfl, -k, ?_, ?_⟩ <;> simp <;> nlinarith [hu.1, hu.2]
  · have hmem : ∀ (i : Fin n) (t c ε : ℝ) (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)), 0 < c →
        (∀ x ∈ Icc (-3 : ℝ) 3, S (x, 0) ∈ standardBall) →
        (∀ x ∈ Icc (-3 : ℝ) 3, bp i (t + c * x, ε * 0) = φ (S (x, 0))) →
        ∀ r : ℤ, t + c * (-3) + r ≤ s → s ≤ t + c * 3 + r → bp i (s, 0) ∈ φ '' standardBall := by
      intro i t c ε S hc hS hb r h3 h4
      have hx : (s - r - t) / c ∈ Icc (-3 : ℝ) 3 :=
        ⟨by rw [le_div_iff₀ hc]; linarith, by rw [div_le_iff₀ hc]; linarith⟩
      refine ⟨_, hS _ hx, ?_⟩
      rw [← hb _ hx, mul_zero, mul_div_cancel₀ _ hc.ne', add_sub_cancel, sub_eq_add_neg,
        ← Int.cast_neg, apply_add_int_of_periodic (hp.2.1 i)]
    rintro ⟨k, rfl, r, h3, h4⟩
    fin_cases k
    · exact hmem _ _ _ e₁ overStrip hc₁
        (fun x hx => overStrip_mem_standardBall ⟨hx, by norm_num, zero_le_one⟩)
        (fun x hx => (h₁ x hx 0 hs).1) r h3 h4
    · exact hmem _ _ _ e₂ underStrip hc₂
        (fun x hx => underStrip_mem_standardBall ⟨hx, by norm_num, zero_le_one⟩)
        (fun x hx => (h₂ x hx 0 hs).1) r h3 h4

/-- Homotopic loops have one class. -/
theorem clsMap_eq_of_homotopic {X : Type} [TopologicalSpace X] {κ κ' : C(Circle, X)}
    (h : κ.Homotopic κ') : clsMap ℤ κ = clsMap ℤ κ' := by
  rw [clsMap, clsMap, H1map_eq_of_homotopic ℤ h]

variable {R : Type*} [CommRing R] (o) (a z δ : R) {X : Type} [TopologicalSpace X] (g : C(M, X))

/-- The combinations of the links whose components are taken by `g` to loops of the total class `h`
in first homology. -/
def homologyPiece (h : H1 ℤ X) : Submodule R (FramedSkein o a z δ) :=
  Submodule.span R {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
    ∑ i, clsMap ℤ (g.comp (hb.coreLoop i)) = h ∧ x = FramedSkein.mk o a z δ b hb}

variable {o a z δ}

/-- The class of a link in homology extends to a linear map which sorts the links by it. -/
theorem exists_homology_decomposition :
    ∃ D : FramedSkein o a z δ →ₗ[R] H1 ℤ X →₀ FramedSkein o a z δ,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
        D (FramedSkein.mk o a z δ b hb) = Finsupp.single (∑ i, clsMap ℤ (g.comp (hb.coreLoop i)))
          (FramedSkein.mk o a z δ b hb) := by
  have hg : ∀ {κ κ' : C(Circle, M)}, κ.Homotopic κ' →
      clsMap ℤ (g.comp κ) = clsMap ℤ (g.comp κ') := fun h =>
    clsMap_eq_of_homotopic ((ContinuousMap.Homotopic.refl g).comp h)
  let f : OrientedLinkClass I M → H1 ℤ X →₀ FramedSkein o a z δ :=
    Quotient.lift (fun L => Finsupp.single (∑ i, clsMap ℤ (g.comp (L.2.2.coreLoop i)))
      (FramedSkein.mk o a z δ L.2.1 L.2.2)) fun L L' h => by
    refine congrArg₂ Finsupp.single ?_ (FramedSkein.mk_congr o a z δ (Quotient.sound h))
    induction h with
    | rel L L' h =>
      obtain ⟨G, σ, e, hG, hGb, -, h0, h1⟩ := h
      refine Fintype.sum_equiv σ _ _ fun i => hg ?_
      have hh := IsBandFamily.coreLoop_homotopic_of_family (fun i => (hG i).continuous) hGb i
      have e0 : (hGb 0 (by simp)).coreLoop i = L.2.2.coreLoop i :=
        L.2.2.eq_coreLoop i fun s => by rw [IsBandFamily.coreLoop_exp, h0]
      have e1 : (hGb 1 (by simp)).coreLoop i = L'.2.2.coreLoop (σ i) :=
        L'.2.2.eq_coreLoop _ fun s => by rw [IsBandFamily.coreLoop_exp, h1, mul_zero]
      rwa [e0, e1] at hh
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨FramedSkein.lift f ?_ ?_ ?_, fun n b hb => FramedSkein.lift_mk ..⟩
  · intro n m bp bm bz hp hm hz h
    have h1 : ∑ i, clsMap ℤ (g.comp (hp.coreLoop i)) = ∑ i, clsMap ℤ (g.comp (hm.coreLoop i)) :=
      Finset.sum_congr rfl fun i _ => hg (h.homotopic_coreLoop hp hm i)
    have h2 : ∑ i, clsMap ℤ (g.comp (hp.coreLoop i)) = ∑ j, clsMap ℤ (g.comp (hz.coreLoop j)) := by
      simp only [← H1map_clsMap, ← map_sum, sum_clsMap_eq_of_triple h hp hz]
    show Finsupp.single _ (FramedSkein.mk o a z δ bp hp) -
      Finsupp.single _ (FramedSkein.mk o a z δ bm hm) =
      z • Finsupp.single _ (FramedSkein.mk o a z δ bz hz)
    rw [← h1, ← h2, ← Finsupp.single_sub, FramedSkein.mk_triple hp hm hz h, Finsupp.smul_single]
  · intro n b k c hb hc h
    show Finsupp.single _ (FramedSkein.mk o a z δ (update b k c) hc) =
      a • Finsupp.single _ (FramedSkein.mk o a z δ b hb)
    rw [FramedSkein.mk_twist hb hc h, Finsupp.smul_single]
    exact congrArg (fun t => Finsupp.single t _)
      (Finset.sum_congr rfl fun i _ => hg (h.homotopic_coreLoop hb hc i))
  · intro n b φ hb hb' hφ hd
    show Finsupp.single (∑ i, clsMap ℤ (g.comp (hb'.coreLoop i))) (FramedSkein.mk o a z δ _ hb') =
      δ • Finsupp.single _ (FramedSkein.mk o a z δ b hb)
    rw [FramedSkein.mk_circle hb hb' hφ hd, Finsupp.smul_single, Fin.sum_univ_add, Fin.sum_univ_one,
      hg (homotopic_coreLoop_circleBand hφ.1.continuous hb' 0)]
    have h0 : clsMap ℤ (g.comp (ContinuousMap.const Circle (φ 0))) = 0 :=
      LinearMap.congr_fun (H1map_const ℤ (g (φ 0))) _
    rw [h0, add_zero]
    refine congrArg (fun t => Finsupp.single t _) (Finset.sum_congr rfl fun i _ =>
      congrArg (fun κ => clsMap ℤ (g.comp κ)) (hb.eq_coreLoop i fun s => ?_))
    rw [IsBandFamily.coreLoop_exp, Fin.append_left]

/-- The skein is the direct sum of the spans of the links of each class in homology. -/
theorem isInternal_homologyPiece [DecidableEq (H1 ℤ X)] :
    DirectSum.IsInternal (homologyPiece o a z δ g) := by
  obtain ⟨D, hD⟩ := exists_homology_decomposition (o := o) (a := a) (z := z) (δ := δ) g
  have hval : ∀ k, ∀ x ∈ homologyPiece o a z δ g k, D x = Finsupp.single k x := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨n, b, hb, rfl, rfl⟩ := hx; exact hD n b hb
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, Finsupp.single_add]
    | smul c x _ hx => rw [map_smul, hx, Finsupp.smul_single]
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · refine iSupIndep_def.2 fun k => Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hker : (⨆ (l) (_ : l ≠ k), homologyPiece o a z δ g l) ≤
        LinearMap.ker ((Finsupp.lapply k).comp D) := iSup₂_le fun l hl y hy => by
      simp [hval l y hy, Finsupp.single_eq_of_ne hl.symm]
    simpa [hval k x hx] using hker hx'
  · refine eq_top_iff.2 fun x _ => ?_
    have h : (⨆ k, homologyPiece o a z δ g k).mkQ = 0 := FramedSkein.hom_ext fun n b hb =>
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem _
        (Submodule.subset_span ⟨n, b, hb, rfl, rfl⟩))
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h x)

end FurtherTheory.SkeinHomology

end
