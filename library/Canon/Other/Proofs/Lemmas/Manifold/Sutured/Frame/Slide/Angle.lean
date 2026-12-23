import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic
import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# The angle along a move in slide boxes

On the part of a slide box in the piece a sheet map has a continuous angle. So a map that moves
points only inside disjoint boxes changes it by a continuous angle, which is zero at fixed points.

## Main results

* `Canon.Sutured.exists_angleChange`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {ι : Type} [Fintype ι] {Λ : ι → ℝ}
  {f : ι → OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A move inside disjoint slide boxes changes a sheet map on the piece by a continuous angle. -/
theorem exists_angleChange (hφ : P.IsSheet φ) (hΛ : ∀ b, 0 ≤ Λ b)
    (hbox : ∀ b, slideBox (Λ b) ⊆ (f b).source)
    (hd : Pairwise fun b b' => Disjoint (f b '' slideBox (Λ b)) (f b' '' slideBox (Λ b')))
    (hnn : ∀ b, ∀ p ∈ slideBox (Λ b), (0 ≤ P.height (f b p) ↔ 0 ≤ p.2))
    {G : N → N} {T : ι → ℂ × ℝ → ℂ × ℝ} (hTc : ∀ b, Continuous (T b))
    (hT2 : ∀ b p, (T b p).2 = p.2) {K : ι → Set (ℂ × ℝ)}
    (hK : ∀ b, K b ⊆ {p | |p.1.re| < Λ b ∧ |p.1.im| < 3 ∧ |p.2| < 1})
    (hGe : ∀ b, ∀ p ∈ slideBox (Λ b), T b p ∈ slideBox (Λ b) ∧ G (f b p) = f b (T b p))
    (hGfix : ∀ x, (∀ b, x ∉ f b '' K b) → G x = x) :
    ∃ ψ : N → ℝ, ContinuousOn ψ P.side ∧ (∀ x, G x = x → ψ x = 0) ∧
      ∀ x ∈ P.side, Complex.exp (ψ x * Complex.I) * φ x = φ (G x) := by
  classical
  have hsub : ∀ b, K b ⊆ slideBox (Λ b) := fun b p hp =>
    ⟨(hK b hp).1.le, (hK b hp).2.1.le, (hK b hp).2.2.le⟩
  set B : ι → Set (ℂ × ℝ) := fun b => slideBox (Λ b) ∩ {p | 0 ≤ p.2}
  have hBc : ∀ b, IsCompact (B b) := fun b => by
    have : slideBox (Λ b) = (Complex.equivRealProdCLM.toHomeomorph ⁻¹'
        (Icc (-Λ b) (Λ b) ×ˢ Icc (-3 : ℝ) 3)) ×ˢ Icc (-1 : ℝ) 1 := by
      ext p
      simp [slideBox, abs_le]
      tauto
    refine IsCompact.inter_right ?_ (isClosed_le continuous_const continuous_snd)
    rw [this]
    exact ((Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage).2
      (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  have hBv : ∀ b, Convex ℝ (B b) := fun b => by
    have : B b = (LinearMap.comp Complex.reLm (LinearMap.fst ℝ ℂ ℝ)) ⁻¹' Icc (-Λ b) (Λ b) ∩
        (LinearMap.comp Complex.imLm (LinearMap.fst ℝ ℂ ℝ)) ⁻¹' Icc (-3 : ℝ) 3 ∩
        (LinearMap.snd ℝ ℂ ℝ) ⁻¹' Icc (0 : ℝ) 1 := by
      ext p
      simp only [B, slideBox, mem_inter_iff, mem_ofPred_eq, abs_le, mem_preimage, mem_Icc,
        LinearMap.coe_comp, comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        Complex.reLm_coe, Complex.imLm_coe]
      constructor
      · rintro ⟨⟨h1, h2, -, h3⟩, h4⟩
        exact ⟨⟨h1, h2⟩, h4, h3⟩
      · rintro ⟨⟨h1, h2⟩, h4, h3⟩
        exact ⟨⟨h1, h2, by linarith, h3⟩, h4⟩
    rw [this]
    exact (((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)).inter
      ((convex_Icc _ _).linear_preimage _)
  have hlift : ∀ b, ∃ θ : ℂ × ℝ → ℝ, ContinuousOn θ (B b) ∧
      ∀ p ∈ B b, Complex.exp (θ p * Complex.I) = φ (f b p) := by
    intro b
    have h0 : ((0, 0) : ℂ × ℝ) ∈ B b :=
      ⟨⟨by simpa using hΛ b, by simp, by simp⟩, le_rfl (a := (0 : ℝ))⟩
    have := (hBv b).contractibleSpace ⟨_, h0⟩
    have := (hBv b).locallyPathConnectedSpace
    let k : B b → Circle := fun p => ⟨φ (f b p), mem_sphere_zero_iff_norm.2
      (hφ.norm_eq_one _ ((hnn b p p.2.1).2 p.2.2))⟩
    have hk : Continuous k := Continuous.subtype_mk (hφ.contMDiff.continuous.comp
      ((f b).continuousOn.comp_continuous continuous_subtype_val
        fun p => hbox b p.2.1)) _
    obtain ⟨θ, hθ, hθk⟩ := exists_circleExp_lift hk ⟨_, h0⟩
    refine ⟨fun p => if h : p ∈ B b then 2 * Real.pi * θ ⟨p, h⟩ else 0, ?_, fun p hp => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_const (y := 2 * Real.pi)).mul hθ).congr fun p => by simp [p.2]
    · simp only [dif_pos hp, ← Circle.coe_exp, hθk]
      rfl
  choose θ hθc hθe using hlift
  set ψ : N → ℝ := fun x => if h : ∃ b, x ∈ f b '' slideBox (Λ b) then
    θ h.choose (T h.choose ((f h.choose).symm x)) - θ h.choose ((f h.choose).symm x) else 0
  have hψin : ∀ b, ∀ p ∈ slideBox (Λ b), ψ (f b p) = θ b (T b p) - θ b p := fun b p hp => by
    have h : ∃ b', f b p ∈ f b' '' slideBox (Λ b') := ⟨b, mem_image_of_mem _ hp⟩
    have hb : h.choose = b := by_contra fun hne =>
      disjoint_left.1 (hd hne) h.choose_spec (mem_image_of_mem _ hp)
    simp only [ψ, dif_pos h]
    rw [hb, (f b).left_inv (hbox b hp)]
  have hψ0 : ∀ x, (∀ b, x ∉ f b '' slideBox (Λ b)) → ψ x = 0 := fun x hx =>
    dif_neg fun ⟨b, hb⟩ => hx b hb
  have hψfix : ∀ x, G x = x → ψ x = 0 := fun x hx => by
    by_cases h : ∃ b, x ∈ f b '' slideBox (Λ b)
    · obtain ⟨b, p, hp, rfl⟩ := h
      obtain ⟨hgp, hGp⟩ := hGe b p hp
      rw [hψin b p hp, (f b).injOn (hbox b hgp) (hbox b hp)
        (hGp.symm.trans hx), sub_self]
    · push Not at h
      exact hψ0 x h
  have hψe : ∀ x ∈ P.side, Complex.exp (ψ x * Complex.I) * φ x = φ (G x) := fun x hx => by
    by_cases h : ∃ b, x ∈ f b '' slideBox (Λ b)
    · obtain ⟨b, p, hp, rfl⟩ := h
      obtain ⟨hgp, hGp⟩ := hGe b p hp
      have hp0 : 0 ≤ p.2 := (hnn b p hp).1 hx
      rw [hψin b p hp, hGp, ← hθe b p ⟨hp, hp0⟩,
        ← hθe b (T b p) ⟨hgp, show 0 ≤ (T b p).2 by rw [hT2 b p]; exact hp0⟩,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · push Not at h
      rw [hψ0 x h, hGfix x fun b hb => h b (image_mono (hsub b) hb)]
      simp
  have hψc : ContinuousOn ψ P.side := by
    let U : ι → Set (ℂ × ℝ) := fun b => {p | |p.1.re| < Λ b ∧ |p.1.im| < 3 ∧ |p.2| < 1}
    have hU : ∀ b, IsOpen (f b '' U b) ∧ U b ⊆ slideBox (Λ b) := fun b => by
      have hs : U b ⊆ slideBox (Λ b) := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      refine ⟨(f b).isOpen_image_of_subset_source ?_ (hs.trans (hbox b)), hs⟩
      exact (isOpen_lt (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter <|
        (isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
    let Q : Option ι → Set N := fun o => o.elim (P.side \ ⋃ b, f b '' U b) fun b => f b '' B b
    have hQ : P.side ⊆ ⋃ o, Q o := fun x hx => by
      by_cases h : x ∈ ⋃ b, f b '' U b
      · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨some b, p, ⟨(hU b).2 hp, (hnn b p ((hU b).2 hp)).1 hx⟩, rfl⟩
      · exact mem_iUnion.2 ⟨none, hx, h⟩
    refine ((locallyFinite_of_finite Q).continuousOn_iUnion (fun o => ?_) fun o => ?_).mono hQ
    · cases o with
      | none =>
        exact (P.isCompact_side.diff (isOpen_iUnion fun b => (hU b).1)).isClosed
      | some b =>
        exact ((hBc b).image_of_continuousOn ((f b).continuousOn.mono
          fun p hp => hbox b hp.1)).isClosed
    · cases o with
      | none =>
        refine continuousOn_const.congr fun x hx => hψfix x (hGfix x fun b hb => hx.2 ?_)
        exact mem_iUnion.2 ⟨b, image_mono (hK b) hb⟩
      | some b =>
        have hsym : ContinuousOn (f b).symm (f b '' B b) := (f b).continuousOn_symm.mono
          (image_subset_iff.2 fun p hp => (f b).map_source (hbox b hp.1))
        have hmaps : MapsTo (f b).symm (f b '' B b) (B b) := by
          rintro _ ⟨p, hp, rfl⟩
          rwa [(f b).left_inv (hbox b hp.1)]
        refine ((((hθc b).comp (hTc b).continuousOn fun p hp =>
          ⟨(hGe b p hp.1).1, show 0 ≤ (T b p).2 by rw [hT2 b p]; exact hp.2⟩).comp hsym
            hmaps).sub ((hθc b).comp hsym hmaps)).congr ?_
        rintro _ ⟨p, hp, rfl⟩
        simp [hψin b p hp.1, (f b).left_inv (hbox b hp.1)]
  exact ⟨ψ, hψc, hψfix, hψe⟩

end Canon.Sutured

end
