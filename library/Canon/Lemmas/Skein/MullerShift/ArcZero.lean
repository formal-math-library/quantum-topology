/-
An arc with both states `+` in the box of a half-disc at the boundary makes the class zero.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Skein.HalfDiscInsertion
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.MullerShift.HalfPlanePlus
import Canon.Lemmas.Tangle.GraphVelocity

/-!
# An arc with both states `+` next to a boundary point

Let `ψ` be an oriented half-disc of the surface and `f` a change of heights.  An arc of a stated
tangle which lies in the image under `ψ × f` of the box of the standard pictures is the image of
an arc of the half-plane.  If both its states are `+`, the class of the latter is zero
(`Skein.StatedSkein.mk_eq_zero_of_forall_plus_halfPlane`); if in addition the other components
stay away from the image of the standard half-ball and have no end between the heights of the box
over the same boundary component, insertion shows that the class of the whole tangle is zero.

## Main statements

* `Skein.IsOrientedHalfDisc.exists_contMDiffOn_leftInverse`: the smooth inverse of an oriented
  half-disc on the image of the standard half-disc.
* `Skein.StatedSkein.mk_eq_zero_of_plus_arc_in_halfBox`: the class is zero.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanHalfSpace 2 → S}

/-- An oriented half-disc has on the image of the standard half-disc an inverse which is smooth
within this image. -/
theorem IsOrientedHalfDisc.exists_contMDiffOn_leftInverse (hψ : IsOrientedHalfDisc o ψ) :
    ∃ inv : S → EuclideanHalfSpace 2,
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ inv (ψ '' standardHalfDisc) ∧
      ∀ x ∈ standardHalfDisc, inv (ψ x) = x := by
  set inv := Function.invFunOn ψ standardHalfDisc
  have hinv : ∀ x ∈ standardHalfDisc, inv (ψ x) = x := fun x hx =>
    hψ.2.2.1.leftInvOn_invFunOn hx
  have hc : ContinuousOn inv (ψ '' standardHalfDisc) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨ψ '' (standardHalfDisc ∩ t),
      ((TwoPunctures.isCompact_standardHalfDisc.inter_right ht).image
        hψ.1.continuous).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      rw [mem_preimage, hinv x hx] at hy
      exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
      exact ⟨by rwa [mem_preimage, hinv x hx], x, hx, rfl⟩
  refine ⟨inv, ?_, hinv⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, g, hUo, hxU, -, hg, hgs⟩ := Manifold.HalfSpace.exists_contMDiffOn_leftInverse hψ.1
    (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hψ.2.1 x) Filter.univ_mem
  have hnhds : inv ⁻¹' U ∈ 𝓝[ψ '' standardHalfDisc] (ψ x) :=
    (hc _ ⟨x, hx, rfl⟩).preimage_mem_nhdsWithin (hUo.mem_nhds (by rwa [hinv x hx]))
  have hsub : ψ '' standardHalfDisc ∩ inv ⁻¹' U ⊆ ψ '' U := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzU⟩
    exact ⟨z, by rwa [mem_preimage, hinv z hz] at hzU, rfl⟩
  have heq : ∀ y ∈ ψ '' standardHalfDisc ∩ inv ⁻¹' U, inv y = g y := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzU⟩
    rw [mem_preimage, hinv z hz] at hzU
    rw [hinv z hz, hg z hzU]
  exact (((hgs.mono hsub).congr heq) _ ⟨⟨x, hx, rfl⟩, by rwa [mem_preimage, hinv x hx]⟩
    ).mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin hnhds)

/-- A rectangle of a boundary tangle in the image of the box of the standard pictures is the
image of a tangle of the half-plane with one rectangle in this box. -/
theorem IsTangleParam.exists_preimage_halfBox {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (j : Fin m)
    (hψ : IsOrientedHalfDisc o ψ) {f : ℝ → ℝ} (hf : IsHeightChange f)
    (hbox : a j '' bandRect ⊆ Prod.map ψ f ''
      {p : EuclideanHalfSpace 2 × ℝ | (∀ k, |p.1.val k| ≤ 2) ∧ |p.2 - 1 / 2| ≤ 3 / 4}) :
    ∃ ρ : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ,
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => ρ) ∧
      ∀ p ∈ bandRect, ((∀ k, |(ρ p).1.val k| ≤ 2) ∧ |(ρ p).2 - 1 / 2| ≤ 3 / 4) ∧
        Prod.map ψ f (ρ p) = a j p := by
  obtain ⟨⟨-, hsm, hder, hemb, hb, -⟩, hends, hmono, hheight⟩ := h
  obtain ⟨inv, hinv, hleft⟩ := hψ.exists_contMDiffOn_leftInverse
  obtain ⟨G, hG, hGs⟩ := exists_leftInverse_of_deriv_pos hf.1 hf.2
  let ρ : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ := fun p => (inv (a j p).1, G (a j p).2)
  have hρ : ∀ p ∈ bandRect, ((∀ k, |(ρ p).1.val k| ≤ 2) ∧ |(ρ p).2 - 1 / 2| ≤ 3 / 4) ∧
      Prod.map ψ f (ρ p) = a j p := by
    intro p hp
    obtain ⟨q, hq, he⟩ := hbox ⟨p, hp, rfl⟩
    have e : ρ p = q := by
      simp only [ρ, ← he, Prod.map_fst, Prod.map_snd, hG,
        hleft q.1 fun k => (hq.1 k).trans (by norm_num)]
    exact ⟨e ▸ hq, e ▸ he⟩
  have hD : ∀ p ∈ bandRect, (ρ p).1 ∈ standardHalfDisc := fun p hp k =>
    ((hρ p hp).1.1 k).trans (by norm_num)
  have hsm' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ρ bandRect := by
    refine (hinv.comp (contMDiff_fst.comp_contMDiffOn (hsm j)) fun p hp =>
      ⟨(ρ p).1, hD p hp, congrArg Prod.fst (hρ p hp).2⟩).prodMk ?_
    intro p hp
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ G (a j p).2 := by
      rw [show (a j p).2 = f (ρ p).2 from (congrArg Prod.snd (hρ p hp).2).symm]
      exact (hGs _).contMDiffAt
    exact h1.comp_contMDiffWithinAt p ((contMDiff_snd.comp_contMDiffOn (hsm j)) p hp)
  have hbd : ∀ q : EuclideanHalfSpace 2 × ℝ,
      Prod.map ψ f q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := fun q => by
    rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff,
      Manifold.mem_boundary_euclideanHalfSpace_iff]
    exact hψ.2.2.2 q.1
  have hmem : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (t, s) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  refine ⟨ρ, ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun _ => hsm', fun _ p hp => ?_, fun k k' p hp p' hp' he => ?_,
    fun _ p hp => ?_, disjoint_left.2 fun x hx => by obtain ⟨i, -⟩ := hx; exact i.elim0⟩,
    fun _ t ht s hs => ?_, fun _ t ht s hs s' hs' hlt => ?_, ?_⟩, hρ⟩
  · have hd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ f)
        (ρ p) := (hψ.1.prodMap hf.1.contMDiff).mdifferentiableAt (by simp)
    have h1 := hder j p hp
    rw [← mfderivWithin_congr (fun q hq => (hρ q hq).2) (hρ p hp).2,
      show (fun q => Prod.map ψ f (ρ q)) = Prod.map ψ f ∘ ρ from rfl,
      mfderiv_comp_mfderivWithin p hd ((hsm'.mdifferentiableOn (by simp)) p hp)
        (TangleStack.uniqueMDiffOn_bandRect p hp)] at h1
    exact Function.Injective.of_comp h1
  · exact ⟨Subsingleton.elim _ _,
      (hemb j j p hp p' hp' ((hρ p hp).2.symm.trans
        ((congrArg (Prod.map ψ f) he).trans (hρ p' hp').2))).2⟩
  · rw [← hbd, (hρ p hp).2]
    exact hb j p hp
  · have h0 := hmem t ht 0 ⟨by norm_num, zero_le_one⟩
    refine ⟨?_, congrArg inv (hends j t ht s hs).2⟩
    have h1 := (hb j (t, s) (hmem t ht s hs)).2 ht
    rw [← (hρ _ (hmem t ht s hs)).2, hbd, TangleStack.mem_boundary_prod_real_iff] at h1
    exact h1
  · refine (strictMono_of_deriv_pos hf.2).lt_iff_lt.1 ?_
    have e := fun u (hu : u ∈ Icc (-1 : ℝ) 1) => congrArg Prod.snd (hρ _ (hmem t ht u hu)).2
    simp only [Prod.map_snd] at e
    rw [e s hs, e s' hs']
    exact hmono j t ht hs hs' hlt
  · have key : ∀ q ∈ bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ))
        (fun _ : Fin 1 => ρ), q.1 ∈ standardHalfDisc ∧ Prod.map ψ f q ∈ bandSystemSet c a := by
      rintro q (⟨i, -⟩ | hq)
      · exact i.elim0
      · obtain ⟨-, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact ⟨hD p hp, Or.inr (mem_iUnion.2 ⟨j, p, hp, (hρ p hp).2.symm⟩)⟩
    intro p hp q hq hpb hqb hpq hh
    have hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (ψ p.1) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ q.1) := by
      refine connectedComponentIn_eq ?_
      refine (isPreconnected_connectedComponentIn.image ψ
        hψ.1.continuous.continuousOn).subset_connectedComponentIn
        ⟨p.1, mem_connectedComponentIn (TangleStack.mem_boundary_prod_real_iff.1 hpb), rfl⟩ ?_
        ⟨q.1, ?_, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact (hψ.2.2.2 y).2
          ((Manifold.mem_boundary_euclideanHalfSpace_iff y).1 (connectedComponentIn_subset _ _ hy))
      · rw [hpq]
        exact mem_connectedComponentIn (TangleStack.mem_boundary_prod_real_iff.1 hqb)
    have e := hheight _ (key p hp).2 _ (key q hq).2 ((hbd p).2 hpb) ((hbd q).2 hqb) hcomp
      (congrArg f hh)
    exact Prod.ext (hψ.2.2.1 (key p hp).1 (key q hq).1 (congrArg Prod.fst e)) hh

namespace StatedSkein

/-- **An arc with both states `+` in a half-box.**  If a rectangle of a stated tangle with both
states `+` lies in the image of the box of the standard pictures under an oriented half-disc and
a change of heights, and the other bands stay away from the image of the standard half-ball and
have no end between the heights of the box over the same boundary component, then the class of
the tangle is zero. -/
theorem mk_eq_zero_of_plus_arc_in_halfBox {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (r : Rˣ)
    (U : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    (hU : U.1 = (bandSystemSet c a, bandEnds a σ)) (j : Fin m) (hσ : ∀ b, σ j b = 1)
    {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f)
    (hdisj : Disjoint (Prod.map ψ f '' standardHalfBall) (bandSystemSet c a \ a j '' bandRect))
    (hno : ∀ q ∈ bandSystemSet c a \ a j '' bandRect, q.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) q.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) → q.2 ∉ Icc (f (-1 / 4)) (f (5 / 4)))
    (hbox : a j '' bandRect ⊆ Prod.map ψ f ''
      {p : EuclideanHalfSpace 2 × ℝ | (∀ k, |p.1.val k| ≤ 2) ∧ |p.2 - 1 / 2| ≤ 3 / 4}) :
    StatedSkein.mk o R r U = 0 := by
  obtain _ | m := m
  · exact j.elim0
  obtain ⟨ρ, hρ, hρa⟩ := h.exists_preimage_halfBox j hψ hf hbox
  have hT := h.comp_injective (f := j.succAbove) Fin.succAbove_right_injective
  set T := StatedTangle.ofParam hT (fun k => σ (j.succAbove k))
  set A := StatedTangle.ofParam hρ (fun _ _ => (1 : ℤˣ))
  -- the other bands are those outside the rectangle
  have hrest : bandSystemSet c (fun k => a (j.succAbove k)) ⊆
      bandSystemSet c a \ a j '' bandRect := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨Or.inl hx, fun ⟨p, hp, he⟩ =>
        disjoint_left.1 h.1.2.2.2.2.2 hx (mem_iUnion.2 ⟨j, p, hp, he⟩)⟩
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact ⟨Or.inr (mem_iUnion.2 ⟨_, p, hp, rfl⟩), fun ⟨p', hp', he⟩ =>
        Fin.succAbove_ne j k (h.1.2.2.2.1 _ _ p' hp' p hp he).1.symm⟩
  have himg : Prod.map ψ f '' A.1.1 = a j '' bandRect := by
    ext x
    constructor
    · rintro ⟨q, ⟨i, -⟩ | hq, rfl⟩
      · exact i.elim0
      · obtain ⟨-, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact ⟨p, hp, (hρa p hp).2.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨ρ p, Or.inr (mem_iUnion.2 ⟨0, p, hp, rfl⟩), (hρa p hp).2⟩
  have hends : ∀ b : Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
      Prod.map ψ f (ρ (endParam b, s)) = a j (endParam b, s) := fun b s hs =>
    (hρa _ (endParam_mem_bandRect b hs)).2
  have hv : mk halfPlaneOrientation R r A =
      (0 : R) • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
    rw [zero_smul, mk_eq_zero_of_forall_plus_halfPlane R r Nat.one_pos hρ A rfl]
  have key := mk_union_image_eq_smul R r hψ hf (T := T) (V := U) (A := A)
    (hdisj.mono_right hrest) (fun q hq => hno q (hrest hq)) ?_ ?_ ?_ hv
  · rw [key, zero_smul]
  · rintro q (⟨i, -⟩ | hq)
    · exact i.elim0
    · obtain ⟨-, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact (hρa p hp).1
  · rw [himg, hU]
    simp only [T, StatedTangle.ofParam_val, bandSystemSet, arcBandSet, union_assoc]
    congr 1
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_iff_succAbove j, or_comm]
  · intro l
    rw [hU]
    ext x
    simp only [T, A, StatedTangle.ofParam_val, mem_union, mem_image, mem_bandEnds_iff,
      Prod.exists]
    constructor
    · rintro ⟨i, b, hl, s, hs, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · refine Or.inr ⟨(ρ (endParam b, s)).1, (ρ (endParam b, s)).2,
          ⟨0, b, (hσ b).symm.trans hl, s, hs, rfl⟩, hends b s hs⟩
      · exact Or.inl ⟨k, b, hl, s, hs, rfl⟩
    · rintro (⟨k, b, hl, s, hs, rfl⟩ | ⟨y, u, ⟨-, b, hl, s, hs, he⟩, rfl⟩)
      · exact ⟨_, b, hl, s, hs, rfl⟩
      · exact ⟨j, b, (hσ b).trans hl, s, hs, by rw [← he, hends b s hs]⟩

end StatedSkein

end Skein

end
