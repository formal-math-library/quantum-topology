import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Extension
import Canon.Other.Proofs.Manifold.Tube

/-!
# Isotopies of the boundary torus extend over the exterior

A homeomorphism of the boundary torus of a tube that is isotopic to the identity extends to a
homeomorphism of the exterior: the isotopy is played backwards along the collar `1 ≤ ‖w‖ ≤ 2`
of the extension of the tube.
-/

noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Canon

open Manifold.CollaredDisc (direction coe_direction)

/-- A family of maps of the torus played backwards from radius `1` to radius `2`. -/
def outerCollarMap (F : I × Torus → I × Torus) (p : Circle × ℂ) : Circle × ℂ :=
  ((F (projIcc 0 1 zero_le_one (2 - ‖p.2‖), (p.1, direction p.2))).2.1,
    ‖p.2‖ • ((F (projIcc 0 1 zero_le_one (2 - ‖p.2‖), (p.1, direction p.2))).2.2 : ℂ))

namespace OuterCollar

variable {F G : I × Torus → I × Torus} {p : Circle × ℂ}

lemma norm_snd (F : I × Torus → I × Torus) (p : Circle × ℂ) :
    ‖(outerCollarMap F p).2‖ = ‖p.2‖ := by
  rw [outerCollarMap, norm_smul, norm_norm, Circle.norm_coe, mul_one]

lemma apply_of_two_le (h0 : ∀ x, F (0, x) = (0, x)) (hp : 2 ≤ ‖p.2‖) : outerCollarMap F p = p := by
  have hne : p.2 ≠ 0 := fun h => by rw [h, norm_zero] at hp; linarith
  rw [outerCollarMap, projIcc_of_le_left _ (by linarith), show (⟨0, _⟩ : I) = 0 from rfl, h0]
  refine Prod.ext rfl ?_
  simp [coe_direction hne, hne]

lemma continuousOn (hF : Continuous F) :
    ContinuousOn (outerCollarMap F) {p | p.2 ≠ 0} := by
  have hd : ContinuousOn (fun p : Circle × ℂ => direction p.2) {p | p.2 ≠ 0} :=
    SolidTorus.continuousOn_direction.comp continuousOn_snd fun _ h => h
  have hc : ContinuousOn
      (fun p : Circle × ℂ => (F (projIcc 0 1 zero_le_one (2 - ‖p.2‖), (p.1, direction p.2))).2)
      {p | p.2 ≠ 0} :=
    continuous_snd.comp_continuousOn (hF.comp_continuousOn (ContinuousOn.prodMk
      (Continuous.continuousOn (continuous_projIcc.comp (by fun_prop)))
      (continuousOn_fst.prodMk hd)))
  refine (continuous_fst.comp_continuousOn hc).prodMk ?_
  exact (continuous_snd.norm.continuousOn (s := {p : Circle × ℂ | p.2 ≠ 0})).smul
    (continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn hc))

lemma leftInverse (hGF : ∀ x, G (F x) = x) (hF : ∀ x, (F x).1 = x.1) (hp : p.2 ≠ 0) :
    outerCollarMap G (outerCollarMap F p) = p := by
  set y := F (projIcc 0 1 zero_le_one (2 - ‖p.2‖), (p.1, direction p.2)) with hy
  have hn : ‖‖p.2‖ • (y.2.2 : ℂ)‖ = ‖p.2‖ := by
    rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
  have hd : direction (‖p.2‖ • (y.2.2 : ℂ)) = y.2.2 := by
    refine Circle.ext ?_
    rw [coe_direction (smul_ne_zero (norm_ne_zero_iff.2 hp) y.2.2.coe_ne_zero), hn,
      inv_smul_smul₀ (norm_ne_zero_iff.2 hp)]
  have hy1 : y.1 = projIcc 0 1 zero_le_one (2 - ‖p.2‖) := hF _
  have hG : G (y.1, y.2.1, y.2.2) =
      (projIcc 0 1 zero_le_one (2 - ‖p.2‖), (p.1, direction p.2)) := hGF _
  rw [show outerCollarMap F p = (y.2.1, ‖p.2‖ • (y.2.2 : ℂ)) from rfl, outerCollarMap]
  simp only [hn, hd, ← hy1, hG]
  refine Prod.ext rfl ?_
  simp [coe_direction hp, hp]

lemma apply_boundary {ψ : Torus → Torus} (h1 : ∀ x, F (1, x) = (1, ψ x)) (t : Torus) :
    outerCollarMap F (t.1, (t.2 : ℂ)) = ((ψ t).1, ((ψ t).2 : ℂ)) := by
  have hd : direction (t.2 : ℂ) = t.2 := by
    refine Circle.ext ?_
    rw [coe_direction t.2.coe_ne_zero, Circle.norm_coe, inv_one, one_smul]
  simp only [outerCollarMap, Circle.norm_coe, hd]
  rw [show projIcc (0 : ℝ) 1 zero_le_one (2 - 1) = 1 by norm_num, h1]
  simp

end OuterCollar

/-- **Isotopies of the boundary torus extend over the exterior.** -/
theorem exists_exteriorHomeomorph_of_areIsotopic {X : Type*} [TopologicalSpace X] [T2Space X]
    {τ : SolidTorus → X} (hτ : IsTube τ) {ψ : Torus ≃ₜ Torus}
    (hψ : AreIsotopic (Homeomorph.refl Torus) ψ) :
    ∃ h : knotExterior τ ≃ₜ knotExterior τ, ∀ t,
      h (hτ.isTubeFamily.boundaryTorus () t) = hτ.isTubeFamily.boundaryTorus () (ψ t) := by
  obtain ⟨f, hf, hτf⟩ := id hτ
  obtain ⟨F, hF, h0, h1⟩ := hψ
  have hF' : ∀ x, (F.symm x).1 = x.1 := fun x => by
    conv_rhs => rw [← F.apply_symm_apply x, hF]
  have h0' : ∀ x, F.symm (0, x) = (0, x) := fun x => F.symm_apply_eq.2 (h0 x).symm
  let e : OpenPartialHomeomorph (Circle × ℂ) X := hf.toOpenPartialHomeomorph f
  have hsymm : ∀ p, e.symm (f p) = p := fun p => e.left_inv (by simp [e])
  have hmem : ∀ p : Circle × ℂ, f p ∈ knotExterior τ ↔ 1 ≤ ‖p.2‖ := fun p => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff, mem_image, not_exists, not_and,
      SolidTorus.openPart, mem_ofPred_eq]
    refine ⟨fun h => not_lt.1 fun hlt => h (p.1, ⟨p.2, by simpa using hlt.le⟩) hlt ?_,
      fun h q hq hq' => ?_⟩
    · rw [hτf]
    · rw [hτf] at hq'
      rw [← hf.injective hq'] at h
      exact absurd hq (not_lt.2 h)
  have hne : ∀ p : Circle × ℂ, f p ∈ knotExterior τ → p.2 ≠ 0 := fun p hp h0 => by
    have := (hmem p).1 hp
    rw [h0, norm_zero] at this
    norm_num at this
  have hinv : ∀ x ∈ range f, f (e.symm x) = x := fun x hx => by
    obtain ⟨p, rfl⟩ := hx
    rw [hsymm]
  classical
  let move : (I × Torus → I × Torus) → X → X := fun G x =>
    if x ∈ range f then f (outerCollarMap G (e.symm x)) else x
  have hmap : ∀ G x, x ∈ knotExterior τ → move G x ∈ knotExterior τ := fun G x hx => by
    simp only [move]
    split
    · rename_i hr
      rw [hmem, OuterCollar.norm_snd]
      exact (hmem _).1 ((hinv x hr).symm ▸ hx)
    · exact hx
  have hleft : ∀ {G G' : I × Torus → I × Torus}, (∀ x, G' (G x) = x) → (∀ x, (G x).1 = x.1) →
      ∀ x ∈ knotExterior τ, move G' (move G x) = x := fun {G G'} hGG hG x hx => by
    by_cases hr : x ∈ range f
    · simp only [move, if_pos hr, if_pos (mem_range_self _)]
      rw [hsymm, OuterCollar.leftInverse hGG hG
        (hne _ ((hinv x hr).symm ▸ hx)), hinv x hr]
    · simp only [move, if_neg hr]
  let K : Set X := f '' (univ ×ˢ closedBall (0 : ℂ) 2)
  have hK : IsClosed K :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  have hcont : ∀ {G : I × Torus → I × Torus}, Continuous G → (∀ x, G (0, x) = (0, x)) →
      Continuous fun x : knotExterior τ =>
        (⟨move G x, hmap G x x.2⟩ : knotExterior τ) := fun {G} hG hG0 => by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    by_cases hr : (x : X) ∈ range f
    · have hc : ContinuousOn (fun x : knotExterior τ => f (outerCollarMap G (e.symm x)))
          (Subtype.val ⁻¹' range f) :=
        hf.continuous.comp_continuousOn ((OuterCollar.continuousOn hG).comp
          (e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun y hy => by
            simpa [e] using hy)
          fun y hy => hne _ ((hinv _ hy).symm ▸ y.2))
      refine (hc.congr fun y hy => if_pos hy).continuousAt
        ((hf.isOpen_range.preimage continuous_subtype_val).mem_nhds hr)
    · have hx : (x : X) ∉ K := fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩
      refine continuous_subtype_val.continuousAt.congr (Filter.eventuallyEq_of_mem
        ((hK.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx) fun y hy => ?_)
      by_cases hy' : (y : X) ∈ range f
      · simp only [move, if_pos hy']
        rw [OuterCollar.apply_of_two_le hG0, hinv _ hy']
        refine not_lt.1 fun hlt => hy ⟨e.symm (y : X), ⟨mem_univ _, ?_⟩, hinv _ hy'⟩
        simpa using hlt.le
      · simp only [move, if_neg hy']
  refine ⟨{ toFun := fun x => ⟨move F x, hmap F x x.2⟩
            invFun := fun x => ⟨move F.symm x, hmap F.symm x x.2⟩
            left_inv := fun x => Subtype.ext (hleft F.symm_apply_apply hF x x.2)
            right_inv := fun x => Subtype.ext (hleft F.apply_symm_apply hF' x x.2)
            continuous_toFun := hcont F.continuous h0
            continuous_invFun := hcont F.symm.continuous h0' }, fun t => Subtype.ext ?_⟩
  show move F (τ (SolidTorus.boundaryMap t)) = τ (SolidTorus.boundaryMap (ψ t))
  simp only [move, hτf, if_pos (mem_range_self _)]
  exact congrArg f ((congrArg (outerCollarMap F) (hsymm _)).trans
    (OuterCollar.apply_boundary h1 t))

end Canon

end
