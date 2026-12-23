import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEnds
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Ends

/-!
# The cusps of a truncation are products

A horoball truncation has cusp ends slightly below the heights of truncation.

## Main results

* `Canon.IsHoroballTruncationBy.exists_cuspEnds`
-/

noncomputable section

open Set Topology Filter
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M]

namespace IsHoroballTruncationBy

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  (H : IsHoroballTruncationBy Γ g h a b j e)

/-- The end of the cusp `i`, extended by a constant below height `η i`. -/
def endMap {η : ι → ℝ} (hη : ∀ i, 0 < η i) (i : ι) (p : Torus × ℝ) :
    MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
  if hp : η i < p.2 then H.cuspEnd i (hη i) (p.1, ⟨p.2, hp⟩) else H.proj default

/-- Above `η i` the extended end is the end. -/
theorem endMap_of_lt {η : ι → ℝ} (hη : ∀ i, 0 < η i) {i : ι} {p : Torus × ℝ} (hp : η i < p.2) :
    H.endMap hη i p = H.cuspEnd i (hη i) (p.1, ⟨p.2, hp⟩) :=
  dif_pos hp

include H in
/-- A horoball truncation has cusp ends. -/
theorem exists_cuspEnds [Finite ι] : ∃ η E, IsCuspEnds g h a b j e η E := by
  obtain ⟨η, hη, hm⟩ := H.exists_isMargin
  have hpos : ∀ i, 0 < η i := fun i => (hη i).1
  set E := H.endMap hpos
  have hN := H.isOpenEmbedding_cuspEnds hpos hm
  let u : ∀ i, {p : Torus × ℝ // η i < p.2} ≃ₜ Torus × Ioi (η i) := fun i =>
    { toFun := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let F : EndDomain Torus η → (i : ι) × (Torus × Ioi (η i)) := Sigma.map id fun i => u i
  have hF : IsOpenEmbedding F :=
    (isOpenEmbedding_sigmaMap Function.injective_id).2 fun i => (u i).isOpenEmbedding
  have hopen : IsOpenEmbedding fun x : EndDomain Torus η => E x.1 x.2.1 := by
    have : (fun x : EndDomain Torus η => E x.1 x.2.1) = H.cuspEnds hpos ∘ F :=
      funext fun x => H.endMap_of_lt hpos x.2.2
    rw [this]
    exact hN.comp hF
  refine ⟨η, E, ⟨hpos, fun i => (hη i).2, ?_, hopen, ?_, ?_, ?_⟩⟩
  · intro i s t p hp hb
    refine (H.endMap_of_lt hpos hp).trans ?_
    refine (H.cuspEnd_torusExp i (hpos i) (s, t) ⟨p.height, hp⟩).trans (congrArg H.proj ?_)
    refine congrArg (g i • ·) (UpperHalfSpace3.ext ?_ rfl)
    rw [hb]
    exact H.coordinates_apply i (s, t)
  · refine ext fun y => ?_
    obtain ⟨p, rfl⟩ := H.proj_surjective y
    simp only [H.proj_mem_range_iff, mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq,
      not_exists, not_and]
    constructor
    · intro hp i q hq heq
      obtain ⟨v, hv⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective q.1
      rw [show E i q = _ from H.endMap_of_lt hpos ((hη i).2.trans hq), ← hv,
        H.cuspEnd_torusExp] at heq
      obtain ⟨γ, hγ⟩ := H.proj_eq_proj.1 heq
      exact hp i γ (by rw [hγ, mem_horoball, height_inv_smul_frame]; exact hq)
    · intro hp i γ hγ
      rw [mem_horoball] at hγ
      refine hp i (Gaussian.torusExp ((H.coordinates i).symm ((g i)⁻¹ • γ • p).base),
        ((g i)⁻¹ • γ • p).height) hγ ?_
      refine (H.endMap_of_lt hpos ((hη i).2.trans hγ)).trans
        ((H.cuspEnd_torusExp i _ _ _).trans (H.proj_eq_proj.2 ⟨γ, ?_⟩))
      refine MulAction.injective (g i)⁻¹ ?_
      show (g i)⁻¹ • γ • p = (g i)⁻¹ • H.frame i (hpos i) _
      rw [frame, inv_smul_smul]
      exact UpperHalfSpace3.ext ((H.coordinates i).apply_symm_apply _).symm rfl
  · intro i x
    exact (H.apply_torus_eq_cuspEnd i (hpos i) (hη i).2 x).trans
      (H.endMap_of_lt hpos (p := (x, h i)) (hη i).2).symm
  · intro i c hc
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    obtain ⟨p, rfl⟩ := H.proj_surjective y
    by_cases hp : H.proj p ∈ range fun x : EndDomain Torus η => E x.1 x.2.1
    · obtain ⟨x, hx⟩ := hp
      rw [← hx]
      have hxO : x ∈ {x : EndDomain Torus η | x.1 = i → x.2.1.2 < c} := fun hxi =>
        lt_of_not_ge fun hge => hy ⟨x.2.1, hge, by rw [← hx, ← hxi]⟩
      refine mem_of_superset ((hopen.isOpenMap _ ?_).mem_nhds ⟨x, hxO, rfl⟩) ?_
      · refine isOpen_sigma_iff.2 fun k => ?_
        by_cases hk : k = i
        · subst hk
          convert isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
            (f := fun z : {p : Torus × ℝ // η k < p.2} => z.1.2) (g := fun _ => c) using 1
          ext z
          simp
        · convert isOpen_univ
          ext z
          simp [hk]
      · rintro _ ⟨z, hz, rfl⟩ ⟨q, hq, hqz⟩
        have h1 := hopen.injective (a₁ := ⟨i, q, hc.trans_le hq⟩) (a₂ := z) hqz
        subst h1
        exact absurd (hz rfl) (not_lt.2 hq)
    · have hlow : ∀ k (γ : Γ), ((g k)⁻¹ • γ • p).height ≤ η k := fun k γ => le_of_not_gt fun hgt =>
        hp (by
          obtain ⟨⟨l, z, t⟩, hzt⟩ := (H.proj_mem_range_cuspEnds_iff hpos).2
            ⟨k, γ, mem_horoball.2 hgt⟩
          exact ⟨⟨l, (z, t.1), t.2⟩, (H.endMap_of_lt hpos (p := (z, t.1)) t.2).trans hzt⟩)
      classical
      have hev := eventually_forall_height_lt (g := g) (Γ := Γ) (d := η)
        (d' := Function.update (fun k => η k + 1) i c) (fun k => ⟨hpos k, by
          rcases eq_or_ne k i with rfl | hk
          · simpa using hc
          · simp [hk]⟩) hlow
      refine mem_of_superset (H.isOpenMap_proj.image_mem_nhds hev) ?_
      rintro _ ⟨q, hq, rfl⟩ ⟨r, hr, hrq⟩
      obtain ⟨v, hv⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective r.1
      rw [show E i r = _ from H.endMap_of_lt hpos (hc.trans_le hr), ← hv,
        H.cuspEnd_torusExp] at hrq
      obtain ⟨γ, hγ⟩ := H.proj_eq_proj.1 hrq
      have h1 := hq i γ
      rw [hγ, height_inv_smul_frame, Function.update_self] at h1
      exact absurd h1 (not_lt.2 hr)

end IsHoroballTruncationBy

end Canon

end
