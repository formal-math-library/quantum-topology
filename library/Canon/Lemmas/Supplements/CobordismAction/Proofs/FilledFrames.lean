import Canon.Lemmas.Supplements.CobordismAction.FilledRegion
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MovedPicture
import Canon.Lemmas.Supplements.CobordismAction.RegionFrames

/-!
# The frames of the strand region at the end of the collapse

At the end of the collapse the strand region is framed by the vectors of space.  When this framing
is followed by the frames of the cut region it becomes that of the filled region.  The same holds
for the bordisms that move with the strand region.

## Main results

* `Supplements.image_turnFrame_baseChange`: the framing of a base change can be changed before the
  base change.
* `Supplements.image_turnFrame_relationGraph`: the framing of the filled region.
* `Supplements.image_turnFrame_moved`: the framings of the bordisms.
-/

open Bundle Function HigherBord HigherFusion CobordismSingularities CobordismSingularities.Collar
open scoped Matrix

noncomputable section

namespace Supplements

variable {l : ℕ} {ι : ℕ → ℕ} {C : Set (Fin 3 → ℝ)} {G : Set (FramedGraph l)}
  {P : Set (PicturePoint l)} {U : Set (FramedGraph l)}

/-- The framing of a base change can be changed before the base change. -/
theorem image_turnFrame_baseChange {B T : TotalInf 3 l → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ zM ∈ G, ∀ zU ∈ U, IsImageOutside P C zM.1.1 zU.1.1.2.1 → zU.1.1.2.2 = zM.1.1.2.2 →
      B (push ι zM.1.1.1 + zU.1.1.1, zM.1.1.2) = T zU.1.1) :
    turnFrame B '' baseChange ι C U G P = baseChange ι C (turnFrame T '' U) G P := by
  ext z
  constructor
  · rintro ⟨w, ⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅, h₆⟩, rfl⟩
    refine ⟨zM, hM, turnFrame T zU, ⟨zU, hU, rfl⟩, h₁, h₂, h₃, h₄, h₅, ?_⟩
    have e : B w.1.1 = T zU.1.1 := h₄ ▸ h zM hM zU hU h₁ h₂
    exact (congrArg (fun M => (turnFrame (fun _ => M) w).2) e).trans
      (congrArg (fun v => (turnFrame T (zU.1, v)).2) h₆)
  · rintro ⟨zM, hM, _, ⟨zU, hU, rfl⟩, h₁, h₂, h₃, h₄, h₅, h₆⟩
    have e : B z.1.1 = T zU.1.1 := h₄ ▸ h zM hM zU hU h₁ h₂
    exact ⟨(z.1, zU.2), ⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅, rfl⟩, Prod.ext rfl
      ((congrArg (fun M => (turnFrame (fun _ => M) (z.1, zU.2)).2) e).trans h₆.symm)⟩

variable {len : Fin 3 → ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ}

/-- The frame at a point of the strand region that is given by its position and its image. -/
def positionFrame (x : TotalInf 3 l) : Matrix (Fin 3) (Fin 3) ℝ :=
  regionFrameMatrix (cutReturn (fun i => x.1 i, x.2.1))

/-- The frame at the point `q`. -/
theorem positionFrame_eq {x : TotalInf 3 l} {q : Fin 3 → ℝ}
    (h₁ : x.1 = extendZero 7 (cutPosition q)) (h₂ : x.2.1 = regionCollapse 1 q) :
    positionFrame x = regionFrameMatrix q := by
  have h : (fun i : Fin 7 => x.1 i) = cutPosition q := funext fun i => by
    rw [h₁]
    simp [extendZero]
  rw [positionFrame, h, h₂, cutReturn_cutPosition zero_le_one le_rfl]

/-- **The framing of the filled region** is that by the vectors of space, followed by the frames of
the cut region. -/
theorem image_turnFrame_relationGraph (hτ : ∀ s : ExtSimplex l, τ s.1 = 1) :
    turnFrame positionFrame '' (collapseMotion len).relationGraph τ = filledRegion l := by
  have key : ∀ (w : FramedGraph l) (q : Fin 3 → ℝ), positionFrame w.1.1 = regionFrameMatrix q →
      (turnFrame positionFrame w).2 = ⟨PUnit.unit, cutFrame (cutPosition q) (regionCollapse 1 q)
        (regionVector q (frameValue w))⟩ := fun w q h => by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    change WithLp.toLp 2 (positionFrame w.1.1 *ᵥ frameValue w) = _
    rw [h, regionFrameMatrix_mulVec]
    rfl
  ext z
  constructor
  · rintro ⟨w, ⟨q, h₁, h₂, h₃⟩, rfl⟩
    rw [hτ] at h₁ h₂ h₃
    exact ⟨q, frameValue w, h₁, h₂, h₃, key w q (positionFrame_eq h₁ h₂)⟩
  · rintro ⟨q, ξ, h₁, h₂, h₃, h₄⟩
    refine ⟨(z.1, ⟨PUnit.unit, WithLp.toLp 2 ξ⟩), ⟨q, ?_⟩, Prod.ext rfl ?_⟩
    · rw [hτ]
      exact ⟨h₁, h₂, h₃⟩
    · exact (key (z.1, ⟨PUnit.unit, WithLp.toLp 2 ξ⟩) q (positionFrame_eq h₁ h₂)).trans h₄.symm

/-- **The framings of the moved bordisms**, followed by the frames of the cut region, are those over
the filled region. -/
theorem image_turnFrame_moved {J : Cell} {k : Fin 3 → ℕ} {θ : Fin (l + 1) →o Fin (J.dim + 1)}
    {I : ∀ i : Fin 3, IntSimplex (k i) l} {G' : Set (FramedGraph l)} (hι : ι.Injective)
    (hιa : ∀ n, 7 ≤ ι n) (hτ : ∀ s : ExtSimplex l, τ s.1 = 1)
    (hP : IsPicture J θ I G' ((collapseMotion len).movedPicture τ ι P))
    {B : PicturePoint l → Matrix (Fin 3) (Fin 3) ℝ} (hB : ∀ z, B z = regionFrameMatrix z.2.1) :
    turnFrame (frameOver B ((collapseMotion len).movedPicture τ ι P)) ''
        baseChange ι cutCore ((collapseMotion len).relationGraph τ) G P =
      baseChange ι cutCore (filledRegion l) G P := by
  rw [← image_turnFrame_relationGraph (len := len) hτ]
  refine image_turnFrame_baseChange ?_
  rintro zM hM zU ⟨q, h₁, h₂, h₃⟩ him hs
  rw [hτ] at h₁ h₂
  rw [positionFrame_eq h₁ h₂]
  rcases him with ⟨A, hA⟩ | ⟨hn, hq⟩
  · rw [← hB (_, q, carriedPath ((collapseMotion len).jacobian (τ zM.1.1.2.2.1) q) A), h₁]
    refine frameOver_eq hP (z := (_, _)) ⟨_, hA, q, ?_, rfl, rfl⟩
    rw [hτ]
    exact h₂.symm
  · have hq' : q ∉ cutCore := fun h =>
      hq (h₂ ▸ (regionCollapse_mem_cutCore_iff zero_le_one le_rfl).2 h)
    rw [regionFrameMatrix_of_notMem hq']
    refine frameOver_eq_one ?_
    rintro _ ⟨z, hz, q', -, hz', -⟩ h
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (hz'.symm.trans h)
    have e₃ := congrArg (· ∘ ι) e₁
    simp only [h₁, RegionMotion.comp_push_add_extendZero hι hιa] at e₃
    exact hn z.2 ((Prod.ext e₃ e₂ : z.1 = zM.1.1) ▸ hz)

end Supplements
