/-
The attaching links of Morse functions on the four-sphere and on the product of two spheres.
-/
import Canon.Lemmas.Published5.AttachingLinks
import Canon.Published5.Cerf.MorseLink

/-!
# Examples of attaching links of Morse functions

## Main results

* `Published5.SphereSquare.isAttachingLinkOf_link`: the link in `S² × S²` is given by a Morse
  function with two critical points of index two and its field.
* `Published5.SphereLink.isAttachingLinkOf_link`: the empty link in `S⁴` is given by a Morse
  function with two critical points and its field.
-/

open Set Metric Export.Manifold Manifold Manifold.HandleModels Published5.Cerf
open scoped Manifold ContDiff

namespace Published5

namespace SphereSquare

variable (v₁ v₂ : Sn 2)

/-- The solid tori of the link are framed attaching circles of the points of index two. -/
theorem isAttachingTube_tube (b : Bool) :
    IsAttachingTube (height v₁ v₂) (field v₁ v₂) (saddle v₁ v₂ b) (tube v₁ v₂ b) := by
  obtain ⟨he, hp, hp0, hform⟩ := isSaddleChart_ballChart v₁ v₂ b
  refine ⟨_, he, 1 / 4, hp, hp0, hform, by norm_num, closedBall_subset_ballChart_target v₁ v₂ b,
    fun t w hw => ?_⟩
  obtain ⟨γ, hγ, h⟩ := exists_isMIntegralCurve v₁ v₂ (tube v₁ v₂ b (t, w))
  exact ⟨γ, hγ, h, (ballChart_symm_point v₁ v₂ b hw).symm ▸ h⟩

/-- The link in the product of two spheres is given by the function and the field. -/
theorem isAttachingLinkOf_link : IsAttachingLinkOf (height v₁ v₂) (field v₁ v₂) (link v₁ v₂) where
  isPseudoGradient := (pseudoGradient v₁ v₂).1
  pos _ hx := mfderiv_height_sub_pos v₁ v₂ (by norm_num) hx
  neg_of_index_le_one _ hp hi := height_sub_neg v₁ v₂ hp hi
  pos_of_two_le_index _ hp hi := height_sub_pos v₁ v₂ hp hi
  exists_equiv := ⟨saddleEquiv v₁ v₂, fun _ => isAttachingTube_tube v₁ v₂ _⟩

end SphereSquare

namespace SphereLink

variable (v : S4)

/-- The empty link in the four-sphere is given by the function and the field. -/
theorem isAttachingLinkOf_link : IsAttachingLinkOf (sphereFun v 30) (sphereField v) (link v) := by
  obtain ⟨hpg, -, h4, h0⟩ := sphere_pseudoGradient v
  have := isEmpty_index_two v
  refine ⟨hpg, fun x hx => mfderiv_sub_const_pos hpg (sphereFun_ne v (by norm_num)) hx,
    fun p hp hi => ?_, fun p hp hi => ?_,
    Equiv.equivOfIsEmpty (Fin 0) _, fun i => i.elim0⟩
  · rcases (isCriticalPoint_iff v).1 hp with rfl | rfl
    · rw [h4] at hi
      norm_num at hi
    · show sphereFun v 30 (-v) - 15 < 0
      norm_num
  · rcases (isCriticalPoint_iff v).1 hp with rfl | rfl
    · show 0 < sphereFun p 30 p - 15
      norm_num
    · rw [h0] at hi
      norm_num at hi

end SphereLink

end Published5
