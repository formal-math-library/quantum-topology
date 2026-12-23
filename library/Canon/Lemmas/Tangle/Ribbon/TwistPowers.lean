/-
Powers of the twist of the category of framed tangles at the one-letter word `[true]`: two and
four full turns of the straight ribbon are not the straight strand.
-/
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The component of the twist at the one-letter word `[true]` is the class of the straight
ribbon with one full turn. -/
theorem twist_hom_app_generator : FT.twist.hom.app (of [true]) = fullTwist :=
  twistHom_singleton true

/-- One full turn of the straight ribbon is not the straight strand. -/
theorem fullTwist_ne_id : fullTwist ≠ 𝟙 (of [true]) :=
  FramedHom.twist_ne_strands

/-- Two full turns of the straight ribbon are not the straight strand. -/
theorem fullTwist_comp_fullTwist_ne_id : fullTwist ≫ fullTwist ≠ 𝟙 (of [true]) :=
  FramedHom.comp_twist_twist_ne_strands

/-- Four full turns of the straight ribbon are not the straight strand. -/
theorem fullTwist_pow_four_ne_id :
    (fullTwist ≫ fullTwist) ≫ fullTwist ≫ fullTwist ≠ 𝟙 (of [true]) := by
  intro h
  have h' : FramedHom.comp (FramedHom.comp FramedHom.twist FramedHom.twist)
      (FramedHom.comp FramedHom.twist FramedHom.twist) = FramedHom.strands [true] := h
  rw [FramedHom.comp_twist_twist, FramedHom.comp_mk_twist] at h'
  exact FramedHom.mk_twist_ne_strands (by norm_num) h'

/-- The inverse of the twist at `[true]`, taken twice and followed by two full turns, is the
straight strand. -/
theorem twist_inv_app_sq_comp_fullTwist_sq :
    (FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true])) ≫ fullTwist ≫ fullTwist =
      𝟙 (of [true]) := by
  rw [← twist_hom_app_generator, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  rfl

end FT

end TangleB
