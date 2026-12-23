import Canon.Lemmas.ModularExtension.ChargedTruncation.CutBraidHom
import Canon.Lemmas.ModularExtension.ChargedTruncation.CutMonoidal

/-!
# The braiding of the cut category

* `HigherFusion.Truncation.cutBraided`: with the twisted associator, the twisted braiding makes
  the cut category braided when `mu ^ 2 = lam * k`.
-/

universe w v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z) [IsIdempotentComplete Z]
  {R : Type w} [CommRing R] [Linear R Z] [MonoidalLinear R Z] (lam mu mu' : R) {τ k : R}
  (hT : T.IsCoherent τ k) (hlam : lam * lam * τ = 1) (hmu : mu * mu = lam * k)
  (hmu' : mu * mu' = 1)

/-- The braided structure on the cut category. -/
noncomputable abbrev cutBraided : @BraidedCategory T.Cut _ (T.cutMonoidal lam hT hlam) :=
  letI := T.cutMonoidal lam hT hlam
  { braiding := fun a b =>
      ⟨InducedCategory.homMk (T.cutBraidHom mu a.obj b.obj),
        InducedCategory.homMk (T.cutBraidInvHom mu' a.obj b.obj),
        InducedCategory.hom_ext (T.cutBraidHom_cutBraidInvHom mu hmu' a.obj b.obj).1,
        InducedCategory.hom_ext (T.cutBraidHom_cutBraidInvHom mu hmu' a.obj b.obj).2⟩
    braiding_naturality_right := fun a b b' g => InducedCategory.hom_ext
      (show (T.cutι _ ≫ a.obj ◁ g.hom ≫ T.cutρ _) ≫ T.cutBraidHom mu a.obj b'.obj =
          T.cutBraidHom mu a.obj b.obj ≫ T.cutι _ ≫ g.hom ▷ a.obj ≫ T.cutρ _ by
        simpa using T.cutBraidHom_naturality mu (𝟙 a.obj) g.hom)
    braiding_naturality_left := fun {a a'} g b => InducedCategory.hom_ext
      (show (T.cutι _ ≫ g.hom ▷ b.obj ≫ T.cutρ _) ≫ T.cutBraidHom mu a'.obj b.obj =
          T.cutBraidHom mu a.obj b.obj ≫ T.cutι _ ≫ b.obj ◁ g.hom ≫ T.cutρ _ by
        simpa using T.cutBraidHom_naturality mu g.hom (𝟙 b.obj))
    hexagon_forward := fun a b c => InducedCategory.hom_ext
      (T.cut_hexagon lam mu hT hmu a.property b.property c.property)
    hexagon_reverse := fun a b c => InducedCategory.hom_ext
      (T.cut_hexagon' lam mu hT hmu a.property b.property c.property) }

end Truncation

end HigherFusion
