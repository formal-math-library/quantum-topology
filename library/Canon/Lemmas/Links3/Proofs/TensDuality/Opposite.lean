import Canon.BraidedDualizability.TensDuality.Proofs.Assembly
import Canon.Lemmas.Links3.Proofs.TensDuality.Criterion
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodDuals

/-!
# Duals of a tensor category on labels

* `Published3.Links.TensDuals.nonempty_tensDuality_iff_nonempty_iso`: two tensor categories are dual
  exactly when the label of one is isomorphic to that of the multiplication opposite of the other.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability BraidedDualizability.TensBridge

namespace Published3.Links.TensDuals

universe v u

variable {k : Type u} [Field k] {H : Type v} [Category.{v} H] [MonoidalCategory H]

/-- Two tensor categories are dual exactly when the label of one is isomorphic to that of the
multiplication opposite of the other. -/
theorem nonempty_tensDuality_iff_nonempty_iso (L : LabelData k H) (C D : TensCat k) :
    Nonempty (TensDuality C D) ↔ Nonempty (L.obj C ≅ L.obj D.mulOpposite) := by
  obtain ⟨K, hK⟩ := exists_isProductConstraints L
  constructor
  · intro h
    obtain ⟨ev, coev, h⟩ := (nonempty_tensDuality_iff hK).1 h
    obtain ⟨hr, hl⟩ := L.isIso_snakes
      (fun D C F _ hF => (L.coev_exchange_and_ev_exchange F hF).symm) L.exists_fixed D.mulOpposite
    obtain ⟨p⟩ := nonempty_exactPairing_of_isIso_zigzags (L.coev D.mulOpposite)
      (L.ev D.mulOpposite) hr hl
    have : ExactPairing (L.obj D) (L.obj D.mulOpposite) := p
    exact h.nonempty_iso
  · rintro ⟨φ⟩
    obtain ⟨ev, coev, h⟩ := (nonempty_tensDuality_iff hK).1
      (TensDual.nonempty_tensDuality_mulOpposite D.mulOpposite)
    exact (nonempty_tensDuality_iff hK).2 ⟨_, _, h.transport φ⟩

end Published3.Links.TensDuals
