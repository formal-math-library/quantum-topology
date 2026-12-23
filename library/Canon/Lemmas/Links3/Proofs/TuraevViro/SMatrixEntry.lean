import Canon.Lemmas.QuantumGroup.QNumber
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic

/-!
# Entries of the S-matrix of two colours

`TuraevViro.ShadowLink.sMat q i p` is the entry of the S-matrix, without normalisation, at two
colours `i` and `p`.  It is the official quantum integer of `(i + 1) (p + 1)`.
-/

namespace Published3.Links.SMatrixEntry

/-- **The S-matrix**: its entry at the colours `i` and `p` is the quantum integer
`[(i + 1) (p + 1)]`. -/
theorem sMat_eq {r : ℕ} (q : ℂˣ) (i p : Canon.RobertsDouble.Colour r) :
    TuraevViro.ShadowLink.sMat q i p =
      QuantumGroup.qInt q (((i : ℕ) + 1) * ((p : ℕ) + 1)) := by
  have h := QuantumGroup.qInt_natCast q (((i : ℕ) + 1) * ((p : ℕ) + 1))
  push_cast at h
  rw [h, TuraevViro.ShadowLink.sMat, Canon.qNat]
  push_cast
  rfl

end Published3.Links.SMatrixEntry
