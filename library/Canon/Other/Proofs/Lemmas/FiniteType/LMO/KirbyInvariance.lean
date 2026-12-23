import Canon.Other.Proofs.Lemmas.FiniteType.LMO.OmegaBlowUp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# `Ω_n` along chains of Kirby moves

Isotopies, changes of direction and blow-ups keep `Ω_n`, and so does a band slide once it keeps
`[ι_n Ž]`, since it keeps the indices of inertia of the linking matrix. So, granted the latter,
`Ω_n` depends only on the surgered manifold by Kirby's theorem.

## Main results

* `Canon.FiniteType.LMO.isOmega_iff_of_isKirbyEquivalent`
* `Canon.FiniteType.LMO.omega_eq_of_areOrientedHomeomorphic`
-/

noncomputable section

open scoped Manifold

namespace Canon.FiniteType.LMO

variable {n : ℕ} {A B L L' : SpatialFramedLink} {x x' : TruncatedTrivalentAlgebra ℂ n}

/-- Framed links isotopic up to direction have the same values. -/
theorem isOmega_iff_of_isIsotopicUnoriented (h : A.IsIsotopicUnoriented B) :
    IsOmega n A x ↔ IsOmega n B x :=
  ⟨fun hx => hx.of_isIsotopicUnoriented h, fun hx => hx.of_isIsotopicUnoriented h.symm⟩

/-- A band slide keeps `Ω_n` if it keeps `[ι_n Ž]`. -/
theorem isOmega_iff_of_isBandSlide (h : A.IsBandSlide B)
    (hslide : ∀ w, IsIotaValue n A w → IsIotaValue n B w) : IsOmega n A x ↔ IsOmega n B x := by
  have he := h.matrixCongruent_linkingMatrix.equivalent_realForm
  have hp : B.sigmaPos = A.sigmaPos := he.sigPos_eq
  have hm : B.sigmaNeg = A.sigmaNeg := he.sigNeg_eq
  obtain ⟨w, hw⟩ := exists_isIotaValue n A
  simp only [IsOmega, hp, hm]
  constructor <;> rintro ⟨a, b, w', ha, hb, hw', rfl⟩
  · exact ⟨a, b, w', ha, hb, hslide w' hw', rfl⟩
  · obtain rfl := hw'.unique (hslide w hw)
    exact ⟨a, b, w', ha, hb, hw, rfl⟩

/-- If band slides keep `[ι_n Ž]`, then Kirby equivalent links have the same `Ω_n`. -/
theorem isOmega_iff_of_isKirbyEquivalent (h : L.IsKirbyEquivalent L')
    (hslide : ∀ A B : SpatialFramedLink, A.IsBandSlide B →
      ∀ w, IsIotaValue n A w → IsIotaValue n B w) : IsOmega n L x ↔ IsOmega n L' x := by
  have blowUp : ∀ {P Q : SpatialFramedLink}, P.IsBlowUp Q →
      (IsOmega n P x ↔ IsOmega n Q x) := fun ⟨_, _, ha, hab, hb⟩ =>
    ((isOmega_iff_of_isIsotopicUnoriented ha).trans (isOmega_iff_of_isUnitCircleAdded hab)).trans
      (isOmega_iff_of_isIsotopicUnoriented hb)
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with h | h | h | ⟨A, B, ha, hab, hb⟩
    · exact isOmega_iff_of_isIsotopicUnoriented h
    · exact blowUp h
    · exact (blowUp h).symm
    · exact ((isOmega_iff_of_isIsotopicUnoriented ha).trans
        (isOmega_iff_of_isBandSlide hab (hslide A B hab))).trans
          (isOmega_iff_of_isIsotopicUnoriented hb)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If band slides keep `[ι_n Ž]`, then, by Kirby's theorem, `Ω_n` depends only on the
surgered manifold. -/
theorem omega_eq_of_areOrientedHomeomorphic
    (hslide : ∀ A B : SpatialFramedLink, A.IsBandSlide B →
      ∀ w, IsIotaValue n A w → IsIotaValue n B w)
    {M M' : ClosedOrientedManifold 3} (hL : L.IsSurgeryPresentation M.orientation)
    (hL' : L'.IsSurgeryPresentation M'.orientation)
    (hM : AreOrientedHomeomorphic M.orientation M'.orientation) (hx : IsOmega n L x)
    (hx' : IsOmega n L' x') : x = x' :=
  ((isOmega_iff_of_isKirbyEquivalent
    ((hL.areOrientedHomeomorphic_iff_isKirbyEquivalent hL').1 hM) hslide).1 hx).unique hx'

end Canon.FiniteType.LMO

end
