import Canon.Lemmas.Links3.Proofs.Category.FusionSymbolSystem
import Canon.Lemmas.Links3.Proofs.Category.TambaraYamagami
import Canon.Published3.TambaraYamagami.FSymbols

/-!
# The 6j-symbols of the Tambara–Yamagami categories

The 6j-symbols that the proofs take for the triple `(A, χ, τ)` are the official F-symbols of the
Tambara–Yamagami category `TY(A, χ, τ)`, with the same labels, unit and fusion rules.
-/

universe v u

namespace Published3.Links.TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]
  (D : Canon.TambaraYamagamiDatum k A)

/-- The numbers are the official F-symbols. -/
theorem symbols_eq :
    Canon.TambaraYamagamiDatum.symbols D =
      (Published3.TambaraYamagami.fSymbolSystem (datumEquiv D)).F :=
  (fSymbol_eq D).symm

/-- Every label has an antiparticle. -/
theorem hasAntiparticles :
    FusionSymbolSystem.HasAntiparticles (Canon.TambaraYamagamiDatum.fusionSymbols D) := fun a => by
  obtain ⟨b, hb⟩ := (Published3.TambaraYamagami.fSymbolSystem (datumEquiv D)).exists_antiparticle a
  rw [← symbols_eq] at hb
  exact ⟨b, hb⟩

/-- The system of 6j-symbols, with its unit and its fusion rules, is the official system of
F-symbols. -/
theorem equiv_fusionSymbols :
    FusionSymbolSystem.equiv
        ⟨Canon.TambaraYamagamiDatum.fusionSymbols D, hasAntiparticles D⟩ =
      Published3.TambaraYamagami.fSymbolSystem (datumEquiv D) :=
  FSymbolSystem.eq_of_F_eq (by funext s t u; exact propext (fusion_iff D s t u).symm) rfl
    (symbols_eq D)

end Published3.Links.TambaraYamagami
