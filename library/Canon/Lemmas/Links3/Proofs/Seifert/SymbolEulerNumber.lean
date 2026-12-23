import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Cases
import Canon.Published3.Seifert.EulerNumber

/-!
# The Euler number of a Seifert symbol

The proofs that Seifert fibrations are unique up to isotopy use the sum `b + ∑ βᵢ / αᵢ` of a Seifert
symbol.  The official Euler number is its negative.
-/

namespace Published3.Links.SymbolEulerNumber

/-- The Euler number of a Seifert symbol is minus the sum `b + ∑ βᵢ / αᵢ`. -/
theorem symbolEulerNumber_eq (I : Manifold3.SeifertSymbol) :
    Seifert.symbolEulerNumber I = -I.eulerSum :=
  rfl

end Published3.Links.SymbolEulerNumber
