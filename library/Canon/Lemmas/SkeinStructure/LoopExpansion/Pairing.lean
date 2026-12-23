/-
The Gaussian pairing over the colours of a family of rings.
-/
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Expand
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Kernel
import Mathlib.Data.Fintype.Pi

/-!
# The pairing over the rings of a surgery presentation

The sites are one distinguished site, of any kind, and `m` rings, free colours with or without
link relations.  The pairing with weights `a i` glues `n i` struts to the legs at the ring `i`,
for all `n`, keeps what has no further leg at a ring and weights it by
`∏ (a i) ^ (n i) / (n i)!`.  Each strut lowers the degree by one, so the term of degree `d`
reads the term of degree `d + ∑ n i`; the sum is taken over `n i ≤ N`.

## Main definitions

* `SkeinStructure.LoopExpansion.ringKinds m o r`: the kinds of the sites.
* `SkeinStructure.LoopExpansion.pairRings o hr n`: the gluing of `n i` struts at every ring.
* `SkeinStructure.LoopExpansion.ringPairing o hr a N d`: the term of degree `d` of the pairing.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

/-- The sites of a presentation: the distinguished site of the kind `o` and `m` rings of the
kind `r`. -/
def ringKinds (m : ℕ) (o r : SiteKind) : Option (Fin m) → SiteKind
  | none => o
  | some _ => r

/-- With a colour without link relations at the distinguished site these are the sites of the
diagrams with beads. -/
theorem ringKinds_asterisk (r : SiteKind) :
    ringKinds m SiteKind.asterisk r = Beads.withColour fun _ : Fin m => r := by
  funext s
  cases s <;> rfl

/-- The distinguished site, as an injection of one site. -/
theorem injective_none : Function.Injective fun _ : Unit => (none : Option (Fin m)) :=
  fun _ _ _ => rfl

/-- The kind of the distinguished site. -/
theorem ringKinds_none (o r : SiteKind) (t : Unit) :
    ringKinds m o r ((fun _ => none : Unit → Option (Fin m)) t) = (fun _ : Unit => o) t :=
  rfl

variable (o : SiteKind) {r : SiteKind}
  (hr : r = SiteKind.asterisk ∨ r = SiteKind.circledAsterisk)

/-- The gluing of `n i` struts at each of the rings of a list. -/
def strutPairingOver (n : Fin m → ℕ) :
    List (Fin m) → (TangleSpace k (ringKinds m o r) →ₗ[k] TangleSpace k (ringKinds m o r))
  | [] => LinearMap.id
  | i :: l => strutPairing (ringKinds m o r) (some i) hr (n i) ∘ₗ strutPairingOver n l

/-- The gluing of `n i` struts at every ring, keeping the diagrams without further legs at the
rings, as diagrams at the distinguished site. -/
def pairRings (n : Fin m → ℕ) :
    TangleSpace k (ringKinds m o r) →ₗ[k] TangleSpace k (fun _ : Unit => o) :=
  restrictSites k (fun _ : Unit => o) (ringKinds m o r)
      (e := fun _ : Unit => (none : Option (Fin m))) injective_none (ringKinds_none o _) ∘ₗ
    strutPairingOver o hr n (List.finRange m)

/-- The weight of the gluing of `n i` struts at every ring. -/
def pairWeight (a : Fin m → k) (n : Fin m → ℕ) : k :=
  ∏ i, a i ^ n i / (n i).factorial

/-- The term of degree `d` of the pairing with weights `a`, at most `N` struts at each ring. -/
def ringPairing (a : Fin m → k) (N d : ℕ) :
    (ℕ → TangleSpace k (ringKinds m o r)) →ₗ[k] TangleSpace k (fun _ : Unit => o) :=
  ∑ n ∈ Fintype.piFinset fun _ : Fin m => Finset.range (N + 1),
    pairWeight a n • (pairRings o hr n ∘ₗ LinearMap.proj (d + ∑ i, n i))

/-- The value of the pairing. -/
theorem ringPairing_apply (a : Fin m → k) (N d : ℕ) (f : ℕ → TangleSpace k (ringKinds m o r)) :
    ringPairing o hr a N d f =
      ∑ n ∈ Fintype.piFinset fun _ : Fin m => Finset.range (N + 1),
        pairWeight a n • pairRings o hr n (f (d + ∑ i, n i)) := by
  rw [ringPairing, LinearMap.sum_apply]
  rfl

end SkeinStructure.LoopExpansion

end
