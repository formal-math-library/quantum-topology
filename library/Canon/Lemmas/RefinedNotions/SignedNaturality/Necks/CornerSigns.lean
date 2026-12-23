/-
The signs of the ends by which the chosen systems of signs with one crossing added differ.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.JoinedSystem

/-!
# The signs of corners with one crossing added

One system of signs is chosen for each dimension.  With one crossing of fixed angle added, the
system in dimension `d + 1` differs from that in dimension `d` by signs of the ends.  These signs
are chosen for each angle, and with them the orientations of joined normal forms on the triangle
differ from those of the normal forms by one sign.

## Main definitions

* `RefinedNotions.SignedNecks.cornerSign`: the signs of the ends.

## Main results

* `RefinedNotions.SignedNecks.isSystemSign_cornerSign`: they turn one system into the other.
* `RefinedNotions.SignedNecks.exists_triangleSigns_join`: joined normal forms.
-/

open Set HeegaardFloer FloerAnalysis.Orientation FarFloer.Signs RefinedNotions.SignedNaturality
open FarFloer.ContactIndependence (triangleSections triangleTargets)
open Supplements.ContactIndependence (withAngle angleSigns isSignSystem_angleSigns
  isNormalised_angleSigns)

noncomputable section

namespace RefinedNotions.SignedNecks

variable (d : ℕ) [NeZero d] {p q r : ℝ}

/-- The *sign of a corner* when a crossing of angle `p` is added to it. -/
def cornerSign (p : ℝ) : (Fin d → ℝ) → ℤˣ :=
  Classical.epsilon (IsSystemSign (stripSigns d) (angleSigns p (stripSigns (d + 1))))

/-- **The signs of the corners** turn the system in dimension `d` into the one in dimension `d + 1`
with the crossing added. -/
theorem isSystemSign_cornerSign (hp : IsGeneric fun _ : Fin 1 => p) :
    IsSystemSign (stripSigns d) (angleSigns p (stripSigns (d + 1))) (cornerSign d p) :=
  Classical.epsilon_spec (exists_systemSigns (isSignSystem_stripSigns d)
    (isNormalised_stripSigns d) (isSignSystem_angleSigns hp (NeZero.pos d)
      (isSignSystem_stripSigns _)) (isNormalised_angleSigns hp (NeZero.pos d)
        (isNormalised_stripSigns _)))

/-- **Joined normal forms on the triangle** have the signs of the normal forms, up to one sign, the
signs of the corners, and the parity of the middle one if the first angle is odd. -/
theorem exists_triangleSigns_join (hp : IsGeneric fun _ : Fin 1 => p)
    (hq : IsGeneric fun _ : Fin 1 => q) (hr : IsGeneric fun _ : Fin 1 => r)
    {P : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hP : IsTrianglePotential (fun _ => p) (fun _ => q) (fun _ => r) P)
    (hb : BijOn (triangleModelOperator P) (triangleSections 1) (triangleTargets 1)) :
    ∃ κ : ℤˣ, ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ S f,
      IsTrianglePotential a b c S → IsTriangleFraming f S →
        triangleSigns (d + 1) (withAngle p a) (withAngle q b) (withAngle r c) (joinPotential S P)
          (liftBorder (lastSplitting d) f) =
            κ * cornerSign d p a * (cornerSign d q b * paritySign p b) * cornerSign d r c *
              triangleSigns d a b c S f :=
  exists_joinedSign (isSignSystem_stripSigns d) (isTriangleSignSystem_triangleSigns d)
    (isTriangleSignSystem_triangleSigns (d + 1)) (isSystemSign_cornerSign d hp)
    (isSystemSign_cornerSign d hq) (isSystemSign_cornerSign d hr) hp hq hr hP hb

end RefinedNotions.SignedNecks

end
