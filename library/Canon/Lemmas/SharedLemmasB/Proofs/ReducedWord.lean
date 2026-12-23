/-
Reduced words and the lacing number of a Cartan datum.
-/
import Canon.Bridge.Proofs.QuantumLie.SimpleDatum
import Canon.Lemmas.RootSystem.Highest

/-!
# Reduced words and the lacing number of a Cartan datum

The proofs of the library have a second structure of Cartan data, `Canon.CartanDatum`, with
reduced words and a lacing number of its own.  Reduced words are the same for both.  The lacing
number is read off the Cartan matrix there and defined by the lengths of the roots here: for a
datum of finite type the two numbers agree exactly when the datum is indecomposable.

## Main results

* `SharedLemmasB.isReducedWord_toOther_iff`: the reduced words agree.
* `SharedLemmasB.lacingNumber_toOther`: the lacing numbers of an indecomposable datum of finite type
  agree, whatever the scale of its symmetrisers.
* `SharedLemmasB.lacingNumber_toOther_eq_iff`: they agree for no other datum of finite type.
-/

open QuantumGroup

namespace SharedLemmasB

variable {I : Type*} (C : CartanDatum I)

/-- **Reduced words.** A word is reduced for a Cartan datum exactly when it is reduced for the
corresponding datum of the other structure. -/
theorem isReducedWord_toOther_iff (w : List I) :
    C.toOther.IsReducedWord w ↔ C.IsReducedWord w :=
  forall_congr' fun v => imp_congr (C.wordProd_toOther_eq_iff v w) Iff.rfl

variable [Fintype I]

/-- **The lacing number of an indecomposable datum of finite type**: the greatest absolute value
of an off-diagonal entry of the Cartan matrix, or one if all these entries vanish, is the ratio of
the square lengths of the long and the short roots. -/
theorem lacingNumber_toOther (hC : C.IsFiniteType) (hi : C.IsIndecomposable) :
    C.toOther.lacingNumber = C.lacingNumber := by
  have hne : Nonempty I := hi.1
  set g := C.toOther.symmetriserGcd with hg
  have hg0 : 0 < g := C.toOther.symmetriserGcd_pos
  have hdvd : ∀ i, g ∣ C.d i := C.toOther.symmetriserGcd_dvd
  have hS : C.toOther.IsSimple := by
    refine ⟨C.isFiniteType_toOther hC, hne, fun s hs hs' => ?_⟩
    by_contra h
    push Not at h
    have hu := hi.2 s.toFinite.toFinset (by simpa using hs) fun i hi j hj => by
      simpa using h i (by simpa using hi) j (by simpa using hj)
    exact hs' (by simpa using congrArg (fun t : Finset I => (t : Set I)) hu)
  obtain ⟨k, hk⟩ : ∃ k, C.d k = g := by
    by_contra! hne'
    have h1 : ∀ k, C.d k = C.toOther.lacingNumber * g := fun k =>
      (hS.d_eq_or_eq k).resolve_left (hne' k)
    obtain ⟨i⟩ := hne
    refine hne' i (Nat.dvd_antisymm (Finset.dvd_gcd fun j _ => ?_) (hdvd i))
    rw [QuantumGroup.CartanDatum.toOther_d, h1 i, h1 j]
  -- the datum with the symmetrisers divided by their greatest common divisor
  have hd : ∀ i, C.d i = g * (C.d i / g) := fun i => (Nat.mul_div_cancel' (hdvd i)).symm
  let C' : CartanDatum I :=
    { cartan := C.cartan
      d := fun i => C.d i / g
      cartan_diag := C.cartan_diag
      cartan_nonpos := C.cartan_nonpos
      d_pos := fun i => Nat.div_pos (Nat.le_of_dvd (C.d_pos i) (hdvd i)) hg0
      symm := fun i j => by
        have h := C.symm i j
        rw [hd i, hd j, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc] at h
        exact mul_left_cancel₀ (by exact_mod_cast hg0.ne') h }
  have hC' : C'.IsSimple := by
    refine ⟨fun β hβ => ?_, hi, k, by rw [show C'.d k = C.d k / g from rfl, hk, Nat.div_self hg0]⟩
    have h := hC β hβ
    have hs : C.rootNorm β = g * C'.rootNorm β := by
      rw [C.rootNorm_eq_sum, C'.rootNorm_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd i, show C'.d i = C.d i / g from rfl, show C'.cartan = C.cartan from rfl]
      push_cast
      ring
    rw [hs] at h
    exact pos_of_mul_pos_right h (by exact_mod_cast hg0.le)
  exact (C'.lacingNumber_toOther hC').trans (CartanDatum.lacingNumber_eq_of_cartan_eq rfl)

/-- **For which data the lacing numbers agree**: a datum of finite type has the same lacing number
in both senses exactly when it is indecomposable; otherwise one of the two is `0` and the other is
positive. -/
theorem lacingNumber_toOther_eq_iff (hC : C.IsFiniteType) :
    C.toOther.lacingNumber = C.lacingNumber ↔ C.IsIndecomposable := by
  refine ⟨fun h => ?_, lacingNumber_toOther C hC⟩
  by_contra hi
  rw [CartanDatum.lacingNumber_of_not_isIndecomposable hi] at h
  have := (C.isFiniteType_toOther hC).lacingNumber_mem.1
  omega

end SharedLemmasB
