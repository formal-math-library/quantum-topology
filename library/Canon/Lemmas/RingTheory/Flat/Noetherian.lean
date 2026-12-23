/-
Noetherian rings and faithfully flat maps.
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Noetherian rings and faithfully flat maps

* `RingHom.FaithfullyFlat.isNoetherianRing`: noetherian rings descend along faithfully flat maps.
-/

/-- **Noetherian rings descend** along faithfully flat maps. -/
theorem RingHom.FaithfullyFlat.isNoetherianRing {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing S] {f : R →+* S} (hf : f.FaithfullyFlat) : IsNoetherianRing R := by
  let _ := f.toAlgebra
  have : Module.FaithfullyFlat R S := hf
  have h (I : Ideal R) : (I.map f).comap f = I := I.comap_map_eq_self_of_faithfullyFlat (B := S)
  have hf : Monotone (Ideal.map f) := fun _ _ h ↦ Ideal.map_mono h
  exact isNoetherian_iff'.2
    (hf.strictMono_of_injective (Function.LeftInverse.injective h)).wellFoundedGT
