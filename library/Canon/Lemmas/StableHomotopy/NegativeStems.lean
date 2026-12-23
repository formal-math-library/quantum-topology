import Canon.Lemmas.StableHomotopy.Sphere
import Canon.Lemmas.StableHomotopy.SuspensionTowerConnectivity

/-!
# The sphere spectrum has no homotopy in negative degrees

A spectrum whose `k`-th space has trivial homotopy groups `π_i` for `0 < i < k`, for every `k`,
has trivial homotopy groups in negative degrees. The spaces `S^k ∧ S⁰` of the sphere spectrum are
spheres, so `π_n S` is trivial for `n < 0`.
-/

universe u

namespace SequentialSpectrum

/-- A spectrum whose `k`-th space has trivial homotopy groups `π_i` for `0 < i < k`, for every
`k`, has trivial homotopy groups in negative degrees: the terms `π_{n+k} (X_k)` of the colimit
are trivial for `n < 0`. -/
theorem subsingleton_homotopyGroup_of_neg_of_connected (X : SequentialSpectrum.{u})
    (h : ∀ k i : ℕ, 0 < i → i < k → Subsingleton (HomotopyGroup (Fin i) (X.space k) (X.base k)))
    (n : ℤ) (hn : n < 0) : Subsingleton (X.homotopyGroup n) := by
  have key : ∀ z : X.homotopyGroup n, z = 1 := by
    intro z
    obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n z
    have := h ((-n).toNat + 2 + j) (n.toNat + 2 + j) (by omega) (by omega)
    rw [Subsingleton.elim x 1, map_one]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- The `k`-th space `S^k ∧ S⁰` of the sphere spectrum has trivial homotopy groups `π_i` for
`0 < i < k`. -/
theorem subsingleton_homotopyGroup_sphereSpectrum_space {i k : ℕ} (hi : 0 < i) (hik : i < k) :
    Subsingleton (HomotopyGroup (Fin i) (sphereSpectrum.{u}.space k) (sphereSpectrum.{u}.base k)) :=
  haveI : T2Space (sphereSpectrum.{u}.space k) := SmashSphere.t2Space_bool (hi.trans hik)
  HomotopyGroup.subsingleton_of_collapse hi hik (sphereLoop k)
    (sphereLoop_surjective (hi.trans hik)) fun _ _ h => eq_of_sphereLoop_eq h

/-- The sphere spectrum has no homotopy in negative degrees. -/
theorem subsingleton_homotopyGroup_sphereSpectrum_of_neg (n : ℤ) (hn : n < 0) :
    Subsingleton (sphereSpectrum.{u}.homotopyGroup n) :=
  subsingleton_homotopyGroup_of_neg_of_connected sphereSpectrum
    (fun _ _ hi hik => subsingleton_homotopyGroup_sphereSpectrum_space hi hik) n hn

end SequentialSpectrum
