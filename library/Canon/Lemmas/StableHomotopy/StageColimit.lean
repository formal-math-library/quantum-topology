import Canon.Lemmas.StableHomotopy.StageShift

/-!
# The homotopy groups of a spectrum as a colimit over all its spaces

The group `π_n X` of a spectrum `X` is the colimit of the groups `π_{n+k} (X_k)` over all the
spaces of `X` with `n + k ≥ 1`: leaving out the first of them, as the definition does, changes
nothing.

* `SequentialSpectrum.exists_homotopyGroup_universal`: the universal property of `π_n X`.
-/

universe u v

noncomputable section

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u}) (n : ℤ)

/-- Homomorphisms from the stages of `π_n X` that agree with the suspension homomorphisms come from
exactly one homomorphism on `π_n X`. -/
theorem existsUnique_homotopyGroupOf {A : Type v} [Group A]
    (φ : ∀ j, X.Stage n.toNat ((-n).toNat + 2) j →* A)
    (hφ : ∀ j x, φ (j + 1) (X.suspensionHom ((-n).toNat + 2 + j) (n.toNat + 2 + j) x) = φ j x) :
    ∃! ψ : X.homotopyGroup n →* A, ∀ j x, ψ (X.homotopyGroupOf n j x) = φ j x := by
  refine ⟨MonoidHom.mk' (DirectLimit.lift (X.bonding n.toNat ((-n).toNat + 2)) (φ ·)
    fun i j h x => ?_) fun z w => ?_, fun _ _ => rfl, fun ψ hψ => MonoidHom.ext fun z => ?_⟩
  · induction j, h using Nat.le_induction with
    | base => rw [X.bonding_self]
    | succ j h ih => rw [X.bonding_succ _ _ h, hφ, ih]
  · obtain ⟨j, x, y, rfl, rfl⟩ := X.exists_homotopyGroupOf₂ n z w
    rw [← map_mul]
    exact map_mul (φ j) x y
  · obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n z
    exact hψ j x

/-- **The group `π_n X` is the colimit of the groups `π_{n+k} (X_k)`** along the suspension
homomorphisms, over all `k` with `n + k ≥ 1`. -/
theorem exists_homotopyGroup_universal :
    ∃ c : ∀ (k m : ℕ) [Nonempty (Fin m)], (m : ℤ) = n + k →
        (HomotopyGroup (Fin m) (X.space k) (X.base k) →* X.homotopyGroup n),
      (∀ (k m : ℕ) [Nonempty (Fin m)] (h h') (x : HomotopyGroup (Fin m) (X.space k) (X.base k)),
        c (k + 1) (m + 1) h' (X.suspensionHom k m x) = c k m h x) ∧
      ∀ (A : Type v) [Group A] (g : ∀ (k m : ℕ) [Nonempty (Fin m)], (m : ℤ) = n + k →
          (HomotopyGroup (Fin m) (X.space k) (X.base k) →* A)),
        (∀ (k m : ℕ) [Nonempty (Fin m)] (h h') (x : HomotopyGroup (Fin m) (X.space k) (X.base k)),
          g (k + 1) (m + 1) h' (X.suspensionHom k m x) = g k m h x) →
        ∃! ψ : X.homotopyGroup n →* A, ∀ (k m : ℕ) [Nonempty (Fin m)] (h)
          (x : HomotopyGroup (Fin m) (X.space k) (X.base k)), ψ (c k m h x) = g k m h x := by
  have key : ∀ {k m : ℕ}, (m : ℤ) = n + k →
      k + 1 + 1 = (-n).toNat + 2 + (k - (-n).toNat) ∧
        m + 1 + 1 = n.toNat + 2 + (k - (-n).toNat) := by omega
  have step : ∀ {i j k m : ℕ} [Nonempty (Fin m)] (hk : k = (-n).toNat + 2 + i)
      (hm : m = n.toNat + 2 + i) (hk' : k + 1 = (-n).toNat + 2 + j)
      (hm' : m + 1 = n.toNat + 2 + j) (y : HomotopyGroup (Fin m) (X.space k) (X.base k)),
      X.homotopyGroupOf n j (X.castLevel hk' hm' (X.suspensionHom k m y)) =
        X.homotopyGroupOf n i (X.castLevel hk hm y) := by
    intro i j k m _ hk hm hk' hm' y
    obtain rfl : j = i + 1 := by omega
    subst hk hm
    exact X.homotopyGroupOf_suspension n i y
  refine ⟨fun k m _ h => (X.homotopyGroupOf n (k - (-n).toNat)).comp
    ((X.castLevel (key h).1 (key h).2).toMonoidHom.comp
      ((X.suspensionHom (k + 1) (m + 1)).comp (X.suspensionHom k m))), fun k m _ h h' x =>
    step (key h).1 (key h).2 _ _ _, fun A _ g hg => ?_⟩
  have hφ : ∀ j, ((n.toNat + 2 + j : ℕ) : ℤ) = n + ((-n).toNat + 2 + j : ℕ) := by omega
  obtain ⟨ψ, hψ, huniq⟩ := X.existsUnique_homotopyGroupOf n (fun j => g _ _ (hφ j))
    fun j x => hg _ _ _ _ x
  have cast : ∀ {i k m : ℕ} [Nonempty (Fin m)] (h : (m : ℤ) = n + k)
      (hk : k = (-n).toNat + 2 + i) (hm : m = n.toNat + 2 + i)
      (y : HomotopyGroup (Fin m) (X.space k) (X.base k)),
      g _ _ (hφ i) (X.castLevel hk hm y) = g k m h y := by
    intro i k m _ h hk hm y
    subst hk hm
    rfl
  refine ⟨ψ, fun k m _ h x => ?_, fun ψ' hψ' => huniq ψ' fun j x => ?_⟩
  · refine (hψ _ _).trans ((cast (by omega) _ _ _).trans ?_)
    exact (hg _ _ (by omega) _ _).trans (hg _ _ _ _ x)
  · refine (congrArg ψ' ?_).trans (hψ' _ _ (hφ j) x)
    exact ((step (i := j + 1) (by omega) (by omega) _ _ _).trans (step rfl rfl _ _ x)).symm

end SequentialSpectrum
