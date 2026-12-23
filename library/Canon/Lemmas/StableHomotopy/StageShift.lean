import Canon.Lemmas.StableHomotopy.Basic

/-!
# Isomorphisms of homotopy groups of spectra from isomorphisms of stages

The group `π_n X` of a spectrum is the colimit of the stages `π_{n+k} (X_k)` along the suspension
homomorphisms.  A family of isomorphisms from the stages of `π_n X` to the stages of `π_{n'} Y`,
shifted by a fixed number of steps and compatible with the suspension homomorphisms, induces an
isomorphism `π_n X ≃ π_{n'} Y`.  Homotopy groups of spaces are also transported along equalities
of the level and of the dimension, compatibly with the suspension homomorphisms.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u}) {Y : SequentialSpectrum.{u}}

/-- Two elements of `π_n X` are the classes of two elements of a common stage. -/
theorem exists_homotopyGroupOf₂ (n : ℤ) (z w : X.homotopyGroup n) :
    ∃ (j : ℕ) (x y : X.Stage n.toNat ((-n).toNat + 2) j),
      X.homotopyGroupOf n j x = z ∧ X.homotopyGroupOf n j y = w := by
  obtain ⟨j, x, y, rfl, rfl⟩ :=
    DirectLimit.exists_eq_mk₂ (f := X.bonding n.toNat ((-n).toNat + 2)) z w
  exact ⟨j, x, y, rfl, rfl⟩

/-- The identification of `π_m (X_k)` with `π_{m'} (X_{k'})` for `k = k'` and `m = m'`. -/
def castLevel {k k' m m' : ℕ} (hk : k = k') (hm : m = m') [Nonempty (Fin m)]
    [Nonempty (Fin m')] :
    HomotopyGroup (Fin m) (X.space k) (X.base k) ≃*
      HomotopyGroup (Fin m') (X.space k') (X.base k') := by
  subst hk hm
  exact MulEquiv.refl _

/-- The identifications of homotopy groups along equalities of level and dimension commute with
the suspension homomorphisms. -/
theorem suspensionHom_castLevel {k k' m m' : ℕ} (hk : k = k') (hm : m = m') [Nonempty (Fin m)]
    [Nonempty (Fin m')] (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    X.suspensionHom k' m' (X.castLevel hk hm x) =
      X.castLevel (congrArg (· + 1) hk) (congrArg (· + 1) hm) (X.suspensionHom k m x) := by
  subst hk hm
  rfl

variable {X} in
/-- The identifications of homotopy groups along equalities of level and dimension commute with
the homomorphisms induced by a map of spectra. -/
theorem castLevel_mapHomotopyGroup (f : X ⟶ Y) {k k' m m' : ℕ} (hk : k = k') (hm : m = m')
    [Nonempty (Fin m)] [Nonempty (Fin m')] (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    Y.castLevel hk hm (f.mapHomotopyGroup k m x) =
      f.mapHomotopyGroup k' m' (X.castLevel hk hm x) := by
  subst hk hm
  rfl

variable {X}

section StageShift

variable (n n' : ℤ) (δ : ℕ)
  (φ : ∀ j, X.Stage n.toNat ((-n).toNat + 2) j ≃* Y.Stage n'.toNat ((-n').toNat + 2) (δ + j))
  (hφ : ∀ j x, φ (j + 1) (X.suspensionHom ((-n).toNat + 2 + j) (n.toNat + 2 + j) x) =
    Y.suspensionHom ((-n').toNat + 2 + (δ + j)) (n'.toNat + 2 + (δ + j)) (φ j x))

include hφ in
/-- Isomorphisms of stages that commute with the suspension homomorphisms commute with the
bonding maps. -/
theorem stageShift_bonding {i j : ℕ} (h : i ≤ j) (x : X.Stage n.toNat ((-n).toNat + 2) i) :
    φ j (X.bonding n.toNat ((-n).toNat + 2) i j h x) =
      Y.bonding n'.toNat ((-n').toNat + 2) (δ + i) (δ + j) (Nat.add_le_add_left h δ)
        (φ i x) := by
  induction j, h using Nat.le_induction with
  | base => rw [X.bonding_self, Y.bonding_self]
  | succ j h ih =>
    rw [X.bonding_succ _ _ h, hφ, ih]
    exact (Y.bonding_succ _ _ (Nat.add_le_add_left h δ) (φ i x)).symm

/-- The map `π_n X → π_{n'} Y` induced by maps of stages, shifted by `δ` steps, that commute with
the suspension homomorphisms. -/
def stageShiftFun : X.homotopyGroup n → Y.homotopyGroup n' :=
  DirectLimit.lift (X.bonding n.toNat ((-n).toNat + 2))
    (fun j x => Y.homotopyGroupOf n' (δ + j) (φ j x)) fun i j h x => by
      rw [stageShift_bonding n n' δ φ hφ h x, Y.homotopyGroupOf_bonding]

/-- The induced map on the class of an element of a stage. -/
theorem stageShiftFun_of (j : ℕ) (x : X.Stage n.toNat ((-n).toNat + 2) j) :
    stageShiftFun n n' δ φ hφ (X.homotopyGroupOf n j x) =
      Y.homotopyGroupOf n' (δ + j) (φ j x) := rfl

/-- The induced map `π_n X → π_{n'} Y` is bijective. -/
theorem stageShiftFun_bijective : Function.Bijective (stageShiftFun n n' δ φ hφ) := by
  constructor
  · intro z w hzw
    obtain ⟨j, x, y, rfl, rfl⟩ := X.exists_homotopyGroupOf₂ n z w
    rw [stageShiftFun_of, stageShiftFun_of, homotopyGroupOf_eq_iff] at hzw
    obtain ⟨l, h₁, h₂, e⟩ := hzw
    have hl : j ≤ l := (Nat.le_add_left j δ).trans h₁
    have e' := congrArg (Y.bonding n'.toNat ((-n').toNat + 2) l (δ + l)
      (Nat.le_add_left l δ)) e
    rw [DirectedSystem.map_map (f := fun _ _ h => Y.bonding n'.toNat ((-n').toNat + 2) _ _ h),
      DirectedSystem.map_map (f := fun _ _ h => Y.bonding n'.toNat ((-n').toNat + 2) _ _ h),
      ← stageShift_bonding n n' δ φ hφ hl x, ← stageShift_bonding n n' δ φ hφ hl y] at e'
    exact (homotopyGroupOf_eq_iff n x y).2 ⟨l, hl, hl, (φ l).injective e'⟩
  · intro w
    obtain ⟨j, y, rfl⟩ := exists_homotopyGroupOf n' w
    refine ⟨X.homotopyGroupOf n j ((φ j).symm
      (Y.bonding n'.toNat ((-n').toNat + 2) j (δ + j) (Nat.le_add_left j δ) y)), ?_⟩
    rw [stageShiftFun_of, MulEquiv.apply_symm_apply, Y.homotopyGroupOf_bonding]

/-- The isomorphism `π_n X ≃ π_{n'} Y` induced by isomorphisms of stages, shifted by `δ` steps,
that commute with the suspension homomorphisms. -/
def stageShift : X.homotopyGroup n ≃* Y.homotopyGroup n' :=
  MulEquiv.ofBijective
    ({ toFun := stageShiftFun n n' δ φ hφ
       map_one' := by
         rw [show (1 : X.homotopyGroup n) = X.homotopyGroupOf n 0 1 from (map_one _).symm,
           stageShiftFun_of, map_one, map_one]
       map_mul' := fun z w => by
         obtain ⟨j, x, y, rfl, rfl⟩ := X.exists_homotopyGroupOf₂ n z w
         rw [← map_mul, stageShiftFun_of, stageShiftFun_of, stageShiftFun_of, map_mul,
           map_mul] } : X.homotopyGroup n →* Y.homotopyGroup n')
    (stageShiftFun_bijective n n' δ φ hφ)

/-- The induced isomorphism on the class of an element of a stage. -/
theorem stageShift_of (j : ℕ) (x : X.Stage n.toNat ((-n).toNat + 2) j) :
    stageShift n n' δ φ hφ (X.homotopyGroupOf n j x) = Y.homotopyGroupOf n' (δ + j) (φ j x) :=
  rfl

include hφ in
/-- The isomorphisms induced by isomorphisms of stages are natural: if maps of spectra
`a : X ⟶ X'` and `b : Y ⟶ Y'` commute with the isomorphisms of stages, then the induced
homomorphisms of homotopy groups commute with the induced isomorphisms. -/
theorem stageShift_homotopyGroupMap {X' Y' : SequentialSpectrum.{u}}
    (φ' : ∀ j, X'.Stage n.toNat ((-n).toNat + 2) j ≃*
      Y'.Stage n'.toNat ((-n').toNat + 2) (δ + j))
    (hφ' : ∀ j x, φ' (j + 1) (X'.suspensionHom ((-n).toNat + 2 + j) (n.toNat + 2 + j) x) =
      Y'.suspensionHom ((-n').toNat + 2 + (δ + j)) (n'.toNat + 2 + (δ + j)) (φ' j x))
    (a : X ⟶ X') (b : Y ⟶ Y')
    (hab : ∀ j x, φ' j (a.mapHomotopyGroup ((-n).toNat + 2 + j) (n.toNat + 2 + j) x) =
      b.mapHomotopyGroup ((-n').toNat + 2 + (δ + j)) (n'.toNat + 2 + (δ + j)) (φ j x))
    (z : X.homotopyGroup n) :
    stageShift n n' δ φ' hφ' (a.homotopyGroupMap n z) =
      b.homotopyGroupMap n' (stageShift n n' δ φ hφ z) := by
  obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf n z
  rw [Hom.homotopyGroupMap_of, stageShift_of, stageShift_of, Hom.homotopyGroupMap_of, hab]

end StageShift

end SequentialSpectrum
