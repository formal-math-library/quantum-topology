import Canon.Soergel.HomotopyData
import Canon.Published3.Soergel.MappingCone

/-!
# Gaussian elimination for two complexes with a common term

Let `R` and `B` be graded bimodules, with maps `μ : B → R(1)` and `ν : R(-1) → B`. The identity of
`B` is a chain map from the complex `B → R(1)` to the complex `R(-1) → B`. Its mapping cone contains
`B` twice, and cancelling the two copies leaves the complex `R(-1) → R(1)` with the map `μ ∘ ν`.
-/

noncomputable section

open Soergel Soergel.BimoduleComplex

namespace Published3.Soergel

variable {k : Type} [CommRing k] {n : ℕ} {R B : BimoduleComplex k n}

private theorem mappingCone_d_apply {A B : BimoduleComplex k n} (φ : A.carrier →ₗ[k] B.carrier)
    (hφ : A.IsHom B 0 φ) (hd : φ ∘ₗ A.d = B.d ∘ₗ φ) (m : A.carrier × B.carrier) :
    (mappingCone φ hφ hd).d m = (-A.d m.1, φ m.1 + B.d m.2) := by
  refine Prod.ext ?_ rfl
  change (((-1 : ℤ).negOnePow : ℤ) : k) • A.d m.1 = -A.d m.1
  simp

/-- Graded bimodules in homological degree zero `R` and `B`, with bimodule maps `B → R(1)`,
`R(-1) → B` and `R(-1) → R(1)`, the third being the composite of the other two. -/
structure TwoTermMaps (R B : BimoduleComplex k n) where
  /-- The map from `B` to `R(1)`. -/
  μ : B.carrier →ₗ[k] R.carrier
  /-- The map from `R(-1)` to `B`. -/
  ν : R.carrier →ₗ[k] B.carrier
  /-- The map from `R(-1)` to `R(1)`. -/
  δ : R.carrier →ₗ[k] R.carrier
  hμ : IsBimodHom B R 1 0 μ
  hν : IsBimodHom R B 1 0 ν
  hδ : ∀ m, μ (ν m) = δ m
  hR : R.d = 0
  hB : B.d = 0

namespace TwoTermMaps

variable (T : TwoTermMaps R B)

/-- The complex `B → R(1)`, with `B` in homological degree zero. -/
def source : BimoduleComplex k n :=
  cone B (R.shift (-1) 1) T.μ
    ⟨fun i => LinearMap.ext (T.hμ.xl i), fun i => LinearMap.ext (T.hμ.xr i), fun a b m hm => by
      have h := T.hμ.mem a b m hm
      rwa [show a + 1 = a - -1 by ring, show b + 0 = b + 1 - 1 by ring] at h⟩
    (comp_add_comp_eq_zero _ _ _ T.hB (shift_d_eq_zero _ _ _ T.hR))

/-- The complex `R(-1) → B`, with `B` in homological degree zero. -/
def target : BimoduleComplex k n :=
  cone (R.shift 1 (-1)) B T.ν
    ⟨fun i => LinearMap.ext (T.hν.xl i), fun i => LinearMap.ext (T.hν.xr i), fun a b m hm => by
      have h := T.hν.mem _ _ m hm
      rwa [show a - 1 + 1 = a by ring, show b - -1 + 0 = b + 1 by ring] at h⟩
    (comp_add_comp_eq_zero _ _ _ (shift_d_eq_zero _ _ _ T.hR) T.hB)

/-- The identity of `B`, as a chain map from `B → R(1)` to `R(-1) → B`. -/
def change : T.source.carrier →ₗ[k] T.target.carrier :=
  LinearMap.inr k R.carrier B.carrier ∘ₗ LinearMap.fst k B.carrier R.carrier

theorem isHom_change : T.source.IsHom T.target 0 T.change := by
  refine ⟨fun j => ?_, fun j => ?_, fun a b m hm => ?_⟩
  · exact LinearMap.ext fun m => Prod.ext (map_zero (R.xl j)).symm rfl
  · exact LinearMap.ext fun m => Prod.ext (map_zero (R.xr j)).symm rfl
  · rw [add_zero]
    exact ⟨zero_mem _, hm.1⟩

theorem source_d (m : B.carrier × R.carrier) : T.source.d m = (0, T.μ m.1) := by
  change (B.d m.1, T.μ m.1 + (((1 : ℤ).negOnePow : ℤ) : k) • R.d m.2) =
    ((0 : B.carrier), T.μ m.1)
  rw [T.hB, T.hR, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, add_zero]

theorem target_d (m : R.carrier × B.carrier) : T.target.d m = (0, T.ν m.1) := by
  change ((((-1 : ℤ).negOnePow : ℤ) : k) • R.d m.1, T.ν m.1 + B.d m.2) =
    ((0 : R.carrier), T.ν m.1)
  rw [T.hB, T.hR, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, add_zero]

theorem change_comp_d : T.change ∘ₗ T.source.d = T.target.d ∘ₗ T.change := by
  refine LinearMap.ext fun m => ?_
  refine (congrArg T.change (T.source_d m)).trans (Eq.trans ?_ (T.target_d (T.change m)).symm)
  exact Prod.ext rfl (map_zero T.ν).symm

theorem isBimodHom_δ : IsBimodHom R R 2 0 T.δ where
  xl i m := by rw [← T.hδ, ← T.hδ, T.hν.xl, T.hμ.xl]
  xr i m := by rw [← T.hδ, ← T.hδ, T.hν.xr, T.hμ.xr]
  mem a b m hm := by
    have h := T.hμ.mem _ _ _ (T.hν.mem a b m hm)
    rwa [T.hδ, add_assoc, add_zero, show (1 : ℤ) + 1 = 2 by ring] at h

theorem isHom_δ : (R.shift 1 (-1)).IsHom (R.shift (-1) 0) 1 T.δ := by
  refine ⟨fun i => LinearMap.ext (T.isBimodHom_δ.xl i),
    fun i => LinearMap.ext (T.isBimodHom_δ.xr i), fun a b m hm => ?_⟩
  have h := T.isBimodHom_δ.mem _ _ m hm
  rwa [show a - 1 + 2 = a - -1 by ring, show b - -1 + 0 = b + 1 - 0 by ring] at h

/-- The complex `R(-1) → R(1)`, with `R(1)` in homological degree zero. -/
def reduced : BimoduleComplex k n :=
  cone (R.shift 1 (-1)) (R.shift (-1) 0) T.δ T.isHom_δ
    (comp_add_comp_eq_zero _ _ _ (shift_d_eq_zero _ _ _ T.hR) (shift_d_eq_zero _ _ _ T.hR))

theorem reduced_d (m : R.carrier × R.carrier) : T.reduced.d m = (0, T.δ m.1) := by
  change ((((-1 : ℤ).negOnePow : ℤ) : k) • R.d m.1,
    T.δ m.1 + (((0 : ℤ).negOnePow : ℤ) : k) • R.d m.2) = ((0 : R.carrier), T.δ m.1)
  rw [T.hR, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, smul_zero, add_zero]

/-- The mapping cone of the identity of `B`, as a chain map from `B → R(1)` to `R(-1) → B`. -/
def changeCone : BimoduleComplex k n :=
  mappingCone T.change T.isHom_change T.change_comp_d

theorem changeCone_d (m : (B.carrier × R.carrier) × R.carrier × B.carrier) :
    T.changeCone.d m = ((0, -T.μ m.1.1), (0, m.1.1 + T.ν m.2.1)) := by
  refine (mappingCone_d_apply _ _ _ _).trans ?_
  rw [T.source_d, T.target_d]
  refine Prod.ext (Prod.ext neg_zero rfl) (Prod.ext (add_zero 0) rfl)

/-- The projection of the cone onto `R(-1) → R(1)`: the identity on `R(-1)` and `R(1)`, the map `μ`
on the second copy of `B` and zero on the first. -/
def projection : T.changeCone.carrier →ₗ[k] T.reduced.carrier where
  toFun (m : (B.carrier × R.carrier) × R.carrier × B.carrier) := (m.2.1, m.1.2 + T.μ m.2.2)
  map_add' (m m' : (B.carrier × R.carrier) × R.carrier × B.carrier) := by
    change (m.2.1 + m'.2.1, m.1.2 + m'.1.2 + T.μ (m.2.2 + m'.2.2)) =
      (m.2.1 + m'.2.1, m.1.2 + T.μ m.2.2 + (m'.1.2 + T.μ m'.2.2))
    rw [map_add, add_add_add_comm]
  map_smul' c (m : (B.carrier × R.carrier) × R.carrier × B.carrier) := by
    change (c • m.2.1, c • m.1.2 + T.μ (c • m.2.2)) = (c • m.2.1, c • (m.1.2 + T.μ m.2.2))
    rw [map_smul, smul_add]

/-- The inclusion of `R(-1) → R(1)` in the cone: the identity on `R(1)`, and the identity minus the
map `ν` to the first copy of `B` on `R(-1)`. -/
def inclusion : T.reduced.carrier →ₗ[k] T.changeCone.carrier where
  toFun (m : R.carrier × R.carrier) :=
    (((-T.ν m.1, m.2), (m.1, 0)) : (B.carrier × R.carrier) × R.carrier × B.carrier)
  map_add' (m m' : R.carrier × R.carrier) := by
    change (((-T.ν (m.1 + m'.1), m.2 + m'.2), (m.1 + m'.1, 0)) :
        (B.carrier × R.carrier) × R.carrier × B.carrier) =
      ((-T.ν m.1 + -T.ν m'.1, m.2 + m'.2), (m.1 + m'.1, 0 + 0))
    rw [map_add, neg_add, add_zero]
  map_smul' c (m : R.carrier × R.carrier) := by
    change (((-T.ν (c • m.1), c • m.2), (c • m.1, 0)) :
        (B.carrier × R.carrier) × R.carrier × B.carrier) =
      ((c • -T.ν m.1, c • m.2), (c • m.1, c • (0 : B.carrier)))
    rw [map_smul, smul_neg, smul_zero]

/-- The homotopy on the cone: minus the identity from the second copy of `B` to the first. -/
def homotopy : T.changeCone.carrier →ₗ[k] T.changeCone.carrier :=
  LinearMap.inl k (B.carrier × R.carrier) (R.carrier × B.carrier) ∘ₗ
    LinearMap.inl k B.carrier R.carrier ∘ₗ
      (-(LinearMap.snd k R.carrier B.carrier ∘ₗ
        LinearMap.snd k (B.carrier × R.carrier) (R.carrier × B.carrier)))

theorem isBimodHom_projection : IsBimodHom T.changeCone T.reduced 0 0 T.projection where
  xl j (m : (B.carrier × R.carrier) × R.carrier × B.carrier) := by
    change (R.xl j m.2.1, R.xl j m.1.2 + T.μ (B.xl j m.2.2)) =
      (R.xl j m.2.1, R.xl j (m.1.2 + T.μ m.2.2))
    rw [T.hμ.xl, map_add]
  xr j (m : (B.carrier × R.carrier) × R.carrier × B.carrier) := by
    change (R.xr j m.2.1, R.xr j m.1.2 + T.μ (B.xr j m.2.2)) =
      (R.xr j m.2.1, R.xr j (m.1.2 + T.μ m.2.2))
    rw [T.hμ.xr, map_add]
  mem p q m hm := by
    rw [add_zero, add_zero]
    refine ⟨hm.2.1, add_mem ?_ ?_⟩
    · have h : m.1.2 ∈ R.piece (p - 0 - -1) (q - -1 - 1) := hm.1.2
      rwa [show p - 0 - -1 = p - -1 by ring, show q - -1 - 1 = q - 0 by ring] at h
    · have h := T.hμ.mem p q m.2.2 hm.2.2
      rwa [show p + 1 = p - -1 by ring, show q + 0 = q - 0 by ring] at h

theorem isBimodHom_inclusion : IsBimodHom T.reduced T.changeCone 0 0 T.inclusion where
  xl j (m : R.carrier × R.carrier) := Prod.ext (Prod.ext
      ((congrArg (- ·) (T.hν.xl j m.1)).trans (map_neg (B.xl j) _).symm) rfl)
    (Prod.ext rfl (map_zero (B.xl j)).symm)
  xr j (m : R.carrier × R.carrier) := Prod.ext (Prod.ext
      ((congrArg (- ·) (T.hν.xr j m.1)).trans (map_neg (B.xr j) _).symm) rfl)
    (Prod.ext rfl (map_zero (B.xr j)).symm)
  mem p q m hm := by
    rw [add_zero, add_zero]
    refine ⟨⟨neg_mem ?_, ?_⟩, hm.1, zero_mem _⟩
    · have h := T.hν.mem _ _ m.1 hm.1
      rwa [show p - 1 + 1 = p - 0 by ring, add_zero] at h
    · have h : m.2 ∈ R.piece (p - -1) (q - 0) := hm.2
      rwa [show p - -1 = p - 0 - -1 by ring, show q - 0 = q - -1 - 1 by ring] at h

theorem isBimodHom_homotopy : IsBimodHom T.changeCone T.changeCone 0 (-1) T.homotopy where
  xl j m := Prod.ext
    (Prod.ext (map_neg (B.xl j) _).symm (map_zero (R.xl j)).symm)
    (Prod.ext (map_zero (R.xl j)).symm (map_zero (B.xl j)).symm)
  xr j m := Prod.ext
    (Prod.ext (map_neg (B.xr j) _).symm (map_zero (R.xr j)).symm)
    (Prod.ext (map_zero (R.xr j)).symm (map_zero (B.xr j)).symm)
  mem p q m hm := by
    refine ⟨⟨neg_mem ?_, zero_mem _⟩, zero_mem _, zero_mem _⟩
    have h : m.2.2 ∈ B.piece p q := hm.2.2
    rwa [show p = p + 0 - 0 by ring, show q = q + -1 - -1 by ring] at h

/-- The mapping cone of the identity of `B` is homotopy equivalent to `R(-1) → R(1)`. -/
def retract : HtpyData T.changeCone T.reduced where
  f := T.projection
  g := T.inclusion
  h := T.homotopy
  h' := 0
  hf := T.isBimodHom_projection
  hg := T.isBimodHom_inclusion
  hh := T.isBimodHom_homotopy
  hh' := ⟨fun j m => (map_zero _).symm, fun j m => (map_zero _).symm, fun p q m hm => zero_mem _⟩
  f_d (m : (B.carrier × R.carrier) × R.carrier × B.carrier) := by
    refine (congrArg T.projection (T.changeCone_d m)).trans
      (Eq.trans ?_ (T.reduced_d (T.projection m)).symm)
    change ((0 : R.carrier), -T.μ m.1.1 + T.μ (m.1.1 + T.ν m.2.1)) = (0, T.δ m.2.1)
    rw [map_add, T.hδ, neg_add_cancel_left]
  g_d (m : R.carrier × R.carrier) := by
    refine (congrArg T.inclusion (T.reduced_d m)).trans
      (Eq.trans ?_ (T.changeCone_d (T.inclusion m)).symm)
    change (((-T.ν 0, T.δ m.1), ((0 : R.carrier), (0 : B.carrier))) :
        (B.carrier × R.carrier) × R.carrier × B.carrier) =
      ((0, -T.μ (-T.ν m.1)), (0, -T.ν m.1 + T.ν m.1))
    rw [map_zero, neg_zero, map_neg, neg_neg, T.hδ, neg_add_cancel]
  gf (m : (B.carrier × R.carrier) × R.carrier × B.carrier) := by
    refine Eq.trans ?_ (congrArg₂ (· + ·) (T.changeCone_d (T.homotopy m))
      (congrArg T.homotopy (T.changeCone_d m))).symm
    change (((-T.ν m.2.1 - m.1.1, m.1.2 + T.μ m.2.2 - m.1.2), (m.2.1 - m.2.1, 0 - m.2.2)) :
        (B.carrier × R.carrier) × R.carrier × B.carrier) =
      ((0 + -(m.1.1 + T.ν m.2.1), -T.μ (-m.2.2) + 0), (0 + 0, -m.2.2 + T.ν 0 + 0))
    rw [map_zero, map_neg, neg_neg]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp <;> abel
  fg (m : R.carrier × R.carrier) := by
    refine Eq.trans ?_ ((congrArg (· + _) (map_zero T.reduced.d)).trans (add_zero _)).symm
    change ((m.1, m.2 + T.μ 0) : R.carrier × R.carrier) - m = 0
    rw [map_zero, add_zero, sub_self]

end TwoTermMaps

end Published3.Soergel
