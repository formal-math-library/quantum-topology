import Canon.AlgebraicTopology.Spectrum.Equivariant.RegularLevel
import Canon.Lemmas.AlgebraicTopology.Spectrum.OrthogonalHom

/-!
# The geometric fixed points of the trivial group

For a group with one element the regular representation is the line with trivial action, and the
geometric fixed points of an orthogonal spectrum are the spectrum itself.

## Main definitions

* `OrthogonalSpectrum.fixedPointFunctorIso`: `Φ^1` is the functor to the underlying spectrum.
-/

universe u v

open CategoryTheory Matrix

noncomputable section

namespace OrthogonalSpectrum

section Levels

variable (X : OrthogonalSpectrum.{u})

/-- A level of an orthogonal spectrum, under another name of its index. -/
def levelCast {a b : ℕ} (h : a = b) (x : X.X a) : X.X b :=
  h ▸ x

/-- Renaming the index back and forth changes nothing. -/
theorem levelCast_symm {a b : ℕ} (h : a = b) (x : X.X b) :
    levelCast X h (levelCast X h.symm x) = x := by
  subst h
  rfl

/-- Renaming the index is continuous. -/
theorem continuous_levelCast {a b : ℕ} (h : a = b) : Continuous (levelCast X h) := by
  subst h
  exact continuous_id

/-- Renaming the index fixes the base point. -/
theorem levelCast_base {a b : ℕ} (h : a = b) : levelCast X h (X.base a) = X.base b := by
  subst h
  rfl

/-- Renaming the index respects the actions of matrices with the same entries. -/
theorem levelCast_act {a b : ℕ} (h : a = b) (A : orthogonalGroup (Fin a) ℝ)
    (B : orthogonalGroup (Fin b) ℝ) (hAB : ∀ i j, A.1 i j = B.1 (Fin.cast h i) (Fin.cast h j))
    (x : X.X a) : levelCast X h (X.act a A x) = X.act b B (levelCast X h x) := by
  subst h
  obtain rfl : A = B := Subtype.ext (Matrix.ext hAB)
  rfl

/-- Renaming the indices respects the structure maps at vectors with the same coordinates. -/
theorem levelCast_σ {n m k n' m' k' : ℕ} (hn : n = n') (hm : m = m') (hk : k = k')
    (h : n + m = k) (h' : n' + m' = k') (x : X.X n) (v : Fin m → ℝ) (w : Fin m' → ℝ)
    (hv : ∀ i, v i = w (Fin.cast hm i)) :
    levelCast X hk (X.σ n m k h x (v : OnePoint (Fin m → ℝ))) =
      X.σ n' m' k' h' (levelCast X hn x) (w : OnePoint (Fin m' → ℝ)) := by
  subst hn hm hk
  obtain rfl : v = w := funext hv
  rfl

/-- Renaming the index commutes with the maps of levels of a morphism. -/
theorem levelCast_map {Y : OrthogonalSpectrum.{u}} (φ : X ⟶ Y) {a b : ℕ} (h : a = b)
    (x : X.X a) : levelCast Y h (φ.f a x) = φ.f b (levelCast X h x) := by
  subst h
  rfl

end Levels

open RegularRep

variable (G : Type v) [Group G] [Finite G] [Subsingleton G]

omit [Finite G] in
/-- A group with one element has cardinality one. -/
theorem mul_natCard_eq_self (n : ℕ) : n * Nat.card G = n := by
  rw [Nat.card_unique, mul_one]

omit [Finite G] in
/-- The regular representation of the trivial group adds no coordinates. -/
theorem tensorOne_eq_cast (n : ℕ) (A : orthogonalGroup (Fin n) ℝ) (i j : Fin (n * Nat.card G)) :
    (tensorOne G n A).1 i j =
      A.1 (Fin.cast (mul_natCard_eq_self G n) i) (Fin.cast (mul_natCard_eq_self G n) j) := by
  have hG : Nat.card G = 1 := Nat.card_unique
  have hdiv (i : Fin (n * Nat.card G)) : i.divNat = Fin.cast (mul_natCard_eq_self G n) i :=
    Fin.ext (by simp)
  have hmod : i.modNat = j.modNat := Fin.ext (by
    have := i.modNat.2
    have := j.modNat.2
    omega)
  rw [tensorOne_apply, hdiv, hdiv, hmod, Matrix.one_apply_eq, mul_one]

/-- The diagonal of the regular representation of the trivial group is the identity. -/
theorem regularDiagonal_eq_cast (m : ℕ) (v : Fin m → ℝ) (i : Fin (m * Nat.card G)) :
    regularDiagonal G m v i = v (Fin.cast (mul_natCard_eq_self G m) i) := by
  have hs : √(Nat.card G : ℝ) = 1 := by rw [Nat.card_unique, Nat.cast_one, Real.sqrt_one]
  have hdiv : i.divNat = Fin.cast (mul_natCard_eq_self G m) i := Fin.ext (by simp)
  rw [regularDiagonal_apply, hdiv, hs, inv_one, one_mul]

variable {G}

/-- Every point is fixed by the trivial group. -/
theorem regularMatrix_act_eq (X : GSpectrum.{u} G) (n : ℕ) (x : X.V.X (n * Nat.card G)) (g : G) :
    X.V.act _ (regularMatrix G n g) ((X.ρ g).f _ x) = x := by
  obtain rfl : g = 1 := Subsingleton.elim _ _
  have hone : regularMatrix G n 1 = 1 := Subtype.ext (Matrix.ext fun i j => by
    simp [regularMatrix, regularPerm, Equiv.Perm.one_def, Matrix.one_apply])
  rw [hone, X.V.act_one, map_one]
  rfl

/-- The map from the geometric fixed points of the trivial group to the underlying spectrum. -/
def fixedPointHom (X : GSpectrum.{u} G) : fixedPointSpectrum G X ⟶ X.V where
  f n y := levelCast X.V (mul_natCard_eq_self G n) y.1
  continuous_f n := (continuous_levelCast X.V _).comp continuous_subtype_val
  f_base n := levelCast_base X.V _
  f_act n A y := levelCast_act X.V _ _ _ (tensorOne_eq_cast G n A) y.1
  f_σ n m k h y v := by
    rcases v with _ | v
    · exact ((congrArg _ (X.V.σ_infty _ _ _ _ _)).trans (levelCast_base X.V _)).trans
        (X.V.σ_infty _ _ _ _ _).symm
    · exact levelCast_σ X.V _ _ _ _ h y.1 _ v (regularDiagonal_eq_cast G m v)

/-- A point of the underlying spectrum as a fixed point of the trivial group. -/
def toFixedPoint (X : GSpectrum.{u} G) (n : ℕ) (x : X.V.X n) : levelSpace G X n :=
  ⟨levelCast X.V (mul_natCard_eq_self G n).symm x, regularMatrix_act_eq X n _⟩

/-- The two maps are inverse to each other, on the underlying spectrum. -/
theorem fixedPointHom_toFixedPoint (X : GSpectrum.{u} G) (n : ℕ) (x : X.V.X n) :
    (fixedPointHom X).f n (toFixedPoint X n x) = x :=
  levelCast_symm X.V _ x

/-- The two maps are inverse to each other, on the fixed points. -/
theorem toFixedPoint_fixedPointHom (X : GSpectrum.{u} G) (n : ℕ) (y : levelSpace G X n) :
    toFixedPoint X n ((fixedPointHom X).f n y) = y :=
  Subtype.ext (levelCast_symm X.V (mul_natCard_eq_self G n).symm y.1)

/-- **The geometric fixed points of the trivial group** are the underlying spectrum. -/
def fixedPointFunctorIso : fixedPointFunctor.{u} G ≅ Action.forget OrthogonalSpectrum.{u} G :=
  have hinj (X : GSpectrum.{u} G) (n : ℕ) : Function.Injective ((fixedPointHom X).f n) :=
    Function.LeftInverse.injective (g := toFixedPoint X n) (toFixedPoint_fixedPointHom X n)
  NatIso.ofComponents (fun X =>
    { hom := fixedPointHom X
      inv :=
        { f := toFixedPoint X
          continuous_f := fun _ => (continuous_levelCast X.V _).subtype_mk _
          f_base := fun n => hinj X n ((fixedPointHom_toFixedPoint X n _).trans
            ((fixedPointHom X).f_base n).symm)
          f_act := fun n A x => hinj X n ((fixedPointHom_toFixedPoint X n _).trans
            ((congrArg (X.V.act n A) (fixedPointHom_toFixedPoint X n x).symm).trans
              ((fixedPointHom X).f_act n A _).symm))
          f_σ := fun n m k h x v => hinj X k ((fixedPointHom_toFixedPoint X k _).trans
            ((congrArg (X.V.σ n m k h · v) (fixedPointHom_toFixedPoint X n x).symm).trans
              ((fixedPointHom X).f_σ n m k h _ v).symm)) }
      hom_inv_id := hom_ext (funext fun n => funext (toFixedPoint_fixedPointHom X n))
      inv_hom_id := hom_ext (funext fun n => funext (fixedPointHom_toFixedPoint X n)) })
    fun {X _} φ => hom_ext (funext fun n => funext fun y =>
      levelCast_map X.V φ.hom (mul_natCard_eq_self G n) (Subtype.val y))

end OrthogonalSpectrum
