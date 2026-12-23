import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Descent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Integral
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Star
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.Embedding
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.Coideal

/-!
# The symmetry `T_i` carried to `f`

`f` maps into the quantum group by bar followed by `θ_j ↦ E_j`, and `T_i` becomes a relation
between elements of `f`, compatible with sums and scalar multiples.

## Main definitions

* `Canon.NegativeHalf.barEmbedding`: bar followed by `θ_j ↦ E_j`.
* `Canon.NegativeHalf.IsBraidImage`: `y` is the image of `x` under `T_i`.
-/

noncomputable section

namespace Canon.NegativeHalf

open QuantumGroup

variable {I : Type*} {D : CartanDatum I}

/-- `q` is no root of unity. -/
lemma qVar_pow_ne_one (n : ℕ) (hn : 0 < n) : qVar ^ n ≠ 1 := fun h => by
  have h' : (n : ℤ) = 0 := qVar_zpow_injective
    (show qVar ^ (n : ℤ) = qVar ^ (0 : ℤ) by rw [zpow_natCast, h, zpow_zero])
  omega

variable (D) in
/-- Bar followed by `θ_j ↦ E_j`. -/
def barEmbedding : NegativeHalf D →+* QuantumGroup D.rootLattice qVar :=
  (lift QuantumGroup.E fun _ _ h => QuantumGroup.quantumSerre_E h).toRingHom.comp bar

/-- The defining formula of `barEmbedding`. -/
lemma barEmbedding_apply (x : NegativeHalf D) : barEmbedding D x =
    lift QuantumGroup.E (fun _ _ h => QuantumGroup.quantumSerre_E h) (bar x) := rfl

@[simp] lemma barEmbedding_theta (i : I) : barEmbedding D (theta i) = E i := by
  simp [barEmbedding]

/-- `barEmbedding` is semilinear along `q ↦ q⁻¹`. -/
lemma barEmbedding_smul (c : RatFunc ℚ) (x : NegativeHalf D) :
    barEmbedding D (c • x) = barQ c • barEmbedding D x := by
  simp [barEmbedding, bar_smul]

/-- `barEmbedding` on scalars. -/
lemma barEmbedding_algebraMap (c : RatFunc ℚ) :
    barEmbedding D (algebraMap _ _ c) = algebraMap _ _ (barQ c) := by
  simp [barEmbedding]

/-- `barEmbedding` is injective. -/
lemma barEmbedding_injective : Function.Injective (barEmbedding D) := by
  have e : (lift (D := D) (A := QuantumGroup D.rootLattice qVar) QuantumGroup.E fun _ _ h =>
      QuantumGroup.quantumSerre_E h) =
      (flipHom D.rootLattice qVar).comp (toQuantumGroup D.rootLattice) :=
    algHom_ext fun i => by simp
  intro x y h
  rw [barEmbedding_apply, barEmbedding_apply, e] at h
  have := toQuantumGroup_injective D.rootLattice
    (Function.LeftInverse.injective (g := flipHom D.rootLattice qVar) flipHom_flipHom h)
  simpa using congrArg bar this

variable (D) in
/-- `y` is the image of `x` under `T_i`, both read in the quantum group by `barEmbedding`. -/
def IsBraidImage (i : I) (x y : NegativeHalf D) : Prop :=
  braidEquiv D qVar_pow_ne_one i (barEmbedding D x) = barEmbedding D y

namespace IsBraidImage

variable {i : I} {x x' y y' : NegativeHalf D}

/-- The image under `T_i` is unique. -/
lemma unique (h : IsBraidImage D i x y) (h' : IsBraidImage D i x y') : y = y' :=
  barEmbedding_injective (h.symm.trans h')

/-- `T_i` sends `0` to `0`. -/
lemma zero : IsBraidImage D i 0 0 := by simp [IsBraidImage]

/-- The relation respects sums. -/
lemma add (h : IsBraidImage D i x y) (h' : IsBraidImage D i x' y') :
    IsBraidImage D i (x + x') (y + y') := by
  simp only [IsBraidImage, map_add] at h h' ⊢
  rw [h, h']

/-- The relation respects differences. -/
lemma sub (h : IsBraidImage D i x y) (h' : IsBraidImage D i x' y') :
    IsBraidImage D i (x - x') (y - y') := by
  simp only [IsBraidImage, map_sub] at h h' ⊢
  rw [h, h']

/-- The relation respects scalar multiples. -/
lemma smul (c : RatFunc ℚ) (h : IsBraidImage D i x y) : IsBraidImage D i (c • x) (c • y) := by
  simp only [IsBraidImage, barEmbedding_smul, map_smul] at h ⊢
  rw [h]

end IsBraidImage

/-- `θ_j ↦ E_j` factors through the triangular model of the upper half. -/
lemma lift_E_eq_posHom (x : NegativeHalf D) :
    lift (D := D) QuantumGroup.E (fun _ _ h => QuantumGroup.quantumSerre_E h) x =
      (posHom D qVar (lift (RootDatum.TriangularModel.theta D qVar)
        (fun _ _ h => RootDatum.TriangularModel.quantumSerre_theta _ h) x) :
        QuantumGroup D.rootLattice qVar) :=
  AlgHom.congr_fun (φ₂ := (posHom D qVar).comp
    (lift (RootDatum.TriangularModel.theta D qVar)
      fun _ _ h => RootDatum.TriangularModel.quantumSerre_theta _ h))
    (algHom_ext fun l => by simp) x

end Canon.NegativeHalf

end
