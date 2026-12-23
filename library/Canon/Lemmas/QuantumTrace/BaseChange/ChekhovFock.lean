/-
Change of coefficients of the Chekhov–Fock algebras and of the maps induced by gluings.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.Torus
import Canon.Lemmas.QuantumTrace.GluingHom
import Canon.Lemmas.Skein.ChekhovFock
import Canon.QuantumTrace.Trace

/-!
# The change of coefficients of the Chekhov–Fock algebras

A homomorphism of commutative rings `f : R → R'` which sends the unit `w` to the unit `w'`
induces a ring homomorphism from the Chekhov–Fock algebra over `R` at `w` to the one over `R'` at
`w'`, for the same triangles: it applies `f` to the coefficients of the Weyl ordered monomials.
It preserves the balanced subalgebras, commutes with the maps induced by gluings of triangulated
surfaces, and carries the values of the Elementary Cases of the quantum trace at `w` to those at
`w'`.

## Main definitions and statements

* `Skein.ChekhovFock.baseChange f hw side`, `Skein.ChekhovFock.balancedBaseChange f hw side`:
  the ring homomorphisms of the Chekhov–Fock algebras and of their balanced subalgebras.
* `Surface.IdealTriangulation.Gluing.tensorBaseChange_chekhovFockHom`,
  `Surface.IdealTriangulation.SelfGluing.balancedBaseChange_balancedHom`: compatibility with the
  maps induced by gluings.
* `Skein.IsQuantumTrace.map_returnValue`, `Skein.IsQuantumTrace.baseChange_cornerValue`: the
  values of the Elementary Cases.
-/

open scoped TensorProduct

noncomputable section

namespace Skein.ChekhovFock

variable {F E : Type*} [Fintype F] {R R' : Type*} [CommRing R] [CommRing R'] {w : Rˣ}
  {w' : R'ˣ}

/-- The **change of coefficients** of the Chekhov–Fock algebra along a ring homomorphism
`f : R → R'` with `f w = w'`: the ring homomorphism from the Chekhov–Fock algebra over `R` at `w`
to the one over `R'` at `w'` which applies `f` to the coefficients of the Weyl ordered
monomials. -/
def baseChange (f : R →+* R') (hw : f (w : R) = (w' : R')) (side : F → Fin 3 → E) :
    ChekhovFock R w side →+* ChekhovFock R' w' side :=
  QuantumTorus.baseChange f hw

/-- The change of coefficients sends a Weyl ordered monomial to the Weyl ordered monomial with
the same exponent. -/
theorem baseChange_monomial (f : R →+* R') (hw : f (w : R) = (w' : R'))
    (side : F → Fin 3 → E) (k : E → ℤ) :
    baseChange f hw side (monomial w side k) = monomial w' side k := by
  rw [monomial_eq_e, monomial_eq_e]
  exact QuantumTorus.baseChange_e f hw k

/-- The change of coefficients is semilinear: a scalar goes to its image. -/
theorem baseChange_smul (f : R →+* R') (hw : f (w : R) = (w' : R')) (side : F → Fin 3 → E)
    (r : R) (x : ChekhovFock R w side) :
    baseChange f hw side (r • x) = f r • baseChange f hw side x :=
  QuantumTorus.baseChange_smul f hw r x

/-- The change of coefficients sends a scalar of the Chekhov–Fock algebra to its image. -/
theorem baseChange_algebraMap (f : R →+* R') (hw : f (w : R) = (w' : R'))
    (side : F → Fin 3 → E) (r : R) :
    baseChange f hw side (algebraMap R (ChekhovFock R w side) r) =
      algebraMap R' (ChekhovFock R' w' side) (f r) :=
  QuantumTorus.baseChange_algebraMap f hw r

/-- The change of coefficients carries the balanced subalgebra into the balanced subalgebra. -/
theorem baseChange_mem_balanced (f : R →+* R') (hw : f (w : R) = (w' : R'))
    (side : F → Fin 3 → E) {x : ChekhovFock R w side} (hx : x ∈ balanced w side) :
    baseChange f hw side x ∈ balanced w' side :=
  QuantumTorus.baseChange_mem_latticeSubalgebra f hw hx

/-- The change of coefficients of the balanced Chekhov–Fock algebra along a ring homomorphism
`f : R → R'` with `f w = w'`: the restriction of `Skein.ChekhovFock.baseChange` to the balanced
subalgebras. -/
def balancedBaseChange (f : R →+* R') (hw : f (w : R) = (w' : R')) (side : F → Fin 3 → E) :
    ↥(balanced w side) →+* ↥(balanced w' side) where
  toFun x := ⟨baseChange f hw side x, baseChange_mem_balanced f hw side x.2⟩
  map_one' := Subtype.ext (map_one (baseChange f hw side))
  map_mul' x y := Subtype.ext
    (map_mul (baseChange f hw side) (x : ChekhovFock R w side) (y : ChekhovFock R w side))
  map_zero' := Subtype.ext (map_zero (baseChange f hw side))
  map_add' x y := Subtype.ext
    (map_add (baseChange f hw side) (x : ChekhovFock R w side) (y : ChekhovFock R w side))

/-- The change of coefficients of the balanced algebra is the restriction of that of the
Chekhov–Fock algebra. -/
theorem coe_balancedBaseChange (f : R →+* R') (hw : f (w : R) = (w' : R'))
    (side : F → Fin 3 → E) (x : ↥(balanced w side)) :
    (balancedBaseChange f hw side x : ChekhovFock R' w' side) =
      baseChange f hw side (x : ChekhovFock R w side) := rfl

/-- The change of coefficients of the balanced algebra is semilinear. -/
theorem balancedBaseChange_smul (f : R →+* R') (hw : f (w : R) = (w' : R'))
    (side : F → Fin 3 → E) (r : R) (x : ↥(balanced w side)) :
    balancedBaseChange f hw side (r • x) = f r • balancedBaseChange f hw side x :=
  Subtype.ext (baseChange_smul f hw side r x)

end Skein.ChekhovFock

namespace Surface.IdealTriangulation

open Skein

universe u v t

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type t}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E} {R R' : Type*} [CommRing R] [CommRing R'] {w : Rˣ} {w' : R'ˣ}

/-- The change of coefficients commutes with the embedding of Chekhov–Fock algebras induced by
a gluing of two triangulated surfaces. -/
theorem Gluing.tensorBaseChange_chekhovFockHom (G : Gluing T₁ T₂ T) (f : R →+* R')
    (hw : f (w : R) = (w' : R')) (x : ChekhovFock R w T.side) :
    QuantumTorus.tensorBaseChange f w w' (edgeForm T₁.side) (edgeForm T₂.side)
        (G.chekhovFockHom w x) =
      G.chekhovFockHom w' (ChekhovFock.baseChange f hw T.side x) :=
  QuantumTorus.tensorBaseChange_mapTensor f hw _ _ _ x

/-- The change of coefficients commutes with the embedding of Chekhov–Fock algebras induced by
a self-gluing of a triangulated surface. -/
theorem SelfGluing.baseChange_chekhovFockHom (G : SelfGluing T₁ T) (f : R →+* R')
    (hw : f (w : R) = (w' : R')) (x : ChekhovFock R w T.side) :
    ChekhovFock.baseChange f hw T₁.side (G.chekhovFockHom w x) =
      G.chekhovFockHom w' (ChekhovFock.baseChange f hw T.side x) :=
  QuantumTorus.baseChange_map f hw _ _ x

/-- The change of coefficients commutes with the map of balanced Chekhov–Fock algebras induced
by a self-gluing of a triangulated surface. -/
theorem SelfGluing.balancedBaseChange_balancedHom (G : SelfGluing T₁ T) (f : R →+* R')
    (hw : f (w : R) = (w' : R')) (x : ↥(ChekhovFock.balanced w T.side)) :
    ChekhovFock.balancedBaseChange f hw T₁.side (G.balancedHom w x) =
      G.balancedHom w' (ChekhovFock.balancedBaseChange f hw T.side x) := by
  refine Subtype.ext ?_
  rw [ChekhovFock.coe_balancedBaseChange, G.coe_balancedHom, G.coe_balancedHom,
    ChekhovFock.coe_balancedBaseChange]
  exact G.baseChange_chekhovFockHom f hw _

end Surface.IdealTriangulation

namespace Skein.IsQuantumTrace

variable {F E : Type*} [Fintype F] {R R' : Type*} [CommRing R] [CommRing R'] {w : Rˣ}
  {w' : R'ˣ}

/-- A ring homomorphism `f` with `f w = w'` sends the scalar of the Elementary Cases at `w` to
the scalar at `w'`. -/
theorem map_returnValue (f : R →+* R') (hw : f (w : R) = (w' : R')) (ε₁ ε₂ : ℤˣ) :
    f (returnValue w ε₁ ε₂) = returnValue w' ε₁ ε₂ := by
  have h1 : f ((w⁻¹ : Rˣ) : R) = ((w'⁻¹ : R'ˣ) : R') := by
    have h := QuantumTorus.map_units_zpow f hw (-1)
    rwa [zpow_neg_one, zpow_neg_one] at h
  have h5 : f ((w⁻¹ ^ 5 : Rˣ) : R) = ((w'⁻¹ ^ 5 : R'ˣ) : R') := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, h1]
  unfold returnValue
  split_ifs
  · exact map_zero f
  · rw [map_neg, h5]
  · exact h1

/-- The change of coefficients sends the element of the Elementary Cases for a corner arc at `w`
to the element at `w'`. -/
theorem baseChange_cornerValue (f : R →+* R') (hw : f (w : R) = (w' : R'))
    (side : F → Fin 3 → E) (f₀ : F) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ChekhovFock.baseChange f hw side (cornerValue w side f₀ k ε₁ ε₂) =
      cornerValue w' side f₀ k ε₁ ε₂ := by
  unfold cornerValue
  split_ifs
  · exact map_zero _
  · exact ChekhovFock.baseChange_monomial f hw side _

end Skein.IsQuantumTrace
