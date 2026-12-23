import Canon.FurtherTheory.OblomkovRozansky.ClosureSlice
import Canon.FurtherTheory.OblomkovRozansky.DiagonalPullback
import Canon.FurtherTheory.OblomkovRozansky.Shift

/-!
# Restriction of factorizations to the closure

A factorization of the potential of `𝒳_2` is restricted to the locus where `g₁⁻¹ X g₁` is upper
triangular and `g₁⁻¹ g₂` lies in `B`, with the twist and the parity of the degree zero generator of
the unit, as the product with the unit of the negated potential gives.  There the potential
vanishes, and the forms of the two copies of the unipotent radical merge along the diagonal.

## Main definitions

* `OblomkovRozansky.restrictToClosureObj X`: the restricted factorization of zero.
* `OblomkovRozansky.restrictToClosure n`: the restriction on the homotopy categories.
-/

noncomputable section

open CategoryTheory FurtherTheory MatrixFactorization
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n : ℕ}

theorem comp_closureHom_mem {a : EquivGroup (GL (Fin n) ℂ) n 2 → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 2) :
    (fun h => a (closureHom n h)) ∈ equivGroupRing unitFunctions n 1 :=
  (closureSlice n).comp_groupHom_mem ha

variable (X Y Z : MixedFactorization (configurationSpace n 2) (potential n))

/-! ### Cochains fixed by `G` -/

variable {X Y} in
theorem formRep_act {p : ℤ} {f : (configurationSpace n 2).Field X.carrier Y.carrier}
    (hf : (configurationSpace n 2).IsHomogeneous X.rep X.sign Y.rep Y.sign p f)
    {M : Finset (Root n 2) → (configurationSpace n 2).Point → X.carrier}
    (hfix : ∀ g, (configurationSpace n 2).formRep X.rep (g, 1, 1) M = M) (g : GL (Fin n) ℂ) :
    (configurationSpace n 2).formRep Y.rep (g, 1, 1)
        ((configurationSpace n 2).act X.sign Y.sign f M) =
      (configurationSpace n 2).act X.sign Y.sign f M := by
  have e := BorelSpace.act_formRep (g, 1, 1) X.sign_sign hf M
  rw [hfix g] at e
  simpa using e.symm

variable {X} in
theorem formRep_total {M : Finset (Root n 2) → (configurationSpace n 2).Point → X.carrier}
    (hM : M ∈ (configurationSpace n 2).cochains X.carrier)
    (hfix : ∀ g, (configurationSpace n 2).formRep X.rep (g, 1, 1) M = M) (g : GL (Fin n) ℂ) :
    (configurationSpace n 2).formRep X.rep (g, 1, 1) (X.total M) = X.total M := by
  have e₁ := BorelSpace.ceOn_formRep (g, 1, 1) X.rational Finset.univ hM
  rw [hfix g] at e₁
  rw [EquivariantFactorization.total, BorelSpace.totalOp, BorelSpace.formRep_add,
    formRep_act X.homogeneous hfix g, BorelSpace.ce]
  congr 1
  simpa using e₁.symm

/-! ### The restricted and twisted data -/

/-- A field of operators on `𝒳_2`, merged along the diagonal and restricted to the closure. -/
abbrev restrictField {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (f : (configurationSpace n 2).Field W V) : (restrictedSpace n).Field W V :=
  BorelSpace.mergeField (closureRestriction n) f

/-- The representation of a factorization, restricted to the diagonal and twisted. -/
def closureRep : Representation ℂ (EquivGroup Unit n 1) X.carrier where
  toFun h := (closureCharacter n h : ℂ) • X.rep (closureHom n h)
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

theorem closureRep_apply (h : EquivGroup Unit n 1) (w : X.carrier) :
    closureRep X h w = (closureCharacter n h : ℂ) • X.rep (closureHom n h) w :=
  rfl

/-- The parity of a factorization, shifted by that of the degree zero generator of the unit. -/
def closureSign : X.carrier →ₗ[ℂ] X.carrier :=
  (-1 : ℂ) ^ lowerCount n • X.sign

theorem conjParity_closureSign :
    conjParity (closureSign X) (closureSign Y) = conjParity X.sign Y.sign :=
  conjParity_pow_smul (lowerCount n)

theorem isRationalRep_closureRep : IsRationalRep unitFunctions (closureRep X) := fun w =>
  smul_mem_regularMaps closureCharacter_mem
    (comp_mem_regularMaps (closureHom n) (fun _ => comp_closureHom_mem) (X.rational w))

theorem closureRep_rootSubgroup (a : Root n 1) (t : ℂ) (w : X.carrier) :
    closureRep X (rootSubgroup a t) w = X.rep (closureHom n (rootSubgroup a t)) w := by
  simp [closureRep_apply, closureCharacter_rootSubgroup]

variable (n) in
/-- The restriction to the closure, as a functor: the pullback along `((X, Y, v), Y') ↦
(X, 1, Y', 1, Y)`, twisted by the line of the degree zero generator of the unit. -/
def restrictToClosureFunctor :
    MixedFactorization (configurationSpace n 2) (potential n) ⥤
      MixedFactorization (restrictedSpace n) fun _ => 0 :=
  (closureSlice n).pullback potential_closurePoint ⋙
    characterTwist (closureCharacter n) closureCharacter_mem ⋙ shiftParity (lowerCount n)

/-- The product of a factorization of the potential `W` of `𝒳_2` with the identity factorization of
`-W`, seen on the zeros of the equations of the latter: the pullback along
`((X, Y, v), Y') ↦ (X, 1, Y', 1, Y)`, over the diagonal of `B × T_sc`, with the character
`∏_{i<j} b_jj b_ii⁻¹ · λ^(-2L) μ^(-L)` and the parity `(-1)^L` of the bottom generator of the unit,
`L = n (n - 1) / 2`.  It is a factorization of zero, as `W` pulls back to
`Tr (X (Y' - Y))`, the trace of the product of an upper and a strictly upper triangular matrix.

See more: oblomkov-rozansky-knot-homology-sheaves p.9; the product with `C'_∥`
See more: oblomkov-rozansky-knot-homology-sheaves p.18; the diagonal of the unreduced space
See more: oblomkov-rozansky-knot-homology-sheaves p.17; the closure map with the vector
Convention: p.9's `C ⊗ C'_∥`, `B` diagonal, not all of `j_e^*`: equivalently restricted to the zeros `(X,1,Y',1,Y)` of its equations, twisted by its bottom's character, parity; on all triples `(X,Y,v)`; in homology `C` on `g₁=g₂`, `Y₁=Y₂`. `Y'` (`π_y*`), invariants, stability follow in `invariantsFunctor`. -/
def restrictToClosureObj : MixedFactorization (restrictedSpace n) fun _ => 0 :=
  (restrictToClosureFunctor n).obj X

/-- The data of the restriction. -/
theorem restrictToClosureObj_eq : restrictToClosureObj X =
    { carrier := X.carrier
      rep := closureRep X
      rational := isRationalRep_closureRep X
      sign := closureSign X
      sign_sign := (restrictToClosureObj X).sign_sign
      sign_rep := (restrictToClosureObj X).sign_rep
      diff := restrictField X.diff
      homogeneous := (restrictToClosureObj X).homogeneous
      filtered := (restrictToClosureObj X).filtered
      total_total := (restrictToClosureObj X).total_total } :=
  rfl

variable {X Y}

/-- The restriction of a map of factorizations. -/
def restrictToClosureMap (f : X ⟶ Y) : restrictToClosureObj X ⟶ restrictToClosureObj Y :=
  (restrictToClosureFunctor n).map f

theorem homotopic_restrictToClosureMap {f g : X ⟶ Y} (h : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic (restrictToClosureMap f) (restrictToClosureMap g) :=
  homotopic_shiftParity _ (EquivariantFactorization.homotopic_twistHom
    (twistCharacter (closureCharacter n) closureCharacter_mem)
      ((closureSlice n).homotopic_pullback potential_closurePoint h))

variable (n)

/-- The product with the identity factorization of the negated potential, as a functor on the
homotopy category of factorizations of the potential of `𝒳_2`: an object goes to
`restrictToClosureObj`, a morphism to its pullback along the same map.  Followed by
`invariantsFunctor`, which forgets `Y'`, it is the closure `j_e^*`.

See more: oblomkov-rozansky-knot-homology-sheaves p.9; the product with `C'_∥`
See more: oblomkov-rozansky-knot-homology-sheaves p.18; the diagonal of the unreduced space
See more: oblomkov-rozansky-knot-homology-sheaves p.17; the closure map with the vector
Convention: p.9's `C ⊗ C'_∥`, `B` diagonal, not all of `j_e^*`: equivalently restricted to the zeros `(X,1,Y',1,Y)` of its equations, twisted by its bottom's character, parity; on all triples `(X,Y,v)`; in homology `C` on `g₁=g₂`, `Y₁=Y₂`. `Y'` (`π_y*`), invariants, stability follow in `invariantsFunctor`. -/
def restrictToClosure :
    LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) ⥤
      LargeHomotopyCategory (restrictedSpace n) (fun _ => 0) (split := false) :=
  CategoryTheory.Quotient.lift _ (restrictToClosureFunctor n ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_restrictToClosureMap h)

end OblomkovRozansky
