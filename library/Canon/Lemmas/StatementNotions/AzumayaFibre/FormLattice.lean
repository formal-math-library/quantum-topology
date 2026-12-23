/-
Lattices over the functions regular at a root of unity that reduce to pull-backs.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul

/-!
# Lattices that reduce to a pull-back along the quantum Frobenius

Let `S` be the ring of the rational functions of `v` that are regular at `q`.  An object over `S` on
which the De Concini–Kac form acts may reduce at `v = q` to the pull-back of a classical
representation `L`.  An element `u` of the form acts on the pull-back by its counit, so `u - ε u`
acts on the lattice by `v - q` times a map; where this map induces a map of `L`, that map is the
first order part of `u`.

## Main definitions

* `StatementNotions.AzumayaFibre.IsReduction X F p`: `p` is a reduction of the object `X` to `F`.
* `StatementNotions.AzumayaFibre.FormLattice hq L`: a lattice that reduces to the pull-back of `L`.
* `StatementNotions.AzumayaFibre.FormLattice.IsFirstOrder`: the first order part of an element of the
  form.
-/

open QuantumGroup
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A semilinear map from an object over a ring `S` onto one over `ℂ` that commutes with Lusztig's
form and keeps the degrees. -/
structure IsReduction {S : Type} [CommRing S] {e : S →+* ℂ} {v : Sˣ} (X : LusztigRep G S v)
    (F : LusztigRep G ℂ q) (p : X.V →ₛₗ[e] F.V) : Prop where
  surjective : Function.Surjective p
  map_rho (u : Uq.lusztigForm ℤ ℚ G.latticeDatum) (x : X.V) :
    p (X.ρ (RestrictedUq.ofLusztigForm G.latticeDatum S v u) x) =
      F.ρ (RestrictedUq.ofLusztigForm G.latticeDatum ℂ q u) (p x)
  map_mem (y : Λ) (x : X.V) (hx : x ∈ X.weight y) : p x ∈ F.weight y

/-- A lattice over the functions regular at `q`, with an action of the De Concini–Kac form, that
reduces to the pull-back of a classical representation. -/
structure FormLattice (hq : G.IsFrobeniusOrder q) (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] where
  /-- The lattice. -/
  X : LusztigRep G (regularAt ℂ (q : ℂ)) (Uq.regularAtParameter q)
  free : Module.Free (regularAt ℂ (q : ℂ)) X.V
  finite : Module.Finite (regularAt ℂ (q : ℂ)) X.V
  /-- The action of the form. -/
  act : Uq.dckLocalForm ℂ G.cartan q →+* Module.End (regularAt ℂ (q : ℂ)) X.V
  act_smul (s u) : act (Uq.localSMul s u) = s • act u
  act_E (i) : act (Uq.localE G.cartan q i) = X.ρ (RestrictedUq.E G.latticeDatum _ _ i 1)
  act_F (i) : act (Uq.localF G.cartan q i) = X.ρ (RestrictedUq.F G.latticeDatum _ _ i 1)
  act_K (μ) : act (Uq.localK G.cartan q μ) =
    X.ρ (RestrictedUq.K G.latticeDatum _ _ (Uq.rootSum G.latticeDatum μ))
  /-- The reduction. -/
  red : X.V →ₛₗ[(evalAt ℂ (q : ℂ) : regularAt ℂ (q : ℂ) →+* ℂ)] L.V
  isReduction : IsReduction X (pullFree hq L).obj red

/-- The counit of the De Concini–Kac form over the functions regular at `q`. -/
def formCounit (u : Uq.dckLocalForm ℂ G.cartan q) : regularAt ℂ (q : ℂ) :=
  ⟨_, Uq.counit_mem_regularAt u.2⟩

/-- The function `v - q`. -/
def parameterSub (q : ℂˣ) : regularAt ℂ (q : ℂ) :=
  ⟨_, Uq.paramSub_mem_regularAt⟩

/-- The element `u - ε u` of the form acts by `v - q` times a map that induces `t` on `L`. -/
def FormLattice.IsFirstOrder {hq : G.IsFrobeniusOrder q} {L : ClassicalRep G ℂ}
    [Module.Finite ℂ L.V] (T : FormLattice hq L) (u : Uq.dckLocalForm ℂ G.cartan q)
    (t : Module.End ℂ L.V) : Prop :=
  ∀ x : T.X.V, ∃ y : T.X.V,
    T.act u x - formCounit u • x = parameterSub q • y ∧ T.red y = t (T.red x)

end StatementNotions.AzumayaFibre

end
