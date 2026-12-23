/-
Extending homomorphisms along an injection whose cokernel has no extensions by the target.
-/
import Canon.Lemmas.Tilting.ExtensionSplitting
import Canon.Lemmas.Tilting.TypeOneSum

/-!
# Extending a homomorphism along an injection

Let `U` be the restricted quantum group of a Cartan datum at a unit `ζ` of a field `k`, and let
`f : W → Q` be an injective homomorphism of `U`-modules into a finite-dimensional module of
type 1.  If every extension of the cokernel of `f` by a finite-dimensional module `S` of type 1
splits, then every homomorphism `W → S` is the restriction of a homomorphism `Q → S`
(`Tilting.exists_comp_eq_of_extensionsSplit`): the first extension group of the cokernel is the
obstruction to extending.
-/

namespace Tilting

open QuantumGroup

universe u

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
variable {W : Type*} [AddCommGroup W] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) W]
variable {Q S : Type u} [AddCommGroup Q] [Module k Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [Module.Finite k Q]
  [AddCommGroup S] [Module k S] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) S] [Module.Finite k S]

/-- Let `f : W → Q` be an injective homomorphism into a finite-dimensional module of type 1,
and let `S` be a finite-dimensional module of type 1 such that every extension of the cokernel
of `f` by `S` splits.  Then every homomorphism `g : W → S` extends to `Q`.  The quotient of
`S × Q` by the pairs `(g w, -f w)` is an extension of the cokernel of `f` by `S`; a retraction
of it onto `S`, restricted to `Q`, is the extension of `g`. -/
theorem exists_comp_eq_of_extensionsSplit
    (hQ : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k Q : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q))
    (hS : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k S : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S))
    (f : W →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q) (hf : Function.Injective f)
    (h : ExtensionsSplit.{u} C ζ (Q ⧸ LinearMap.range f) S)
    (g : W →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S) :
    ∃ g' : Q →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S, g' ∘ₗ f = g := by
  -- the pushout `P` of `g` and `f`, with its maps `inS : S → P` and `inQ : Q → P`
  let D : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (S × Q) :=
    LinearMap.range (g.prod (-f))
  let inS : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] (S × Q) ⧸ D :=
    D.mkQ ∘ₗ LinearMap.inl _ S Q
  let inQ : Q →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] (S × Q) ⧸ D :=
    D.mkQ ∘ₗ LinearMap.inr _ S Q
  have hsq : ∀ w, inQ (f w) = inS (g w) := fun w => by
    rw [← sub_eq_zero]
    change D.mkQ (0, f w) - D.mkQ (g w, 0) = 0
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero D).2 ⟨-w, Prod.ext (by simp) (by simp)⟩
  have hfin : Module.Finite k ((S × Q) ⧸ D) :=
    Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
  have hP : RestrictedUq.IsTypeOne (Algebra.lsmul k k ((S × Q) ⧸ D) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k ((S × Q) ⧸ D)) :=
    RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective D)
      (isTypeOne_prod C ζ hS hQ)
  -- the map of `P` onto the cokernel of `f`
  let p : (S × Q) ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q ⧸ LinearMap.range f :=
    D.liftQ ((LinearMap.range f).mkQ ∘ₗ LinearMap.snd _ S Q) (by
      rintro _ ⟨w, rfl⟩
      refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨-w, ?_⟩)
      simp)
  have hinS : Function.Injective inS := by
    refine (injective_iff_map_eq_zero inS).2 fun s hs => ?_
    obtain ⟨w, hw⟩ : ((s, 0) : S × Q) ∈ D := (Submodule.Quotient.mk_eq_zero D).1 hs
    have hw0 : w = 0 := hf (by
      rw [map_zero, ← neg_eq_zero]
      exact congrArg Prod.snd hw)
    rw [← show g w = s from congrArg Prod.fst hw, hw0, map_zero]
  have hp : Function.Surjective p := fun y => by
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨inQ q, rfl⟩
  have hexact : Function.Exact inS p := by
    intro y
    obtain ⟨⟨s, q⟩, rfl⟩ := Submodule.mkQ_surjective D y
    constructor
    · intro h0
      obtain ⟨w, rfl⟩ : q ∈ LinearMap.range f := (Submodule.Quotient.mk_eq_zero _).1 h0
      refine ⟨s + g w, ?_⟩
      rw [map_add, ← hsq]
      change D.mkQ (s, 0) + D.mkQ (0, f w) = D.mkQ (s, f w)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    · rintro ⟨s', hs'⟩
      rw [← hs']
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)
  obtain ⟨sec, hsec⟩ := h _ hP inS p hinS hp hexact
  obtain ⟨r, hr⟩ : ∃ r : (S × Q) ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S,
      r ∘ₗ inS = LinearMap.id :=
    ((hexact.split_tfae hinS hp).out 0 1 rfl rfl).1 ⟨sec, hsec⟩
  refine ⟨r ∘ₗ inQ, LinearMap.ext fun w => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hsq]
  exact LinearMap.congr_fun hr (g w)

end Tilting
