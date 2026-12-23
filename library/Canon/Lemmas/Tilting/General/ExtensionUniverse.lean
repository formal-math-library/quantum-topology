/-
Extensions of modules of type 1 of the restricted quantum group: independence of the universe of
the middle term, extensions by a submodule, and lifting of homomorphisms.
-/
import Canon.Lemmas.Tilting.General.KernelExtension
import Mathlib.Algebra.Module.Shrink
import Mathlib.RingTheory.Finiteness.Small

/-!
# Extensions of modules of type 1: universes, submodules and lifting

Let `U` be the restricted quantum group of a Cartan datum at a unit `ζ` of a field `k`, and let
`Tilting.ExtensionsSplit C ζ Q S` say that the extensions of `Q` by `S` with a
finite-dimensional middle term of type 1 split.

* `Tilting.exists_linearEquiv_of_isTypeOne`: a finite-dimensional module of type 1 is isomorphic
  to one in the universe of the field.
* `Tilting.ExtensionsSplit.of_universe`: the middle terms may therefore be taken in any
  universe.
* `Tilting.ExtensionsSplit.submodule_of_forall_eq_zero`: if the extensions of `Q` by a
  finite-dimensional module `S` of type 1 split and `Q` has no nonzero homomorphism to `S / N`,
  then the extensions of `Q` by the submodule `N` split.
* `Tilting.exists_comp_eq_of_extensionsSplit_ker`: a homomorphism `g : M → T` whose range lies
  in the range of `c : W → T` lifts through `c` when the extensions of `M` by the kernel of `c`
  split.
-/

namespace Tilting

open QuantumGroup

universe u v w

variable {I : Type*} {C : CartanDatum I} {k : Type u} [Field k] {ζ : kˣ}

section Universe

/-- A finite-dimensional module of type 1 is isomorphic to a finite-dimensional module of type 1
that lies in the universe of the field. -/
theorem exists_linearEquiv_of_isTypeOne {X : Type*} [AddCommGroup X] [Module k X]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X] [Module.Finite k X]
    (hX : RestrictedUq.IsTypeOne (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)) :
    ∃ (X' : Type u) (_ : AddCommGroup X') (_ : Module k X')
      (_ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X')
      (_ : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X')
      (_ : Module.Finite k X'),
      RestrictedUq.IsTypeOne (Algebra.lsmul k k X' :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X') ∧
      Nonempty (X' ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X) := by
  have : Small.{u} X := Module.Finite.small k X
  let e : Shrink.{u} X ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X :=
    Shrink.linearEquiv (RestrictedUq (RootDatum.rootLattice C) k ζ) X
  let e' : Shrink.{u} X ≃ₗ[k] X := Shrink.linearEquiv k X
  have htower : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) (Shrink.{u} X) :=
    ⟨fun a c b => e.injective (by
      rw [map_smul, smul_assoc, ← map_smul]
      exact (map_smul e' a (c • b)).symm)⟩
  exact ⟨Shrink.{u} X, inferInstance, inferInstance, inferInstance, htower, inferInstance,
    RestrictedUq.IsTypeOne.of_surjective (f := e'.symm.toLinearMap)
      (fun a => LinearMap.ext fun b => map_smul e.symm a b) e'.symm.surjective hX, ⟨e⟩⟩

variable {Q S : Type*} [AddCommGroup Q] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
  [AddCommGroup S] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]

/-- If the extensions of `Q` by `S` whose middle term lies in the universe of the field split,
then so do those with a middle term in any universe: a finite-dimensional module is isomorphic
to one in the universe of the field. -/
theorem ExtensionsSplit.of_universe (h : ExtensionsSplit.{u} C ζ Q S) :
    ExtensionsSplit.{v} C ζ Q S := by
  intro B _ _ _ _ _ hB i p hi hp hip
  obtain ⟨B', _, _, _, _, _, hB', ⟨e⟩⟩ := exists_linearEquiv_of_isTypeOne hB
  obtain ⟨s, hs⟩ := h B' hB' (e.symm.toLinearMap ∘ₗ i) (p ∘ₗ e.toLinearMap)
    (e.symm.injective.comp hi) (hp.comp e.surjective) (fun b => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hip (e b)]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, by rw [LinearMap.comp_apply, hc, LinearEquiv.coe_coe, e.symm_apply_apply]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨c, by rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]⟩)
  exact ⟨e.toLinearMap ∘ₗ s, LinearMap.ext fun q => LinearMap.congr_fun hs q⟩

end Universe

section Submodule

variable {Q : Type*} [AddCommGroup Q] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
  {S : Type*} [AddCommGroup S] [Module k S]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) S] [Module.Finite k S]

/-- Let `N` be a submodule of a finite-dimensional module `S` of type 1 such that every
homomorphism from `Q` to `S / N` is zero.  If the extensions of `Q` by `S` split, then so do the
extensions of `Q` by `N`: an extension of `Q` by `N` is pushed out to an extension of `Q` by
`S`, and a section of the latter has its values in the former. -/
theorem ExtensionsSplit.submodule_of_forall_eq_zero
    (hS : RestrictedUq.IsTypeOne (Algebra.lsmul k k S :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S))
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) S)
    (h : ExtensionsSplit.{u} C ζ Q S)
    (h0 : ∀ φ : Q →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S ⧸ N, φ = 0) :
    ExtensionsSplit.{w} C ζ Q N := by
  intro B _ _ _ _ _ hB i p hi hp hip
  -- the pushout of `B` along the inclusion of `N` in `S`
  let D : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (S × B) :=
    LinearMap.range (LinearMap.prod N.subtype (-i))
  have hfin : Module.Finite k ((S × B) ⧸ D) :=
    Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
  have hB' : RestrictedUq.IsTypeOne (Algebra.lsmul k k ((S × B) ⧸ D) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k ((S × B) ⧸ D)) :=
    RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
      (fun a => LinearMap.ext fun x => rfl) (Submodule.mkQ_surjective D)
      (isTypeOne_lsmul_prod hS hB)
  let i' : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] (S × B) ⧸ D :=
    D.mkQ ∘ₗ LinearMap.inl _ S B
  let j : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] (S × B) ⧸ D :=
    D.mkQ ∘ₗ LinearMap.inr _ S B
  let p' : (S × B) ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q :=
    D.liftQ (p ∘ₗ LinearMap.snd _ S B) (by
      rintro _ ⟨n, rfl⟩
      rw [LinearMap.mem_ker]
      change p (-(i n)) = 0
      rw [map_neg, hip.apply_apply_eq_zero, neg_zero])
  let r : (S × B) ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S ⧸ N :=
    D.liftQ (N.mkQ ∘ₗ LinearMap.fst _ S B) (by
      rintro _ ⟨n, rfl⟩
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero N).2 n.2)
  have hi' : Function.Injective i' := by
    refine (injective_iff_map_eq_zero i').2 fun s hs => ?_
    obtain ⟨n, hn⟩ : ((s, 0) : S × B) ∈ D := (Submodule.Quotient.mk_eq_zero D).1 hs
    have h1 : (n : S) = s := congrArg Prod.fst hn
    have h2 : -(i n) = 0 := congrArg Prod.snd hn
    have h3 : n = 0 := hi (by rw [map_zero]; exact neg_eq_zero.1 h2)
    rw [← h1, h3, Submodule.coe_zero]
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun b hb => ?_
    obtain ⟨n, hn⟩ : ((0, b) : S × B) ∈ D := (Submodule.Quotient.mk_eq_zero D).1 hb
    have h1 : (n : S) = 0 := congrArg Prod.fst hn
    have h2 : -(i n) = b := congrArg Prod.snd hn
    have h3 : n = 0 := Subtype.ext h1
    rw [← h2, h3, map_zero, neg_zero]
  have hp' : Function.Surjective p' := fun q => by
    obtain ⟨b, rfl⟩ := hp q
    exact ⟨j b, rfl⟩
  have hip' : Function.Exact i' p' := by
    intro y
    obtain ⟨⟨s, b⟩, rfl⟩ := Submodule.mkQ_surjective D y
    constructor
    · intro hb
      have h1 : p b = 0 := hb
      obtain ⟨n, rfl⟩ := (hip b).1 h1
      refine ⟨s + n, ?_⟩
      change D.mkQ (s + n, 0) = D.mkQ (s, i n)
      rw [← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero D).2 ⟨n, ?_⟩
      exact Prod.ext (by simp) (by simp)
    · rintro ⟨s', hs'⟩
      rw [← hs']
      change p (0 : B) = 0
      exact map_zero p
  obtain ⟨s', hs'⟩ := h.of_universe ((S × B) ⧸ D) hB' i' p' hi' hp' hip'
  -- the section has its values in the image of `B`
  have hmem : ∀ q, s' q ∈ LinearMap.range j := fun q => by
    have h1 : r (s' q) = 0 := LinearMap.congr_fun (h0 (r ∘ₗ s')) q
    obtain ⟨⟨s, b⟩, hsb⟩ := Submodule.mkQ_surjective D (s' q)
    rw [← hsb] at h1 ⊢
    have h2 : s ∈ N := (Submodule.Quotient.mk_eq_zero N).1 h1
    refine ⟨b + i ⟨s, h2⟩, ?_⟩
    change D.mkQ (0, b + i ⟨s, h2⟩) = D.mkQ (s, b)
    rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero D).2 ⟨-⟨s, h2⟩, ?_⟩
    exact Prod.ext (by simp) (by simp)
  refine ⟨(LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ s'.codRestrict _ hmem,
    LinearMap.ext fun q => ?_⟩
  have h1 : j ((LinearEquiv.ofInjective j hj).symm (s'.codRestrict _ hmem q)) = s' q :=
    congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply _)
  have h2 : p' (s' q) = q := LinearMap.congr_fun hs' q
  rw [← h1] at h2
  exact h2

end Submodule

section Lift

variable {M : Type*} [AddCommGroup M] [Module k M]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M] [Module.Finite k M]
  {W : Type*} [AddCommGroup W] [Module k W]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) W]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) W] [Module.Finite k W]
  {T : Type*} [AddCommGroup T] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) T]

/-- Let `c : W → T` and `g : M → T` be homomorphisms, `M` and `W` finite-dimensional of type 1,
such that the range of `g` lies in the range of `c`.  If the extensions of `M` by the kernel of
`c` split, then `g` lifts through `c`: the pullback of `c` along `g` is such an extension. -/
theorem exists_comp_eq_of_extensionsSplit_ker
    (hM : RestrictedUq.IsTypeOne (Algebra.lsmul k k M :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M))
    (hW : RestrictedUq.IsTypeOne (Algebra.lsmul k k W :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W))
    (c : W →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] T)
    (g : M →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] T)
    (hgc : LinearMap.range g ≤ LinearMap.range c)
    (h : ExtensionsSplit.{u} C ζ M (LinearMap.ker c)) :
    ∃ f : M →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] W, c ∘ₗ f = g := by
  -- the pullback of `c` along `g`
  let P : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (M × W) :=
    LinearMap.ker (g ∘ₗ LinearMap.fst _ M W - c ∘ₗ LinearMap.snd _ M W)
  have hP : ∀ x : P, g x.1.1 = c x.1.2 := fun x => sub_eq_zero.1 (LinearMap.mem_ker.1 x.2)
  have hfin : Module.Finite k P := finite_submodule P
  have hP1 : RestrictedUq.IsTypeOne (Algebra.lsmul k k P :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k P) :=
    RestrictedUq.IsTypeOne.of_injective (f := P.subtype.restrictScalars k)
      (fun a => LinearMap.ext fun x => rfl) P.injective_subtype (isTypeOne_lsmul_prod hM hW)
  let i : LinearMap.ker c →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] P :=
    (LinearMap.inr _ M W ∘ₗ (LinearMap.ker c).subtype).codRestrict P (fun w => by
      rw [LinearMap.mem_ker]
      change g 0 - c w = 0
      rw [map_zero, LinearMap.mem_ker.1 w.2, sub_zero])
  let p : P →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M :=
    LinearMap.fst _ M W ∘ₗ P.subtype
  have hi : Function.Injective i := fun w w' hw =>
    Subtype.ext (congrArg (fun x : P => x.1.2) hw)
  have hp : Function.Surjective p := fun m => by
    obtain ⟨w, hw⟩ := hgc ⟨m, rfl⟩
    exact ⟨⟨(m, w), LinearMap.mem_ker.2 (sub_eq_zero.2 hw.symm)⟩, rfl⟩
  have hip : Function.Exact i p := by
    intro x
    constructor
    · intro hx
      have h1 : x.1.1 = 0 := hx
      have h2 : c x.1.2 = 0 := by rw [← hP x, h1, map_zero]
      exact ⟨⟨x.1.2, LinearMap.mem_ker.2 h2⟩, Subtype.ext (Prod.ext h1.symm rfl)⟩
    · rintro ⟨w, rfl⟩
      rfl
  obtain ⟨s, hs⟩ := h.of_universe P hP1 i p hi hp hip
  refine ⟨LinearMap.snd _ M W ∘ₗ P.subtype ∘ₗ s, LinearMap.ext fun m => ?_⟩
  have h1 : (s m).1.1 = m := LinearMap.congr_fun hs m
  change c (s m).1.2 = g m
  rw [← hP (s m), h1]

end Lift

end Tilting
