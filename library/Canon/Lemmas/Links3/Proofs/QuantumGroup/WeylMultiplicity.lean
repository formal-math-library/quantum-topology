import Canon.Bridge.Proofs.QuantumGroup.TiltingModules
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylFiltrationCharacter
import Canon.Published3.QuantumGroup.RestrictedCharacter
import Canon.Published3.QuantumGroup.WeylMultiplicity

/-!
# Characters and multiplicities of Weyl modules at a value of the parameter

The proofs use modules over `Canon.LusztigSpecialisation`, the official definitions modules over the
isomorphic restricted quantum group. The formal characters agree. The proofs read the multiplicity
of a Weyl module off from the character, the official definition counts quotients of a Weyl
filtration, and the two numbers are equal.

## Main results

* `Published3.Links.WeylMultiplicity.formalCharacter_eq`: the characters are equal.
* `Published3.Links.WeylMultiplicity.weylMultiplicity_eq`: the multiplicities are equal.
-/

universe u

open QuantumGroup

namespace Published3.Links.WeylMultiplicity

variable {I : Type} (C : CartanDatum I) {k : Type u} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- **The formal character** of a module is that of its representation of the restricted quantum
group. -/
theorem formalCharacter_eq (V : Type u) [AddCommGroup V] [Module k V]
    [Module (Canon.LusztigSpecialisation C.toOther ζ) V]
    [IsScalarTower k (Canon.LusztigSpecialisation C.toOther ζ) V] :
    Canon.LusztigSpecialisation.formalCharacter C.toOther ζ V =
      QuantumGroup.restrictedCharacter (RestrictedUq.otherRep C ζ V) :=
  finsum_congr fun x => by rw [RestrictedUq.weightSpace_otherRep]

variable {C ζ} {V : Type u} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [Module (Canon.LusztigSpecialisation C.toOther ζ) V]
  [IsScalarTower k (Canon.LusztigSpecialisation C.toOther ζ) V]

omit [Algebra ℚ k] in
/-- Weyl modules of different highest weights are not isomorphic. -/
theorem eq_of_equiv {D : Canon.CartanDatum I} (hD : D.IsFiniteType) {m n : I → ℕ}
    (e : Canon.LusztigSpecialisation.WeylModule D ζ m ≃ₗ[Canon.LusztigSpecialisation D ζ]
      Canon.LusztigSpecialisation.WeylModule D ζ n) : m = n := by
  have h := Canon.LusztigSpecialisation.weylMultiplicity_congr e fun i => (m i : ℤ)
  rw [Canon.LusztigSpecialisation.weylMultiplicity_weylModule hD,
    Canon.LusztigSpecialisation.weylMultiplicity_weylModule hD, if_pos rfl] at h
  by_contra hne
  rw [if_neg fun h' => hne (funext fun i => Int.natCast_inj.1 (congrFun h' i))] at h
  exact one_ne_zero h

/-- **The multiplicity of a Weyl module.** On a finite-dimensional space of type one on which the
two algebras act alike, the multiplicity of the Weyl module of highest weight `n` in every Weyl
filtration is the number that the proofs read off from the character. -/
theorem weylMultiplicity_eq [Fintype I] (hC : C.IsFiniteType) [FiniteDimensional k V]
    (h : ∀ (u : RestrictedUq (RootDatum.rootLattice C) k ζ) (v : V),
      RestrictedUq.otherEquiv C k ζ u • v = u • v)
    (hV : Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ V) {m : ℕ}
    {F : Fin (m + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V}
    (hF : Tilting.IsWeylFiltration C k ζ F) (n : I → ℕ) :
    Canon.LusztigSpecialisation.weylMultiplicity C.toOther ζ V (fun i => (n i : ℤ)) =
      QuantumGroup.weylMultiplicity F fun i => (n i : ℤ) := by
  let T := Submodule.transportEquiv (RestrictedUq.otherEquiv C k ζ) (V := V) h
  obtain ⟨h0, hm, hle, hstep⟩ := hF
  choose x hx hiso using hstep
  have hN : ∀ j, (fun i => (((x j i).toNat : ℕ) : ℤ)) = x j := fun j =>
    Tilting.natCast_toNat_eq C (hx j)
  have hS : ∀ j : Fin m, T (F j.castSucc) ≤ T (F j.succ) ∧
      Nonempty ((↥(T (F j.succ)) ⧸ (T (F j.castSucc)).submoduleOf (T (F j.succ)))
        ≃ₗ[Canon.LusztigSpecialisation C.toOther ζ]
          Canon.LusztigSpecialisation.WeylModule C.toOther ζ fun i => (x j i).toNat) := fun j => by
    refine ⟨T.monotone (hle j), (Tilting.nonempty_weylModule_iff_other C ζ h _ _ _).1 ?_⟩
    rw [hN j]
    exact hiso j
  rw [Canon.LusztigSpecialisation.weylMultiplicity_eq_card (C.isFiniteType_toOther hC) hV
    (S := fun j => T (F j)) ((congrArg T h0).trans T.map_bot) ((congrArg T hm).trans T.map_top)
    (fun j i => (x j i).toNat) hS]
  refine congrArg Nat.cast ((Nat.card_coe_set_eq _).trans
    (congrArg Set.ncard (Set.ext fun j => ?_)))
  constructor
  · intro hj
    rw [Set.mem_ofPred_eq, ← hj, hN j]
    exact hiso j
  · intro hj
    obtain ⟨f⟩ := (Tilting.nonempty_weylModule_iff_other C ζ h _ _ n).1 hj
    obtain ⟨g⟩ := (hS j).2
    exact congrArg (fun (a : I → ℕ) i => (a i : ℤ))
      (eq_of_equiv (C.isFiniteType_toOther hC) (g.symm.trans f))

end Published3.Links.WeylMultiplicity
