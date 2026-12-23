/-
The Weyl factors of tilting modules of the restricted quantum group, through formal characters.
-/
import Canon.Lemmas.Tilting.General.HighestWeightDominant
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.General.Summand
import Canon.Lemmas.Tilting.Linkage.Principle
import Canon.Lemmas.Tilting.Spine.WeylFactorsTensor
import Canon.Lemmas.Tilting.TiltingIso

/-!
# The Weyl factors of tilting modules, through characters

Let `U` be the restricted quantum group of a Cartan datum `C` of finite type at a unit `ζ` of a
field of characteristic zero.  A tilting module `M` has a Weyl filtration, so its formal
character is a sum of Weyl characters of dominant weights, and the multiplicity
`C.weylMultiplicity (character M) κ` counts the factors `Δ(κ)` of the filtration
(`Canon.Lemmas.Tilting.Spine.WeylFactorsTensor`).  We say that `Δ(κ)` is a Weyl factor of `M`
when this number is not zero.

* `QuantumGroup.CartanDatum.weylMultiplicity_sum_weylCharacter_ne_zero_iff`: the Weyl characters
  which occur in a sum of Weyl characters of dominant weights.
* `Tilting.exists_character_lsmul_eq_sum_of_hasFiltration`: the character of a module with a
  filtration by Weyl modules.
* `Tilting.exists_character_eq_add_sum_of_isIndecomposableTilting`,
  `Tilting.weylMultiplicity_character_of_isIndecomposableTilting`: the highest weight of an
  indecomposable tilting module occurs once, the other factors are dominant and below it.
* `Tilting.weylMultiplicity_character_ne_zero_of_iso_prod`: the Weyl factors of a direct
  summand of a tilting module are Weyl factors of the module.
* `Tilting.isLinkedAt_of_weylMultiplicity_character_ne_zero`: the Weyl factors of an
  indecomposable tilting module are linked to its highest weight.
-/

universe u

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- In finite type, the Weyl character of `κ` has a nonzero multiplicity in a finite sum of
Weyl characters of dominant weights exactly when it is one of the terms. -/
theorem weylMultiplicity_sum_weylCharacter_ne_zero_iff (hC : C.IsFiniteType) {n : ℕ}
    (y : Fin n → I → ℤ) (hy : ∀ j, C.IsDominant (y j)) (κ : I → ℤ) :
    C.weylMultiplicity (∑ j, C.weylCharacter (y j)) κ ≠ 0 ↔ ∃ j, y j = κ := by
  rw [C.weylMultiplicity_sum_weylCharacter hC y hy κ, Nat.cast_ne_zero, Finset.card_ne_zero,
    Finset.filter_nonempty_iff]
  exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, Finset.mem_univ j, hj⟩⟩

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

section Module

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  (ζ : kˣ)
variable {X : Type*} [AddCommGroup X] [Module k X]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X] [Module.Finite k X]

/-- In finite type, the formal character of a finite-dimensional module of type 1 with a
filtration by Weyl modules whose highest weights satisfy `p`, a property of dominant weights,
is the sum of the Weyl characters of a finite family of weights satisfying `p`, the highest
weights of the factors. -/
theorem exists_character_lsmul_eq_sum_of_hasFiltration (hC : C.IsFiniteType)
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    (p : (I → ℤ) → Prop) (hp : ∀ y, p y → C.IsDominant y)
    (h : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (fun y : {y : I → ℤ // p y} => WeylModule C k ζ y.1) X) :
    ∃ (n : ℕ) (y : Fin n → I → ℤ), (∀ j, p (y j)) ∧
      RestrictedUq.character (Algebra.lsmul k k X :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) =
        ∑ j, C.weylCharacter (y j) := by
  obtain ⟨n, i, hi⟩ := h.exists_character_eq_sum hX
  refine ⟨n, fun j => (i j).1, fun j => (i j).2, ?_⟩
  rw [hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hact : (Algebra.lsmul k k (WeylModule C k ζ (i j).1) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
        Module.End k (WeylModule C k ζ (i j).1)) = WeylModule.action C k ζ (i j).1 :=
    AlgHom.ext fun a => LinearMap.ext fun v => rfl
  rw [hact, character_weylModule C ζ hC (hp _ (i j).2)]

end Module

section FDRep

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k]

section AnyUnit

variable (ζ : kˣ)

/-- In finite type, the formal character of an indecomposable tilting module of highest weight
`x` is the Weyl character of `x` plus the Weyl characters of a finite family of dominant
weights strictly below `x`. -/
theorem exists_character_eq_add_sum_of_isIndecomposableTilting (hC : C.IsFiniteType)
    {x : I → ℤ} {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (h : IsIndecomposableTilting C ζ x M) :
    ∃ (n : ℕ) (z : Fin n → I → ℤ),
      (∀ j, C.IsDominant (z j) ∧ z j ≠ x ∧
        x - z j ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) ∧
      RestrictedUq.character M.ρ = C.weylCharacter x + ∑ j, C.weylCharacter (z j) := by
  have hx : C.IsDominant x := isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ hC h
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  obtain ⟨f, hf, hfilt⟩ := exists_isRepHom_weylModule_of_isIndecomposableTilting C ζ hC h
  have hT1 : RestrictedUq.IsTypeOne M.ρ := h.1.1
  have hmk : Hopf.IsRepHom M.ρ (Algebra.lsmul k k (M.V ⧸ LinearMap.range f) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (M.V ⧸ LinearMap.range f))
      ((LinearMap.range f).mkQ.restrictScalars k) :=
    fun a => LinearMap.ext fun v => (LinearMap.range f).mkQ.map_smul a v
  have hsurj : Function.Surjective ((LinearMap.range f).mkQ.restrictScalars k) :=
    Submodule.mkQ_surjective (LinearMap.range f)
  have hq1 := RestrictedUq.IsTypeOne.of_surjective hmk hsurj hT1
  have : Module.Finite k (M.V ⧸ LinearMap.range f) :=
    Module.Finite.of_surjective ((LinearMap.range f).mkQ.restrictScalars k) hsurj
  obtain ⟨n, z, hz, hsum⟩ := exists_character_lsmul_eq_sum_of_hasFiltration C ζ hC hq1 _
    (fun _ hy => hy.1) hfilt
  refine ⟨n, z, hz, ?_⟩
  rw [← hsum, ← character_weylModule C ζ hC hx]
  refine RestrictedUq.character_eq_add_of_exact M.ρ hT1 (WeylModule.action C k ζ x) _
    (f.restrictScalars k) ((LinearMap.range f).mkQ.restrictScalars k)
    (fun a => LinearMap.ext fun w => f.map_smul a w) hmk hf hsurj ?_
  ext v
  change v ∈ LinearMap.range f ↔ (LinearMap.range f).mkQ v = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- (T1.2) The Weyl module of the highest weight occurs once in an indecomposable tilting
module, and the other Weyl factors have dominant highest weights below it. -/
theorem weylMultiplicity_character_of_isIndecomposableTilting (hC : C.IsFiniteType)
    {x : I → ℤ} {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (h : IsIndecomposableTilting C ζ x M) :
    C.weylMultiplicity (RestrictedUq.character M.ρ) x = 1 ∧
      ∀ κ, C.weylMultiplicity (RestrictedUq.character M.ρ) κ ≠ 0 →
        C.IsDominant κ ∧ x - κ ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  classical
  have hx : C.IsDominant x := isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ hC h
  obtain ⟨n, z, hz, hchar⟩ := exists_character_eq_add_sum_of_isIndecomposableTilting C ζ hC h
  have hmul : ∀ κ, C.weylMultiplicity (RestrictedUq.character M.ρ) κ =
      (if x = κ then 1 else 0) + C.weylMultiplicity (∑ j, C.weylCharacter (z j)) κ := fun κ => by
    rw [hchar, C.weylMultiplicity_add, hC.weylMultiplicity_weylCharacter hx κ]
  refine ⟨?_, fun κ hκ => ?_⟩
  · rw [hmul x, if_pos rfl, add_eq_left]
    by_contra hne
    obtain ⟨j, hj⟩ :=
      (C.weylMultiplicity_sum_weylCharacter_ne_zero_iff hC z (fun j => (hz j).1) x).1 hne
    exact (hz j).2.1 hj
  · rw [hmul κ] at hκ
    by_cases hxκ : x = κ
    · subst hxκ
      exact ⟨hx, by rw [sub_self]; exact zero_mem _⟩
    · rw [if_neg hxκ, zero_add] at hκ
      obtain ⟨j, rfl⟩ :=
        (C.weylMultiplicity_sum_weylCharacter_ne_zero_iff hC z (fun j => (hz j).1) κ).1 hκ
      exact ⟨(hz j).1, (hz j).2.2⟩

/-- (T1.5) The Weyl factors of a direct summand of a tilting module are Weyl factors of the
module. -/
theorem weylMultiplicity_character_ne_zero_of_iso_prod (hC : C.IsFiniteType)
    {M T R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : isTilting C ζ M) (e : M ≅ Hopf.FDRep.prod T R) {κ : I → ℤ}
    (h : C.weylMultiplicity (RestrictedUq.character T.ρ) κ ≠ 0) :
    C.weylMultiplicity (RestrictedUq.character M.ρ) κ ≠ 0 := by
  obtain ⟨hT, hR⟩ := isTilting_of_prod C ζ hC (isTilting_of_iso C ζ e hM)
  have hchar : RestrictedUq.character M.ρ =
      RestrictedUq.character T.ρ + RestrictedUq.character R.ρ := by
    rw [RestrictedUq.character_eq_of_isRepHom (Hopf.FDRep.linearEquivOfIso e)
      (Hopf.FDRep.isRepHom_linearEquivOfIso e)]
    exact RestrictedUq.character_prodRep T.ρ R.ρ
  rw [hchar, C.weylMultiplicity_add]
  have h1 := weylMultiplicity_character_nonneg C ζ hC hT κ
  have h2 := weylMultiplicity_character_nonneg C ζ hC hR κ
  have h3 : 0 < C.weylMultiplicity (RestrictedUq.character T.ρ) κ :=
    lt_of_le_of_ne h1 (Ne.symm h)
  exact ne_of_gt (add_pos_of_pos_of_nonneg h3 h2)

end AnyUnit

variable (s : kˣ)

/-- (T1.6) The Weyl factors of an indecomposable tilting module of highest weight `x` are
linked to `x`: the linkage principle for tilting modules in terms of characters. -/
theorem isLinkedAt_of_weylMultiplicity_character_ne_zero (hC : C.IsFiniteType) {x : I → ℤ}
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (h : IsIndecomposableTilting C (s ^ C.index) x M) {κ : I → ℤ}
    (hκ : C.weylMultiplicity (RestrictedUq.character M.ρ) κ ≠ 0) :
    C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x κ := by
  obtain ⟨n, y, hy, hsum⟩ := exists_character_eq_sum_of_hasFiltration C (s ^ C.index) hC
    (fun y => C.IsDominant y ∧ C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x y)
    (fun _ hy => hy.1) M h.1.1
    (hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting C s hC h)
  rw [hsum] at hκ
  obtain ⟨j, rfl⟩ :=
    (C.weylMultiplicity_sum_weylCharacter_ne_zero_iff hC y (fun j => (hy j).1) κ).1 hκ
  exact (hy j).2

end FDRep

end Tilting
