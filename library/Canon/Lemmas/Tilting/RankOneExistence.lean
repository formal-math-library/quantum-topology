/-
Existence of the indecomposable tilting modules in rank one.
-/
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.RankOneUnique
import Canon.Lemmas.Tilting.TensorWeights

/-!
# Existence of the indecomposable tilting modules, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field
of characteristic zero.

* `QuantumGroup.RestrictedUq.exists_add_eq_of_weightSpace_tensorRep_ne_bot`: every weight of
  the tensor product of two representations of type 1 is the sum of a weight of each.
* `QuantumGroup.RestrictedUq.weightSpace_tensorRep_add_ne_bot_and_sub_mem_closure`: greatest
  weights add under tensor products.
* `Tilting.exists_isIndecomposableTilting_of_greatest`: if some tilting module has a greatest
  weight `x`, then there is an indecomposable tilting module of highest weight `x`, with every
  property of the tilting module that passes to direct summands.
* `Tilting.exists_isIndecomposableTilting_of_isDominant`: for every dominant weight `x` there is
  an indecomposable tilting module of highest weight `x`.
* `Tilting.isDominant_of_isIndecomposableTilting`: the highest weight of an indecomposable
  tilting module is dominant.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

universe u

variable {I : Type} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- In rank one, let `Q` be a property of finite-dimensional representations that passes to
the summands of a direct sum and to isomorphic representations.  If a tilting module with the
property `Q` has a greatest weight `x`, a weight such that every weight is `x` minus a sum of
simple roots, then there is an indecomposable tilting module of highest weight `x` with the
property `Q`: by induction over the direct sum decompositions of the tilting module. -/
theorem exists_isIndecomposableTilting_of_greatest
    (Q : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ) → Prop)
    (hQprod : ∀ M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      Q (Hopf.FDRep.prod M N) → Q M ∧ Q N)
    (hQiso : ∀ M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      Nonempty (M ≅ N) → Q N → Q M)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) (hM : isTilting C ζ M) :
    Q M → ∀ x : I → ℤ, RestrictedUq.weightSpace M.ρ x ≠ ⊥ →
      (∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) →
      ∃ M' : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
        IsIndecomposableTilting C ζ x M' ∧ Q M' := by
  refine isTilting_induction C ζ
    (fun M => Q M → ∀ x : I → ℤ, RestrictedUq.weightSpace M.ρ x ≠ ⊥ →
      (∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) →
      ∃ M' : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
        IsIndecomposableTilting C ζ x M' ∧ Q M') ?_ ?_ ?_ ?_ M hM
  · intro M hs _ x hx
    exact absurd (@Subsingleton.elim _ ((Submodule.subsingleton_iff k).2 hs) _ _) hx
  · intro x' M hM hQ x hx hmax
    have h1 := nonneg_of_mem_closure_simpleRoot C (hM.2.2.2 x hx)
    have h2 := nonneg_of_mem_closure_simpleRoot C (hmax x' hM.2.2.1)
    rw [Pi.sub_apply] at h1 h2
    have hxx : x = x' := funext fun i => by
      rw [Unique.eq_default i]
      omega
    exact ⟨M, hxx ▸ hM, hQ⟩
  · intro M N hPM hPN hQ x hx hmax
    obtain ⟨hQM, hQN⟩ := hQprod M N hQ
    obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1 hx
    have hp1 : p.1 ∈ RestrictedUq.weightSpace M.ρ x :=
      RestrictedUq.map_weightSpace_le (Hopf.isRepHom_fst M.ρ N.ρ) x ⟨p, hp, rfl⟩
    have hp2 : p.2 ∈ RestrictedUq.weightSpace N.ρ x :=
      RestrictedUq.map_weightSpace_le (Hopf.isRepHom_snd M.ρ N.ρ) x ⟨p, hp, rfl⟩
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp0 (Prod.ext h1 h2)
      refine hPN hQN x ((Submodule.ne_bot_iff _).2 ⟨p.2, hp2, h2⟩) fun y hy => hmax y ?_
      obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hy
      exact (Submodule.ne_bot_iff _).2 ⟨(0, n),
        RestrictedUq.map_weightSpace_le (Hopf.isRepHom_inr M.ρ N.ρ) y ⟨n, hn, rfl⟩,
        fun h => hn0 (congrArg Prod.snd h)⟩
    · refine hPM hQM x ((Submodule.ne_bot_iff _).2 ⟨p.1, hp1, h1⟩) fun y hy => hmax y ?_
      obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hy
      exact (Submodule.ne_bot_iff _).2 ⟨(m, 0),
        RestrictedUq.map_weightSpace_le (Hopf.isRepHom_inl M.ρ N.ρ) y ⟨m, hm, rfl⟩,
        fun h => hm0 (congrArg Prod.fst h)⟩
  · rintro M N ⟨e⟩ hPM hQ x hx hmax
    have key : ∀ y : I → ℤ, RestrictedUq.weightSpace N.ρ y ≠ ⊥ →
        RestrictedUq.weightSpace M.ρ y ≠ ⊥ := by
      intro y hy
      obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hy
      exact (Submodule.ne_bot_iff _).2 ⟨e.inv.1 n,
        RestrictedUq.map_weightSpace_le e.inv.2 y ⟨n, hn, rfl⟩,
        fun h => hn0 ((Hopf.FDRep.linearEquivOfIso e.symm).map_eq_zero_iff.1 h)⟩
    have key' : ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        RestrictedUq.weightSpace N.ρ y ≠ ⊥ := by
      intro y hy
      obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hy
      exact (Submodule.ne_bot_iff _).2 ⟨e.hom.1 m,
        RestrictedUq.map_weightSpace_le e.hom.2 y ⟨m, hm, rfl⟩,
        fun h => hm0 ((Hopf.FDRep.linearEquivOfIso e).map_eq_zero_iff.1 h)⟩
    exact hPM (hQiso M N ⟨e⟩ hQ) x (key x hx) fun y hy => hmax y (key' y hy)

omit [Algebra ℚ k] in
/-- In rank one the highest weight `n` of the Weyl module of highest weight `n` is a weight of
it, and every weight of it is `n` minus a multiple of the simple root. -/
theorem weightSpace_rankOneWeyl_ne_bot_and_sub_mem_closure (n : ℕ) :
    RestrictedUq.weightSpace (rankOneWeyl C ζ n).ρ (fun _ => (n : ℤ)) ≠ ⊥ ∧
      ∀ y : I → ℤ, RestrictedUq.weightSpace (rankOneWeyl C ζ n).ρ y ≠ ⊥ →
        (fun _ => (n : ℤ)) - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  constructor
  · have h0 := weightSpace_weylModule_ne_bot C k ζ (fun _ => (n : ℤ)) n rfl 0
    have e0 : (fun _ => (n : ℤ) - 2 * (((0 : Fin (n + 1)) : ℕ) : ℤ) : I → ℤ) =
        fun _ => (n : ℤ) := by
      funext i
      simp
    rw [e0] at h0
    exact h0
  · intro y hy
    obtain ⟨j, hj⟩ :=
      exists_eq_of_weightSpace_weylModule_ne_bot C k ζ (fun _ => (n : ℤ)) n rfl hy
    have hy1 : (fun _ => (n : ℤ) : I → ℤ) - y = (j : ℕ) • C.simpleRoot default := by
      rw [simpleRoot_of_unique]
      funext i
      rw [Pi.sub_apply, Unique.eq_default i, hj, Pi.smul_apply, nsmul_eq_mul]
      ring
    rw [hy1]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self _)) _

/-- In rank one, for every natural number `n` there is a tilting module with greatest weight
`n`: by induction, the tensor product of such a module for `n` with the natural module is one
for `n + 1`. -/
theorem exists_isTilting_greatest (n : ℕ) :
    ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ), isTilting C ζ M ∧
      RestrictedUq.weightSpace M.ρ (fun _ => (n : ℤ)) ≠ ⊥ ∧
      ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        (fun _ => (n : ℤ)) - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  induction n with
  | zero =>
    have h0 : (fun _ => ((0 : ℕ) : ℤ) : I → ℤ) = 0 := funext fun i => Nat.cast_zero
    refine ⟨𝟙_ _, isTilting_unit_of_unique C ζ, ?_, fun y hy => ?_⟩
    · rw [h0]
      exact fun h => top_ne_bot ((weightSpace_trivialRep_zero C k ζ).symm.trans h)
    · rw [h0, eq_zero_of_weightSpace_trivialRep_ne_bot C ζ hy, sub_zero]
      exact zero_mem _
  | succ n ih =>
    obtain ⟨M, hM, hx, hmax⟩ := ih
    have h1 : isTilting C ζ (rankOneWeyl C ζ 1) :=
      ⟨isTypeOne_weylModule_of_unique C k ζ _ 1 rfl, isTilting_natural C k ζ _ Nat.cast_one⟩
    obtain ⟨hw, hwmax⟩ := weightSpace_rankOneWeyl_ne_bot_and_sub_mem_closure C ζ 1
    have e : ((fun _ => (n : ℤ)) + fun _ => ((1 : ℕ) : ℤ) : I → ℤ) =
        fun _ => ((n + 1 : ℕ) : ℤ) := funext fun i => (Nat.cast_add n 1).symm
    have h := RestrictedUq.weightSpace_tensorRep_add_ne_bot_and_sub_mem_closure hM.1 h1.1
      hx hmax hw hwmax
    rw [e] at h
    exact ⟨M ⊗ rankOneWeyl C ζ 1, isTilting_tensorObj C ζ hM h1, h⟩

/-- In rank one, at every value of the parameter, for every dominant weight `x` there is an
indecomposable tilting module of highest weight `x`. -/
theorem exists_isIndecomposableTilting_of_isDominant {x : I → ℤ} (hx : C.IsDominant x) :
    ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      IsIndecomposableTilting C ζ x M := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x default = n :=
    ⟨(x default).toNat, (Int.toNat_of_nonneg (hx default)).symm⟩
  have hxn : x = fun _ => (n : ℤ) := funext fun i => by rw [Unique.eq_default i, hn]
  obtain ⟨M, hM, h1, h2⟩ := exists_isTilting_greatest C ζ n
  obtain ⟨M', hM', -⟩ := exists_isIndecomposableTilting_of_greatest C ζ (fun _ => True)
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ => trivial) M hM trivial _ h1 h2
  exact ⟨M', hxn ▸ hM'⟩

/-- In rank one the highest weight of an indecomposable tilting module is dominant. -/
theorem isDominant_of_isIndecomposableTilting {x : I → ℤ}
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (h : IsIndecomposableTilting C ζ x M) : C.IsDominant x := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h.2.2.1
  refine (exists_linearMap_weylModule_of_maximal C ζ (X := M.V) hv (fun z hz => ?_) hv0).1
  by_contra hcon
  have h0 := nonneg_of_mem_closure_simpleRoot C (h.2.2.2 z hcon)
  rw [Pi.sub_apply] at h0
  omega

end Tilting
