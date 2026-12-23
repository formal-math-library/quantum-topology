/-
The indecomposable tilting module of a greatest weight of a tilting module is a direct summand
of it, for a Cartan datum of finite type.
-/
import Canon.Lemmas.Hopf.RepIso
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.Ribbon.Monoidal
import Canon.Lemmas.Tilting.TensorWeights

/-!
# The summand of a greatest weight

Let `U` be the restricted quantum group of a Cartan datum `C` of finite type at a unit `ζ` of a
field of characteristic zero.  A weight `x` of a module is its greatest weight when every weight
of the module is `x` minus a sum of simple roots.

* `Tilting.exists_iso_prod_of_greatest`: a tilting module with a greatest weight `x` is the
  direct sum of an indecomposable tilting module of highest weight `x` and a second
  representation.
* `Tilting.exists_isIndecomposableTilting_of_greatest_of_isFiniteType`: hence there is an
  indecomposable tilting module of highest weight `x` as soon as some tilting module has the
  greatest weight `x`.
* `Tilting.exists_iso_prod_of_isIndecomposableTilting_add`: the indecomposable tilting module of
  highest weight `x + y` is a direct summand of the tensor product of those of highest weights
  `x` and `y`.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a Cartan datum of finite type, a tilting module with a greatest weight `x`, a weight
such that every weight is `x` minus a sum of simple roots, is isomorphic to the direct sum of an
indecomposable tilting module of highest weight `x` and a second representation: by induction
over the direct sum decompositions of the tilting module, the weight `x` being a weight of one
of the two summands at each step. -/
theorem exists_iso_prod_of_greatest (hC : C.IsFiniteType)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) (hM : isTilting C ζ M) :
    ∀ x : I → ℤ, RestrictedUq.weightSpace M.ρ x ≠ ⊥ →
      (∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) →
      ∃ T R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
        IsIndecomposableTilting C ζ x T ∧ Nonempty (M ≅ Hopf.FDRep.prod T R) := by
  refine isTilting_induction_of_isFiniteType C ζ hC
    (fun M => ∀ x : I → ℤ, RestrictedUq.weightSpace M.ρ x ≠ ⊥ →
      (∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) →
      ∃ T R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
        IsIndecomposableTilting C ζ x T ∧ Nonempty (M ≅ Hopf.FDRep.prod T R)) ?_ ?_ ?_ ?_ M hM
  · intro M hs x hx
    exact absurd (@Subsingleton.elim _ ((Submodule.subsingleton_iff k).2 hs) _ _) hx
  · intro x' M hM x hx hmax
    obtain rfl : x = x' := hC.eq_of_sub_mem_closure (hmax x' hM.2.2.1) (hM.2.2.2 x hx)
    exact ⟨M, Hopf.FDRep.zeroRep k _, hM, ⟨(Hopf.FDRep.prodZeroIso M).symm⟩⟩
  · intro M N hPM hPN x hx hmax
    obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1 hx
    have hp1 : p.1 ∈ RestrictedUq.weightSpace M.ρ x :=
      RestrictedUq.map_weightSpace_le (Hopf.isRepHom_fst M.ρ N.ρ) x ⟨p, hp, rfl⟩
    have hp2 : p.2 ∈ RestrictedUq.weightSpace N.ρ x :=
      RestrictedUq.map_weightSpace_le (Hopf.isRepHom_snd M.ρ N.ρ) x ⟨p, hp, rfl⟩
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp0 (Prod.ext h1 h2)
      obtain ⟨T, R, hT, ⟨e⟩⟩ := hPN x ((Submodule.ne_bot_iff _).2 ⟨p.2, hp2, h2⟩) fun y hy =>
        hmax y (RestrictedUq.weightSpace_ne_bot_of_injective (Hopf.isRepHom_inr M.ρ N.ρ)
          LinearMap.inr_injective hy)
      exact ⟨T, Hopf.FDRep.prod R M, hT, ⟨Hopf.FDRep.prodCommIso M N ≪≫
        Hopf.FDRep.prodIso e (Iso.refl M) ≪≫ Hopf.FDRep.prodAssocIso T R M⟩⟩
    · obtain ⟨T, R, hT, ⟨e⟩⟩ := hPM x ((Submodule.ne_bot_iff _).2 ⟨p.1, hp1, h1⟩) fun y hy =>
        hmax y (RestrictedUq.weightSpace_ne_bot_of_injective (Hopf.isRepHom_inl M.ρ N.ρ)
          LinearMap.inl_injective hy)
      exact ⟨T, Hopf.FDRep.prod R N, hT, ⟨Hopf.FDRep.prodIso e (Iso.refl N) ≪≫
        Hopf.FDRep.prodAssocIso T R N⟩⟩
  · rintro M N ⟨e⟩ hPM x hx hmax
    obtain ⟨T, R, hT, ⟨e'⟩⟩ := hPM x
      (RestrictedUq.weightSpace_ne_bot_of_injective (Hopf.FDRep.isRepHom_linearEquivOfIso e.symm)
        (Hopf.FDRep.linearEquivOfIso e.symm).injective hx)
      fun y hy => hmax y (RestrictedUq.weightSpace_ne_bot_of_injective
        (Hopf.FDRep.isRepHom_linearEquivOfIso e) (Hopf.FDRep.linearEquivOfIso e).injective hy)
    exact ⟨T, R, hT, ⟨e.symm ≪≫ e'⟩⟩

/-- For a Cartan datum of finite type, if some tilting module has a greatest weight `x`, then
there is an indecomposable tilting module of highest weight `x`. -/
theorem exists_isIndecomposableTilting_of_greatest_of_isFiniteType (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M)
    {x : I → ℤ} (hx : RestrictedUq.weightSpace M.ρ x ≠ ⊥)
    (hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    ∃ T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      IsIndecomposableTilting C ζ x T := by
  obtain ⟨T, -, hT, -⟩ := exists_iso_prod_of_greatest C ζ hC M hM x hx hmax
  exact ⟨T, hT⟩

/-- For a Cartan datum of finite type, the indecomposable tilting module of highest weight
`x + y` is a direct summand of the tensor product of the indecomposable tilting modules of
highest weights `x` and `y`: the tensor product is a tilting module with greatest weight
`x + y`. -/
theorem exists_iso_prod_of_isIndecomposableTilting_add (hC : C.IsFiniteType) {x y : I → ℤ}
    {M N T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : IsIndecomposableTilting C ζ x M) (hN : IsIndecomposableTilting C ζ y N)
    (hT : IsIndecomposableTilting C ζ (x + y) T) :
    ∃ R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      Nonempty (M ⊗ N ≅ Hopf.FDRep.prod T R) := by
  obtain ⟨h1, h2⟩ := RestrictedUq.weightSpace_tensorRep_add_ne_bot_and_sub_mem_closure
    hM.1.1 hN.1.1 hM.2.2.1 hM.2.2.2 hN.2.2.1 hN.2.2.2
  obtain ⟨T', R, hT', ⟨e⟩⟩ := exists_iso_prod_of_greatest C ζ hC (M ⊗ N)
    (isTilting_tensorObj_of_isFiniteType C ζ hC hM.1 hN.1) (x + y) h1 h2
  obtain ⟨e'⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hC hT' hT
  exact ⟨R, ⟨e ≪≫ Hopf.FDRep.prodIso e' (Iso.refl R)⟩⟩

end Tilting
