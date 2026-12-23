/-
A maximal Weyl factor of a tilting module gives an indecomposable direct summand.
-/
import Canon.Lemmas.Hopf.RepIso
import Canon.Lemmas.RootSystem.WeylMultiplicityCount
import Canon.Lemmas.Tilting.Character.Filtration
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.General.Summand
import Canon.Lemmas.Tilting.Linkage.Block
import Canon.Lemmas.Tilting.Spine.WeylFactors
import Canon.Lemmas.Tilting.TiltingIso

/-!
# A maximal Weyl factor of a tilting module gives a direct summand

Let `M` be a tilting module of the restricted quantum group of a Cartan datum of finite type.
Its Weyl factors are the dominant weights `κ` whose Weyl character has a nonzero multiplicity
in the formal character of `M`.  A tilting module is a direct sum of indecomposable tilting
modules, the factors of a direct sum are those of the summands, and the factors of an
indecomposable tilting module of highest weight `ν` lie below `ν`, which is one of them.  So a
factor `x` of `M` that is maximal among the factors of `M` comes from a summand of highest
weight `x`.  Maximality is only needed among the factors related to `x` by a relation that
relates every factor of an indecomposable tilting module to its highest weight, such as the
linkage of weights at a root of unity.

## Main results

* `Tilting.exists_iso_prod_of_forall_weylMultiplicity_character`: the statement above, for a
  relation `L` on the weights.
* `Tilting.exists_iso_prod_of_weylMultiplicity_character_ne_zero`: at `ζ = s ^ D`, with `D`
  the determinant of the Cartan matrix, a Weyl factor `x` of a tilting module `M` that is
  maximal among the factors of `M` linked to `x` gives a summand of `M` of highest weight `x`
  (Sawin, Lemma 10 (a)).
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- **A maximal factor gives a summand.**  Let the multiplicities of the Weyl characters in the
characters of the tilting modules be nonnegative, and let `L` be a relation on the weights such
that every Weyl factor `κ` of an indecomposable tilting module of highest weight `ν` is related
to `ν` and lies below `ν`, `ν` being itself a factor.  If the Weyl module of `x` is a factor of
a tilting module `M`, and no factor `κ` of `M` with `L x κ` lies above `x`, then the
indecomposable tilting module of highest weight `x` is a direct summand of `M`. -/
theorem exists_iso_prod_of_forall_weylMultiplicity_character (hC : C.IsFiniteType)
    (hnn : ∀ N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ), isTilting C ζ N →
      ∀ κ, 0 ≤ C.weylMultiplicity (RestrictedUq.character N.ρ) κ)
    (L : (I → ℤ) → (I → ℤ) → Prop)
    (hind : ∀ (ν : I → ℤ) (N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)),
      IsIndecomposableTilting C ζ ν N →
        C.weylMultiplicity (RestrictedUq.character N.ρ) ν ≠ 0 ∧
        ∀ κ, C.weylMultiplicity (RestrictedUq.character N.ρ) κ ≠ 0 →
          L κ ν ∧ ν - κ ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M)
    {x : I → ℤ} (hx : C.weylMultiplicity (RestrictedUq.character M.ρ) x ≠ 0)
    (hmax : ∀ κ, C.weylMultiplicity (RestrictedUq.character M.ρ) κ ≠ 0 → L x κ →
      κ - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → κ = x) :
    ∃ T R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      IsIndecomposableTilting C ζ x T ∧ Nonempty (M ≅ Hopf.FDRep.prod T R) := by
  revert hx hmax
  refine isTilting_induction_of_isFiniteType C ζ hC
    (fun M => isTilting C ζ M →
      C.weylMultiplicity (RestrictedUq.character M.ρ) x ≠ 0 →
      (∀ κ, C.weylMultiplicity (RestrictedUq.character M.ρ) κ ≠ 0 → L x κ →
        κ - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → κ = x) →
      ∃ T R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
        IsIndecomposableTilting C ζ x T ∧ Nonempty (M ≅ Hopf.FDRep.prod T R))
    ?_ ?_ ?_ ?_ M hM hM
  · -- the zero modules have no factors
    intro M hs _ hx _
    rw [RestrictedUq.character_eq_zero_of_subsingleton, C.weylMultiplicity_zero] at hx
    exact absurd rfl hx
  · -- an indecomposable module of which `x` is a maximal factor has the highest weight `x`
    intro ν M hν _ hx hmax
    obtain ⟨hνν, hfac⟩ := hind ν M hν
    obtain ⟨hL, hle⟩ := hfac x hx
    obtain rfl : ν = x := hmax ν hνν hL hle
    exact ⟨M, Hopf.FDRep.zeroRep k _, hν, ⟨(Hopf.FDRep.prodZeroIso M).symm⟩⟩
  · -- direct sums: `x` is a factor of one of the two summands, and it is maximal there
    intro M N ihM ihN hMN hx hmax
    obtain ⟨hM, hN⟩ := isTilting_of_prod C ζ hC hMN
    have hadd : ∀ κ, C.weylMultiplicity (RestrictedUq.character (Hopf.FDRep.prod M N).ρ) κ =
        C.weylMultiplicity (RestrictedUq.character M.ρ) κ +
          C.weylMultiplicity (RestrictedUq.character N.ρ) κ := fun κ =>
      (congrArg (C.weylMultiplicity · κ) (RestrictedUq.character_prodRep M.ρ N.ρ)).trans
        (C.weylMultiplicity_add _ _ κ)
    have hM0 := hnn M hM
    have hN0 := hnn N hN
    by_cases hxM : C.weylMultiplicity (RestrictedUq.character M.ρ) x = 0
    · have hxN : C.weylMultiplicity (RestrictedUq.character N.ρ) x ≠ 0 := fun h0 =>
        hx (by rw [hadd, hxM, h0, add_zero])
      obtain ⟨T, R, hT, ⟨e⟩⟩ := ihN hN hxN fun κ hκ => hmax κ (by
        rw [hadd]
        have h1 := hM0 κ
        have h2 := lt_of_le_of_ne (hN0 κ) (Ne.symm hκ)
        omega)
      exact ⟨T, Hopf.FDRep.prod R M, hT,
        ⟨Hopf.FDRep.prodCommIso M N ≪≫ Hopf.FDRep.prodIso e (Iso.refl M) ≪≫
          Hopf.FDRep.prodAssocIso T R M⟩⟩
    · obtain ⟨T, R, hT, ⟨e⟩⟩ := ihM hM hxM fun κ hκ => hmax κ (by
        rw [hadd]
        have h1 := hN0 κ
        have h2 := lt_of_le_of_ne (hM0 κ) (Ne.symm hκ)
        omega)
      exact ⟨T, Hopf.FDRep.prod R N, hT,
        ⟨Hopf.FDRep.prodIso e (Iso.refl N) ≪≫ Hopf.FDRep.prodAssocIso T R N⟩⟩
  · -- isomorphic modules have the same factors
    rintro M N ⟨e⟩ ih hN hx hmax
    have hch : RestrictedUq.character M.ρ = RestrictedUq.character N.ρ :=
      RestrictedUq.character_eq_of_isRepHom (Hopf.FDRep.linearEquivOfIso e)
        (Hopf.FDRep.isRepHom_linearEquivOfIso e)
    rw [← hch] at hx
    obtain ⟨T, R, hT, ⟨e'⟩⟩ := ih (isTilting_of_iso C ζ e.symm hN) hx fun κ hκ =>
      hmax κ (by rwa [← hch])
    exact ⟨T, R, hT, ⟨e.symm ≪≫ e'⟩⟩

variable [DecidableEq I] (s : kˣ)

/-- **Sawin, Lemma 10 (a).**  If the Weyl module of `x` is a factor of a tilting module `M`,
and no factor of `M` linked to `x` has a highest weight above `x`, then the indecomposable
tilting module of highest weight `x` is a direct summand of `M`. -/
theorem exists_iso_prod_of_weylMultiplicity_character_ne_zero (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : isTilting C (s ^ C.index) M) {x : I → ℤ}
    (hx : C.weylMultiplicity (RestrictedUq.character M.ρ) x ≠ 0)
    (hmax : ∀ κ, C.weylMultiplicity (RestrictedUq.character M.ρ) κ ≠ 0 →
      C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x κ →
      κ - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → κ = x) :
    ∃ T R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)),
      IsIndecomposableTilting C (s ^ C.index) x T ∧
        Nonempty (M ≅ Hopf.FDRep.prod T R) :=
  exists_iso_prod_of_forall_weylMultiplicity_character C (s ^ C.index) hC
    (fun _ hN => weylMultiplicity_character_nonneg C (s ^ C.index) hC hN)
    (C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)))
    (fun _ _ hN =>
      have h := weylMultiplicity_character_of_isIndecomposableTilting C (s ^ C.index) hC hN
      ⟨fun h0 => one_ne_zero (h.1.symm.trans h0), fun κ hκ =>
        ⟨(isLinkedAt_of_weylMultiplicity_character_ne_zero C s hC hN hκ).symm,
          (h.2 κ hκ).2⟩⟩)
    hM hx hmax

end Tilting
