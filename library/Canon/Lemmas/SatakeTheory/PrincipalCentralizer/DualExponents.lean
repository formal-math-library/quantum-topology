import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.BasedRootDatum
import Canon.Lemmas.SatakeTheory.PinningPart2.DegreeBridge
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer.Exponents
import Canon.MainEquivalence.SpecialLinearDatum

/-!
# The exponents of a dual group

For a connected reductive group the part of degree `2m > 0` of the centraliser of the principal
nilpotent in the Lie algebra of the dual group has as many dimensions as the coroots of height `m`
are more than those of height `m + 1`. For a special linear group of rank `m`, which has `m + 1 - h`
coroots of height `h`, it has a basis with the degrees `2, 4, …, 2m`.

## Main results

* `SatakeTheory.finrank_principalCentralizer_dual`
* `SatakeTheory.exists_basis_principalCentralizer`
* `MainEquivalence.card_flip_height_specialLinearBase`
-/

noncomputable section

universe u

open HopfAlgebra MainEquivalence Module RootPairing

/-- An isomorphism of root pairings that matches the simple roots keeps the heights of coroots. -/
theorem RootPairing.Equiv.flip_height_indexEquiv {ι ι' M N M' N' : Type*} [Finite ι] [Finite ι']
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] {P : RootPairing ι ℤ M N}
    {P' : RootPairing ι' ℤ M' N'} {b : P.Base} {b' : P'.Base} (e : RootPairing.Equiv P P')
    (h : ∀ i, e.indexEquiv i ∈ b'.support ↔ i ∈ b.support) (i : ι) :
    b'.flip.height (e.indexEquiv i) = b.flip.height i := by
  obtain ⟨f, -, -, hf⟩ := b'.flip.exists_root_eq_sum_int (e.indexEquiv i)
  have hc (j : ι) : e.coweightMap (P'.coroot (e.indexEquiv j)) = P.coroot j :=
    (congrFun e.coroot_coweightMap _).trans (congrArg _ (e.indexEquiv.symm_apply_apply j))
  have hb (j : ι) : j ∈ b.flip.support ↔ e.indexEquiv j ∈ b'.flip.support := (h j).symm
  have hf' : P.flip.root i = ∑ j ∈ b.flip.support, f (e.indexEquiv j) • P.flip.root j := by
    refine (hc i).symm.trans ((congrArg e.coweightMap hf).trans ?_)
    rw [map_sum, Finset.sum_equiv e.indexEquiv hb fun j _ => ?_]
    rw [map_zsmul]
    exact congrArg _ (hc j).symm
  rw [b'.flip.height_eq_sum hf, b.flip.height_eq_sum hf']
  exact (Finset.sum_equiv e.indexEquiv hb fun j _ => rfl).symm

namespace MainEquivalence

/-- A functional with the value one on the simple roots gives the heights. -/
theorem height_eq_of_forall_mem_support {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Finite ι] {P : RootPairing ι ℤ M N} (b : P.Base) (l : M →+ ℤ)
    (h : ∀ i ∈ b.support, l (P.root i) = 1) (i : ι) : b.height i = l (P.root i) := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  rw [b.height_eq_sum hf, hf, map_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [map_zsmul, h j hj, smul_eq_mul, mul_one]

/-- The height of a coroot of a special linear group is the distance of its two indices. -/
theorem flip_height_specialLinearBase {m : ℕ} (p : DistinctPair (ULift.{u} (Fin (m + 1)))) :
    (specialLinearBase.{u} m).flip.height p = (p.1.2.down : ℤ) - p.1.1.down := by
  let l : sumZero (ULift.{u} (Fin (m + 1))) →+ ℤ :=
    { toFun z := -∑ i, (i.down : ℤ) * z.1 i
      map_zero' := by simp
      map_add' z w := by simp [mul_add, Finset.sum_add_distrib, add_comm] }
  have hl (a b : ULift.{u} (Fin (m + 1))) : l (coordinateDifference a b) = b.down - a.down := by
    simp [l, coordinateDifference, mul_sub, Pi.single_apply]
  rw [height_eq_of_forall_mem_support _ l]
  · exact (congrArg l (specialLinear_coroot p)).trans (hl _ _)
  · intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    refine (congrArg l (specialLinear_coroot _)).trans ((hl _ _).trans ?_)
    simp [simplePair]

open Classical in
/-- A special linear group of rank `m` has `m + 1 - h` coroots of height `h > 0`. -/
theorem card_flip_height_specialLinearBase {m h : ℕ} (hh : h ≠ 0) :
    (Finset.univ.filter fun p => (specialLinearBase.{u} m).flip.height p = h).card =
      m + 1 - h := by
  rw [← Finset.card_fin (m + 1 - h)]
  symm
  refine Finset.card_bij (fun i _ => ⟨(⟨⟨i, by omega⟩⟩, ⟨⟨i + h, by omega⟩⟩), fun e => ?_⟩)
    (fun i _ => ?_) (fun i _ i' _ e => ?_) fun p hp => ?_
  · have := congrArg (fun x => (x.down : ℕ)) e
    simp at this
    omega
  · simp [flip_height_specialLinearBase]
  · exact Fin.ext (congrArg (fun x => (x.1.1.down : ℕ)) e)
  · rw [Finset.mem_filter, flip_height_specialLinearBase] at hp
    obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, hab⟩ := p
    have hp := hp.2
    simp only at hp
    refine ⟨⟨a, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Subtype.ext (Prod.ext rfl (congrArg ULift.up (Fin.ext (by simp; omega))))

end MainEquivalence

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X} {O : Type u}
  [CommRing O] [HopfAlgebra k O] [ConnectedSpace (PrimeSpectrum O)] (hGd : IsReductive k O)
  {Pd : Pinning k O (Module.Dual ℤ X)} (hdual : P.IsDual Pd) {ι : Type u} [Fintype ι] {Y : Type u}
  [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} (hR : P.HasBasedRootDatum R b)

include hG hGd hdual hR

open Classical in
/-- **The exponents of the dual group.** The centraliser of its principal nilpotent has in degree
`2m > 0` as many dimensions as the coroots of height `m` are more than those of height `m + 1`. -/
theorem finrank_principalCentralizer_dual {m : ℕ} (hm : m ≠ 0) :
    finrank k ↥(principalCentralizer Pd ⊓
        rhoEigenspace Pd.torus (evalDegree k P.twoRho) ((2 * m : ℕ) : k)) +
        (Finset.univ.filter fun i => b.flip.height i = (m : ℤ) + 1).card =
      (Finset.univ.filter fun i => b.flip.height i = m).card := by
  obtain ⟨ι', _, R', b', hev, hR', hRd⟩ := hdual
  have := Fintype.ofFinite ι'
  have := hG.1
  have := hGd.1
  have : Algebra.FiniteType k H := inferInstance
  have : Algebra.FiniteType k O := inferInstance
  obtain ⟨e, -, he⟩ := hR.exists_equiv hR'
  have hcard (c : ℤ) : (Finset.univ.filter fun i => b.flip.height i = c).card =
      (Finset.univ.filter fun i => b'.flip.height i = c).card :=
    Finset.card_equiv e.indexEquiv fun i => by simp [e.flip_height_indexEquiv he]
  rw [hcard, hcard, ← finrank_principalCentralizer_inf hGd hRd hm,
    evalDegree_twoRho_eq_twoRhoCheckMap hG hev hR']

omit [ConnectedSpace (PrimeSpectrum H)] [Fintype ι] hG hR in
/-- The centraliser of the principal nilpotent of the dual group has the rank as its dimension. -/
theorem finrank_principalCentralizer_eq : finrank k (principalCentralizer Pd) = finrank ℤ X := by
  obtain ⟨ι', _, R', b', -, -, hRd⟩ := hdual
  have := Fintype.ofFinite ι'
  have := hGd.1
  have : Algebra.FiniteType k O := inferInstance
  rw [finrank_centralizer_principalNilpotent hGd hRd,
    finrank_eq_card_basis (Module.Free.chooseBasis ℤ X),
    finrank_eq_card_basis (Module.Free.chooseBasis ℤ X).dualBasis]

omit [Fintype ι] hR in
/-- The centraliser has a homogeneous basis, with as many vectors as the group has rank. -/
theorem exists_basis_mem_rhoEigenspace :
    ∃ (v : Basis (Fin (finrank ℤ X)) k (principalCentralizer Pd)) (a : Fin (finrank ℤ X) → ℕ),
      ∀ i, (v i).1 ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a i : k) := by
  have := hGd.1
  have : Algebra.FiniteType k O := inferInstance
  let s : Set (principalCentralizer Pd) :=
    {ξ | ∃ a : ℕ, ξ.1 ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a : k)}
  have hs : ⊤ ≤ Submodule.span k s := fun ξ _ => by
    obtain ⟨t, ζ, hζ, hsum⟩ := exists_sum_mem_principalCentralizer hG hGd hdual ξ.2
    obtain rfl : ξ = ∑ a ∈ t.attach, ⟨ζ a, (hζ a a.2).1⟩ :=
      Subtype.ext (hsum.trans (by simp [Finset.sum_attach]))
    exact sum_mem fun a _ => Submodule.subset_span ⟨a, (hζ a a.2).2⟩
  let w := Basis.ofSpan hs
  have := Module.Finite.finite_basis w
  have := Fintype.ofFinite ((linearIndepOn_empty k id).extend (Set.empty_subset s))
  let e := Fintype.equivFinOfCardEq
    ((finrank_eq_card_basis w).symm.trans (finrank_principalCentralizer_eq hGd hdual))
  choose a ha using fun i => Basis.ofSpan_subset hs ⟨e.symm i, rfl⟩
  exact ⟨w.reindex e, a, fun i => by rw [Basis.reindex_apply]; exact ha i⟩

open Classical in
/-- If a group of rank `m` has more coroots of each height from `1` to `m` than of the next height,
the centraliser has a basis with the degrees `2, 4, …, 2m`. -/
theorem exists_basis_principalCentralizer {m : ℕ} (hX : finrank ℤ X = m)
    (hb : ∀ h : ℕ, h ≠ 0 → h ≤ m →
      (Finset.univ.filter fun i => b.flip.height i = (h : ℤ) + 1).card <
        (Finset.univ.filter fun i => b.flip.height i = h).card) :
    ∃ v : Basis (Fin m) k (principalCentralizer Pd), ∀ i : Fin m, (v i).1 ∈
      rhoEigenspace Pd.torus (evalDegree k P.twoRho) ((2 * (i + 1) : ℕ) : k) := by
  have := hGd.1
  have : Algebra.FiniteType k O := inferInstance
  have hne (i : Fin m) : principalCentralizer Pd ⊓
      rhoEigenspace Pd.torus (evalDegree k P.twoRho) ((2 * (i + 1) : ℕ) : k) ≠ ⊥ := by
    intro h0
    have h := finrank_principalCentralizer_dual hG hGd hdual hR i.1.succ_ne_zero
    rw [h0, finrank_bot, zero_add] at h
    exact (hb _ i.1.succ_ne_zero i.2).ne h
  choose v hv h0 using fun i => (Submodule.ne_bot_iff _).1 (hne i)
  have hind : LinearIndependent k fun i => (⟨v i, (hv i).1⟩ : principalCentralizer Pd) :=
    .of_comp (principalCentralizer Pd).subtype (Module.End.eigenvectors_linearIndependent' _
      (fun i : Fin m => ((2 * (i + 1) : ℕ) : k)) (fun i i' h => Fin.ext (by
        have := Nat.cast_injective (R := k) h
        omega)) v fun i => ⟨(hv i).2, h0 i⟩)
  refine ⟨.mk hind (hind.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin m).trans
    (hX.symm.trans (finrank_principalCentralizer_eq hGd hdual).symm))).ge, fun i => ?_⟩
  rw [Basis.mk_apply]
  exact (hv i).2

end SatakeTheory

end
