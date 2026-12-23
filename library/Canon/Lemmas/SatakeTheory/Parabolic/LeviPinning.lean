import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Radical
import Canon.Lemmas.SatakeTheory.Parabolic.Levi
import Canon.Lemmas.SatakeTheory.Parabolic.Restrict

/-!
# The Borel subgroup and the pinning of a Levi subgroup

Let `G` be a connected reductive group with a Borel subgroup `B` and a maximal torus `T` in it.  The
centraliser `M` of a cocharacter `l` of `T` is reductive with the Borel subgroup `B ∩ M` and the
maximal torus `T`, and its positive roots are the positive roots on which `l` vanishes.  For
dominant `l` its simple roots are simple roots of `G`, so a pinning of `G` gives one of `M`.

## Main results

* `SatakeTheory.Parabolic.leviBorelTorus`: the Borel subgroup, torus and radical of `M`.
* `SatakeTheory.Parabolic.leviPinning`: the pinning of `M`.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra RootPairing WithConv

namespace SatakeTheory.Parabolic

section Restrict

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

/-- Actions that agree on points are equal. -/
theorem characterAction_ext {T T' : CharacterAction k H X}
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (t : Multiplicative X →* R) (g : Points k H R),
      T.act t g = T'.act t g) : T = T' := by
  cases T
  cases T'
  congr
  funext R _ _ t g
  exact h R t g

variable (φ : H →ₐc[k] AddMonoidAlgebra k X) (l m : X →+ ℤ)

/-- Conjugation by the torus on a Levi subgroup. -/
theorem restrictAction_innerAction :
    restrictAction (isStable_fixedIdeal (innerAction φ) l) = innerAction (leviTorus φ l) :=
  characterAction_ext fun _ _ _ t g => subgroupPoints_injective _ (by
    refine (subgroupPoints_restrictPoint (isStable_fixedIdeal (innerAction φ) l) t g).trans ?_
    change _ = subgroupPoints _ (_ * _ * _)
    rw [map_mul, map_mul, map_inv]
    rfl)

/-- The attractor of a second cocharacter in a Levi subgroup. -/
theorem map_attractorIdeal :
    (attractorIdeal (innerAction φ) m).map (Ideal.Quotient.mk (fixedIdeal (innerAction φ) l)) =
      attractorIdeal (innerAction (leviTorus φ l)) m := by
  rw [← restrictAction_innerAction, attractorIdeal_restrictAction]

/-- The points of a Levi subgroup with limit `1` under a second cocharacter. -/
theorem map_unipotentIdeal :
    (unipotentIdeal (innerAction φ) m).map (Ideal.Quotient.mk (fixedIdeal (innerAction φ) l)) =
      unipotentIdeal (innerAction (leviTorus φ l)) m := by
  rw [← restrictAction_innerAction, unipotentIdeal_restrictAction]

end Restrict

section Decomposition

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type*} {Y : Type u} [Finite ι] [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R) {m : X →+ ℤ} {b : R.Base}

/-- The points with limit `1` under a cocharacter that is positive exactly on the positive roots
form the unipotent radical of the Borel subgroup. -/
theorem unipotentIdeal_eq_radicalIdeal (hm : ∀ i, b.IsPos i ↔ 0 < m (R.root i)) :
    unipotentIdeal (innerAction φ) m = F.radicalIdeal b := by
  rw [eq_generatedIdeal_idealLie (k := k) (unipotentIdeal (innerAction φ) m),
    toSubmodule_idealLie_unipotent F]
  simp only [← hm]

end Decomposition

section Borel

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (P : BorelTorus k H X)

include hH in
/-- A root decomposition for the Borel subgroup with its torus, and one for a Levi subgroup with the
intersections as Borel subgroup and radical. -/
theorem exists_leviDecomposition (l : X →+ ℤ) :
    ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (Module.Dual ℤ X)) (_ : R.IsReduced)
      (F : RootDecomposition P.torus R) (b : R.Base) (c : (leviDatum R l).Base),
      P.borel = F.borelIdeal b ∧ (∀ i, c.IsPos i ↔ b.IsPos i.1) ∧
      P.borel.map (Ideal.Quotient.mk (fixedIdeal (innerAction P.torus) l)) =
        (leviDecomposition F l).borelIdeal c ∧
      P.radical.map (Ideal.Quotient.mk (fixedIdeal (innerAction P.torus) l)) =
        (leviDecomposition F l).radicalIdeal c := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have hrad : P.radical = F.radicalIdeal b :=
    P.isUnipotentRadical.unique (by rw [hb]; exact F.isUnipotentRadical b)
  obtain ⟨c, hc⟩ := exists_leviBase R l b
  obtain ⟨m, hm⟩ := exists_regular b
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  refine ⟨ι, inferInstance, R, inferInstance, F, b, c, hb, hc, ?_, ?_⟩
  · have hm' : ∀ i, b.IsPos i ↔ 0 ≤ m (R.root i) := fun i => by
      have := hm i
      rw [this.1]
      omega
    rw [hb, ← attractorIdeal_eq_borelIdeal F m hm', map_attractorIdeal]
    exact attractorIdeal_eq_borelIdeal (leviDecomposition F l) m fun i => (hc i).trans (hm' i.1)
  · rw [hrad, ← unipotentIdeal_eq_radicalIdeal F fun i => (hm i).1, map_unipotentIdeal]
    exact unipotentIdeal_eq_radicalIdeal (leviDecomposition F l) fun i => (hc i).trans (hm i.1).1

/-- The Borel subgroup, torus and radical of the centraliser of a cocharacter: the torus and the
intersections with the Borel subgroup and its radical. -/
def leviBorelTorus (l : X →+ ℤ) : BorelTorus k (H ⧸ fixedIdeal (innerAction P.torus) l) X where
  borel := P.borel.map (Ideal.Quotient.mk (fixedIdeal (innerAction P.torus) l))
  torus := leviTorus P.torus l
  radical := P.radical.map (Ideal.Quotient.mk (fixedIdeal (innerAction P.torus) l))
  torus_surjective x := by
    obtain ⟨a, rfl⟩ := P.torus_surjective x
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  borel_le_ker_torus := Ideal.map_le_iff_le_comap.2 P.borel_le_ker_torus
  isBorel := by
    have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
      .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
    obtain ⟨ι, _, R, _, F, b, c, -, -, h, -⟩ := exists_leviDecomposition hH P l
    exact h ▸ (leviDecomposition F l).isBorel c
  isMaximalTorus := by
    have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
      .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
    obtain ⟨ι, _, R, _, F, -⟩ := exists_leviDecomposition hH P l
    exact (leviDecomposition F l).minimal_isTorus_ker
  isUnipotentRadical := by
    have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
      .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
    obtain ⟨ι, _, R, _, F, b, c, -, -, h, h'⟩ := exists_leviDecomposition hH P l
    rw [h, h']
    exact (leviDecomposition F l).isUnipotentRadical c

/-- The positive roots of a Levi subgroup. -/
theorem positiveRoots_leviBorelTorus (l : X →+ ℤ) :
    (leviBorelTorus hH P l).positiveRoots = {α ∈ P.positiveRoots | l α = 0} := by
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨ι, _, R, _, F, b, c, hb, hc, h, -⟩ := exists_leviDecomposition hH P l
  have h1 := F.positiveRoots_eq hb
  have h2 := RootDecomposition.positiveRoots_eq (P := leviBorelTorus hH P l)
    (leviDecomposition F l) h
  rw [h1, h2]
  ext α
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i.1, (hc i).1 hi, rfl⟩, i.2⟩
  · rintro ⟨⟨i, hi, rfl⟩, h0⟩
    exact ⟨⟨i, h0⟩, (hc _).2 hi, rfl⟩

/-- The simple roots of the Levi subgroup of a dominant cocharacter. -/
theorem simpleRoots_leviBorelTorus {l : X →+ ℤ} (hl : P.IsDominant l) :
    (leviBorelTorus hH P l).simpleRoots = {α ∈ P.simpleRoots | l α = 0} := by
  ext α
  simp only [BorelTorus.simpleRoots, positiveRoots_leviBorelTorus, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨h, h0⟩, hα⟩ => ⟨⟨h, fun β hβ γ hγ hs => ?_⟩, h0⟩,
    fun ⟨⟨h, hα⟩, h0⟩ => ⟨⟨h, h0⟩, fun β hβ γ hγ => hα β hβ.1 γ hγ.1⟩⟩
  have hβ0 := hl β hβ
  have hγ0 := hl γ hγ
  have hs0 : l β + l γ = 0 := by rw [← map_add, hs, h0]
  exact hα β ⟨hβ, by omega⟩ γ ⟨hγ, by omega⟩ hs

/-- A weight vector of the Lie algebra whose weight vanishes on a cocharacter is tangent to its
centraliser. -/
theorem exists_map_eq_of_mem_weightSpace {l : X →+ ℤ} {α : X} (hα : l α = 0)
    {ξ : PointDerivation k H} (hξ : ξ ∈ P.weightSpace α) :
    ∃ η ∈ (leviBorelTorus hH P l).weightSpace α, PointDerivation.map
      (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) l)) η = ξ := by
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have hw := P.mem_weightSpace_iff_forall_lie.1 hξ
  obtain ⟨η, rfl⟩ := exists_map_mkBialgHom_eq (fixedIdeal (innerAction P.torus) l)
    ((mem_idealLie_fixedIdeal (innerAction P.torus) l).2 fun x hx a ha =>
      toForm_eq_zero_of_weight hw (by rintro rfl; exact hx hα) ha)
  refine ⟨η, (leviBorelTorus hH P l).mem_weightSpace_iff_forall_lie.2 fun m =>
    map_mkBialgHom_injective _ ?_, rfl⟩
  rw [LieHom.map_lie, map_smul]
  exact hw m

end Borel

section Pinning

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (P : Pinning k H X) {l : X →+ ℤ} (hl : P.IsDominant l)

open Classical in
/-- The pinning of the Levi subgroup of a dominant cocharacter: its simple roots are simple roots of
the whole group, with the same vectors. -/
def leviPinning : Pinning k (H ⧸ fixedIdeal (innerAction P.torus) l) X where
  __ := leviBorelTorus hH P.toBorelTorus l
  rootVector α := if h : l α = 0 then
    (exists_map_eq_of_mem_weightSpace hH P.toBorelTorus h (P.rootVector_mem α)).choose else 0
  rootVector_mem α := by
    split_ifs with h
    · exact (exists_map_eq_of_mem_weightSpace hH P.toBorelTorus h
        (P.rootVector_mem α)).choose_spec.1
    · exact zero_mem _
  rootVector_ne_zero_iff α := by
    have hs : α ∈ (leviBorelTorus hH P.toBorelTorus l).simpleRoots ↔
        α ∈ P.simpleRoots ∧ l α = 0 := by rw [simpleRoots_leviBorelTorus hH _ hl]; rfl
    refine Iff.trans ?_ hs.symm
    rw [← P.rootVector_ne_zero_iff]
    split_ifs with h
    · have h' := (exists_map_eq_of_mem_weightSpace hH P.toBorelTorus h
        (P.rootVector_mem α)).choose_spec.2
      refine Iff.trans ?_ ((and_iff_left h).trans (not_congr (Eq.congr_left h'.symm))).symm
      exact not_congr ((map_mkBialgHom_injective _).eq_iff' (map_zero _)).symm
    · simp [h]

/-- The root vectors of a Levi subgroup, in the whole group. -/
theorem map_rootVector_leviPinning {α : X} (hα : l α = 0) :
    PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) l)) ((leviPinning hH P hl).rootVector α) =
        P.rootVector α := by
  change PointDerivation.map _ (dite _ _ _) = _
  rw [dif_pos hα]
  exact (exists_map_eq_of_mem_weightSpace hH P.toBorelTorus hα (P.rootVector_mem α)).choose_spec.2

end Pinning

end SatakeTheory.Parabolic
