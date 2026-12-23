import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# Levi subgroups

The centraliser of a cocharacter `l` of a maximal torus `T` in a connected reductive group is a
connected reductive group with the maximal torus `T`, whose roots are the roots on which `l`
vanishes, with the same coroots.  A base of the whole root datum gives one of that of the
centraliser, with the same positive roots.

## Main results

* `SatakeTheory.Parabolic.leviDatum`: the root datum of the centraliser.
* `SatakeTheory.Parabolic.leviDecomposition`: its root decomposition.
* `SatakeTheory.Parabolic.isReductive_fixed`: it is reductive.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra RootPairing WithConv

namespace SatakeTheory.Parabolic

section Datum

variable {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] (R : RootDatum ι X Y) (l : X →+ ℤ)

/-- A reflection in a root on which `l` vanishes keeps the values of `l`. -/
theorem apply_root_reflectionPerm {i : ι} (hi : l (R.root i) = 0) (j : ι) :
    l (R.root (R.reflectionPerm i j)) = l (R.root j) := by
  rw [← R.reflectionPerm_root, map_sub, map_zsmul, hi, smul_zero, sub_zero]

/-- The root datum of the roots on which a cocharacter vanishes. -/
def leviDatum : RootDatum {i // l (R.root i) = 0} X Y where
  toLinearMap := R.toLinearMap
  root := (Function.Embedding.subtype _).trans R.root
  coroot := (Function.Embedding.subtype _).trans R.coroot
  root_coroot_two i := R.root_coroot_two i
  reflectionPerm i := (R.reflectionPerm i).subtypeEquiv fun j => by
    rw [apply_root_reflectionPerm R l i.2]
  reflectionPerm_root i j := R.reflectionPerm_root i j
  reflectionPerm_coroot i j := R.reflectionPerm_coroot i j

instance isReduced_leviDatum [R.IsReduced] : (leviDatum R l).IsReduced where
  eq_or_eq_neg i j h := IsReduced.eq_or_eq_neg (P := R) i j h

/-- A base gives one of the roots on which a cocharacter vanishes, with the same positive roots. -/
theorem exists_leviBase [Finite ι] [R.IsReduced] (b : R.Base) :
    ∃ c : (leviDatum R l).Base, ∀ i, c.IsPos i ↔ b.IsPos i.1 := by
  refine exists_base_isPos_iff (P := leviDatum R l) (S := {i | b.IsPos i.1})
    (fun i hi j hj m hm => Base.IsPos.add hi hj hm) fun i => ?_
  have h : b.IsPos (R.reflectionPerm i.1 i.1) ↔ ¬ b.IsPos i.1 := Base.IsPos.neg_iff_not b i.1
  change b.IsPos i.1 ↔ ¬ b.IsPos (R.reflectionPerm i.1 i.1)
  rw [h, not_not]

end Datum

section Quotient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (J : Ideal H) [J.IsHopfIdeal k]

/-- A tangent vector of a closed subgroup is determined by its image in the whole group. -/
theorem map_mkBialgHom_injective :
    Function.Injective (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) J)) :=
  fun ξ η h => PointDerivation.ext fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (PointDerivation.toForm k H · a) h

/-- The Lie algebra of a closed subgroup consists of the images of its tangent vectors. -/
theorem exists_map_mkBialgHom_eq {ξ : PointDerivation k H} (hξ : ξ ∈ idealLie k J) :
    ∃ η, PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) J) η = ξ := by
  refine ⟨PointDerivation.mk ((J.restrictScalars k).liftQ (PointDerivation.toForm k H ξ) hξ)
    fun a b => ?_, PointDerivation.ext fun a => rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact PointDerivation.toForm_mul ξ a b

/-- The images of the tangent vectors of a closed subgroup lie in its Lie algebra. -/
theorem map_mkBialgHom_mem (η : PointDerivation k (H ⧸ J)) :
    PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) J) η ∈ idealLie k J := by
  intro a ha
  rw [PointDerivation.toForm_map]
  exact (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero _)

end Quotient

section Torus

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ)

/-- The torus centralises its cocharacters. -/
theorem apply_eq_zero_of_mem_fixedIdeal {a : H} (ha : a ∈ fixedIdeal (innerAction φ) l) :
    φ a = 0 := by
  let g : Points k H (AddMonoidAlgebra k X) :=
    torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (AddMonoidAlgebra.of k X)
  have hg : pointHom g = (φ : H →ₐ[k] AddMonoidAlgebra k X) := by
    have h1 : AddMonoidAlgebra.lift k (AddMonoidAlgebra k X) X (AddMonoidAlgebra.of k X) =
        AlgHom.id k _ := algHom_ext_single fun x => by simp
    exact (congrArg (AlgHom.comp · (φ : H →ₐ[k] AddMonoidAlgebra k X)) h1).trans (AlgHom.id_comp _)
  have h := (forall_fixedIdeal_iff (innerAction φ) l g).2 fun b => by
    have h1 : orbit (innerAction φ) l g = pointsMap k H
        (IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) (LaurentPolynomial (AddMonoidAlgebra k X)))
          g := by
      change torusPoint _ _ * pointsMap k H _ g * (torusPoint _ _)⁻¹ = _
      rw [pointsMap_torusPoint, ← torusPoint_mul, mul_comm, torusPoint_mul, mul_inv_cancel_right]
    rw [h1]
    rfl
  have h2 := h a ha
  rw [hg] at h2
  exact h2

/-- The torus in the centraliser of a cocharacter. -/
def leviTorus : H ⧸ fixedIdeal (innerAction φ) l →ₐc[k] AddMonoidAlgebra k X :=
  quotientHom φ fun _ => apply_eq_zero_of_mem_fixedIdeal φ l

end Torus

section Decomposition

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type*}
  {Y : Type u} [Finite ι] [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)
  (l : X →+ ℤ)

omit [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X] in
/-- The vectors of the torus of the centraliser are those of the torus. -/
theorem map_torusLie_leviTorus (m : X →+ k) :
    PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) l))
      (torusLie (leviTorus φ l) m) = torusLie φ m :=
  rfl

/-- The root vectors of a Levi subgroup. -/
theorem exists_leviRootVec (i : {i // l (R.root i) = 0}) :
    ∃ η, PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction φ) l)) η = F.rootVec i := by
  refine exists_map_mkBialgHom_eq _ ?_
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_idealLie_fixed F,
    F.rootVec_mem_torusRootSpan_iff]
  exact i.2

/-- The root decomposition of the centraliser of a cocharacter. -/
def leviDecomposition : RootDecomposition (leviTorus φ l) (leviDatum R l) where
  rootVec i := (exists_leviRootVec F l i).choose
  surjective x := by
    obtain ⟨a, rfl⟩ := F.surjective x
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  rootVec_ne_zero i h := by
    have := (exists_leviRootVec F l i).choose_spec
    rw [h, map_zero] at this
    exact F.rootVec_ne_zero i this.symm
  lie_torus m i := map_mkBialgHom_injective _ (by
    rw [LieHom.map_lie, map_torusLie_leviTorus, (exists_leviRootVec F l i).choose_spec, map_smul,
      (exists_leviRootVec F l i).choose_spec]
    exact F.lie_torus m i)
  lie_neg i := map_mkBialgHom_injective _ (by
    rw [LieHom.map_lie, map_torusLie_leviTorus, (exists_leviRootVec F l _).choose_spec,
      (exists_leviRootVec F l _).choose_spec]
    exact F.lie_neg i)
  span_eq_top := eq_top_iff.2 fun η _ => by
    have hle : F.torusRootSpan {i | l (R.root i) = 0} ≤
        (LinearMap.range (torusLieHom (leviTorus φ l)) ⊔ Submodule.span k
          (Set.range fun i => (exists_leviRootVec F l i).choose)).map
            (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k)
              (fixedIdeal (innerAction φ) l))).toLinearMap := by
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨m, rfl⟩
        exact ⟨_, Submodule.mem_sup_left ⟨m, rfl⟩, rfl⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩),
          (exists_leviRootVec F l ⟨i, hi⟩).choose_spec⟩
    rw [← toSubmodule_idealLie_fixed F] at hle
    obtain ⟨w, hw, h⟩ := hle (map_mkBialgHom_mem _ η)
    rwa [← map_mkBialgHom_injective _ h]

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [R.IsReduced]

include F in
/-- **The centraliser of a cocharacter in a connected reductive group is reductive.** -/
theorem isReductive_fixed : IsReductive k (H ⧸ fixedIdeal (innerAction φ) l) := by
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction φ) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨b, -⟩ := exists_base_nonneg (R := leviDatum R l) l
  exact (leviDecomposition F l).isReductive b

end Decomposition

end SatakeTheory.Parabolic
