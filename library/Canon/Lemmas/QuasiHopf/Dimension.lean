/-
The fusion category of representations of a quasi-bialgebra that is a product of matrix
algebras: rank, Frobenius–Perron dimensions, and the image of the regular representation
under a tensor equivalence.
-/
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.QuasiHopf.Regular
import Canon.Lemmas.QuasiHopf.Rigid
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.FusionSystem

/-!
# Dimensions in the category of representations of a quasi-bialgebra

Let `Q` be a quasi-bialgebra on an algebra `H` over a field `k` and `Hopf.QuasiBialgebra.Rep Q`
its monoidal category of finite-dimensional representations.

* `Hopf.QuasiBialgebra.Rep.isFusion`, `Hopf.QuasiBialgebra.Rep.rank_eq`: if `Q` is a quasi-Hopf
  algebra and `H` is, as an algebra, a product of `N` matrix algebras of positive sizes, then
  `Rep Q` is a fusion category, of rank `N`.
* `Hopf.QuasiBialgebra.Rep.FPdim_eq_finrank`: when `Rep Q` is a fusion category the
  Frobenius–Perron dimension of a representation is the dimension of its space: the dimension
  is a character of the Grothendieck ring (`Hopf.QuasiBialgebra.Rep.dimHom`) that is
  non-negative on simple objects. The forgetful functor to vector spaces is not monoidal, the
  associativity constraint being the action of the associator, but the dimension only needs
  the spaces of tensor products.
* `Hopf.QuasiBialgebra.Rep.FPdimCat_eq`, `Hopf.QuasiBialgebra.Rep.exists_int_FPdimCat_eq`: the
  Frobenius–Perron dimension of `Rep Q` is the sum of the squares of the sizes of the matrix
  algebras, an integer.
* `Hopf.QuasiBialgebra.Rep.finrank_map_obj`, `Hopf.QuasiBialgebra.Rep.nonempty_iso_map_regular`:
  a tensor functor between such categories preserves the dimensions of the spaces, and a
  tensor equivalence sends the regular representation to the regular representation, up to
  isomorphism.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- In a locally finite semisimple linear category, a function on objects that is invariant
under isomorphism and additive on binary biproducts is additive on short exact sequences. -/
theorem map_shortExact_of_map_bicone (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] {M : Type*} [Add M]
    (φ : C → M) (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → φ X = φ Y)
    (hadd : ∀ (X Y : C) (b : BinaryBicone X Y), b.IsBilimit → φ b.pt = φ X + φ Y)
    (S : ShortComplex C) (hS : S.ShortExact) : φ S.X₂ = φ S.X₁ + φ S.X₃ := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact CategoryTheory.Semisimple.map_shortExact_of_map_biprod
    (fun X => IsSemisimple.isSemisimpleObject X) φ hiso
    (fun X Y => hadd X Y _ (BinaryBiproduct.isBilimit X Y)) S hS

end TensorCat

namespace Hopf

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace QuasiBialgebra

namespace Rep

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] (Q : QuasiBialgebra k H)

instance instHasFiniteBiproducts : HasFiniteBiproducts (Rep Q) :=
  inferInstanceAs (HasFiniteBiproducts (FDRep k H))

section Blocks

variable {N : ℕ} {d : Fin N → ℕ}
  (e : H ≃ₐ[k] ∀ j : Fin N, Matrix (Fin (d j)) (Fin (d j)) k) (hd : ∀ j, 0 < d j)

variable {Q} in
include e in
/-- The representations of a quasi-Hopf algebra that is, as an algebra, a product of matrix
algebras of positive sizes form a fusion category. -/
theorem isFusion (hQ : Q.IsQuasiHopf) (hd : ∀ j, 0 < d j) : IsFusion k (Rep Q) :=
  SemisimpleAbelian.isFusion_of_split_family (C := Rep Q) k (FDRep.block e)
    (FDRep.block_end_eq_smul e) (fun _ _ h f => FDRep.block_hom_eq_zero e h f)
    (FDRep.exists_bicone_block e hd) (nonempty_rigidCategory hQ) inferInstance inferInstance
    bijective_algebraMap_end_unit

include e hd in
/-- The representations of a quasi-bialgebra that is, as an algebra, a product of `N` matrix
algebras of positive sizes have `N` isomorphism classes of simple objects. -/
theorem rank_eq : rank (Rep Q) = N :=
  FDRep.rank_eq e hd

end Blocks

section Dimension

variable {Q} in
/-- Isomorphic representations of a quasi-bialgebra have the same dimension. -/
theorem finrank_eq_of_iso {M N : Rep Q} (φ : M ≅ N) :
    Module.finrank k (FDRep.V (k := k) (A := H) M) =
      Module.finrank k (FDRep.V (k := k) (A := H) N) :=
  FDRep.finrank_eq_of_iso (A := H) φ

variable {Q} in
/-- The dimension of a biproduct of two representations of a quasi-bialgebra is the sum of
the dimensions. -/
theorem finrank_of_isBilimit {M N : Rep Q} (b : BinaryBicone M N) (hb : b.IsBilimit) :
    Module.finrank k (FDRep.V (k := k) (A := H) b.pt) =
      Module.finrank k (FDRep.V (k := k) (A := H) M) +
        Module.finrank k (FDRep.V (k := k) (A := H) N) :=
  FDRep.finrank_of_isBilimit (A := H) b hb

/-- The dimension of the underlying space, as a multiplicative map from the monoid of
isomorphism classes of representations of a quasi-bialgebra to the integers. -/
noncomputable def finrankMonoidHom : Skeleton (Rep Q) →* ℤ where
  toFun g := (Module.finrank k (FDRep.V (k := k) (A := H) ((fromSkeleton (Rep Q)).obj g)) : ℤ)
  map_one' := by
    rw [Skeleton.one_eq, finrank_eq_of_iso (fromSkeletonToSkeletonIso (𝟙_ (Rep Q)))]
    exact congrArg Nat.cast (Module.finrank_self k)
  map_mul' X Y := by
    rw [Skeleton.mul_eq, finrank_eq_of_iso (fromSkeletonToSkeletonIso _), ← Nat.cast_mul]
    exact congrArg Nat.cast (Module.finrank_tensorProduct (R := k) (S := k))

/-- The value of the dimension map on the class of a representation. -/
theorem finrankMonoidHom_toSkeleton (M : Rep Q) :
    finrankMonoidHom Q (toSkeleton M) = Module.finrank k (FDRep.V (k := k) (A := H) M) :=
  congrArg Nat.cast (finrank_eq_of_iso (fromSkeletonToSkeletonIso M))

variable [IsFusion k (Rep Q)]

/-- The character of the Grothendieck ring of the representations of a quasi-bialgebra that
sends the class of a representation to the dimension of its space. -/
noncomputable def dimHom : GrothendieckRing (Rep Q) →+* ℤ :=
  GrothendieckRing.liftRingHom (finrankMonoidHom Q) fun S hS => by
    rw [finrankMonoidHom_toSkeleton, finrankMonoidHom_toSkeleton, finrankMonoidHom_toSkeleton,
      ← Nat.cast_add]
    exact congrArg Nat.cast (map_shortExact_of_map_bicone k
      (fun M : Rep Q => Module.finrank k (FDRep.V (k := k) (A := H) M))
      (fun X Y ⟨φ⟩ => finrank_eq_of_iso φ) (fun X Y b hb => finrank_of_isBilimit b hb) S hS)

/-- The dimension character sends the class of a representation to its dimension. -/
theorem dimHom_mk (M : Rep Q) :
    dimHom Q (GrothendieckRing.mk M) = Module.finrank k (FDRep.V (k := k) (A := H) M) := by
  rw [dimHom, GrothendieckRing.liftRingHom_mk, finrankMonoidHom_toSkeleton]

/-- The Frobenius–Perron dimension of a representation of a quasi-bialgebra whose
representations form a fusion category is the dimension of its space. -/
theorem FPdim_eq_finrank (M : Rep Q) :
    FPdim M = Module.finrank k (FDRep.V (k := k) (A := H) M) := by
  rw [FrobeniusPerron.FPdim_eq_of_ringHom_nonneg k ((Int.castRingHom ℝ).comp (dimHom Q))
    (fun X _ => by
      rw [RingHom.comp_apply, dimHom_mk]
      simp) M, RingHom.comp_apply, dimHom_mk]
  simp

variable {N : ℕ} {d : Fin N → ℕ}
  (e : H ≃ₐ[k] ∀ j : Fin N, Matrix (Fin (d j)) (Fin (d j)) k) (hd : ∀ j, 0 < d j)

include e hd in
/-- The Frobenius–Perron dimension of the fusion category of representations of a
quasi-bialgebra that is, as an algebra, a product of matrix algebras of positive sizes `d j`
is the sum of the squares of the `d j`. -/
theorem FPdimCat_eq [IsAlgClosed k] : FPdimCat k (Rep Q) = ∑ j, (d j : ℝ) ^ 2 := by
  let S : Fin N → Rep Q := FDRep.block e
  have hs : ∀ j, Simple (S j) := FDRep.simple_block e hd
  have hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j := fun i j h => FDRep.eq_of_iso_block e hd h
  have hsurj : ∀ M : Rep Q, Simple M → ∃ j, Nonempty (M ≅ S j) :=
    fun M hM => @FDRep.exists_iso_block_of_simple _ _ _ _ _ _ _ e hd M hM
  rw [FPdimCat, SimpleClass.finsum_out_eq_sum_of_complete S hinj hsurj
    (fun M : Rep Q => FPdim M ^ 2)
    (fun X Y _ _ ⟨φ⟩ => by rw [FrobeniusPerron.FPdim_eq_of_iso φ])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FPdim_eq_finrank]
  exact congrArg (fun n : ℕ => (n : ℝ) ^ 2) (FDRep.finrank_block e j)

include e hd in
/-- The Frobenius–Perron dimension of the fusion category of representations of a
quasi-bialgebra that is, as an algebra, a product of matrix algebras of positive sizes is an
integer. -/
theorem exists_int_FPdimCat_eq [IsAlgClosed k] : ∃ n : ℤ, FPdimCat k (Rep Q) = n :=
  ⟨∑ j, (d j : ℤ) ^ 2, by
    rw [FPdimCat_eq Q e hd]
    push_cast
    rfl⟩

end Dimension

section Regular

variable {Q} {H' : Type v} [Ring H'] [Algebra k H'] {Q' : QuasiBialgebra k H'}
  [IsFusion k (Rep Q)] [IsFusion k (Rep Q')]

/-- A tensor functor between the fusion categories of representations of two quasi-bialgebras
preserves the dimension of the underlying spaces. -/
theorem finrank_map_obj (F : Rep Q ⥤ Rep Q') [F.Monoidal] (hF : IsTensorFunctor k F)
    (M : Rep Q) :
    Module.finrank k (FDRep.V (k := k) (A := H') (F.obj M)) =
      Module.finrank k (FDRep.V (k := k) (A := H) M) := by
  obtain ⟨_, _, _, _, _⟩ := hF
  have h := FrobeniusPerron.FPdim_map_obj k k F M
  rw [FPdim_eq_finrank, FPdim_eq_finrank] at h
  exact Nat.cast_injective h

variable [IsAlgClosed k] [Module.Finite k H] [Module.Finite k H']

/-- A tensor equivalence between the fusion categories of representations of two
finite-dimensional quasi-bialgebras over an algebraically closed field sends the regular
representation to a representation isomorphic to the regular one. -/
theorem nonempty_iso_map_regular (F : Rep Q ⥤ Rep Q') [F.Monoidal] (hF : IsTensorFunctor k F)
    [F.IsEquivalence] : Nonempty (F.obj (regular Q) ≅ regular Q') := by
  have hdim := finrank_map_obj F hF
  obtain ⟨_, _, _, _, _⟩ := hF
  have hsplit : ∀ X : Rep Q', Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
  refine nonempty_iso_of_finrank_hom_eq k fun w => ?_
  rw [finrank_hom_symm_of_split k hsplit, finrank_hom_symm_of_split k hsplit w.out,
    (homRegularEquiv w.out).finrank_eq]
  let X : Rep Q := F.objPreimage w.out
  let i : F.obj X ≅ w.out := F.objObjPreimageIso w.out
  have h1 : Module.finrank k (F.obj (regular Q) ⟶ w.out) =
      Module.finrank k (F.obj (regular Q) ⟶ F.obj X) :=
    (Linear.homCongr k (Iso.refl _) i.symm).finrank_eq
  have h2 : Module.finrank k (regular Q ⟶ X) =
      Module.finrank k (F.obj (regular Q) ⟶ F.obj X) :=
    (LinearEquiv.ofBijective (F.mapLinearMap k)
      ⟨F.map_injective, F.map_surjective⟩).finrank_eq
  rw [h1, ← h2, (homRegularEquiv X).finrank_eq, ← hdim X]
  exact finrank_eq_of_iso i

end Regular

end Rep

end QuasiBialgebra

end Hopf
