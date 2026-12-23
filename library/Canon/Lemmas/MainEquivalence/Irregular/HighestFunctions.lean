/-
Functions on a group that are invariant under the unipotent radical.
-/
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Canon.Lemmas.MainEquivalence.Irregular.FunctionRep

/-!
# Functions of a dominant weight

The functions on a connected reductive group that are invariant under the unipotent radical and of
one dominant weight have no common zero, and for a regular weight their ratios vary in the direction
of each simple root: they are the matrix coefficients of a vector of highest weight.  An ideal that
is stable under all left-invariant derivations is trivial.

## Main definition

* `HopfAlgebra.TriangularFrame.highestFunctions`: the functions of one weight.

## Main results

* `HopfAlgebra.eq_top_of_forall_leftInvariant`: ideals stable under translations.
* `HopfAlgebra.TriangularFrame.span_highestFunctions`: no common zero.
* `HopfAlgebra.TriangularFrame.span_wronskian`: ratios that vary.
-/

noncomputable section

open scoped TensorProduct
open RootPairing Coalgebra WithConv

universe u v w

namespace FDComod

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- **The matrix coefficients of a vector have no common zero** if it is not zero. -/
theorem span_range_coeffMap (M : FDComod k H) {d : ℕ} (b : Module.Basis (Fin d) k M) {v : M}
    (hv : v ≠ 0) : Ideal.span (Set.range fun i => coeffMap M (b.coord i) v) = ⊤ := by
  have hc := isComatrix_coeff M b
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra h
    exact hv (b.ext_elem fun i => by simpa using not_exists_not.1 h i)
  have hb (a) : coeffMap M (b.coord a) v = ∑ j, b.repr v j • coeff M b a j := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, coeffMap_apply, coact_basis, map_sum, map_sum]
    simp [Finsupp.single_apply]
  have key : ∑ a, HopfAlgebraStruct.antipode k (coeff M b i a) * coeffMap M (b.coord a) v =
      algebraMap k H (b.repr v i) := by
    simp only [hb, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_smul_comm, ← Finset.smul_sum, hc.sum_antipode_mul]
    simp [Algebra.algebraMap_eq_smul_one]
  exact Ideal.eq_top_of_isUnit_mem _ (key ▸ Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨_, rfl⟩)) ((isUnit_iff_ne_zero.2 hi).map (algebraMap k H))

end FDComod

namespace HopfAlgebra

open PointDerivation (leftInvariant)

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- Only trivial ideals are stable under all right translations. -/
theorem eq_top_of_isStable {I : Ideal H} (hI : I ≠ ⊥)
    (hs : (RightComodule.self k H).IsStable (I.restrictScalars k)) : I = ⊤ := by
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k h0
  set c := (RightComodule.self k H).convAction (toConv ψ) a with hc
  have hmem : c ∈ I := hs.convAction_mem (toConv ψ) ha
  have hcounit : counit (R := k) c = ψ a := by
    rw [hc, RightComodule.convAction_apply]
    refine (FDComod.apply_rid_lTensor _ _ _).trans (congrArg ψ ?_)
    exact (congrArg _ (rTensor_counit_comul a)).trans (one_smul k a)
  obtain ⟨y, hy⟩ := hs c hmem
  have key : ∀ z : (I.restrictScalars k) ⊗[k] H,
      LinearMap.mul' k H ((antipode k (A := H)).lTensor H
        ((I.restrictScalars k).subtype.rTensor H z)) ∈ I := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x b => simpa using I.mul_mem_right _ x.2
    | add x y hx hy => simpa only [map_add] using I.add_mem hx hy
  have h1 := key y
  rw [hy] at h1
  have h2 : LinearMap.mul' k H ((antipode k (A := H)).lTensor H (comul (R := k) c)) =
      algebraMap k H (ψ a) := by
    rw [← hcounit]
    exact mul_antipode_lTensor_comul_apply c
  exact Ideal.eq_top_of_isUnit_mem _ (h2 ▸ h1) ((isUnit_iff_ne_zero.2 hψ).map (algebraMap k H))

/-- **Only trivial ideals are stable under all left-invariant derivations** of a connected group. -/
theorem eq_top_of_forall_leftInvariant [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {I : Ideal H} (hI : I ≠ ⊥)
    (hs : ∀ ξ : PointDerivation k H, ∀ a ∈ I, leftInvariant ξ a ∈ I) : I = ⊤ :=
  eq_top_of_isStable hI ((RightComodule.isStable_iff_forall_lieAction _ _).2 hs)

namespace TriangularFrame

variable [CharZero k] {X ι Y : Type*} [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} (F : TriangularFrame φ b)

/-- The functions of one weight that are invariant under the unipotent radical. -/
def highestFunctions (χ : X) : Submodule k H :=
  F.functionRep.wt χ ⊓ ⨅ i, LinearMap.ker (F.functionRep.e i)

theorem coeffMap_mem_highestFunctions {M : FDComod k H} {χ : X} {v : M}
    (hv : (F.weightRep M).IsSingular χ v) (η : M →ₗ[k] k) :
    FDComod.coeffMap M η v ∈ F.highestFunctions χ := by
  refine ⟨coeffMap_mem_functionWeight M η hv.mem, Submodule.mem_iInf _ |>.2 fun i => ?_⟩
  refine (leftInvariant_coeffMap M η (F.e i) v).trans ?_
  rw [show M.lieAction (F.e i) v = 0 from hv.e_eq_zero i, map_zero]

variable [Fintype ι] [P.IsReduced]

/-- **The invariant functions of a dominant weight have no common zero.** -/
theorem span_highestFunctions {χ : X} (hχ : ∀ i ∈ b.support, 0 ≤ P.coroot' i χ) :
    Ideal.span (F.highestFunctions χ : Set H) = ⊤ := by
  obtain ⟨M, v, hv, hv0⟩ := isHighest_of_dominant (F := F) hχ
  rw [eq_top_iff, ← FDComod.span_range_coeffMap M (Module.finBasis k M) hv0]
  refine Ideal.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact F.coeffMap_mem_highestFunctions hv _

/-- For a regular dominant weight **the ratios of invariant functions vary** in the direction of
each simple root. -/
theorem span_wronskian {χ : X} (hχ : ∀ i ∈ b.support, 0 < P.coroot' i χ) (i : b.support) :
    Ideal.span {x | ∃ a ∈ F.highestFunctions χ, ∃ c ∈ F.highestFunctions χ,
      x = a * F.functionRep.f i c - c * F.functionRep.f i a} = ⊤ := by
  obtain ⟨M, v, hv, hv0⟩ := isHighest_of_dominant (F := F) fun i hi => (hχ i hi).le
  set w : M := (F.weightRep M).f i v with hw
  have hew : (F.weightRep M).e i w = ((P.coroot' i χ : ℤ) : k) • v := by
    have h := (F.weightRep M).comm i i χ v hv.mem
    rwa [hv.e_eq_zero, map_zero, sub_zero, if_pos rfl] at h
  have hχ0 : ((P.coroot' i χ : ℤ) : k) ≠ 0 := Int.cast_ne_zero.2 (hχ i i.2).ne'
  have hw0 : w ≠ 0 := fun h => by
    rw [h, map_zero, eq_comm, smul_eq_zero] at hew
    exact hew.elim hχ0 hv0
  have hvw : v ∉ k ∙ w := fun h => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have h' := congrArg ((F.weightRep M).e i) hc
    rw [map_smul, hew, hv.e_eq_zero, smul_smul, smul_eq_zero] at h'
    rcases h' with h' | h'
    · rcases mul_eq_zero.1 h' with rfl | h'
      · exact hv0 (by rw [← hc, zero_smul])
      · exact hχ0 h'
    · exact hv0 h'
  let t : M.tensorObj M := (v ⊗ₜ[k] w - w ⊗ₜ[k] v : M.carrier ⊗[k] M.carrier)
  have ht : t ≠ 0 := fun h => by
    obtain ⟨c, hc, hcw⟩ := Submodule.exists_le_ker_of_notMem hvw
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero k hw0
    have h' := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map c d) h
    rw [map_zero] at h'
    have h0 : c w = 0 := hcw (Submodule.mem_span_singleton_self w)
    refine mul_ne_zero hc hd (Eq.trans ?_ h')
    simp [t, h0]
  let m := Module.finBasis k M
  let n := (m.tensorProduct m).reindex finProdFinEquiv
  rw [eq_top_iff, ← FDComod.span_range_coeffMap (M.tensorObj M) n ht]
  refine Ideal.span_mono ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hn : n.coord (finProdFinEquiv (p, q)) =
      LinearMap.mul' k k ∘ₗ TensorProduct.map (m.coord p) (m.coord q) := by
    refine TensorProduct.ext' fun x y => ?_
    simp [n, mul_comm]
  refine ⟨_, F.coeffMap_mem_highestFunctions hv (m.coord p), _,
    F.coeffMap_mem_highestFunctions hv (m.coord q), ?_⟩
  have hf (η : M →ₗ[k] k) : F.functionRep.f i (FDComod.coeffMap M η v) = FDComod.coeffMap M η w :=
    leftInvariant_coeffMap M η (F.f i) v
  change FDComod.coeffMap (M.tensorObj M) (n.coord _) t = _
  rw [hf, hf, hn, mul_comm (FDComod.coeffMap M (m.coord q) v), ← FDComod.coeffMap_tensor,
    ← FDComod.coeffMap_tensor]
  exact map_sub _ _ _

end TriangularFrame

end HopfAlgebra
