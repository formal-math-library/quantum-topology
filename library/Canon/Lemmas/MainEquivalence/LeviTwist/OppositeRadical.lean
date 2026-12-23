import Canon.Lemmas.MainEquivalence.LeviTwist.Splitting
import Canon.Lemmas.SatakeTheory.Existence.Spinor.InvariantForm
import Canon.Lemmas.SatakeTheory.Parabolic.Inner

/-!
# The two unipotent radicals of a Levi subgroup are dual

On the Lie algebra of a reductive group there is an invariant non-degenerate form.  Weight vectors
are orthogonal unless their weights are opposite, so the form makes the unipotent radicals of a
cocharacter and of its opposite dual representations of the Levi subgroup.

## Main results

* `MainEquivalence.LeviTwist.nonempty_opposite_iso`.
-/

noncomputable section

universe u v

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic WithConv
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace MainEquivalence.LeviTwist

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The Lie algebra of a connected reductive group has an invariant non-degenerate form. -/
theorem exists_lieInvariantForm [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) :
    ∃ B : LinearMap.BilinForm k (PointDerivation k H), (∀ x, (∀ y, B x y = 0) → x = 0) ∧
      (∀ x y, B x y = B y x) ∧ ∀ x y z : PointDerivation k H, B ⁅x, y⁆ z = -B y ⁅x, z⁆ := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  refine ⟨LieModule.traceForm k (PointDerivation k H) M, fun x h => ?_,
    fun x y => LieModule.traceForm_comm k _ M x y, fun x y z => ?_⟩
  · exact hH.eq_zero_of_forall_traceForm hφ hM (fun _ =>
      hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax) h
  · rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply]

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- The Lie algebra acts on the dual of a representation by the negative transpose. -/
theorem lieAction_dual_apply (M : FDComod.{u, u} k H) (ξ : PointDerivation k H)
    (ψ : Module.Dual k M) (v : M) :
    (show Module.Dual k M from (FDComod.dual M).lieAction ξ ψ) v = -ψ (M.lieAction ξ v) := by
  have h : ∀ t : Module.Dual k M ⊗[k] H, TensorProduct.rid k _
      ((PointDerivation.toForm k H ξ).lTensor (Module.Dual k M) t) v =
        PointDerivation.toForm k H ξ (dualTensorHomEquiv k M H t v) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul ψ a => simp [mul_comm]
  refine (h _).trans ((congrArg (PointDerivation.toForm k H ξ)
    (LanglandsSpectral.dualTensorHomEquiv_dualCoact M ψ v)).trans ?_)
  rw [PointDerivation.toForm_antipode]
  exact congrArg Neg.neg (FDComod.apply_act M ψ _ v).symm

variable {B : LinearMap.BilinForm k (PointDerivation k H)}
  (hB : ∀ x y z : PointDerivation k H, B ⁅x, y⁆ z = -B y ⁅x, z⁆)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
include hB in
/-- Weight vectors are orthogonal unless their weights are opposite. -/
theorem apply_eq_zero_of_weight {α β : X} {ξ η : PointDerivation k H}
    (hξ : ∀ m : X →+ k, ⁅torusLie φ m, ξ⁆ = m α • ξ)
    (hη : ∀ m : X →+ k, ⁅torusLie φ m, η⁆ = m β • η) (h : α + β ≠ 0) : B ξ η = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℤ X, f (α + β) ≠ 0 := by
    by_contra! h'
    exact h ((Module.forall_dual_apply_eq_zero_iff ℤ _).1 h')
  let m : X →+ k := (Int.castAddHom k).comp f.toAddMonoidHom
  have h1 := hB (torusLie φ m) ξ η
  rw [hξ, hη, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    ← sub_eq_zero, sub_neg_eq_add, ← add_mul, ← map_add] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 hf)

variable {ι Y : Type*} [Finite ι] [AddCommGroup Y] {R : RootDatum ι X Y}
  (F : RootDecomposition φ R) {l : X →+ ℤ}

omit [IsAlgClosed k] in
include hB F in
/-- The unipotent radical of a cocharacter is orthogonal to the attractor. -/
theorem apply_eq_zero_of_attractor {ξ η : PointDerivation k H}
    (hξ : ξ ∈ idealLie k (unipotentIdeal (innerAction φ) l))
    (hη : η ∈ idealLie k (attractorIdeal (innerAction φ) l)) : B ξ η = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_idealLie_unipotent F] at hξ
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_idealLie_attractor F] at hη
  have h1 : F.rootSpan {i | 0 < l (R.root i)} ≤ LinearMap.ker (B.flip η) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have h2 : F.torusRootSpan {i | 0 ≤ l (R.root i)} ≤ LinearMap.ker (B (F.rootVec i)) := by
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨m, rfl⟩
        exact apply_eq_zero_of_weight hB (β := 0) (fun l => F.lie_torus l i)
          (fun l => by rw [torusLieHom_apply, lie_torusLie_torusLie]; simp)
          (by rw [add_zero]; exact R.ne_zero i)
      · rintro _ ⟨j, hj, rfl⟩
        refine apply_eq_zero_of_weight hB (fun l => F.lie_torus l i) (fun l => F.lie_torus l j)
          fun h => ?_
        have h3 := congrArg l h
        rw [map_add, map_zero] at h3
        exact absurd h3 (add_pos_of_pos_of_nonneg hi hj).ne'
    exact h2 hη
  exact h1 hξ

omit [IsAlgClosed k] in
include hB F in
/-- The unipotent radicals of a cocharacter and of its opposite are in duality. -/
theorem eq_zero_of_forall_opposite (hB0 : ∀ x, (∀ y, B x y = 0) → x = 0)
    {ξ : PointDerivation k H} (hξ : ξ ∈ idealLie k (unipotentIdeal (innerAction φ) l))
    (h : ∀ ζ ∈ idealLie k (unipotentIdeal (innerAction φ) (-l)), B ξ ζ = 0) : ξ = 0 := by
  refine hB0 ξ fun χ => ?_
  obtain ⟨η, hη, ζ, hζ, rfl⟩ := exists_add_eq_of_attractor (innerAction φ) l χ
  rw [map_add, apply_eq_zero_of_attractor hB F hξ hη, h ζ hζ, add_zero]

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}

omit [IsAlgClosed k] [CharZero k] [Module.Free ℤ X] in
/-- The Lie algebra of the fixed subgroup acts on a unipotent radical by the bracket. -/
theorem coe_lieAction_radicalRep (T : CharacterAction k H X) {m : X →+ ℤ}
    (hπ : ∀ a ∈ fixedIdeal T l, π a = 0) (hm : ∀ x, l x = 0 → m x = 0) (η : PointDerivation k H')
    (ξ : radicalRep T hπ hm) :
    FDComod.Hom.toLinearMap (radicalInclusion T hπ hm) ((radicalRep T hπ hm).lieAction η ξ) =
      ⁅PointDerivation.map π η, (show PointDerivation k H from
        FDComod.Hom.toLinearMap (radicalInclusion T hπ hm) ξ)⁆ := by
  refine (FDComod.lieAction_comm_of_mem_homSubmodule _ _ (radicalInclusion T hπ hm).2 η ξ).trans ?_
  let v : PointDerivation k H := FDComod.Hom.toLinearMap (radicalInclusion T hπ hm) ξ
  have h : PointDerivation.toForm k H' η ∘ₗ π.toCoalgHom.toLinearMap =
      PointDerivation.toForm k H (PointDerivation.map π η) :=
    LinearMap.ext fun a => (PointDerivation.toForm_map π η a).symm
  exact (act_restrict π (adjointComodule k H) (PointDerivation.toForm k H' η) v).trans
    ((congrArg (fun φ => FDComod.act φ (adjointComodule k H) v) h).trans
      (lieAction_adjointComodule (PointDerivation.map π η) v))

variable [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]

omit [Module.Free ℤ X] in
include hB in
/-- An invariant form pairs the two unipotent radicals equivariantly. -/
theorem pairing_mem_homSubmodule (T : CharacterAction k H X)
    (hπ : ∀ a ∈ fixedIdeal T l, π a = 0) :
    (FDComod.Hom.toLinearMap (radicalInclusion T hπ fun _ h => h)).dualMap ∘ₗ B ∘ₗ
        FDComod.Hom.toLinearMap (radicalInclusion T hπ neg_apply_eq_zero) ∈
      FDComod.homSubmodule (radicalRep T hπ neg_apply_eq_zero)
        (FDComod.dual (radicalRep T hπ fun _ h => h)) := by
  refine FDComod.mem_homSubmodule_of_forall_lieAction fun η ζ => LinearMap.ext fun ξ => ?_
  refine Eq.trans ?_ (lieAction_dual_apply (radicalRep T hπ fun _ h => h) η _ ξ).symm
  have h₁ := coe_lieAction_radicalRep T hπ neg_apply_eq_zero η ζ
  have h₂ := coe_lieAction_radicalRep T hπ (fun _ h => h) η ξ
  exact (congrArg (fun x => B x _) h₁).trans ((hB _ _ _).trans
    (congrArg (fun x => -B _ x) h₂.symm))

include hB F in
/-- The two unipotent radicals are dual representations of the fixed subgroup. -/
theorem nonempty_opposite_iso (hB0 : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hπ : ∀ a ∈ fixedIdeal (innerAction φ) l, π a = 0) :
    Nonempty (radicalRep (innerAction φ) hπ neg_apply_eq_zero ≅
      FDComod.dual (radicalRep (innerAction φ) hπ fun _ h => h)) := by
  have : Module.Finite k (PointDerivation k H) := (adjointComodule k H).isFinite
  let N := (idealLie k (unipotentIdeal (innerAction φ) l)).toSubmodule
  let N' := (idealLie k (unipotentIdeal (innerAction φ) (-l))).toSubmodule
  let f : N' →ₗ[k] Module.Dual k N := N.subtype.dualMap ∘ₗ B ∘ₗ N'.subtype
  let g : N →ₗ[k] Module.Dual k N' := N'.subtype.dualMap ∘ₗ B ∘ₗ N.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_zero _).2 fun ζ h =>
    Subtype.ext (eq_zero_of_forall_opposite hB F hB0 ζ.2 fun ξ hξ => by
      rw [neg_neg] at hξ
      exact LinearMap.congr_fun h ⟨ξ, hξ⟩)
  have hg : Function.Injective g := (injective_iff_map_eq_zero _).2 fun ξ h =>
    Subtype.ext (eq_zero_of_forall_opposite hB F hB0 ξ.2 fun ζ hζ =>
      LinearMap.congr_fun h ⟨ζ, hζ⟩)
  have h₁ := LinearMap.finrank_le_finrank_of_injective hf
  have h₂ := LinearMap.finrank_le_finrank_of_injective hg
  rw [Subspace.dual_finrank_eq] at h₁ h₂
  have hs : Function.Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((h₁.antisymm h₂).trans Subspace.dual_finrank_eq.symm)).1 hf
  exact ⟨FDComod.isoOfBijective (FDComod.ofHom (N := FDComod.dual _) _
    ((FDComod.mem_homSubmodule _).1 (pairing_mem_homSubmodule hB (innerAction φ) hπ))) ⟨hf, hs⟩⟩

end MainEquivalence.LeviTwist
