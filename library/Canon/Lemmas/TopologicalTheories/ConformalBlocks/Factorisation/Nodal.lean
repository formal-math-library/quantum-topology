/-
The factorisation of the vacua of sl(N) at a node.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.NodeMap
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Independence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.SlModule

/-!
# Factorisation of vacua at a node

The vacua of a nodal curve are, by the insertion of a non-zero invariant vector of each dual pair
of top levels at the branches, the product over the weights `μ` of `P_K` of the vacua of the
normalised curve with `μ` and `μ†` at the branches.

## Main definitions

* `FarTopology.ConformalBlocks.dualLabel`: the involution of `P_K`.
* `FarTopology.ConformalBlocks.branchLabels`: the labels with a weight and its dual at the
  branches.

## Main results

* `FarTopology.ConformalBlocks.exists_invariant_slRep`: the invariant of a dual pair of labels.
* `FarTopology.ConformalBlocks.exists_nodalVacua_equiv_pi`: the factorisation.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Relabel

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {α β ι : Type*} {M : α → Type*}
  [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)] (π : ∀ a, AffineLaurent.LevelModule hκ hκs ℓ
      (M a))
  (f : β → α) (b c : β) (lab : ι → β)

/-- Relabelling by `f` commutes with putting two labels at the branches. -/
def branchEquiv : ∀ j : Option (Option ι),
    M (j.elim (f b) fun j => j.elim (f c) fun i => f (lab i)) ≃ₗ[ℂ]
      M (f (j.elim b fun j => j.elim c lab))
  | none => LinearEquiv.refl ℂ _
  | some none => LinearEquiv.refl ℂ _
  | some (some _) => LinearEquiv.refl ℂ _

/-- It intertwines the actions. -/
theorem branchEquiv_intertwines : ∀ j u x,
    branchEquiv (M := M) f b c lab j ((π _).toLieHom u x) =
      (π (f (j.elim b fun j => j.elim c lab))).toLieHom u (branchEquiv f b c lab j x)
  | none, _, _ => rfl
  | some none, _, _ => rfl
  | some (some _), _, _ => rfl

variable [DecidableEq ι]

/-- It keeps the vectors inserted at the branches. -/
theorem branchEquiv_nodeInsert (u : topSpace (π (f c)) ⊗[ℂ] topSpace (π (f b)))
    (t : ⨂[ℂ] i, M (f (lab i))) :
    PiTensorProduct.congr (branchEquiv (M := M) f b c lab)
        (nodeInsert (fun j => π (j.elim (f b) fun j => j.elim (f c) fun i => f (lab i))) u t) =
      nodeInsert (fun j => π (f (j.elim b fun j => j.elim c lab))) u t := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
    LinearMap.compRight ℂ (PiTensorProduct.congr (branchEquiv (M := M) f b c lab)).toLinearMap ∘ₗ
        nodeInsert (fun j => π (j.elim (f b) fun j => j.elim (f c) fun i => f (lab i))) =
      nodeInsert (fun j => π (f (j.elim b fun j => j.elim c lab)))) u) t
  refine TensorProduct.ext' fun m m' => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  have h : ∀ {H : Option (Option ι) → Type _} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
      (ρ : ∀ j, AffineLaurent.LevelModule hκ hκs ℓ (H j)) (y : topSpace (ρ (some none)))
      (y' : topSpace (ρ none)) (w : ∀ i, H (some (some i))),
      nodeInsert ρ (y ⊗ₜ y') (PiTensorProduct.tprod ℂ w) = PiTensorProduct.tprod ℂ
        (withNone (y' : H none) (withNone (H := fun j => H (some j)) (y : H (some none)) w)) :=
    fun {H} _ _ ρ y y' w => by rw [nodeInsert_tmul, insertNone_tprod, insertNone_tprod]
  refine (congrArg (PiTensorProduct.congr (branchEquiv (M := M) f b c lab))
    (h (fun j => π (j.elim (f b) fun j => j.elim (f c) fun i => f (lab i))) m m' v)).trans ?_
  rw [PiTensorProduct.congr_tprod]
  refine Eq.trans (congrArg _ (funext fun j => ?_))
    (h (fun j => π (f (j.elim b fun j => j.elim c lab))) m m' v).symm
  rcases j with _ | _ | i <;> rfl

end Relabel

/-- The dual of a weight of `P_K`, again in `P_K`. -/
def dualLabel {n K : ℕ} (w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K} :=
  ⟨dualWeight w.1, by
    obtain ⟨h0, hK⟩ := (CartanDatum.mem_levelWeights_typeA_iff (by omega)).1 w.2
    refine (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2 ⟨fun i => h0 _, ?_⟩
    exact (Equiv.sum_comp Fin.revPerm w.1).trans_le hK⟩

/-- Reversal of tuples is duality of labels. -/
theorem labelEquiv_rev {n K : ℕ} (a : LevelLabel n K) :
    labelEquiv n K a.rev = dualLabel (labelEquiv n K a) :=
  Subtype.ext (labelEquiv_rev_coe a)

/-- The labels with `μ` at the branch `some none` and `μ†` at the branch `none`. -/
abbrev branchLabels {n K : ℕ} {ι : Type*}
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (μ : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    Option (Option ι) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K} :=
  fun j => j.elim (dualLabel μ) fun j => j.elim μ lab

variable {n K : ℕ} (hN : 2 ≤ n + 2)

/-- **The invariant of a dual pair of labels.**  The top levels of the chosen modules of `μ` and
`μ†` have one non-zero vector killed by the diagonal, up to scale. -/
theorem exists_invariant_slRep (μ : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    ∃ z : topSpace (slRep hN μ) ⊗[ℂ] topSpace (slRep hN (dualLabel μ)), z ≠ 0 ∧
      z ∈ diagInvariants (topPairAction (slRep hN μ) (slRep hN (dualLabel μ))) ∧
      ∀ w ∈ diagInvariants (topPairAction (slRep hN μ) (slRep hN (dualLabel μ))),
        ∃ r : ℂ, r • z = w := by
  obtain ⟨a, rfl⟩ := (labelEquiv n K).surjective μ
  have h' : IsIntegrableModule (slRep hN (dualLabel (labelEquiv n K a))) a.rev.1
      (slHighestVector hN (dualLabel (labelEquiv n K a))) := by
    rw [← labelEquiv_rev]
    exact isIntegrableModule_slRep hN a.rev
  exact exists_invariant_topPair (fun _ _ => rfl) (isIntegrableModule_slRep hN a) h' rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The forms on the other points killed by the functions of the glued curve: the vacua of the
nodal curve. -/
abbrev nodalVacua (Q : InsertionData X (Option (Option ι)))
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    Submodule ℂ (Module.Dual ℂ (⨂[ℂ] i, slModule hN (lab i))) :=
  (tupleRelations (fun i => slRep hN (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)).dualAnnihilator

/-- **Factorisation of vacua.**  For non-zero invariant vectors `z μ` of the dual pairs of top
levels, the sum over `μ` of the insertions of `z μ` identifies the product of the vacua with `μ`
and `μ†` at the branches with the vacua of the nodal curve. -/
theorem exists_nodalVacua_equiv_pi (Q : InsertionData X (Option (Option ι)))
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (z : ∀ μ, topSpace (slRep hN μ) ⊗[ℂ] topSpace (slRep hN (dualLabel μ)))
    (hz : ∀ μ, z μ ∈ diagInvariants (topPairAction (slRep hN μ) (slRep hN (dualLabel μ))))
    (hz0 : ∀ μ, z μ ≠ 0) :
    ∃ (_ : Fintype {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
      (E : (∀ μ, slVacua hN Q (branchLabels lab μ)) ≃ₗ[ℂ] nodalVacua hN Q lab),
      ∀ φ, (E φ).1 =
        ∑ μ, (φ μ).1 ∘ₗ nodeInsert (fun j => slRep hN (branchLabels lab μ j)) (z μ) := by
  classical
  have : Finite {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K} := by
    have : Finite (LevelLabel n K) := Finite.of_injective
      (fun a i => (⟨a.1 i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans a.2)⟩ :
          Fin (K + 1)))
      fun a b h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
    exact Finite.of_equiv _ (labelEquiv n K)
  have := Fintype.ofFinite {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}
  let π := fun a : LevelLabel n K => slRep hN (labelEquiv n K a)
  obtain ⟨lab', rfl⟩ : ∃ lab' : ι → LevelLabel n K, (fun i => labelEquiv n K (lab' i)) = lab :=
    ⟨fun i => (labelEquiv n K).symm (lab i),
      funext fun i => (labelEquiv n K).apply_symm_apply (lab i)⟩
  obtain ⟨hFin, E, hE⟩ := exists_nodalBlocks_equiv_pi_nodeInsert Q π (fun _ _ => rfl)
    (isIntegrableModule_slRep hN) lab' (fun a => z (labelEquiv n K a))
    (fun a => hz (labelEquiv n K a)) fun a => hz0 (labelEquiv n K a)
  have hmem := fun a : LevelLabel n K => mem_conformalBlocks_congr
    (fun j => slRep hN (Option.elim j (labelEquiv n K a.rev) fun j =>
      j.elim (labelEquiv n K a) fun i => labelEquiv n K (lab' i)))
    (fun j => slRep hN (labelEquiv n K (nodeLabels lab' a j)))
    (branchEquiv (M := fun w => slModule hN w) (labelEquiv n K) a.rev a lab')
    (branchEquiv_intertwines (slRep hN) (labelEquiv n K) a.rev a lab') Q
  let T : ∀ a, conformalBlocks Q (fun j => π (nodeLabels lab' a j)) ≃ₗ[ℂ]
      slVacua hN Q (branchLabels (fun i => labelEquiv n K (lab' i)) (labelEquiv n K a)) := fun a =>
    LinearEquiv.ofSubmodules (PiTensorProduct.congr (branchEquiv (M := fun w => slModule hN w)
        (labelEquiv n K) a.rev a lab')).dualMap _ _ (by
      refine le_antisymm ?_ fun χ hχ => ?_
      · rintro _ ⟨φ, hφ, rfl⟩
        exact (hmem a φ).1 hφ
      · have hback : (PiTensorProduct.congr (branchEquiv (M := fun w => slModule hN w)
          (labelEquiv n K) a.rev a lab')).symm.dualMap χ ∘ₗ
            (PiTensorProduct.congr (branchEquiv (M := fun w => slModule hN w)
                (labelEquiv n K) a.rev a lab')).toLinearMap = χ :=
          LinearMap.ext fun w => by simp [LinearEquiv.dualMap_apply]
        exact ⟨_, (hmem a _).2 (hback.symm ▸ hχ), hback⟩)
  let G : (∀ μ, slVacua hN Q (branchLabels (fun i => labelEquiv n K (lab' i)) μ)) →ₗ[ℂ]
      ∀ a, conformalBlocks Q fun j => π (nodeLabels lab' a j) :=
    LinearMap.pi fun a => (T a).symm.toLinearMap ∘ₗ LinearMap.proj (labelEquiv n K a)
  have hG : Function.Bijective G := by
    refine ⟨fun φ φ' h => funext fun μ => ?_, fun ψ => ?_⟩
    · obtain ⟨a, rfl⟩ := (labelEquiv n K).surjective μ
      exact (T a).symm.injective (congrFun h a)
    · refine ⟨Equiv.piCongrLeft
        (fun μ => slVacua hN Q (branchLabels (fun i => labelEquiv n K (lab' i)) μ))
        (labelEquiv n K) (fun a => T a (ψ a)), funext fun a => ?_⟩
      exact (congrArg (T a).symm (Equiv.piCongrLeft_apply_apply _ _ _ a)).trans
        ((T a).symm_apply_apply (ψ a))
  refine ⟨inferInstance, (LinearEquiv.ofBijective G hG).trans E, fun φ => ?_⟩
  refine (hE (G φ)).trans (Fintype.sum_equiv (labelEquiv n K) _ _ fun a => ?_)
  have h : (φ (labelEquiv n K a)).1 = (G φ a).1 ∘ₗ
      (PiTensorProduct.congr (branchEquiv (M := fun w => slModule hN w)
          (labelEquiv n K) a.rev a lab')).toLinearMap :=
    (congrArg Subtype.val ((T a).apply_symm_apply (φ (labelEquiv n K a)))).symm
  exact LinearMap.ext fun t =>
    ((LinearMap.congr_fun h (nodeInsert (fun j => slRep hN
        (branchLabels (fun i => labelEquiv n K (lab' i)) (labelEquiv n K a) j))
          (z (labelEquiv n K a)) t)).trans
      (congrArg (G φ a).1 (branchEquiv_nodeInsert (slRep hN)
          (labelEquiv n K) a.rev a lab' _ t))).symm

end FarTopology.ConformalBlocks
