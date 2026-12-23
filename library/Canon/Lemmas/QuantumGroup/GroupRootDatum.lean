/-
The weight representations of the h-adic quantum group of a reductive group of matrices are the
representations of the quantum group of its root datum.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicEquivalence
import Canon.Lemmas.Checks.QuantumGroupReps.RootDatumOfForm
import Canon.Lemmas.Published5.GroupRootDatum.Generators
import Canon.Published5.GroupRootDatum

/-!
# The quantum group of a reductive group of matrices

Let `G` be a connected reductive group with a maximal torus `T`, let `D` be its root datum and `κ`
an invariant form on its Lie algebra.  The weight representations of the h-adic quantum group for
the form that `κ` induces are the representations `Rep_ħ^fd(G)` of the quantum group of `D`.  The
form `κ` enters through its values on the simple roots alone.

## Main results

* `Published5.IsRootDatumOf.two_mul_dualForm_root`: the coroots that the form gives to the simple
  roots are those of the root datum.
* `QuantumGroup.HadicWeightRep.exists_isEquivalence_of_isRootDatumOf`: the equivalence.
-/

open CategoryTheory LinearAlgebraicGroup QuantumGroup Lie.SplitReductive Published5.GroupRootDatum
  Checks.QuantumGroupReps

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] {Λ : Type*}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {D : ReductiveDatum ι Λ}
  {d : Λ →+ Module.Dual ℂ (lieSubalgebra G T)} {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  {b : Λ →+ Λ →+ ℂ}

namespace Published5.IsRootDatumOf

/-- Different weights are different characters. -/
theorem injective (hD : IsRootDatumOf G T κ D d φ b) : Function.Injective d := by
  refine (injective_iff_map_eq_zero d).2 fun x hx => ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun μ => ?_
  obtain ⟨t, -, ht⟩ := hD.apply_h μ.toAddMonoidHom
  have h := ht x
  rw [hx, LinearMap.zero_apply] at h
  exact_mod_cast h.symm

/-- An element of the Lie algebra of the root datum on which the coweights act by a weight is a root
vector of the Lie algebra of the group. -/
theorem map_mem_rootVectors (hD : IsRootDatumOf G T κ D d φ b) (hT : IsMaximalTorus G T) {r : Λ}
    {x : D.lieAlgebra ℂ} (hx : ∀ μ, ⁅ReductiveDatum.lieAlgebra.h D ℂ μ, x⁆ = (μ r : ℂ) • x) :
    φ x ∈ rootVectors (lieSubalgebra G T) (d r) := by
  obtain ⟨t, ht⟩ := exists_coweight hT hD.injective hD.range_weight
  have hh : ∀ μ, φ (ReductiveDatum.lieAlgebra.h D ℂ μ) = t μ := fun μ => by
    obtain ⟨t', h1, h2⟩ := hD.apply_h μ
    rw [h1, eq_of_forall_weight hT hD.range_weight fun x => (h2 x).trans (ht μ x).symm]
  refine mem_rootVectors.2 fun u => ?_
  rw [eq_sum_coweight hT hD.range_weight ht u]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ← hh, sum_lie, smul_lie, map_sum,
    map_smul, Finset.sum_smul, ht, smul_eq_mul, ← LieHom.map_lie, hx, smul_smul]

/-- **The coroots that an invariant form gives to the simple roots of a reductive group are those of
its root datum**, `2 (α_i, x) = (α_i, α_i) ⟨x, α_i^∨⟩`. -/
theorem two_mul_dualForm_root (hD : IsRootDatumOf G T κ D d φ b) (hG : IsReductive G)
    (hT : IsMaximalTorus G T) (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm)
    (hinv : κ.lieInvariant (lieAlgebra G)) (i : ι) (x : Λ) :
    2 * (lieSubalgebra G T).dualForm κ (d (D.root i)) (d x) =
      (lieSubalgebra G T).dualForm κ (d (D.root i)) (d (D.root i)) * D.coroot i x := by
  have S := hT.isDatum hG hκ hsymm hinv
  have he := hD.map_mem_rootVectors hT (ReductiveDatum.lieAlgebra.lie_h_e D ℂ · i)
  have hf := hD.map_mem_rootVectors hT (r := -D.root i) (x := ReductiveDatum.lieAlgebra.f D ℂ i)
    fun μ => by rw [ReductiveDatum.lieAlgebra.lie_h_f, map_neg, Int.cast_neg, neg_smul]
  rw [map_neg] at hf
  obtain ⟨t, h1, h2⟩ := hD.apply_h (D.coroot i)
  have h3 : t = κ (φ (ReductiveDatum.lieAlgebra.e D ℂ i)) (φ (ReductiveDatum.lieAlgebra.f D ℂ i)) •
      S.dualVec (d (D.root i)) := Subtype.ext <| by
    rw [← h1, ← ReductiveDatum.lieAlgebra.lie_e_f, LieHom.map_lie, S.lie_eq he hf]
    rfl
  have h4 : ∀ y, (D.coroot i y : ℂ) = κ (φ (ReductiveDatum.lieAlgebra.e D ℂ i))
      (φ (ReductiveDatum.lieAlgebra.f D ℂ i)) *
        (lieSubalgebra G T).dualForm κ (d (D.root i)) (d y) := fun y => by
    rw [← h2, h3, map_smul, smul_eq_mul, S.dualForm_comm, S.dualForm_eq]
  have h5 := h4 (D.root i)
  rw [D.coroot_root, D.cartan.cartan_diag] at h5
  rw [h4]
  push_cast at h5
  linear_combination (lieSubalgebra G T).dualForm κ (d (D.root i)) (d x) * h5

end Published5.IsRootDatumOf

namespace QuantumGroup.HadicWeightRep

/-- **The weight representations for the form of a reductive group are the representations of its
quantum group.** Let `G` be a connected reductive group with a maximal torus `T` and the root datum
`D`, and let `κ` be an invariant form on its Lie algebra that gives the simple roots the values
`α_i · α_j` of the symmetrised Cartan matrix.  Then the weight representations for the form that `κ`
induces, with the characters of `T` as weights, are the category `Rep_ħ^fd(G)`, which depends on `D`
alone.  The functor keeps the module, the weights and the operators `E i` and `F i`. -/
theorem exists_isEquivalence_of_isRootDatumOf [DecidableEq ι]
    {α : ι → Module.Dual ℂ (lieSubalgebra G T)} [IsCartanForm ((lieSubalgebra G T).dualForm κ) α]
    [Fact (∀ i, α i ∈ characterLattice G T)] (hD : Published5.IsRootDatumOf G T κ D d φ b)
    (hG : IsReductive G) (hT : IsMaximalTorus G T) (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm)
    (hinv : κ.lieInvariant (lieAlgebra G)) (hα : ∀ i, d (D.root i) = α i)
    (hb : ∀ i j, b (D.root i) (D.root j) = D.cartan.pairing i j) :
    ∃ F : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α ⥤
        FormalLusztigRep D,
      F.IsEquivalence ∧ ∀ M, ∃ e : M.M ≃ₗ[PowerSeries ℂ] (F.obj M).obj.V,
        (∀ x, (weightSpace M.H (d x)).map e.toLinearMap = (F.obj M).obj.weight x) ∧
        (∀ i v, e (M.E i v) = (F.obj M).obj.ρ (RestrictedUq.E _ _ _ i 1) (e v)) ∧
        ∀ i v, e (M.F i v) = (F.obj M).obj.ρ (RestrictedUq.F _ _ _ i 1) (e v) := by
  obtain ⟨B, hB⟩ := exists_isRootForm_of_isFiniteType (G := D)
  have h₁ : HasRootDatum (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α d D.root
      fun i x => D.rootPairing i x :=
    { injective := hD.injective
      mem := fun x => hD.range_weight ▸ ⟨x, rfl⟩
      apply_root := hα
      form_root := fun i x => by
        have h1 := hD.two_mul_dualForm_root hG hT hκ hsymm hinv i x
        rw [← hD.form_apply (D.root i) (D.root i), hb, CartanDatum.pairing, D.cartan.cartan_diag,
          hα] at h1
        change _ = ((D.cartan.d i * D.coroot i x : ℤ) : ℂ)
        push_cast at h1 ⊢
        linear_combination h1 / 2
      mem_range := fun M l hl => by
        have h1 := M.mem_of_weightSpace_ne_bot l hl
        rwa [← hD.range_weight] at h1 }
  have h₂ := hasRootDatum_weightForm D B
  refine ⟨h₁.functor h₂ ⋙ toFormal D B, inferInstance, fun M => ⟨LinearEquiv.refl _ _,
    fun x => ?_, fun i v => ?_, fun i v => ?_⟩⟩
  · exact (Submodule.map_id _).trans (h₁.weightSpace_change h₂ M x).symm
  · exact (LinearMap.congr_fun (action_E (h₁.change h₂ M) i) v).symm
  · exact (LinearMap.congr_fun (action_F (h₁.change h₂ M) i) v).symm

end QuantumGroup.HadicWeightRep

end
