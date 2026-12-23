import Canon.Lemmas.LanglandsStatement.Satake.SlotWeight
import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.IrreducibleParts
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellMatrix
import Canon.Lemmas.SatakeTheory.Unique.Values.ComoduleDuals

/-!
# Duals of highest parts

Let `M` be the Levi subgroup of a dominant one-parameter group `l` of a connected reductive group
`G`, and `V` an irreducible representation of `G`.  Let `ν` be the highest weight of the dual of `V`
for a Borel subgroup for which `-l` is dominant and that contains the one of `M`.  The largest
weight of `l` in `V` is `-l ν`.  The part of this weight is irreducible for `M`, and `ν` is the
highest weight of its dual.

## Main results

* `MainEquivalence.HighestPart.weightSpace_functor_obj_ne_bot_iff`: the weights of highest parts.
* `MainEquivalence.HighestPart.isHighestWeight_dual`: the duals of highest parts.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra FDComod

namespace MainEquivalence

/-- The weights of the highest part of a representation are its weights of the highest degree. -/
theorem HighestPart.weightSpace_functor_obj_ne_bot_iff {k H X L : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [CommRing L] [HopfAlgebra k L] {l : X →+ ℤ}
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {φ' : L →ₐc[k] AddMonoidAlgebra k X} {j : H →ₐc[k] L}
    (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) j) (hφ : φ'.comp j = φ)
    {V : FDComod.{u, u} k H} {w : ℤ} (hw : levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (corestrictObj (ofDegree k H w) V))
    {χ : X} : weightSpace φ' (D.functor.obj ⟨_, hw⟩) χ ≠ ⊥ ↔ weightSpace φ V χ ≠ ⊥ ∧ l χ = w := by
  classical
  let ψ := (AddMonoidAlgebra.mapDomainBialgHom k l).comp φ
  let P : (levelRepresentations ψ).FullSubcategory := ⟨_, hw⟩
  let W := D.functor.obj P
  let i : W →ₗ[k] V := Hom.toLinearMap (D.incl.app P)
  have hi : Function.Injective i := D.injective P
  have hf (χ' : X) (z : W) :
      i (act (weightFunctional φ' χ') W z) = act (weightFunctional φ χ') V (i z) := by
    have h1 : (weightFunctional φ' χ' ∘ₗ (graphHom j 1).toCoalgHom.toLinearMap) ∘ₗ
        (ofDegree k H w).toLinearMap = weightFunctional φ χ' := by
      subst hφ
      exact LinearMap.ext fun a => congrArg (weightFunctional φ' χ') (graphHom_one_ofDegree a)
    refine (LinearMap.congr_fun (act_comm _ (D.incl.app P)) z).trans ?_
    rw [← h1, ← act_corestrictObj, ← act_corestrictObj]
    rfl
  have hr (v : V) : v ∈ LinearMap.range i ↔ v ∈ weightSpace ψ V w := by
    rw [← zero_add w, ← mem_weightSpace_levelCocharacter]
    exact (D.range_eq P).symm ▸ Iff.rfl
  have key (z : W) : z ∈ weightSpace φ' W χ ↔ i z ∈ weightSpace φ V χ := by
    refine ⟨fun hz => SatakeCategory.mem_weightSpace_of_act _ fun χ' => ?_,
      fun hz => SatakeCategory.mem_weightSpace_of_act _ fun χ' => hi ?_⟩
    · rw [← hf, act_weightFunctional_eq _ _ hz, apply_ite i, map_zero]
    · rw [hf, act_weightFunctional_eq _ _ hz, apply_ite i, map_zero]
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨z, hz, h0⟩
    have h1 := (key z).1 hz
    have h2 : i z ≠ 0 := fun h => h0 (hi (h.trans (map_zero i).symm))
    refine ⟨⟨i z, h1, h2⟩, ?_⟩
    by_contra h
    exact h2 (Submodule.disjoint_def.1 ((iSupIndep_weightSpace _ V).pairwiseDisjoint h) _
      (mem_weightSpace_comp h1) ((hr _).1 ⟨z, rfl⟩))
  · rintro ⟨⟨v, hv, h0⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (hr v).2 (mem_weightSpace_comp hv)
    exact ⟨z, (key z).2 hv, fun h => h0 (by rw [h, map_zero])⟩

variable {k H X A L : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing A] [HopfAlgebra k A] [CommRing L]
  [HopfAlgebra k L]

/-- Irreducible representations of connected reductive groups have highest weights. -/
theorem exists_isHighestWeight (hH : IsReductive k H) (T : BorelTorus k H X)
    (V : FDComod.{u, u} k H) [Simple V] : ∃ μ, T.IsHighestWeight V μ := by
  obtain ⟨_, _, R, -, _, ⟨G⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus
      hH hξ
  obtain ⟨_, F, -, -, hF⟩ := G.exists_triangularFrame_borelLie
  exact (BorelTorus.existsUnique_isHighestWeight hF V).exists

/-- The highest weight of an irreducible representation is a weight. -/
theorem weightSpace_ne_bot_of_isHighestWeight (hH : IsReductive k H) {T : BorelTorus k H X}
    {V : FDComod.{u, u} k H} {μ : X} (hμ : T.IsHighestWeight V μ) :
    weightSpace T.torus V μ ≠ ⊥ := by
  obtain ⟨_, _, R, -, _, ⟨G⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus
      hH hξ
  obtain ⟨_, F, -, -, hF⟩ := G.exists_triangularFrame_borelLie
  obtain ⟨v, hv, h₀⟩ := (BorelTorus.isHighestWeight_iff hF).1 hμ
  exact (Submodule.ne_bot_iff _).2 ⟨v, hv.mem, h₀⟩

namespace HighestPart

variable {l : X →+ ℤ} {T S : BorelTorus k H X} {T' : BorelTorus k L X} {π : H →ₐc[k] A}
  {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} (hH : IsReductive k H)
  (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : T'.torus.comp (ι.comp π) = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})
  -- the other Borel subgroup
  (hS : S.torus = T.torus) (hSl : S.IsDominant (-l)) (hS' : T'.positiveRoots ⊆ S.positiveRoots)
  {V V' : FDComod.{u, u} k H} [Simple V] [Simple V'] [ExactPairing V' V] {ν : X}
  (hν : S.IsHighestWeight V' ν) {w : ℤ} (hw : levelRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (corestrictObj (ofDegree k H w) V))

include hH hl hD hT hpos hS hSl hS' hν

/-- **The dual of the highest part** of the dual of an irreducible representation has the same
highest weight, for a Borel subgroup of the opposite parabolic subgroup. -/
theorem isHighestWeight_dual : -l ν ≤ w ∧
    (-l ν = w → ∀ (W : FDComod.{u, u} k L) [ExactPairing W (D.functor.obj ⟨_, hw⟩)],
      Simple W ∧ T'.IsHighestWeight W ν) ∧
    (-l ν < w → Subsingleton (D.functor.obj ⟨_, hw⟩)) := by
  obtain ⟨μ, hμ⟩ := exists_isHighestWeight hH T V
  have hSν := weightSpace_ne_bot_of_isHighestWeight hH hν
  have h1 : weightSpace T.torus V (-ν) ≠ ⊥ :=
    weightSpace_neg_ne_bot T.torus (V := V') (V' := V) (hS ▸ hSν)
  have : ExactPairing V V' := BraidedCategory.exactPairing_swap V' V
  have h2 : weightSpace S.torus V' (-μ) ≠ ⊥ := weightSpace_neg_ne_bot S.torus (V := V) (V' := V')
    (hS ▸ weightSpace_ne_bot_of_isHighestWeight hH hμ)
  have h3 : l μ = -l ν := by
    have h4 := apply_le_of_isHighestWeight hH T hl hμ h1
    have h5 := apply_le_of_isHighestWeight hH S hSl hν h2
    simp only [AddMonoidHom.neg_apply, map_neg, neg_neg] at h4 h5
    exact h5.antisymm h4
  obtain ⟨h4, h5, h6⟩ := D.isHighestWeight_functor_obj hH hl hD hT hpos hμ hw
  rw [h3] at h4 h5 h6
  refine ⟨h4, fun h W _ => ?_, h6⟩
  obtain ⟨_, -⟩ := h5 h
  have hL := hD.isReductive hH
  have := hD.connectedSpace
  have := hD.finiteType
  have : ExactPairing (D.functor.obj ⟨_, hw⟩) W :=
    BraidedCategory.exactPairing_swap W (D.functor.obj ⟨_, hw⟩)
  have hW : Simple W :=
    letI : HasRightDual (D.functor.obj ⟨_, hw⟩) := ⟨W⟩
    SatakeTheory.simple_rightDual hL.isSemisimple_comod (V := D.functor.obj ⟨_, hw⟩)
  obtain ⟨ν', hν'⟩ := exists_isHighestWeight hL T' W
  obtain ⟨γ, hγ, hγ'⟩ := S.exists_separating_cocharacter hH (S := {ν, ν'}) (Set.toFinite _)
  have h7 : weightSpace T'.torus W ν ≠ ⊥ := by
    have h8 := (D.weightSpace_functor_obj_ne_bot_iff hT hw (χ := -ν)).2 ⟨h1, by rw [map_neg, h]⟩
    exact neg_neg ν ▸ weightSpace_neg_ne_bot T'.torus (V := D.functor.obj ⟨_, hw⟩) (V' := W) h8
  have h9 : weightSpace S.torus V' ν' ≠ ⊥ := by
    have h8 := weightSpace_neg_ne_bot T'.torus (V := W) (V' := D.functor.obj ⟨_, hw⟩)
      (weightSpace_ne_bot_of_isHighestWeight hL hν')
    have h10 := ((D.weightSpace_functor_obj_ne_bot_iff hT hw).1 h8).1
    exact hS ▸ neg_neg ν' ▸ weightSpace_neg_ne_bot T.torus (V := V) (V' := V') h10
  obtain rfl : ν = ν' := hγ' (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
    ((apply_le_of_isHighestWeight hL T' (fun α hα => (hγ α (hS' hα)).le) hν' h7).antisymm
      (apply_le_of_isHighestWeight hH S (fun α hα => (hγ α hα).le) hν h9))
  exact ⟨hW, hν'⟩

end HighestPart

end MainEquivalence
