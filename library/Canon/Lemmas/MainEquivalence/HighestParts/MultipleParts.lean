import Canon.Lemmas.MainEquivalence.HighestParts.MultipleWeights

/-!
# The highest parts of the multiples of a highest weight

An irreducible graded representation of one degree is determined by the representation of the group.
If its highest weight is a multiple of that of a cell function, the highest part is a power of the
character of the Levi subgroup.

## Main results

* `MainEquivalence.nonempty_iso_of_hasWeight`: graded representations of one degree.
* `MainEquivalence.HighestPart.nonempty_iso_characterObj`: the highest parts.
* `MainEquivalence.eq_of_iso_characterObj`: the weight of a character.
-/

open CategoryTheory MonoidalCategory HopfAlgebra FDComod SatakeTheory.Parabolic WithConv
open SatakeTheory.MainEquivalence
open scoped TensorProduct

noncomputable section

universe u

namespace MainEquivalence

section Degree

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {w : ℤ}
  {V W : FDComod.{u, u} k (H ⊗[k] AddMonoidAlgebra k ℤ)}
  (hV : HasWeight (degreeCocharacter k H) w V)

include hV

/-- In a representation of degree `w` a functional acts by its values in this degree. -/
theorem act_eq_of_hasWeight (φ : H ⊗[k] AddMonoidAlgebra k ℤ →ₗ[k] k) (x : V) :
    act φ V x = act (φ ∘ₗ (ofDegree k H w).toLinearMap)
      (corestrictObj (graphHom (.id k H) 1).toCoalgHom V) x := by
  let δ := weightFunctional (degreeCocharacter k H) w
  let φ' := (φ ∘ₗ (ofDegree k H w).toLinearMap) ∘ₗ
    (graphHom (BialgHom.id k H) 1).toCoalgHom.toLinearMap
  have h₀ (x : V) : act δ V x = x := (act_weightFunctional_eq _ V (hV x) w).trans (if_pos rfl)
  have h₁ : φ ∘ₗ (ofDegree k H w).toLinearMap = φ' ∘ₗ (ofDegree k H w).toLinearMap :=
    LinearMap.ext fun a => congrArg (fun b => φ (ofDegree k H w b))
      (graphHom_one_ofDegree (j := BialgHom.id k H) a).symm
  have h₂ := LinearMap.congr_fun (congrArg (fun φ => act (ofConv φ) V)
    (convMul_degreeCocharacter h₁)) x
  have h₃ := LinearMap.congr_fun (act_comp_act φ δ V) x
  have h₄ := LinearMap.congr_fun (act_comp_act δ φ' V) x
  have h₅ := h₃.trans (h₂.trans h₄.symm)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₀, h₀] at h₅
  rw [h₅, act_corestrictObj]

/-- An irreducible graded representation of one degree is irreducible for the group. -/
theorem simple_of_hasWeight [Simple V] :
    Simple (corestrictObj (graphHom (.id k H) 1).toCoalgHom V) := by
  have : Nontrivial (corestrictObj (graphHom (.id k H) 1).toCoalgHom V) :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (finrank_ne_zero_of_simple V))
  refine simple_of_forall_act_stable _ fun S hS => eq_bot_or_eq_top_of_simple V S fun φ x hx => ?_
  rw [act_eq_of_hasWeight hV]
  exact hS _ x hx

/-- **Graded representations of one degree** are isomorphic if they are so for the group. -/
theorem nonempty_iso_of_hasWeight (hW : HasWeight (degreeCocharacter k H) w W)
    (e : corestrictObj (graphHom (.id k H) 1).toCoalgHom V ≅
      corestrictObj (graphHom (.id k H) 1).toCoalgHom W) : Nonempty (V ≅ W) := by
  let f : V ≃ₗ[k] W := linearEquivOfIso
    (M := corestrictObj (graphHom (.id k H) 1).toCoalgHom V)
    (N := corestrictObj (graphHom (.id k H) 1).toCoalgHom W) e
  refine ⟨isoOfLinearEquiv f
    (mem_homSubmodule_of_forall_act_comm _ fun φ => LinearMap.ext fun x => ?_)⟩
  have h := LinearMap.congr_fun (act_comm (φ ∘ₗ (ofDegree k H w).toLinearMap) e.hom) x
  refine (congrArg f (act_eq_of_hasWeight hV φ x)).trans (Eq.trans ?_
    (act_eq_of_hasWeight hW φ (f x)).symm)
  exact h

end Degree

/-- **The weight of a character.** -/
theorem eq_of_iso_characterObj {k L : Type u} {Y : Type*} [Field k] [CommRing L] [HopfAlgebra k L]
    [AddCommGroup Y] {φ : L →ₐc[k] AddMonoidAlgebra k Y} {V : FDComod.{u, u} k L} {x : L}
    {hx : IsGroupLikeElem k x} (i : V ≅ characterObj x hx) {χ ν : Y}
    (hχ : φ x = AddMonoidAlgebra.single χ 1) (h : weightSpace φ V ν ≠ ⊥) : ν = χ := by
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).1 h
  let v' := Hom.toLinearMap i.hom v
  have h₁ : v' ∈ weightSpace φ (characterObj x hx) χ :=
    mem_weightSpace.2 ((LinearMap.lTensor_tmul _ _ _ _).trans (congrArg (v' ⊗ₜ[k] ·) hχ))
  by_contra h₂
  exact hv₀ ((linearEquivOfIso i).map_eq_zero_iff.1 (Submodule.disjoint_def.1
    ((iSupIndep_weightSpace φ _).pairwiseDisjoint h₂) v' (SatakeCategory.map_mem_weightSpace φ _ hv)
      h₁))

namespace HighestPart

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A}
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} {T : BorelTorus k H X} (hH : IsReductive k H)
  (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π)) {d : H}
  {g : GroupLike k (ParabolicFunctions T.torus l)} (hd : IsCellFunction T.torus l d g) {μ : X}
  (hdμ : T.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hD hdμ in
/-- **The degree of a representation** whose highest part is the character of a function. -/
theorem apply_eq_of_iso_characterObj {V : (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory} {m : ℤ}
    (hV : HasWeight (degreeCocharacter k H) m V.obj) (i : D.functor.obj V ≅ characterObj _ hg) :
    l μ = m := by
  refine (eq_of_iso_characterObj (φ := ζ) i (hD.apply_eq_single hdμ) fun h => ?_).symm
  have : Nontrivial (D.functor.obj V) := (linearEquivOfIso i).toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : D.functor.obj V)
  exact hv ((Submodule.eq_bot_iff _).1 h v
    (mem_weightSpace.2 (D.hasWeight_functor hD.comp_comp_eq hV v)))

include hH hl hD hd hdμ

/-- **The highest part of an irreducible representation** whose highest weight is a multiple of that
of a cell function: a power of the character of the Levi subgroup. -/
theorem nonempty_iso_characterObj {n : ℕ} {V : (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory} [Simple V.obj]
    (hV : HasWeight (degreeCocharacter k H) (n * l μ) V.obj)
    (hV' : T.IsHighestWeight (corestrictObj (graphHom (.id k H) 1).toCoalgHom V.obj) (n • μ)) :
    Nonempty (D.functor.obj V ≅ characterObj (ι (π d) ^ n) hg.pow) := by
  obtain ⟨U, _, u, hu₀, hu, hU⟩ := hd.exists_simple_isHighestWeight hH T hl hdμ n
  obtain ⟨hU', ⟨e⟩⟩ := exists_functor_obj_iso_characterObj hH hl hD D hd hdμ hu₀ hu rfl hg.pow rfl
  have := simple_of_hasWeight hV
  obtain ⟨_, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus hH
  obtain ⟨f⟩ := (BorelTorus.nonempty_iso_iff F hV' hU).2 rfl
  let i : U ≅ corestrictObj (graphHom (.id k H) 1).toCoalgHom
      (corestrictObj (ofDegree k H (n * l μ)) U) :=
    isoOfLinearEquiv (LinearEquiv.refl k U) (mem_homSubmodule_of_forall_act_comm _ fun φ => by
      have h : (φ ∘ₗ (graphHom (.id k H) 1).toCoalgHom.toLinearMap) ∘ₗ
          (ofDegree k H (n * l μ)).toLinearMap = φ :=
        LinearMap.ext fun a => congrArg φ (graphHom_one_ofDegree (j := .id k H) a)
      exact ((act_corestrictObj (graphHom (.id k H) 1).toCoalgHom φ _).trans
        ((act_corestrictObj (ofDegree k H (n * l μ)) _ U).trans
          (congrArg (fun φ => act φ U) h))).symm)
  obtain ⟨j⟩ := nonempty_iso_of_hasWeight hV (hasWeight_ofDegree _ U) (f ≪≫ i)
  exact ⟨D.functor.mapIso ((levelRepresentations _).isoMk j) ≪≫ e⟩

end HighestPart

end MainEquivalence

end
