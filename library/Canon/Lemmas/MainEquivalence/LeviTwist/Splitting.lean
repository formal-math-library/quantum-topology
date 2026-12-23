import Canon.ClassicalLanglands.BorelTorus.Nilradical
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.Comodule.ActComm
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction
import Canon.Lemmas.SatakeTheory.Parabolic.Filtration
import Canon.Lemmas.SatakeTheory.Parabolic.LieAlgebra

/-!
# The Lie algebra of a group over the fixed subgroup of a cocharacter

Let a torus act on a group `G = Spec H` and let `M = Spec H'` be the fixed subgroup of a
cocharacter `l`.  The representation of `M` on the Lie algebra of `G` keeps the tangent vectors of
positive and of negative degree, so it is the sum of the Lie algebras of `M` and of the two
unipotent radicals.

## Main definitions

* `MainEquivalence.LeviTwist.radicalRep`: the Lie algebra of a unipotent radical as a representation
  of `M`.
* `MainEquivalence.LeviTwist.sumMap`: the sum of the three representations.

## Main results

* `MainEquivalence.LeviTwist.bijective_sumMap`.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic WithConv
open scoped TensorProduct

namespace MainEquivalence.LeviTwist

variable {k H H' X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [AddCommGroup X] (T : CharacterAction k H X) {l m : X →+ ℤ}

/-- A tangent vector is the sum of its parts of degree zero, of positive and of negative degree. -/
theorem add_add_eq_iff {η ξ ζ χ : PointDerivation k H} (hη : η ∈ idealLie k (fixedIdeal T l))
    (hξ : ξ ∈ idealLie k (unipotentIdeal T l)) (hζ : ζ ∈ idealLie k (unipotentIdeal T (-l))) :
    η + (ξ + ζ) = χ ↔ η = derivationPart T (fun x => l x = 0) χ ∧
      ξ = derivationPart T (fun x => 0 < l x) χ ∧ ζ = derivationPart T (fun x => l x < 0) χ := by
  rw [mem_idealLie_fixedIdeal] at hη
  rw [mem_idealLie_unipotentIdeal] at hξ hζ
  have ext_iff : ∀ {α β : PointDerivation k H}, α = β ↔ ∀ x, ∀ a ∈ T.grading x,
      PointDerivation.toForm k H α a = PointDerivation.toForm k H β a := fun {α β} =>
    ⟨fun h x a _ => by rw [h], fun h => PointDerivation.ext fun a => LinearMap.congr_fun
      (linearMap_ext_grading T (f := PointDerivation.toForm k H α)
        (g := PointDerivation.toForm k H β) h) a⟩
  simp only [ext_iff, map_add, LinearMap.add_apply, ← forall_and]
  refine forall₃_congr fun x a ha => ?_
  rw [toForm_derivationPart T _ χ ha, toForm_derivationPart T _ χ ha,
    toForm_derivationPart T _ χ ha]
  rcases lt_trichotomy (l x) 0 with h | h | h
  · rw [hη x h.ne a ha, hξ x h.le a ha]
    simp [h.ne, h.le, h]
  · rw [hξ x h.le a ha, hζ x (by simp [h]) a ha]
    simp [h]
  · rw [hη x h.ne' a ha, hζ x (by simpa using h.le) a ha]
    simp [h.ne', h.le, h]

variable [Algebra.FiniteType k H]

/-- The forms that vanish on the ideal of the fixed points of `l` keep the Lie algebra of the points
with limit `1` under a cocharacter `m` that is trivial where `l` is. -/
theorem act_mem_idealLie (hm : ∀ x, l x = 0 → m x = 0) {φ : H →ₗ[k] k}
    (hφ : ∀ a ∈ fixedIdeal T l, φ a = 0) {ξ : PointDerivation k H}
    (hξ : ξ ∈ idealLie k (unipotentIdeal T m)) :
    FDComod.act φ (adjointComodule k H) ξ ∈ idealLie k (unipotentIdeal T m) := by
  classical
  rw [mem_idealLie_unipotentIdeal] at hξ
  refine (mem_idealLie_unipotentIdeal T m).2 fun x hx a ha => ?_
  refine (toForm_convAction_adjointComodule (toConv φ) ξ a).trans ?_
  have h := conjugationCoaction_mem T ha
  generalize conjugationCoaction k H a = z at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, w, hvw, d, hd, e, he, rfl⟩ := hz
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, ofConv_toConv]
    by_cases hw : l w = 0
    · rw [hξ v (by rw [← hvw, map_add, hm w hw, add_zero] at hx; exact hx) d hd, zero_smul]
    · rw [hφ e (Ideal.subset_span ⟨w, hw, he⟩), smul_zero]
  | zero => simp
  | add z z' _ _ hz hz' => simp only [map_add, hz, hz', add_zero]
  | smul c z _ hz => simp only [map_smul, hz, smul_zero]

variable (π : H →ₐc[k] H')

omit [Algebra.FiniteType k H] in
/-- The forms on a subgroup act through forms on the group. -/
theorem act_restrict (V : FDComod.{u, u} k H) (φ : H' →ₗ[k] k) (v : V) :
    FDComod.act φ (V.restrict π.toCoalgHom) v =
      FDComod.act (φ ∘ₗ π.toCoalgHom.toLinearMap) V v :=
  congrArg (TensorProduct.rid k _) (LinearMap.lTensor_comp_apply _ _ _ _).symm

variable {π} (hπ : ∀ a ∈ fixedIdeal T l, π a = 0)

include hπ in
/-- The coaction of the fixed subgroup keeps the unipotent radical. -/
theorem coact_mem_idealLie (hm : ∀ x, l x = 0 → m x = 0) (ξ : PointDerivation k H)
    (hξ : ξ ∈ (idealLie k (unipotentIdeal T m)).toSubmodule) :
    ((adjointComodule k H).restrict π.toCoalgHom).coact ξ ∈
      LinearMap.range ((idealLie k (unipotentIdeal T m)).toSubmodule.subtype.rTensor H') :=
  FDComod.coact_mem_range_rTensor_subtype ((adjointComodule k H).restrict π.toCoalgHom)
    (idealLie k (unipotentIdeal T m)).toSubmodule
    (fun φ w hw => by
      refine (act_restrict π _ φ w).symm ▸ act_mem_idealLie T hm (fun a ha => ?_) hw
      exact (congrArg φ (hπ a ha)).trans (map_zero φ)) ⟨ξ, hξ⟩

/-- The Lie algebra of the unipotent radical of a cocharacter `m`, as a representation of the fixed
subgroup of `l`. -/
def radicalRep (hm : ∀ x, l x = 0 → m x = 0) : FDComod k H' :=
  ((adjointComodule k H).restrict π.toCoalgHom).subrep
    (idealLie k (unipotentIdeal T m)).toSubmodule (coact_mem_idealLie T hπ hm)

/-- Its inclusion. -/
def radicalInclusion (hm : ∀ x, l x = 0 → m x = 0) :
    radicalRep T hπ hm ⟶ (adjointComodule k H).restrict π.toCoalgHom :=
  FDComod.ofHom (M := radicalRep T hπ hm) (idealLie k (unipotentIdeal T m)).toSubmodule.subtype
    (LinearMap.ext fun w => (FDComod.rTensor_subtype_sub_coact _ _
      (coact_mem_idealLie T hπ hm) w).symm)

variable [Algebra.FiniteType k H']

variable (π) in
/-- The Lie algebra of a subgroup in that of the group. -/
def subgroupInclusion : adjointComodule k H' ⟶ (adjointComodule k H).restrict π.toCoalgHom :=
  FDComod.ofHom (M := adjointComodule k H') (N := (adjointComodule k H).restrict π.toCoalgHom)
    (PointDerivation.map π).toLinearMap
    (LinearMap.ext fun η => (LanglandsSpectral.rTensor_map_adjointCoact π η).symm)

omit T in
/-- The opposite of a cocharacter is trivial where the cocharacter is. -/
theorem neg_apply_eq_zero (x : X) (hx : l x = 0) : (-l) x = 0 := by
  rw [AddMonoidHom.neg_apply, hx, neg_zero]

/-- The sum of the tangent vectors of the fixed subgroup and of the two unipotent radicals. -/
def sumMap : FDComod.prod (adjointComodule k H')
      (FDComod.prod (radicalRep T hπ fun _ h => h) (radicalRep T hπ neg_apply_eq_zero)) ⟶
    (adjointComodule k H).restrict π.toCoalgHom :=
  FDComod.prodFst _ _ ≫ subgroupInclusion π + FDComod.prodSnd _ _ ≫
    (FDComod.prodFst _ _ ≫ radicalInclusion T hπ _ +
      FDComod.prodSnd _ _ ≫ radicalInclusion T hπ _)

/-- The sum map is bijective, when the Lie algebra of the subgroup is that of the fixed subgroup. -/
theorem bijective_sumMap (hinj : Function.Injective (PointDerivation.map π))
    (hrange : ∀ ξ, ξ ∈ idealLie k (fixedIdeal T l) ↔ ∃ η, PointDerivation.map π η = ξ) :
    Function.Bijective (FDComod.Hom.toLinearMap (sumMap T hπ)) := by
  have key := fun (η : PointDerivation k H')
    (ξ : (idealLie k (unipotentIdeal T l)).toSubmodule)
    (ζ : (idealLie k (unipotentIdeal T (-l))).toSubmodule) χ =>
      add_add_eq_iff T (χ := χ) ((hrange _).2 ⟨η, rfl⟩) ξ.2 ζ.2
  refine ⟨?_, fun (χ : PointDerivation k H) => ?_⟩
  · rintro ⟨η, ξ, ζ⟩ ⟨η', ξ', ζ'⟩ h
    obtain ⟨h₁, h₂, h₃⟩ := (key η ξ ζ _).1 h
    obtain ⟨h₁', h₂', h₃'⟩ := (key η' ξ' ζ' _).1 rfl
    exact Prod.ext (hinj (h₁.trans h₁'.symm))
      (Prod.ext (Subtype.ext (h₂.trans h₂'.symm)) (Subtype.ext (h₃.trans h₃'.symm)))
  · have h₁ : derivationPart T (fun x => l x = 0) χ ∈ idealLie k (fixedIdeal T l) :=
      (mem_idealLie_fixedIdeal T l).2 fun x hx a ha => by
        rw [toForm_derivationPart T _ _ ha, if_neg hx]
    have h₂ : derivationPart T (fun x => 0 < l x) χ ∈ idealLie k (unipotentIdeal T l) :=
      (mem_idealLie_unipotentIdeal T l).2 fun x hx a ha => by
        rw [toForm_derivationPart T _ _ ha, if_neg hx.not_gt]
    have h₃ : derivationPart T (fun x => l x < 0) χ ∈ idealLie k (unipotentIdeal T (-l)) :=
      (mem_idealLie_unipotentIdeal T (-l)).2 fun x hx a ha => by
        rw [toForm_derivationPart T _ _ ha, if_neg (by simpa using hx)]
    obtain ⟨η, hη⟩ := (hrange _).1 h₁
    exact ⟨(η, ⟨_, h₂⟩, ⟨_, h₃⟩), (key η ⟨_, h₂⟩ ⟨_, h₃⟩ χ).2 ⟨hη, rfl, rfl⟩⟩

end MainEquivalence.LeviTwist
