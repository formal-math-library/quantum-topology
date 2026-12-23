/-
Extensions of sheaves of modules with disjoint supports split.
-/
import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Extensions with disjoint supports

An extension of a sheaf of modules by a sheaf of modules, the two vanishing outside disjoint closed
subsets, splits. For the Satake category this is the case of an intermediate extension whose orbit
closure misses the base point; it needs no knowledge of the connected components.

## Main results

* `SheafOfModules.bijective_res_of_isZero_over`: sections are determined away from the support.
* `SheafOfModules.eq_zero_of_over_eq_zero`: so are morphisms.
* `SheafOfModules.exists_retraction_of_disjoint_supports`: the splitting.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M : SheafOfModules.{u} R} {W W' : Opens X}

/-- A sheaf of modules vanishing on `W'` has on any open the sections it has on the trace of an
open `W` that covers the space together with `W'`. -/
theorem bijective_res_of_isZero_over (hM : IsZero (M.over W')) (hWW : W ⊔ W' = ⊤) (V : Opens X) :
    Function.Bijective (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.val.presheaf, M.isSheaf⟩
  let U : Bool → Opens X := fun b => cond b (V ⊓ W) (V ⊓ W')
  have hU : ∀ b, U b ≤ V := fun b => by cases b <;> exact inf_le_left
  have hsub : ∀ {O : Opens X}, O ≤ W' → Subsingleton (M.val.obj (op O)) :=
    fun {O} hO => (isZero_over_iff M).1 hM O hO
  have hcover : V ≤ iSup U := by
    intro x hx
    have hx' : x ∈ W ⊔ W' := by rw [hWW]; exact Opens.mem_top x
    rcases hx' with h | h
    · exact Opens.mem_iSup.2 ⟨true, hx, h⟩
    · exact Opens.mem_iSup.2 ⟨false, hx, h⟩
  refine ⟨fun s t hst => F.eq_of_locally_eq' U V (fun b => homOfLE (hU b)) hcover s t fun b => ?_,
    fun s => ?_⟩
  · cases b
    · exact (hsub inf_le_right).elim _ _
    · exact hst
  · let sf : ∀ b, M.val.obj (op (U b)) := fun b => match b with
      | true => s
      | false => 0
    obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' U V (fun b => homOfLE (hU b)) hcover sf fun a b => by
      cases a <;> cases b
      · rfl
      · exact (hsub (inf_le_left.trans inf_le_right)).elim _ _
      · exact (hsub (inf_le_right.trans inf_le_right)).elim _ _
      · rfl
    exact ⟨t, ht true⟩

/-- A morphism into a sheaf whose sections are determined on `W` is zero if it is zero over
`W`. -/
theorem eq_zero_of_over_eq_zero {K B : SheafOfModules.{u} R}
    (hB : ∀ V : Opens X, Function.Injective
      (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (f : K ⟶ B) (hf : f.over W = 0) : f = 0 := by
  ext ⟨V⟩ s
  refine hB V ?_
  rw [← PresheafOfModules.naturality_apply]
  refine Eq.trans ?_ (map_zero (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op).hom).symm
  exact congr(($hf).val.app (op (Over.mk (homOfLE (inf_le_right : V ⊓ W ≤ W))))
    (K.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s))

/-- An extension of sheaves of modules, the sub and the quotient vanishing on two opens that
cover the space, splits. -/
theorem exists_retraction_of_disjoint_supports {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : S.ShortExact) (h₁ : IsZero (S.X₁.over W')) (h₃ : IsZero (S.X₃.over W))
    (hWW : W ⊔ W' = ⊤) : ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  have hB := bijective_res_of_isZero_over h₁ hWW
  have : PreservesColimitsOfSize.{0, 0} (overFunctor.{u} R W) :=
    (overPushforwardOverAdj.{u} (R := R) W).leftAdjoint_preservesColimits
  have := hS.mono_f
  have := hS.epi_g
  have hepi : Epi ((overFunctor R W).map S.f) := by
    have hc := isColimitCoforkMapOfIsColimit' (overFunctor R W) S.zero hS.gIsCokernel
    refine Preadditive.epi_of_cancel_zero _ fun {Z} m hm => ?_
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hc m hm
    rw [← hl, h₃.eq_of_src l 0, comp_zero]
  have hmono : Mono ((overFunctor R W).map S.f) :=
    (overFunctor R W).map_mono S.f
  have : IsIso ((overFunctor R W).map S.f) := isIso_of_mono_of_epi _
  obtain ⟨r, hr⟩ := exists_over_map_eq (K := S.X₂) (B := S.X₁) hB
    (inv ((overFunctor R W).map S.f))
  refine ⟨r, sub_eq_zero.1 (eq_zero_of_over_eq_zero (W := W) (fun V => (hB V).1) _ ?_)⟩
  change (overFunctor R W).map (S.f ≫ r - 𝟙 S.X₁) = 0
  rw [Functor.map_sub, Functor.map_comp, show (overFunctor R W).map r = _ from hr,
    IsIso.hom_inv_id, CategoryTheory.Functor.map_id, sub_self]

end SheafOfModules
