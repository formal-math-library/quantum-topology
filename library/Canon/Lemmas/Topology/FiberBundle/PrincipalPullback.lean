/-
Pull-backs of principal bundles.
-/
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Pull-backs of principal bundles

* `PrincipalBundle.pullback P f`: the pull-back of the principal bundle `P` over `B` along a
  continuous map `f : X → B`, with total space the pairs of a point `x` of `X` and a point of `P`
  over `f x`.
* `PrincipalBundle.pullback_exists_section_iff`: its sections are the lifts of `f`.
-/

open Bundle MulOpposite Set

universe u

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {X : Type u} [TopologicalSpace X]

/-- The action on the total space of the pull-back. -/
@[reducible]
def pullbackMulAction (P : PrincipalBundle.{u} G B) (f : X → B) :
    MulAction Gᵐᵒᵖ {q : X × P.E // P.proj q.2 = f q.1} where
  smul g q := ⟨(q.1.1, g • q.1.2), (P.proj_smul g q.1.2).trans q.2⟩
  one_smul _ := Subtype.ext (Prod.ext rfl (one_smul _ _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl (mul_smul _ _ _))

/-- The pull-back of a local trivialisation along a continuous map. -/
theorem exists_trivialization_pullback (P : PrincipalBundle.{u} G B) (f : C(X, B))
    (e : Trivialization G P.proj) :
    ∃ e' : Trivialization G fun q : {q : X × P.E // P.proj q.2 = f q.1} => q.1.1,
      e'.baseSet = f ⁻¹' e.baseSet ∧ ∀ q, e' q = (q.1.1, (e q.1.2).2) := by
  have hinv : ∀ y : X × G, ∃ z : P.E, P.proj z = f y.1 ∧
      (f y.1 ∈ e.baseSet → z = e.toOpenPartialHomeomorph.symm (f y.1, y.2)) := fun y => by
    by_cases h : f y.1 ∈ e.baseSet
    · exact ⟨_, e.proj_symm_apply' h, fun _ => rfl⟩
    · obtain ⟨z, hz⟩ := P.surjective_proj (f y.1)
      exact ⟨z, hz, fun h' => absurd h' h⟩
  choose inv hproj hval using hinv
  have hsrc : ∀ q : {q : X × P.E // P.proj q.2 = f q.1}, f q.1.1 ∈ e.baseSet →
      q.1.2 ∈ e.source := fun q h => e.mem_source.2 (q.2.symm ▸ h)
  exact ⟨
    { toFun := fun q => (q.1.1, (e q.1.2).2)
      invFun := fun y => ⟨(y.1, inv y), hproj y⟩
      source := {q | f q.1.1 ∈ e.baseSet}
      target := (f ⁻¹' e.baseSet) ×ˢ univ
      map_source' := fun _ h => ⟨h, Set.mem_univ _⟩
      map_target' := fun _ h => h.1
      left_inv' := fun q h => Subtype.ext (Prod.ext rfl (by
        change inv (q.1.1, (e q.1.2).2) = q.1.2
        rw [hval (q.1.1, (e q.1.2).2) h, ← q.2]
        exact e.symm_apply_mk_proj (hsrc q h)))
      right_inv' := fun y h => Prod.ext rfl (by
        change (e (inv y)).2 = y.2
        rw [hval _ h.1, e.apply_symm_apply' h.1])
      open_source := (e.open_baseSet.preimage f.continuous).preimage
        (continuous_fst.comp continuous_subtype_val)
      open_target := (e.open_baseSet.preimage f.continuous).prod isOpen_univ
      continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
        ((continuous_snd.comp_continuousOn e.toOpenPartialHomeomorph.continuousOn).comp
          (continuous_snd.comp continuous_subtype_val).continuousOn hsrc)
      continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
        (continuous_fst.continuousOn.prodMk (ContinuousOn.congr
          (e.toOpenPartialHomeomorph.continuousOn_symm.comp
            ((f.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
            fun y hy => e.mem_target.2 hy.1) fun y hy => hval y hy.1))
      baseSet := f ⁻¹' e.baseSet
      open_baseSet := e.open_baseSet.preimage f.continuous
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }, rfl, fun _ => rfl⟩

/-- The pull-back of a principal bundle along a continuous map. -/
noncomputable def pullback (P : PrincipalBundle.{u} G B) (f : C(X, B)) : PrincipalBundle.{u} G X :=
  letI := P.pullbackMulAction f
  { E := {q : X × P.E // P.proj q.2 = f q.1}
    continuousSMul := ⟨((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp (continuous_subtype_val.comp
        continuous_snd)))).subtype_mk _⟩
    proj := fun q => q.1.1
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun b => by
      obtain ⟨e, hb, he⟩ := P.exists_trivialization (f b)
      obtain ⟨e', hb', he'⟩ := P.exists_trivialization_pullback f e
      refine ⟨e', hb' ▸ hb, fun q h g => ?_⟩
      rw [he', he']
      refine he q.1.2 (e.mem_source.2 ?_) g
      rwa [q.2, ← mem_preimage, ← hb', ← e'.mem_source] }

/-- The sections of the pull-back along a map `g` into the new base are the lifts of `f ∘ g`. -/
theorem pullback_exists_section_iff (P : PrincipalBundle.{u} G B) (f : C(X, B)) {Z : Type*}
    [TopologicalSpace Z] (g : C(Z, X)) :
    (∃ σ : Z → (P.pullback f).E, Continuous σ ∧ ∀ z, (P.pullback f).proj (σ z) = g z) ↔
      ∃ σ : Z → P.E, Continuous σ ∧ ∀ z, P.proj (σ z) = f (g z) := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    exact ⟨fun z => (σ z).1.2, continuous_snd.comp (continuous_subtype_val.comp hσ),
      fun z => (σ z).2.trans (congrArg f (h z))⟩
  · rintro ⟨σ, hσ, h⟩
    exact ⟨fun z => ⟨(g z, σ z), h z⟩, (g.continuous.prodMk hσ).subtype_mk _, fun _ => rfl⟩

end PrincipalBundle
