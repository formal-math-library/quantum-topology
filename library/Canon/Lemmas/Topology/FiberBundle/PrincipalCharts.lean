import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Order.Minimal

/-!
# Principal bundles by charts

Davis and Kirk define a principal `G`-bundle over `B` as a map `q : E → B` with a maximal collection
of charts `φ : U × G → q⁻¹(U)` over open sets of `B`, which cover `B`, can be restricted to smaller
open sets, and differ by left translations: `φ'(u, f) = φ(u, θ(u) f)` for a continuous function `θ`
with values in `G`.  Afterwards they find the right action of `G` on `E`.  The structure
`PrincipalBundle G B` starts from this action.  For a topological group the two notions are the
same: the charts that carry the action to right multiplication are such a maximal collection, and
every collection of charts determines the action.

## Main results

* `PrincipalBundle.IsChartCollection.existsUnique_mulAction`: the right action given by charts.
* `PrincipalBundle.maximal_iff_exists_principalBundle`: the two notions are the same.
-/

open Bundle MulOpposite Set

universe u

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]

/-- A collection of charts of the map `q`, each given by its inverse `q⁻¹(U) → U × G`, with the
properties of a fibre bundle with fibre `G` whose structure group `G` acts by left translations. -/
@[mk_iff]
structure IsChartCollection {E : Type u} [TopologicalSpace E] (q : E → B)
    (𝒜 : Set (Trivialization G q)) : Prop where
  /-- Every point of the base has a neighbourhood over which there is a chart. -/
  exists_mem : ∀ b, ∃ e ∈ 𝒜, b ∈ e.baseSet
  /-- The restriction of a chart over `U` to an open subset of `U` is a chart. -/
  restrOpen_mem : ∀ e ∈ 𝒜, ∀ (V : Set B) (hV : IsOpen V), V ⊆ e.baseSet → e.restrOpen V hV ∈ 𝒜
  /-- Two charts over the same set `U` differ by the left translations by the values of a continuous
  function on `U`. -/
  exists_transition : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, e.baseSet = e'.baseSet →
    ∃ θ : B → G, ContinuousOn θ e.baseSet ∧ ∀ u ∈ e.baseSet, ∀ f : G,
      e'.toOpenPartialHomeomorph.symm (u, f) = e.toOpenPartialHomeomorph.symm (u, θ u * f)

/-- The charts of a principal bundle: the local trivialisations that carry the action to right
multiplication. -/
def charts (P : PrincipalBundle.{u} G B) : Set (Trivialization G P.proj) :=
  {e | ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g}

section Transition

variable {E : Type u} [TopologicalSpace E] {q : E → B} {𝒜 : Set (Trivialization G q)}

/-- Two charts of a collection differ by a left translation over every point of the base over which
both are defined. -/
theorem IsChartCollection.exists_snd_eq (h : IsChartCollection q 𝒜) {e e' : Trivialization G q}
    (he : e ∈ 𝒜) (he' : e' ∈ 𝒜) {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) :
    ∃ θ : G, ∀ p, q p = b → (e p).2 = θ * (e' p).2 := by
  have hV : IsOpen (e.baseSet ∩ e'.baseSet) := e.open_baseSet.inter e'.open_baseSet
  obtain ⟨θ, -, hθ⟩ := h.exists_transition _ (h.restrOpen_mem e he _ hV inter_subset_left) _
    (h.restrOpen_mem e' he' _ hV inter_subset_right)
    ((inter_eq_right.2 inter_subset_left).trans (inter_eq_right.2 inter_subset_right).symm)
  refine ⟨θ b, fun p hp => ?_⟩
  subst hp
  have h1 : e'.toOpenPartialHomeomorph.symm (q p, (e' p).2) =
      e.toOpenPartialHomeomorph.symm (q p, θ (q p) * (e' p).2) :=
    hθ _ ⟨hb, hb, hb'⟩ _
  rw [e'.symm_apply_mk_proj (e'.mem_source.2 hb')] at h1
  conv_lhs => rw [h1, e.apply_symm_apply' hb]

end Transition

/-- The charts of a principal bundle form a maximal collection. -/
theorem maximal_charts [ContinuousMul G] (P : PrincipalBundle.{u} G B) :
    Maximal (IsChartCollection P.proj) P.charts := by
  refine ⟨⟨fun b => ?_, fun e he V hV _ p hp => he p hp.1, fun e he e' he' hee => ?_⟩,
    fun 𝒜 h𝒜 hle e he p hp g => ?_⟩
  · obtain ⟨e, hb, he⟩ := P.exists_trivialization b
    exact ⟨e, he, hb⟩
  · refine ⟨fun u => (e (e'.toOpenPartialHomeomorph.symm (u, 1))).2, ?_, fun u hu f => ?_⟩
    · refine continuous_snd.comp_continuousOn (e.continuousOn_toFun.comp
        (e'.continuousOn_symm_prodMk_left.mono hee.le) fun u hu => ?_)
      exact e.mem_source.2 ((e'.proj_symm_apply' (hee ▸ hu)).symm ▸ hu)
    · have hu' : u ∈ e'.baseSet := hee ▸ hu
      have hq := e'.proj_symm_apply' (x := (1 : G)) hu'
      have hs : e'.toOpenPartialHomeomorph.symm (u, 1) ∈ e.source := e.mem_source.2 (hq.symm ▸ hu)
      rw [P.symm_mk_eq_smul he' hu', P.symm_mk_eq_smul he hu, op_mul, mul_smul,
        ← P.symm_mk_eq_smul he hu]
      congr 1
      have := e.symm_apply_mk_proj hs
      rw [hq] at this
      exact this.symm
  · obtain ⟨e', hb', he'⟩ := P.exists_trivialization (P.proj p)
    obtain ⟨θ, hθ⟩ := h𝒜.exists_snd_eq he (hle he') (e.mem_source.1 hp) hb'
    rw [hθ _ (P.proj_smul _ _), hθ _ rfl, he' p (e'.mem_source.2 hb'), mul_assoc]

section Action

variable {E : Type u} [TopologicalSpace E] {q : E → B} {𝒜 : Set (Trivialization G q)}

/-- A right action of `G` on the total space that every chart of a collection carries to right
multiplication. -/
def IsChartAction (q : E → B) (𝒜 : Set (Trivialization G q)) (a : MulAction Gᵐᵒᵖ E) : Prop :=
  ∀ e ∈ 𝒜, ∀ p ∈ e.source, ∀ g : G, q (op g • p) = q p ∧ (e (op g • p)).2 = (e p).2 * g

/-- Every collection of charts determines an action of `G` on the total space from the right. -/
theorem IsChartCollection.existsUnique_mulAction (h : IsChartCollection q 𝒜) :
    ∃! a : MulAction Gᵐᵒᵖ E, IsChartAction q 𝒜 a := by
  choose e he hx using h.exists_mem
  have hsrc (p : E) : p ∈ (e (q p)).source := (e (q p)).mem_source.2 (hx _)
  let act (g : Gᵐᵒᵖ) (p : E) : E :=
    (e (q p)).toOpenPartialHomeomorph.symm (q p, (e (q p) p).2 * g.unop)
  have hact (g : Gᵐᵒᵖ) (p : E) : q (act g p) = q p := (e (q p)).proj_symm_apply' (hx _)
  have key {e' : Trivialization G q} (he' : e' ∈ 𝒜) (g : Gᵐᵒᵖ) {p : E} (hp : p ∈ e'.source) :
      (e' (act g p)).2 = (e' p).2 * g.unop := by
    obtain ⟨θ, hθ⟩ := h.exists_snd_eq he' (he (q p)) (e'.mem_source.1 hp) (hx _)
    rw [hθ _ (hact g p), hθ _ rfl, (e (q p)).apply_symm_apply' (hx _), mul_assoc]
  have ext {b : B} {p p' : E} (h1 : q p = b) (h2 : q p' = b) (h3 : (e b p).2 = (e b p').2) :
      p = p' := by
    have hp : p ∈ (e b).source := (e b).mem_source.2 (h1.symm ▸ hx b)
    have hp' : p' ∈ (e b).source := (e b).mem_source.2 (h2.symm ▸ hx b)
    exact (e b).injOn hp hp' (Prod.ext
      (((e b).coe_fst hp).trans ((h1.trans h2.symm).trans ((e b).coe_fst hp').symm)) h3)
  let a : MulAction Gᵐᵒᵖ E :=
    { smul := act
      one_smul := fun p => ext (hact 1 p) rfl ((key (he _) 1 (hsrc p)).trans (mul_one _))
      mul_smul := fun g g' p => ext (hact _ p) ((hact g _).trans (hact g' p)) (by
        have hs : act g' p ∈ (e (q p)).source := (e (q p)).mem_source.2 ((hact g' p).symm ▸ hx _)
        exact (key (he _) (g * g') (hsrc p)).trans ((mul_assoc _ _ _).symm.trans
          (((key (he _) g hs).trans (congrArg (· * g.unop) (key (he _) g' (hsrc p)))).symm))) }
  refine ⟨a, fun e' he' p hp g => ⟨hact (op g) p, key he' (op g) hp⟩, fun a' ha' => ?_⟩
  refine MulAction.ext (funext fun g => funext fun p => ?_)
  have h1 := ha' _ (he _) p (hsrc p) g.unop
  exact ext h1.1 (hact g p) (h1.2.trans (key (he _) g (hsrc p)).symm)

open Topology Filter in
/-- The action that a collection of charts carries to right multiplication is jointly continuous
when the multiplication of `G` is. -/
theorem IsChartCollection.continuousSMul [ContinuousMul G] (h : IsChartCollection q 𝒜)
    [a : MulAction Gᵐᵒᵖ E] (ha : IsChartAction q 𝒜 a) : ContinuousSMul Gᵐᵒᵖ E := by
  refine ⟨continuous_iff_continuousAt.2 ?_⟩
  rintro ⟨g₀, p₀⟩
  obtain ⟨e, he, hx⟩ := h.exists_mem (q p₀)
  have hp₀ : p₀ ∈ e.source := e.mem_source.2 hx
  have hsrc : ∀ᶠ x : Gᵐᵒᵖ × E in 𝓝 (g₀, p₀), x.2 ∈ e.source :=
    continuousAt_snd.eventually (e.open_source.mem_nhds hp₀)
  have hform : ∀ᶠ x : Gᵐᵒᵖ × E in 𝓝 (g₀, p₀),
      e.toOpenPartialHomeomorph.symm ((e x.2).1, (e x.2).2 * x.1.unop) = x.1 • x.2 := by
    filter_upwards [hsrc] with x hx
    obtain ⟨h1, h2⟩ := ha e he x.2 hx x.1.unop
    have hs : x.1 • x.2 ∈ e.source := e.mem_source.2 (h1.symm ▸ e.mem_source.1 hx)
    rw [op_unop] at h1 h2
    rw [← h2, e.coe_fst hx, ← h1]
    exact e.symm_apply_mk_proj hs
  refine ContinuousAt.congr ?_ hform
  have he₀ : ContinuousAt (fun x : Gᵐᵒᵖ × E => e x.2) (g₀, p₀) :=
    (e.continuousAt hp₀).comp continuousAt_snd
  refine ContinuousAt.comp (g := e.toOpenPartialHomeomorph.symm)
    (e.toOpenPartialHomeomorph.symm.continuousAt ?_) ((continuousAt_fst.comp he₀).prodMk
      ((continuousAt_snd.comp he₀).mul (continuous_unop.continuousAt.comp continuousAt_fst)))
  exact e.mem_target.2 ((e.coe_fst hp₀).symm ▸ hx)

end Action

variable [ContinuousMul G]

/-- **A principal bundle of the source is one of the library.** Let `G` be a topological group, `q` a
map from a space `E` to `B`, and `𝒜` a set of charts of `q`, that is, of homeomorphisms from
`q⁻¹(U)` to `U × G` over open sets `U` of `B`.  Then `𝒜` makes `q` a fibre bundle with fibre `G` and
structure group `G`, acting by left translations, if and only if there is a principal bundle of the
library with total space `E` and projection `q` for which `𝒜` consists of the charts that carry its
right action to right multiplication.  The former means that `𝒜` is maximal among the sets of charts
over a cover of `B` that contain the restrictions of their charts to smaller open sets, and in which
two charts over the same `U` differ by the left translations by a continuous function
`θ : U → G`. -/
theorem maximal_iff_exists_principalBundle {E : Type u} [TopologicalSpace E] {q : E → B}
    {𝒜 : Set (Trivialization G q)} :
    Maximal (fun 𝒞 : Set (Trivialization G q) => (∀ b, ∃ e ∈ 𝒞, b ∈ e.baseSet) ∧
        (∀ e ∈ 𝒞, ∀ (V : Set B) (hV : IsOpen V), V ⊆ e.baseSet → e.restrOpen V hV ∈ 𝒞) ∧
        ∀ e ∈ 𝒞, ∀ e' ∈ 𝒞, e.baseSet = e'.baseSet →
          ∃ θ : B → G, ContinuousOn θ e.baseSet ∧ ∀ u ∈ e.baseSet, ∀ f : G,
            e'.toOpenPartialHomeomorph.symm (u, f) =
              e.toOpenPartialHomeomorph.symm (u, θ u * f)) 𝒜 ↔
      ∃ (P : PrincipalBundle.{u} G B) (i : P.E ≃ₜ E), (∀ p, q (i p) = P.proj p) ∧
        𝒜 = {e | ∀ p, i p ∈ e.source → ∀ g : G, (e (i (op g • p))).2 = (e (i p)).2 * g} := by
  rw [← show IsChartCollection q = _ from funext fun 𝒞 => propext (isChartCollection_iff q 𝒞)]
  constructor
  · intro h
    obtain ⟨a, ha, -⟩ := h.1.existsUnique_mulAction
    have := h.1.continuousSMul ha
    let P : PrincipalBundle.{u} G B :=
      { E := E
        proj := q
        proj_smul := fun g p => by
          obtain ⟨e, he, hx⟩ := h.1.exists_mem (q p)
          exact (ha e he p (e.mem_source.2 hx) g.unop).1
        exists_trivialization := fun b => by
          obtain ⟨e, he, hx⟩ := h.1.exists_mem b
          exact ⟨e, hx, fun p hp g => (ha e he p hp g).2⟩ }
    have hP : 𝒜 ⊆ P.charts := fun e he p hp g => (ha e he p hp g).2
    exact ⟨P, .refl E, fun _ => rfl, hP.antisymm (h.2 P.maximal_charts.1 hP)⟩
  · rintro ⟨P, i, hi, rfl⟩
    obtain rfl : q = P.proj ∘ i.symm := funext fun x => by
      rw [Function.comp_apply, ← hi, i.apply_symm_apply]
    let : MulAction Gᵐᵒᵖ E := i.symm.toEquiv.mulAction Gᵐᵒᵖ
    have hs (g : Gᵐᵒᵖ) (x : E) : i.symm (g • x) = g • i.symm x := i.symm_apply_apply _
    have : ContinuousSMul Gᵐᵒᵖ E :=
      ⟨i.continuous.comp (continuous_fst.smul (i.symm.continuous.comp continuous_snd))⟩
    convert maximal_charts ({
      E := E
      proj := P.proj ∘ i.symm
      proj_smul := fun g x => by rw [Function.comp_apply, hs, P.proj_smul, Function.comp_apply]
      exists_trivialization := fun b => by
        obtain ⟨e, hb, he⟩ := P.exists_trivialization b
        refine ⟨e.compHomeomorph i.symm, hb, fun x hx g => ?_⟩
        have := he (i.symm x) hx g
        rw [← hs] at this
        exact this } : PrincipalBundle.{u} G B) using 1
    ext e
    refine i.toEquiv.forall_congr fun {p} => imp_congr_right fun _ => forall_congr' fun g => ?_
    have h : op g • i p = i (op g • p) := congrArg (fun x => i (op g • x)) (i.symm_apply_apply p)
    exact h ▸ Iff.rfl

end PrincipalBundle
