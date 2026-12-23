/-
Families of complex structures on a capped surface up to diffeomorphisms of the bordered surface.
-/
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Lemmas.StableMappingClass.Classifying.Homology
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Parametrisations
import Canon.Lemmas.StableMappingClass.Recon.Structures.MetricSimplices
import Canon.Lemmas.StableMappingClass.Recon.Structures.Pullback

/-!
# Complex structures up to diffeomorphisms fixed near the discs

The families of diffeomorphisms of a bordered surface that are the identity near the boundary,
extended over the discs of a capping, act on the families of normalised metrics of the closed
surface.  The action is free, as a holomorphic map of a connected surface which is the identity
on an open set is the identity, and the families of metrics are contractible, so the orbits are
the quotient of a contractible simplicial set by a free action.

## Main definitions

* `StableMappingClass.Recon.pullFamily`: the action.
* `StableMappingClass.Recon.metricOrbits κ hg₀ o`: the orbits.
* `StableMappingClass.Recon.metricAction`: the action with its quotient.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open CartesianMonoidalCategory (toUnit)
open StableMappingClass.Classifying
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint simplexPoint_val)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {n l m : ℕ} (κ : QuantumRep.Capping S X n)

/-- A family of diffeomorphisms of the bordered surface extended over the discs. -/
def extendedFamily (a : diffeoFamilies o l) (s : ExtSimplex l) : X → X :=
  StableMappingClass.extendMap κ.map ⇑(a.1 s : S ≃ₜ S)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- The extension of a product. -/
theorem extendedFamily_mul (a b : diffeoFamilies o l) (s : ExtSimplex l) (y : X) :
    extendedFamily κ (a * b) s y = extendedFamily κ a s (extendedFamily κ b s y) :=
  (extendMap_extendMap κ.injective_map ⇑(a.1 s : S ≃ₜ S) ⇑(b.1 s : S ≃ₜ S) y).symm

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- The extension of the identity. -/
theorem extendedFamily_one (s : ExtSimplex l) :
    extendedFamily κ (1 : diffeoFamilies o l) s = id :=
  funext (extendMap_of_forall_eq κ.injective_map fun _ => rfl)

omit [CompactSpace X] in
/-- **Extended families are smooth.** -/
theorem contMDiff_extendedFamily (a : diffeoFamilies o l) :
    ContMDiff (𝓘(ℝ, Fin (l + 1) → ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun w : (Fin (l + 1) → ℝ) × X => extendedFamily κ a (simplexPoint w.1) w.2 := by
  intro w
  obtain ⟨v, y⟩ := w
  have hec := κ.contMDiff_map.continuous
  by_cases hy : y ∈ range κ.map
  · obtain ⟨x, rfl⟩ := hy
    by_cases hx : x ∈ (𝓡∂ 2).boundary S
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      obtain ⟨W, hW, O, hO, hWO⟩ :=
        mem_nhds_prod_iff.1 (a.2.near x hx (simplexPoint v))
      obtain ⟨W', hW'W, hW'o, hxW'⟩ := mem_nhds_iff.1 hW
      have hK : IsClosed (κ.map '' W'ᶜ) := (hW'o.isClosed_compl.isCompact.image hec).isClosed
      have hb : κ.map x ∉ κ.map '' W'ᶜ := fun ⟨z, hz, h⟩ => hz (κ.injective_map h ▸ hxW')
      filter_upwards [((continuous_simplexPoint.comp continuous_fst).continuousAt
        (x := (v, κ.map x))).preimage_mem_nhds hO,
        continuous_snd.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hb)] with z hz hz'
      change StableMappingClass.extendMap κ.map ⇑(a.1 (simplexPoint z.1) : S ≃ₜ S) z.2 = z.2
      by_cases hr : z.2 ∈ range κ.map
      · obtain ⟨x', hx'⟩ := hr
        have hin : x' ∈ W' := by_contra fun h => hz' ⟨x', h, hx'⟩
        rw [← hx', extendMap_apply κ.injective_map]
        exact congrArg κ.map
          (hWO (show (x', simplexPoint z.1) ∈ W ×ˢ O from ⟨hW'W hin, hz⟩))
      · exact extendMap_of_notMem _ _ hr
    · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hx
      have hloc := isLocalDiffeomorphAt_of_interior κ.contMDiff_map κ.bijective_mfderiv_map hx
      have h₁ : ContMDiffAt (𝓘(ℝ, Fin (l + 1) → ℝ).prod (𝓡 2))
          ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) ∞
          (fun w : (Fin (l + 1) → ℝ) × X => (hloc.localInverse w.2, w.1)) (v, κ.map x) :=
        (hloc.localInverse_contMDiffAt.comp (f := Prod.snd) (v, κ.map x)
          contMDiffAt_snd).prodMk contMDiffAt_fst
      refine ((κ.contMDiff_map _).comp (v, κ.map x)
        ((a.2.contMDiff _).comp (v, κ.map x) h₁)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)] with z hz
      change StableMappingClass.extendMap κ.map ⇑(a.1 (simplexPoint z.1) : S ≃ₜ S) z.2 = _
      conv_lhs => rw [← hloc.localInverse_right_inv hz]
      rw [extendMap_apply κ.injective_map]
      rfl
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isCompact_range hec).isClosed.isOpen_compl.mem_nhds hy)] with z hz
    exact extendMap_of_notMem _ _ hz

omit [CompactSpace X] in
/-- Members of an extended family are smooth. -/
theorem contMDiff_extendedFamily_apply (a : diffeoFamilies o l) (s : ExtSimplex l) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (extendedFamily κ a s) := by
  have h : ContMDiff (𝓡 2) (𝓡 2) ∞ fun y => extendedFamily κ a (simplexPoint s.1) y :=
    (contMDiff_extendedFamily κ a).comp (contMDiff_const.prodMk contMDiff_id)
  rwa [simplexPoint_val] at h

omit [CompactSpace X] in
/-- Extended families have injective differentials. -/
theorem injective_planeDeriv_extendedFamily (a : diffeoFamilies o l) (s : ExtSimplex l) (y : X) :
    Function.Injective (planeDeriv (extendedFamily κ a s) y) := by
  have hd : ∀ b : diffeoFamilies o l, MDifferentiable (𝓡 2) (𝓡 2) (extendedFamily κ b s) :=
    fun b => (contMDiff_extendedFamily_apply κ b s).mdifferentiable (by simp)
  have e : extendedFamily κ a⁻¹ s ∘ extendedFamily κ a s = id := by
    funext z
    rw [comp_apply, ← extendedFamily_mul, inv_mul_cancel, extendedFamily_one]
  have hc := mfderiv_comp y (hd a⁻¹ _) (hd a y)
  rw [e, mfderiv_id] at hc
  intro u u' h
  have hu := DFunLike.congr_fun hc u
  have hu' := DFunLike.congr_fun hc u'
  exact hu.trans ((congrArg _ h).trans hu'.symm)

/-- The pullback of a family of metrics by the inverse of a family of diffeomorphisms,
normalised. -/
def pullFamily (g₀ : MetricField X) (a : diffeoFamilies o l) (g : X → ExtSimplex l → PlaneForm) :
    X → ExtSimplex l → PlaneForm :=
  fun x s => normalise g₀ (pullbackField (extendedFamily κ a⁻¹ s) fun y => g y s) x

variable {g₀ : MetricField X}

omit [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X] in
/-- The areas of a normalised family are positive. -/
theorem formDet_pos_of_good {g : X → ExtSimplex l → PlaneForm} (hg : (metricClass g₀).good l g)
    (x : X) (s : ExtSimplex l) : 0 < formDet (g x s) := by
  have hs := hg.1.symm s.1 trivial x
  have hp := hg.1.pos s.1 trivial x
  simp only [ambientFamily, simplexPoint_val] at hs hp
  exact formDet_pos hs hp

variable (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
  IsMetricFamilyOn (univ : Set P) fun _ => g₀)

omit [CompactSpace X] in
include hg₀ in
/-- The action keeps families of normalised metrics. -/
theorem good_pullFamily (a : diffeoFamilies o l) {g : X → ExtSimplex l → PlaneForm}
    (hg : (metricClass g₀).good l g) : (metricClass g₀).good l (pullFamily κ g₀ a g) := by
  have h := IsMetricFamilyOn.pullback isOpen_univ hg.1
    (f := fun v => extendedFamily κ a⁻¹ (simplexPoint v))
    (contMDiff_extendedFamily κ a⁻¹).contMDiffOn
    fun v _ y => injective_planeDeriv_extendedFamily κ a⁻¹ _ y
  refine ⟨(hg₀ _).normalise h, fun x s => formDet_normalise ?_ ?_⟩
  · exact formDet_pos ((hg₀ ℝ).symm 0 trivial x) ((hg₀ ℝ).pos 0 trivial x)
  · have e : formDet ((fun v => pullbackField (extendedFamily κ a⁻¹ (simplexPoint v))
        (ambientFamily g v)) s.1 x) =
        formDet (pullbackField (extendedFamily κ a⁻¹ s) (fun y => g y s) x) := by
      change formDet (pullbackField (extendedFamily κ a⁻¹ (simplexPoint s.1))
        (fun y => g y (simplexPoint s.1)) x) = _
      rw [simplexPoint_val]
    rw [← e]
    exact formDet_pos (h.symm s.1 trivial x) (h.pos s.1 trivial x)

omit [CompactSpace X] in
include hg₀ in
/-- The action of a product. -/
theorem pullFamily_mul (a b : diffeoFamilies o l) {g : X → ExtSimplex l → PlaneForm}
    (hg : (metricClass g₀).good l g) :
    pullFamily κ g₀ (a * b) g = pullFamily κ g₀ a (pullFamily κ g₀ b g) := by
  funext x s
  have hd : ∀ c : diffeoFamilies o l, MDifferentiable (𝓡 2) (𝓡 2) (extendedFamily κ c s) :=
    fun c => (contMDiff_extendedFamily_apply κ c s).mdifferentiable (by simp)
  have e : extendedFamily κ (a * b)⁻¹ s = extendedFamily κ b⁻¹ s ∘ extendedFamily κ a⁻¹ s := by
    funext z
    rw [mul_inv_rev]
    exact extendedFamily_mul κ _ _ s z
  have e' : pullbackField (extendedFamily κ (a * b)⁻¹ s) (fun y => g y s) =
      pullbackField (extendedFamily κ a⁻¹ s)
        (pullbackField (extendedFamily κ b⁻¹ s) fun y => g y s) := by
    funext y
    rw [e]
    exact pullbackField_comp _ (hd a⁻¹ y) (hd b⁻¹ _)
  have hpos : ∀ y, 0 < formDet (pullbackField (extendedFamily κ b⁻¹ s) (fun z => g z s) y) := by
    intro y
    have hs := hg.1.symm s.1 trivial (extendedFamily κ b⁻¹ s y)
    have hp := hg.1.pos s.1 trivial (extendedFamily κ b⁻¹ s y)
    simp only [ambientFamily, simplexPoint_val] at hs hp
    refine formDet_pos (fun u v => hs _ _) fun u hu => hp _ fun h0 => hu ?_
    exact injective_planeDeriv_extendedFamily κ b⁻¹ s y (h0.trans (map_zero _).symm)
  change normalise g₀ (pullbackField (extendedFamily κ (a * b)⁻¹ s) fun y => g y s) x =
    normalise g₀ (pullbackField (extendedFamily κ a⁻¹ s)
      (normalise g₀ (pullbackField (extendedFamily κ b⁻¹ s) fun y => g y s))) x
  rw [e', normalise_pullbackField_normalise _
    (fun y => formDet_pos ((hg₀ ℝ).symm 0 trivial y) ((hg₀ ℝ).pos 0 trivial y)) hpos]

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] [CompactSpace X] in
include hg₀ in
/-- The action of one. -/
theorem pullFamily_one {g : X → ExtSimplex l → PlaneForm} (hg : (metricClass g₀).good l g) :
    pullFamily κ g₀ (1 : diffeoFamilies o l) g = g := by
  funext x s
  have e : pullbackField (id : X → X) (fun y => g y s) = fun y => g y s := by
    funext y
    ext u v
    change g (id y) s ((mfderiv (𝓡 2) (𝓡 2) (id : X → X) y : Plane →L[ℝ] Plane) u)
      ((mfderiv (𝓡 2) (𝓡 2) (id : X → X) y : Plane →L[ℝ] Plane) v) = g y s u v
    rw [mfderiv_id]
    rfl
  change normalise g₀ (pullbackField (extendedFamily κ (1 : diffeoFamilies o l)⁻¹ s)
    fun y => g y s) x = g x s
  rw [inv_one, extendedFamily_one, e, normalise_eq_self
    (fun y => formDet_pos ((hg₀ ℝ).symm 0 trivial y) ((hg₀ ℝ).pos 0 trivial y))
    fun y => hg.2 y s]

variable (o) in
include hg₀ in
/-- Families of metrics in one orbit. -/
def orbitSetoid (d : SimplexCategoryᵒᵖ) : Setoid ((metricClass g₀).toSSet.obj d) where
  r g g' := ∃ a : diffeoFamilies o d.unop.len, pullFamily κ g₀ a g.1 = g'.1
  iseqv :=
    { refl := fun g => ⟨1, pullFamily_one κ hg₀ g.2⟩
      symm := fun {g g'} ⟨a, h⟩ => ⟨a⁻¹, by
        rw [← h, ← pullFamily_mul κ hg₀ _ _ g.2, inv_mul_cancel, pullFamily_one κ hg₀ g.2]⟩
      trans := fun {g g' g''} ⟨a, h⟩ ⟨b, h'⟩ => ⟨b * a, by
        rw [pullFamily_mul κ hg₀ _ _ g.2, h, h']⟩ }

omit [CompactSpace X] [IsManifold (𝓡 2) ∞ X] [T2Space X] in
/-- The action commutes with the operators. -/
theorem pullFamily_map (θ : Fin (m + 1) → Fin (l + 1)) (a : diffeoFamilies o l)
    (g : X → ExtSimplex l → PlaneForm) :
    (fun x s => pullFamily κ g₀ a g x (ExtSimplex.map θ s)) =
      pullFamily κ g₀ (pullbackFamily θ a) fun x s => g x (ExtSimplex.map θ s) :=
  rfl

variable (o) in
include hg₀ in
/-- The simplicial set of families of complex structures up to families of diffeomorphisms that
are the identity near the boundary of the bordered surface. -/
def metricOrbits : SSet.{0} where
  obj d := Quotient (orbitSetoid o κ hg₀ d)
  map {d d'} θ := ↾(Quotient.map ((metricClass g₀).toSSet.map θ) fun g g' ⟨a, h⟩ =>
    ⟨pullbackFamily θ.unop.toOrderHom a,
      (pullFamily_map κ _ a g.1).symm.trans
        (funext fun x => funext fun s => congrFun (congrFun h x) _)⟩)
  map_id d := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (ConcreteCategory.congr_hom
        ((metricClass g₀).toSSet.map_id d) x)
  map_comp θ θ' := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (ConcreteCategory.congr_hom
        ((metricClass g₀).toSSet.map_comp θ θ') x)

variable [PreconnectedSpace X] {o' : Manifold.Orientation (𝓡 2) X} (hκ : o.Preserves o' κ.map)
  (hne : (range κ.map)ᶜ.Nonempty)

include hg₀ hκ hne in
/-- **The action on families of complex structures**, free on a connected surface with at least
one disc. -/
def metricAction : SimplicialAction (metricClass g₀).toSSet (metricOrbits o κ hg₀)
    (Surface.Mod o (∅ : Set S)) where
  sym := diffeoSimplicial o
  proj :=
    { app := fun d => ↾(Quotient.mk (orbitSetoid o κ hg₀ d))
      naturality := fun _ _ _ => rfl }
  act d a g :=
    let b : diffeoFamilies o d.unop.len := a
    ⟨pullFamily κ g₀ b g.1, good_pullFamily κ hg₀ b g.2⟩
  act_one d g := Subtype.ext (pullFamily_one κ hg₀ g.2)
  act_mul d a b g := Subtype.ext (pullFamily_mul κ hg₀ _ _ g.2)
  act_map θ a g := rfl
  free d a g h := by
    let b : diffeoFamilies o d.unop.len := a
    obtain ⟨x₀, hx₀⟩ := hne
    refine inv_eq_one.1 (show b⁻¹ = 1 from Subtype.ext (funext fun s => ?_))
    refine Subtype.ext (Homeomorph.ext fun p => ?_)
    have hfix := congrArg (fun F : X → ExtSimplex d.unop.len → PlaneForm => fun x => F x s)
      (congrArg Subtype.val h)
    have hmet : IsMetric fun y => g.1 y s := by
      have e : ambientFamily g.1 s.1 = fun y => g.1 y s :=
        funext fun y => congrArg (g.1 y) (simplexPoint_val s)
      exact e ▸ g.2.1.isMetric (mem_univ s.1)
    refine κ.injective_map ?_
    rw [← extendMap_apply κ.injective_map (⇑((b⁻¹).1 s : S ≃ₜ S)) p]
    refine eq_of_normalise_pullbackField_eq (o := o')
      (fun y => formDet_pos ((hg₀ ℝ).symm 0 trivial y) ((hg₀ ℝ).pos 0 trivial y)) hmet
      (extendHomeo κ.contMDiff_map κ.injective_map κ.bijective_mfderiv_map ((b⁻¹).1 s))
      (contMDiff_extendedFamily_apply κ b⁻¹ s) ?_ hfix (x₀ := x₀) ?_ (κ.map p)
    · exact preserves_extendMap κ.contMDiff_map κ.injective_map κ.bijective_mfderiv_map hκ
        ((b⁻¹).1 s).2.1.1.1.1 ((b⁻¹).1 s).2.1.1.1.2.2 ((b⁻¹).1 s).2.2
    · exact extendMap_eventuallyEq_id_of_notMem κ.contMDiff_map.continuous _ hx₀
  surjective d := Quotient.mk_surjective
  orbit d g g' :=
    ⟨fun h => (Quotient.exact h).imp fun a ha => Subtype.ext ha,
      fun ⟨a, ha⟩ => Quotient.sound ⟨a, congrArg Subtype.val ha⟩⟩
  component d := familyClassHom o d.unop.len
  component_map θ f := familyClassHom_pullbackFamily _ f
  component_surjective := familyClassHom_surjective

end StableMappingClass.Recon
