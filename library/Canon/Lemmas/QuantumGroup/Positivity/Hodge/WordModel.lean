/-
The classes of the generators of a configuration on the tower of the nodes and the line layer.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Radical
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NodeLine
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.PullbackClass

/-!
# The classes of the generators on the tower

On the atlas of the flags a node has the curvature of the line of its minors.  On the projective
bundle of the line layer, given by a frame that is twisted by the lines of the levels `0` of the
targets, the nodes pull back and the nef generator `h + ∑ ω` of the layer has the class of the
tautological line.  If the relations of the nodes and of the layer are exact, so is the radical.

* `HodgeRiemann.Configuration.IsValid.nodeClasses`: the classes on the atlas of the flags.
* `HodgeRiemann.Configuration.layerClasses`: the classes on the bundle of the layer.
* `HodgeRiemann.Configuration.IsValidWith.classMap_mem_exactIdeal`: the radical is exact.
-/

open scoped ContDiff

noncomputable section

namespace HodgeRiemann.Configuration

open ChartAtlas ChartAtlas.ProjectiveFrame

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

/-- The classes of the generators on the atlas of the flags: the curvature of the line of a node,
zero for the other generators. -/
def IsValid.nodeClasses (h : c.IsValid) (hn : c.IsNested) :
    c.Gen → c.PickIndex → (Fin c.nodeDim → ℂ) → Form c.nodeDim :=
  Sum.elim (fun r => (h.nodeLine hn r).curvature) fun _ => 0

theorem IsValid.nodeClasses_mem (h : c.IsValid) (hn : c.IsNested) (g : c.Gen) :
    h.nodeClasses hn g ∈ (h.nodeAtlas hn).closedTwoForms := by
  rcases g with r | g
  · exact ⟨LineFamily.isGlobal_curvature _, LineFamily.curvature_mem_gr _,
      LineFamily.extD_curvature _⟩
  · exact zero_mem_closedTwoForms

/-- The classes of the generators on the atlas of the flags are invariant. -/
theorem IsValid.J_nodeClasses (h : c.IsValid) (hn : c.IsNested) (g : c.Gen) (σ : c.PickIndex)
    (z : Fin c.nodeDim → ℂ) :
    Form.J c.nodeDim (h.nodeClasses hn g σ z) = h.nodeClasses hn g σ z := by
  rcases g with r | g
  · exact LineFamily.J_curvature _ σ z
  · exact map_zero _

/-- The class of an optional node, zero for the whole block. -/
theorem classMap_nodeClass {ι : Type} [Fintype ι] {d : ℕ} {Y : ChartAtlas ι d}
    {w : c.Gen → ι → (Fin d → ℂ) → Form d} (hw : ∀ g, w g ∈ Y.closedTwoForms)
    (o : Option (Fin c.numNodes)) :
    (classMap w hw (c.nodeClass o) : ι → (Fin d → ℂ) → Form d) =
      o.elim 0 fun s => w (Sum.inl s) := by
  rcases o with _ | s
  · simp [nodeClass]
  · exact classMap_X _

section Layer

variable {ι : Type} [Fintype ι] {d : ℕ} {Y : ChartAtlas ι d} {m : Type} [Fintype m] {n k : ℕ}
  (F : ProjectiveFrame Y m n) (arr : Fin k → c.Arrow) (w : c.Gen → ι → (Fin d → ℂ) → Form d)

/-- The classes of the generators on the bundle of the layer, given those of the nodes on the
base. -/
def layerClasses :
    c.Gen → ι × Fin (n + 1) → (Fin (d + n) → ℂ) → Form (d + n) :=
  Sum.elim (fun r => pullbackBase d n (w (Sum.inl r)))
    (Sum.elim (fun g => pullbackBase d n (w (Sum.inr (Sum.inl g))))
      fun _ => F.lineClass -
        ∑ a, pullbackBase d n (((arr a).tgt 0).elim 0 fun s => w (Sum.inl s)))

variable {F arr w} (hw : ∀ g, w g ∈ Y.closedTwoForms)

include hw in
theorem layerClasses_mem (g : c.Gen) : layerClasses F arr w g ∈ F.step.closedTwoForms := by
  rcases g with r | g | u
  · exact F.pullbackBase_mem_closedTwoForms (hw _)
  · exact F.pullbackBase_mem_closedTwoForms (hw _)
  · refine sub_mem_closedTwoForms F.lineClass_mem_closedTwoForms (sum_mem_closedTwoForms ?_)
    intro a _
    refine F.pullbackBase_mem_closedTwoForms ?_
    rcases (arr a).tgt 0 with _ | s
    exacts [zero_mem_closedTwoForms, hw _]

/-- The classes on the bundle of the layer are invariant if those on the base are. -/
theorem J_layerClasses (hJ : ∀ g σ z, Form.J d (w g σ z) = w g σ z) (g : c.Gen)
    (p : ι × Fin (n + 1)) (z : Fin (d + n) → ℂ) :
    Form.J (d + n) (layerClasses F arr w g p z) = layerClasses F arr w g p z := by
  have hpull : ∀ f : ι → (Fin d → ℂ) → Form d, (∀ σ z, Form.J d (f σ z) = f σ z) →
      Form.J (d + n) (pullbackBase d n f p z) = pullbackBase d n f p z := fun f hf => by
    rw [pullbackBase_apply, baseProjReal, Form.J_pullback, hf]
  rcases g with r | g | u
  · exact hpull _ (hJ _)
  · exact hpull _ (hJ _)
  · simp only [layerClasses, Sum.elim_inr, Pi.sub_apply, Finset.sum_apply, map_sub, map_sum]
    congr 1
    · exact J_fsForm
        (((F.contDiff_lineVec p).of_le two_le_infty).contDiffAt.restrict_scalars ℝ)
        (F.lineVec_ne_zero p z)
    · refine Finset.sum_congr rfl fun a _ => hpull _ fun σ y => ?_
      rcases (arr a).tgt 0 with _ | s
      exacts [map_zero _, hJ _ σ y]

/-- A polynomial in the classes of the nodes goes to the pullback of its class on the base. -/
theorem classMap_layerClasses_of_mem_supported {p : MvPolynomial c.Gen ℝ}
    (hp : p ∈ MvPolynomial.supported ℝ (Set.range Sum.inl)) :
    classMap (layerClasses F arr w) (layerClasses_mem hw) p =
      F.pullbackClass (classMap w hw p) := by
  rw [MvPolynomial.supported_eq_range_rename] at hp
  obtain ⟨q, rfl⟩ := hp
  rw [← F.classMap_pullbackBase hw, classMap, classMap]
  simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, MvPolynomial.aeval_rename]
  congr 2
  funext x
  obtain ⟨_, r, rfl⟩ := x
  rfl

/-- The nef generator of the layer goes to the class of the tautological line. -/
theorem classMap_coneGen_layer (u : Unit) :
    (classMap (layerClasses F arr w) (layerClasses_mem hw) (c.coneGen arr (Sum.inr (Sum.inr u))) :
      ι × Fin (n + 1) → (Fin (d + n) → ℂ) → Form (d + n)) = F.lineClass := by
  rw [coneGen, map_add, map_sum, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum,
    classMap_X]
  simp only [classMap_nodeClass, layerClasses, Sum.elim_inr, Sum.elim_inl]
  have h : ∀ o : Option (Fin c.numNodes),
      pullbackBase d n (o.elim 0 fun s => w (Sum.inl s)) =
        o.elim 0 fun s => pullbackBase d n (w (Sum.inl s)) := fun o => by
    rcases o with _ | s
    exacts [map_zero _, rfl]
  simp only [h, sub_add_cancel]

/-- The relation of a node is a polynomial in the classes of the nodes. -/
theorem nodeRelation_mem_supported (r : Fin c.numNodes) :
    c.nodeRelation r ∈ MvPolynomial.supported ℝ (Set.range Sum.inl : Set c.Gen) := by
  have hS : ∀ t : Fin c.numNodes, (Sum.inl '' {u | u ≤ t} : Set c.Gen) ⊆ Set.range Sum.inl :=
    fun t => Set.image_subset_range _ _
  have hlow : c.optChernSeries (c.low r) ∈
      gradedSeries (Sum.inl '' {t | t ≤ r} : Set c.Gen) := by
    rcases hl : c.low r with _ | t
    · exact one_mem _
    · exact (series_mem_gradedSeries r t (c.low_lt r t hl).le).1
  exact MvPolynomial.supported_mono (hS r)
    ((mul_mem hlow (series_mem_gradedSeries r r le_rfl).2) _).2

variable [IsEmpty (Fin c.numGroups)] [Nonempty c.FlagPoint]

/-- **The radical is exact.** If the relations of the nodes are exact on the base and the relation
of the layer on its bundle, the radical of a configuration without groups goes to exact forms. -/
theorem IsValidWith.classMap_mem_exactIdeal (h : c.IsValidWith arr)
    (hnode : ∀ r, classMap w hw (c.nodeRelation r) ∈ Y.exactIdeal)
    (hlayer : classMap (layerClasses F arr w) (layerClasses_mem hw) (c.layerRelation arr) ∈
      F.step.exactIdeal) {f : MvPolynomial c.Gen ℝ} (hf : f ∈ c.radical arr) :
    classMap (layerClasses F arr w) (layerClasses_mem hw) f ∈ F.step.exactIdeal := by
  suffices h' : c.relationIdeal arr ≤
      F.step.exactIdeal.comap (classMap (layerClasses F arr w) (layerClasses_mem hw)) from
    Ideal.mem_comap.1 (h' (h.radical_eq_relationIdeal.le hf))
  refine Ideal.span_le.2 (Set.insert_subset hlayer ?_)
  rintro _ ⟨r, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap,
    classMap_layerClasses_of_mem_supported hw (nodeRelation_mem_supported r)]
  exact F.pullbackClass_mem_exactIdeal (hnode r)

end Layer

end HodgeRiemann.Configuration
