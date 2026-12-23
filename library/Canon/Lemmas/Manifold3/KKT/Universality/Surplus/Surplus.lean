/-
The surplus of a member: the triple product of its changed forms against that of its leaf forms.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Node.NodeTriple
import Canon.Lemmas.Manifold3.KKT.Universality.Surplus.LeafSector
import Canon.Lemmas.Manifold3.KKT.Universality.Surplus.VertexIntegral

/-!
# The surplus of a member

Let the three leaves `l k` of a node be joined to its slots `k`, and let the forms of the slots be
the leaf forms in the sectors plus `s k` times the node forms.  As the sectors are disjoint from
one another and from the node forms, their triple product is `s 0 * s 1 * s 2` times that of the
node forms at every point, and the leaf forms alone have none.  So a change of the member which
carries these forms to forms on another manifold changes the integral of the triple product from
`0` to `s 0 * s 1 * s 2`.

## Main results

* `Manifold3.KKT.Node.det_memberForm`: the pointwise identity.
* `Manifold3.KKT.Node.exists_memberForm_eq_zero_tube`: near every core one of the forms vanishes.
* `Manifold3.KKT.Node.regionSum_tripleForm_changed`: for the changed forms it is the product of
  the signs.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Topology Clasper Jacobi.Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT.Node

/-- Three-space. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace 𝔼 M]
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {γ : Set M}
  [IsManifold (𝓡 3) ∞ M]

/-- The form of the slot `k`: that of the leaf `l k` and `s k` times that of the node. -/
def memberForm (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (v : Fin nn) (l : Fin 3 → Fin nl)
    (s : Fin 3 → ℝ) (x : M) (k : Fin 3) (u : TangentSpace (𝓡 3) x) : ℝ :=
  Manifold.angularForm (𝓡 3) (leafWinding χ (l k)) x ![u] +
    s k * Manifold.angularForm (𝓡 3) (nodeWinding χ v k) x ![u]

/-- Two slots of a node are not joined to one leaf. -/
theorem slot_eq_of_edge {v : Fin nn} {a b : Fin 3} {j : Fin nl}
    (ha : (ends (Sum.inl j)).1 = (ends (Sum.inr (Sum.inr (v, a)))).1)
    (hb : (ends (Sum.inl j)).1 = (ends (Sum.inr (Sum.inr (v, b)))).1) : a = b := by
  have key : ∀ {p q : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}, (ends p).1 = (ends q).1 → p ≠ q →
      (ends q).2 = !(ends p).2 := fun {p q} h1 hne =>
    (Bool.eq_or_eq_not (ends q).2 (ends p).2).resolve_left fun h2 =>
      hne (ends.injective (Prod.ext h1 h2.symm))
  have h2 : (ends (Sum.inr (Sum.inr (v, a)))).2 = (ends (Sum.inr (Sum.inr (v, b)))).2 :=
    (key ha (by simp)).trans (key hb (by simp)).symm
  simpa using ends.injective (Prod.ext (ha.symm.trans hb) h2)

/-- A slot of a node shares its edge with no other slot of the node if it has a leaf there. -/
theorem slot_eq_of_edge' {v : Fin nn} {a b : Fin 3} {j : Fin nl}
    (ha : (ends (Sum.inl j)).1 = (ends (Sum.inr (Sum.inr (v, a)))).1)
    (hab : (ends (Sum.inr (Sum.inr (v, a)))).1 = (ends (Sum.inr (Sum.inr (v, b)))).1) : a = b :=
  slot_eq_of_edge ha (ha.trans hab)

omit [TopologicalSpace M] [ChartedSpace 𝔼 M] [IsManifold (𝓡 3) ∞ M] in
/-- The point of a solid torus, as a point of a map of all of `ℝ × ℂ`. -/
theorem placeTube_eq (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    placeTube χ discCompress x (t, w) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) :=
  placeTube_of_norm_le_one χ isDiscCompression_discCompress x t hw

variable {o : Manifold.Orientation (𝓡 3) M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) [T2Space M] {v : Fin nn}
  {l : Fin 3 → Fin nl} (hl : ∀ k, (ends (Sum.inl (l k))).1 = (ends (Sum.inr (Sum.inr (v, k)))).1)
include h

/-- The node forms vanish on the sectors. -/
theorem angularForm_nodeWinding_eq_zero_of_mem_leafSector (k : Fin 3) {j : Fin nl} {x : M}
    (hx : x ∈ leafSector χ j) : Manifold.angularForm (𝓡 3) (nodeWinding χ v k) x = 0 := by
  refine angularForm_nodeWinding_eq_zero h v k ?_
  rintro ⟨p, hp, rfl⟩
  exact chart_notMem_leafSector h j (c := Sum.inr (Sum.inr v)) (by simp)
    (slotRot_mem_nodeDomain_of_mem_windingBox k (domeSupport_subset_windingBox hp)) hx

omit [T2Space M] in
/-- The sectors of different leaves are disjoint. -/
theorem notMem_leafSector_of_mem {i j : Fin nl} (hij : i ≠ j) {x : M} (hx : x ∈ leafSector χ i) :
    x ∉ leafSector χ j := by
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
  exact chart_notMem_leafSector h j (c := Sum.inl i) (by simpa using hij) hp

include hl

/-- **The triple product of the forms of a member** is the product of the coefficients times that
of the node forms, at every point of the images of the charts. -/
theorem det_memberForm (s : Fin 3 → ℝ) {x : M} (hN : x ∈ ⋃ c, χ c '' chartDomain c)
    (u : Fin 3 → TangentSpace (𝓡 3) x) :
    Matrix.det (Matrix.of fun i j => memberForm χ v l s x i (u j)) =
      (∏ k, s k) * nodeTriple χ v x u := by
  rw [nodeTriple_apply]
  by_cases hx : ∃ a, x ∈ leafSector χ (l a)
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ : ∃ b : Fin 3, b ≠ a := exists_ne a
    have hlb : l a ≠ l b := fun e => hb (slot_eq_of_edge (hl b) (e ▸ hl a))
    have hn := fun i => angularForm_nodeWinding_eq_zero_of_mem_leafSector h (v := v) i ha
    rw [Matrix.det_eq_zero_of_row_eq_zero b fun j => ?_,
      Matrix.det_eq_zero_of_row_eq_zero b fun j => ?_, mul_zero]
    · show Manifold.angularForm (𝓡 3) (nodeWinding χ v b) x ![u j] = 0
      rw [hn b]
      rfl
    · show memberForm χ v l s x b (u j) = 0
      rw [memberForm, hn b,
        angularForm_leafWinding_eq_zero h (l b) hN (notMem_leafSector_of_mem h hlb ha)]
      simp
  · push Not at hx
    have e : ∀ i j, memberForm χ v l s x i (u j) =
        s i * Manifold.angularForm (𝓡 3) (nodeWinding χ v i) x ![u j] := fun i j => by
      rw [memberForm, angularForm_leafWinding_eq_zero h (l i) hN (hx i)]
      simp
    simp only [e, Matrix.det_fin_three, Matrix.of_apply, Fin.prod_univ_three]
    ring

omit [T2Space M] in
/-- **Near every core one of the forms of a member vanishes.** -/
theorem exists_memberForm_eq_zero_tube (a : Fin 3) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    (hx : x = Sum.inl (l a) ∨ x = Sum.inr (Sum.inr (v, a))) :
    ∃ k, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 →
      Manifold.angularForm (𝓡 3) (leafWinding χ (l k))
          (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) = 0 ∧
        Manifold.angularForm (𝓡 3) (nodeWinding χ v k)
          (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) = 0 := by
  refine ⟨a - 1, fun t w hw => ⟨?_, ?_⟩⟩
  · have hd := slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.le.trans one_le_two)
    refine angularForm_leafWinding_eq_zero h _ (mem_iUnion.2 ⟨_, _, hd, rfl⟩)
      (tube_notMem_leafSector h _ x t hw.le (Or.inl ?_))
    rcases hx with rfl | rfl
    · intro e
      have e' : l a = l (a - 1) := by simpa using e
      have := slot_eq_of_edge (hl a) (e' ▸ hl (a - 1))
      revert this
      fin_cases a <;> decide
    · simp
  · set F := placeTube χ discCompress x with hF
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F :=
      IsAtlas.contMDiff_placeTube h isDiscCompression_discCompress x
    have hone : ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 → nodeWinding χ v (a - 1) (F (t, w)) = 1 := by
      intro t w hw
      rw [hF, placeTube_eq x t hw.le, nodeWinding_tube h v (a - 1) x t hw.le]
      have hclasp : ¬(x ≠ Sum.inr (Sum.inr (v, a - 1)) ∧
          (ends x).1 = (ends (Sum.inr (Sum.inr (v, a - 1)))).1) := by
        rintro ⟨-, e⟩
        have : a = a - 1 := by
          rcases hx with rfl | rfl
          · exact slot_eq_of_edge (hl a) e
          · exact slot_eq_of_edge' (hl a) e
        revert this
        fin_cases a <;> decide
      rw [if_neg hclasp, mul_one]
      rcases hx with rfl | rfl
      · rw [if_neg (by simp [endConstituent])]
      · rw [if_pos (by simp [endConstituent]), show endSlot (Sum.inr (Sum.inr (v, a)) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) -
            (a - 1) = 1 from by simp [endSlot]]
        exact domeWinding_eq_one (offDome_slotRot_one_stdTube (top_mem _).1 t hw.le)
    have hev : nodeWinding χ v (a - 1) =ᶠ[𝓝 (F (t, w))] fun _ => 1 := by
      have ho : {p : ℝ × ℂ | ‖p.2‖ < 1} ∈ 𝓝 ((t, w) : ℝ × ℂ) :=
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hw
      rw [← Manifold.map_nhds_eq_of_bijective_mfderiv ((hsm (t, w)).of_le (by simp))
        (SurgeryData.bijective_mfderiv_of_preservesAt
          (IsAtlas.preserves_placeTube h isDiscCompression_discCompress x (t, w)))]
      exact mem_map.2 (mem_of_superset ho fun p hp => hone p.1 p.2 hp)
    rw [← placeTube_eq (χ := χ) x t hw.le]
    refine ContinuousAlternatingMap.ext fun u => ?_
    unfold Manifold.angularForm
    rw [hev.mfderiv_eq, mfderiv_const]
    show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (nodeWinding χ v (a - 1) (F (t, w))) *
      (0 : 𝔼 →L[ℝ] ℂ) (u 0)).im = 0
    rw [show (0 : 𝔼 →L[ℝ] ℂ) (u 0) = 0 from rfl, mul_zero, Complex.zero_im, mul_zero]

variable {P : Type*} [TopologicalSpace P] [ChartedSpace 𝔼 P] [IsManifold (𝓡 3) ∞ P]
  {oP : Manifold.Orientation (𝓡 3) P}

omit [IsManifold (𝓡 3) ∞ P] in
/-- Forms to which a map carries the forms of a member have the triple product of the node forms
times the coefficients. -/
theorem tripleForm_map {s : Fin 3 → ℝ} {f : M → P} {α : P → Fin 3 → 𝔼 →ₗ[ℝ] ℝ} {x : M}
    (hN : x ∈ ⋃ c, χ c '' chartDomain c)
    (hval : ∀ k u, α (f x) k (mfderiv (𝓡 3) (𝓡 3) f x u) = memberForm χ v l s x k u)
    (u : Fin 3 → TangentSpace (𝓡 3) x) :
    tripleForm α (f x) (fun i => mfderiv (𝓡 3) (𝓡 3) f x (u i)) =
      (∏ k, s k) * nodeTriple χ v x u := by
  rw [← det_memberForm h hl s hN u]
  exact congrArg Matrix.det (Matrix.ext fun i j => hval i (u j))

omit [IsManifold (𝓡 3) ∞ P] in
/-- So their triple product vanishes off the image of the set of the triple point. -/
theorem tripleForm_eq_zero_of_notMem {s : Fin 3 → ℝ} {f : M → P}
    {α : P → Fin 3 → 𝔼 →ₗ[ℝ] ℝ} {x : M} (hN : x ∈ ⋃ c, χ c '' chartDomain c)
    (hf : Function.Surjective (mfderiv (𝓡 3) (𝓡 3) f x))
    (hval : ∀ k u, α (f x) k (mfderiv (𝓡 3) (𝓡 3) f x u) = memberForm χ v l s x k u)
    (hx : x ∉ χ (Sum.inr (Sum.inr v)) '' tripleSupport) : tripleForm α (f x) = 0 := by
  funext w
  choose u hu using fun i => hf (w i)
  have hw : (fun i => mfderiv (𝓡 3) (𝓡 3) f x (u i)) = w := funext hu
  have h0 : nodeTriple χ v x = 0 := by
    by_contra hne
    obtain ⟨q, hq, -, e⟩ := exists_of_nodeTriple_ne_zero h v hne
    exact hx ⟨q, hq, e⟩
  have := tripleForm_map h hl hN hval u
  rw [h0] at this
  rw [← hw]
  exact this.trans (mul_zero _)

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ}

variable [T2Space P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
  {σ : SmoothPartitionOfUnity P (𝓡 3) P Set.univ}

omit [T2Space P] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **The changed forms have the product of the coefficients as the integral of their triple
product**: it is enough that a map, orientation-preserving and injective near the triple point,
carries the forms of the member to them there, and that they have no triple product on the rest
of the set. -/
theorem regionSum_tripleForm_changed (hσ : σ.IsSubordinate fun c => (chartAt 𝔼 c).source)
    {s : Fin 3 → ℝ} {f : M → P} {α : P → Fin 3 → 𝔼 →ₗ[ℝ] ℝ} {A : Set P} (hA : MeasurableSet A)
    (hf : ∀ x ∈ χ (Sum.inr (Sum.inr v)) '' tripleSupport,
      MDifferentiableAt (𝓡 3) (𝓡 3) f x ∧ o.PreservesAt oP f x ∧ f x ∈ A ∧
        ∀ k u, α (f x) k (mfderiv (𝓡 3) (𝓡 3) f x u) = memberForm χ v l s x k u)
    (hinj : InjOn f (χ (Sum.inr (Sum.inr v)) '' tripleSupport))
    (hzero : ∀ y ∈ A, y ∉ f '' (χ (Sum.inr (Sum.inr v)) '' tripleSupport) →
      tripleForm α y = 0) :
    regionSum oP (vertexProduct fun _ : Fin 1 => tripleForm α) σ (fun _ => A) = ∏ k, s k := by
  set φ := χ (Sum.inr (Sum.inr v)) with hφ
  set U : Set 𝔼 := Gauge.tubeCoord ⁻¹' tripleSupport with hUdef
  set g : 𝔼 → M := φ ∘ Gauge.tubeCoord with hg
  have hU : MeasurableSet U :=
    isCompact_tripleSupport.measurableSet.preimage Gauge.tubeCoord.continuous.measurable
  have hdom : ∀ q ∈ tripleSupport, q ∈ nodeDomain := fun q hq => by
    rw [← slotRot_slotRotInv 0 q]
    exact slotRot_mem_nodeDomain_of_mem_windingBox 0 (slotRotInv_mem_of_mem_tripleSupport hq 0).1
  have hgd : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, 𝔼) (𝓡 3) g z := fun z hz =>
    (((h.1 _).contMDiffAt ((isOpen_chartDomain (Sum.inr (Sum.inr v))).mem_nhds
      (hdom _ hz))).mdifferentiableAt (by simp)).comp z
        Gauge.tubeCoord.differentiableAt.mdifferentiableAt
  have hgS : MapsTo g U (φ '' tripleSupport) := fun z hz => ⟨_, hz, rfl⟩
  have hinjg : InjOn g U := fun z hz y hy e => by
    refine Gauge.tubeCoord.injective ?_
    have e' := injOn_windingBox h v 0 (slotRotInv_mem_of_mem_tripleSupport hz 0).1
      (slotRotInv_mem_of_mem_tripleSupport hy 0).1
      (by simpa [slotRot_slotRotInv, hg, hφ] using e)
    rw [← slotRot_slotRotInv 0 (Gauge.tubeCoord z), e', slotRot_slotRotInv]
  have hlin : ∀ y (w : Fin 3 → 𝔼) (T : 𝔼 →ₗ[ℝ] 𝔼),
      tripleForm α y (fun i => T (w i)) = LinearMap.det T * tripleForm α y w := by
    intro y w T
    let Q : 𝔼 [⋀^Fin 3]→ₗ[ℝ] ℝ := Matrix.detRowAlternating.compLinearMap (LinearMap.pi (α y))
    have e : ∀ u, tripleForm α y u = Q u := fun u =>
      (Matrix.det_transpose _).symm
    rw [e, e, Manifold.alternatingMap_eq_det_smul (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Q,
      Manifold.alternatingMap_eq_det_smul (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Q w]
    simp only [smul_eq_mul]
    rw [show (fun i => T (w i)) = T ∘ w from rfl, Module.Basis.det_comp]
    ring
  have hpoint : EqOn (fun z => Manifold.frameSign (oP.toFun ((f ∘ g) z))
        (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) (f ∘ g) z (Gauge.collarBasis i)) *
      tripleForm α ((f ∘ g) z)
        (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) (f ∘ g) z (EuclideanSpace.single i 1)))
      (fun z => (∏ k, s k) * tripleDensity (Gauge.tubeCoord z)) U := by
    intro z hz
    obtain ⟨hfd, hfo, -, hval⟩ := hf _ (hgS hz)
    have hd : ∀ w, mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) (f ∘ g) z w =
        mfderiv (𝓡 3) (𝓡 3) f (g z) (mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z w) := fun w => by
      rw [mfderiv_comp z hfd (hgd z hz)]
      rfl
    have hN : g z ∈ ⋃ c, χ c '' chartDomain c :=
      mem_iUnion.2 ⟨Sum.inr (Sum.inr v), _, hdom _ hz, rfl⟩
    have hsign : Manifold.frameSign (oP.toFun (f (g z)))
        (fun i => mfderiv (𝓡 3) (𝓡 3) f (g z)
          (mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z (Gauge.collarBasis i))) =
        Manifold.frameSign (o.toFun (g z))
          (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z (Gauge.collarBasis i)) :=
      Manifold.frameSign_mfderiv_of_preservesAt hfo rfl
        (fun i => mfderiv 𝓘(ℝ, 𝔼) (𝓡 3) g z (Gauge.collarBasis i))
    show Manifold.frameSign (oP.toFun (f (g z))) _ * tripleForm α (f (g z)) _ = _
    rw [funext fun i => hd (Gauge.collarBasis i),
      funext fun i => hd (EuclideanSpace.single i (1 : ℝ)), hsign,
      tripleForm_map h hl hN hval, mul_left_comm]
    show _ = (∏ k, s k) * tripleDensity (Gauge.tubeCoord z)
    rw [← frameSign_mul_nodeTriple_chart h v (z := z) hz]
    simp only [collarBasis_cast]
    rfl
  have hint : IntegrableOn (fun z => (∏ k, s k) * tripleDensity (Gauge.tubeCoord z)) U := by
    refine (Integrable.const_mul ?_ _).integrableOn
    exact (Gauge.measurePreserving_tubeCoord.integrable_comp_emb
      Gauge.tubeCoord.toHomeomorph.measurableEmbedding).2
        (Integrable.of_integral_ne_zero (by rw [integral_tripleDensity]; exact one_ne_zero))
  rw [regionSum_one_eq_setIntegral hσ hlin hA hU (g := f ∘ g)
      (fun z hz => (hf _ (hgS hz)).1.comp z (hgd z hz))
      (fun z hz y hy e => hinjg hz hy (hinj (hgS hz) (hgS hy) e))
      (fun z hz => (hf _ (hgS hz)).2.2.1)
      (fun y hy hne => hzero y hy fun ⟨x, ⟨q, hq, hqx⟩, hxy⟩ =>
        hne ⟨Gauge.tubeCoord.symm q, by simpa [hUdef] using hq, by simp [hg, hqx, hxy]⟩)
      (hint.congr_fun hpoint.symm hU),
    setIntegral_congr_fun hU hpoint, integral_const_mul,
    Gauge.measurePreserving_tubeCoord.setIntegral_preimage_emb
      Gauge.tubeCoord.toHomeomorph.measurableEmbedding,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq =>
      by_contra fun hne => hq (mem_tripleSupport_of_ne_zero hne),
    integral_tripleDensity, mul_one]

end Manifold3.KKT.Node
