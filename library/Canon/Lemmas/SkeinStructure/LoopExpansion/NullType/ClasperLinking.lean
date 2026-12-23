/-
The linking numbers of the cores of a null clasper, at the node in both states.
-/
import Canon.Clasper.NullMove
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.SurgeryHomology
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.Layers
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.LinkingDegree
import Canon.Lemmas.SkeinStructure.Interface.NullClasper

/-!
# The linking numbers of the cores of a null clasper

In a node chart of a clasper the core at the slot `k` is lifted by an amount `a`: by `0` when the
node is switched on, by `layer k` in the trivial state.  In both states two cores at the node have
linking number zero, a core at the node links the core at the other end of its edge once and
nothing outside the chart, and the framing of the solid torus at the node is zero.  The core at a
leaf of a null clasper does not link the knot.

## Main statements

* `SkeinStructure.NullType.sphereLinkingNumber_nodeCore`: a core at a node and a curve of the
  solid tori of the clasper, the framing included.
* `SkeinStructure.NullType.sphereLinkingNumber_liftedCore_leaf`: lifted core and leaf.
* `SkeinStructure.NullType.sphereLinkingNumber_layeredCore`: two cores of the trivial state.
* `SkeinStructure.NullType.sphereLinkingNumber_liftedCore_parallel`: the framing in both states.
* `SkeinStructure.NullType.sphereLinkingNumber_liftedCore_outside`: curves off the chart.
* `SkeinStructure.NullType.sphereLinkingNumber_leafCore_knot`: the knot and a leaf.
-/

open Set Clasper
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace SkeinStructure.NullType

/-- The lift by the amount `0` moves nothing. -/
theorem liftHeight_zero (p : ℝ × ℂ) : liftHeight 0 p = p := by
  simp [liftHeight]

/-- The lifted core at a slot, in the coordinates of the node. -/
def liftedCore (k : Fin 3) (a t : ℝ) : ℝ × ℂ := slotRot k (liftHeight a (stdTube (t, 0)))

/-- The lifted core by `0` is the core. -/
theorem liftedCore_zero (k : Fin 3) (t : ℝ) : liftedCore k 0 t = slotRot k (stdTube (t, 0)) := by
  rw [liftedCore, liftHeight_zero]

/-- The lifted core depends continuously on amount and parameter. -/
theorem continuous_liftedCore (k : Fin 3) : Continuous fun p : ℝ × ℝ => liftedCore k p.1 p.2 :=
  (contDiff_slotRot k).continuous.comp (contDiff_liftHeight.continuous.comp
    (continuous_fst.prodMk (contDiff_stdTube.continuous.comp
      (continuous_snd.prodMk continuous_const))))

/-- The lifted core is closed. -/
theorem periodic_liftedCore (k : Fin 3) (a : ℝ) :
    Function.Periodic (liftedCore k a) (2 * Real.pi) := fun t => by
  simp only [liftedCore, stdTube_add_two_pi]

/-- A point of the core, moved in height and towards the axis, stays in the box. -/
theorem core_mem_windingBox (t : ℝ) {h c : ℝ} (hh : |h| < 1) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (h, c • (stdTube (t, 0)).2) ∈ windingBox := by
  refine ⟨hh, ?_⟩
  have hz : ‖(stdTube (t, 0)).2 - 1‖ < 41 / 20 := (stdTube_zero_mem_windingBox t).2
  have e : c • (stdTube (t, 0)).2 - 1 = (c : ℂ) * ((stdTube (t, 0)).2 - 1) + ((c : ℂ) - 1) := by
    rw [Complex.real_smul]
    ring
  show ‖c • (stdTube (t, 0)).2 - 1‖ < 41 / 20
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg h0, Real.norm_of_nonpos (by linarith)]
  nlinarith [norm_nonneg ((stdTube (t, 0)).2 - 1)]

/-- The height of the lifted core stays in `(-1, 1)`. -/
theorem abs_liftHeight_core_lt {a : ℝ} (ha : |a| ≤ 5 / 8) (t : ℝ) :
    |(liftHeight a (stdTube (t, 0))).1| < 1 := by
  have h := abs_le.1 (abs_stdTube_core_fst_le t)
  have h0 := Real.smoothTransition.nonneg (10 * (17 / 10 - (stdTube (t, 0)).2.re))
  have h1 := Real.smoothTransition.le_one (10 * (17 / 10 - (stdTube (t, 0)).2.re))
  rw [abs_le] at ha
  show |(stdTube (t, 0)).1 + a * _| < 1
  rw [abs_lt]
  constructor <;> nlinarith

/-- The lifted core lies in the box. -/
theorem liftHeight_core_mem_windingBox {a : ℝ} (ha : |a| ≤ 5 / 8) (t : ℝ) :
    liftHeight a (stdTube (t, 0)) ∈ windingBox := by
  have h := core_mem_windingBox t (abs_liftHeight_core_lt ha t) zero_le_one le_rfl
  rwa [one_smul] at h

/-- The lifted core lies in the domain of the node. -/
theorem liftedCore_mem_nodeDomain (k : Fin 3) {a : ℝ} (ha : |a| ≤ 5 / 8) (t : ℝ) :
    liftedCore k a t ∈ nodeDomain :=
  slotRot_mem_nodeDomain_of_mem_windingBox k (liftHeight_core_mem_windingBox ha t)

/-! ### In an atlas -/

variable {γ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {diskLeaf : Fin nd → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {node : Fin nn → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {edge : Fin ne → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **A core at a node and a curve of the solid tori of the clasper.**  The core at `(v, k)` has
with the core at another place linking number `±1` if that place is the other end of its edge,
and `0` otherwise; the parallel of its own solid torus has linking number `0` with it. -/
theorem sphereLinkingNumber_nodeCore
    (h : IsAtlas (Manifold.sphereOrientation 3) γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (k : Fin 3) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {w : ℂ}
    (hw : w = 0 ∧ x ≠ Sum.inr (Sum.inr (v, k)) ∨ w = 1)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))
    (h1 : ∀ t, L 1 t = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    L.sphereLinkingNumber 0 1 =
      if x ≠ Sum.inr (Sum.inr (v, k)) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
        (if twist (ends x).1 then 1 else -1) else 0 := by
  classical
  set x₀ : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 := Sum.inr (Sum.inr (v, k)) with hx₀
  obtain ⟨Φ, hΦc, hΦ⟩ := h.exists_nodeWinding v k
  obtain ⟨c, e, L₀, T, hT, hTo⟩ := h.exists_tube isDiscCompression_discCompress
  have hval : ∀ (y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) t (u : ℂ), ‖u‖ ≤ 1 →
      T (e.symm (ends y)) (t, u) = χ (endConstituent y) (slotRot (endSlot y) (stdTube (t, u))) := by
    intro y t u hu
    rw [hT, e.apply_symm_apply, ends.symm_apply_apply]
    exact placeTube_of_norm_le_one χ isDiscCompression_discCompress y t hu
  set j₀ := e.symm (ends x₀) with hj₀
  have hcore : ∀ i t, (L.component 0) i t = (L₀.component j₀) i t := fun i t => by
    show L 0 t = L₀ j₀ t
    rw [h0, ← T.core, hval x₀ t 0 (by simp)]
    rfl
  have hrange : range (L 0) =
      range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))) :=
    congrArg range (funext h0)
  refine sphereLinkingNumber_eq_degree (i := 0) (j := 1) (by decide)
    ((T.componentTube j₀).copy (L.component 0) hcore) (fun _ p => hTo j₀ p)
    (Φ := Φ) (hrange ▸ hΦc) (fun f hf => ?_) fun g hg => ?_
  · rw [degree_eq_of_meridian_model (endSlot x₀ - k) (twist (ends x₀).1)
      (endConstituent x₀ = Sum.inr (Sum.inr v)) (x₀ ≠ x₀ ∧ (ends x₀).1 = (ends x₀).1) f
      fun z => ?_]
    · exact if_pos ((eq_node_place_iff x₀ v k).2 rfl)
    · rw [hf z]
      show Φ (T j₀ (0, z)) = _
      rw [hval x₀ 0 z (Circle.norm_coe z).le]
      exact hΦ x₀ 0 z (Circle.norm_coe z).le
  · -- push the curve to the parallel
    have hn : ‖w‖ ≤ 1 := by rcases hw with ⟨rfl, -⟩ | rfl <;> simp
    set j := e.symm (ends x) with hj
    have hoff : ∀ p : I × Circle, T j ((p.2 : ℂ).arg, w + (p.1 : ℝ) • (1 - w)) ∈
        (range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))ᶜ := by
      rintro p ⟨t, ht⟩
      have ht' : χ (endConstituent x₀) (slotRot (endSlot x₀) (stdTube (t, 0))) = _ := ht
      rw [← hval x₀ t 0 (by simp)] at ht'
      obtain ⟨h2, h3, -⟩ := T.injective ht'
      rcases hw with ⟨rfl, hne⟩ | rfl
      · exact hne (ends.injective (e.symm.injective h2)).symm
      · simp at h3
    have hc : Continuous fun p : I × Circle => T j ((p.2 : ℂ).arg, w + (p.1 : ℝ) • (1 - w)) := by
      simpa [Function.comp_def] using (T.continuous_apply_int_mul_arg j 1).comp
        (f := fun p : I × Circle => (p.2, w + (p.1 : ℝ) • (1 - w))) (by fun_prop)
    let F : C(I × Circle, Circle) := ⟨_, hΦc.comp_continuous hc hoff⟩
    let g₁ : C(Circle, Circle) := F.comp ⟨fun z => ((1 : I), z), by fun_prop⟩
    have hhom : g.Homotopic g₁ := ⟨{
      toContinuousMap := F
      map_zero_left := fun z => by
        show Φ (T j (_, w + ((0 : I) : ℝ) • (1 - w))) = g z
        rw [hg z, h1, hval x _ _ (by simpa using hn)]
        simp
      map_one_left := fun _ => rfl }⟩
    rw [Circle.degree_eq_of_homotopic hhom,
      degree_eq_of_parallel_model (endSlot x - k) (twist (ends x).1)
        (endConstituent x = Sum.inr (Sum.inr v)) (x ≠ x₀ ∧ (ends x).1 = (ends x₀).1) g₁
        fun z => ?_]
    show Φ (T j (_, w + ((1 : I) : ℝ) • (1 - w))) = _
    rw [show w + ((1 : I) : ℝ) • (1 - w) = 1 by simp, hval x _ 1 (by simp)]
    exact hΦ x _ 1 (by simp)

/-- A point of a lifted core does not lie on the core at a leaf. -/
theorem liftedCore_ne_leafCore
    (h : IsAtlas (Manifold.sphereOrientation 3) γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (k : Fin 3) (l : Fin nl) {a : ℝ} (ha : |a| ≤ 5 / 8) (t t' : ℝ) :
    χ (Sum.inr (Sum.inr v)) (liftedCore k a t) ≠ χ (Sum.inl l) (stdTube (t', 0)) := by
  intro heq
  obtain ⟨-, -, -, -, -, -, hinj, -⟩ := h
  rcases (hinj _ _ _ _ (liftedCore_mem_nodeDomain k ha t)
    (stdTube_mem_leafDomain_of_norm_le_two t' (by simp)).1).1 heq with
    ⟨hc, -⟩ | ⟨x, y, -, -, hx, hy, q, hq, e, e'⟩
  · simp at hc
  · have hk : endSlot x = k := eq_of_slotRot_eq (liftHeight_core_mem_windingBox ha t) hq e
    have e1 : liftHeight a (stdTube (t, 0)) = q := slotRot_injective k (e.trans (by rw [hk]))
    have hre : 17 / 10 < (stdTube (t, 0)).2.re := by
      have := hq.2.1
      rw [← e1] at this
      exact this
    have e2 : q = stdTube (t, 0) := by
      rw [← e1, liftHeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
    have hy' : endSlot y = 0 := by rw [endConstituent_eq_inl_iff.1 hy]; rfl
    rw [hy', slotRot_zero, e2] at e'
    exact stdTube_ne_stdFlip_stdTube _ t' t (by simp) (by simp) e'

/-- **A core at a node, in either state, and the core at a leaf**: the linking number is `±1` if
the leaf is at the other end of the edge, and `0` otherwise. -/
theorem sphereLinkingNumber_liftedCore_leaf
    (h : IsAtlas (Manifold.sphereOrientation 3) γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (k : Fin 3) (l : Fin nl) {a : ℝ} (ha : |a| ≤ 5 / 8)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = χ (Sum.inr (Sum.inr v)) (liftedCore k a t))
    (h1 : ∀ t, L 1 t = χ (Sum.inl l) (stdTube (t, 0))) :
    L.sphereLinkingNumber 0 1 =
      if (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
        (if twist (ends (Sum.inl l)).1 then 1 else -1) else 0 := by
  classical
  obtain ⟨c, e, L₀, T, hT, -⟩ := h.exists_tube isDiscCompression_discCompress
  have hne : (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ≠ Sum.inr (Sum.inr (v, k)) := by simp
  let f : Fin 2 ↪ Fin c :=
    ⟨![e.symm (ends (Sum.inr (Sum.inr (v, k)))), e.symm (ends (Sum.inl l))], by
      intro i i' hii
      fin_cases i <;> fin_cases i' <;> simp_all⟩
  have hval : ∀ (y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) t,
      L₀ (e.symm (ends y)) t = χ (endConstituent y) (slotRot (endSlot y) (stdTube (t, 0))) := by
    intro y t
    rw [← T.core, hT, e.apply_symm_apply, ends.symm_apply_apply]
    exact placeTube_of_norm_le_one χ isDiscCompression_discCompress y t (by simp)
  let L' := L₀.sublink f
  have hL0 : ∀ t, L' 0 t = χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))) :=
    fun t => hval (Sum.inr (Sum.inr (v, k))) t
  have hL1 : ∀ t, L' 1 t = χ (Sum.inl l) (stdTube (t, 0)) := fun t => by
    show L₀ (e.symm (ends (Sum.inl l))) t = _
    simpa [endConstituent, endSlot, slotRot_zero] using hval (Sum.inl l) t
  have hL' := sphereLinkingNumber_nodeCore h v k (Sum.inl l) (w := 0) (Or.inl ⟨rfl, hne⟩) L' hL0
    fun t => by rw [hL1]; simp [endConstituent, endSlot, slotRot_zero]
  rw [if_congr (and_iff_right hne) rfl rfl] at hL'
  rw [← hL', L.sphereLinkingNumber_symm, L'.sphereLinkingNumber_symm]
  -- move the core at the node with the core at the leaf fixed
  let sw := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  have hs : ∀ M : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      M.sphereLinkingNumber 1 0 = (M.sublink sw).sphereLinkingNumber 0 1 := fun M => by
    rw [Knot.Link.sphereLinkingNumber_sublink]
    rfl
  rw [hs, hs]
  have hsm := h.1 (Sum.inr (Sum.inr v))
  have hu : ∀ u : I, |(1 - (u : ℝ)) * a| ≤ 5 / 8 := fun u => by
    rw [abs_mul, abs_of_nonneg (by linarith [u.2.2])]
    nlinarith [u.2.1, abs_nonneg a]
  refine sphereLinkingNumber_eq_of_homotopy (L.sublink sw) (L'.sublink sw)
    (fun t => (h1 t).trans (hL1 t).symm)
    (G := fun p : I × ℝ => χ (Sum.inr (Sum.inr v)) (liftedCore k ((1 - (p.1 : ℝ)) * a) p.2))
    (hsm.continuousOn.comp_continuous ((continuous_liftedCore k).comp
      (f := fun p : I × ℝ => ((1 - (p.1 : ℝ)) * a, p.2)) (by fun_prop))
      fun p => liftedCore_mem_nodeDomain k (hu p.1) p.2)
    (fun u t => congrArg (χ _) (periodic_liftedCore k _ t)) ?_ (fun t => ?_) fun t => ?_
  · rintro p ⟨t', ht'⟩
    exact liftedCore_ne_leafCore h v k l (hu p.1) p.2 t' (((h1 t').symm.trans ht')).symm
  · show χ _ (liftedCore k ((1 - ((0 : I) : ℝ)) * a) t) = L 0 t
    simp [h0]
  · show χ _ (liftedCore k ((1 - ((1 : I) : ℝ)) * a) t) = L' 0 t
    simp [hL0, liftedCore_zero]

/-- The lifted core contracts in the chart of its node: it does not link a curve off the chart. -/
theorem sphereLinkingNumber_liftedCore_outside
    (h : IsAtlas (Manifold.sphereOrientation 3) γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (k : Fin 3) {a : ℝ} (ha : |a| ≤ 5 / 8)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t ∉ χ (Sum.inr (Sum.inr v)) '' nodeDomain)
    (h1 : ∀ t, L 1 t = χ (Sum.inr (Sum.inr v)) (liftedCore k a t)) :
    L.sphereLinkingNumber 0 1 = 0 := by
  have hmem : ∀ p : I × ℝ, (1 - (p.1 : ℝ)) • liftedCore k a p.2 ∈ nodeDomain := fun p =>
    smul_mem_nodeDomain (liftedCore_mem_nodeDomain k ha p.2) (by linarith [p.1.2.2])
      (by linarith [p.1.2.1])
  have hc : Continuous fun p : I × ℝ => (1 - (p.1 : ℝ)) • liftedCore k a p.2 := by
    have hk : Continuous fun p : I × ℝ => liftedCore k a p.2 :=
      (continuous_liftedCore k).comp (f := fun p : I × ℝ => (a, p.2)) (by fun_prop)
    fun_prop
  have hG : Continuous fun p : I × ℝ =>
      χ (Sum.inr (Sum.inr v)) ((1 - (p.1 : ℝ)) • liftedCore k a p.2) :=
    (h.1 (Sum.inr (Sum.inr v))).continuousOn.comp_continuous hc hmem
  refine sphereLinkingNumber_eq_zero_of_contraction L hG
    (fun u t => congrArg (χ _) (congrArg (_ • ·) (periodic_liftedCore k a t))) ?_ (fun t => ?_)
    fun t => ?_
  · rintro p ⟨t', ht'⟩
    exact h0 t' ⟨_, hmem p, ht'.symm⟩
  · show χ _ ((1 - ((0 : I) : ℝ)) • liftedCore k a t) = L 1 t
    simp [h1]
  · show χ _ ((1 - ((1 : I) : ℝ)) • liftedCore k a t) = χ _ ((1 - ((1 : I) : ℝ)) • liftedCore k a 0)
    simp

/-- An outer layer is above or below the others. -/
theorem layer_of_ne_one {a b : Fin 3} (hab : a ≠ b) (ha : a ≠ 1) :
    (layer a = 5 / 8 ∧ layer b ≤ 0) ∨ (layer a = -(5 / 8) ∧ 0 ≤ layer b) := by
  fin_cases a <;> fin_cases b <;> simp_all [layer] <;> norm_num

/-- The contraction of a core in an outer layer: it rises to its layer, then shrinks. -/
def layerShrink (l u t : ℝ) : ℝ × ℂ :=
  ((1 - max (2 * u - 1) 0) * (stdTube (t, 0)).1 +
      l * (Real.smoothTransition (10 * (17 / 10 - (stdTube (t, 0)).2.re)) +
        min (2 * u) 1 * (1 - Real.smoothTransition (10 * (17 / 10 - (stdTube (t, 0)).2.re)))),
    (1 - max (2 * u - 1) 0) • (stdTube (t, 0)).2)

/-- Two cores in different layers of one node do not link, the first in an outer layer. -/
theorem sphereLinkingNumber_layeredCore_outer
    (h : IsAtlas (Manifold.sphereOrientation 3) γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (hloop : ∀ k k' : Fin 3, k ≠ k' →
      (ends (Sum.inr (Sum.inr (v, k)))).1 ≠ (ends (Sum.inr (Sum.inr (v, k')))).1)
    {a b : Fin 3} (hab : a ≠ b) (ha : a ≠ 1)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = χ (Sum.inr (Sum.inr v)) (layeredTube b (t, 0)))
    (h1 : ∀ t, L 1 t = χ (Sum.inr (Sum.inr v)) (layeredTube a (t, 0))) :
    L.sphereLinkingNumber 0 1 = 0 := by
  obtain ⟨hsm, -, -, -, -, -, hinj, -⟩ := h
  have hbox : ∀ p : I × ℝ, layerShrink (layer a) p.1 p.2 ∈ windingBox := by
    rintro ⟨u, t⟩
    refine core_mem_windingBox t ?_ ?_ ?_
    · have hh := abs_le.1 (abs_stdTube_core_fst_le t)
      have hl := abs_le.1 (abs_layer_le a)
      set sm := Real.smoothTransition (10 * (17 / 10 - (stdTube (t, 0)).2.re))
      have hs0 : 0 ≤ sm := Real.smoothTransition.nonneg _
      have hs1 : sm ≤ 1 := Real.smoothTransition.le_one _
      have hm0 : 0 ≤ min (2 * (u : ℝ)) 1 := le_min (by linarith [u.2.1]) zero_le_one
      have hm1 : min (2 * (u : ℝ)) 1 ≤ 1 := min_le_right _ _
      have hr0 : 0 ≤ max (2 * (u : ℝ) - 1) 0 := le_max_right _ _
      have hr1 : max (2 * (u : ℝ) - 1) 0 ≤ 1 := max_le (by linarith [u.2.2]) zero_le_one
      have hS0 : 0 ≤ sm + min (2 * (u : ℝ)) 1 * (1 - sm) := by nlinarith
      have hS1 : sm + min (2 * (u : ℝ)) 1 * (1 - sm) ≤ 1 := by nlinarith
      show |(1 - max (2 * (u : ℝ) - 1) 0) * (stdTube (t, 0)).1 + layer a *
        (sm + min (2 * (u : ℝ)) 1 * (1 - sm))| < 1
      rw [abs_lt]
      constructor <;> nlinarith
    · linarith [max_le (show 2 * (u : ℝ) - 1 ≤ 1 by linarith [u.2.2]) zero_le_one]
    · linarith [le_max_right (2 * (u : ℝ) - 1) 0]
  have hc : Continuous fun p : I × ℝ => slotRot a (layerShrink (layer a) p.1 p.2) := by
    have hs : Continuous fun p : I × ℝ => stdTube (p.2, 0) :=
      contDiff_stdTube.continuous.comp (continuous_snd.prodMk continuous_const)
    have hσ : Continuous fun p : I × ℝ =>
        Real.smoothTransition (10 * (17 / 10 - (stdTube (p.2, 0)).2.re)) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    refine (contDiff_slotRot a).continuous.comp ?_
    simp only [layerShrink]
    fun_prop
  refine sphereLinkingNumber_eq_zero_of_contraction L
    (G := fun p : I × ℝ => χ (Sum.inr (Sum.inr v)) (slotRot a (layerShrink (layer a) p.1 p.2)))
    ((hsm _).continuousOn.comp_continuous hc fun p =>
      slotRot_mem_nodeDomain_of_mem_windingBox a (hbox p))
    (fun u t => by simp only [layerShrink, stdTube_add_two_pi]) ?_ (fun t => ?_) fun t => ?_
  · rintro ⟨u, t⟩ ⟨t', ht'⟩
    rw [h0] at ht'
    have hb : liftedCore b (layer b) t' ∈ nodeDomain :=
      liftedCore_mem_nodeDomain b (abs_layer_le b) t'
    rcases (hinj _ _ _ _ hb (slotRot_mem_nodeDomain_of_mem_windingBox a (hbox (u, t)))).1 ht' with
      ⟨-, e⟩ | ⟨x, y, hxy, hedge, hx, hy, -⟩
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [layeredTube, slotRot, liftHeight, layerShrink] at e1 e2
      set p := stdTube (t, 0)
      set p' := stdTube (t', 0)
      have hh := abs_le.1 (abs_stdTube_core_fst_le t)
      have hh' := abs_le.1 (abs_stdTube_core_fst_le t')
      set sm' := Real.smoothTransition (10 * (17 / 10 - p'.2.re)) with hsm'
      have hs0 : 0 ≤ sm' := Real.smoothTransition.nonneg _
      have hs1 : sm' ≤ 1 := Real.smoothTransition.le_one _
      rcases le_or_gt (u : ℝ) (1 / 2) with hu | hu
      · -- same shadows: both are lifted
        rw [max_eq_right (show 2 * (u : ℝ) - 1 ≤ 0 by linarith), sub_zero, one_smul] at e2
        have hsq : ∀ τ : ℝ, slotSqueeze 0 (stdTube (τ, 0)) = stdTube (τ, 0) :=
          fun τ => slotSqueeze_zero _
        have hconj : ∀ j : Fin 3, ∀ z : ℂ, (starRingEnd ℂ) (slotDir j) * (slotDir j * z) = z := by
          intro j z
          rw [← mul_assoc, Complex.conj_mul', norm_slotDir]
          simp
        have hp : p.2.re ≤ 8 / 5 := by
          have := re_squeezed_le hab (s := 0) ⟨le_rfl, zero_le_one⟩ t' (w := 0) (by simp)
          rwa [hsq, e2, hconj] at this
        have hp' : p'.2.re ≤ 8 / 5 := by
          have := re_squeezed_le hab.symm (s := 0) ⟨le_rfl, zero_le_one⟩ t (w := 0) (by simp)
          rwa [hsq, ← e2, hconj] at this
        rw [hsm', Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith),
          max_eq_right (show 2 * (u : ℝ) - 1 ≤ 0 by linarith)] at e1
        rcases le_abs.1 (le_abs_layer_sub hab) with h5 | h5 <;> linarith
      · rw [min_eq_right (show 1 ≤ 2 * (u : ℝ) by linarith)] at e1
        have hr0 : 0 ≤ max (2 * (u : ℝ) - 1) 0 := le_max_right _ _
        have hr1 : max (2 * (u : ℝ) - 1) 0 ≤ 1 := max_le (by linarith [u.2.2]) zero_le_one
        have hs : ∀ τ : ℝ, τ + 1 * (1 - τ) = 1 := fun τ => by ring
        rw [hs, mul_one] at e1
        rcases layer_of_ne_one hab ha with ⟨hla, hlb⟩ | ⟨hla, hlb⟩ <;> rw [hla] at e1
        · have := mul_nonpos_of_nonpos_of_nonneg hlb hs0
          nlinarith
        · have := mul_nonneg hlb hs0
          nlinarith
    · rcases x with l | d | ⟨v₁, k₁⟩ <;> simp [endConstituent] at hx
      rcases y with l | d | ⟨v₂, k₂⟩ <;> simp [endConstituent] at hy
      subst hx hy
      exact hloop k₁ k₂ (fun e => hxy (by rw [e])) hedge
  · show χ _ (slotRot a (layerShrink (layer a) ((0 : I) : ℝ) t)) = L 1 t
    simp [h1, layerShrink, layeredTube, liftHeight]
  · show χ _ (slotRot a (layerShrink (layer a) ((1 : I) : ℝ) t)) =
      χ _ (slotRot a (layerShrink (layer a) ((1 : I) : ℝ) 0))
    norm_num [layerShrink]

/-- **Two cores of the trivial state do not link.** -/
theorem sphereLinkingNumber_layeredCore
    (h : IsAtlas (Manifold.sphereOrientation 3) γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (hloop : ∀ k k' : Fin 3, k ≠ k' →
      (ends (Sum.inr (Sum.inr (v, k)))).1 ≠ (ends (Sum.inr (Sum.inr (v, k')))).1)
    {a b : Fin 3} (hab : a ≠ b)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = χ (Sum.inr (Sum.inr v)) (layeredTube a (t, 0)))
    (h1 : ∀ t, L 1 t = χ (Sum.inr (Sum.inr v)) (layeredTube b (t, 0))) :
    L.sphereLinkingNumber 0 1 = 0 := by
  by_cases hb : b = 1
  · have h' := sphereLinkingNumber_layeredCore_outer h v hloop hab (hb ▸ hab)
      (L.sublink (Equiv.swap (0 : Fin 2) 1).toEmbedding) h1 h0
    rwa [Knot.Link.sphereLinkingNumber_sublink, L.sphereLinkingNumber_symm] at h'
  · exact sphereLinkingNumber_layeredCore_outer h v hloop hab.symm hb L h0 h1

/-- The height of a point of the node domain may be changed inside `(-1, 1)`. -/
theorem mk_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) {h : ℝ} (hh : |h| < 1) :
    (h, p.2) ∈ nodeDomain := by
  rcases hp with ⟨-, h2⟩ | hp
  · exact Or.inl ⟨hh, h2⟩
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact Or.inr (mem_iUnion.2 ⟨k, (h, q.2), ⟨hh, hq.2.1, hq.2.2.1, hq.2.2.2⟩, rfl⟩)

/-- The height of the parallel while it is raised above its core. -/
def parallelHeight (a u t : ℝ) : ℝ :=
  (1 - min (2 * u) 1) * (liftHeight a (stdTube (t, 1))).1 + min (2 * u) 1 * (19 / 20)

/-- **The framing at a node is zero in both states**: the lifted parallel of a core at a node does
not link its lifted core. -/
theorem sphereLinkingNumber_liftedCore_parallel
    (h : IsAtlas (Manifold.sphereOrientation 3) γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (hloop : ∀ k k' : Fin 3, k ≠ k' →
      (ends (Sum.inr (Sum.inr (v, k)))).1 ≠ (ends (Sum.inr (Sum.inr (v, k')))).1)
    (k : Fin 3) {a : ℝ} (ha : |a| ≤ 5 / 8)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = χ (Sum.inr (Sum.inr v)) (liftedCore k a t))
    (h1 : ∀ t, L 1 t = χ (Sum.inr (Sum.inr v)) (slotRot k (liftHeight a (stdTube (t, 1))))) :
    L.sphereLinkingNumber 0 1 = 0 := by
  obtain ⟨hsm, -, -, -, -, -, hinj, -⟩ := h
  have hal := abs_le.1 ha
  let P : I × ℝ → ℝ × ℂ := fun p => (parallelHeight a p.1 p.2,
    ((1 - max (2 * (p.1 : ℝ) - 1) 0) • slotRot k (stdTube (p.2, 1))).2)
  have hH : ∀ (u : I) (t : ℝ), |parallelHeight a u t| < 1 := fun u t => by
    have hh : |(stdTube (t, 1)).1| ≤ 3 / 10 := (Clasper.stdTube_bounds t (w := 1) (by simp)).1
    rw [abs_le] at hh
    have hs0 := Real.smoothTransition.nonneg (10 * (17 / 10 - (stdTube (t, 1)).2.re))
    have hs1 := Real.smoothTransition.le_one (10 * (17 / 10 - (stdTube (t, 1)).2.re))
    have hm0 : 0 ≤ min (2 * (u : ℝ)) 1 := le_min (by linarith [u.2.1]) zero_le_one
    have hm1 : min (2 * (u : ℝ)) 1 ≤ 1 := min_le_right _ _
    have hlo : -(37 / 40) ≤ (liftHeight a (stdTube (t, 1))).1 := by
      show _ ≤ (stdTube (t, 1)).1 + a * _
      nlinarith
    have hhi : (liftHeight a (stdTube (t, 1))).1 ≤ 37 / 40 := by
      show (stdTube (t, 1)).1 + a * _ ≤ _
      nlinarith
    rw [parallelHeight, abs_lt]
    constructor <;> nlinarith
  have hP : ∀ p, P p ∈ nodeDomain := fun p =>
    mk_mem_nodeDomain (smul_mem_nodeDomain (slotRot_stdTube_mem_chartDomain_of_norm_le_two
      (Sum.inr (Sum.inr (v, k)) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) p.2 (by simp))
      (by linarith [max_le (show 2 * (p.1 : ℝ) - 1 ≤ 1 by linarith [p.1.2.2]) zero_le_one])
      (by linarith [le_max_right (2 * (p.1 : ℝ) - 1) 0])) (hH p.1 p.2)
  have hc : Continuous P := by
    have hs : Continuous fun p : I × ℝ => stdTube (p.2, 1) :=
      contDiff_stdTube.continuous.comp (continuous_snd.prodMk continuous_const)
    have hr : Continuous fun p : I × ℝ => slotRot k (stdTube (p.2, 1)) :=
      (contDiff_slotRot k).continuous.comp hs
    have hl : Continuous fun p : I × ℝ => (liftHeight a (stdTube (p.2, 1))).1 :=
      continuous_fst.comp (contDiff_liftHeight.continuous.comp
        (f := fun p : I × ℝ => (a, stdTube (p.2, 1))) (continuous_const.prodMk hs))
    simp only [P, parallelHeight]
    fun_prop
  have hG : Continuous fun p => χ (Sum.inr (Sum.inr v)) (P p) :=
    (hsm (Sum.inr (Sum.inr v))).continuousOn.comp_continuous hc hP
  refine sphereLinkingNumber_eq_zero_of_contraction L hG
    (fun u t => by simp only [P, parallelHeight, stdTube_add_two_pi]) ?_ (fun t => ?_) fun t => ?_
  · rintro ⟨u, t⟩ ⟨t', ht'⟩
    rw [h0] at ht'
    rcases (hinj _ _ _ _ (liftedCore_mem_nodeDomain k ha t') (hP (u, t))).1 ht' with
      ⟨-, e⟩ | ⟨x, y, hxy, hedge, hx, hy, -⟩
    · have e1 : (liftHeight a (stdTube (t', 0))).1 = parallelHeight a u t := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      rcases le_or_gt (u : ℝ) (1 / 2) with hu | hu
      · have e3 : slotDir k * (stdTube (t', 0)).2 = slotDir k * (stdTube (t, 1)).2 := by
          simpa [P, max_eq_right (show 2 * (u : ℝ) - 1 ≤ 0 by linarith), liftedCore, slotRot,
            liftHeight] using e2
        exact stdTube_core_snd_ne_parallel one_pos t' t
          (by simpa using mul_left_cancel₀ (Complex.exp_ne_zero _) e3)
      · rw [parallelHeight, min_eq_right (show 1 ≤ 2 * (u : ℝ) by linarith)] at e1
        have hh := abs_le.1 (abs_stdTube_core_fst_le t')
        have hs0 := Real.smoothTransition.nonneg (10 * (17 / 10 - (stdTube (t', 0)).2.re))
        have hs1 := Real.smoothTransition.le_one (10 * (17 / 10 - (stdTube (t', 0)).2.re))
        simp only [liftHeight] at e1
        nlinarith
    · rcases x with l | d | ⟨v₁, k₁⟩ <;> simp [endConstituent] at hx
      rcases y with l | d | ⟨v₂, k₂⟩ <;> simp [endConstituent] at hy
      subst hx hy
      exact hloop k₁ k₂ (fun e => hxy (by rw [e])) hedge
  · show χ _ (P ((0 : I), t)) = L 1 t
    simp [h1, P, parallelHeight, slotRot, liftHeight]
  · show χ _ (P ((1 : I), t)) = χ _ (P ((1 : I), 0))
    norm_num [P, parallelHeight]

/-- The homotopy in the leaf from the standard core to the circle around the hole. -/
def leafShrink (u t : ℝ) : ℝ × ℂ :=
  ((1 - u) * (stdTube (t, 0)).1,
    ((1 - u : ℝ) : ℂ) + ((2 - 5 / 4 * u : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))

/-- The homotopy stays in the domain of a leaf. -/
theorem leafShrink_mem_leafDomain {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (t : ℝ) :
    leafShrink u t ∈ leafDomain := by
  have hh := abs_le.1 (abs_stdTube_core_fst_le t)
  set z := ((2 - 5 / 4 * u : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) with hz
  have hnz : ‖z‖ = 2 - 5 / 4 * u := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), mul_one]
  have hn1 : ‖((1 - u : ℝ) : ℂ)‖ = 1 - u := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hlow : 2 / 5 < ‖((1 - u : ℝ) : ℂ) + z‖ := by
    have := norm_sub_norm_le z (-((1 - u : ℝ) : ℂ))
    rw [norm_neg, hn1, hnz, sub_neg_eq_add, add_comm z] at this
    linarith
  have hfst : |(1 - u) * (stdTube (t, 0)).1| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  refine ⟨?_, hlow⟩
  rcases eq_or_lt_of_le h0 with rfl | hu
  · have e : leafShrink 0 t = stdTube (t, 0) := by
      simp [leafShrink, stdTube]
    rw [e]
    exact (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1.1
  · refine Or.inl ⟨hfst, (norm_add_le _ _).trans_lt ?_⟩
    rw [hn1, hnz]
    linarith

/-- The knot and the circle around the hole of a leaf form a link. -/
theorem exists_link_leafCircle
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsAtlas (Manifold.sphereOrientation 3) K.carrier leaf diskLeaf node edge ends twist χ)
    (l : Fin nl) :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, L 0 t = K 0 t) ∧
        ∀ t : ℝ, L 1 t = χ (Sum.inl l) (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  obtain ⟨hsm, hpr, -, -, -, -, hinj, hγl, -⟩ := h
  let c : ℝ → ℝ × ℂ := fun t => (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
  have hmem : ∀ t, c t ∈ leafDomain := fun t => by
    have hn : ‖(3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = 3 / 4 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      norm_num
    exact ⟨Or.inl ⟨by simp [c], by show ‖_‖ < 3; rw [hn]; norm_num⟩,
      by show _ < ‖_‖; rw [hn]; norm_num⟩
  have hoff : ∀ s t, K 0 s ≠ χ (Sum.inl l) (c t) := fun s t e =>
    hγl l _ (hmem t) (mem_iUnion.2 ⟨0, s, e⟩)
  have hc : ContDiff ℝ ∞ c := contDiff_const.prodMk (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
  refine ⟨{
    toFun := fun i t => if i = 0 then K 0 t else χ (Sum.inl l) (c t)
    contMDiff' := fun i => ?_
    periodic' := fun i t => ?_
    mfderiv_ne_zero' := fun i t => ?_
    injective' := fun i j s t hst => ?_ }, fun t => rfl, fun t => rfl⟩
  · fin_cases i
    · exact K.contMDiff 0
    · exact (hsm (Sum.inl l)).comp_contMDiff hc.contMDiff hmem
  · fin_cases i
    · exact K.periodic 0 t
    · show χ (Sum.inl l) (c (t + 2 * Real.pi)) = χ (Sum.inl l) (c t)
      congr 1
      simp only [c]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · fin_cases i
    · exact K.mfderiv_ne_zero 0 t
    · refine mfderiv_comp_ne_zero_of_preservesAt (g := c) (hpr (Sum.inl l) _ (hmem t)).2
        (((hsm (Sum.inl l)).contMDiffAt
          ((isOpen_chartDomain _).mem_nhds (hmem t))).mdifferentiableAt (by simp))
        ((hc.differentiable (by simp)) t).mdifferentiableAt ?_
      rw [mfderiv_eq_fderiv]
      intro h0
      have hd : HasDerivAt (fun τ : ℝ => (3 / 4 : ℂ) * Complex.exp ((τ : ℂ) * Complex.I))
          ((3 / 4 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t :=
        (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp.const_mul _).congr_deriv (by simp)
      have hd' : HasDerivAt c _ t := (hasDerivAt_const t (0 : ℝ)).prodMk hd
      have h1 : fderiv ℝ c t (1 : ℝ) = 0 :=
        (DFunLike.congr_fun (show fderiv ℝ c t = (0 : ℝ →L[ℝ] ℝ × ℂ) from h0) 1).trans rfl
      rw [hd'.hasFDerivAt.fderiv] at h1
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
      have h2 : (3 / 4 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) = 0 :=
        congrArg Prod.snd h1
      simp [Complex.exp_ne_zero] at h2
  · fin_cases i <;> fin_cases j
    · exact ⟨rfl, (K.injective hst).2⟩
    · exact absurd hst (hoff s t)
    · exact absurd hst.symm (hoff t s)
    · refine ⟨rfl, ?_⟩
      rcases (hinj _ _ _ _ (hmem s) (hmem t)).1 hst with ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, -⟩
      · have e' : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
          simpa [c] using congrArg Prod.snd e
        exact exists_int_of_exp_mul_I_eq e'
      · exact absurd ((endConstituent_eq_inl_iff.1 hx).trans (endConstituent_eq_inl_iff.1 hy).symm)
          hxy

/-- **The core at a leaf of a null clasper does not link the knot.** -/
theorem sphereLinkingNumber_leafCore_knot
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : GraphClasper (Manifold.sphereOrientation 3) K.carrier} (hG : G.IsYGraph ∧ G.IsNullClasper K)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes →
      ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsAtlas (Manifold.sphereOrientation 3) K.carrier G.leaf G.diskLeaf G.node G.edge ends
      twist χ) (l : Fin G.numLeaves)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = K 0 t) (h1 : ∀ t, L 1 t = χ (Sum.inl l) (stdTube (t, 0))) :
    L.sphereLinkingNumber 0 1 = 0 := by
  have hoff : ∀ u : I, ∀ t, χ (Sum.inl l) (leafShrink u t) ∉ range (L 0) := by
    rintro u t ⟨s, hs⟩
    rw [h0] at hs
    exact h.2.2.2.2.2.2.2.1 l _ (leafShrink_mem_leafDomain u.2.1 u.2.2 t)
      (mem_iUnion.2 ⟨0, s, hs⟩)
  have he : ∀ t, leafShrink 1 t = (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
      fun t => by
    simp [leafShrink]
    norm_num
  have he0 : ∀ t, leafShrink 0 t = stdTube (t, 0) := fun t => by simp [leafShrink, stdTube]
  have hper : ∀ u : ℝ, Function.Periodic (leafShrink u) (2 * Real.pi) := fun u t => by
    have e : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [leafShrink, stdTube_add_two_pi, e]
  -- the circle around the hole and the knot are a link
  obtain ⟨L', hL'0, hL'1⟩ : ∃ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      2, (∀ t, L' 0 t = K 0 t) ∧
        ∀ t : ℝ, L' 1 t = χ (Sum.inl l) (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
    exists_link_leafCircle h l
  have hG' : Continuous fun p : I × ℝ => χ (Sum.inl l) (leafShrink p.1 p.2) := by
    have hs : Continuous fun p : I × ℝ => stdTube (p.2, 0) :=
      contDiff_stdTube.continuous.comp (continuous_snd.prodMk continuous_const)
    have hc : Continuous fun p : I × ℝ => leafShrink p.1 p.2 := by
      simp only [leafShrink]
      fun_prop
    exact (h.1 (Sum.inl l)).continuousOn.comp_continuous hc fun p =>
      leafShrink_mem_leafDomain p.1.2.1 p.1.2.2 p.2
  rw [sphereLinkingNumber_eq_of_homotopy L L' (fun t => (h0 t).trans (hL'0 t).symm) hG'
    (fun u t => congrArg (χ _) (hper u t)) (fun p => hoff p.1 p.2)
    (fun t => (congrArg (χ _) (he0 t)).trans (h1 t).symm)
    fun t => (congrArg (χ _) (he t)).trans (hL'1 t).symm]
  exact sphereLinkingNumber_eq_zero_of_isNullClasper hG h l L' hL'0 hL'1

end SkeinStructure.NullType
