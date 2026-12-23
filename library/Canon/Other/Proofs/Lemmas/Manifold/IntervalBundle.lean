import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.LocalDimension
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.UnitInterval

/-!
# Spaces fibred by intervals over surfaces

At the end of a fibre a space fibred by intervals over a surface has no chart to three-space, and
such a space is no region of the plane.
-/

noncomputable section

open Set Metric Topology Bundle
open scoped unitInterval

namespace Canon

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B] {p : M → B}

/-- The end of a fibre interval is no interior point of the three-manifold. -/
theorem notMem_manifoldInterior_end (e : Trivialization I p) {b : B} (hb : b ∈ e.baseSet)
    (c : OpenPartialHomeomorph B (EuclideanHalfSpace 2)) (hc : b ∈ c.source) :
    e.toOpenPartialHomeomorph.symm (b, 0) ∉ manifoldInterior 3 M := by
  rintro ⟨φ, hφ⟩
  let : PseudoMetricSpace (EuclideanHalfSpace 2) := Subtype.pseudoMetricSpace
  let ψ : OpenPartialHomeomorph (EuclideanHalfSpace 2 × I) (EuclideanSpace ℝ (Fin 3)) :=
    ((c.symm.prod (OpenPartialHomeomorph.refl I)).trans e.toOpenPartialHomeomorph.symm).trans φ
  set q : EuclideanHalfSpace 2 × I := (c b, 0) with hq
  have hqs : q ∈ ψ.source := by
    simp [ψ, hq, c.map_source hc, c.left_inv hc, e.target_eq, hb, hφ]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ψ.open_source q hqs
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  refine not_contractibleSpace_punctured ψ (ball_mem_nhds q hδ0)
    ((ball_subset_ball (min_le_left ε 1)).trans hball) ?_
  let T : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {x | x ∈ ball ((c b).val, (0 : ℝ)) δ ∧ 0 ≤ x.1 0 ∧ 0 ≤ x.2 ∧ x ≠ ((c b).val, 0)}
  have hle : ∀ x : T, (x : EuclideanSpace ℝ (Fin 2) × ℝ).2 ≤ 1 := fun x => by
    have := x.2.1
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at this
    linarith [le_abs_self x.1.2, min_le_right ε 1]
  let h : {x : EuclideanHalfSpace 2 × I // x ∈ ball q δ ∧ x ≠ q} ≃ₜ T :=
    { toFun := fun x => ⟨(x.1.1.val, (x.1.2 : ℝ)), x.2.1, x.1.1.2, x.1.2.2.1, fun hx => x.2.2 (by
        simp only [Prod.mk.injEq] at hx
        exact Prod.ext (Subtype.ext hx.1) (Subtype.ext hx.2))⟩
      invFun := fun x => ⟨(⟨x.1.1, x.2.2.1⟩, ⟨x.1.2, x.2.2.2.1, hle x⟩), x.2.1, fun hx =>
        x.2.2.2.2 (Prod.ext (congrArg (fun z => (Prod.fst z).val) hx)
          (congrArg (fun z => ((Prod.snd z : I) : ℝ)) hx))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := Continuous.subtype_mk (Continuous.prodMk
        (Continuous.subtype_mk (by fun_prop) _) (Continuous.subtype_mk (by fun_prop) _)) _ }
  have hm : ((c b).val, δ / 2) ∈ T := by
    refine ⟨?_, (c b).2, by positivity, fun hx => ?_⟩
    · simp [Prod.dist_eq, abs_of_pos hδ0, hδ0]
    · linarith [congrArg Prod.snd hx]
  have hT : StarConvex ℝ ((c b).val, δ / 2) T := by
    intro x hx a t ha ht hat
    refine ⟨convex_ball _ _ hm.1 hx.1 ha ht hat, ?_, ?_, fun hx' => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ha (c b).2, mul_nonneg ht hx.2.1]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_nonneg ha hm.2.2.1, mul_nonneg ht hx.2.2.1]
    · have h2 := congrArg Prod.snd hx'
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
      have ha0 : a = 0 := by nlinarith [mul_nonneg ht hx.2.2.1]
      subst ha0
      rw [zero_add] at hat
      subst hat
      exact hx.2.2.2 (by simpa using hx')
  have := hT.contractibleSpace ⟨_, hm⟩
  exact h.contractibleSpace

/-- Every point has in its connected component a point outside the interior. -/
theorem exists_notMem_manifoldInterior_mem_connectedComponent
    (hB : IsTopologicalManifoldWithBoundary 2 B) (h : ∀ b : B, ∃ e : Trivialization I p,
      b ∈ e.baseSet)
    (m : M) : ∃ x ∈ connectedComponent m, x ∉ manifoldInterior 3 M := by
  obtain ⟨e, he⟩ := h (p m)
  obtain ⟨c, hc⟩ := hB.exists_chart (p m)
  refine ⟨_, ?_, notMem_manifoldInterior_end e he c hc⟩
  have hcont : Continuous fun s : I => e.toOpenPartialHomeomorph.symm (p m, s) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_id) fun s => by simp [e.target_eq, he]
  refine (isPreconnected_range hcont).subset_connectedComponent ⟨(e m).2, ?_⟩ ⟨0, rfl⟩
  exact e.symm_apply_mk_proj (e.mem_source.2 he)

/-- The open interval as an open piece of the closed one. -/
def interiorInterval : OpenPartialHomeomorph ℝ I where
  toFun := projIcc (0 : ℝ) 1 zero_le_one
  invFun := Subtype.val
  source := Ioo (0 : ℝ) 1
  target := {t | (t : ℝ) ∈ Ioo (0 : ℝ) 1}
  map_source' t ht := by
    change (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Ioo (0 : ℝ) 1
    rwa [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
  map_target' _ ht := ht
  left_inv' t ht := by rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
  right_inv' t _ := projIcc_val zero_le_one t
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo.preimage continuous_subtype_val
  continuousOn_toFun := continuous_projIcc.continuousOn
  continuousOn_invFun := continuous_subtype_val.continuousOn

/-- A space fibred by intervals over a surface is no planar region with dense interior. -/
theorem false_of_intervalFibration_of_isEmbedding_plane
    (hB : IsTopologicalManifoldWithBoundary 2 B)
    (h : ∀ b : B, ∃ e : Trivialization I p, b ∈ e.baseSet) [Nonempty M]
    {i : M → EuclideanSpace ℝ (Fin 2)} (hi : IsEmbedding i)
    (hd : range i ⊆ closure (interior (range i))) : False := by
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨e, he⟩ := h (p m)
  obtain ⟨c, hc⟩ := hB.exists_chart (p m)
  let : PseudoMetricSpace (EuclideanHalfSpace 2) := Subtype.pseudoMetricSpace
  set ψ := (c.symm.prod (OpenPartialHomeomorph.refl I)).trans e.toOpenPartialHomeomorph.symm
    with hψ
  set b := c (p m) with hb
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ψ.open_source (b, 0)
    (by simp [hψ, hb, c.map_source hc, c.left_inv hc, e.target_eq, he])
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  let D := (euclideanToHalfSpace.prod interiorInterval).trans ψ
  let u : EuclideanHalfSpace 2 := ⟨b.val + EuclideanSpace.single 0 (δ / 2), by
    simpa using add_nonneg b.2 (half_pos hδ0).le⟩
  have hδ1 : δ / 2 < 1 := by linarith [min_le_right ε 1]
  have hu : u ∈ (euclideanToHalfSpace (n := 2)).target := by
    simpa [u] using add_pos_of_nonneg_of_pos b.2 (half_pos hδ0)
  have hD : (euclideanToHalfSpace.symm u, δ / 2) ∈ D.source := by
    refine ⟨⟨by simp, half_pos hδ0, hδ1⟩, hball ?_⟩
    change (euclideanToHalfSpace (euclideanToHalfSpace.symm u),
      projIcc (0 : ℝ) 1 zero_le_one (δ / 2))
      ∈ ball (b, (0 : I)) ε
    rw [euclideanToHalfSpace.right_inv hu, mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq,
      Subtype.dist_eq, projIcc_of_mem _ ⟨(half_pos hδ0).le, hδ1.le⟩, Real.dist_eq]
    constructor <;>
      simp [u, abs_of_pos hδ0, abs_div] <;> linarith [min_le_left ε 1]
  obtain ⟨W, hW, hWD⟩ := hi.isInducing.isOpen_iff.1 D.open_target
  have hiW : i (D (euclideanToHalfSpace.symm u, δ / 2)) ∈ W := by
    rw [← mem_preimage, hWD]
    exact D.map_source hD
  obtain ⟨y, hyW, hyint⟩ := mem_closure_iff.1 (hd (mem_range_self _)) W hW hiW
  obtain ⟨m', rfl⟩ := interior_subset hyint
  let V : TopologicalSpace.Opens M :=
    ⟨i ⁻¹' interior (range i), isOpen_interior.preimage hi.continuous⟩
  have : Nonempty V := ⟨⟨m', hyint⟩⟩
  have hV : IsOpenEmbedding (i ∘ (Subtype.val : V → M)) := by
    refine ⟨hi.comp IsEmbedding.subtypeVal, ?_⟩
    rw [range_comp, Subtype.range_coe_subtype]
    change IsOpen (i '' (i ⁻¹' interior (range i)))
    rw [image_preimage_eq_of_subset interior_subset]
    exact isOpen_interior
  let K := (V.openPartialHomeomorphSubtypeCoe this).symm.trans (hV.toOpenPartialHomeomorph _)
  have hm' : m' ∈ D.target := by rw [← hWD]; exact hyW
  have hK : m' ∈ K.source := by simpa [K, V] using hyint
  have := finrank_eq_of_mem_source (D.trans K)
    (show D.symm m' ∈ (D.trans K).source from ⟨D.map_target hm', by simpa [D.right_inv hm'] using hK⟩)
  simp at this

/-- The plane times a line is three-space. -/
def planeProdLine : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q.1 0, q.1 1, q.2]
  invFun v := (!₂[v 0, v 1], v 2)
  left_inv q := Prod.ext (PiLp.ext fun i => by fin_cases i <;> rfl) rfl
  right_inv v := PiLp.ext fun i => by fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
      (continuous_pi fun i => ?_)).prodMk (PiLp.continuous_apply 2 _ 2)
    fin_cases i <;> simp <;> fun_prop

/-- The middle of a fibre over an interior point of the base is an interior point. -/
theorem mem_manifoldInterior_of_middle (e : Trivialization I p) {x : M} (hx : x ∈ e.source)
    (hb : p x ∈ manifoldInterior 2 B) (ht : ((e x).2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    x ∈ manifoldInterior 3 M := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨e.toOpenPartialHomeomorph.trans
    ((c.prod interiorInterval.symm).trans planeProdLine.toOpenPartialHomeomorph), ?_⟩
  simp [hx, hc, interiorInterval]
  exact ⟨ht.1, ht.2⟩

/-- An end of a fibre is no interior point. -/
theorem notMem_manifoldInterior_of_end (e : Trivialization I p) {x : M} (hx : x ∈ e.source)
    (hB : IsTopologicalManifoldWithBoundary 2 B) (ht : ((e x).2 : ℝ) ∉ Ioo (0 : ℝ) 1) :
    x ∉ manifoldInterior 3 M := by
  obtain ⟨c, hc⟩ := hB.exists_chart (p x)
  have hb : p x ∈ e.baseSet := e.mem_source.1 hx
  rcases eq_or_lt_of_le (e x).2.2.1 with h | h
  · have := notMem_manifoldInterior_end e hb c hc
    rwa [show (0 : I) = (e x).2 from Subtype.ext h, e.symm_apply_mk_proj hx] at this
  · have h1 : ((e x).2 : ℝ) = 1 := le_antisymm (e x).2.2.2 (not_lt.1 fun h' => ht ⟨h, h'⟩)
    have := notMem_manifoldInterior_end (e.transFiberHomeomorph unitInterval.symmHomeomorph)
      (by simpa [Trivialization.transFiberHomeomorph] using hb) c hc
    have h2 : unitInterval.symmHomeomorph.symm 0 = (e x).2 :=
      (Homeomorph.symm_apply_eq _).2 (Subtype.ext (by simp [unitInterval.symmHomeomorph, h1]))
    change e.toOpenPartialHomeomorph.symm (p x, unitInterval.symmHomeomorph.symm 0) ∉ _ at this
    rwa [h2, e.symm_apply_mk_proj hx] at this

/-- A point over the boundary of the base is no interior point. -/
theorem notMem_manifoldInterior_of_base (e : Trivialization I p) {x : M} (hx : x ∈ e.source)
    (hB : IsTopologicalManifoldWithBoundary 2 B) (hb : p x ∉ manifoldInterior 2 B) :
    x ∉ manifoldInterior 3 M := by
  obtain ⟨c, hc, h0⟩ := hB.mem_manifoldBoundary_iff.1 hb
  by_cases ht : ((e x).2 : ℝ) ∈ Ioo (0 : ℝ) 1
  · let g : OpenPartialHomeomorph (EuclideanHalfSpace 2 × ℝ) (EuclideanHalfSpace 3) :=
      Homeomorph.toOpenPartialHomeomorph
      { toFun := fun q => ⟨planeProdLine (q.1.val, q.2), q.1.2⟩
        invFun := fun v => (⟨(planeProdLine.symm v.val).1, v.2⟩, (planeProdLine.symm v.val).2)
        left_inv := fun q => Prod.ext (Subtype.ext (by simp)) (by simp)
        right_inv := fun v => Subtype.ext (by simp)
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        continuous_invFun := (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop) }
    refine (OpenPartialHomeomorph.mem_manifoldBoundary_iff (e.toOpenPartialHomeomorph.trans
      ((c.prod interiorInterval.symm).trans g)) ?_).2
      (mem_manifoldBoundary_halfSpace_iff.2 ?_)
    · simp [g, hx, hc, interiorInterval]
      exact ⟨ht.1, ht.2⟩
    · simpa [g, e.coe_fst hx, planeProdLine] using h0
  · exact notMem_manifoldInterior_of_end e hx hB ht

end Canon
