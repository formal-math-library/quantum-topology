import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron

/-!
# Points of the three kinds in simple polyhedra

General facts on the three local models of a simple polyhedron: each is a cone cut off by the unit
box, so a point keeps its kind under open embeddings, and the three kinds exclude each other.

## Main results

* `SpinePointKinds.kind_of_map`: a continuous injection of a model onto a neighbourhood gives the
  kind of a point.
* `SpinePointKinds.kind_openEmbedding_iff`: open embeddings keep and reflect the kinds.
* `SpinePointKinds.not_disc_of_plane`: a plane that is no neighbourhood forbids the disc kind.
-/

noncomputable section

open Set Topology Function Filter

namespace SpinePointKinds

variable {X : Type*} [TopologicalSpace X]

/-- A compact set that is a neighbourhood of `0` in a cone and is star shaped at `0`. -/
structure IsConeModel (m : Set (Fin 3 → ℝ)) : Prop where
  /-- The set is compact. -/
  isCompact : IsCompact m
  /-- It contains `0`. -/
  zero_mem : (0 : Fin 3 → ℝ) ∈ m
  /-- Shrinking keeps it inside. -/
  smul_mem : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ x ∈ m, ε • x ∈ m
  /-- Its shrunk copies are neighbourhoods of `0` in it. -/
  small_mem : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ m, ‖x‖ < ε → ε⁻¹ • x ∈ m

/-- A continuous injection of a compact model onto a neighbourhood gives the kind of a point. -/
theorem kind_of_map [T2Space X] {m : Set (Fin 3 → ℝ)} (hm : IsConeModel m) (f : m → X)
    (hf : Continuous f) (hi : Injective f) {x : X} (h0 : f ⟨0, hm.zero_mem⟩ = x)
    (hn : range f ∈ 𝓝 x) : IsSpinePointOfKind X m x := by
  have : CompactSpace m := isCompact_iff_compactSpace.1 hm.isCompact
  let g : m ≃ₜ range f := (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph
  refine ⟨range f, hn, (isCompact_range hf).isClosed, g.symm, ⟨_, h0⟩, ?_⟩
  exact congrArg Subtype.val
    (g.symm_apply_eq.2 (Subtype.ext h0.symm : _ = g ⟨0, hm.zero_mem⟩))

/-- The neighbourhood of a point of some kind can be taken inside any given neighbourhood. -/
theorem exists_small {m : Set (Fin 3 → ℝ)} (hm : IsConeModel m) {x : X}
    (h : IsSpinePointOfKind X m x) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ f : m → X, Continuous f ∧ Injective f ∧ f ⟨0, hm.zero_mem⟩ = x ∧ range f ∈ 𝓝 x ∧
      range f ⊆ U := by
  obtain ⟨N, hN, -, h, hx, h0⟩ := h
  have h0' : h.symm ⟨0, hm.zero_mem⟩ = ⟨x, hx⟩ := by
    rw [h.symm_apply_eq]; exact Subtype.ext h0.symm
  have hV : (fun z : m => (h.symm z : X)) ⁻¹' U ∈ 𝓝 (⟨0, hm.zero_mem⟩ : m) :=
    (continuous_subtype_val.comp h.symm.continuous).continuousAt.preimage_mem_nhds
      (by simp only [comp_apply, h0']; exact hU)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨R, hR⟩ := hm.isCompact.isBounded.exists_norm_le
  set ε := min 1 (r / (2 * (|R| + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hsmall : ∀ z : m, ‖ε • (z : Fin 3 → ℝ)‖ < r := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    calc ε * ‖(z : Fin 3 → ℝ)‖ ≤ r / (2 * (|R| + 1)) * (|R| + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith [hR z z.2, le_abs_self R]
      _ < r := by field_simp; linarith
  let f : m → X := fun z => h.symm ⟨ε • (z : Fin 3 → ℝ), hm.smul_mem ε hε0.le hε1 z z.2⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (h.symm.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.const_smul ε) _))
  · intro a b hab
    have := congrArg Subtype.val (h.symm.injective (Subtype.ext hab))
    exact Subtype.ext (smul_right_injective _ hε0.ne' this)
  · change (h.symm ⟨ε • (0 : Fin 3 → ℝ), _⟩ : X) = x
    simp only [smul_zero]
    exact congrArg Subtype.val h0'
  · have hW : {y : N | ‖(h y : Fin 3 → ℝ)‖ < ε} ∈ 𝓝 (⟨x, hx⟩ : N) :=
      (isOpen_lt (continuous_subtype_val.comp h.continuous).norm continuous_const).mem_nhds
        (by simp [h0, hε0])
    obtain ⟨V, hV, hVW⟩ := mem_nhds_induced _ _ _ |>.1 hW
    refine mem_of_superset (inter_mem hV hN) fun y ⟨hy, hyN⟩ => ?_
    have hlt : ‖(h ⟨y, hyN⟩ : Fin 3 → ℝ)‖ < ε :=
      hVW (show (⟨y, hyN⟩ : N) ∈ Subtype.val ⁻¹' V from hy)
    refine ⟨⟨_, hm.small_mem ε hε0 hε1 _ (h ⟨y, hyN⟩).2 hlt⟩, ?_⟩
    simp [f, smul_smul, hε0.ne']
  · rintro _ ⟨z, rfl⟩
    exact hrV (mem_ball_zero_iff.2 (hsmall z))

/-- Open embeddings into Hausdorff spaces keep and reflect the kind of a point. -/
theorem kind_openEmbedding_iff [T2Space X] {Y : Type*} [TopologicalSpace Y] {e : Y → X}
    (he : IsOpenEmbedding e) {m : Set (Fin 3 → ℝ)} (hm : IsConeModel m) (y : Y) :
    IsSpinePointOfKind X m (e y) ↔ IsSpinePointOfKind Y m y := by
  have : T2Space Y := he.isEmbedding.t2Space
  constructor
  · intro h
    obtain ⟨f, hf, hi, h0, hn, hsub⟩ := exists_small hm h
      (he.isOpen_range.mem_nhds (mem_range_self y))
    choose g hg using fun z => hsub (mem_range_self z)
    have hgc : Continuous g := he.isInducing.continuous_iff.2 (by
      have : e ∘ g = f := funext hg
      rwa [this])
    refine kind_of_map hm g hgc (fun a b hab => hi (by rw [← hg, ← hg, hab]))
      (he.injective (by rw [hg, h0])) ?_
    have : range g = e ⁻¹' range f := by
      ext w
      constructor
      · rintro ⟨z, rfl⟩; exact ⟨z, (hg z).symm⟩
      · rintro ⟨z, hz⟩; exact ⟨z, he.injective (by rw [hg, hz])⟩
    rw [this]
    exact he.continuous.continuousAt.preimage_mem_nhds hn
  · intro h
    obtain ⟨f, hf, hi, h0, hn, -⟩ := exists_small hm h univ_mem
    refine kind_of_map hm (e ∘ f) (he.continuous.comp hf) (he.injective.comp hi)
      (congrArg e h0) ?_
    rw [range_comp]
    exact he.isOpenMap.image_mem_nhds hn

/-- The first two coordinates. -/
def planeCoords (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0, x 1]

/-- The disc model is a cone model. -/
theorem isConeModel_disc : IsConeModel SpineModel.disc where
  isCompact := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin 3 → ℝ) 1) ?_ ?_
    · simp only [SpineModel.disc, ofPred_and]
      exact (isClosed_eq (continuous_apply 2) continuous_const).inter
        ((isClosed_le (continuous_apply 0).abs continuous_const).inter
          (isClosed_le (continuous_apply 1).abs continuous_const))
    · rintro x ⟨h2, h0, h1⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> simp [h2, h0, h1]
  zero_mem := by simp [SpineModel.disc]
  smul_mem ε h h' x := by
    rintro ⟨h2, h0, h1⟩
    refine ⟨by simp [h2], ?_, ?_⟩ <;> rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h]
    exacts [mul_le_one₀ h' (abs_nonneg _) h0, mul_le_one₀ h' (abs_nonneg _) h1]
  small_mem ε h _ x := by
    rintro ⟨h2, -, -⟩ hlt
    refine ⟨by simp [h2], ?_, ?_⟩ <;>
      (rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos h, inv_mul_le_one₀ h]
       exact ((norm_le_pi_norm x _).trans_lt hlt).le)

/-- A point in a plane that is no neighbourhood of it is not a point of the disc kind. -/
theorem not_disc_of_plane [T2Space X] {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {p : (Fin 2 → ℝ) → X} (hc : ContinuousOn p U) (hi : InjOn p U) {u : Fin 2 → ℝ} (hu : u ∈ U)
    (hn : p '' U ∉ 𝓝 (p u)) : ¬IsSpinePointOfKind X SpineModel.disc (p u) := by
  rintro ⟨N, hN, -, h, hx, -⟩
  let q : X → Fin 2 → ℝ := extend Subtype.val (fun y : N => planeCoords (h y)) fun _ => 0
  have hq : ∀ y : N, q y = planeCoords (h y) := fun y =>
    Subtype.val_injective.extend_apply _ _ y
  have hqc : ContinuousOn q N := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : N.domRestrict q = fun y : N => planeCoords (h y) := funext hq
    rw [this]
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ((continuous_apply (A := fun _ : Fin 3 => ℝ) 0).comp
        (continuous_subtype_val.comp h.continuous) : _)
    · exact ((continuous_apply (A := fun _ : Fin 3 => ℝ) 1).comp
        (continuous_subtype_val.comp h.continuous) : _)
  have hqi : InjOn q N := by
    intro a ha b hb hab
    rw [hq ⟨a, ha⟩, hq ⟨b, hb⟩] at hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    simp only [planeCoords, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    refine congrArg Subtype.val (h.injective (Subtype.ext (funext fun i => ?_)) : (⟨a, ha⟩ : N) =
      ⟨b, hb⟩)
    fin_cases i
    · exact h0
    · exact h1
    · exact (h ⟨a, ha⟩).2.1.trans (h ⟨b, hb⟩).2.1.symm
  set U' := U ∩ p ⁻¹' interior N
  have hU' : IsOpen U' := hc.isOpen_inter_preimage hU isOpen_interior
  have huU' : u ∈ U' := ⟨hu, mem_interior_iff_mem_nhds.2 hN⟩
  have hopen : IsOpen (q ∘ p '' U') :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU'
      (hqc.comp (hc.mono inter_subset_left) fun v hv => interior_subset hv.2)
      fun a ha b hb hab => hi ha.1 hb.1 (hqi (interior_subset ha.2) (interior_subset hb.2) hab)
  have hW : q ⁻¹' (q ∘ p '' U') ∈ 𝓝[N] p u :=
    (hqc (p u) hx).preimage_mem_nhdsWithin (hopen.mem_nhds ⟨u, huU', rfl⟩)
  rw [nhdsWithin_eq_nhds.2 hN] at hW
  refine hn (mem_of_superset (inter_mem hW hN) ?_)
  rintro y ⟨⟨v, hv, hqv⟩, hy⟩
  exact ⟨v, hv.1, hqi (interior_subset hv.2) hy hqv⟩

end SpinePointKinds
