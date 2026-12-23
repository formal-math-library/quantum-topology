import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Lift
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Manifold

/-!
# A space with a Heegaard splitting is a closed manifold

At a point of the splitting surface the boundary charts of the two handlebodies are glued to a
chart of the space, after one of them is corrected along the hyperplane.
-/

noncomputable section

open Set Metric Topology WithLp

namespace Canon

variable {M : Type*} [TopologicalSpace M]

namespace HalfSpaceGluing

/-- The height and the horizontal coordinates of a point of the half-space. -/
def coord (y : EuclideanHalfSpace 3) : ℝ × (ℝ × ℝ) := (y.val 0, y.val 1, y.val 2)

/-- The point of the half-space over `a` at height `max s 0`. -/
def point (s : ℝ) (a : ℝ × ℝ) : EuclideanHalfSpace 3 :=
  ⟨!₂[max s 0, a.1, a.2], by simp⟩

theorem continuous_coord : Continuous coord := by
  unfold coord
  exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).prodMk
    (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
      ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val))

theorem continuous_point : Continuous fun q : ℝ × (ℝ × ℝ) => point q.1 q.2 := by
  unfold point
  fun_prop

theorem coord_point (s : ℝ) (a : ℝ × ℝ) : coord (point s a) = (max s 0, a) := by
  simp [coord, point]

theorem point_coord (y : EuclideanHalfSpace 3) : point (coord y).1 (coord y).2 = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [coord, point, y.2]

theorem point_of_nonpos {s : ℝ} (hs : s ≤ 0) (a : ℝ × ℝ) : point s a = point 0 a := by
  simp [point, max_eq_right hs]

/-- A map is continuous on a set if it is on its intersections with two closed sets that cover. -/
theorem continuousOn_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (h₁ : ContinuousOn f (s ∩ A)) (h₂ : ContinuousOn f (s ∩ B)) : ContinuousOn f s := by
  intro x hx
  rw [show s = s ∩ A ∪ s ∩ B by rw [← inter_union_distrib_left, hAB, inter_univ],
    continuousWithinAt_union]
  refine ⟨?_, ?_⟩
  · by_cases h : x ∈ A
    · exact h₁ x ⟨hx, h⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        h (hA.closure_subset (closure_mono inter_subset_right h'))
  · by_cases h : x ∈ B
    · exact h₂ x ⟨hx, h⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        h (hB.closure_subset (closure_mono inter_subset_right h'))

/-- The projection of the space to the subspace `W`, with the value `w₀` outside. -/
def proj (W : Set M) (w₀ : W) (x : M) : W := by
  classical exact if h : x ∈ W then ⟨x, h⟩ else w₀

omit [TopologicalSpace M] in
theorem proj_of_mem {W : Set M} (w₀ : W) {x : M} (h : x ∈ W) : proj W w₀ x = ⟨x, h⟩ := by
  simp [proj, h]

theorem continuousOn_proj (W : Set M) (w₀ : W) : ContinuousOn (proj W w₀) W := by
  rw [IsEmbedding.subtypeVal.continuousOn_iff]
  exact continuousOn_id.congr fun x hx => by simp [proj_of_mem w₀ hx]

variable (U V : Set M) (u₀ : U) (v₀ : V)
  (e : OpenPartialHomeomorph U (EuclideanHalfSpace 3))
  (e' : OpenPartialHomeomorph V (EuclideanHalfSpace 3))

/-- The change of the horizontal coordinates from `e` to `e'` along the hyperplane. -/
def change (a : ℝ × ℝ) : ℝ × ℝ := (coord (e' (proj V v₀ (e.symm (point 0 a) : M)))).2

/-- The horizontal coordinates of the points where both charts are defined. -/
def overlap : Set (ℝ × ℝ) :=
  {a | point 0 a ∈ e.target ∧ proj V v₀ (e.symm (point 0 a) : M) ∈ e'.source}

variable {U V u₀ v₀ e e'}

theorem symm_point_mem (h : ∀ w ∈ e.source, (w : M) ∈ V ↔ (e w).val 0 = 0) {a : ℝ × ℝ}
    (ha : a ∈ overlap U V v₀ e e') : (e.symm (point 0 a) : M) ∈ V := by
  rw [h _ (e.map_target ha.1), e.right_inv ha.1]
  simp [point]

theorem point_change (h : ∀ w ∈ e.source, (w : M) ∈ V ↔ (e w).val 0 = 0)
    (h' : ∀ w ∈ e'.source, (w : M) ∈ U ↔ (e' w).val 0 = 0) {a : ℝ × ℝ}
    (ha : a ∈ overlap U V v₀ e e') :
    point 0 (change U V v₀ e e' a) = e' (proj V v₀ (e.symm (point 0 a) : M)) := by
  set v := proj V v₀ (e.symm (point 0 a) : M) with hv
  have hvU : (v : M) ∈ U := by
    rw [hv, proj_of_mem v₀ (symm_point_mem h ha)]
    exact (e.symm (point 0 a)).2
  have h0 : (coord (e' v)).1 = 0 := (h' v ha.2).1 hvU
  rw [change, ← hv, ← h0, point_coord]

theorem change_mem (h : ∀ w ∈ e.source, (w : M) ∈ V ↔ (e w).val 0 = 0)
    (h' : ∀ w ∈ e'.source, (w : M) ∈ U ↔ (e' w).val 0 = 0) {a : ℝ × ℝ}
    (ha : a ∈ overlap U V v₀ e e') :
    change U V v₀ e e' a ∈ overlap V U u₀ e' e ∧
      change V U u₀ e' e (change U V v₀ e e' a) = a := by
  have hp := point_change h h' ha
  have hmemV := symm_point_mem h ha
  have hs : e'.symm (point 0 (change U V v₀ e e' a)) = ⟨(e.symm (point 0 a) : M), hmemV⟩ := by
    rw [hp, e'.left_inv ha.2, proj_of_mem v₀ hmemV]
  have hu : proj U u₀ (e'.symm (point 0 (change U V v₀ e e' a)) : M) = e.symm (point 0 a) := by
    rw [hs, proj_of_mem u₀ (e.symm (point 0 a)).2]
  refine ⟨⟨by rw [hp]; exact e'.map_source ha.2, by rw [hu]; exact e.map_target ha.1⟩, ?_⟩
  rw [change, hu, e.right_inv ha.1, coord_point]

theorem continuousOn_change (h : ∀ w ∈ e.source, (w : M) ∈ V ↔ (e w).val 0 = 0) :
    ContinuousOn (change U V v₀ e e') (overlap U V v₀ e e') := by
  have hpt : Continuous fun a : ℝ × ℝ => point 0 a :=
    continuous_point.comp (continuous_const.prodMk continuous_id)
  have h₁ : ContinuousOn (fun a => (e.symm (point 0 a) : M)) (overlap U V v₀ e e') :=
    continuous_subtype_val.comp_continuousOn
      (e.symm.continuousOn.comp hpt.continuousOn fun a ha => ha.1)
  exact (continuous_snd.comp continuous_coord).comp_continuousOn (e'.continuousOn.comp
    ((continuousOn_proj V v₀).comp h₁ fun a ha => symm_point_mem h ha) fun a ha => ha.2)

theorem isOpen_overlap (h : ∀ w ∈ e.source, (w : M) ∈ V ↔ (e w).val 0 = 0) :
    IsOpen (overlap U V v₀ e e') := by
  have hpt : Continuous fun a : ℝ × ℝ => point 0 a :=
    continuous_point.comp (continuous_const.prodMk continuous_id)
  have h₁ : ContinuousOn (fun a => (e.symm (point 0 a) : M))
      ((fun a => point 0 a) ⁻¹' e.target) :=
    continuous_subtype_val.comp_continuousOn
      (e.symm.continuousOn.comp hpt.continuousOn fun a ha => ha)
  have hm : MapsTo (fun a => (e.symm (point 0 a) : M)) ((fun a => point 0 a) ⁻¹' e.target) V :=
    fun a ha => by
      show (e.symm (point 0 a) : M) ∈ V
      rw [h _ (e.map_target ha), e.right_inv ha]
      simp [point]
  exact ((continuousOn_proj V v₀).comp h₁ hm).isOpen_inter_preimage (e.open_target.preimage hpt)
    e'.open_source

/-- Two boundary charts of the sides of a closed cover give a chart at a common point. -/
theorem exists_chart (hU : IsClosed U) (hV : IsClosed V) (hUV : U ∪ V = univ)
    (h : ∀ w ∈ e.source, (w : M) ∈ V ↔ (e w).val 0 = 0)
    (h' : ∀ w ∈ e'.source, (w : M) ∈ U ↔ (e' w).val 0 = 0) (huv : (u₀ : M) = v₀)
    (hu₀ : u₀ ∈ e.source) (hv₀ : v₀ ∈ e'.source) :
    ∃ Φ : OpenPartialHomeomorph M (ℝ × (ℝ × ℝ)), (u₀ : M) ∈ Φ.source ∧
      ∀ x ∈ Φ.source, (x ∈ U ↔ 0 ≤ (Φ x).1) ∧ (x ∈ V ↔ (Φ x).1 ≤ 0) := by
  classical
  set A := overlap U V v₀ e e'
  set A' := overlap V U u₀ e' e
  set φ := change U V v₀ e e'
  set φ' := change V U u₀ e' e
  have hA : IsOpen A := isOpen_overlap h
  have hA' : IsOpen A' := isOpen_overlap h'
  have hφ : ∀ a ∈ A, φ a ∈ A' ∧ φ' (φ a) = a := fun a ha => change_mem h h' ha
  have hφ' : ∀ a ∈ A', φ' a ∈ A ∧ φ (φ' a) = a := fun a ha => change_mem h' h ha
  set fU : U → ℝ × (ℝ × ℝ) := fun w => coord (e w)
  set fV : V → ℝ × (ℝ × ℝ) := fun w => (-(coord (e' w)).1, φ' (coord (e' w)).2)
  set sU : Set U := {w | w ∈ e.source ∧ (coord (e w)).2 ∈ A}
  set sV : Set V := {w | w ∈ e'.source ∧ (coord (e' w)).2 ∈ A'}
  have hsU : IsOpen sU := ((continuous_snd.comp continuous_coord).comp_continuousOn
    e.continuousOn).isOpen_inter_preimage e.open_source hA
  have hsV : IsOpen sV := ((continuous_snd.comp continuous_coord).comp_continuousOn
    e'.continuousOn).isOpen_inter_preimage e'.open_source hA'
  set O : Set M := (Subtype.val '' sUᶜ ∪ Subtype.val '' sVᶜ)ᶜ
  have hO : IsOpen O :=
    ((hU.isClosedMap_subtype_val _ hsU.isClosed_compl).union
      (hV.isClosedMap_subtype_val _ hsV.isClosed_compl)).isOpen_compl
  have hOU : ∀ (x : M) (hx : x ∈ U), x ∈ O → (⟨x, hx⟩ : U) ∈ sU := fun x hx hxO => by
    by_contra hn
    exact hxO (Or.inl ⟨⟨x, hx⟩, hn, rfl⟩)
  have hOV : ∀ (x : M) (hx : x ∈ V), x ∈ O → (⟨x, hx⟩ : V) ∈ sV := fun x hx hxO => by
    by_contra hn
    exact hxO (Or.inr ⟨⟨x, hx⟩, hn, rfl⟩)
  have hmemO : ∀ x : M, (∀ hx : x ∈ U, (⟨x, hx⟩ : U) ∈ sU) →
      (∀ hx : x ∈ V, (⟨x, hx⟩ : V) ∈ sV) → x ∈ O := by
    rintro x h₁ h₂ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact hw (h₁ w.2)
    · exact hw (h₂ w.2)
  -- on the hyperplane the two charts agree
  have hagree : ∀ (x : M) (hu : x ∈ U) (hv : x ∈ V), x ∈ O → fU ⟨x, hu⟩ = fV ⟨x, hv⟩ := by
    intro x hu hv hxO
    obtain ⟨hs, ha⟩ := hOU x hu hxO
    obtain ⟨hs', -⟩ := hOV x hv hxO
    have h0 : (coord (e ⟨x, hu⟩)).1 = 0 := (h _ hs).1 hv
    have h0' : (coord (e' ⟨x, hv⟩)).1 = 0 := (h' _ hs').1 hu
    have hpe : e.symm (point 0 (coord (e ⟨x, hu⟩)).2) = ⟨x, hu⟩ := by
      rw [← h0, point_coord, e.left_inv hs]
    have hc : φ (coord (e ⟨x, hu⟩)).2 = (coord (e' ⟨x, hv⟩)).2 := by
      show (coord (e' (proj V v₀ (e.symm _ : M)))).2 = _
      rw [hpe, proj_of_mem v₀ hv]
    refine Prod.ext ?_ ?_
    · show (coord (e ⟨x, hu⟩)).1 = -(coord (e' ⟨x, hv⟩)).1
      rw [h0, h0', neg_zero]
    · show (coord (e ⟨x, hu⟩)).2 = φ' (coord (e' ⟨x, hv⟩)).2
      rw [← hc, (hφ _ ha).2]
  set f : M → ℝ × (ℝ × ℝ) := fun x => if x ∈ U then fU (proj U u₀ x) else fV (proj V v₀ x)
  have hfU : ∀ (x : M) (hu : x ∈ U), f x = fU ⟨x, hu⟩ := fun x hu => by
    simp [f, hu, proj_of_mem u₀ hu]
  have hfV : ∀ (x : M) (hv : x ∈ V), x ∈ O → f x = fV ⟨x, hv⟩ := fun x hv hxO => by
    by_cases hu : x ∈ U
    · rw [hfU x hu, hagree x hu hv hxO]
    · simp [f, hu, proj_of_mem v₀ hv]
  set gU : ℝ × (ℝ × ℝ) → M := fun y => e.symm (point y.1 y.2)
  set gV : ℝ × (ℝ × ℝ) → M := fun y => e'.symm (point (-y.1) (φ y.2))
  set g : ℝ × (ℝ × ℝ) → M := fun y => if 0 ≤ y.1 then gU y else gV y
  set B : Set (ℝ × (ℝ × ℝ)) :=
    {y | y.2 ∈ A ∧ point y.1 y.2 ∈ e.target ∧ point (-y.1) (φ y.2) ∈ e'.target}
  have hgagree : ∀ y ∈ B, y.1 = 0 → gU y = gV y := by
    intro y hy hy0
    have hm := symm_point_mem h hy.1
    show (e.symm (point y.1 y.2) : M) = e'.symm (point (-y.1) (φ y.2))
    rw [hy0, neg_zero, point_change h h' hy.1, e'.left_inv hy.1.2, proj_of_mem v₀ hm]
  have hgV : ∀ y ∈ B, y.1 ≤ 0 → g y = gV y := fun y hy hy0 => by
    rcases eq_or_lt_of_le hy0 with h0 | h0
    · simp [g, h0, hgagree y hy h0]
    · simp [g, not_le.2 h0]
  have hB : IsOpen B := by
    have h₁ : IsOpen ((Prod.snd ⁻¹' A) ∩ (fun y : ℝ × (ℝ × ℝ) => point y.1 y.2) ⁻¹' e.target) :=
      (hA.preimage continuous_snd).inter (e.open_target.preimage continuous_point)
    have h₂ : ContinuousOn (fun y : ℝ × (ℝ × ℝ) => point (-y.1) (φ y.2))
        ((Prod.snd ⁻¹' A) ∩ (fun y : ℝ × (ℝ × ℝ) => point y.1 y.2) ⁻¹' e.target) :=
      continuous_point.comp_continuousOn (continuous_fst.neg.continuousOn.prodMk
        ((continuousOn_change h).comp continuous_snd.continuousOn fun y hy => hy.1))
    convert h₂.isOpen_inter_preimage h₁ e'.open_target using 1
    ext y
    exact ⟨fun hy => ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩, fun hy => ⟨hy.1.1, hy.1.2, hy.2⟩⟩
  have hcover := hUV.ge
  refine ⟨{
    toFun := f
    invFun := g
    source := O
    target := B
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := hO
    open_target := hB
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, ?_, fun x hx => ?_⟩
  · intro x hx
    by_cases hu : x ∈ U
    · obtain ⟨hs, ha⟩ := hOU x hu hx
      rw [hfU x hu]
      refine ⟨ha, by rw [point_coord]; exact e.map_source hs, ?_⟩
      have hn : -(coord (e ⟨x, hu⟩)).1 ≤ 0 := neg_nonpos.2 (e ⟨x, hu⟩).2
      rw [point_of_nonpos hn]
      exact (hφ _ ha).1.1
    · have hv : x ∈ V := (hcover (mem_univ x)).resolve_left hu
      obtain ⟨hs, ha⟩ := hOV x hv hx
      rw [hfV x hv hx]
      refine ⟨(hφ' _ ha).1, ?_, ?_⟩
      · have hn : -(coord (e' ⟨x, hv⟩)).1 ≤ 0 := neg_nonpos.2 (e' ⟨x, hv⟩).2
        rw [point_of_nonpos hn]
        exact (hφ' _ ha).1.1
      · show point (- -(coord (e' ⟨x, hv⟩)).1) (φ (φ' (coord (e' ⟨x, hv⟩)).2)) ∈ e'.target
        rw [neg_neg, (hφ' _ ha).2, point_coord]
        exact e'.map_source hs
  · intro y hy
    by_cases h0 : 0 ≤ y.1
    · have hg : g y = gU y := if_pos h0
      rw [hg]
      have hw := e.map_target hy.2.1
      have hc : coord (e (e.symm (point y.1 y.2))) = y := by
        rw [e.right_inv hy.2.1, coord_point, max_eq_left h0]
      refine hmemO _ (fun hx => ?_) fun hv => ?_
      · exact ⟨hw, show (coord (e (e.symm (point y.1 y.2)))).2 ∈ A by rw [hc]; exact hy.1⟩
      · have hy0 : y.1 = 0 := by
          have := (h _ hw).1 hv
          rw [e.right_inv hy.2.1] at this
          simpa [point, max_eq_left h0] using this
        have hge := hgagree y hy hy0
        have hw' := e'.map_target hy.2.2
        have hsub : (⟨gU y, hv⟩ : V) = e'.symm (point (-y.1) (φ y.2)) := Subtype.ext hge
        rw [show (⟨gU y, hv⟩ : V) = _ from hsub]
        refine ⟨hw', ?_⟩
        rw [e'.right_inv hy.2.2, coord_point]
        exact (hφ _ hy.1).1
    · have hg : g y = gV y := if_neg h0
      rw [hg]
      have hw := e'.map_target hy.2.2
      have hc : coord (e' (e'.symm (point (-y.1) (φ y.2)))) = (-y.1, φ y.2) := by
        rw [e'.right_inv hy.2.2, coord_point, max_eq_left (by linarith [not_le.1 h0])]
      refine hmemO _ (fun hu => ?_) fun hv => ?_
      · have := (h' _ hw).1 hu
        rw [e'.right_inv hy.2.2] at this
        simp [point, max_eq_left (by linarith [not_le.1 h0] : (0:ℝ) ≤ -y.1)] at this
        linarith [not_le.1 h0]
      · exact ⟨hw, show (coord (e' (e'.symm (point (-y.1) (φ y.2))))).2 ∈ A' by
          rw [hc]; exact (hφ _ hy.1).1⟩
  · intro x hx
    by_cases hu : x ∈ U
    · obtain ⟨hs, -⟩ := hOU x hu hx
      rw [hfU x hu]
      show (if 0 ≤ (coord (e ⟨x, hu⟩)).1 then _ else _) = x
      rw [if_pos (show 0 ≤ (coord (e ⟨x, hu⟩)).1 from (e ⟨x, hu⟩).2)]
      show (e.symm (point _ _) : M) = x
      rw [point_coord, e.left_inv hs]
    · have hv : x ∈ V := (hcover (mem_univ x)).resolve_left hu
      obtain ⟨hs, ha⟩ := hOV x hv hx
      have hne : (coord (e' ⟨x, hv⟩)).1 ≠ 0 := fun h0 => hu ((h' _ hs).2 h0)
      have hpos : 0 < (coord (e' ⟨x, hv⟩)).1 := lt_of_le_of_ne (e' ⟨x, hv⟩).2 hne.symm
      rw [hfV x hv hx]
      show (if 0 ≤ -(coord (e' ⟨x, hv⟩)).1 then _ else _) = x
      rw [if_neg (by linarith)]
      show (e'.symm (point (- -(coord (e' ⟨x, hv⟩)).1) (φ (φ' (coord (e' ⟨x, hv⟩)).2))) : M) = x
      rw [neg_neg, (hφ' _ ha).2, point_coord, e'.left_inv hs]
  · intro y hy
    by_cases h0 : 0 ≤ y.1
    · rw [show g y = gU y from if_pos h0, hfU _ (e.symm _).2]
      show coord (e ⟨_, _⟩) = y
      rw [Subtype.coe_eta, e.right_inv hy.2.1, coord_point, max_eq_left h0]
    · have hg : g y = gV y := if_neg h0
      have hlt := not_le.1 h0
      have hu : gV y ∉ U := fun hu => by
        have := (h' _ (e'.map_target hy.2.2)).1 hu
        rw [e'.right_inv hy.2.2] at this
        simp [point, max_eq_left (by linarith : (0:ℝ) ≤ -y.1)] at this
        linarith
      have hv : gV y ∈ V := (e'.symm _).2
      rw [hg]
      simp only [f, if_neg hu, proj_of_mem v₀ hv]
      show (-(coord (e' ⟨_, _⟩)).1, φ' (coord (e' ⟨_, _⟩)).2) = y
      rw [Subtype.coe_eta, e'.right_inv hy.2.2, coord_point, max_eq_left (by linarith),
        (hφ _ hy.1).2]
      simp
  · refine continuousOn_of_closed_cover hU hV hUV ?_ ?_
    · have : ContinuousOn (fun x => fU (proj U u₀ x)) (O ∩ U) := by
        refine (continuous_coord.comp_continuousOn e.continuousOn).comp
          ((continuousOn_proj U u₀).mono inter_subset_right) fun x hx => ?_
        rw [proj_of_mem u₀ hx.2]
        exact (hOU x hx.2 hx.1).1
      exact this.congr fun x hx => by
        show f x = fU (proj U u₀ x)
        rw [hfU x hx.2, proj_of_mem u₀ hx.2]
    · have h₁ : ContinuousOn (fun x => coord (e' (proj V v₀ x))) (O ∩ V) := by
        refine (continuous_coord.comp_continuousOn e'.continuousOn).comp
          ((continuousOn_proj V v₀).mono inter_subset_right) fun x hx => ?_
        rw [proj_of_mem v₀ hx.2]
        exact (hOV x hx.2 hx.1).1
      have : ContinuousOn (fun x => fV (proj V v₀ x)) (O ∩ V) :=
        (continuous_fst.comp_continuousOn h₁).neg.prodMk ((continuousOn_change h').comp
          (continuous_snd.comp_continuousOn h₁) fun x hx => by
            show (coord (e' (proj V v₀ x))).2 ∈ A'
            rw [proj_of_mem v₀ hx.2]
            exact (hOV x hx.2 hx.1).2)
      exact this.congr fun x hx => by
        show f x = fV (proj V v₀ x)
        rw [hfV x hx.2 hx.1, proj_of_mem v₀ hx.2]
  · refine continuousOn_of_closed_cover (A := {y | 0 ≤ y.1}) (B := {y | y.1 ≤ 0})
      (isClosed_le continuous_const continuous_fst) (isClosed_le continuous_fst continuous_const)
      (eq_univ_of_forall fun y => le_total 0 y.1) ?_ ?_
    · have : ContinuousOn gU (B ∩ {y | 0 ≤ y.1}) := continuous_subtype_val.comp_continuousOn
        (e.symm.continuousOn.comp continuous_point.continuousOn fun y hy => hy.1.2.1)
      exact this.congr fun y hy => if_pos hy.2
    · have : ContinuousOn gV (B ∩ {y | y.1 ≤ 0}) := continuous_subtype_val.comp_continuousOn
        (e'.symm.continuousOn.comp (continuous_point.comp_continuousOn
          (continuous_fst.neg.continuousOn.prodMk ((continuousOn_change h).comp
            continuous_snd.continuousOn fun y hy => hy.1.1))) fun y hy => hy.1.2.2)
      exact this.congr fun y hy => hgV y hy.1 hy.2
  · have huV : (u₀ : M) ∈ V := huv ▸ v₀.2
    have hvU : (v₀ : M) ∈ U := huv ▸ u₀.2
    have hcu : proj V v₀ (u₀ : M) = v₀ := (proj_of_mem v₀ huV).trans (Subtype.ext huv)
    have hcv : proj U u₀ (v₀ : M) = u₀ := (proj_of_mem u₀ hvU).trans (Subtype.ext huv.symm)
    have hp : point 0 (coord (e u₀)).2 = e u₀ := by
      have h0 : (coord (e u₀)).1 = 0 := (h u₀ hu₀).1 huV
      rw [← h0, point_coord]
    have hp' : point 0 (coord (e' v₀)).2 = e' v₀ := by
      have h0 : (coord (e' v₀)).1 = 0 := (h' v₀ hv₀).1 hvU
      rw [← h0, point_coord]
    refine hmemO _ (fun hx => ?_) fun hv => ?_
    · refine ⟨hu₀, ⟨by rw [hp]; exact e.map_source hu₀, ?_⟩⟩
      rw [hp, e.left_inv hu₀, hcu]
      exact hv₀
    · rw [show (⟨(u₀ : M), hv⟩ : V) = v₀ from Subtype.ext huv]
      refine ⟨hv₀, ⟨by rw [hp']; exact e'.map_source hv₀, ?_⟩⟩
      rw [hp', e'.left_inv hv₀, hcv]
      exact hu₀
  · show (x ∈ U ↔ 0 ≤ (f x).1) ∧ (x ∈ V ↔ (f x).1 ≤ 0)
    by_cases hu : x ∈ U
    · obtain ⟨hs, -⟩ := hOU x hu hx
      have h0 : 0 ≤ (f x).1 := by
        rw [hfU x hu]
        exact (e ⟨x, hu⟩).2
      refine ⟨iff_of_true hu h0, ?_⟩
      rw [hfU x hu]
      exact (h _ hs).trans ⟨fun e0 => e0.le, fun e0 => le_antisymm e0 (e ⟨x, hu⟩).2⟩
    · have hv : x ∈ V := (hcover (mem_univ x)).resolve_left hu
      obtain ⟨hs, -⟩ := hOV x hv hx
      have hne : (coord (e' ⟨x, hv⟩)).1 ≠ 0 := fun h0 => hu ((h' _ hs).2 h0)
      have hpos : 0 < (coord (e' ⟨x, hv⟩)).1 := lt_of_le_of_ne (e' ⟨x, hv⟩).2 hne.symm
      rw [hfV x hv hx]
      exact ⟨iff_of_false hu (not_le.2 (neg_lt_zero.2 hpos)),
        iff_of_true hv (neg_lt_zero.2 hpos).le⟩

end HalfSpaceGluing

/-- A handlebody is compact. -/
theorem IsHandlebody.compactSpace {g : ℕ} {X : Type*} [TopologicalSpace X] (h : IsHandlebody g X) :
    CompactSpace X := by
  obtain ⟨e⟩ := h
  have hc : IsCompact (standardHandlebody g) := by
    rw [standardHandlebody, discWithHoles, sdiff_eq]
    exact ((isCompact_closedBall _ _).inter_right
      (isOpen_iUnion fun _ => isOpen_ball).isClosed_compl).prod isCompact_Icc
  have : CompactSpace (standardHandlebody g) := isCompact_iff_compactSpace.1 hc
  exact e.symm.compactSpace

namespace IsHeegaardSplitting

variable {g : ℕ} {U V : Set M}

theorem compactSpace (h : IsHeegaardSplitting g U V) : CompactSpace M := by
  have := h.isHandlebody_left.compactSpace
  have := h.isHandlebody_right.compactSpace
  exact isCompact_univ_iff.1 (h.union_eq_univ ▸
    (isCompact_iff_compactSpace.2 inferInstance).union (isCompact_iff_compactSpace.2 inferInstance))

theorem t2Space (h : IsHeegaardSplitting g U V) : T2Space M := by
  have := h.isHandlebody_left.compactSpace
  have := h.isHandlebody_right.compactSpace
  have := h.isHandlebody_left.isTopologicalManifoldWithBoundary.t2Space
  have := h.isHandlebody_right.isTopologicalManifoldWithBoundary.t2Space
  rw [t2_iff_isClosed_diagonal]
  have key : ∀ W : Set M, T2Space W → IsClosed W →
      IsClosed {p : M × M | p.1 = p.2 ∧ p.1 ∈ W} := fun W _ hW => by
    have h' := (hW.isClosedEmbedding_subtypeVal.prodMap
      hW.isClosedEmbedding_subtypeVal).isClosedMap _ isClosed_diagonal
    convert h' using 1
    ext ⟨a, b⟩
    constructor
    · rintro ⟨(hab : a = b), ha⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hab ▸ ha⟩), Subtype.ext hab, rfl⟩
    · rintro ⟨⟨w, w'⟩, (rfl : w = w'), hw⟩
      simp only [Prod.map, Prod.mk.injEq] at hw
      exact ⟨hw.1.symm.trans hw.2, hw.1 ▸ w.2⟩
  convert (key U inferInstance h.isClosed_left).union (key V inferInstance h.isClosed_right)
  ext ⟨a, b⟩
  exact ⟨fun hab => (h.union_eq_univ.ge (mem_univ a)).imp (fun ha => ⟨hab, ha⟩)
    fun ha => ⟨hab, ha⟩, fun hab => hab.elim And.left And.left⟩

/-- A point of one handlebody that is not in the other has a Euclidean neighbourhood. -/
theorem mem_interior_left (h : IsHeegaardSplitting g U V) {x : M} (hxU : x ∈ U) (hxV : x ∉ V) :
    x ∈ manifoldInterior 3 M := by
  obtain ⟨c, hc⟩ : (⟨x, hxU⟩ : U) ∈ manifoldInterior 3 U := by
    by_contra hn
    exact hxV (h.inter_eq_boundary_left.subset (mem_image_of_mem _ hn)).2
  have hVo : IsOpen Vᶜ := h.isClosed_right.isOpen_compl
  have hsub : Vᶜ ⊆ U := fun y hy => (h.union_eq_univ.ge (mem_univ y)).resolve_right hy
  let ι : (⟨Vᶜ, hVo⟩ : TopologicalSpace.Opens M) → U := fun y => ⟨y.1, hsub y.2⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    convert hVo.preimage (continuous_subtype_val (p := (· ∈ U))) using 1
    ext y
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  have : Nonempty (⟨Vᶜ, hVo⟩ : TopologicalSpace.Opens M) := ⟨⟨x, hxV⟩⟩
  refine ⟨((TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe _ this).symm.trans
    (hι.toOpenPartialHomeomorph ι)).trans c, ?_⟩
  have hsymm : (TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe _ this).symm x =
      ⟨x, hxV⟩ := by
    exact (TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe _ this).left_inv
      (x := ⟨x, hxV⟩) (mem_univ _)
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm]
  exact ⟨⟨by simpa using hxV, by simp⟩, hc⟩

/-- The two sides may be exchanged. -/
theorem symm (h : IsHeegaardSplitting g U V) : IsHeegaardSplitting g V U :=
  ⟨h.isClosed_right, h.isClosed_left, union_comm U V ▸ h.union_eq_univ, h.isHandlebody_right,
    h.isHandlebody_left, h.inter_eq_boundary_right.trans (inter_comm U V),
    h.inter_eq_boundary_left.trans (inter_comm U V)⟩

/-- At a point of the splitting surface there is a chart with the first handlebody where the first
coordinate is at least `0` and the second where it is at most `0`. -/
theorem exists_chart (h : IsHeegaardSplitting g U V) {x : M} (hu : x ∈ U) (hv : x ∈ V) :
    ∃ Φ : OpenPartialHomeomorph M (ℝ × (ℝ × ℝ)), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ U ↔ 0 ≤ (Φ y).1) ∧ (y ∈ V ↔ (Φ y).1 ≤ 0) := by
  obtain ⟨e, he⟩ := h.isHandlebody_left.isTopologicalManifoldWithBoundary.exists_chart ⟨x, hu⟩
  obtain ⟨e', he'⟩ :=
    h.isHandlebody_right.isTopologicalManifoldWithBoundary.exists_chart ⟨x, hv⟩
  have key : ∀ (A B : Set M), IsHeegaardSplitting g A B →
      ∀ (c : OpenPartialHomeomorph A (EuclideanHalfSpace 3)), ∀ w ∈ c.source,
        (w : M) ∈ B ↔ (c w).val 0 = 0 := fun A B hAB c w hw => by
    rw [← mem_manifoldBoundary_halfSpace_iff,
      ← OpenPartialHomeomorph.mem_manifoldBoundary_iff c hw]
    refine ⟨fun hB => ?_, fun hb => (hAB.inter_eq_boundary_left.subset (mem_image_of_mem _ hb)).2⟩
    obtain ⟨w', hw', hww⟩ := hAB.inter_eq_boundary_left.ge ⟨w.2, hB⟩
    exact Subtype.ext hww ▸ hw'
  exact HalfSpaceGluing.exists_chart (u₀ := ⟨x, hu⟩) (v₀ := ⟨x, hv⟩)
    h.isClosed_left h.isClosed_right h.union_eq_univ (key U V h e) (key V U h.symm e') rfl he he'

/-- A space with a Heegaard splitting is a closed three-manifold. -/
theorem isClosedTopologicalManifold (h : IsHeegaardSplitting g U V) :
    IsClosedTopologicalManifold 3 M := by
  have := h.compactSpace
  have := h.t2Space
  have hint : manifoldInterior 3 M = univ := eq_univ_of_forall fun x => by
    by_cases hu : x ∈ U
    swap
    · exact h.symm.mem_interior_left ((h.union_eq_univ.ge (mem_univ x)).resolve_left hu) hu
    by_cases hv : x ∈ V
    swap
    · exact h.mem_interior_left hu hv
    obtain ⟨Φ, hΦ, -⟩ := h.exists_chart hu hv
    obtain ⟨L⟩ : Nonempty ((ℝ × (ℝ × ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
    exact ⟨Φ.trans L.toHomeomorph.toOpenPartialHomeomorph, by simp [hΦ]⟩
  refine ⟨inferInstance, inferInstance, ?_, hint⟩
  choose c hc using fun x => (hint.ge (mem_univ x) : x ∈ manifoldInterior 3 M)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := mem_range_self }
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M

/-- A space with a Heegaard splitting along a connected surface is connected. -/
theorem connectedSpace {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (h : IsHeegaardSplitting g U V) {ι : X → M} (hι : Continuous ι) (hr : range ι = U ∩ V) :
    ConnectedSpace M := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hF : IsPreconnected (U ∩ V) := hr ▸ isPreconnected_range hι
  have key : ∀ W : Set M, IsHandlebody g W → Subtype.val '' manifoldBoundary 3 W = U ∩ V →
      ∀ w ∈ W, ∃ s : Set M, IsPreconnected s ∧ w ∈ s ∧ (s ∩ (U ∩ V)).Nonempty := by
    intro W hW hb w hw
    obtain ⟨e⟩ := hW
    set q := e ⟨w, hw⟩
    let seg : Icc (0 : ℝ) 1 → W := fun t => e.symm ⟨(q.1.1, t.1), q.2.1, t.2⟩
    have hs : Continuous fun t => (seg t : M) :=
      continuous_subtype_val.comp (e.symm.continuous.comp (by fun_prop))
    have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    refine ⟨range fun t => (seg t : M), isPreconnected_range hs, ⟨⟨q.1.2, q.2.2⟩, ?_⟩,
      seg ⟨0, le_rfl, zero_le_one⟩, mem_range_self _, ?_⟩
    · show (e.symm _ : M) = w
      rw [show (⟨(q.1.1, q.1.2), q.2.1, q.2.2⟩ : standardHandlebody g) = q from rfl,
        e.symm_apply_apply]
    · rw [← hb]
      refine mem_image_of_mem _ ?_
      rw [← image_manifoldBoundary e.symm]
      exact mem_image_of_mem _ (bottom_mem_manifoldBoundary _ rfl)
  choose! s hsp hsm hsF using fun w => show ∃ s : Set M, IsPreconnected s ∧ w ∈ s ∧
      (s ∩ (U ∩ V)).Nonempty from
    (h.union_eq_univ.ge (mem_univ w)).elim (key U h.isHandlebody_left h.inter_eq_boundary_left w)
      (key V h.isHandlebody_right h.inter_eq_boundary_right w)
  refine connectedSpace_iff_univ.2 ⟨⟨ι x₀, mem_univ _⟩, ?_⟩
  refine isPreconnected_of_forall (ι x₀) fun w _ => ⟨U ∩ V ∪ s w, subset_univ _,
    Or.inl (hr ▸ mem_range_self x₀), Or.inr (hsm w), ?_⟩
  obtain ⟨y, hy, hyF⟩ := hsF w
  exact hF.union y hyF hy (hsp w)

end IsHeegaardSplitting

end Canon

end
