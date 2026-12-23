/-
The order of the crossings along a strand is kept by an isotopy of plane diagrams.
-/
import Canon.Lemmas.Tangle.CrossingCount
import Canon.Lemmas.Tangle.MoveExamples
import Canon.Lemmas.Tangle.DiagramExamples

/-!
# The order of the crossings along a strand

Along a smooth family of tangles in generic position the crossings of the plane diagram move
continuously and never meet, so the order in which an arc meets its crossings with two other arcs
cannot change.  A triple point move does change it.  Hence the two sides of the triple point move
of the triangle of three strands do not have isotopic plane diagrams, although they have the same
number of crossings.

The proof follows the set of the parameters of the family at which, along a given arc, a crossing
with a second arc comes before a crossing with a third one.  It is open, because transversal
double points persist and move continuously, and closed, because the parameter domains are
compact and the two crossings cannot come together: the diagrams have no triple points.

## Main results

* `TangleB.IsSmoothFamily.crossesBefore_iff`: the order of two crossings along an arc is the same
  in all members of a smooth family of tangles in generic position.
* `TangleB.not_diagramIsotopic_triangleTangle`: the triangle of three strands and the triangle with
  the third strand pushed across the crossing of the other two do not have isotopic diagrams.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- Along the arc `i` of the tangle `T`, run in the direction of its parameter, a crossing with
the arc `j` comes before a crossing with the arc `k`: the arc `i` lies over or under a point of the
arc `j` at a parameter `t₁`, and over or under a point of the arc `k` at a later parameter `t₂`.
The relation is used for three different arcs. -/
def CrossesBefore (T : TangleB a c) (i j k : Fin a) : Prop :=
  ∃ t₁ ∈ Icc (0 : ℝ) 1, ∃ t₂ ∈ Icc (0 : ℝ) 1, ∃ t₃ ∈ Icc (0 : ℝ) 1, ∃ t₄ ∈ Icc (0 : ℝ) 1,
    proj (T.arc i t₁) = proj (T.arc j t₃) ∧ proj (T.arc i t₂) = proj (T.arc k t₄) ∧ t₁ < t₂

/-- A crossing of a member in generic position of a smooth family of tangles persists in the
nearby members: the parameters of its two branches can be followed continuously. -/
theorem IsSmoothFamily.exists_tendsto_crossing {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {s₀ : ℝ} (hg : (F s₀).HasGenericProjection) {k k' : Fin a ⊕ Fin c} {t t' : ℝ}
    (ht : t ∈ familyDomain k) (ht' : t' ∈ familyDomain k')
    (hne : familyCurve F k s₀ t ≠ familyCurve F k' s₀ t')
    (hproj : projCurve F k s₀ t = projCurve F k' s₀ t') :
    ∃ α β : ℝ → ℝ, Tendsto α (𝓝 s₀) (𝓝 t) ∧ Tendsto β (𝓝 s₀) (𝓝 t') ∧
      ∀ᶠ s in 𝓝 s₀, α s ∈ familyDomain k ∧ β s ∈ familyDomain k' ∧
        projCurve F k s (α s) = projCurve F k' s (β s) := by
  have hd₁ := eventually_mem_familyDomain_of_ne F s₀ ht ht' hne hproj
  have hd₂ := eventually_mem_familyDomain_of_ne F s₀ ht' ht hne.symm hproj.symm
  have htr : det2L (deriv (projCurve F k s₀) t) (deriv (projCurve F k' s₀) t') ≠ 0 := by
    rw [det2L_apply, deriv_projCurve, deriv_projCurve]
    exact hg.2.1 _ ((mem_jets_iff_familyCurve F s₀).2 ⟨k, t, ht, rfl⟩) _
      ((mem_jets_iff_familyCurve F s₀).2 ⟨k', t', ht', rfl⟩) hne hproj
  obtain ⟨α, β, hα, hβ, ⟨α', β', hα', hβ', -⟩, hloc⟩ :=
    Reidemeister.Smooth.exists_crossing isAreaForm_det2L (hF.contDiff_projCurve k)
      (hF.contDiff_projCurve k') hproj htr
  obtain ⟨δ, -, -, ε, hε, hall⟩ := hloc 1 one_pos
  have hcα : Tendsto α (𝓝 s₀) (𝓝 t) := by
    rw [← hα]
    exact hα'.continuousAt
  have hcβ : Tendsto β (𝓝 s₀) (𝓝 t') := by
    rw [← hβ]
    exact hβ'.continuousAt
  refine ⟨α, β, hcα, hcβ, ?_⟩
  filter_upwards [hcα.eventually hd₁, hcβ.eventually hd₂, Metric.ball_mem_nhds s₀ hε]
    with s hs₁ hs₂ hs₃
  exact ⟨hs₁, hs₂, (hall s (by simpa [Real.dist_eq] using hs₃)).2.2.1⟩

/-- The order of two crossings along an arc is an open condition in a smooth family of tangles,
at a member in generic position. -/
theorem IsSmoothFamily.eventually_crossesBefore {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {s₀ : ℝ} (hg : (F s₀).HasGenericProjection) {i j k : Fin a} (hij : i ≠ j) (hik : i ≠ k)
    (h : (F s₀).CrossesBefore i j k) : ∀ᶠ s in 𝓝 s₀, (F s).CrossesBefore i j k := by
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, e₁, e₂, hlt⟩ := h
  have hne₁ : familyCurve F (Sum.inl i) s₀ t₁ ≠ familyCurve F (Sum.inl j) s₀ t₃ := fun e =>
    hij ((F s₀).arc_injective i j t₁ ht₁ t₃ ht₃ e).1
  have hne₂ : familyCurve F (Sum.inl i) s₀ t₂ ≠ familyCurve F (Sum.inl k) s₀ t₄ := fun e =>
    hik ((F s₀).arc_injective i k t₂ ht₂ t₄ ht₄ e).1
  obtain ⟨α₁, β₁, hα₁, -, h₁⟩ := hF.exists_tendsto_crossing hg (k := Sum.inl i)
    (k' := Sum.inl j) ht₁ ht₃ hne₁ e₁
  obtain ⟨α₂, β₂, hα₂, -, h₂⟩ := hF.exists_tendsto_crossing hg (k := Sum.inl i)
    (k' := Sum.inl k) ht₂ ht₄ hne₂ e₂
  filter_upwards [h₁, h₂, hα₁.eventually_lt hα₂ hlt] with s hs₁ hs₂ hs₃
  exact ⟨α₁ s, hs₁.1, α₂ s, hs₂.1, β₁ s, hs₁.2.1, β₂ s, hs₂.2.1, hs₁.2.2, hs₂.2.2, hs₃⟩

/-- The order of two crossings along an arc is a closed condition in a smooth family of tangles
in generic position: the parameter domains are compact, and two crossings of an arc with two
other arcs do not come together, because the diagrams have no triple points. -/
theorem IsSmoothFamily.isClosed_crossesBefore {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hgen : ∀ s, (F s).HasGenericProjection) {i j k : Fin a} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : IsClosed {s | (F s).CrossesBefore i j k} := by
  have hc : ∀ l : Fin a, Continuous fun q : ℝ × ℝ => proj ((F q.1).arc l q.2) := fun l =>
    (hF.contDiff_projCurve (Sum.inl l)).continuous
  have hC : IsClosed {p : ℝ × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 |
      proj ((F p.1).arc i p.2.1) = proj ((F p.1).arc j p.2.2.2.1) ∧
      proj ((F p.1).arc i p.2.2.1) = proj ((F p.1).arc k p.2.2.2.2) ∧
      (p.2.1 : ℝ) ≤ p.2.2.1} := by
    have h₃ : IsClosed {p : ℝ × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 |
        (p.2.1 : ℝ) ≤ p.2.2.1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine (isClosed_eq ?_ ?_).inter ((isClosed_eq ?_ ?_).inter h₃)
    · exact (hc i).comp (continuous_fst.prodMk (by fun_prop))
    · exact (hc j).comp (continuous_fst.prodMk (by fun_prop))
    · exact (hc i).comp (continuous_fst.prodMk (by fun_prop))
    · exact (hc k).comp (continuous_fst.prodMk (by fun_prop))
  have himg : {s | (F s).CrossesBefore i j k} = Prod.fst ''
      {p : ℝ × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 |
        proj ((F p.1).arc i p.2.1) = proj ((F p.1).arc j p.2.2.2.1) ∧
        proj ((F p.1).arc i p.2.2.1) = proj ((F p.1).arc k p.2.2.2.2) ∧
        (p.2.1 : ℝ) ≤ p.2.2.1} := by
    ext s
    constructor
    · rintro ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, e₁, e₂, hlt⟩
      exact ⟨(s, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩, ⟨t₄, ht₄⟩), ⟨e₁, e₂, hlt.le⟩, rfl⟩
    · rintro ⟨⟨s', t₁, t₂, t₃, t₄⟩, ⟨e₁, e₂, hle⟩, rfl⟩
      refine ⟨t₁, t₁.2, t₂, t₂.2, t₃, t₃.2, t₄, t₄.2, e₁, e₂, lt_of_le_of_ne hle fun e => ?_⟩
      have hmem : ∀ (l : Fin a) (t : Icc (0 : ℝ) 1), (F s').arc l t ∈ (F s').carrier :=
        fun l t => Or.inl (mem_iUnion.2 ⟨l, t, t.2, rfl⟩)
      simp only at e₁ e₂ e
      rw [← e] at e₂
      rcases (hgen s').2.2 _ (hmem j t₃) _ (hmem i t₁) _ (hmem k t₄) e₁.symm e₂ with h | h | h
      · exact hij ((F s').arc_injective j i t₃ t₃.2 t₁ t₁.2 h).1.symm
      · exact hik ((F s').arc_injective i k t₁ t₁.2 t₄ t₄.2 h).1
      · exact hjk ((F s').arc_injective j k t₃ t₃.2 t₄ t₄.2 h).1
  rw [himg]
  exact isClosedMap_fst_of_compactSpace _ hC

/-- **The order of the crossings along a strand does not change.**  In all members of a smooth
family of tangles in generic position, the crossings of a given arc with two other arcs are met
in the same order. -/
theorem IsSmoothFamily.crossesBefore_iff {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hgen : ∀ s, (F s).HasGenericProjection) {i j k : Fin a} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (s u : ℝ) : (F s).CrossesBefore i j k ↔ (F u).CrossesBefore i j k := by
  have hclopen : IsClopen {s | (F s).CrossesBefore i j k} :=
    ⟨hF.isClosed_crossesBefore hgen hij hik hjk, isOpen_iff_mem_nhds.2 fun s hs =>
      hF.eventually_crossesBefore (hgen s) hij hik hs⟩
  rcases isClopen_iff.1 hclopen with h | h
  · have h' : ∀ v, ¬ (F v).CrossesBefore i j k := fun v hv =>
      (Set.ext_iff.1 h v).1 hv
    exact iff_of_false (h' s) (h' u)
  · have h' : ∀ v, (F v).CrossesBefore i j k := fun v => (Set.ext_iff.1 h v).2 (mem_univ v)
    exact iff_of_true (h' s) (h' u)

/-! ### The two sides of the triple point move of the triangle -/

/-- A continuous injective function on the unit interval keeps or reverses the order, according
to the order of its values at the end points. -/
theorem lt_iff_of_injOn_Icc {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1)) (hi : InjOn h (Icc 0 1))
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    t < t' ↔ if h 0 < h 1 then h t < h t' else h t' < h t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases hc.strictMonoOn_of_injOn_Icc' zero_le_one hi with hm | hm
  · rw [if_pos (hm h0 h1 zero_lt_one)]
    exact (hm.lt_iff_lt ht ht').symm
  · rw [if_neg (not_lt.2 (hm h0 h1 zero_lt_one).le)]
    exact (hm.lt_iff_gt ht' ht).symm

/-- In a family with fixed end points that starts at a tangle with the image of `T` and arrives at
a tangle with the image of `T'`, where `T` and `T'` have the same end points arc by arc, the arcs
of the first and of the last member are the arcs of `T` and of `T'`, numbered in the same way. -/
theorem exists_perm_arc_image_eq_of_hasFixedEnds {F : ℝ → TangleB a c} (hE : HasFixedEnds F)
    {T T' : TangleB a c} (hw : (F 0).width = T.width) (hh : (F 0).height = T.height)
    (hc : (F 0).carrier = T.carrier) (hw' : (F 1).width = T'.width)
    (hh' : (F 1).height = T'.height) (hc' : (F 1).carrier = T'.carrier)
    (h0 : ∀ i, T.arc i 0 = T'.arc i 0) (h1 : ∀ i, T.arc i 1 = T'.arc i 1) :
    ∃ σ : Equiv.Perm (Fin a), ∀ i,
      (F 0).arc (σ i) '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 ∧
        (F 1).arc (σ i) '' Icc (0 : ℝ) 1 = T'.arc i '' Icc (0 : ℝ) 1 := by
  obtain ⟨σ, hσ⟩ := exists_perm_arc_image_eq hw.symm hh.symm hc.symm
  obtain ⟨σ', hσ'⟩ := exists_perm_arc_image_eq hw'.symm hh'.symm hc'.symm
  refine ⟨σ, fun i => ⟨hσ i, ?_⟩⟩
  have hmem : (F 0).arc (σ i) 0 ∈ T.arc i '' Icc (0 : ℝ) 1 := by
    rw [← hσ i]
    exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  obtain ⟨t, ht, e⟩ := hmem
  have hend : t = 0 ∨ t = 1 := by
    by_contra hne
    rw [not_or] at hne
    have hbox := T.arc_mem_openBox i t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
    rw [e, ← hw, ← hh] at hbox
    exact notMem_endLines_of_mem_openBox hbox ((F 0).arc_zero_mem (σ i))
  have hmem' : (F 0).arc (σ i) 0 ∈ T'.arc i '' Icc (0 : ℝ) 1 := by
    rcases hend with rfl | rfl
    · exact ⟨0, ht, by rw [← h0 i, e]⟩
    · exact ⟨1, ht, by rw [← h1 i, e]⟩
  rw [← hσ' i] at hmem'
  obtain ⟨t', ht', e'⟩ := hmem'
  have e'' : (F 1).arc (σ' i) t' = (F 1).arc (σ i) 0 := by rw [e', (hE 1 (σ i)).1]
  have hi := ((F 1).arc_injective (σ' i) (σ i) t' ht' 0 (left_mem_Icc.2 zero_le_one) e'').1
  rw [← hi]
  exact hσ' i

/-- In a tangle whose arcs are the three strands of the triangle, the first strand meets its
crossing with the third strand before its crossing with the second exactly when it runs upwards
and the third strand is not pushed, or runs downwards and the third strand is pushed: the crossing
with the second strand is at the height `1/2`, and the crossing with the third at the height `1/4`,
or `3/4` when it is pushed. -/
theorem crossesBefore_of_image_eq_triangleTangle (p : Bool) {G : TangleB 3 0}
    {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ i, G.arc (σ i) '' Icc (0 : ℝ) 1 = (triangleTangle p false).arc i '' Icc (0 : ℝ) 1) :
    G.CrossesBefore (σ 0) (σ 2) (σ 1) ↔
      if (G.arc (σ 0) 0).2.2 < (G.arc (σ 0) 1).2.2 then
        (if p then (3 / 4 : ℝ) else 1 / 4) < 1 / 2
      else (1 / 2 : ℝ) < if p then 3 / 4 else 1 / 4 := by
  have hg := triangleTangle_isGraphOf p false
  have hpt : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ Icc (0 : ℝ) 1,
      G.arc (σ i) t = (triangleX p i z, triangleY false i z, z) := by
    intro i t ht
    have hmem : G.arc (σ i) t ∈ (triangleTangle p false).arc i '' Icc (0 : ℝ) 1 := by
      rw [← hσ i]
      exact ⟨t, ht, rfl⟩
    obtain ⟨z, hz, e⟩ := hmem
    exact ⟨z, hz, by rw [← e, hg i z]⟩
  have hex : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      G.arc (σ i) t = (triangleX p i z, triangleY false i z, z) := by
    intro i z hz
    have hmem : (triangleTangle p false).arc i z ∈ G.arc (σ i) '' Icc (0 : ℝ) 1 := by
      rw [hσ i]
      exact ⟨z, hz, rfl⟩
    obtain ⟨t, ht, e⟩ := hmem
    exact ⟨t, ht, by rw [e, hg i z]⟩
  have hcont : ContinuousOn (fun t => (G.arc (σ 0) t).2.2) (Icc 0 1) :=
    ((continuous_snd.comp continuous_snd).comp (G.arc_contDiff (σ 0)).continuous).continuousOn
  have hinj : InjOn (fun t => (G.arc (σ 0) t).2.2) (Icc 0 1) := by
    intro t ht t' ht' e
    obtain ⟨z, -, ez⟩ := hpt 0 t ht
    obtain ⟨z', -, ez'⟩ := hpt 0 t' ht'
    have e' : z = z' := by simpa only [ez, ez'] using e
    have e'' : G.arc (σ 0) t = G.arc (σ 0) t' := by rw [ez, ez', e']
    exact (G.arc_injective _ _ t ht t' ht' e'').2
  have hC : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₃ ∈ Icc (0 : ℝ) 1,
      proj (G.arc (σ 0) t₁) = proj (G.arc (σ 2) t₃) →
        (G.arc (σ 0) t₁).2.2 = if p then 3 / 4 else 1 / 4 := by
    intro t₁ ht₁ t₃ ht₃ e
    obtain ⟨z₁, -, e₁⟩ := hpt 0 t₁ ht₁
    obtain ⟨z₃, -, e₃⟩ := hpt 2 t₃ ht₃
    rw [e₁, e₃] at e
    rw [e₁]
    have ez : z₁ = z₃ := congrArg Prod.snd e
    have ex : triangleX p 0 z₁ = triangleX p 2 z₃ := congrArg Prod.fst e
    rw [← ez] at ex
    exact (triangleX_zero_eq_two_iff p).1 ex
  have hB : ∀ t₂ ∈ Icc (0 : ℝ) 1, ∀ t₄ ∈ Icc (0 : ℝ) 1,
      proj (G.arc (σ 0) t₂) = proj (G.arc (σ 1) t₄) → (G.arc (σ 0) t₂).2.2 = 1 / 2 := by
    intro t₂ ht₂ t₄ ht₄ e
    obtain ⟨z₂, -, e₂⟩ := hpt 0 t₂ ht₂
    obtain ⟨z₄, -, e₄⟩ := hpt 1 t₄ ht₄
    rw [e₂, e₄] at e
    rw [e₂]
    have ez : z₂ = z₄ := congrArg Prod.snd e
    have ex : triangleX p 0 z₂ = triangleX p 1 z₄ := congrArg Prod.fst e
    rw [← ez] at ex
    exact (triangleX_zero_eq_one_iff p).1 ex
  constructor
  · rintro ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, e₁, e₂, hlt⟩
    have hif := (lt_iff_of_injOn_Icc hcont hinj ht₁ ht₂).1 hlt
    simp only [hC t₁ ht₁ t₃ ht₃ e₁, hB t₂ ht₂ t₄ ht₄ e₂] at hif
    exact hif
  · intro hif
    have hzC : (if p then (3 / 4 : ℝ) else 1 / 4) ∈ Icc (0 : ℝ) 1 := by
      cases p <;> norm_num
    have hzB : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨t₁, ht₁, e₁⟩ := hex 0 _ hzC
    obtain ⟨t₃, ht₃, e₃⟩ := hex 2 _ hzC
    obtain ⟨t₂, ht₂, e₂⟩ := hex 0 _ hzB
    obtain ⟨t₄, ht₄, e₄⟩ := hex 1 _ hzB
    have p₁ : proj (G.arc (σ 0) t₁) = proj (G.arc (σ 2) t₃) := by
      rw [e₁, e₃]
      exact Prod.ext ((triangleX_zero_eq_two_iff p).2 rfl) rfl
    have p₂ : proj (G.arc (σ 0) t₂) = proj (G.arc (σ 1) t₄) := by
      rw [e₂, e₄]
      exact Prod.ext ((triangleX_zero_eq_one_iff p).2 rfl) rfl
    refine ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, p₁, p₂,
      (lt_iff_of_injOn_Icc hcont hinj ht₁ ht₂).2 ?_⟩
    simp only [e₁, e₂]
    exact hif

/-- **A triple point move is not an isotopy of plane diagrams.**  The triangle of three strands
and the triangle with the third strand pushed across the crossing of the other two do not have
isotopic plane diagrams: along an isotopy of diagrams the first strand would meet its crossings
with the other two strands in the same order. -/
theorem not_diagramIsotopic_triangleTangle :
    ¬ (triangleTangle false false).DiagramIsotopic (triangleTangle true false) := by
  rintro ⟨hw, hh, F, hF, hE, hgen, hw0, hh0, hc0, hc1⟩
  have hg₀ := triangleTangle_isGraphOf false false
  have hg₁ := triangleTangle_isGraphOf true false
  have hw1 : (F 1).width = (triangleTangle true false).width := by rw [hF.1 1, hw0, hw]
  have hh1 : (F 1).height = (triangleTangle true false).height := by rw [hF.2.1 1, hh0, hh]
  obtain ⟨σ, hσ⟩ := exists_perm_arc_image_eq_of_hasFixedEnds hE hw0 hh0 hc0 hw1 hh1 hc1
    (fun i => by rw [hg₀, hg₁, triangleX_agree false true i (Or.inl (by norm_num))])
    (fun i => by rw [hg₀, hg₁, triangleX_agree false true i (Or.inr (by norm_num))])
  have h₀ := crossesBefore_of_image_eq_triangleTangle false fun i => (hσ i).1
  have h₁ := crossesBefore_of_image_eq_triangleTangle true fun i => (hσ i).2
  have hne : ∀ i j : Fin 3, i ≠ j → σ i ≠ σ j := fun i j h e => h (σ.injective e)
  have hiff := hF.crossesBefore_iff hgen (hne 0 2 (by decide)) (hne 0 1 (by decide))
    (hne 2 1 (by decide)) 0 1
  rw [h₀, h₁, (hE 1 (σ 0)).1, (hE 1 (σ 0)).2] at hiff
  by_cases hup : ((F 0).arc (σ 0) 0).2.2 < ((F 0).arc (σ 0) 1).2.2
  · simp only [hup, if_true] at hiff
    norm_num at hiff
  · simp only [hup, if_false] at hiff
    norm_num at hiff

/-- The triangle and the triangle with the third strand pushed across the crossing of the other
two are related by a triple point move, in either direction. -/
theorem isTriplePointMove_triangleTangle (p : Bool) :
    (triangleTangle p false).IsTriplePointMove (triangleTangle (!p) false) := by
  obtain ⟨s, hs, es, q₁, c1⟩ := triangle_cross_zero_one p false
  obtain ⟨u, hu, eu, q₂, c2⟩ := triangle_cross_zero_two p
  obtain ⟨v, -, -, r₃, c3⟩ := triangle_cross_one_two p
  obtain ⟨s', hs', es', q₁', c1'⟩ := triangle_cross_zero_one (!p) false
  obtain ⟨u', hu', eu', q₂', c2'⟩ := triangle_cross_zero_two (!p)
  obtain ⟨v', -, -, r₃', c3'⟩ := triangle_cross_one_two (!p)
  refine ⟨(1 / 2, 1 / 24), (7 / 2, 23 / 24),
    ⟨rfl, rfl, hasGenericProjection_triangleTangle p false,
      hasGenericProjection_triangleTangle _ false,
      band_subset_strip, band_nonempty, triangle_carrier_diff p _ false⟩,
    triangleStrand p false 0, triangleStrand p false 1, triangleStrand p false 2,
    triangleStrand (!p) false 0, triangleStrand (!p) false 1, triangleStrand (!p) false 2,
    triangleStrand_isStrandIn p false 0, triangleStrand_isStrandIn p false 1,
    triangleStrand_isStrandIn p false 2, triangleStrand_isStrandIn _ false 0,
    triangleStrand_isStrandIn _ false 1, triangleStrand_isStrandIn _ false 2,
    triangleStrand_zero _ _ false 0, triangleStrand_one _ _ false 0,
    triangleStrand_zero _ _ false 1, triangleStrand_one _ _ false 1,
    triangleStrand_zero _ _ false 2, triangleStrand_one _ _ false 2,
    triangle_carrier_band p false, triangle_carrier_band _ false,
    triangleStrand_proj_injOn p false 0, triangleStrand_proj_injOn p false 1,
    triangleStrand_proj_injOn p false 2, triangleStrand_proj_injOn _ false 0,
    triangleStrand_proj_injOn _ false 1, triangleStrand_proj_injOn _ false 2,
    s, hs, u, hu, s', hs', u', hu', q₁, q₂, triangleStrand p false 1 v, r₃, q₁', q₂',
    triangleStrand (!p) false 1 v', r₃', c1, c2, c3, c1', c2', c3', ?_⟩
  cases p <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true]
    at eu eu' <;> constructor <;> intro h <;> linarith

/-- The crossings of the triangle: the crossing of the two diagonals at the height `1/2`, and the
crossings of the third strand with the first diagonal and with the second, at the heights `1/4`
and `3/4`, or `3/4` and `1/4` when the third strand is pushed. -/
theorem mem_crossings_triangleTangle (p c : Bool) {x : ℝ × ℝ} :
    x ∈ (triangleTangle p c).crossings ↔
      x = (2, 1 / 2) ∨ x = (1 + 2 * (if p then 3 / 4 else 1 / 4), if p then 3 / 4 else 1 / 4) ∨
        x = (3 - 2 * (if p then 1 / 4 else 3 / 4), if p then 1 / 4 else 3 / 4) := by
  rw [(triangleTangle_isGraphOf p c).mem_crossings]
  constructor
  · rintro ⟨i, j, hij, -, hi, hj⟩
    have key : ∀ i j : Fin 3, i < j → triangleX p i x.2 = x.1 → triangleX p j x.2 = x.1 →
        x = (2, 1 / 2) ∨
          x = (1 + 2 * (if p then 3 / 4 else 1 / 4), if p then 3 / 4 else 1 / 4) ∨
          x = (3 - 2 * (if p then 1 / 4 else 3 / 4), if p then 1 / 4 else 3 / 4) := by
      intro i j hlt hi hj
      fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | skip
      · have e := (triangleX_zero_eq_one_iff p).1 (hi.trans hj.symm)
        have hi' : triangleX p 0 x.2 = x.1 := hi
        rw [triangleX_zero, e] at hi'
        exact Or.inl (Prod.ext (by rw [← hi']; norm_num) e)
      · have e := (triangleX_zero_eq_two_iff p).1 (hi.trans hj.symm)
        have hi' : triangleX p 0 x.2 = x.1 := hi
        rw [triangleX_zero, e] at hi'
        exact Or.inr (Or.inl (Prod.ext hi'.symm e))
      · have e := (triangleX_one_eq_two_iff p).1 (hi.trans hj.symm)
        have hi' : triangleX p 1 x.2 = x.1 := hi
        rw [triangleX_one, e] at hi'
        exact Or.inr (Or.inr (Prod.ext hi'.symm e))
    rcases lt_trichotomy i j with h | h | h
    · exact key i j h hi hj
    · exact absurd h hij
    · exact key j i h hj hi
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, ⟨by norm_num, by norm_num⟩, by rw [triangleX_zero]; norm_num,
        by rw [triangleX_one]; norm_num⟩
    · refine ⟨0, 2, by decide, by cases p <;> exact ⟨by norm_num, by norm_num⟩,
        triangleX_zero p _, ?_⟩
      rw [← (triangleX_zero_eq_two_iff p).2 rfl]
      exact triangleX_zero p _
    · refine ⟨1, 2, by decide, by cases p <;> exact ⟨by norm_num, by norm_num⟩,
        triangleX_one p _, ?_⟩
      rw [← (triangleX_one_eq_two_iff p).2 rfl]
      exact triangleX_one p _

/-! ### The strand in front stays in front -/

/-- The arc `i` of the tangle `T` passes over the arc `j`: some point of the arc `i` lies in front
of a point of the arc `j`. -/
def PassesOver (T : TangleB a c) (i j : Fin a) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, InFront (T.arc i t) (T.arc j t')

/-- Passing over another arc is an open condition in a smooth family of tangles, at a member in
generic position. -/
theorem IsSmoothFamily.eventually_passesOver {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {s₀ : ℝ} (hg : (F s₀).HasGenericProjection) {i j : Fin a}
    (h : (F s₀).PassesOver i j) : ∀ᶠ s in 𝓝 s₀, (F s).PassesOver i j := by
  obtain ⟨t, ht, t', ht', hp, hy⟩ := h
  have hne : familyCurve F (Sum.inl i) s₀ t ≠ familyCurve F (Sum.inl j) s₀ t' := fun e => by
    have e' : (F s₀).arc i t = (F s₀).arc j t' := e
    rw [e'] at hy
    exact lt_irrefl _ hy
  obtain ⟨α, β, hα, hβ, h₁⟩ := hF.exists_tendsto_crossing hg (k := Sum.inl i) (k' := Sum.inl j)
    ht ht' hne hp
  have hc : ∀ l : Fin a, Continuous fun q : ℝ × ℝ => ((F q.1).arc l q.2).2.1 := fun l =>
    (continuous_fst.comp continuous_snd).comp (hF.contDiff_familyCurve (Sum.inl l)).continuous
  have hyα : Tendsto (fun s => ((F s).arc i (α s)).2.1) (𝓝 s₀) (𝓝 ((F s₀).arc i t).2.1) :=
    ((hc i).tendsto (s₀, t)).comp (tendsto_id.prodMk_nhds hα)
  have hyβ : Tendsto (fun s => ((F s).arc j (β s)).2.1) (𝓝 s₀) (𝓝 ((F s₀).arc j t').2.1) :=
    ((hc j).tendsto (s₀, t')).comp (tendsto_id.prodMk_nhds hβ)
  filter_upwards [h₁, hyα.eventually_lt hyβ hy] with s hs₁ hs₂
  exact ⟨α s, hs₁.1, β s, hs₁.2.1, hs₁.2.2, hs₂⟩

/-- Passing over another arc is a closed condition in a smooth family of tangles: the parameter
domains are compact, and two different arcs have no common point. -/
theorem IsSmoothFamily.isClosed_passesOver {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {i j : Fin a} (hij : i ≠ j) : IsClosed {s | (F s).PassesOver i j} := by
  have hc : ∀ l : Fin a, Continuous fun q : ℝ × ℝ => (F q.1).arc l q.2 := fun l =>
    (hF.contDiff_familyCurve (Sum.inl l)).continuous
  have hcp : ∀ l : Fin a, Continuous fun q : ℝ × ℝ => proj ((F q.1).arc l q.2) := fun l =>
    (hF.contDiff_projCurve (Sum.inl l)).continuous
  have hcy : ∀ l : Fin a, Continuous fun q : ℝ × ℝ => ((F q.1).arc l q.2).2.1 := fun l =>
    (continuous_fst.comp continuous_snd).comp (hc l)
  have hC : IsClosed {p : ℝ × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 |
      proj ((F p.1).arc i p.2.1) = proj ((F p.1).arc j p.2.2) ∧
      ((F p.1).arc i p.2.1).2.1 ≤ ((F p.1).arc j p.2.2).2.1} := by
    have h₂ : IsClosed {p : ℝ × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 |
        ((F p.1).arc i p.2.1).2.1 ≤ ((F p.1).arc j p.2.2).2.1} :=
      isClosed_le ((hcy i).comp (continuous_fst.prodMk (by fun_prop)))
        ((hcy j).comp (continuous_fst.prodMk (by fun_prop)))
    refine (isClosed_eq ?_ ?_).inter h₂
    · exact (hcp i).comp (continuous_fst.prodMk (by fun_prop))
    · exact (hcp j).comp (continuous_fst.prodMk (by fun_prop))
  have himg : {s | (F s).PassesOver i j} = Prod.fst ''
      {p : ℝ × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 |
        proj ((F p.1).arc i p.2.1) = proj ((F p.1).arc j p.2.2) ∧
        ((F p.1).arc i p.2.1).2.1 ≤ ((F p.1).arc j p.2.2).2.1} := by
    ext s
    constructor
    · rintro ⟨t, ht, t', ht', hp, hy⟩
      exact ⟨(s, ⟨t, ht⟩, ⟨t', ht'⟩), ⟨hp, hy.le⟩, rfl⟩
    · rintro ⟨⟨s', t, t'⟩, ⟨hp, hle⟩, rfl⟩
      refine ⟨t, t.2, t', t'.2, hp, lt_of_le_of_ne hle fun e => ?_⟩
      have h₁ := congrArg Prod.fst hp
      have h₂ := congrArg Prod.snd hp
      have e₁ : ((F s').arc i t).1 = ((F s').arc j t').1 := h₁
      have e₂ : ((F s').arc i t).2.2 = ((F s').arc j t').2.2 := h₂
      have e' : (F s').arc i t = (F s').arc j t' := Prod.ext e₁ (Prod.ext e e₂)
      exact hij ((F s').arc_injective i j t t.2 t' t'.2 e').1
  rw [himg]
  exact isClosedMap_fst_of_compactSpace _ hC

/-- **The strand in front stays in front.**  In all members of a smooth family of tangles in
generic position, the same one of two given arcs passes over the other. -/
theorem IsSmoothFamily.passesOver_iff {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hgen : ∀ s, (F s).HasGenericProjection) {i j : Fin a} (hij : i ≠ j) (s u : ℝ) :
    (F s).PassesOver i j ↔ (F u).PassesOver i j := by
  have hclopen : IsClopen {s | (F s).PassesOver i j} :=
    ⟨hF.isClosed_passesOver hij, isOpen_iff_mem_nhds.2 fun s hs =>
      hF.eventually_passesOver (hgen s) hs⟩
  rcases isClopen_iff.1 hclopen with h | h
  · have h' : ∀ v, ¬ (F v).PassesOver i j := fun v hv => (Set.ext_iff.1 h v).1 hv
    exact iff_of_false (h' s) (h' u)
  · have h' : ∀ v, (F v).PassesOver i j := fun v => (Set.ext_iff.1 h v).2 (mem_univ v)
    exact iff_of_true (h' s) (h' u)

/-- In a tangle whose arcs are the two strands of an elementary crossing, the first strand passes
over the second exactly for the crossing `X₊`. -/
theorem passesOver_of_image_eq_crossing (pos : Bool) {G : TangleB 2 0} {σ : Equiv.Perm (Fin 2)}
    (hσ : ∀ i, G.arc (σ i) '' Icc (0 : ℝ) 1 = (crossing pos true true).arc i '' Icc (0 : ℝ) 1) :
    G.PassesOver (σ 0) (σ 1) ↔ pos = true := by
  have hg := crossing_isGraphOf pos
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨t, ht, t', ht', hp, hy⟩
    have h0 : G.arc (σ 0) t ∈ (crossing pos true true).arc 0 '' Icc (0 : ℝ) 1 := by
      rw [← hσ 0]
      exact ⟨t, ht, rfl⟩
    have h1 : G.arc (σ 1) t' ∈ (crossing pos true true).arc 1 '' Icc (0 : ℝ) 1 := by
      rw [← hσ 1]
      exact ⟨t', ht', rfl⟩
    obtain ⟨z, -, e⟩ := h0
    obtain ⟨z', -, e'⟩ := h1
    rw [← e, ← e'] at hp hy
    have hp' := hp
    rw [hg 0 z, hg 1 z'] at hp'
    have ez : z = z' := congrArg Prod.snd hp'
    have ex : crossingX 0 z = crossingX 1 z' := congrArg Prod.fst hp'
    rw [← ez] at ex
    have hz : z = 1 / 2 := (crossingX_eq_iff (by decide)).1 ex
    rw [← ez, hz, crossing_arc_zero_half, crossing_arc_one_half] at hy
    by_contra hpos
    rw [Bool.not_eq_true] at hpos
    rw [hpos] at hy
    norm_num [crossSign] at hy
  · rintro rfl
    have h0 : (crossing true true true).arc 0 (1 / 2) ∈ G.arc (σ 0) '' Icc (0 : ℝ) 1 := by
      rw [hσ 0]
      exact ⟨1 / 2, hm, rfl⟩
    have h1 : (crossing true true true).arc 1 (1 / 2) ∈ G.arc (σ 1) '' Icc (0 : ℝ) 1 := by
      rw [hσ 1]
      exact ⟨1 / 2, hm, rfl⟩
    obtain ⟨t, ht, e⟩ := h0
    obtain ⟨t', ht', e'⟩ := h1
    refine ⟨t, ht, t', ht', ?_⟩
    rw [e, e', crossing_arc_zero_half, crossing_arc_one_half]
    exact ⟨rfl, by norm_num [crossSign]⟩

/-- **An isotopy of diagrams keeps the over-strand over.**  The elementary crossings `X₊` and
`X₋` have the same projection, but their plane diagrams are not isotopic: along an isotopy of
diagrams the strand that passes over the other one would remain the same. -/
theorem not_diagramIsotopic_crossing :
    ¬ (crossing true true true).DiagramIsotopic (crossing false true true) := by
  rintro ⟨hw, hh, F, hF, hE, hgen, hw0, hh0, hc0, hc1⟩
  have hw1 : (F 1).width = (crossing false true true).width := by rw [hF.1 1, hw0, hw]
  have hh1 : (F 1).height = (crossing false true true).height := by rw [hF.2.1 1, hh0, hh]
  have hends : ∀ (i : Fin 2) (t : ℝ), t ≤ 1 / 3 ∨ 2 / 3 ≤ t →
      (crossing true true true).arc i t = (crossing false true true).arc i t := by
    intro i t ht
    have hq : Curve.smoothStep t * (1 - Curve.smoothStep t) = 0 := by
      rcases ht with ht | ht
      · rw [Curve.smoothStep_of_le ht, zero_mul]
      · rw [Curve.smoothStep_of_ge ht, sub_self, mul_zero]
    rw [crossing_isGraphOf true i t, crossing_isGraphOf false i t]
    simp only [crossingY, hq, mul_zero, neg_zero, ite_self]
  obtain ⟨σ, hσ⟩ := exists_perm_arc_image_eq_of_hasFixedEnds hE hw0 hh0 hc0 hw1 hh1 hc1
    (fun i => hends i 0 (Or.inl (by norm_num))) (fun i => hends i 1 (Or.inr (by norm_num)))
  have h₀ := passesOver_of_image_eq_crossing true fun i => (hσ i).1
  have h₁ := passesOver_of_image_eq_crossing false fun i => (hσ i).2
  have hne : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
  have hiff := hF.passesOver_iff hgen hne 0 1
  rw [h₀, h₁] at hiff
  simp at hiff

end TangleB
