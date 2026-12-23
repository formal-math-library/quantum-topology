/-
A crosscut running beside an arc of the lower half, on its free side.
-/
import Canon.Lemmas.Jordan.CellFilling
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.LowerHalf

/-!
# Lenses in the lower half

In the lower half of a disc with holes on the axis let an arc `π` run from the mark `1` to a point
of the axis.  Connected sets off it which reach the top to the right of that point lie above it.
So a second arc with the same ends runs below `π`, with a region between the two which misses
those sets; below `π` but above a further arc to a point further left if there is one.

## Main results

* `exists_isLens`: a second arc along a Jordan curve through an arc, and the region between.
* `exists_isLens_below`: the second arc below `π`.
* `exists_isLens_between`: the second arc between `π` and a lower arc.
-/

open Set Function Jordan Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The arc `γ` and the arc `P` have the same ends and bound the open connected set `V`. -/
structure IsLens (γ : ℝ → ℂ) (P V : Set ℂ) : Prop where
  /-- The parametrisation is continuous. -/
  continuousOn : ContinuousOn γ (Icc 0 1)
  /-- The arc is simple. -/
  injOn : InjOn γ (Icc 0 1)
  /-- The region is open. -/
  isOpen : IsOpen V
  /-- It is connected. -/
  isConnected : IsConnected V
  /-- It misses the two arcs. -/
  disjoint : Disjoint V (γ '' Icc 0 1 ∪ P)
  /-- Its closure adds only points of the two arcs. -/
  closure_subset : closure V ⊆ V ∪ γ '' Icc 0 1 ∪ P

variable {C A P : Set ℂ} {p q : ℂ}

/-- **A lens along an arc of a Jordan curve.** -/
theorem exists_isLens (hC : IsJordanCurve C) (hP : IsArc P p q) (hA : IsArc A p q)
    (hun : A ∪ P = C) (hint : A ∩ P = {p, q}) :
    ∃ γ V, IsLens γ P V ∧ V ⊆ inside C ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ inside C := by
  obtain ⟨L, hL, hLs⟩ := hC.exists_crosscut (hun ▸ Or.inl hA.left_mem)
    (hun ▸ Or.inl hA.right_mem) hA.ne
  have hcut : IsCut C A P L p q := ⟨hC, hA, hP, hun, hint, hL, hLs⟩
  obtain ⟨γ, hγ, hγi, hγL, hγ0, hγ1⟩ := id hL
  have hJ := hcut.isJordanCurve_right
  refine ⟨γ, inside (P ∪ L), ⟨hγ, hγi, hJ.isOpen_inside, hJ.isConnected_inside, ?_, ?_⟩,
    hcut.inside_right_subset, hγ0, hγ1, fun t ht => ?_⟩
  · rw [hγL, union_comm L P]
    exact Set.disjoint_left.2 fun z hz hz' => hz.1 hz'
  · rw [hJ.closure_inside, hγL, union_assoc, union_comm L P]
  · have hmem : γ t ∈ L := hγL ▸ mem_image_of_mem γ (Ioo_subset_Icc_self ht)
    refine (hLs hmem).resolve_right ?_
    rintro (h | h)
    · exact ht.1.ne' (hγi (Ioo_subset_Icc_self ht) (left_mem_Icc.2 zero_le_one) (h.trans hγ0.symm))
    · exact ht.2.ne (hγi (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) (h.trans hγ1.symm))

/-- A connected set inside a Jordan curve and off a crosscut lies on the side of an arc which it
reaches between the ends. -/
theorem subset_inside_of_reaches {J J₁ J₂ L B : Set ℂ} (h : IsCut J J₁ J₂ L p q)
    (hB : IsPreconnected B) (hBJ : B ⊆ inside J) (hBL : Disjoint B L) {z : ℂ}
    (hz : z ∈ closure B) (hz₁ : z ∈ J₁) (hzp : z ∉ ({p, q} : Set ℂ)) :
    B ⊆ inside (J₁ ∪ L) := by
  have hd : B ⊆ inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) := fun w hw => by
    have hw' := hBJ hw
    rw [h.inside_eq] at hw'
    exact hw'.resolve_right fun hwL => Set.disjoint_left.1 hBL hw hwL.1
  refine (hB.subset_or_subset h.isJordanCurve_left.isOpen_inside
    h.isJordanCurve_right.isOpen_inside h.disjoint_inside hd).resolve_right fun hB₂ => ?_
  have hz₂ := closure_mono hB₂ hz
  rw [h.isJordanCurve_right.closure_inside] at hz₂
  have hzJ : z ∈ J := h.left_subset hz₁
  rcases hz₂ with hz₂ | hz₂ | hz₂
  · exact (h.inside_right_subset hz₂).1 hzJ
  · exact hzp (h.inter_eq ▸ ⟨hz₁, hz₂⟩)
  · rcases h.subset hz₂ with hi | hi
    exacts [hi.1 hzJ, hzp hi]

variable {k : ℕ} {c r : Fin k → ℝ} (hin : ∀ i, 0 < r i ∧ |c i| + r i < 1)
  (hdisj : ∀ i j, i ≠ j → r i + r j ≤ |c i - c j|)
include hin hdisj

/-- A crosscut of the lower half between two points of the top cuts off the top between them. -/
theorem exists_isCut_top {π : ℝ → ℂ} (hπ : ContinuousOn π (Icc 0 1)) (hπi : InjOn π (Icc 0 1))
    {a b : ℝ} (hab : a < b) (ha : -1 ≤ a) (hb : b ≤ 1)
    (hπ0 : π 0 = ⟨b, holesTop c r b⟩) (hπ1 : π 1 = ⟨a, holesTop c r a⟩)
    (hπU : ∀ t ∈ Ioo (0 : ℝ) 1, π t ∈ holedLowerHalf c r) :
    ∃ J Jtop Jlow, IsCut J Jtop Jlow (π '' Icc 0 1) (π 0) (π 1) ∧
      inside J = holedLowerHalf c r ∧ IsJordanCurve J ∧
      Jtop = (fun x : ℝ => (⟨x, holesTop c r x⟩ : ℂ)) '' Icc a b ∧
      ∀ x : ℝ, |x| ≤ 1 → x ∉ Icc a b → (⟨x, holesTop c r x⟩ : ℂ) ∈ Jlow := by
  obtain ⟨J, hJ, hins, -, htop⟩ := exists_isJordanCurve_lowerHalf hin hdisj
  set g : ℝ → ℂ := fun x => ⟨x, holesTop c r x⟩
  have hg : Continuous g :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk (continuous_holesTop c r))).congr fun x => by
        apply Complex.ext <;> simp [g]
  have hgi : Injective g := fun x y e => congrArg Complex.re e
  have hgJ : g '' Icc a b ⊆ J := by
    rintro _ ⟨x, hx, rfl⟩
    exact htop x (abs_le.2 ⟨ha.trans hx.1, hx.2.trans hb⟩)
  have harc : IsArc (g '' Icc a b) (π 0) (π 1) := by
    rw [hπ0, hπ1]
    exact (IsArc.of_Icc hab hg.continuousOn hgi.injOn).symm
  obtain ⟨A', hA', hun, hint⟩ := hJ.exists_arc_compl harc hgJ
  refine ⟨J, g '' Icc a b, A', ⟨hJ, harc, hA', hun, hint,
    ⟨π, hπ, hπi, rfl, rfl, rfl⟩, ?_⟩, hins, hJ, rfl, fun x hx hout => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inr (Or.inl rfl)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inr (Or.inr rfl)
    exact Or.inl (hins.symm ▸ hπU t ⟨h0, h1⟩)
  · refine (hun.symm.subset (htop x hx)).resolve_left ?_
    rintro ⟨y, hy, e⟩
    exact hout (hgi e ▸ hy)

/-- **The lens below an arc.** -/
theorem exists_isLens_below {π : ℝ → ℂ} (hπ : ContinuousOn π (Icc 0 1))
    (hπi : InjOn π (Icc 0 1)) {a : ℝ} (ha : -1 ≤ a) (ha1 : a < 1)
    (hπ0 : π 0 = ⟨1, holesTop c r 1⟩) (hπ1 : π 1 = ⟨a, holesTop c r a⟩)
    (hπU : ∀ t ∈ Ioo (0 : ℝ) 1, π t ∈ holedLowerHalf c r) :
    ∃ γ V, IsLens γ (π '' Icc 0 1) V ∧ γ 0 = π 0 ∧ γ 1 = π 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ holedLowerHalf c r \ π '' Icc 0 1) ∧
      V ⊆ holedLowerHalf c r ∧
      ∀ B : Set ℂ, IsPreconnected B → B ⊆ holedLowerHalf c r → Disjoint B (π '' Icc 0 1) →
        (∃ x ∈ Ioo a 1, (⟨x, holesTop c r x⟩ : ℂ) ∈ closure B) →
          Disjoint B (V ∪ γ '' Ioo 0 1) := by
  obtain ⟨J, J₁, J₂, hcut, hins, -, hJ₁, -⟩ :=
    exists_isCut_top hin hdisj hπ hπi ha1 ha le_rfl hπ0 hπ1 hπU
  have hint : J₂ ∩ π '' Icc 0 1 = {π 0, π 1} := by
    refine Subset.antisymm (fun z ⟨hz, hzπ⟩ => (hcut.subset hzπ).resolve_left fun hi =>
      hi.1 (hcut.right_subset hz)) ?_
    rintro z (rfl | rfl)
    exacts [⟨hcut.right.left_mem, hcut.arc.left_mem⟩, ⟨hcut.right.right_mem, hcut.arc.right_mem⟩]
  obtain ⟨γ, V, hlens, hV, h0, h1, hγ⟩ :=
    exists_isLens hcut.isJordanCurve_right hcut.arc hcut.right rfl hint
  refine ⟨γ, V, hlens, h0, h1,
    fun t ht => ⟨hins ▸ hcut.inside_right_subset (hγ t ht), fun h => (hγ t ht).1 (Or.inr h)⟩,
    hins ▸ hV.trans hcut.inside_right_subset, fun B hB hBU hBπ ⟨x, hx, hxB⟩ => ?_⟩
  have hB₁ := subset_inside_of_reaches hcut hB (hins ▸ hBU) hBπ hxB
    (hJ₁ ▸ ⟨x, Ioo_subset_Icc_self hx, rfl⟩) ?_
  · refine Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 hcut.disjoint_inside (hB₁ hz) ?_
    rcases hz' with hz' | ⟨t, ht, rfl⟩
    exacts [hV hz', hγ t ht]
  · rw [hπ0, hπ1]
    rintro (h | h)
    exacts [hx.2.ne (congrArg Complex.re h), hx.1.ne' (congrArg Complex.re h)]

/-- **The lens between two arcs.** -/
theorem exists_isLens_between {π α : ℝ → ℂ} (hπ : ContinuousOn π (Icc 0 1))
    (hπi : InjOn π (Icc 0 1)) (hα : ContinuousOn α (Icc 0 1)) (hαi : InjOn α (Icc 0 1)) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b < 1) (hπ0 : π 0 = ⟨1, holesTop c r 1⟩)
    (hπ1 : π 1 = ⟨b, holesTop c r b⟩) (hα0 : α 0 = π 0) (hα1 : α 1 = ⟨a, holesTop c r a⟩)
    (hπU : ∀ t ∈ Ioo (0 : ℝ) 1, π t ∈ holedLowerHalf c r)
    (hαU : ∀ t ∈ Ioo (0 : ℝ) 1, α t ∈ holedLowerHalf c r)
    (happ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α s ≠ π t) :
    ∃ γ V, IsLens γ (π '' Icc 0 1) V ∧ γ 0 = π 0 ∧ γ 1 = π 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ holedLowerHalf c r \ (π '' Icc 0 1 ∪ α '' Icc 0 1)) ∧
      V ⊆ holedLowerHalf c r \ α '' Icc 0 1 ∧
      ∀ B : Set ℂ, IsPreconnected B → B ⊆ holedLowerHalf c r → Disjoint B (π '' Icc 0 1) →
        (∃ x ∈ Ioo b 1, (⟨x, holesTop c r x⟩ : ℂ) ∈ closure B) →
          Disjoint B (V ∪ γ '' Ioo 0 1) := by
  obtain ⟨J, J₁, J₂, hcut, hins, hJ, hJ₁, hJ₂⟩ :=
    exists_isCut_top hin hdisj hπ hπi hb (ha.trans hab.le) le_rfl hπ0 hπ1 hπU
  have ha1 : |a| ≤ 1 := abs_le.2 ⟨ha, by linarith⟩
  have haJ₂ : α 1 ∈ J₂ := hα1 ▸ hJ₂ a ha1 fun h => hab.not_ge h.1
  have hne1 : α 1 ∉ ({π 0, π 1} : Set ℂ) := by
    rw [hα1, hπ0, hπ1]
    rintro (h | h)
    exacts [(by linarith : a ≠ 1) (congrArg Complex.re h), hab.ne (congrArg Complex.re h)]
  set P := π '' Icc 0 1
  have hαP : ∀ t ∈ Ioo (0 : ℝ) 1, α t ∉ P := fun t ht ⟨s, hs, e⟩ => happ t ht s hs e.symm
  have h1cl : α 1 ∈ closure (α '' Ioo 0 1) :=
    ((hα 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).mem_closure
      (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one) (mapsTo_image α _)
  -- the further arc is a crosscut of the lower part
  have hαin : α '' Ioo 0 1 ⊆ inside (J₂ ∪ P) := by
    refine subset_inside_of_reaches hcut.symm
      (isPreconnected_Ioo.image α (hα.mono Ioo_subset_Icc_self)) ?_ ?_ h1cl haJ₂ hne1
    · rintro _ ⟨t, ht, rfl⟩
      exact hins ▸ hαU t ht
    · exact Set.disjoint_left.2 (forall_mem_image.2 hαP)
  obtain ⟨A₁, A₂, hA₁, hA₂, hA, hA₁₂⟩ := hcut.right.exists_split haJ₂
    (fun h => hne1 (Or.inl h)) fun h => hne1 (Or.inr h)
  -- `A₁` runs from `π 0` to `α 1`, `A₂` on to `π 1`
  have hJ₂P : J₂ ∩ P = {π 0, π 1} := by
    refine Subset.antisymm (fun z ⟨hz, hzπ⟩ => (hcut.subset hzπ).resolve_left fun hi =>
      hi.1 (hcut.right_subset hz)) ?_
    rintro z (rfl | rfl)
    exacts [⟨hcut.right.left_mem, hcut.arc.left_mem⟩, ⟨hcut.right.right_mem, hcut.arc.right_mem⟩]
  have hπ0A₂ : π 0 ∉ A₂ := fun h => by
    have h' : π 0 ∈ A₁ ∩ A₂ := ⟨hA₁.left_mem, h⟩
    rw [hA₁₂, mem_singleton_iff] at h'
    exact hne1 (Or.inl h'.symm)
  have hπ1A₁ : π 1 ∉ A₁ := fun h => by
    have h' : π 1 ∈ A₁ ∩ A₂ := ⟨h, hA₂.right_mem⟩
    rw [hA₁₂, mem_singleton_iff] at h'
    exact hne1 (Or.inr h'.symm)
  have hPA₂ : P ∩ A₂ = {π 1} := by
    refine Subset.antisymm (fun z ⟨hzP, hz⟩ => ?_) fun z hz => by
      obtain rfl : z = π 1 := hz
      exact ⟨hcut.arc.right_mem, hA₂.right_mem⟩
    have h' : z ∈ J₂ ∩ P := ⟨hA ▸ Or.inr hz, hzP⟩
    rw [hJ₂P] at h'
    exact h'.resolve_left fun e => hπ0A₂ (e ▸ hz)
  have hQ : IsArc (P ∪ A₂) (π 0) (α 1) := hcut.arc.union hA₂.symm hPA₂
  have hdisjQ : (P ∪ A₂) ∩ A₁ = {π 0, α 1} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz | hz, hz₁⟩
      · have h' : z ∈ J₂ ∩ P := ⟨hA ▸ Or.inl hz₁, hz⟩
        rw [hJ₂P] at h'
        rcases h' with h' | h'
        · exact Or.inl h'
        · exact absurd hz₁ (h' ▸ hπ1A₁)
      · have h' : z ∈ A₁ ∩ A₂ := ⟨hz₁, hz⟩
        rw [hA₁₂] at h'
        exact Or.inr h'
    · rintro z (rfl | rfl)
      exacts [⟨Or.inl hcut.arc.left_mem, hA₁.left_mem⟩, ⟨Or.inr hA₂.left_mem, hA₁.right_mem⟩]
  have hQun : P ∪ A₂ ∪ A₁ = J₂ ∪ P := by rw [← hA]; ac_rfl
  have hαarc : IsArc (α '' Icc 0 1) (π 0) (α 1) := ⟨α, hα, hαi, rfl, hα0, rfl⟩
  have hcut' : IsCut (J₂ ∪ P) (P ∪ A₂) A₁ (α '' Icc 0 1) (π 0) (α 1) := by
    refine ⟨hcut.isJordanCurve_right, hQ, hA₁, hQun, hdisjQ, hαarc, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0'
    · exact Or.inr (Or.inl hα0)
    rcases ht.2.eq_or_lt with rfl | h1'
    · exact Or.inr (Or.inr rfl)
    exact Or.inl (hαin (mem_image_of_mem α ⟨h0', h1'⟩))
  have hαA₂ : α '' Icc 0 1 ∩ A₂ = {α 1} := by
    refine Subset.antisymm (fun z ⟨hz, hz₂⟩ => ?_) fun z hz => by
      obtain rfl : z = α 1 := hz
      exact ⟨hαarc.right_mem, hA₂.left_mem⟩
    rcases hcut'.subset hz with hi | hi | hi
    · exact absurd (Or.inl (hA ▸ Or.inr hz₂)) hi.1
    · exact absurd hz₂ (hi ▸ hπ0A₂)
    · exact hi
  have hS : IsArc (α '' Icc 0 1 ∪ A₂) (π 0) (π 1) := hαarc.union hA₂ hαA₂
  have hSP : (α '' Icc 0 1 ∪ A₂) ∩ P = {π 0, π 1} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨t, ht, rfl⟩ | hz, hzP⟩
      · rcases ht.1.eq_or_lt with rfl | h0'
        · exact Or.inl hα0
        rcases ht.2.eq_or_lt with rfl | h1'
        · have h' : α 1 ∈ J₂ ∩ P := ⟨haJ₂, hzP⟩
          rwa [hJ₂P] at h'
        · exact absurd hzP (hαP t ⟨h0', h1'⟩)
      · exact Or.inr (hPA₂.subset ⟨hzP, hz⟩)
    · rintro z (rfl | rfl)
      exacts [⟨Or.inl hαarc.left_mem, hcut.arc.left_mem⟩,
        ⟨Or.inr hA₂.right_mem, hcut.arc.right_mem⟩]
  have hC : IsJordanCurve (α '' Icc 0 1 ∪ A₂ ∪ P) := by
    have h := hcut'.isJordanCurve_left
    rwa [show P ∪ A₂ ∪ α '' Icc 0 1 = α '' Icc 0 1 ∪ A₂ ∪ P by ac_rfl] at h
  have hCin : inside (α '' Icc 0 1 ∪ A₂ ∪ P) ⊆ inside (J₂ ∪ P) := by
    rw [show α '' Icc 0 1 ∪ A₂ ∪ P = P ∪ A₂ ∪ α '' Icc 0 1 by ac_rfl]
    exact hcut'.inside_left_subset
  obtain ⟨γ, V, hlens, hV, h0, h1, hγ⟩ := exists_isLens hC hcut.arc hS rfl hSP
  have hsub : inside (α '' Icc 0 1 ∪ A₂ ∪ P) ⊆ holedLowerHalf c r \ (P ∪ α '' Icc 0 1) :=
    fun z hz => ⟨hins ▸ hcut.inside_right_subset (hCin hz),
      fun h => h.elim (fun h => hz.1 (Or.inr h)) fun h => hz.1 (Or.inl (Or.inl h))⟩
  refine ⟨γ, V, hlens, h0, h1, fun t ht => hsub (hγ t ht),
    fun z hz => ⟨(hsub (hV hz)).1, fun h => (hsub (hV hz)).2 (Or.inr h)⟩,
    fun B hB hBU hBπ ⟨x, hx, hxB⟩ => ?_⟩
  have hB₁ := subset_inside_of_reaches hcut hB (hins ▸ hBU) hBπ hxB
    (hJ₁ ▸ ⟨x, Ioo_subset_Icc_self hx, rfl⟩) ?_
  · refine Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 hcut.disjoint_inside (hB₁ hz) ?_
    rcases hz' with hz' | ⟨t, ht, rfl⟩
    exacts [hCin (hV hz'), hCin (hγ t ht)]
  · rw [hπ0, hπ1]
    rintro (h | h)
    exacts [hx.2.ne (congrArg Complex.re h), hx.1.ne' (congrArg Complex.re h)]

end ShortProofs.TuraevViroExtended
