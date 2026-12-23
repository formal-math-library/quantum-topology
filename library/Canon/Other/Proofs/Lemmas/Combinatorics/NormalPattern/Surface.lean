import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Potential

/-!
# Regions of the surface of an acyclic pattern

A labelling mod 2 of the filled curves of a pattern, constant on each of them, is a region of its
surface; its frontier is a chain of arcs. In an acyclic connected pattern a region is determined by
its frontier in the interior up to adding the whole surface, the arcs in the boundary form a
single circle, and the surface has two sides.

## Main results

* `Pattern.exists_region`: every cycle is the frontier of a region.
* `Pattern.eq_zero_or_one_of_frontier_eq_zero`: only constants have no frontier in the interior.
* `Pattern.exists_region_of_relCycle`: a chain in the interior that ends on the boundary is a
  frontier in the interior.
* `Pattern.exists_coorientation`: the surface of an acyclic pattern is two-sided.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] (K : TetraComplex V)

/-- A triangle on the boundary: it lies in a single tetrahedron. -/
def IsBoundaryTriangle (F : Finset V) : Prop := F ∈ K.triangles ∧ (K.tetsAt F).card = 1

/-- An edge on the boundary: a boundary triangle contains it. -/
def IsBoundaryEdge (e : Finset V) : Prop := ∃ F ∈ K.trianglesAt e, K.IsBoundaryTriangle F

variable {K}

/-- A triangle lies in some tetrahedron. -/
theorem tetsAt_nonempty {F : Finset V} (hF : F ∈ K.triangles) : (K.tetsAt F).Nonempty :=
  let ⟨s, hs, hFs, _⟩ := K.mem_triangles.1 hF
  ⟨s, Finset.mem_filter.2 ⟨hs, hFs⟩⟩

/-- The number of tetrahedra at a triangle is one or two, and two exactly in the interior. -/
theorem IsPseudoManifold.card_tetsAt_eq (hK : K.IsPseudoManifold) {F : Finset V}
    (hF : F ∈ K.triangles) (h : ¬ K.IsBoundaryTriangle F) : (K.tetsAt F).card = 2 := by
  have h₁ := hK.card_tetsAt_le F hF
  have h₂ := (tetsAt_nonempty hF).card_pos
  have h₃ : (K.tetsAt F).card ≠ 1 := fun e => h ⟨hF, e⟩
  omega

/-- A tetrahedron at an edge has two triangles there. -/
theorem sum_trianglesAt_in {s e : Finset V} (hs : s ∈ K.tetsAt e) (he : e.card = 2) :
    ({F ∈ K.trianglesAt e | F ⊆ s}).card = 2 := by
  obtain ⟨hs, hes⟩ := Finset.mem_filter.1 hs
  obtain ⟨F, G, hne, hF, hFs, hG, hGs⟩ := Pattern.exists_two_trianglesAt hs hes he
  rw [← Finset.card_pair hne]
  refine congrArg Finset.card (Finset.Subset.antisymm (fun H hH => ?_) ?_)
  · obtain ⟨hH, hHs⟩ := Finset.mem_filter.1 hH
    have t : ∀ {X}, X ∈ K.trianglesAt e → e ⊆ X ∧ X.card = 3 := fun hX =>
      ⟨(Finset.mem_filter.1 hX).2, card_of_mem_triangles (Finset.mem_filter.1 hX).1⟩
    simpa using Pattern.eq_or_eq_of_card (K.card_of_mem s hs) he hes ⟨(t hF).1, hFs, (t hF).2⟩
      ⟨(t hG).1, hGs, (t hG).2⟩ ⟨(t hH).1, hHs, (t hH).2⟩ hne
  · simp [Finset.insert_subset_iff, hF, hFs, hG, hGs]

/-- An edge lies in an even number of boundary triangles. -/
theorem IsPseudoManifold.even_boundary_trianglesAt (hK : K.IsPseudoManifold) {e : Finset V}
    (he : e.card = 2) [DecidablePred K.IsBoundaryTriangle] :
    (({F ∈ K.trianglesAt e | K.IsBoundaryTriangle F}.card : ℕ) : ZMod 2) = 0 := by
  have h₁ : ∑ F ∈ K.trianglesAt e, ((K.tetsAt F).card : ZMod 2) = 0 := by
    have sub : ∀ F ∈ K.trianglesAt e, K.tetsAt F = {s ∈ K.tetsAt e | F ⊆ s} := fun F hF => by
      ext s
      simp only [tetsAt, Finset.mem_filter]
      exact ⟨fun ⟨h, h'⟩ => ⟨⟨h, (Finset.mem_filter.1 hF).2.trans h'⟩, h'⟩,
        fun ⟨⟨h, _⟩, h'⟩ => ⟨h, h'⟩⟩
    rw [Finset.sum_congr rfl fun F hF => by rw [sub F hF, ← Finset.sum_boole], Finset.sum_comm]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.sum_boole, sum_trianglesAt_in hs he]
    rfl
  rw [← h₁, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun F hF => ?_
  split_ifs with hb
  · rw [hb.2, Nat.cast_one]
  · rw [hK.card_tetsAt_eq (Finset.mem_filter.1 hF).1 hb]
    rfl

namespace Pattern

variable (P : K.Pattern)

/-- Regions: labellings of the curves of all tetrahedra, constant along each curve. -/
def regions : Submodule (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) where
  carrier := {X | (∀ s x, (s ∉ K.tets ∨ x ∉ P.ptsIn s) → X s x = 0) ∧
    ∀ s F x, s ∈ K.tets → P.IsIncidence F x → F ⊆ s → X s (P.partner F x) = X s x}
  add_mem' := fun {a b} ha hb => ⟨fun s x h => by simp [ha.1 s x h, hb.1 s x h],
    fun s F x h₁ h₂ h₃ => by simp [ha.2 s F x h₁ h₂ h₃, hb.2 s F x h₁ h₂ h₃]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  smul_mem' := fun r a ha => ⟨fun s x h => by simp [ha.1 s x h],
    fun s F x h₁ h₂ h₃ => by simp [ha.2 s F x h₁ h₂ h₃]⟩

open Classical in
/-- The frontier of a labelling: the arcs at which it jumps, boundary arcs counted once. -/
noncomputable def frontier :
    (Finset V → Finset V × ℤ → ZMod 2) →ₗ[ZMod 2] (Finset V → Finset V × ℤ → ZMod 2) where
  toFun X F x := if P.IsIncidence F x then ∑ s ∈ K.tetsAt F, X s x else 0
  map_add' a b := by
    ext F x; by_cases h : P.IsIncidence F x <;> simp [h, Finset.sum_add_distrib]
  map_smul' r a := by
    ext F x; by_cases h : P.IsIncidence F x <;> simp [h, Finset.mul_sum]

open Classical in
/-- The whole surface as a region. -/
noncomputable def wholeRegion : Finset V → Finset V × ℤ → ZMod 2 :=
  fun s x => if s ∈ K.tets ∧ x ∈ P.ptsIn s then 1 else 0

variable {P}

/-- The frontier on incidences. -/
theorem frontier_apply {X : Finset V → Finset V × ℤ → ZMod 2} {F : Finset V} {x : Finset V × ℤ}
    (h : P.IsIncidence F x) : P.frontier X F x = ∑ s ∈ K.tetsAt F, X s x := by
  simp [frontier, h]

/-- The whole surface is a region. -/
theorem wholeRegion_mem : P.wholeRegion ∈ P.regions := by
  refine ⟨fun s x h => if_neg (by tauto), fun s F x hs hi hFs => ?_⟩
  have h₁ : x ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩
  have h₂ : P.partner F x ∈ P.ptsIn s :=
    Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFs⟩
  simp [wholeRegion, hs, h₁, h₂]

open Classical in
/-- The frontier of a region is the sum of the cycles round its curves. -/
theorem frontier_mem_boundaries {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions) :
    P.frontier X ∈ P.boundaries := by
  have hsum : P.frontier X = ∑ s ∈ K.tets, fun F x =>
      if P.IsIncidence F x ∧ F ⊆ s then X s x else 0 := by
    ext F x
    simp only [Finset.sum_apply]
    by_cases h : P.IsIncidence F x
    · simp [frontier_apply h, h, Finset.sum_filter, tetsAt]
    · simp [frontier, h]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs
    ⟨⟨⟨fun F x h => if_neg (by tauto), fun F x h => ?_⟩, ?_⟩, fun F x h => if_neg (by tauto)⟩)
  · by_cases hFs : F ⊆ s
    · simp [h, h.partner, hFs, hX.2 s F x hs h hFs]
    · simp [hFs]
  · refine LinearMap.mem_ker.2 (funext fun x => ?_)
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases hx : x ∈ P.ptsIn s
    · rw [Finset.sum_congr rfl fun F hF => if_congr (and_iff_right
          (isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hx).1 hF)) rfl rfl,
        ← Finset.sum_filter, Finset.sum_const, sum_trianglesAt_in
          (Finset.mem_filter.2 ⟨hs, (Finset.mem_filter.1 hx).2⟩)
          (P.card_fst (Finset.mem_filter.1 hx).1), two_nsmul]
      exact CharTwo.add_self_eq_zero _
    · exact Finset.sum_eq_zero fun F _ => if_neg fun h =>
        hx (Finset.mem_filter.2 ⟨h.1.2.1, h.1.2.2.trans h.2⟩)

/-- The frontier of a region is a cycle. -/
theorem frontier_mem_cycles {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions) :
    P.frontier X ∈ P.cycles := by
  have hle : P.boundaries ≤ P.cycles := iSup₂_le fun s _ c hc => hc.1
  exact hle (frontier_mem_boundaries hX)

open Classical in
/-- A cycle on one tetrahedron is the frontier of a region in it. -/
theorem exists_region_of_mem_cyclesIn {s : Finset V} (hs : s ∈ K.tets)
    {c : Finset V → Finset V × ℤ → ZMod 2} (hc : c ∈ P.cyclesIn s) :
    ∃ X ∈ P.regions, P.frontier X = c := by
  let val : Finset V × ℤ → ZMod 2 := fun x =>
    if h : ∃ G ∈ K.trianglesAt x.1, G ⊆ s then c h.choose x else 0
  have hval : ∀ F x, P.IsIncidence F x → F ⊆ s → c F x = val x := fun F x hi hFs => by
    have h : ∃ G ∈ K.trianglesAt x.1, G ⊆ s := ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hFs⟩
    simp only [val, dif_pos h]
    exact cyclesIn_const hs hc hi.2.1 (hi.2.2.trans hFs) (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFs
      h.choose_spec.1 h.choose_spec.2
  refine ⟨fun t x => if t = s ∧ x ∈ P.ptsIn s then val x else 0, ⟨fun t x h => if_neg ?_,
    fun t F x ht hi hFt => ?_⟩, ?_⟩
  · rintro ⟨rfl, h'⟩
    tauto
  · by_cases hts : t = s
    · subst hts
      have h₁ : x ∈ P.ptsIn t := Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFt⟩
      have h₂ : P.partner F x ∈ P.ptsIn t :=
        Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFt⟩
      simp [h₁, h₂, ← hval F x hi hFt, ← hval F _ hi.partner hFt, hc.1.1.2 F x hi]
    · simp [hts]
  · ext F x
    by_cases hi : P.IsIncidence F x
    · rw [frontier_apply hi]
      by_cases hFs : F ⊆ s
      · rw [Finset.sum_eq_single_of_mem s
          (show s ∈ K.tetsAt F from Finset.mem_filter.2 ⟨hs, hFs⟩)
          fun t _ hts => if_neg fun h : t = s ∧ _ => hts h.1]
        simp [hval F x hi hFs, ptsIn, hi.2.1, hi.2.2.trans hFs]
      · rw [hc.2 F x hFs]
        exact Finset.sum_eq_zero fun t ht => if_neg fun h : t = s ∧ _ =>
          hFs (h.1 ▸ (Finset.mem_filter.1 ht).2)
    · simp [frontier, hi, hc.1.1.1 F x hi]

/-- Every cycle of an acyclic pattern is the frontier of a region. -/
theorem exists_region (hP : P.IsAcyclic) {z : Finset V → Finset V × ℤ → ZMod 2}
    (hz : z ∈ P.cycles) : ∃ X ∈ P.regions, P.frontier X = z := by
  have hle : P.boundaries ≤ P.regions.map P.frontier :=
    iSup₂_le fun s hs c hc => Submodule.mem_map.2 (exists_region_of_mem_cyclesIn hs hc)
  exact Submodule.mem_map.1 (hle (hP hz))

/-- A region without frontier in the interior is nothing or everything. -/
theorem eq_zero_or_one_of_frontier_eq_zero (hK : K.IsPseudoManifold) (hc : P.IsConnected)
    {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions)
    (h : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F → P.frontier X F x = 0) :
    ∃ t : ZMod 2, ∀ s ∈ K.tets, ∀ x ∈ P.ptsIn s, X s x = t := by
  classical
  let f : Finset V × ℤ → ZMod 2 := fun x =>
    if hx : (K.tetsAt x.1).Nonempty then X hx.choose x else 0
  have hf : ∀ s ∈ K.tets, ∀ x ∈ P.ptsIn s, X s x = f x := by
    intro s hs x hx
    obtain ⟨hxp, hxs⟩ := Finset.mem_filter.1 hx
    have hne : (K.tetsAt x.1).Nonempty := ⟨s, Finset.mem_filter.2 ⟨hs, hxs⟩⟩
    simp only [f, dif_pos hne]
    refine hK.star_connected x.1 (P.mem_edges x hxp) (X · x) (fun F hF u hu w hw => ?_) s
      (Finset.mem_filter.2 ⟨hs, hxs⟩) _ hne.choose_spec
    have hi := isIncidence_of_mem_trianglesAt hxp hF
    rcases eq_or_ne u w with rfl | huw
    · rfl
    have hpair : ({u, w} : Finset (Finset V)) ⊆ K.tetsAt F := by
      simp [Finset.insert_subset_iff, hu, hw]
    have hnb : ¬ K.IsBoundaryTriangle F := fun hb => by
      have := Finset.card_le_card hpair
      rw [Finset.card_pair huw, hb.2] at this
      omega
    have h0 := h F x hi hnb
    rw [frontier_apply hi, ← Finset.eq_of_subset_of_card_le hpair
      (by rw [hK.card_tetsAt_eq hi.1 hnb, Finset.card_pair huw]), Finset.sum_pair huw] at h0
    exact CharTwo.add_eq_zero.1 h0
  obtain ⟨x₀, hx₀⟩ := hc.1
  refine ⟨f x₀, fun s hs x hx => ?_⟩
  rw [hf s hs x hx]
  refine hc.2 f (fun F y hi => ?_) x (Finset.mem_filter.1 hx).1 x₀ hx₀
  obtain ⟨u, hu⟩ := tetsAt_nonempty hi.1
  obtain ⟨hu, hFu⟩ := Finset.mem_filter.1 hu
  rw [← hf u hu _ (Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFu⟩),
    ← hf u hu y (Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFu⟩), hX.2 u F y hu hi hFu]

/-- The frontier of the whole surface is the boundary circle. -/
theorem frontier_wholeRegion (hK : K.IsPseudoManifold) {F : Finset V} {x : Finset V × ℤ}
    (hi : P.IsIncidence F x) [Decidable (K.IsBoundaryTriangle F)] :
    P.frontier P.wholeRegion F x = if K.IsBoundaryTriangle F then 1 else 0 := by
  rw [frontier_apply hi]
  have h1 : ∀ s ∈ K.tetsAt F, P.wholeRegion s x = 1 := fun s hs => if_pos
    ⟨(Finset.mem_filter.1 hs).1, Finset.mem_filter.2 ⟨hi.2.1,
      hi.2.2.trans (Finset.mem_filter.1 hs).2⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
  split_ifs with hb
  · rw [hb.2, Nat.cast_one]
  · rw [hK.card_tetsAt_eq hi.1 hb]
    rfl

/-- A chain in the interior whose ends lie on boundary edges is a frontier in the interior. -/
theorem exists_region_of_relCycle (hK : K.IsPseudoManifold) (hP : P.IsAcyclic) (hc : P.IsConnected)
    {z : Finset V → Finset V × ℤ → ZMod 2} (hz : z ∈ P.chains)
    (hend : ∀ x, ¬ K.IsBoundaryEdge x.1 → boundary (K := K) z x = 0) :
    ∃ X ∈ P.regions, ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier X F x = z F x := by
  classical
  let B : Submodule (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) :=
    { carrier := {c | c ∈ P.chains ∧ ∀ F x, ¬ K.IsBoundaryTriangle F → c F x = 0}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1,
        fun F x h => by simp [ha.2 F x h, hb.2 F x h]⟩
      zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
      smul_mem' := fun r a ha => ⟨Submodule.smul_mem _ r ha.1, fun F x h => by simp [ha.2 F x h]⟩ }
  have hmem : boundary (K := K) z ∈ B.map (boundary (K := K)) := by
    by_contra hno
    obtain ⟨ψ, hψz, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hno inferInstance
    have hkill : ∀ c ∈ B, ψ (boundary (K := K) c) = 0 := fun c hc =>
      (Submodule.mem_bot _).1 (hψ ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hc))
    let f : Finset V × ℤ → ZMod 2 := fun x => ψ (Pi.single x 1)
    have hdec : ∀ h : Finset V × ℤ → ZMod 2, (∀ x, x ∉ P.pts → h x = 0) →
        ψ h = ∑ x ∈ P.pts, h x * f x := fun h hh => by
      have : h = ∑ x ∈ P.pts, h x • (Pi.single x 1 : Finset V × ℤ → ZMod 2) := by
        ext y
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq]
        split_ifs with hy
        · rfl
        · exact hh y hy
      conv_lhs => rw [this]
      simp [map_sum, map_smul, f]
    have hconst : ∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F →
        f (P.partner F x) = f x := fun F x hi hb => by
      have := hkill _ ⟨(arcChain_spec hi).1, fun G y hG => if_neg fun hh : G = F ∧ _ =>
        hG (hh.1 ▸ hb)⟩
      rw [(arcChain_spec hi).2, map_add] at this
      exact (CharTwo.add_eq_zero.1 this).symm
    let w : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
      if P.IsIncidence F x ∧ K.IsBoundaryTriangle F then f x else 0
    have hw : w ∈ P.cycles := by
      refine ⟨⟨fun F x h => if_neg (by tauto), fun F x hi => ?_⟩,
        LinearMap.mem_ker.2 (funext fun x => ?_)⟩
      · by_cases hb : K.IsBoundaryTriangle F
        · simp [w, hi, hi.partner, hb, hconst F x hi hb]
        · simp [w, hb]
      · simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        by_cases hx : x ∈ P.pts
        · rw [Finset.sum_congr rfl fun F hF => if_congr (and_iff_right
            (isIncidence_of_mem_trianglesAt hx hF)) rfl rfl, ← Finset.sum_filter, Finset.sum_const,
            ← Nat.cast_smul_eq_nsmul (ZMod 2), hK.even_boundary_trianglesAt (P.card_fst hx),
            zero_smul]
        · exact Finset.sum_eq_zero fun F _ => if_neg fun h => hx h.1.2.1
    obtain ⟨X, hX, hXw⟩ := exists_region hP hw
    obtain ⟨t, ht⟩ := eq_zero_or_one_of_frontier_eq_zero hK hc hX fun F x _ hb => by
      rw [hXw]; simp [w, hb]
    refine hψz ?_
    rw [hdec _ fun x hx => boundary_eq_zero_of_notMem hz hx]
    have hfx : ∀ x ∈ P.pts, boundary (K := K) z x * f x = boundary (K := K) z x * t := by
      intro x hx
      by_cases hb : K.IsBoundaryEdge x.1
      · obtain ⟨F, hF, hFb⟩ := hb
        have hi := isIncidence_of_mem_trianglesAt hx hF
        obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hFb.2
        have hs' : s ∈ K.tetsAt F := by simp [hs]
        have := congrFun (congrFun hXw F) x
        rw [frontier_apply hi, hs, Finset.sum_singleton, ht s (Finset.mem_filter.1 hs').1 x
          (Finset.mem_filter.2 ⟨hx, hi.2.2.trans (Finset.mem_filter.1 hs').2⟩)] at this
        simp [this, w, hi, hFb]
      · simp [hend x hb]
    rw [Finset.sum_congr rfl hfx, ← Finset.sum_mul]
    refine mul_eq_zero_of_left ?_ _
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_sigma']
    refine Finset.sum_involution (fun q _ => (⟨P.partner q.2 q.1, q.2⟩ :
      (_ : Finset V × ℤ) × Finset V)) ?_ ?_ ?_ ?_
    · rintro ⟨x, F⟩ hq
      rw [Finset.mem_sigma] at hq
      simp only [hz.2 F x (isIncidence_of_mem_trianglesAt hq.1 hq.2)]
      exact CharTwo.add_self_eq_zero _
    · rintro ⟨x, F⟩ hq -
      rw [Finset.mem_sigma] at hq
      simp [(isIncidence_of_mem_trianglesAt hq.1 hq.2).partner_ne]
    · rintro ⟨x, F⟩ hq
      rw [Finset.mem_sigma] at hq ⊢
      have hi := (isIncidence_of_mem_trianglesAt hq.1 hq.2).partner
      exact ⟨hi.2.1, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩⟩
    · rintro ⟨x, F⟩ hq
      rw [Finset.mem_sigma] at hq
      simp [(isIncidence_of_mem_trianglesAt hq.1 hq.2).partner_partner]
  obtain ⟨β, hβ, hβz⟩ := Submodule.mem_map.1 hmem
  obtain ⟨X, hX, hXz⟩ := exists_region hP (z := z + β) ⟨add_mem hz hβ.1, by
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, hβz]
    exact funext fun x => CharTwo.add_self_eq_zero (R := ZMod 2) _⟩
  exact ⟨X, hX, fun F x _ hb => by rw [hXz, Pi.add_apply, Pi.add_apply, hβ.2 F x hb, add_zero]⟩

/-- The surface of an acyclic pattern is two-sided: one may say at each point whether the plus
side is upward along its edge, so that along every arc the rim passes it in opposite senses at the
two ends. -/
theorem exists_coorientation (hP : P.IsAcyclic) :
    ∃ t : Finset V × ℤ → ZMod 2, ∀ F x, P.IsIncidence F x →
      t x + descent F x.1 + (t (P.partner F x) + descent F (P.partner F x).1) = 1 := by
  classical
  let w : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    descent F x.1 + before F x (P.partner F x)
  let φ : Module.Dual (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) :=
    { toFun := fun c => ∑ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, c F x * w F x
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.mul_sum, mul_assoc] }
  have hw : ∀ F x, P.IsIncidence F x →
      w F x + w F (P.partner F x) = descent F x.1 + descent F (P.partner F x).1 + 1 := by
    intro F x hi
    have hb := before_add_before (card_of_mem_triangles hi.1) hi.2.2 (P.card_fst hi.2.1)
      hi.partner.2.2 (P.card_fst hi.partner.2.1) hi.partner_ne.symm
    have solve : ∀ a b c d : ZMod 2, c + d = 1 → a + c + (b + d) = a + b + 1 := by decide
    simp only [w, hi.partner_partner]
    exact solve _ _ _ _ hb
  have hkill : ∀ s ∈ K.tets, ∀ c ∈ P.cyclesIn s, φ c = 0 := by
    intro s hs c hc
    let pc := pointColour s (P.ptsIn s)
    have hzero : ∑ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, c F x * pc x = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← Finset.sum_mul]
      have := congrFun (LinearMap.mem_ker.1 hc.1.2) x
      simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [this, zero_mul]
    show ∑ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, c F x * w F x = 0
    suffices h : ∑ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, c F x * (w F x + pc x) = 0 by
      simpa only [mul_add, Finset.sum_add_distrib, hzero, add_zero] using h
    rw [Finset.sum_sigma']
    refine Finset.sum_involution (fun q _ => (⟨P.partner q.2 q.1, q.2⟩ :
      (_ : Finset V × ℤ) × Finset V)) ?_ ?_ ?_ ?_
    · rintro ⟨x, F⟩ hq
      rw [Finset.mem_sigma] at hq
      have hi := isIncidence_of_mem_trianglesAt hq.1 hq.2
      by_cases hFs : F ⊆ s
      · have h₁ := hw F x hi
        have h₂ := isClosedIn_ptsIn.side_partner hs hi hFs
          (Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩)
        have solve : ∀ k u v a b p q : ZMod 2, u + v = a + b + 1 → q + b = p + a + 1 →
            k * (u + p) + k * (v + q) = 0 := by decide
        simp only [hc.1.1.2 F x hi]
        exact solve _ _ _ _ _ _ _ h₁ h₂
      · simp [hc.2 F _ hFs]
    · rintro ⟨x, F⟩ hq -
      rw [Finset.mem_sigma] at hq
      simp [(isIncidence_of_mem_trianglesAt hq.1 hq.2).partner_ne]
    · rintro ⟨x, F⟩ hq
      rw [Finset.mem_sigma] at hq ⊢
      have hi := (isIncidence_of_mem_trianglesAt hq.1 hq.2).partner
      exact ⟨hi.2.1, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩⟩
    · rintro ⟨x, F⟩ hq
      rw [Finset.mem_sigma] at hq
      simp [(isIncidence_of_mem_trianglesAt hq.1 hq.2).partner_partner]
  obtain ⟨f, hf⟩ := hP.exists_potential φ hkill
  refine ⟨f, fun F x hi => ?_⟩
  have hval : φ (P.arcChain F x) = w F x + w F (P.partner F x) := by
    show ∑ y ∈ P.pts, ∑ G ∈ K.trianglesAt y.1, P.arcChain F x G y * w G y = _
    rw [← Finset.sum_pair (f := fun y => w F y) hi.partner_ne.symm,
      ← Finset.sum_subset (show ({x, P.partner F x} : Finset _) ⊆ P.pts by
        simp [Finset.insert_subset_iff, hi.2.1, hi.partner.2.1]) fun y _ hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        exact Finset.sum_eq_zero fun G _ => by simp [arcChain, hy.1, hy.2]]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.sum_eq_single F (fun G _ hG => by simp [arcChain, hG])]
    · simp [arcChain, hy]
    · intro hF
      rcases hy with rfl | rfl
      exacts [absurd (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hF,
        absurd (Finset.mem_filter.2 ⟨hi.1, hi.partner.2.2⟩) hF]
  have h := hf F x hi
  rw [hval, hw F x hi] at h
  have solve : ∀ a b p q : ZMod 2, a + b + 1 = p + q → p + a + (q + b) = 1 := by decide
  exact solve _ _ _ _ h

end Pattern

end Canon.TetraComplex
