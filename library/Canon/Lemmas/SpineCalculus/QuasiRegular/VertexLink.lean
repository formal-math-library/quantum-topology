/-
The link of a vertex of a quasi-regular triangulation as a list of incidences.
-/
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Cells
import Canon.Lemmas.SpineCalculus.Sweep.Growth

/-!
# The link of a vertex as incidences

In the link of a vertex `p` of a quasi-regular triangulation a tetrahedron at `p` is a triangle, a
face at `p` an edge and an edge at `p` a vertex. Each triangle has three sides, each side lies on
two triangles, and the triangles are connected, also round each vertex.

## Main definitions

* `SpineCalculus.coneSides`, `SpineCalculus.coneEnds`: the incidences.

## Main results

* `SpineCalculus.mem_coneEnds_iff`: the ends of a side, read in any tetrahedron.
* `SpineCalculus.isLinkedSet_coneSides`, `SpineCalculus.isLinkedSet_coneSides_at`.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset
open scoped Classical

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Glued edges are equal, across either side of a face. -/
theorem edgeOf_sideGluing (s : T.Tet × Fin 4) {a b : Fin 4} (hab : a ≠ b) (ha : a ≠ s.2)
    (hb : b ≠ s.2) :
    edgeOf T (otherSide T s).1 (sideGluing T s a) (sideGluing T s b) = edgeOf T s.1 a b := by
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s
  · simpa using edgeOf_perm f hab ha hb
  · have hne : ∀ {c : Fin 4}, c ≠ (T.side (f, true)).2 → (T.perm f).symm c ≠
        (T.side (f, false)).2 :=
      fun {c} hc h => hc (by rw [← T.perm_apex f, ← h, Equiv.apply_symm_apply])
    have h := edgeOf_perm f ((T.perm f).symm.injective.ne hab) (hne ha) (hne hb)
    simpa using h.symm

/-- Glued corners are one point, across either side of a face. -/
theorem cornerPoint_sideGluing (hT : T.IsQuasiRegular) (s : T.Tet × Fin 4) {a : Fin 4}
    (ha : a ≠ s.2) :
    cornerPoint hT (otherSide T s).1 (sideGluing T s a) = cornerPoint hT s.1 a := by
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s
  · simpa using cornerPoint_perm hT f ha
  · have hne : (T.perm f).symm a ≠ (T.side (f, false)).2 :=
      fun h => ha (by rw [← T.perm_apex f, ← h, Equiv.apply_symm_apply])
    simpa using (cornerPoint_perm hT f hne).symm

/-- The sides of one tetrahedron lie in different faces. -/
theorem sideFaces_injective (hT : T.IsQuasiRegular) (t : T.Tet) :
    Function.Injective fun i => (T.side.symm (t, i)).1 := by
  intro i j h
  obtain ⟨⟨f, b⟩, hi⟩ := T.side.surjective (t, i)
  obtain ⟨⟨f', b'⟩, hj⟩ := T.side.surjective (t, j)
  simp only [← hi, ← hj, Equiv.symm_apply_apply] at h
  subst h
  have hne := otherSide_fst_ne hT (T.side (f, false))
  rw [otherSide_first] at hne
  have h1 : (T.side (f, b)).1 = t := congrArg Prod.fst hi
  have h2 : (T.side (f, b')).1 = t := congrArg Prod.fst hj
  cases b <;> cases b'
  · exact congrArg Prod.snd (hi.symm.trans hj)
  · exact absurd (h2.trans h1.symm) hne
  · exact absurd (h1.trans h2.symm) hne
  · exact congrArg Prod.snd (hi.symm.trans hj)

variable (hT : T.IsQuasiRegular) (p : M)

/-- The tetrahedra at a point. -/
abbrev StarTet : Type := {t : T.Tet // ∃ a, cornerPoint hT t a = p}

/-- The faces at a point. -/
abbrev StarFace : Type := {f : T.Face // IsConeFace hT p f}

/-- The edges at a point. -/
abbrev StarEdge : Type := {e : T.Edge // p ∈ edgeEnds hT e}

variable {hT p}

/-- A side other than the one opposite to the point is in a face at the point. -/
theorem isConeFace_of_side {t : T.Tet} {a i : Fin 4} (ha : cornerPoint hT t a = p) (hi : a ≠ i) :
    IsConeFace hT p ((T.side.symm (t, i)).1) := by
  obtain ⟨⟨f, b⟩, hs⟩ := T.side.surjective (t, i)
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = i := by simp [hs]
  simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  cases b
  · exact ⟨a, hi, ha⟩
  · exact ⟨(T.perm f).symm a,
      fun h => hi (by rw [← T.perm_apex f, ← h, Equiv.apply_symm_apply]),
      by simpa using (cornerPoint_sideGluing hT (T.side (f, true)) hi).trans ha⟩

/-- An edge from the point is at the point. -/
theorem mem_edgeEnds_edgeOf {t : T.Tet} {a b : Fin 4} (ha : cornerPoint hT t a = p) (hb : a ≠ b) :
    p ∈ edgeEnds hT (edgeOf T t a b) := by
  rw [edgeEnds_edgeOf hT hb, ← ha]
  exact Sym2.mem_mk_left _ _

/-- An edge at the point lies between the point and another corner of some tetrahedron. -/
theorem exists_edgeOf_starEdge (e : StarEdge hT p) :
    ∃ t a b, cornerPoint hT t a = p ∧ a ≠ b ∧ edgeOf T t a b = e.1 := by
  obtain ⟨t, a, b, hab, he⟩ := exists_edgeOf_eq e.1
  have hp := e.2
  rw [← he, edgeEnds_edgeOf hT hab, Sym2.mem_iff] at hp
  rcases hp with hp | hp
  · exact ⟨t, a, b, hp.symm, hab, he⟩
  · exact ⟨t, b, a, hp.symm, hab.symm, (edgeOf_swap t a b).trans he⟩

variable (hT p)

/-- The three faces at the point of a tetrahedron there. -/
def coneSides (t : StarTet hT p) : Finset (StarFace hT p) :=
  univ.filter fun f => ∃ i, (T.side.symm (t.1, i)).1 = f.1

/-- The two edges at the point of a face there. -/
def coneEnds (f : StarFace hT p) : Finset (StarEdge hT p) :=
  univ.filter fun e => ∃ b, b ≠ (T.side (f.1, false)).2 ∧ b ≠ coneIndex hT p f.2 ∧
    edgeOf T (T.side (f.1, false)).1 (coneIndex hT p f.2) b = e.1

variable {hT p}

/-- The sides of a triangle of the link. -/
theorem mem_coneSides {t : StarTet hT p} {f : StarFace hT p} :
    f ∈ coneSides hT p t ↔ ∃ i, (T.side.symm (t.1, i)).1 = f.1 := by
  simp [coneSides]

/-- The side opposite to the point is in no face at the point. -/
theorem ne_of_side_eq {t : T.Tet} {a i : Fin 4} (ha : cornerPoint hT t a = p) {f : StarFace hT p}
    (hi : (T.side.symm (t, i)).1 = f.1) : a ≠ i := fun h => by
  subst h
  exact not_isConeFace_of_cornerPoint_eq ha (show IsConeFace hT p ((T.side.symm (t, a)).1) from
    hi ▸ f.2)

/-- The ends of a side, read in either tetrahedron of the face. -/
theorem mem_coneEnds_iff {t : T.Tet} {a i : Fin 4} (ha : cornerPoint hT t a = p)
    {f : StarFace hT p} (hi : (T.side.symm (t, i)).1 = f.1) {e : StarEdge hT p} :
    e ∈ coneEnds hT p f ↔ ∃ b, b ≠ i ∧ b ≠ a ∧ edgeOf T t a b = e.1 := by
  obtain ⟨hc, hcp⟩ := coneIndex_spec f.2
  obtain ⟨⟨g, k⟩, hs⟩ := T.side.surjective (t, i)
  obtain rfl : g = f.1 := by rw [← hi, ← hs, Equiv.symm_apply_apply]
  obtain ⟨rfl, rfl⟩ : (T.side (f.1, k)).1 = t ∧ (T.side (f.1, k)).2 = i := by simp [hs]
  simp only [coneEnds, mem_filter, mem_univ, true_and]
  cases k
  · obtain rfl : coneIndex hT p f.2 = a := cornerPoint_injective hT _ (hcp.trans ha.symm)
    rfl
  · have hg : cornerPoint hT (T.side (f.1, true)).1 (T.perm f.1 (coneIndex hT p f.2)) = p :=
      (cornerPoint_perm hT f.1 hc).trans hcp
    obtain rfl : T.perm f.1 (coneIndex hT p f.2) = a :=
      cornerPoint_injective hT _ (hg.trans ha.symm)
    constructor
    · rintro ⟨b, hb, hbc, he⟩
      exact ⟨T.perm f.1 b, fun h => hb ((T.perm f.1).injective (h.trans (T.perm_apex f.1).symm)),
        (T.perm f.1).injective.ne hbc, (edgeOf_perm f.1 hbc.symm hc hb).trans he⟩
    · rintro ⟨b, hb, hbc, he⟩
      obtain ⟨c, rfl⟩ := (T.perm f.1).surjective b
      have hb' : c ≠ (T.side (f.1, false)).2 := fun h => hb (h ▸ T.perm_apex f.1)
      have hbc' : c ≠ coneIndex hT p f.2 := fun h => hbc (congrArg _ h)
      exact ⟨c, hb', hbc', (edgeOf_perm f.1 hbc'.symm hc hb').symm.trans he⟩

/-- The edge from the point to another corner, as an edge at the point. -/
abbrev coneEdge {t : T.Tet} {a b : Fin 4} (ha : cornerPoint hT t a = p) (hb : a ≠ b) :
    StarEdge hT p :=
  ⟨edgeOf T t a b, mem_edgeEnds_edgeOf ha hb⟩

/-- A side not opposite to the point, as a face at the point. -/
abbrev coneFace {t : T.Tet} {a i : Fin 4} (ha : cornerPoint hT t a = p) (hi : a ≠ i) :
    StarFace hT p :=
  ⟨(T.side.symm (t, i)).1, isConeFace_of_side ha hi⟩

/-- An edge from the point is an end of a side exactly when it is off the opposite corner. -/
theorem coneEdge_mem_coneEnds_iff {t : T.Tet} {a b i : Fin 4} (ha : cornerPoint hT t a = p)
    (hb : a ≠ b) (hi : a ≠ i) :
    coneEdge ha hb ∈ coneEnds hT p (coneFace ha hi) ↔ b ≠ i := by
  rw [mem_coneEnds_iff ha rfl]
  refine ⟨fun ⟨c, hc, hca, he⟩ => edgeOf_injective_left hT hca.symm hb he ▸ hc,
    fun h => ⟨b, h, hb.symm, rfl⟩⟩

/-- A triangle has three sides. -/
theorem card_coneSides (t : StarTet hT p) : (coneSides hT p t).card = 3 := by
  obtain ⟨a, ha⟩ := t.2
  have : (coneSides hT p t).card = (univ.erase a).card := by
    refine (card_bij (fun i hi => coneFace ha (mem_erase.1 hi).1.symm) (fun i hi => ?_)
      (fun i _ j _ h => sideFaces_injective hT _ (Subtype.ext_iff.1 h)) fun f hf => ?_).symm
    · exact mem_coneSides.2 ⟨i, rfl⟩
    · obtain ⟨i, hi⟩ := mem_coneSides.1 hf
      exact ⟨i, mem_erase.2 ⟨(ne_of_side_eq ha hi).symm, mem_univ _⟩, Subtype.ext hi⟩
  simp [this]

/-- A side has two ends. -/
theorem card_coneEnds (f : StarFace hT p) : (coneEnds hT p f).card = 2 := by
  obtain ⟨hc, hcp⟩ := coneIndex_spec f.2
  have : (coneEnds hT p f).card =
      ((univ.erase (T.side (f.1, false)).2).erase (coneIndex hT p f.2)).card := by
    refine (card_bij (fun b hb => coneEdge hcp (mem_erase.1 hb).1.symm) (fun b hb => ?_)
      (fun b hb b' hb' h => edgeOf_injective_left hT (mem_erase.1 hb).1.symm
        (mem_erase.1 hb').1.symm (Subtype.ext_iff.1 h)) fun e he => ?_).symm
    · obtain ⟨hb, hb'⟩ := mem_erase.1 hb
      simp only [coneEnds, mem_filter, mem_univ, true_and]
      exact ⟨b, (mem_erase.1 hb').1, hb, rfl⟩
    · simp only [coneEnds, mem_filter, mem_univ, true_and] at he
      obtain ⟨b, hb, hb', he⟩ := he
      exact ⟨b, by simp [hb, hb'], Subtype.ext he⟩
  simp [this, hc]

/-- A vertex of the link is on none or two of the sides of a triangle. -/
theorem card_coneSides_at (t : StarTet hT p) (v : StarEdge hT p) :
    ((coneSides hT p t).filter (v ∈ coneEnds hT p ·)).card = 0 ∨
      ((coneSides hT p t).filter (v ∈ coneEnds hT p ·)).card = 2 := by
  obtain ⟨a, ha⟩ := t.2
  by_cases h : ∃ b, a ≠ b ∧ edgeOf T t.1 a b = v.1
  · obtain ⟨b, hb, he⟩ := h
    obtain rfl : coneEdge ha hb = v := Subtype.ext he
    right
    have : ((coneSides hT p t).filter (coneEdge ha hb ∈ coneEnds hT p ·)).card =
        ((univ.erase a).erase b).card := by
      refine (card_bij (fun i hi => coneFace ha (mem_erase.1 (mem_erase.1 hi).2).1.symm)
        (fun i hi => mem_filter.2 ⟨mem_coneSides.2 ⟨i, rfl⟩,
          (coneEdge_mem_coneEnds_iff ha hb _).2 (mem_erase.1 hi).1.symm⟩)
        (fun i _ j _ h => sideFaces_injective hT _ (Subtype.ext_iff.1 h)) fun f hf => ?_).symm
      obtain ⟨hf, hv⟩ := mem_filter.1 hf
      obtain ⟨i, hi⟩ := mem_coneSides.1 hf
      have hai := ne_of_side_eq ha hi
      have hfe : coneFace ha hai = f := Subtype.ext hi
      rw [← hfe] at hv
      exact ⟨i, by simp [((coneEdge_mem_coneEnds_iff ha hb hai).1 hv).symm, hai.symm], hfe⟩
    simp [this, hb.symm]
  · left
    rw [card_eq_zero, filter_eq_empty_iff]
    intro f hf hv
    obtain ⟨i, hi⟩ := mem_coneSides.1 hf
    obtain ⟨b, -, hb, he⟩ := (mem_coneEnds_iff ha hi).1 hv
    exact h ⟨b, hb.symm, he⟩

/-- Two sides of a triangle meet. -/
theorem exists_mem_coneEnds (t : StarTet hT p) {f g : StarFace hT p} (hf : f ∈ coneSides hT p t)
    (hg : g ∈ coneSides hT p t) : ∃ v, v ∈ coneEnds hT p f ∧ v ∈ coneEnds hT p g := by
  obtain ⟨a, ha⟩ := t.2
  obtain ⟨i, hi⟩ := mem_coneSides.1 hf
  obtain ⟨j, hj⟩ := mem_coneSides.1 hg
  obtain ⟨b, hba, hbi, hbj⟩ : ∃ b : Fin 4, b ≠ a ∧ b ≠ i ∧ b ≠ j := by
    clear hi hj ha
    revert a i j
    decide
  exact ⟨coneEdge ha hba.symm, (mem_coneEnds_iff ha hi).2 ⟨b, hbi, hba, rfl⟩,
    (mem_coneEnds_iff ha hj).2 ⟨b, hbj, hba, rfl⟩⟩

/-- The tetrahedron of a side of a face at the point is at the point. -/
theorem exists_corner_side (f : StarFace hT p) (k : Bool) :
    ∃ a, cornerPoint hT (T.side (f.1, k)).1 a = p :=
  let ⟨b, _, hb⟩ := f.2.exists_side k
  ⟨b, hb⟩

/-- A side is on two triangles. -/
theorem card_filter_mem_coneSides (f : StarFace hT p) :
    (univ.filter (f ∈ coneSides hT p ·)).card = 2 := by
  have hne := otherSide_fst_ne hT (T.side (f.1, false))
  rw [otherSide_first] at hne
  refine card_eq_two.2 ⟨⟨_, exists_corner_side f false⟩, ⟨_, exists_corner_side f true⟩,
    fun h => hne (congrArg Subtype.val h).symm, ?_⟩
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_coneSides, mem_insert, mem_singleton,
    Subtype.ext_iff]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨⟨g, k⟩, hs⟩ := T.side.surjective (t.1, i)
    rw [← hs, Equiv.symm_apply_apply] at hi
    subst hi
    cases k
    · exact Or.inl (congrArg Prod.fst hs).symm
    · exact Or.inr (congrArg Prod.fst hs).symm
  · rintro (h | h) <;> rw [h]
    · exact ⟨(T.side (f.1, false)).2, by simp⟩
    · exact ⟨(T.side (f.1, true)).2, by simp⟩

/-- Every vertex of the link ends a side. -/
theorem exists_mem_coneEnds_of_starEdge (v : StarEdge hT p) : ∃ f, v ∈ coneEnds hT p f := by
  obtain ⟨t, a, b, ha, hb, he⟩ := exists_edgeOf_starEdge v
  obtain ⟨i, hia, hib⟩ : ∃ i : Fin 4, i ≠ a ∧ i ≠ b := by
    clear ha hb he
    revert a b
    decide
  exact ⟨coneFace ha hia.symm, (mem_coneEnds_iff ha rfl).2 ⟨b, hib.symm, hb.symm, he⟩⟩

/-- The triangles are connected through their sides. -/
theorem isLinkedSet_coneSides :
    IsLinkedSet (fun t u => ∃ f, f ∈ coneSides hT p t ∧ f ∈ coneSides hT p u)
      (univ : Finset (StarTet hT p)) := by
  intro C _ hne hne'
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hiff : ∀ t u, (∃ f, f ∈ coneSides hT p t ∧ f ∈ coneSides hT p u) → (t ∈ C ↔ u ∈ C) :=
    fun t u ⟨f, ht, hu⟩ =>
      ⟨fun h => by_contra fun h' => hcon t h u (by simp [h']) f ht hu,
        fun h => by_contra fun h' => hcon u h t (by simp [h']) f hu ht⟩
  let S : (Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) → Prop := fun c =>
    ∃ (a : Fin 4) (h : cornerPoint hT c.1 a = p),
      (c.2 : Fin 4 → ℝ) = Pi.single a 1 ∧ (⟨c.1, a, h⟩ : StarTet hT p) ∈ C
  have hS : ∀ x y, GlueStep T.side T.perm T.ideal x y → (S x ↔ S y) := by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨g, h₁, h₀, h₂, hy⟩
    dsimp only at h₁ h₀ h₂ hy
    subst h₁ h₂
    have hstep : ∀ a, (x : Fin 4 → ℝ) = Pi.single a 1 → a ≠ (T.side (g, false)).2 ∧
        (y : Fin 4 → ℝ) = Pi.single (T.perm g a) 1 := fun a hx => by
      refine ⟨fun h => ?_, hy.trans (funext fun c => ?_)⟩
      · simp [hx, ← h] at h₀
      · simp [hx, Pi.single_apply, Equiv.symm_apply_eq]
    have hadj : ∀ (a : Fin 4) (h : cornerPoint hT (T.side (g, false)).1 a = p)
        (h' : cornerPoint hT (T.side (g, true)).1 (T.perm g a) = p),
        a ≠ (T.side (g, false)).2 →
          ((⟨_, a, h⟩ : StarTet hT p) ∈ C ↔ (⟨_, T.perm g a, h'⟩ : StarTet hT p) ∈ C) :=
      fun a h h' ha => hiff _ _ ⟨⟨g, a, ha, h⟩,
        mem_coneSides.2 ⟨(T.side (g, false)).2, by simp⟩, mem_coneSides.2 ⟨(T.side (g, true)).2,
          by simp⟩⟩
    constructor
    · rintro ⟨a, h, hx, hC⟩
      obtain ⟨ha, hy'⟩ := hstep a hx
      exact ⟨_, (cornerPoint_perm hT g ha).trans h, hy',
        (hadj a h ((cornerPoint_perm hT g ha).trans h) ha).1 hC⟩
    · rintro ⟨c, h, hyc, hC⟩
      obtain ⟨a, rfl⟩ := (T.perm g).surjective c
      have hxa : (x : Fin 4 → ℝ) = Pi.single a 1 := funext fun d => by
        have := congrFun (hy.symm.trans hyc) (T.perm g d)
        simpa [Pi.single_apply] using this
      obtain ⟨ha, -⟩ := hstep a hxa
      exact ⟨a, (cornerPoint_perm hT g ha).symm.trans h, hxa,
        (hadj a ((cornerPoint_perm hT g ha).symm.trans h) h ha).2 hC⟩
  obtain ⟨⟨t, a, ha⟩, htC⟩ := hne
  obtain ⟨⟨u, b, hb⟩, hu⟩ := hne'
  obtain ⟨c, hc, hbc, hC⟩ := (QuotInvariant.iff_of_mk_eq hS
    (a := ⟨t, simplexPoint hT t ⟨_, single_mem_stdSimplex ℝ a⟩⟩)
    (b := ⟨u, simplexPoint hT u ⟨_, single_mem_stdSimplex ℝ b⟩⟩)
    (T.homeo.injective (ha.trans hb.symm))).1 ⟨a, ha, rfl, htC⟩
  exact (mem_sdiff.1 hu).2 hC

/-- The triangles at a vertex of the link are connected through the sides there. -/
theorem isLinkedSet_coneSides_at (v : StarEdge hT p) :
    IsLinkedSet (fun t u => ∃ f, f ∈ coneSides hT p t ∧ f ∈ coneSides hT p u ∧ v ∈ coneEnds hT p f)
      (univ.filter fun t => ∃ f ∈ coneSides hT p t, v ∈ coneEnds hT p f) := by
  intro C hCsub hne hne'
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  let S : T.Tet × TetEdge → Prop := fun x => T.edge x.1 x.2 = v.1 ∧
    ∃ h : ∃ a, cornerPoint hT x.1 a = p, (⟨x.1, h⟩ : StarTet hT p) ∈ C
  have hS : ∀ x y, T.EdgeStep x y → (S x ↔ S y) := by
    rintro ⟨t, s⟩ ⟨u, s'⟩ hstep
    have he : T.edge u s' = T.edge t s := (Quot.sound hstep).symm
    obtain ⟨g, h₁, hns, h₂, hs'⟩ := hstep
    dsimp only at h₁ hns h₂ hs'
    subst h₁ h₂
    by_cases hev : T.edge (T.side (g, false)).1 s = v.1
    swap
    · exact ⟨fun h => absurd h.1 hev, fun h => absurd (he.symm.trans h.1) hev⟩
    obtain ⟨a, b, hab, hs⟩ := card_eq_two.1 s.2
    have hse : edgeOf T (T.side (g, false)).1 a b = v.1 := by
      rw [edgeOf_eq hab, ← hev]
      exact congrArg _ (Subtype.ext hs.symm)
    have hga : a ≠ (T.side (g, false)).2 := ne_of_mem_of_not_mem (by rw [hs]; simp) hns
    have hgb : b ≠ (T.side (g, false)).2 := ne_of_mem_of_not_mem (by rw [hs]; simp) hns
    obtain ⟨a', b', ha', hab', hgb', he'⟩ : ∃ a' b', cornerPoint hT (T.side (g, false)).1 a' = p ∧
        a' ≠ b' ∧ (a' ≠ (T.side (g, false)).2 ∧ b' ≠ (T.side (g, false)).2) ∧
          edgeOf T (T.side (g, false)).1 a' b' = v.1 := by
      have hp := v.2
      rw [← hse, edgeEnds_edgeOf hT hab, Sym2.mem_iff] at hp
      rcases hp with hp | hp
      · exact ⟨a, b, hp.symm, hab, ⟨hga, hgb⟩, hse⟩
      · exact ⟨b, a, hp.symm, hab.symm, ⟨hgb, hga⟩, (edgeOf_swap _ a b).trans hse⟩
    let f : StarFace hT p := ⟨g, a', hgb'.1, ha'⟩
    have hvf : v ∈ coneEnds hT p f :=
      (mem_coneEnds_iff ha' (i := (T.side (g, false)).2) (by simp [f])).2
        ⟨b', hgb'.2, hab'.symm, he'⟩
    have hmem : ∀ k h, f ∈ coneSides hT p ⟨(T.side (g, k)).1, h⟩ := fun k h =>
      mem_coneSides.2 ⟨(T.side (g, k)).2, by simp [f]⟩
    have hin : ∀ k h, (⟨(T.side (g, k)).1, h⟩ : StarTet hT p) ∈
        univ.filter fun t => ∃ f ∈ coneSides hT p t, v ∈ coneEnds hT p f := fun k h =>
      mem_filter.2 ⟨mem_univ _, f, hmem k h, hvf⟩
    constructor
    · rintro ⟨h1, h, hC⟩
      refine ⟨he.trans h1, exists_corner_side f true, by_contra fun hC' => ?_⟩
      exact hcon _ hC _ (mem_sdiff.2 ⟨hin true _, hC'⟩) f (hmem false h) (hmem true _) hvf
    · rintro ⟨h1, h, hC⟩
      refine ⟨hev, exists_corner_side f false, by_contra fun hC' => ?_⟩
      exact hcon _ hC _ (mem_sdiff.2 ⟨hin false _, hC'⟩) f (hmem true h) (hmem false _) hvf
  have hrep : ∀ t : StarTet hT p, (∃ f ∈ coneSides hT p t, v ∈ coneEnds hT p f) →
      ∃ s, T.edge t.1 s = v.1 := fun t ⟨f, hf, hv⟩ => by
    obtain ⟨a, ha⟩ := t.2
    obtain ⟨i, hi⟩ := mem_coneSides.1 hf
    obtain ⟨b, -, hb, he⟩ := (mem_coneEnds_iff ha hi).1 hv
    exact ⟨_, (edgeOf_eq hb.symm).symm.trans he⟩
  obtain ⟨t, htC⟩ := hne
  obtain ⟨u, hu⟩ := hne'
  obtain ⟨s, hs⟩ := hrep t (mem_filter.1 (hCsub htC)).2
  obtain ⟨s', hs'⟩ := hrep u (mem_filter.1 (mem_sdiff.1 hu).1).2
  obtain ⟨-, h, hC⟩ := (QuotInvariant.iff_of_mk_eq hS (a := (t.1, s)) (b := (u.1, s'))
    (hs.trans hs'.symm)).1 ⟨hs, t.2, htC⟩
  exact (mem_sdiff.1 hu).2 hC

end SpineCalculus

end
