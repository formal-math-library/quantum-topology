import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Tetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Mathlib.Data.Fintype.EquivFin

/-!
# The gluing of a family of tetrahedra on vertices

A finite family of four-element vertex sets in which every triangle of a member lies in exactly
two members is a gluing: each face is glued to the other one on the same vertices, with the vertices
kept. When the members at each face that has a vertex which is not ideal are joined through
triangles there, the glued space is the truncated union of the simplices of the family.

## Main definitions

* `Canon.TetrahedralGluing.ofTetrahedra`

## Main results

* `Canon.TetrahedralGluing.exists_homeomorph_truncatedSimplices`
-/

noncomputable section

open Set Topology Function

namespace Canon

open TriangleSurface

variable {W : Type} [DecidableEq W] {Q : Finset (Finset W)}

/-- The points of the simplices of the family whose coordinates at ideal vertices are at most
`2/3`. -/
def truncatedSimplices (Q : Finset (Finset W)) (I : W → Prop) : Set (W → ℝ) :=
  {x | (∃ q ∈ Q, (∀ w ∉ q, x w = 0) ∧ (∀ w, 0 ≤ x w) ∧ ∑ w ∈ q, x w = 1) ∧
    ∀ w, I w → x w ≤ 2 / 3}

namespace TetrahedralGluing

/-- The vertices of a member, numbered. -/
def memberVertex (h4 : ∀ q ∈ Q, q.card = 4) (q : ↥Q) : Fin 4 ≃ {w // w ∈ q.1} :=
  (Finset.equivFinOfCardEq (h4 q.1 q.2)).symm

variable {h4 : ∀ q ∈ Q, q.card = 4}

/-- The triangle of a member opposite a numbered vertex. -/
def memberFace (h4 : ∀ q ∈ Q, q.card = 4) (f : ↥Q × Fin 4) : Finset W :=
  f.1.1.erase (memberVertex h4 f.1 f.2)

theorem memberFace_subset (f : ↥Q × Fin 4) : memberFace h4 f ⊆ f.1.1 := Finset.erase_subset _ _

theorem mem_memberFace {f : ↥Q × Fin 4} {v : Fin 4} :
    (memberVertex h4 f.1 v : W) ∈ memberFace h4 f ↔ v ≠ f.2 := by
  simp [memberFace, (memberVertex h4 f.1).injective.eq_iff,
    (memberVertex h4 f.1 v).2]

theorem eq_of_memberFace_eq {f g : ↥Q × Fin 4} (h₁ : f.1 = g.1)
    (h₂ : memberFace h4 f = memberFace h4 g) : f = g := by
  obtain ⟨q, i⟩ := f
  obtain ⟨q', j⟩ := g
  obtain rfl : q = q' := h₁
  by_contra hne
  have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
  exact (mem_memberFace (f := (q, i))).not_left.2 rfl
    (h₂.symm ▸ (mem_memberFace (f := (q, j))).2 hij)

theorem exists_memberFace_eq (h4 : ∀ q ∈ Q, q.card = 4) {u : Finset W} (hu : u.card = 3)
    (q : ↥Q) (huq : u ⊆ q.1) : ∃ i, memberFace h4 (q, i) = u := by
  obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show u.card < q.1.card by rw [hu, h4 q.1 q.2]; norm_num)
  refine ⟨(memberVertex h4 q).symm ⟨w, hw⟩, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro v hv
    simp only [memberFace, Equiv.apply_symm_apply, Finset.mem_erase]
    exact ⟨fun h ↦ hwu (h ▸ hv), huq hv⟩
  · simp [memberFace, Finset.card_erase_of_mem hw, hu, h4 q.1 q.2]

variable (h4) in
/-- Each triangle of a member is that of exactly one other numbered face. -/
theorem existsUnique_memberFace (h2 : ∀ q ∈ Q, ∀ w ∈ q, degree Q (q.erase w) = 2)
    (f : ↥Q × Fin 4) : ∃! g : ↥Q × Fin 4, g ≠ f ∧ memberFace h4 g = memberFace h4 f := by
  have hu : (memberFace h4 f).card = 3 := by
    simp [memberFace, Finset.card_erase_of_mem (memberVertex h4 f.1 f.2).2, h4 f.1.1 f.1.2]
  have hd : (Q.filter (memberFace h4 f ⊆ ·)).card = 2 :=
    h2 _ f.1.2 _ (memberVertex h4 f.1 f.2).2
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.1 hd
  have hf : f.1.1 = a ∨ f.1.1 = b := by
    simpa [heq] using (Finset.mem_filter.2 ⟨f.1.2, memberFace_subset f⟩ :
      f.1.1 ∈ Q.filter (memberFace h4 f ⊆ ·))
  obtain ⟨c, hc, hne⟩ : ∃ c ∈ Q.filter (memberFace h4 f ⊆ ·), c ≠ f.1.1 := by
    rw [heq]
    rcases hf with h | h
    · exact ⟨b, by simp, h ▸ hab.symm⟩
    · exact ⟨a, by simp, h ▸ hab⟩
  obtain ⟨hcQ, hcu⟩ := Finset.mem_filter.1 hc
  obtain ⟨i, hi⟩ := exists_memberFace_eq h4 hu ⟨c, hcQ⟩ hcu
  refine ⟨(⟨c, hcQ⟩, i), ⟨fun h ↦ hne (congrArg (·.1.1) h), hi⟩, fun g hg ↦ ?_⟩
  have hg' : g.1.1 = a ∨ g.1.1 = b := by
    simpa [heq] using (Finset.mem_filter.2 ⟨g.1.2, hg.2 ▸ memberFace_subset g⟩ :
      g.1.1 ∈ Q.filter (memberFace h4 f ⊆ ·))
  have hgf : g.1.1 ≠ f.1.1 := fun h ↦
    hg.1 (eq_of_memberFace_eq (Subtype.ext h) hg.2)
  have hc' : c = a ∨ c = b := by simpa [heq] using hc
  exact eq_of_memberFace_eq (Subtype.ext (by grind)) (hg.2.trans hi.symm)

variable (h2 : ∀ q ∈ Q, ∀ w ∈ q, degree Q (q.erase w) = 2)

variable (h4) in
/-- The face glued to a numbered face. -/
def memberPartner (f : ↥Q × Fin 4) : ↥Q × Fin 4 := (existsUnique_memberFace h4 h2 f).choose

theorem memberPartner_ne (f : ↥Q × Fin 4) : memberPartner h4 h2 f ≠ f :=
  (existsUnique_memberFace h4 h2 f).choose_spec.1.1

theorem memberFace_partner (f : ↥Q × Fin 4) :
    memberFace h4 (memberPartner h4 h2 f) = memberFace h4 f :=
  (existsUnique_memberFace h4 h2 f).choose_spec.1.2

theorem memberPartner_partner (f : ↥Q × Fin 4) :
    memberPartner h4 h2 (memberPartner h4 h2 f) = f :=
  ((existsUnique_memberFace h4 h2 _).choose_spec.2 f
    ⟨(memberPartner_ne h2 f).symm, (memberFace_partner h2 f).symm⟩).symm

variable (h4) in
/-- The vertices of the partner in the places of those of a face. -/
def memberMap (f : ↥Q × Fin 4) (v : Fin 4) : Fin 4 :=
  if hv : v = f.2 then (memberPartner h4 h2 f).2
  else (memberVertex h4 (memberPartner h4 h2 f).1).symm
    ⟨memberVertex h4 f.1 v, memberFace_subset _
      ((memberFace_partner h2 f).symm ▸ mem_memberFace.2 hv)⟩

theorem memberVertex_memberMap {f : ↥Q × Fin 4} {v : Fin 4} (hv : v ≠ f.2) :
    (memberVertex h4 (memberPartner h4 h2 f).1 (memberMap h4 h2 f v) : W) =
      memberVertex h4 f.1 v := by
  simp [memberMap, hv]

theorem memberMap_leftInverse (f : ↥Q × Fin 4) :
    LeftInverse (memberMap h4 h2 (memberPartner h4 h2 f)) (memberMap h4 h2 f) := by
  intro v
  by_cases hv : v = f.2
  · subst hv
    simp [memberMap, memberPartner_partner h2 f]
  · have hne : memberMap h4 h2 f v ≠ (memberPartner h4 h2 f).2 := by
      rw [← mem_memberFace (h4 := h4), memberVertex_memberMap h2 hv, memberFace_partner,
        mem_memberFace]
      exact hv
    have h := memberVertex_memberMap (h4 := h4) h2 hne
    rw [memberVertex_memberMap h2 hv] at h
    generalize memberMap h4 h2 (memberPartner h4 h2 f) (memberMap h4 h2 f v) = k at h ⊢
    rw [memberPartner_partner h2 f] at h
    exact (memberVertex h4 f.1).injective (Subtype.ext h)

/-- The gluing of a family in which each triangle of a member is in two members. -/
abbrev ofTetrahedra (h4 : ∀ q ∈ Q, q.card = 4)
    (h2 : ∀ q ∈ Q, ∀ w ∈ q, degree Q (q.erase w) = 2) (I : W → Prop) : TetrahedralGluing where
  Tetrahedron := ↥Q
  partner := memberPartner h4 h2
  vertexMap f :=
    { toFun := memberMap h4 h2 f
      invFun := memberMap h4 h2 (memberPartner h4 h2 f)
      left_inv := memberMap_leftInverse h2 f
      right_inv := fun v ↦ by
        have := memberMap_leftInverse (h4 := h4) h2 (memberPartner h4 h2 f) v
        rwa [memberPartner_partner h2 f] at this }
  partner_partner := memberPartner_partner h2
  partner_ne := memberPartner_ne h2
  vertexMap_opposite f := by simp [memberMap]
  vertexMap_partner f := Equiv.ext fun v ↦ rfl
  IsIdealCorner q v := I (memberVertex h4 q v)
  isIdealCorner_glue f v hv := by
    simp only [Equiv.coe_fn_mk, memberVertex_memberMap h2 hv]

variable {I : W → Prop}

/-- The coordinates at all vertices of a point of a member. -/
def memberPoint (h4 : ∀ q ∈ Q, q.card = 4) (q : ↥Q) (x : Fin 4 → ℝ) (w : W) : ℝ :=
  if h : w ∈ q.1 then x ((memberVertex h4 q).symm ⟨w, h⟩) else 0

theorem memberPoint_vertex (q : ↥Q) (x : Fin 4 → ℝ) (v : Fin 4) :
    memberPoint h4 q x (memberVertex h4 q v) = x v := by
  simp [memberPoint, (memberVertex h4 q v).2]

/-- When the members at each face that has a vertex which is not ideal are joined through
triangles there, the glued space is the truncated union of the simplices, the truncation triangles
going to the points with a coordinate `2/3` at an ideal vertex. -/
theorem exists_homeomorph_truncatedSimplices
    (hI : ∀ w w', I w → I w' → w = w')
    (hconn : ∀ c : Finset W, (∃ w ∈ c, ¬ I w) → ∀ q ∈ Q, c ⊆ q → ∀ q' ∈ Q, c ⊆ q' →
      Relation.ReflTransGen (TetAdj Q c) q q') :
    ∃ e : (ofTetrahedra h4 h2 I).GluedSpace ≃ₜ truncatedSimplices Q I,
      e '' (ofTetrahedra h4 h2 I).truncationTriangles =
        {x : truncatedSimplices Q I | ∃ w, I w ∧ x.1 w = 2 / 3} := by
  classical
  let φ : (ofTetrahedra h4 h2 I).TruncatedPieces → W → ℝ := fun p ↦ memberPoint h4 p.1.1 p.1.2.1
  have hsum : ∀ (q : ↥Q) (x : Fin 4 → ℝ), ∑ w ∈ q.1, memberPoint h4 q x w = ∑ v, x v := by
    intro q x
    rw [← Finset.sum_coe_sort]
    exact (Fintype.sum_equiv (memberVertex h4 q) _ _ fun v ↦ (memberPoint_vertex q x v).symm).symm
  have hmem : ∀ p, φ p ∈ truncatedSimplices Q I := fun p ↦ by
    obtain ⟨⟨q, x⟩, hx⟩ := p
    refine ⟨⟨q.1, q.2, fun w hw ↦ dif_neg hw, fun w ↦ ?_, (hsum q x.1).trans x.2.2⟩,
      fun w hw ↦ ?_⟩
    · by_cases h : w ∈ q.1 <;> simp [φ, memberPoint, h, x.2.1]
    · by_cases h : w ∈ q.1
      · simp only [φ, memberPoint, h, dite_true]
        exact hx _ (show I (memberVertex h4 q _) by rwa [Equiv.apply_symm_apply])
      · simp [φ, memberPoint, h]; norm_num
  have hrel : ∀ p p', (ofTetrahedra h4 h2 I).PointRel p p' → φ p = φ p' := by
    rintro ⟨⟨q, x⟩, hx⟩ ⟨⟨q', x'⟩, hx'⟩ ⟨i, hi, rfl, heq⟩
    funext w
    by_cases h : w ∈ memberFace h4 (q, i)
    · obtain ⟨v, hv⟩ := (memberVertex h4 q).surjective ⟨w, memberFace_subset (q, i) h⟩
      obtain rfl : (memberVertex h4 q v : W) = w := congrArg Subtype.val hv
      have hvi : v ≠ i := (mem_memberFace (f := (q, i))).1 h
      show memberPoint h4 q _ _ = memberPoint h4 (memberPartner h4 h2 (q, i)).1 _ _
      rw [memberPoint_vertex, ← memberVertex_memberMap h2 (f := (q, i)) hvi, memberPoint_vertex]
      exact (heq v).symm
    · have hq : φ ⟨⟨q, x⟩, hx⟩ w = 0 := by
        by_cases hw : w ∈ q.1
        · obtain rfl : w = memberVertex h4 q i := by simpa [memberFace, hw] using h
          exact (memberPoint_vertex _ _ _).trans hi
        · simp [φ, memberPoint, hw]
      rw [hq]
      rw [← memberFace_partner h2 (q, i)] at h
      set g := memberPartner h4 h2 (q, i)
      show 0 = memberPoint h4 g.1 _ w
      by_cases hw : w ∈ g.1.1
      · obtain rfl : w = memberVertex h4 g.1 g.2 := by simpa [memberFace, hw] using h
        rw [memberPoint_vertex]
        have := heq i
        rw [show (ofTetrahedra h4 h2 I).vertexMap (q,
          i) i = g.2 from (ofTetrahedra h4 h2 I).vertexMap_opposite (q, i)] at this
        exact (hi.symm.trans this.symm)
      · simp [memberPoint, hw]
  -- points with the same coordinates are glued
  have hstep : ∀ p p' : (ofTetrahedra h4 h2 I).TruncatedPieces, φ p = φ p' →
      Relation.EqvGen (ofTetrahedra h4 h2 I).PointRel p p' := by
    rintro ⟨⟨q₀, x₀⟩, hx₀⟩ ⟨⟨q₁, x₁⟩, hx₁⟩ heq
    set y : W → ℝ := φ ⟨⟨q₀, x₀⟩, hx₀⟩ with hy
    obtain ⟨⟨-, hyI⟩, -⟩ := And.intro (hmem ⟨⟨q₀, x₀⟩, hx₀⟩) trivial
    let c : Finset W := q₀.1.filter (y · ≠ 0)
    have hc : ∀ w ∉ c, y w = 0 := fun w hw ↦ by
      by_contra h
      exact hw (Finset.mem_filter.2 ⟨by_contra fun h' ↦ h (dif_neg h'), h⟩)
    have hy1 : ∑ w ∈ q₀.1, y w = 1 := (hsum q₀ x₀.1).trans x₀.2.2
    have hcne : ∃ w ∈ c, ¬ I w := by
      by_contra! hall
      obtain ⟨w, hw, hw0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy1.trans_ne one_ne_zero)
      have hwc : w ∈ c := Finset.mem_filter.2 ⟨hw, hw0⟩
      have : ∑ z ∈ q₀.1, y z = y w := Finset.sum_eq_single_of_mem w hw fun z _ hzw ↦
        hc z fun hz ↦ hzw (hI _ _ (hall z hz) (hall w hwc))
      have := hyI w (hall w hwc)
      linarith
    -- a member over the carrier has a point with these coordinates
    have lift : ∀ q : ↥Q, c ⊆ q.1 → ∃ x : stdSimplex ℝ (Fin 4),
        ∃ hx : (ofTetrahedra h4 h2 I).IsUntruncated q x.1, φ ⟨⟨q, x⟩, hx⟩ = y := fun q hq ↦ by
      have hq1 : ∑ w ∈ q.1, y w = 1 := by
        rw [← Finset.sum_subset hq fun w _ hw ↦ hc w hw,
          Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ hc w hw]
        exact hy1
      refine ⟨⟨fun v ↦ y (memberVertex h4 q v),
        fun v ↦ (hmem ⟨⟨q₀, x₀⟩, hx₀⟩).1.choose_spec.2.2.1 _, ?_⟩, fun v hv ↦ hyI _ hv, ?_⟩
      · rw [← hq1, ← Finset.sum_coe_sort q.1]
        exact Fintype.sum_equiv (memberVertex h4 q) _ _ fun v ↦ rfl
      · funext w
        by_cases hw : w ∈ q.1
        · simp [φ, memberPoint, hw]
        · simp [φ, memberPoint, hw, hc w fun h ↦ hw (hq h)]
    have uniq : ∀ (q : ↥Q) (x x' : stdSimplex ℝ (Fin 4)) hx hx',
        φ ⟨⟨q, x⟩, hx⟩ = φ ⟨⟨q, x'⟩, hx'⟩ → x = x' := fun q x x' hx hx' h ↦
      Subtype.ext (funext fun v ↦ by
        simpa [φ, memberPoint_vertex] using congrFun h (memberVertex h4 q v))
    have hc₀ : c ⊆ q₀.1 := Finset.filter_subset _ _
    have hc₁ : c ⊆ q₁.1 := fun w hw ↦ by
      by_contra h
      exact (Finset.mem_filter.1 hw).2 ((congrFun heq w).trans (dif_neg h))
    have main : ∀ r, Relation.ReflTransGen (TetAdj Q c) q₀.1 r → ∀ hr : r ∈ Q, c ⊆ r →
        ∀ x hx, φ ⟨⟨(⟨r, hr⟩ : ↥Q), x⟩, hx⟩ = y →
          Relation.EqvGen (ofTetrahedra h4 h2 I).PointRel ⟨⟨q₀, x₀⟩, hx₀⟩ ⟨⟨(⟨r, hr⟩ : ↥Q),
            x⟩, hx⟩ := by
      intro r hr
      induction hr with
      | refl =>
        intro hr _ x hx h
        obtain rfl := uniq ⟨_, hr⟩ x x₀ hx hx₀ (by exact h)
        exact Relation.EqvGen.refl _
      | @tail s r _ hsr ih =>
        intro hr _ x hx h
        obtain ⟨hs, -, u, hu, hcu, hus, hur⟩ := hsr
        obtain ⟨z, hz, hzy⟩ := lift ⟨s, hs⟩ (hcu.trans hus)
        refine (ih hs (hcu.trans hus) z hz hzy).trans _ _ _ ?_
        by_cases hsr' : s = r
        · subst hsr'
          obtain rfl := uniq ⟨s, hs⟩ z x hz hx (hzy.trans h.symm)
          exact Relation.EqvGen.refl _
        obtain ⟨i, hi⟩ := exists_memberFace_eq h4 hu ⟨s, hs⟩ hus
        obtain ⟨j, hj⟩ := exists_memberFace_eq h4 hu ⟨r, hr⟩ hur
        have hg : memberPartner h4 h2 (⟨s, hs⟩, i) = (⟨r, hr⟩, j) :=
          ((existsUnique_memberFace h4 h2 _).choose_spec.2 _
            ⟨fun h ↦ hsr' (congrArg (·.1.1) h).symm, hj.trans hi.symm⟩).symm
        refine Relation.EqvGen.rel _ _ ⟨i, ?_, ?_, fun v ↦ ?_⟩
        · show z.1 i = 0
          rw [← memberPoint_vertex (h4 := h4) ⟨s, hs⟩ z.1 i]
          refine (congrFun hzy _).trans (hc _ fun hic ↦ ?_)
          exact (mem_memberFace (f := ((⟨s, hs⟩ : ↥Q), i))).1 (hi.symm ▸ hcu hic) rfl
        · exact (congrArg Prod.fst hg).symm
        · show x.1 (memberMap h4 h2 (⟨s, hs⟩, i) v) = z.1 v
          rw [← memberPoint_vertex (h4 := h4) ⟨r, hr⟩ x.1,
            ← memberPoint_vertex (h4 := h4) ⟨s, hs⟩ z.1]
          refine (congrFun h _).trans (Eq.trans ?_ (congrFun hzy _).symm)
          by_cases hv : v = i
          · subst hv
            rw [hc, hc]
            · exact fun hc' ↦
                (mem_memberFace (f := ((⟨s, hs⟩ : ↥Q), v))).1 (hi.symm ▸ hcu hc') rfl
            · intro hc'
              rw [show memberMap h4 h2 (⟨s, hs⟩, v) v = j by simp [memberMap, hg]] at hc'
              exact (mem_memberFace (f := ((⟨r, hr⟩ : ↥Q), j))).1 (hj.symm ▸ hcu hc') rfl
          · have := memberVertex_memberMap (h4 := h4) h2 (f := ((⟨s, hs⟩ : ↥Q), i)) hv
            rw [show (memberPartner h4 h2 (⟨s, hs⟩, i)).1 = ⟨r, hr⟩ from congrArg Prod.fst hg]
              at this
            rw [this]
    exact main q₁.1 (hconn c hcne q₀.1 q₀.2 hc₀ q₁.1 q₁.2 hc₁) q₁.2 hc₁ x₁ hx₁ heq.symm
  let F : (ofTetrahedra h4 h2 I).GluedSpace → truncatedSimplices Q I :=
    Quot.lift (fun p ↦ ⟨φ p, hmem p⟩) fun p p' h ↦ Subtype.ext (hrel p p' h)
  have hφ : Continuous φ := continuous_pi fun w ↦ by
    refine (continuous_sigma (fun q ↦ ?_) :
      Continuous fun p : Σ _ : ↥Q, stdSimplex ℝ (Fin 4) ↦ memberPoint h4 p.1 p.2.1 w).comp
        continuous_subtype_val
    by_cases h : w ∈ q.1
    · simp only [memberPoint, h, dite_true]
      exact (continuous_apply (A := fun _ : Fin 4 ↦ ℝ)
        ((memberVertex h4 q).symm ⟨w, h⟩)).comp continuous_subtype_val
    · simp only [memberPoint, h, dite_false]; fun_prop
  have hF : Continuous F := continuous_quot_lift _ (hφ.subtype_mk _)
  have hbij : Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨p⟩ ⟨p'⟩ h
      exact Quot.eqvGen_sound (hstep p p' (congrArg Subtype.val h))
    · rintro ⟨y, ⟨q, hq, hy0, hy, hy1⟩, hyI⟩
      refine ⟨Quot.mk _ ⟨⟨(⟨q, hq⟩ : ↥Q), ⟨fun v ↦ y (memberVertex h4 ⟨q, hq⟩ v),
        fun v ↦ hy _, ?_⟩⟩, fun v hv ↦ hyI _ hv⟩, Subtype.ext (funext fun w ↦ ?_)⟩
      · rw [← hy1, ← Finset.sum_coe_sort q]
        exact Fintype.sum_equiv (memberVertex h4 ⟨q, hq⟩) _ _ fun v ↦ rfl
      · by_cases hw : w ∈ q <;> simp [F, φ, memberPoint, hw, hy0 w]
  have := (ofTetrahedra h4 h2 I).compactSpace_gluedSpace
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij) hF, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨p, rfl, v, hv, hpv⟩, rfl⟩
    exact ⟨memberVertex h4 p.1.1 v, hv, by
      show φ p _ = _
      rw [← hpv]
      exact memberPoint_vertex _ _ _⟩
  · rintro ⟨w, hw, hx⟩
    obtain ⟨y, rfl⟩ := hbij.2 x
    induction y using Quot.inductionOn with
    | h p =>
      have hwq : w ∈ p.1.1.1 := by
        by_contra h
        have : φ p w = 0 := dif_neg h
        norm_num [F, this] at hx
      refine ⟨_, ⟨p, rfl, (memberVertex h4 p.1.1).symm ⟨w, hwq⟩, ?_, ?_⟩, rfl⟩
      · show I (memberVertex h4 p.1.1 _)
        rwa [Equiv.apply_symm_apply]
      · exact (dif_pos hwq).symm.trans hx

end TetrahedralGluing

end Canon

end
