import Canon.Other.Proofs.Lemmas.Knot.SaddleSplice.Basic

/-!
# The two sides of a saddle in drawings

An arc without crossings lies inside one edge or one free circle. A drawing of the rejoined code
with the crossings at the same points shows a saddle over the disc once it puts the new arcs on
the sides of the band.

## Main definitions

* `LinkDiagram.Drawing.IsSaddleOver`.

## Main results

* `LinkDiagram.Drawing.exists_place`, `LinkDiagram.Drawing.IsEdge.exists_shift`;
* `LinkDiagram.Drawing.hasTwoArcsOver_of_arcs`;
* `Link.IsSplice.isSaddleOver`.
-/

noncomputable section

open Set Function

namespace Canon

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Two parameters less than a period apart at one point of a link are equal. -/
theorem Link.param_eq_of_abs_lt {L : Link} {i : Fin L.numComponents} {v w : ℝ}
    (he : L.curve i v = L.curve i w) (hvw : |v - w| < 1) : v = w := by
  obtain ⟨-, k, rfl⟩ := L.eq_imp _ _ _ _ he
  obtain rfl : k = 0 := by
    have : |(k : ℝ)| < 1 := by simpa using hvw
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simp

/-- A parameter less than a period from an interval, and not in it, gives no point of it. -/
theorem Link.not_mem_image_Icc {L : Link} {i : Fin L.numComponents} {α β u : ℝ}
    (h₁ : β < u + 1) (h₂ : u < α + 1) (h₃ : u < α ∨ β < u) :
    L.curve i u ∉ L.curve i '' Icc α β := by
  rintro ⟨v, hv, he⟩
  obtain rfl := Link.param_eq_of_abs_lt he (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  rcases h₃ with h | h <;> linarith [hv.1, hv.2]

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L K : Link} (V : D.Drawing L)

/-- The drawing `V'` of the code after a saddle shows it over the disc: the two crossing lists
agree outside, and both drawings have two arcs over it, at the ends and at the sides of the
band. -/
def IsSaddleOver {band : D.SaddleBand} (V' : (D.saddle band).Drawing K) (centre : ℝ × ℝ)
    (radius : ℝ) : Prop :=
  (∀ c, V.crossingPoint c ∉ roundDisc centre radius ∧
      V'.crossingPoint c ∉ roundDisc centre radius) ∧
    V.AgreesOutside V' (openRoundDisc centre radius) ∅ ∅ (fun c => c)
      (fun k => band.point (.inr k)) ∧
    V.HasTwoArcsOver centre radius band.ends.1 band.ends.2 ∧
    V'.HasTwoArcsOver centre radius band.newEnds.1 band.newEnds.2

/-- No parameter of a free circle is a double point. -/
theorem not_isDoublePoint_free (k : Fin D.numFreeCircles) (u : ℝ) :
    ¬ L.IsDoublePoint ((V.freeCircle k).1, u) := fun hd => by
  obtain ⟨z, hz⟩ := V.exists_strand_of_isDoublePoint hd
  exact (V.freeCircle k).2 z (L.eq_imp _ _ _ _ hz).1

/-- A point on the component of a free circle lies on the free circle. -/
theorem liesOn_free {k : Fin D.numFreeCircles} {p : Fin L.numComponents × ℝ}
    (h : L.curve p.1 p.2 ∈ range (L.curve (V.freeCircle k).1)) : V.LiesOn (.inr k) p :=
  let ⟨_, hv⟩ := h
  (L.eq_imp _ _ _ _ hv).1.symm

/-- An edge is given by its strand up to a whole number of turns. -/
theorem IsEdge.exists_shift {V : D.Drawing L} {z z' y' : Fin D.numCrossings × Bool}
    {i j : Fin L.numComponents} {s t s₂ t₂ : ℝ} (h : V.IsEdge z z' i s t)
    (h₂ : V.IsEdge z y' j s₂ t₂) : j = i ∧ y' = z' ∧ ∃ k : ℤ, s₂ = s + k ∧ t₂ = t + k := by
  obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ (h.start.trans h₂.start.symm)
  have hy : y' = z' := inSlot_injective (h₂.edge_eq.symm.trans h.edge_eq)
  refine ⟨rfl, hy, k, hk, ?_⟩
  subst hy
  rcases lt_trichotomy t₂ (t + k) with hlt | heq | hgt
  · exact absurd (V.isDoublePoint_of_curve_eq (i := i) (u := t₂ - k) (z := y')
      (by rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int, h₂.finish]))
      (h.clear _ ⟨by linarith [h₂.lt], by linarith⟩)
  · exact heq
  · exact absurd (V.isDoublePoint_of_curve_eq (i := i) (u := t + k) (z := y')
      (by rw [L.curve_add_int, h.finish])) (h₂.clear _ ⟨by linarith [h.lt], hgt⟩)

/-- The inner part of an edge meets no other edge. -/
theorem IsEdge.not_mem_of_ne {V : D.Drawing L} {z z' y y' : Fin D.numCrossings × Bool}
    {i j : Fin L.numComponents} {s t s₂ t₂ α β : ℝ} (h : V.IsEdge z z' i s t)
    (hα : s < α) (hβ : β < t) (h₂ : V.IsEdge y y' j s₂ t₂) (hne : y ≠ z) {u : ℝ}
    (hu : u ∈ Ioo s₂ t₂) : L.curve j u ∉ L.curve i '' Icc α β := by
  rintro ⟨v, hv, he⟩
  exact hne (h.strand_eq h₂ ⟨hα.trans_le hv.1, hv.2.trans_lt hβ⟩ hu he).1.symm

/-- An edge meets no free circle. -/
theorem IsEdge.not_mem_free {V : D.Drawing L} {z z' : Fin D.numCrossings × Bool}
    {i : Fin L.numComponents} {s t : ℝ} (h : V.IsEdge z z' i s t) (u : ℝ)
    (k : Fin D.numFreeCircles) : L.curve i u ∉ range (L.curve (V.freeCircle k).1) :=
  fun ⟨_, hv⟩ => h.freeCircle_ne k (L.eq_imp _ _ _ _ hv).1

/-- An arc without crossings is inside one edge or on one free circle. -/
theorem exists_place {e x : EuclideanSpace ℝ (Fin 3)} {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : L.IsArc e x A) :
    (∃ z z' i s t α β, V.IsEdge z z' i s t ∧ s < α ∧ α < β ∧ β < t ∧ L.curve i α = e ∧
      L.curve i β = x ∧ L.curve i '' Icc α β = A) ∨
    ∃ k α β, α < β ∧ β < α + 1 ∧ L.curve (V.freeCircle k).1 α = e ∧
      L.curve (V.freeCircle k).1 β = x ∧ L.curve (V.freeCircle k).1 '' Icc α β = A := by
  obtain ⟨i, α, β, hαβ, hβ, he, hx, hA, hclear⟩ := hA
  rcases V.exists_piece (hclear α (left_mem_Icc.2 hαβ.le)) with
    ⟨z, z', s, t, hE, hs, ht⟩ | ⟨k, rfl⟩
  · refine Or.inl ⟨z, z', i, s, t, α, β, hE, hs, hαβ, ?_, he, hx, hA⟩
    by_contra hle
    exact hclear t ⟨ht.le, not_lt.1 hle⟩ (V.isDoublePoint_of_curve_eq hE.finish)
  · exact Or.inr ⟨k, α, β, hαβ, hβ, he, hx, hA⟩

/-- A set that holds the crossings and the outer points of the edges and free circles holds all
outer points of the link. -/
theorem diff_subset_of_pieces {C S : Set (EuclideanSpace ℝ (Fin 3))}
    (hstart : ∀ z, L.curve (V.strand z).1 (V.strand z).2 ∈ S)
    (hedge : ∀ z z' i s t, V.IsEdge z z' i s t → ∀ u ∈ Ioo s t, L.curve i u ∉ C →
      L.curve i u ∈ S)
    (hfree : ∀ k u, L.curve (V.freeCircle k).1 u ∉ C → L.curve (V.freeCircle k).1 u ∈ S) :
    L.image \ C ⊆ S := by
  rintro y ⟨hy, hout⟩
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hy
  by_cases hd : L.IsDoublePoint (i, u)
  · obtain ⟨z, hz⟩ := V.exists_strand_of_isDoublePoint hd
    exact hz ▸ hstart z
  rcases V.exists_piece hd with ⟨z, z', s, t, hE, hu⟩ | ⟨k, rfl⟩
  exacts [hedge z z' i s t hE u hu hout, hfree k u hout]

/-- Two disjoint arcs that are all of the link over the closed disc and enter the open one are
two arcs over the disc at the places on which they lie. -/
theorem hasTwoArcsOver_of_arcs {centre : ℝ × ℝ} {radius : ℝ}
    {e x e' x' : EuclideanSpace ℝ (Fin 3)} {A A' : Set (EuclideanSpace ℝ (Fin 3))}
    (hinter : L.image ∩ cylinderOver (roundDisc centre radius) = A ∪ A') (hdisj : Disjoint A A')
    (hA : L.IsArc e x A) (hA' : L.IsArc e' x' A')
    (hin : ∀ y ∈ A, y ∈ cylinderOver (openRoundDisc centre radius) ∨ y = e ∨ y = x)
    (hin' : ∀ y ∈ A', y ∈ cylinderOver (openRoundDisc centre radius) ∨ y = e' ∨ y = x')
    {r r' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (hr : ∀ p, L.curve p.1 p.2 ∈ A → V.LiesOn r p)
    (hr' : ∀ p, L.curve p.1 p.2 ∈ A' → V.LiesOn r' p) :
    V.HasTwoArcsOver centre radius r r' := by
  set X := L.image ∩ cylinderOver (roundDisc centre radius)
  have hcl : ∀ {e x : R3} {A : Set R3}, L.IsArc e x A → IsClosed A ∧ IsPreconnected A := by
    rintro e x A ⟨i, s, t, -, -, -, -, rfl, -⟩
    exact ⟨(isCompact_Icc.image (L.smooth i).continuous).isClosed,
      isPreconnected_Icc.image _ (L.smooth i).continuous.continuousOn⟩
  have hsep : ∀ {S : Set R3}, IsPreconnected S → S ⊆ X → (S ∩ A).Nonempty → S ⊆ A := by
    intro S hS hSX ⟨y, hyS, hyA⟩
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hS A A' (hcl hA).1 (hcl hA').1
      (hSX.trans hinter.le) ?_).resolve_right fun h => Set.disjoint_left.1 hdisj hyA (h hyS)
    rw [hdisj.inter_eq, inter_empty]
  have hsep' : ∀ {S : Set R3}, IsPreconnected S → S ⊆ X → (S ∩ A').Nonempty → S ⊆ A' := by
    intro S hS hSX ⟨y, hyS, hyA⟩
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hS A A' (hcl hA).1 (hcl hA').1
      (hSX.trans hinter.le) ?_).resolve_left fun h => Set.disjoint_left.1 hdisj (h hyS) hyA
    rw [hdisj.inter_eq, inter_empty]
  have hmid : ∀ {e x : R3} {A : Set R3}, L.IsArc e x A →
      (∀ y ∈ A, y ∈ cylinderOver (openRoundDisc centre radius) ∨ y = e ∨ y = x) →
      (∀ {S : Set R3}, IsPreconnected S → S ⊆ X → (S ∩ A).Nonempty → S ⊆ A) → A ⊆ X →
      ∃ p : Fin L.numComponents × ℝ, L.curve p.1 p.2 ∈ A ∧
        L.shadow p.1 p.2 ∈ openRoundDisc centre radius ∧
        (∃ s, L.shadow p.1 s ∉ roundDisc centre radius) ∧
        connectedComponentIn X (L.curve p.1 p.2) = A := by
    intro e x A hA hin hsep hAX
    obtain ⟨i, s, t, hst, hlt, hs, ht, hAeq, -⟩ := id hA
    have hm : L.curve i ((s + t) / 2) ∈ A := hAeq ▸ ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
    refine ⟨(i, (s + t) / 2), hm, ?_, ?_, ?_⟩
    · rcases hin _ hm with h | h | h
      · exact h
      · have := Link.param_eq_of_abs_lt (h.trans hs.symm)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        linarith
      · have := Link.param_eq_of_abs_lt (h.trans ht.symm)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        linarith
    · by_contra hall
      push Not at hall
      have hsub : range (L.curve i) ⊆ A := hsep (isPreconnected_range (L.smooth i).continuous)
        (range_subset_iff.2 fun v => ⟨mem_iUnion.2 ⟨i, v, rfl⟩, hall v⟩)
        ⟨_, mem_range_self ((s + t) / 2), hm⟩
      obtain ⟨v, hv, he⟩ := hAeq.superset (hsub (mem_range_self ((t + (s + 1)) / 2)))
      have := Link.param_eq_of_abs_lt he
        (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      linarith [hv.2]
    · refine subset_antisymm (hsep isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) ⟨_, mem_connectedComponentIn (hAX hm), hm⟩) ?_
      exact (hcl hA).2.subset_connectedComponentIn hm hAX
  obtain ⟨p, hp, hpU, hpo, hpC⟩ := hmid hA hin hsep (hinter ▸ subset_union_left)
  obtain ⟨q, hq, hqU, hqo, hqC⟩ := hmid hA' hin' hsep' (hinter ▸ subset_union_right)
  refine ⟨p, q, hr p hp, hr' q hq, hpU, hqU, hpo, hqo, ?_, ?_⟩
  · rw [hpC, hqC]
    exact fun h => Set.disjoint_left.1 hdisj hp (h ▸ hp)
  · rw [hpC, hqC]
    exact hinter.le

end LinkDiagram.Drawing

namespace Link.IsSplice

variable {L K : Link} {centre : ℝ × ℝ} {radius : ℝ} {e₁ x₁ e₂ x₂ : R3} {A₁ A₂ B₁ B₂ : Set R3}
  (h : IsSplice L K centre radius e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂)
include h

/-- Over the open disc there is nothing but the two arcs, so what avoids them stays outside. -/
theorem exists_run_of_avoids {i : Fin L.numComponents} {p q : ℝ} (hpq : p < q)
    (hclear : ∀ u ∈ Ioo p q, ¬ L.IsDoublePoint (i, u))
    (havoid : ∀ u ∈ Ioo p q, L.curve i u ∉ A₁ ∪ A₂) :
    K.IsRun (L.curve i p) (L.curve i q) (L.curve i '' Icc p q) := by
  refine h.exists_run hpq hclear fun u hu => ?_
  have hcl : IsClosed (L.curve i ⁻¹' (cylinderOver (openRoundDisc centre radius))ᶜ) := by
    refine IsClosed.preimage (L.smooth i).continuous (IsOpen.isClosed_compl ?_)
    simp only [cylinderOver, openRoundDisc, mem_ofPred_eq]
    exact isOpen_lt (by fun_prop) continuous_const
  have hsub : Ioo p q ⊆ L.curve i ⁻¹' (cylinderOver (openRoundDisc centre radius))ᶜ :=
    fun v hv hin => havoid v hv
      ((h.mem_arc (mem_iUnion.2 ⟨i, v, rfl⟩) hin).imp (fun e => e.1) fun e => e.1)
  exact hcl.closure_subset_iff.2 hsub (closure_Ioo hpq.ne ▸ hu)

/-- An outer point of the first arc is one of its ends. -/
theorem eq_end_of_mem {y : R3} (hy : y ∈ A₁)
    (hout : y ∉ cylinderOver (openRoundDisc centre radius)) : y = e₁ ∨ y = x₁ :=
  (h.innerA₁ y hy).resolve_left hout

/-- An outer parameter of the component of the first arc is not strictly inside it. -/
theorem le_or_le_of_diff {i : Fin L.numComponents} {α β u : ℝ} (hA : L.curve i '' Icc α β = A₁)
    (hα : L.curve i α = e₁) (hβ : L.curve i β = x₁) (hlt : β < α + 1)
    (hout : L.curve i u ∉ cylinderOver (openRoundDisc centre radius)) : u ≤ α ∨ β ≤ u := by
  by_contra hu
  push Not at hu
  rcases h.eq_end_of_mem (hA ▸ ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩) hout with e | e
  · linarith [Link.param_eq_of_abs_lt (e.trans hα.symm) (abs_lt.2 ⟨by linarith, by linarith⟩)]
  · linarith [Link.param_eq_of_abs_lt (e.trans hβ.symm) (abs_lt.2 ⟨by linarith, by linarith⟩)]

/-- An edge without either arc is a run of the second link. -/
theorem exists_run_edge {D : LinkDiagram} {V : D.Drawing L} {z z' : Fin D.numCrossings × Bool}
    {i : Fin L.numComponents} {s t : ℝ} (hE : V.IsEdge z z' i s t)
    (havoid : ∀ u ∈ Ioo s t, L.curve i u ∉ A₁ ∪ A₂) :
    K.IsRun (L.curve (V.strand z).1 (V.strand z).2) (L.curve (V.strand z').1 (V.strand z').2)
      (L.curve i '' Icc s t) :=
  hE.start ▸ hE.finish ▸ h.exists_run_of_avoids hE.lt hE.clear havoid

/-- A point of both links over the closed disc is on an arc of the first. -/
theorem mem_arc_of_mem {y : R3} (hy : y ∈ B₁ ∪ B₂) (hyL : y ∈ L.image) : y ∈ A₁ ∪ A₂ :=
  h.interA.subset ⟨hyL, (h.interB.superset hy).2⟩

/-- The second link has no crossing on its arcs. -/
theorem not_isDoublePoint_of_mem {y : R3} (hy : y ∈ B₁ ∪ B₂) {j : Fin K.numComponents} {v : ℝ}
    (hv : K.curve j v = y) : ¬ K.IsDoublePoint (j, v) :=
  h.not_isDoublePoint' (hv ▸ (h.interB.superset hy).2)

/-- An outer point without a crossing of the first link has none in the second. -/
theorem not_isDoublePoint_of_diff {i : Fin L.numComponents} {u : ℝ}
    (hu : L.curve i u ∉ cylinderOver (openRoundDisc centre radius))
    (hd : ¬ L.IsDoublePoint (i, u)) {j : Fin K.numComponents} {v : ℝ}
    (hv : K.curve j v = L.curve i u) : ¬ K.IsDoublePoint (j, v) :=
  fun hd' => hd ((Link.isDoublePoint_iff_of_diff_eq (U := openRoundDisc centre radius) h.same
    (show L.shadow i u ∉ openRoundDisc centre radius from hu) hv).1 hd')

/-- A free circle without either arc is a loop of the second link. -/
theorem exists_loop {D : LinkDiagram} (V : D.Drawing L) (k : Fin D.numFreeCircles)
    (havoid : ∀ u, L.curve (V.freeCircle k).1 u ∉ A₁ ∪ A₂) :
    K.IsRun (L.curve (V.freeCircle k).1 0) (L.curve (V.freeCircle k).1 0)
        (range (L.curve (V.freeCircle k).1)) ∧
      L.curve (V.freeCircle k).1 0 ∉ cylinderOver (openRoundDisc centre radius) ∧
      ∀ j v, K.curve j v = L.curve (V.freeCircle k).1 0 → ¬ K.IsDoublePoint (j, v) := by
  have hout : L.curve (V.freeCircle k).1 0 ∉ cylinderOver (openRoundDisc centre radius) :=
    fun hin => havoid 0
      ((h.mem_arc (mem_iUnion.2 ⟨_, 0, rfl⟩) hin).imp (fun e => e.1) fun e => e.1)
  refine ⟨?_, hout, fun _ _ e => h.not_isDoublePoint_of_diff hout
    (V.not_isDoublePoint_free k 0) e⟩
  have hr := h.exists_run_of_avoids (i := (V.freeCircle k).1) (p := 0) (q := 0 + 1) (by norm_num)
    (fun u _ => V.not_isDoublePoint_free k u) fun u _ => havoid u
  rwa [(L.periodic _).image_Icc one_pos 0, L.periodic _ 0] at hr

/-- An edge that carries the first arc and avoids the second gives a run up to the arc and one
from it, and these hold its outer points. -/
theorem exists_runs_of_edge {D : LinkDiagram} {V : D.Drawing L}
    {z z' : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {s t α β : ℝ}
    (hE : V.IsEdge z z' i s t) (hs : s < α) (hαβ : α < β) (ht : β < t) (he : L.curve i α = e₁)
    (hx : L.curve i β = x₁) (hA : L.curve i '' Icc α β = A₁)
    (havoid : ∀ u ∈ Ioo s t, L.curve i u ∉ A₂) :
    K.IsRun (L.curve (V.strand z).1 (V.strand z).2) e₁ (L.curve i '' Icc s α) ∧
      K.IsRun x₁ (L.curve (V.strand z').1 (V.strand z').2) (L.curve i '' Icc β t) ∧
      ∀ y j s' t', V.IsEdge z y j s' t' → ∀ v ∈ Ioo s' t',
        L.curve j v ∉ cylinderOver (openRoundDisc centre radius) →
        L.curve j v ∈ L.curve i '' Icc s α ∪ L.curve i '' Icc β t := by
  have hle := hE.le
  refine ⟨hE.start ▸ he ▸ h.exists_run_of_avoids hs
    (fun v hv => hE.clear v ⟨hv.1, by linarith [hv.2]⟩) (fun v hv => ?_),
    hE.finish ▸ hx ▸ h.exists_run_of_avoids ht
    (fun v hv => hE.clear v ⟨by linarith [hv.1], hv.2⟩) (fun v hv => ?_), ?_⟩
  · rintro (hm | hm)
    · exact Link.not_mem_image_Icc (by linarith [hv.1]) (by linarith [hv.2]) (.inl hv.2) (hA ▸ hm)
    · exact havoid v ⟨hv.1, by linarith [hv.2]⟩ hm
  · rintro (hm | hm)
    · exact Link.not_mem_image_Icc (by linarith [hv.1]) (by linarith [hv.2]) (.inr hv.1) (hA ▸ hm)
    · exact havoid v ⟨by linarith [hv.1], hv.2⟩ hm
  · intro y j s' t' hE' v hv hout
    obtain ⟨rfl, -, k, rfl, rfl⟩ := hE.exists_shift hE'
    have hsh : L.curve j v = L.curve j (v - k) := by
      rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
    rw [hsh] at hout ⊢
    exact (h.le_or_le_of_diff hA he hx (by linarith) hout).imp
      (fun e => ⟨v - k, ⟨by linarith [hv.1], e⟩, rfl⟩)
      fun e => ⟨v - k, ⟨e, by linarith [hv.2]⟩, rfl⟩

/-- A drawing of the saddle with the crossings at the same points, with the free circles at outer
points of the old ones and with the arcs at the ends and sides of the band shows it over the
disc. -/
theorem isSaddleOver {D : LinkDiagram} (V : D.Drawing L) {band : D.SaddleBand}
    (W : (D.saddle band).Drawing K)
    (hW : ∀ c b, K.curve (W.strand (c, b)).1 (W.strand (c, b)).2 =
      L.curve (V.strand (c, b)).1 (V.strand (c, b)).2)
    (hfree : ∀ k, ∃ u, L.curve (V.freeCircle k).1 u ∉ cylinderOver (openRoundDisc centre radius) ∧
      ∃ p', W.LiesOn (band.point (.inr k)) p' ∧
        K.curve p'.1 p'.2 = L.curve (V.freeCircle k).1 u)
    (hA : V.HasTwoArcsOver centre radius band.ends.1 band.ends.2)
    (hB : W.HasTwoArcsOver centre radius band.newEnds.1 band.newEnds.2) :
    V.IsSaddleOver W centre radius := by
  have hpt : ∀ c, W.crossingPoint c = V.crossingPoint c := fun c => by
    simp only [LinkDiagram.Drawing.crossingPoint, shadow]
    exact congrArg (fun y : R3 => (y 0, y 1)) (hW c true)
  have hout : ∀ c, V.crossingPoint c ∉ roundDisc centre radius := fun c hc =>
    h.not_isDoublePoint (i := (V.strand (c, true)).1) (u := (V.strand (c, true)).2) hc
      ((V.mem_range _).1 ⟨_, rfl⟩).2
  have hcl : closure (openRoundDisc centre radius) ⊆ roundDisc centre radius :=
    closure_minimal (fun y hy => by
      simp only [openRoundDisc, roundDisc, mem_ofPred_eq] at hy ⊢
      exact hy.le) (isClosed_le (by fun_prop) continuous_const)
  refine ⟨fun c => ⟨hout c, fun hc => hout c (Eq.mp (congrArg (· ∈ _) (hpt c)) hc)⟩,
    ⟨fun c _ => ⟨Finset.notMem_empty _, fun hc => hout c (hcl hc), hpt c⟩, by simp, by simp,
      fun k => ?_, h.same⟩, hA, hB⟩
  obtain ⟨u, hu, p', hp', he⟩ := hfree k
  exact ⟨((V.freeCircle k).1, u), p', rfl, hp', hu, he.symm⟩

end Link.IsSplice

end Canon
