/-
The five tetrahedra of the boundary of the 4-simplex glue to the 3-sphere.
-/
import Canon.Lemmas.SpineCalculus.Pentachoron.Basic

/-!
# The boundary of the 4-simplex as a triangulation of the 3-sphere

A point of the sphere determines the five weights of any point of a tetrahedron over it, so the
five glued tetrahedra map bijectively onto the sphere.  The vertices of the triangulation are the
five labels and its edges are their ten pairs.

## Main results

* `SpineCalculus.Pentachoron.toSphere_eq_iff`: two points have one image exactly if their weights
  agree.
* `SpineCalculus.Pentachoron.tri`: the triangulation.
* `SpineCalculus.Pentachoron.corner_eq_iff`, `edge_eq_iff`, `card_vertex`: its vertices and edges.
-/

noncomputable section

open TuraevViro QuantumHyperbolic

namespace SpineCalculus.Pentachoron

open DoubledSphere (S3 least)

/-- The weights of a coned point: a fourth of the weight of the barycentre goes to each vertex. -/
theorem coned_apply (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    (coned i x).1 a = weights i x a.castSucc + weights i x 4 / 4 := rfl

/-- A weight is found at its place in the tetrahedron. -/
theorem apply_place (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) {v : Fin 5} (h : v ≠ i) :
    x.1 (place i v) = weights i x v := by
  rw [← weights_succAbove i x (place i v), succAbove_place i v h]

/-- In a small tetrahedron the least weight in the coned one is the weight of its barycentre. -/
theorem least_coned {i : Fin 5} (hi : i ≠ 4) (x : stdSimplex ℝ (Fin 4)) :
    least (coned i x).1 = weights i x 4 / 4 := by
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (show i ≠ Fin.last 4 from hi)
  refine le_antisymm ((DoubledSphere.least_le _ a).trans_eq ?_) ?_
  · rw [coned_apply, weights_self, zero_add]
  · obtain ⟨b, hb⟩ := DoubledSphere.exists_least_eq (coned a.castSucc x).1
    rw [hb, coned_apply]
    linarith [weights_nonneg a.castSucc x b.castSucc]

/-- The weight of the barycentre from the coned point. -/
theorem weights_four (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) :
    weights i x 4 = if i = 4 then 0 else 4 * least (coned i x).1 := by
  split_ifs with h
  · rw [h, weights_self]
  · rw [least_coned h]; ring

/-- Two points have one image in the sphere exactly if their five weights agree. -/
theorem toSphere_eq_iff {i i' : Fin 5} {x x' : stdSimplex ℝ (Fin 4)} :
    toSphere i x = toSphere i' x' ↔ weights i x = weights i' x' := by
  constructor
  · intro h
    obtain ⟨hy, ht⟩ := DoubledSphere.eq_of_toSphere_eq h
    have h4 : weights i x 4 = weights i' x' 4 := by
      rw [weights_four, weights_four, hy]
      rcases ht with ht | ⟨a, ha⟩
      · rw [decide_eq_decide, not_iff_not] at ht
        simp only [ht]
      · rw [hy] at ha
        have hl : least (coned i' x').1 = 0 := by
          refine le_antisymm (ha ▸ DoubledSphere.least_le _ a) ?_
          obtain ⟨b, hb⟩ := DoubledSphere.exists_least_eq (coned i' x').1
          exact hb ▸ (coned i' x').2.1 b
        simp only [hl, mul_zero, ite_self]
    funext v
    induction v using Fin.lastCases with
    | last => exact h4
    | cast a =>
      have e := congrArg (fun y : stdSimplex ℝ (Fin 4) => y.1 a) hy
      simp only [coned_apply, h4] at e
      linarith
  · intro h
    have hy : coned i x = coned i' x' :=
      Subtype.ext (funext fun a => by rw [coned_apply, coned_apply, h])
    have key : ∀ {i i' : Fin 5} {x x' : stdSimplex ℝ (Fin 4)}, i ≠ 4 → i' = 4 →
        weights i x = weights i' x' → ∃ a, (coned i x).1 a = 0 := fun {i i' x x'} hi hi' h => by
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (show i ≠ Fin.last 4 from hi)
      refine ⟨a, ?_⟩
      rw [coned_apply, weights_self, h, hi', weights_self]
      norm_num
    unfold toSphere
    rw [← hy]
    by_cases hi : i = 4 <;> by_cases hi' : i' = 4
    · rw [hi, hi']
    · obtain ⟨a, ha⟩ := key hi' hi h.symm
      exact DoubledSphere.toSphere_eq_of_mem_face _ _ _ (a := a) (hy ▸ ha)
    · obtain ⟨a, ha⟩ := key hi hi' h
      exact DoubledSphere.toSphere_eq_of_mem_face _ _ _ (a := a) ha
    · rw [decide_eq_true hi, decide_eq_true hi']

/-- The weights are continuous in the point. -/
theorem continuous_weights (i v : Fin 5) : Continuous fun x => weights i x v := by
  rcases eq_or_ne v i with rfl | h
  · simp only [weights_self]; exact continuous_const
  · simp only [← apply_place i _ h]
    exact (continuous_apply _).comp continuous_subtype_val

/-- Each tetrahedron maps continuously to the sphere. -/
theorem continuous_toSphere (i : Fin 5) : Continuous (toSphere i) :=
  (DoubledSphere.continuous_toSphere _).comp (Continuous.subtype_mk
    (continuous_pi fun a : Fin 4 => (continuous_weights i a.castSucc).add
      ((continuous_weights i 4).div_const 4)) _)

/-- Every point of the sphere lies in one of the five tetrahedra. -/
theorem surjective_toSphere (w : S3) : ∃ i x, toSphere i x = w := by
  obtain ⟨t, y, rfl⟩ := DoubledSphere.surjective_toSphere w
  cases t
  · refine ⟨4, y, congrArg₂ DoubledSphere.toSphere (by decide)
      (Subtype.ext (funext fun a : Fin 4 => ?_))⟩
    rw [coned_apply, weights_self, show a.castSucc = (4 : Fin 5).succAbove a from
      (Fin.succAbove_last_apply a).symm, weights_succAbove]
    norm_num
  · obtain ⟨a, ha⟩ := DoubledSphere.exists_least_eq y.1
    set w : Fin 5 → ℝ := Fin.snoc (fun b => y.1 b - least y.1) (4 * least y.1)
    have hw : w a.castSucc = 0 := by simp [w, ha]
    have h4 : w (Fin.last 4) = 4 * least y.1 := Fin.snoc_last (n := 4) ..
    have hw0 : ∀ v, 0 ≤ w v := fun v => by
      induction v using Fin.lastCases with
      | last => rw [h4, ha]; linarith [y.2.1 a]
      | cast b => simpa [w] using DoubledSphere.least_le y.1 b
    have hs : ∑ k, w (a.castSucc.succAbove k) = 1 := by
      have h := Fin.sum_univ_succAbove w a.castSucc
      rw [hw, zero_add, Fin.sum_univ_castSucc, h4] at h
      rw [← h]
      simp [w, Finset.sum_sub_distrib, y.2.2]
    let x : stdSimplex ℝ (Fin 4) := ⟨w ∘ a.castSucc.succAbove, fun _ => hw0 _, hs⟩
    have hx : weights a.castSucc x = w := funext fun v => by
      rcases eq_or_ne v a.castSucc with rfl | hv
      · rw [weights_self, hw]
      · rw [← apply_place _ _ hv]
        exact congrArg w (succAbove_place _ _ hv)
    refine ⟨a.castSucc, x, congrArg₂ DoubledSphere.toSphere
      (decide_eq_true (Fin.castSucc_ne_last a)) (Subtype.ext (funext fun b => ?_))⟩
    rw [coned_apply, hx, show w 4 = 4 * least y.1 from h4]
    simp [w]

/-- The ideal vertices: none. -/
abbrev noIdeal : Fin 5 → Fin 4 → Prop := fun _ _ => False

/-- A point of one side of a face and the glued point of the other have equal weights. -/
theorem weights_glue (f : Pair) {x x' : stdSimplex ℝ (Fin 4)}
    (h0 : x.1 (place f.1.1 f.1.2) = 0) (he : x'.1 = x.1 ∘ (perm f).symm) :
    weights f.1.1 x = weights f.1.2 x' := by
  funext v
  rcases eq_or_ne v f.1.2 with rfl | hv
  · rw [weights_self, ← apply_place _ _ f.2.ne', h0]
  obtain ⟨b, hb⟩ := (perm f).surjective (place f.1.2 v)
  rw [← apply_place _ _ hv, he, Function.comp_apply, ← hb, Equiv.symm_apply_apply]
  rcases eq_or_ne b (place f.1.1 f.1.2) with rfl | hne
  · have e := congrArg f.1.2.succAbove hb
    rw [succAbove_place _ _ hv, show perm f (place f.1.1 f.1.2) = place f.1.2 f.1.1 from
      perm_apex f, succAbove_place _ _ f.2.ne] at e
    rw [← e, weights_self, h0]
  · have e := succAbove_perm f b hne
    rw [show (side (f, true)).1 = f.1.2 from rfl, hb, succAbove_place _ _ hv] at e
    rw [e]
    exact weights_succAbove ..

/-- The map of the glued space to the sphere. -/
def gluedToSphere : GluedSpace side perm noIdeal → S3 :=
  Quot.lift (fun p => toSphere p.1 ⟨p.2.1, p.2.2.1⟩) fun p q ⟨f, hp, h0, hq, he⟩ => by
    obtain ⟨i, x⟩ := p
    obtain ⟨j, x'⟩ := q
    obtain rfl : i = f.1.1 := hp
    obtain rfl : j = f.1.2 := hq
    exact toSphere_eq_iff.2 (weights_glue f h0 he)

/-- Two points with equal weights are glued. -/
theorem mk_eq_of_weights_eq {i i' : Fin 5} (x : truncatedTetrahedron (noIdeal i))
    (x' : truncatedTetrahedron (noIdeal i'))
    (h : weights i ⟨x.1, x.2.1⟩ = weights i' ⟨x'.1, x'.2.1⟩) :
    Quot.mk (GlueStep side perm noIdeal) ⟨i, x⟩ = Quot.mk _ ⟨i', x'⟩ := by
  have key : ∀ {i i' : Fin 5} (x : truncatedTetrahedron (noIdeal i))
      (x' : truncatedTetrahedron (noIdeal i')), i < i' →
      weights i ⟨x.1, x.2.1⟩ = weights i' ⟨x'.1, x'.2.1⟩ →
      Quot.mk (GlueStep side perm noIdeal) ⟨i, x⟩ = Quot.mk _ ⟨i', x'⟩ := by
    intro i i' x x' hlt h
    refine Quot.sound ⟨⟨(i, i'), hlt⟩, rfl, ?_, rfl, funext fun c => ?_⟩
    · rw [show (x.1 : Fin 4 → ℝ) (side (⟨(i, i'), hlt⟩, false)).2 = weights i ⟨x.1, x.2.1⟩ i' from
        apply_place i ⟨x.1, x.2.1⟩ hlt.ne', h, weights_self]
    obtain ⟨b, rfl⟩ := (perm ⟨(i, i'), hlt⟩).surjective c
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine (weights_succAbove i' ⟨x'.1, x'.2.1⟩ _).symm.trans ?_
    rw [← h]
    rcases eq_or_ne b (place i i') with rfl | hne
    · rw [show perm ⟨(i, i'), hlt⟩ (place i i') = place i' i from perm_apex ⟨(i, i'), hlt⟩,
        succAbove_place _ _ hlt.ne, weights_self]
      exact (weights_self i' ⟨x'.1, x'.2.1⟩).symm.trans ((congrFun h i').symm.trans
        (apply_place i ⟨x.1, x.2.1⟩ hlt.ne').symm)
    · rw [show i'.succAbove (perm ⟨(i, i'), hlt⟩ b) = i.succAbove b from
        succAbove_perm ⟨(i, i'), hlt⟩ b hne]
      exact weights_succAbove ..
  rcases lt_trichotomy i i' with hlt | rfl | hlt
  · exact key x x' hlt h
  · have : x = x' := Subtype.ext (funext fun k =>
      (weights_succAbove i ⟨x.1, x.2.1⟩ k).symm.trans
        ((congrFun h _).trans (weights_succAbove i ⟨x'.1, x'.2.1⟩ k)))
    rw [this]
  · exact (key x' x hlt h.symm).symm

/-- The glued space maps injectively to the sphere. -/
theorem injective_gluedToSphere : Function.Injective gluedToSphere := by
  rintro ⟨i, x⟩ ⟨i', x'⟩ h
  exact mk_eq_of_weights_eq x x' (toSphere_eq_iff.1 h)

/-- The glued space maps onto the sphere. -/
theorem surjective_gluedToSphere : Function.Surjective gluedToSphere := fun w => by
  obtain ⟨i, x, rfl⟩ := surjective_toSphere w
  exact ⟨Quot.mk _ ⟨i, ⟨x.1, x.2, fun _ h => h.elim⟩⟩, rfl⟩

/-- The glued space maps continuously to the sphere. -/
theorem continuous_gluedToSphere : Continuous gluedToSphere :=
  continuous_quot_lift _ (continuous_sigma fun i =>
    (continuous_toSphere i).comp (continuous_subtype_val.subtype_mk _))

/-- The glued space is compact. -/
theorem compactSpace_glued : CompactSpace (GluedSpace side perm noIdeal) := by
  have : ∀ i : Fin 5, CompactSpace (truncatedTetrahedron (noIdeal i)) := fun i => by
    rw [← isCompact_iff_compactSpace]
    convert isCompact_stdSimplex ℝ (Fin 4) using 1
    exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, fun _ h => h.elim⟩⟩
  exact Quot.compactSpace

/-- The five tetrahedra glue to the sphere. -/
def sphereHomeomorph : GluedSpace side perm noIdeal ≃ₜ S3 :=
  have := compactSpace_glued
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective gluedToSphere ⟨injective_gluedToSphere, surjective_gluedToSphere⟩)
    continuous_gluedToSphere

/-- The triangulation of the sphere by the boundary of the 4-simplex. -/
def tri : GluedTetrahedra S3 where
  Tet := Fin 5
  Face := Pair
  side := side
  perm := perm
  perm_apex := perm_apex
  ideal := noIdeal
  ideal_perm _ _ _ := Iff.rfl
  homeo := sphereHomeomorph

/-- No vertex is ideal. -/
theorem not_ideal : ∀ t a, ¬ tri.ideal t a := fun _ _ => id

/-- The points of the triangulation are given by the maps of the five tetrahedra. -/
theorem point_tri (t : Fin 5) (x : stdSimplex ℝ (Fin 4)) :
    point tri not_ideal t x = toSphere t x := rfl

/-- A vertex has the weight of its label alone. -/
theorem weights_single (i : Fin 5) (a : Fin 4) :
    weights i ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ = Pi.single (i.succAbove a) 1 := by
  funext v
  rcases eq_or_ne v i with rfl | h
  · rw [weights_self, Pi.single_eq_of_ne (Fin.succAbove_ne v a).symm]
  · rw [← succAbove_place i v h, weights_succAbove]
    simp [Pi.single_apply]

/-- Two vertices are one point exactly if they have one label. -/
theorem corner_eq_iff {t t' : Fin 5} {a a' : Fin 4} :
    corner tri not_ideal t a = corner tri not_ideal t' a' ↔ t.succAbove a = t'.succAbove a' := by
  refine (toSphere_eq_iff (i := t) (i' := t')).trans ?_
  rw [weights_single, weights_single]
  exact ⟨fun h => by
    by_contra hne
    simpa [hne] using congrFun h (t.succAbove a), fun h => by rw [h]⟩

/-- The labels of the ends of an edge of a tetrahedron. -/
def edgeLabels (t : Fin 5) (s : TetEdge) : Finset (Fin 5) := s.1.image t.succAbove

/-- Two edges of tetrahedra are one edge exactly if they have the same ends. -/
theorem edge_eq_iff {t t' : Fin 5} {s s' : TetEdge} :
    tri.edge t s = tri.edge t' s' ↔ edgeLabels t s = edgeLabels t' s' := by
  constructor
  · intro h
    refine QuotInvariant.apply_eq_of_mk_eq (f := fun x : Fin 5 × TetEdge => edgeLabels x.1 x.2)
      ?_ h
    rintro ⟨t, s⟩ ⟨u, r⟩ ⟨f, (hx : t = f.1.1), (ha : _ ∉ s.1), (hy : u = f.1.2), he⟩
    subst hx hy
    change r.1 = s.1.image (perm f) at he
    simp only [edgeLabels, he, Finset.image_image]
    exact Finset.image_congr fun b hb => (succAbove_perm f b fun e => ha (e ▸ hb)).symm
  · suffices key : ∀ {t t' : Fin 5} {s s' : TetEdge}, t < t' → edgeLabels t s = edgeLabels t' s' →
        tri.edge t s = tri.edge t' s' by
      intro h
      rcases lt_trichotomy t t' with hlt | rfl | hlt
      · exact key hlt h
      · rw [show s = s' from Subtype.ext
          (Finset.image_injective Fin.succAbove_right_injective h)]
      · exact (key hlt h.symm).symm
    intro t t' s s' hlt h
    have hav : ∀ (t : Fin 5) (s : TetEdge), t ∉ edgeLabels t s := fun t s e => by
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 e
      exact Fin.succAbove_ne t b hb
    have hn : place t t' ∉ s.1 := fun e => by
      have hm : t' ∈ edgeLabels t s := Finset.mem_image.2 ⟨_, e, succAbove_place t t' hlt.ne'⟩
      exact hav t' s' (h ▸ hm)
    refine Quot.sound ⟨⟨(t, t'), hlt⟩, rfl, hn, rfl, ?_⟩
    refine Finset.image_injective Fin.succAbove_right_injective (h.symm.trans ?_)
    change s.1.image t.succAbove = (s.1.image (perm ⟨(t, t'), hlt⟩)).image t'.succAbove
    rw [Finset.image_image]
    exact Finset.image_congr fun b hb =>
      (succAbove_perm ⟨(t, t'), hlt⟩ b fun e => hn (by subst e; exact hb)).symm

/-- The triangulation has five vertices. -/
theorem card_vertex : Nat.card tri.Vertex = 5 := by
  let lab : tri.Vertex → Fin 5 :=
      Quot.lift (fun x => Fin.succAbove (x.1.1 : Fin 5) x.1.2) fun x y h => by
    obtain ⟨⟨t, a⟩, _⟩ := x
    obtain ⟨⟨u, b⟩, _⟩ := y
    obtain ⟨f, (ht : t = f.1.1), (ha : a ≠ _), he⟩ := h
    obtain ⟨(hu : u = f.1.2), (hb : b = perm f a)⟩ := Prod.ext_iff.1 he
    subst ht hu hb
    exact (succAbove_perm f a ha).symm
  have hinj : Function.Injective lab := by
    rintro ⟨⟨(t : Fin 5), a⟩, _⟩ ⟨⟨(u : Fin 5), b⟩, _⟩ (h : t.succAbove a = u.succAbove b)
    have key : ∀ {t u : Fin 5} {a b : Fin 4}, t < u → t.succAbove a = u.succAbove b →
        ∃ f : Pair, t = f.1.1 ∧ a ≠ place t u ∧ f.1.2 = u ∧ b = perm f a := by
      decide
    rcases lt_trichotomy t u with hlt | heq | hlt
    · obtain ⟨f, ht, ha, hu, hb⟩ := key hlt h
      exact Quot.sound ⟨f, ht, by subst ht hu; exact ha, Prod.ext hu.symm hb⟩
    · subst heq
      obtain rfl : a = b := Fin.succAbove_right_injective h
      rfl
    · obtain ⟨f, ht, ha, hu, hb⟩ := key hlt h.symm
      exact (Quot.sound ⟨f, ht, by subst ht hu; exact ha, Prod.ext hu.symm hb⟩).symm
  have hsurj : Function.Surjective lab := fun v => by
    obtain ⟨i, hi⟩ := exists_ne v
    exact ⟨Quot.mk _ ⟨(i, place i v), id⟩, succAbove_place i v hi.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective lab ⟨hinj, hsurj⟩)).trans (Nat.card_fin 5)

end SpineCalculus.Pentachoron

end
