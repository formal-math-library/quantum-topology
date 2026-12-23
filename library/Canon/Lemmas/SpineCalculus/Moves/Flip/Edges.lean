/-
The edges after a bistellar flip, as sets of points.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.QuasiRegular
import Canon.Lemmas.SpineCalculus.Moves.CarrierEdges

/-!
# Edges after a flip

An edge is told by its set of points. An edge of the patch with a name outside `P` besides those
of its two ends lies on an outer side and is the same set of points after the flip; the other edges
of the patch are removed. An edge of the new tetrahedra whose ends take up all of `P` is new: its
middle lies inside a face or a tetrahedron of the old triangulation.

## Main results

* `SpineCalculus.edgeSet_injective`: an edge is told by its points.
* `SpineCalculus.Flip.Patch.edgeSet_flipped_inr`: the surviving edges of a patch.
* `SpineCalculus.Flip.Patch.exists_edgeSet_flipped_eq`: an edge that is not removed survives.
* `SpineCalculus.Flip.Patch.edgeSet_flipped_ne`: the new edges.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The points of an edge, read in any tetrahedron that contains it. -/
theorem edgeSet_edgeOf (hI : ∀ t a, ¬ T.ideal t a) {t : T.Tet} {a b : Fin 4} (hab : a ≠ b) :
    T.edgeSet (edgeOf T t a b) =
      point T hI t '' {x | ∀ c, c ≠ a → c ≠ b → (x : Fin 4 → ℝ) c = 0} := by
  let F : T.Tet × TetEdge → Set M := fun k =>
    point T hI k.1 '' {x | ∀ c ∉ k.2.1, (x : Fin 4 → ℝ) c = 0}
  have hF : ∀ k l, T.EdgeStep k l → F k = F l := by
    rintro ⟨u, s⟩ ⟨u', s'⟩ ⟨f, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h3
    have key : ∀ x : stdSimplex ℝ (Fin 4), (x : Fin 4 → ℝ) (T.side (f, false)).2 = 0 →
        point T hI (T.side (f, true)).1 (renamePoint (T.perm f) x) =
          point T hI (T.side (f, false)).1 x := fun x hx =>
      congrArg T.homeo (Quot.sound ⟨f, rfl, hx, rfl, rfl⟩).symm
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨renamePoint (T.perm f) x, fun c hc => hx _ fun h => hc ?_, key x (hx _ h2)⟩
      rw [h4]
      exact Finset.mem_image.2 ⟨_, h, (T.perm f).apply_symm_apply c⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hx : ∀ c ∉ s.1,
          (renamePoint (T.perm f).symm y : Fin 4 → ℝ) c = 0 := fun c hc => by
        show (y : Fin 4 → ℝ) ((T.perm f).symm.symm c) = 0
        rw [Equiv.symm_symm]
        refine hy _ ?_
        rw [h4, (T.perm f).injective.mem_finset_image]
        exact hc
      refine ⟨_, hx, (key _ (hx _ h2)).symm.trans ?_⟩
      rw [renamePoint_renamePoint]
      exact congrArg _ ((congrArg (renamePoint · y) (mul_inv_cancel (T.perm f))).trans
        (renamePoint_one y))
  have hpair : F (t, ⟨{a, b}, card_pair hab⟩) =
      point T hI t '' {x | ∀ c, c ≠ a → c ≠ b → (x : Fin 4 → ℝ) c = 0} := by
    simp only [F, mem_insert, mem_singleton, not_or, and_imp]
  rw [← hpair, edgeOf_eq hab]
  ext m
  constructor
  · rintro ⟨u, s, x, he, hx, rfl⟩
    exact (congrArg (Quot.lift F hF) he).subset ⟨⟨x.1, x.2.1⟩, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨t, _, ⟨x.1, x.2, fun c hc => absurd hc (hI t c)⟩, rfl, hx, rfl⟩

open Classical in
/-- The number of vertices with weight at a point does not depend on its coordinates. -/
theorem card_ne_zero_eq_of_eq {t u : T.Tet} {x : TuraevViro.truncatedTetrahedron (T.ideal t)}
    {y : TuraevViro.truncatedTetrahedron (T.ideal u)}
    (h : T.tetrahedronMap t x = T.tetrahedronMap u y) :
    (univ.filter fun c => (x : Fin 4 → ℝ) c ≠ 0).card =
      (univ.filter fun c => (y : Fin 4 → ℝ) c ≠ 0).card := by
  refine QuotInvariant.apply_eq_of_mk_eq (r := GlueStep T.side T.perm T.ideal)
    (f := fun p => (univ.filter fun c => (p.2 : Fin 4 → ℝ) c ≠ 0).card) ?_
    (a := ⟨t, x⟩) (b := ⟨u, y⟩) (T.homeo.injective h)
  rintro ⟨t, x⟩ ⟨u, y⟩ ⟨f, h1, h2, h3, h4⟩
  dsimp only at h4 ⊢
  rw [← card_map (T.perm f).toEmbedding]
  refine congrArg card (Finset.ext fun c => ?_)
  simp [h4]

open Classical in
/-- A point with weight at more than two vertices lies on no edge. -/
theorem notMem_edgeSet {t : T.Tet} {x : TuraevViro.truncatedTetrahedron (T.ideal t)}
    (h : 2 < (univ.filter fun c => (x : Fin 4 → ℝ) c ≠ 0).card) (e : T.Edge) :
    T.tetrahedronMap t x ∉ T.edgeSet e := by
  rintro ⟨u, s, y, -, hy, hyx⟩
  rw [← card_ne_zero_eq_of_eq hyx] at h
  have : (univ.filter fun c => (y : Fin 4 → ℝ) c ≠ 0).card ≤ 2 :=
    s.2 ▸ card_le_card fun c hc => by_contra fun hcs => (mem_filter.1 hc).2 (hy c hcs)
  omega

/-- The middle of an edge lies on that edge only. -/
theorem edgeOf_eq_of_middle_mem (hI : ∀ t a, ¬ T.ideal t a) {t : T.Tet} {a b : Fin 4} (hab : a ≠ b)
    {e : T.Edge} (h : point T hI t (edgeMiddle hab) ∈ T.edgeSet e) : edgeOf T t a b = e := by
  classical
  obtain ⟨u, s, y, rfl, hy, hyp⟩ := h
  let x : TuraevViro.truncatedTetrahedron (T.ideal t) :=
    ⟨(edgeMiddle hab).1, (edgeMiddle hab).2, fun c hc => absurd hc (hI t c)⟩
  have hin := insideEdge_eq_of_eq (p := ⟨u, y⟩) (q := ⟨t, x⟩) hyp
  have hsupp : (univ.filter fun i => (x : Fin 4 → ℝ) i ≠ 0) = {a, b} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact edgeMiddle_ne_zero_iff hab i
  have hsub : univ.filter (fun i => (y : Fin 4 → ℝ) i ≠ 0) ⊆ s.1 := fun i hi =>
    by_contra fun h => (mem_filter.1 hi).2 (hy i h)
  unfold insideEdge at hin
  rw [dif_pos (c := (univ.filter fun i => (x : Fin 4 → ℝ) i ≠ 0).card = 2)
    (hsupp.symm ▸ card_pair hab)] at hin
  split_ifs at hin with h
  have hs : T.edge u ⟨_, h⟩ = T.edge u s :=
    congrArg _ (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [h, s.2])))
  rw [edgeOf_eq hab, ← hs]
  exact (congrArg (T.edge t) (Subtype.ext hsupp.symm)).trans (Option.some.inj hin).symm

/-- An edge is told by its set of points. -/
theorem edgeSet_injective (hI : ∀ t a, ¬ T.ideal t a) : Function.Injective T.edgeSet := by
  intro e e' h
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  refine edgeOf_eq_of_middle_mem hI hab (h ▸ ?_)
  rw [edgeSet_edgeOf hI hab]
  exact ⟨_, fun c hca hcb => by_contra fun hc =>
    ((edgeMiddle_ne_zero_iff hab c).1 hc).elim hca hcb, rfl⟩

namespace Flip.Patch

variable [T2Space M] {P : Finset (Fin 5)} (X : Patch T P) (ord : ↥Pᶜ → Perm (Fin 4))
  (hI : ∀ t a, ¬ T.ideal t a) (hP : P.Nonempty) (hQ : Pᶜ.Nonempty)

/-- An edge of a kept tetrahedron keeps its points. -/
theorem edgeSet_flipped_inl (t : {t : T.Tet // t ∉ Set.range X.tet}) {a b : Fin 4} (hab : a ≠ b) :
    (X.flipped ord hI hP hQ).edgeSet (edgeOf (X.flipped ord hI hP hQ) (.inl t) a b) =
      T.edgeSet (edgeOf T t a b) := by
  rw [edgeSet_edgeOf (X.not_ideal_flipped ord hI hP hQ) hab, edgeSet_edgeOf hI hab]
  rfl

/-- An edge on an outer side of the patch keeps its points. -/
theorem edgeSet_flipped_inr (p : ↥P) (q : ↥Pᶜ) {v w : Fin 5} (hvw : v ≠ w)
    (hvp : v ≠ (p : Fin 5)) (hwp : w ≠ (p : Fin 5)) (hvq : v ≠ (q : Fin 5))
    (hwq : w ≠ (q : Fin 5)) :
    (X.flipped ord hI hP hQ).edgeSet
        (edgeOf (X.flipped ord hI hP hQ) (.inr q) (place q (ord q) v) (place q (ord q) w)) =
      T.edgeSet (edgeOf T (X.tet p) (place p (X.order p) v) (place p (X.order p) w)) := by
  set φ := corr p q (X.order p) (ord q) with hφdef
  have hφ : ∀ z, z ≠ (p : Fin 5) → z ≠ (q : Fin 5) →
      φ (place p (X.order p) z) = place q (ord q) z := fun z hzp hzq =>
    name_injective q (ord q) (by
      rw [hφdef, name_corr, name_place _ hzp, name_place _ hzq,
        Equiv.swap_apply_of_ne_of_ne hzp hzq])
  have hab : place p (X.order p) v ≠ place p (X.order p) w := fun h =>
    hvw (by rw [← name_place (X.order p) hvp, h, name_place _ hwp])
  have hab' : place q (ord q) v ≠ place q (ord q) w := fun h =>
    hvw (by rw [← name_place (ord q) hvq, h, name_place _ hwq])
  rw [edgeSet_edgeOf (X.not_ideal_flipped ord hI hP hQ) hab', edgeSet_edgeOf hI hab]
  have h0 : ∀ x : stdSimplex ℝ (Fin 4), (∀ c, c ≠ place p (X.order p) v →
      c ≠ place p (X.order p) w → (x : Fin 4 → ℝ) c = 0) →
        (x : Fin 4 → ℝ) (place p (X.order p) q) = 0 := fun x hx => by
    refine hx _ (fun h => hvq ?_) (fun h => hwq ?_) <;>
      rw [← name_place (X.order p) (coe_ne p q).symm, h]
    exacts [(name_place _ hvp).symm, (name_place _ hwp).symm]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    have hx : ∀ c, c ≠ place p (X.order p) v → c ≠ place p (X.order p) w →
        (renamePoint φ⁻¹ y : Fin 4 → ℝ) c = 0 := fun c hcv hcw => by
      show (y : Fin 4 → ℝ) (φ c) = 0
      refine hy _ ?_ ?_
      · rw [← hφ v hvp hvq]; exact φ.injective.ne hcv
      · rw [← hφ w hwp hwq]; exact φ.injective.ne hcw
    refine ⟨_, hx, ?_⟩
    rw [← flipMap_corresp hI hP (.flip p q) _ (h0 _ hx), renamePoint_renamePoint, mul_inv_cancel,
      renamePoint_one]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨renamePoint φ x, fun c hcv hcw => ?_, flipMap_corresp hI hP (.flip p q) x (h0 x hx)⟩
    show (x : Fin 4 → ℝ) (φ.symm c) = 0
    refine hx _ ?_ ?_ <;> rw [ne_eq, Equiv.symm_apply_eq]
    exacts [(hφ v hvp hvq).symm ▸ hcv, (hφ w hwp hwq).symm ▸ hcw]

/-- The edges of the patch that the flip removes: their ends take up all names outside `P`. -/
def Removed (e : T.Edge) : Prop :=
  ∃ (p : ↥P) (v w : Fin 5), v ≠ (p : Fin 5) ∧ w ≠ (p : Fin 5) ∧ v ≠ w ∧ Pᶜ ⊆ {v, w} ∧
    e = edgeOf T (X.tet p) (place p (X.order p) v) (place p (X.order p) w)

omit [T2Space M] in
/-- A flip with at least three names outside removes no edge. -/
theorem not_removed (h : 2 < Pᶜ.card) (e : T.Edge) : ¬ X.Removed e := by
  rintro ⟨p, v, w, -, -, hvw, hsub, -⟩
  have := card_le_card hsub
  rw [card_pair hvw] at this
  omega

/-- An edge that is not removed is an edge after the flip. -/
theorem exists_edgeSet_flipped_eq {e : T.Edge} (h : ¬ X.Removed e) :
    ∃ e', (X.flipped ord hI hP hQ).edgeSet e' = T.edgeSet e := by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  by_cases ht : t ∈ Set.range X.tet
  · obtain ⟨p, rfl⟩ := ht
    have hvw := (name_injective (p : Fin 5) (X.order p)).ne hab
    have hsub : ¬ Pᶜ ⊆ {name p (X.order p) a, name p (X.order p) b} := fun hsub =>
      h ⟨p, _, _, name_ne _ _ _, name_ne _ _ _, hvw, hsub, by rw [place_name, place_name]⟩
    obtain ⟨q, hq, hq'⟩ := Finset.not_subset.1 hsub
    rw [mem_insert, mem_singleton, not_or] at hq'
    refine ⟨_, (X.edgeSet_flipped_inr ord hI hP hQ p ⟨q, hq⟩ hvw (name_ne _ _ _)
      (name_ne _ _ _) (Ne.symm hq'.1) (Ne.symm hq'.2)).trans ?_⟩
    rw [place_name, place_name]
  · exact ⟨_, X.edgeSet_flipped_inl ord hI hP hQ ⟨t, ht⟩ hab⟩

/-- An edge of a new tetrahedron whose ends take up all of `P` is no old edge. -/
theorem edgeSet_flipped_ne (q : ↥Pᶜ) {v w : Fin 5} (hvw : v ≠ w) (hvq : v ≠ (q : Fin 5))
    (hwq : w ≠ (q : Fin 5)) (hsub : P ⊆ {v, w}) (e : T.Edge) :
    (X.flipped ord hI hP hQ).edgeSet
        (edgeOf (X.flipped ord hI hP hQ) (.inr q) (place q (ord q) v) (place q (ord q) w)) ≠
      T.edgeSet e := by
  intro he
  have hab : place q (ord q) v ≠ place q (ord q) w := fun h =>
    hvw (by rw [← name_place (ord q) hvq, h, name_place _ hwq])
  let u : FlipPoint P := backWeights ord hP q (edgeMiddle hab)
  have hm : landing X.order (fun p => point T hI (X.tet p)) u ∈ T.edgeSet e := by
    rw [← he, edgeSet_edgeOf (X.not_ideal_flipped ord hI hP hQ) hab]
    exact ⟨edgeMiddle hab, fun c hca hcb => by_contra fun hc =>
      ((edgeMiddle_ne_zero_iff hab c).1 hc).elim hca hcb, rfl⟩
  obtain ⟨p, hp, hp0⟩ := u.2.2
  rw [landing_eq (X.agree_point hI) u ⟨p, hp⟩ hp0] at hm
  have hpos : ∀ i ∈ Pᶜ, 0 < u.1 i := fun i hi => by
    show 0 < shift (P := Pᶜ) _ (weight q (ord q) (edgeMiddle hab)) i
    rw [shift, if_pos hi]
    refine add_pos_of_nonneg_of_pos ((isFlipPoint_weight q.2 _ _).1.1 i)
      (mul_pos (div_pos ?_ ?_) ?_)
    · rw [compl_compl]; exact_mod_cast card_pos.2 hP
    · exact_mod_cast card_pos.2 ⟨i, hi⟩
    · refine (Finset.lt_inf'_iff _).2 fun r hr => ?_
      have hr' : r = v ∨ r = w := by simpa using hsub (by simpa using hr)
      obtain ⟨hrq, hc⟩ : r ≠ (q : Fin 5) ∧
          (edgeMiddle hab : Fin 4 → ℝ) (place q (ord q) r) ≠ 0 := by
        rcases hr' with rfl | rfl
        exacts [⟨hvq, (edgeMiddle_ne_zero_iff hab _).2 (Or.inl rfl)⟩,
          ⟨hwq, (edgeMiddle_ne_zero_iff hab _).2 (Or.inr rfl)⟩]
      rw [← name_place (ord q) hrq, weight_name]
      exact lt_of_le_of_ne ((edgeMiddle hab).2.1 _) hc.symm
  refine notMem_edgeSet (x := ⟨(piece p (X.order ⟨p, hp⟩) u hp0).1, (piece _ _ u hp0).2,
    fun c hc => absurd hc (hI _ c)⟩) ?_ e hm
  have hc : 2 < Pᶜ.card := by
    have := card_le_card hsub
    have h5 := card_compl P
    rw [card_pair hvw] at this
    rw [Fintype.card_fin] at h5
    omega
  refine hc.trans_le ?_
  rw [← card_image_of_injOn (s := Pᶜ) (f := place p (X.order ⟨p, hp⟩))]
  · refine card_le_card fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    have hip : i ≠ p := fun h => mem_compl.1 hi (h ▸ hp)
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    show u.1 (name p _ (place p _ i)) ≠ 0
    rw [name_place _ hip]
    exact (hpos i hi).ne'
  · intro i hi j hj hij
    have hip : i ≠ p := fun h => mem_compl.1 hi (h ▸ hp)
    have hjp : j ≠ p := fun h => mem_compl.1 hj (h ▸ hp)
    rw [← name_place (X.order ⟨p, hp⟩) hip, hij, name_place _ hjp]

end Flip.Patch

end SpineCalculus

end
