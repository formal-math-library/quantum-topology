/-
The complex of coherently ordered tetrahedra is a complex of triangles.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Basic
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation

/-!
# The complex of tetrahedra has triangles for regions

In the complex of coherently ordered tetrahedra every dart is a directed edge of one tetrahedron.
So every three vertices of a cell span a region, and darts with the same two ends are joined round
their edge as soon as the tetrahedra at every edge are joined through faces at it.

## Main results

* `IsStageData.isTriangular_simplicialComplex`: the complex is triangular.

This file contains auxiliary lemmas only.
-/

open Equiv Finset

namespace NormalSurfaces.Knottedness

open StateCircles
open TruncatedTetrahedron (otherIndex)

namespace Simplicial

/-- The dart between two corners. -/
theorem ends_otherIndex : ∀ i j : Fin 4, i ≠ j → far (i, otherIndex i j) = j := by decide +kernel

/-- Turning a dart before and after a relabelling changes nothing. -/
theorem flip_mapEdge_flip : ∀ (π : Perm (Fin 4)) (x : EdgeDart),
    flip (mapEdge π (flip x)) = mapEdge π x ∧ mapEdge π.symm (mapEdge π x) = x := by
  decide +kernel

/-- Three corners are those of a dart and of the next one along its face. -/
theorem exists_ends_next : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ∃ x : EdgeDart,
    (rot (flip x)).1 = j ∧ ((x.1 = i ∧ (rot (flip (rot (flip x)))).1 = k) ∨
      (x.1 = k ∧ (rot (flip (rot (flip x)))).1 = i)) := by decide +kernel

end Simplicial

open Simplicial PatternedComplex Stage

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V}

namespace IsStageData

variable (h : IsStageData v)

/-- Darts at one corner of one tetrahedron have one tail. -/
theorem vertexOf_eq_of_corner {d e : Fin h.simplicialComplex.size}
    (ht : (edgeDartEquiv n d).1 = (edgeDartEquiv n e).1)
    (hi : (edgeDartEquiv n d).2.1 = (edgeDartEquiv n e).2.1) :
    h.simplicialComplex.vertexOf d = h.simplicialComplex.vertexOf e := by
  revert d e
  suffices ∀ d e : Fin (n * 12), (edgeDartEquiv n d).1 = (edgeDartEquiv n e).1 →
      (edgeDartEquiv n d).2.1 = (edgeDartEquiv n e).2.1 →
      (Quotient.mk h.simplicialComplex.vertexSetoid d) = Quotient.mk _ e from fun {d e} => this d e
  intro d e ht hi
  obtain ⟨k, hk⟩ := exists_rot_pow_eq _ _ hi
  have hrot : ∀ j : ℕ, h.simplicialComplex.vertexSetoid d ((lift n Simplicial.rot)^[j] d) ∧
      edgeDartEquiv n ((lift n Simplicial.rot)^[j] d) =
        ((edgeDartEquiv n d).1, (⇑Simplicial.rot)^[j] (edgeDartEquiv n d).2) := by
    intro j
    induction j with
    | zero => exact ⟨Setoid.refl' _ _, rfl⟩
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨Setoid.trans' _ ih.1 (Relation.EqvGen.rel _ _ (Or.inl rfl)),
        by rw [edgeDartEquiv_lift, ih.2]⟩
  obtain ⟨hv, he⟩ := hrot k.1
  rw [hk, ht, Prod.mk.eta] at he
  exact Quotient.sound ((edgeDartEquiv n).injective he ▸ hv)

/-- A step round an edge through the face of a dart. -/
theorem eqvGen_step {d e : Fin h.simplicialComplex.size} {p q : Fin n × Fin 4}
    (hm : Matched v p q) (ht : (edgeDartEquiv n d).1 = p.1)
    (hp : apex (edgeDartEquiv n d).2 = p.2)
    (he : edgeDartEquiv n e = (q.1, mapEdge (matchPerm h hm) (edgeDartEquiv n d).2)) :
    Relation.EqvGen (fun x y => h.simplicialComplex.kind x = .glued ∧
      y = h.simplicialComplex.flip (h.simplicialComplex.glue x)) d e := by
  revert d e
  suffices ∀ d e : Fin (n * 12), (edgeDartEquiv n d).1 = p.1 →
      apex (edgeDartEquiv n d).2 = p.2 →
      edgeDartEquiv n e = (q.1, mapEdge (matchPerm h hm) (edgeDartEquiv n d).2) →
      kindOf v (edgeDartEquiv n d) = .glued ∧ e = lift n Simplicial.flip (gluePerm h d) from
    fun {d e} h₁ h₂ h₃ => Relation.EqvGen.rel _ _ (this d e h₁ h₂ h₃)
  intro d e ht hp he
  obtain rfl : p = ((edgeDartEquiv n d).1, apex (edgeDartEquiv n d).2) :=
    Prod.ext ht.symm hp.symm
  obtain ⟨hk, hg, -⟩ := glueFun_of_matched h hm
  refine ⟨hk, (edgeDartEquiv n).injective ?_⟩
  rw [edgeDartEquiv_lift, edgeDartEquiv_gluePerm, hg, (flip_mapEdge_flip _ _).1, he]

/-- Darts with equal labels in two tetrahedra at a face at their edge are joined round it. -/
theorem eqvGen_of_face {d e : Fin h.simplicialComplex.size} {w : Finset V} (hw : w.card = 3)
    (ha : v (edgeDartEquiv n d).1 (edgeDartEquiv n d).2.1 ∈ w)
    (hb : v (edgeDartEquiv n d).1 (far (edgeDartEquiv n d).2) ∈ w)
    (hd : w ⊆ univ.image (v (edgeDartEquiv n d).1))
    (he : w ⊆ univ.image (v (edgeDartEquiv n e).1))
    (hte : v (edgeDartEquiv n e).1 (edgeDartEquiv n e).2.1 =
      v (edgeDartEquiv n d).1 (edgeDartEquiv n d).2.1)
    (hhe : v (edgeDartEquiv n e).1 (far (edgeDartEquiv n e).2) =
      v (edgeDartEquiv n d).1 (far (edgeDartEquiv n d).2)) :
    Relation.EqvGen (fun x y => h.simplicialComplex.kind x = .glued ∧
      y = h.simplicialComplex.flip (h.simplicialComplex.glue x)) d e := by
  rcases hx : edgeDartEquiv n d with ⟨t, x⟩
  rcases hy : edgeDartEquiv n e with ⟨u, y⟩
  simp only [hx, hy] at ha hb hd he hte hhe
  rcases eq_or_ne u t with rfl | hut
  · obtain rfl : x = y := eq_of_fst_eq_far_eq _ _ (h.injective _ hte.symm) (h.injective _ hhe.symm)
    rw [(edgeDartEquiv n).injective (hx.trans hy.symm)]
    exact Relation.EqvGen.refl _
  -- the corner off the face in a tetrahedron
  have hoff : ∀ r, w ⊆ univ.image (v r) → ∃ p, faceSet v (r, p) = w ∧ v r p ∉ w := fun r hr => by
    obtain ⟨z, hz, hzw⟩ := exists_mem_notMem_of_card_lt_card (s := w) (t := univ.image (v r))
      (by rw [card_image_of_injective _ (h.injective r), hw]; decide)
    obtain ⟨p, -, rfl⟩ := mem_image.1 hz
    refine ⟨p, (eq_of_subset_of_card_le (fun z hz => ?_) ?_).symm, hzw⟩
    · obtain ⟨k, -, rfl⟩ := mem_image.1 (hr hz)
      exact mem_image_of_mem _ (mem_erase.2
        ⟨fun e => hzw (by rwa [show k = p from e] at hz), mem_univ _⟩)
    · show ((univ.erase p).image (v r)).card ≤ _
      rw [card_image_of_injective _ (h.injective r), card_erase_of_mem (mem_univ p), hw]
      decide
  obtain ⟨p, hp, hpw⟩ := hoff t hd
  obtain ⟨q, hq, -⟩ := hoff u he
  have hm : Matched v (t, p) (u, q) := ⟨hut, hq.trans hp.symm⟩
  have hxp : x.1 ≠ p := fun e => hpw (e ▸ ha)
  have hfp : far x ≠ p := fun e => hpw (e ▸ hb)
  have hy' : y = mapEdge (matchPerm h hm) x :=
    eq_of_fst_eq_far_eq _ _
      (h.injective u (hte.trans ((ends_mapEdge _ x).1 ▸ (matchFun_spec h hm hxp).2.symm)))
      (h.injective u (hhe.trans ((ends_mapEdge _ x).2 ▸ (matchFun_spec h hm hfp).2.symm)))
  subst hy'
  rcases apex_or_apex_flip x p hxp hfp with hap | hap
  · exact h.eqvGen_step hm (by rw [hx]) (by rw [hx, hap]) (by rw [hy, hx])
  · have hapq : apex (mapEdge (matchPerm h hm) x) = q := by
      rw [show x = Simplicial.flip (Simplicial.flip x) from (flipFun_flipFun x).symm,
        (apex_mapEdge _ (sign_matchPerm h hm) _).1, hap]
      exact matchFun_opposite (v := v) (p := (t, p)) (q := (u, q))
    refine Relation.EqvGen.symm _ _ (h.eqvGen_step hm.symm (by rw [hy]) (by rw [hy, hapq]) ?_)
    rw [hx, hy, show matchPerm h hm.symm = (matchPerm h hm).symm from Equiv.ext fun _ => rfl,
      (flip_mapEdge_flip _ x).2]

/-- **The complex of coherently ordered tetrahedra is triangular**, if the tetrahedra at every
edge are joined through faces at it. -/
theorem isTriangular_simplicialComplex
    (hlink : ∀ a b, a ≠ b → ∀ t u, a ∈ Set.range (v t) → b ∈ Set.range (v t) →
      a ∈ Set.range (v u) → b ∈ Set.range (v u) →
      Relation.ReflTransGen (fun t u => ∃ w : Finset V, w.card = 3 ∧ a ∈ w ∧ b ∈ w ∧
        w ⊆ univ.image (v t) ∧ w ⊆ univ.image (v u)) t u) :
    h.simplicialComplex.IsTriangular where
  next_next_next := h.next_next_next_simplicialComplex
  next_ne := by
    show ∀ d : Fin (n * 12), lift n Simplicial.rot (lift n Simplicial.flip d) ≠ d
    intro d e
    have := congrArg (fun d => (edgeDartEquiv n d).2) e
    simp only [edgeDartEquiv_lift] at this
    revert this
    generalize (edgeDartEquiv n d).2 = x
    revert x
    decide +kernel
  loopless d e := by
    have := congrArg h.vertexLabel e
    rw [vertexLabel_vertexOf, vertexLabel_vertexOf_flip] at this
    exact (ends_ne _).1 (h.injective _ this)
  exists_dart := by
    rintro _ _ ⟨d, ⟨x, hx, rfl⟩, -, z, hz, rfl⟩ hne
    have htz : (edgeDartEquiv n z).1 = (edgeDartEquiv n x).1 :=
      (h.fst_eq_of_cellSetoid hz).symm.trans (h.fst_eq_of_cellSetoid hx)
    have hij : (edgeDartEquiv n x).2.1 ≠ (edgeDartEquiv n z).2.1 := fun e =>
      hne (h.vertexOf_eq_of_corner htz.symm e)
    obtain ⟨f, hf⟩ : ∃ f : Fin h.simplicialComplex.size, edgeDartEquiv n f =
        ((edgeDartEquiv n x).1, ((edgeDartEquiv n x).2.1,
          otherIndex (edgeDartEquiv n x).2.1 (edgeDartEquiv n z).2.1)) :=
      ⟨(edgeDartEquiv n).symm _, apply_symm_apply _ _⟩
    have hflip : edgeDartEquiv n (h.simplicialComplex.flip f) =
        ((edgeDartEquiv n x).1, Simplicial.flip ((edgeDartEquiv n x).2.1, _)) :=
      (edgeDartEquiv_lift Simplicial.flip f).trans (by rw [hf])
    refine ⟨f, h.vertexOf_eq_of_corner (by rw [hf]) (by rw [hf]), h.vertexOf_eq_of_corner ?_ ?_⟩
    · rw [hflip, htz]
    · rw [hflip]
      exact (ends_flip_rot _).1.trans (ends_otherIndex _ _ hij)
  exists_region := by
    rintro _ _ _ ⟨d, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, z, hz, rfl⟩ hab hbc hac
    have ht : ∀ {e}, h.simplicialComplex.cellSetoid d e →
        (edgeDartEquiv n d).1 = (edgeDartEquiv n e).1 := fun he => h.fst_eq_of_cellSetoid he
    have hcor : ∀ {e e'}, h.simplicialComplex.cellSetoid d e →
        h.simplicialComplex.cellSetoid d e' →
        h.simplicialComplex.vertexOf e ≠ h.simplicialComplex.vertexOf e' →
        (edgeDartEquiv n e).2.1 ≠ (edgeDartEquiv n e').2.1 := fun he he' hne e =>
      hne (h.vertexOf_eq_of_corner ((ht he).symm.trans (ht he')) e)
    obtain ⟨w, hj, hw⟩ :=
      exists_ends_next _ _ _ (hcor hx hy hab) (hcor hy hz hbc) (hcor hx hz hac)
    obtain ⟨f, hf⟩ : ∃ f : Fin h.simplicialComplex.size,
        edgeDartEquiv n f = ((edgeDartEquiv n d).1, w) :=
      ⟨(edgeDartEquiv n).symm _, apply_symm_apply _ _⟩
    have hnext : ∀ g : Fin h.simplicialComplex.size,
        edgeDartEquiv n (h.simplicialComplex.next g) = ((edgeDartEquiv n g).1,
          Simplicial.rot (Simplicial.flip (edgeDartEquiv n g).2)) := fun g =>
      (edgeDartEquiv_lift Simplicial.rot (lift n Simplicial.flip g)).trans
        (congrArg (fun a => (a.1, Simplicial.rot a.2)) (edgeDartEquiv_lift Simplicial.flip g))
    refine ⟨f, h.vertexOf_eq_of_corner (by rw [hnext, hf, ht hy]) (by rw [hnext, hf]; exact hj),
      hw.imp (fun hi => ⟨?_, ?_⟩) fun hk => ⟨?_, ?_⟩⟩
    · exact h.vertexOf_eq_of_corner (by rw [hf, ht hx]) (by rw [hf]; exact hi.1)
    · exact h.vertexOf_eq_of_corner (by rw [hnext, hnext, hf, ht hz])
        (by rw [hnext, hnext, hf]; exact hi.2)
    · exact h.vertexOf_eq_of_corner (by rw [hf, ht hz]) (by rw [hf]; exact hk.1)
    · exact h.vertexOf_eq_of_corner (by rw [hnext, hnext, hf, ht hx])
        (by rw [hnext, hnext, hf]; exact hk.2)
  linked d e h₁ h₂ := by
    have ha := congrArg h.vertexLabel h₁
    have hb := congrArg h.vertexLabel h₂
    rw [vertexLabel_vertexOf, vertexLabel_vertexOf] at ha
    rw [vertexLabel_vertexOf_flip, vertexLabel_vertexOf_flip] at hb
    rcases hx : edgeDartEquiv n d with ⟨t, x⟩
    rcases hy : edgeDartEquiv n e with ⟨u, y⟩
    simp only [hx, hy] at ha hb
    have hne : v t x.1 ≠ v t (far x) := fun e => (ends_ne x).1 (h.injective t e)
    have key : ∀ r, Relation.ReflTransGen (fun t' u' => ∃ w : Finset V, w.card = 3 ∧
        v t x.1 ∈ w ∧ v t (far x) ∈ w ∧ w ⊆ univ.image (v t') ∧ w ⊆ univ.image (v u')) t r →
        ∀ f : Fin h.simplicialComplex.size, (edgeDartEquiv n f).1 = r →
        v r (edgeDartEquiv n f).2.1 = v t x.1 →
        v r (far (edgeDartEquiv n f).2) = v t (far x) →
        Relation.EqvGen (fun x y => h.simplicialComplex.kind x = .glued ∧
          y = h.simplicialComplex.flip (h.simplicialComplex.glue x)) d f := by
      intro r hr
      induction hr with
      | refl =>
        intro f hf h₁ h₂
        rw [(edgeDartEquiv n).injective (hx.trans (Prod.ext hf
          (eq_of_fst_eq_far_eq _ _ (h.injective t h₁) (h.injective t h₂))).symm)]
        exact Relation.EqvGen.refl _
      | @tail r r' _ hstep ih =>
        intro f hf h₁ h₂
        obtain ⟨w, hw, haw, hbw, hrw, hrw'⟩ := hstep
        obtain ⟨i, -, hi⟩ := mem_image.1 (hrw haw)
        obtain ⟨j, -, hj⟩ := mem_image.1 (hrw hbw)
        obtain ⟨g, hg⟩ : ∃ g : Fin h.simplicialComplex.size,
            edgeDartEquiv n g = (r, (i, otherIndex i j)) :=
          ⟨(edgeDartEquiv n).symm _, apply_symm_apply _ _⟩
        have hgj : far (i, otherIndex i j) = j :=
          ends_otherIndex i j fun e => hne (by rw [← hi, ← hj, e])
        refine Relation.EqvGen.trans _ _ _
          (ih g (by rw [hg]) (by rw [hg]; exact hi) (by rw [hg, hgj]; exact hj))
          (h.eqvGen_of_face hw ?_ ?_ ?_ ?_ ?_ ?_)
        · rw [hg]; exact hi ▸ haw
        · rw [hg, hgj]; exact hj ▸ hbw
        · rw [hg]; exact hrw
        · rw [hf]; exact hrw'
        · rw [hg, hf, h₁]; exact hi.symm
        · rw [hg, hgj, hf, h₂]; exact hj.symm
    exact key u (hlink _ _ hne t u ⟨x.1, rfl⟩ ⟨far x, rfl⟩ ⟨y.1, ha.symm⟩ ⟨far y, hb.symm⟩) e
      (by rw [hy]) (by rw [hy]; exact ha.symm) (by rw [hy]; exact hb.symm)

end IsStageData

end NormalSurfaces.Knottedness
