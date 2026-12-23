/-
Connected gluings: the tetrahedra and the cusps are linked.
-/
import Canon.KnotResurgence.OctahedralSplitting
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.ThreeDIndex.EdgeLift

/-!
# Connected gluings

A function on the tetrahedra that agrees on neighbours is constant for the octahedral splitting
of a fundamental shadow link, by the connectedness of its graph.  Then labels of the cusps that
agree within every tetrahedron are constant.

## Main results

* `SpineCalculus.OneLoop.eqvGen_neighbour_of_isOctahedralSplitting`: octahedral splittings.
* `SpineCalculus.OneLoop.cusp_label_eq_of_eqvGen`: labels of linked cusps.
-/

noncomputable section

open Finset
open TuraevViro TuraevViro.GluedTetrahedra FundamentalShadowLink

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- In an octahedron one pole with the equatorial side at each place spans, at least once, the
strands at a given corner, and at least once no such three. -/
theorem exists_side_of_octahedron : ∀ d : Fin 3,
    let p : Fin 6 := Fin.castLE (by decide) d
    p + 3 ≠ p ∧
    (∀ k : Fin 4, equator p k ≠ p ∧ equator p k ≠ p + 3 ∧ equator p k ≠ equator p (k + 1)) ∧
    (∀ j k k' : Fin 4, ({p, p + 3, equator p j} : Finset (Fin 6)) ⊆
        {p, p + 3, equator p k', equator p (k' + 1)} → j = k + 1 → k' ≠ k → k' = k + 1) ∧
    (∀ i : Fin 4, ∃ k : Fin 4, ∃ q ∈ ({p, p + 3} : Finset (Fin 6)),
      ({p, p + 3, equator p k, equator p (k + 1)} : Finset (Fin 6)).erase q = strandsAt i) ∧
    ∃ k : Fin 4, ∃ q ∈ ({p, p + 3} : Finset (Fin 6)), ∀ i : Fin 4,
      ({p, p + 3, equator p k, equator p (k + 1)} : Finset (Fin 6)).erase q ≠ strandsAt i := by
  decide +kernel

/-- The tetrahedra of an octahedral splitting are linked through sides. -/
theorem eqvGen_neighbour_of_isOctahedralSplitting {g : ℕ} (D : FundamentalShadowLink g)
    {z : T.Tet → ℂ} (hD : D.IsOctahedralSplitting T z) (t t' : T.Tet) :
    Relation.EqvGen (fun t t' => ∃ a, (T.neighbourSide t a).1 = t') t t' := by
  classical
  obtain ⟨hor, octa, d, vert, H⟩ := hD
  set R := Relation.EqvGen (fun t t' => ∃ a, (T.neighbourSide t a).1 = t') with hR
  have hstep (t : T.Tet) (a : Fin 4) : R t (T.neighbourSide t a).1 := .rel _ _ ⟨a, rfl⟩
  -- inside an octahedron
  have hnext (u : Fin g × Bool) (k : Fin 4) : R (octa.symm (u, k)) (octa.symm (u, k + 1)) := by
    obtain ⟨v, l⟩ := u
    obtain ⟨hinj, himage, -, hside⟩ := H (octa.symm ((v, l), k))
    simp only [Equiv.apply_symm_apply] at himage hside
    obtain ⟨hpp, heq, hk', -, -⟩ := exists_side_of_octahedron (d (v, l))
    set t := octa.symm ((v, l), k)
    set p : Fin 6 := Fin.castLE (by decide) (d (v, l))
    obtain ⟨a, ha⟩ : ∃ a, vert t a = equator p k :=
      Finset.mem_image.1 (by rw [himage]; simp) |>.imp fun _ h => h.2
    obtain ⟨hsame, hlab⟩ := (hside a).1 (by rw [ha]; exact (heq k).1)
        (by rw [ha]; exact (heq k).2.1)
    set t' := (T.neighbourSide t a).1
    have himage' := (H t').2.1
    simp only [hsame] at himage'
    have hsub : ({p, p + 3, equator p (k + 1)} : Finset (Fin 6)) ⊆
        {p, p + 3, equator p (octa t').2, equator p ((octa t').2 + 1)} := by
      intro x hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (show x ∈ univ.image (vert t) by
        rw [himage]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto)
      have hba : b ≠ a := by
        rintro rfl
        rw [ha] at hx
        simp [(heq k).1, (heq k).2.1, (heq k).2.2] at hx
      rw [← himage', ← hlab b hba]
      exact Finset.mem_image_of_mem _ (mem_univ _)
    have hne : (octa t').2 ≠ k := by
      intro h
      have htt : t' = t := octa.injective (by
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hsame h)
      have hfix : ∀ b ≠ a, T.gluingPerm t a b = b := fun b hb => by
        have := hlab b hb
        rw [htt] at this
        exact hinj this
      have hone : T.gluingPerm t a = 1 := by
        refine Equiv.ext fun b => ?_
        rcases eq_or_ne b a with rfl | hb
        · by_contra h0
          exact h0 ((T.gluingPerm t b).injective (hfix _ h0))
        · exact hfix b hb
      have := hor.sign_gluingPerm t a
      rw [hone, map_one] at this
      exact absurd this (by decide)
    have hk1 := hk' (k + 1) k _ hsub rfl hne
    have e : t' = octa.symm ((v, l), k + 1) := by
      rw [Equiv.eq_symm_apply]
      exact Prod.ext hsame hk1
    exact e ▸ hstep t a
  have hocta (u : Fin g × Bool) : ∀ k k' : Fin 4, R (octa.symm (u, k)) (octa.symm (u, k')) := by
    have h (k : Fin 4) : R (octa.symm (u, 0)) (octa.symm (u, k)) := by
      have h1 := hnext u 0
      have h2 := h1.trans _ _ _ (hnext u 1)
      have h3 := h2.trans _ _ _ (hnext u 2)
      fin_cases k
      exacts [Relation.EqvGen.refl _, h1, h2, h3]
    exact fun k k' => ((h k).symm _ _).trans _ _ _ (h k')
  have hrep (x : T.Tet) (u : Fin g × Bool) (hx : (octa x).1 = u) : R x (octa.symm (u, 0)) := by
    have := hocta u (octa x).2 0
    subst hx
    simpa using this
  -- through the side of one pole
  have hcross (v : Fin g) (l : Bool) :
      R (octa.symm ((v, l), 0)) (octa.symm ((v, !l), 0)) ∧ ∀ i, ∃ l',
        R (octa.symm ((v, l), 0)) (octa.symm (((D.partner (v, i)).1, l'), 0)) := by
    obtain ⟨-, -, -, hcorner, hhex⟩ := exists_side_of_octahedron (d (v, l))
    set p : Fin 6 := Fin.castLE (by decide) (d (v, l))
    have key (k : Fin 4) (q : Fin 6) (hq : q ∈ ({p, p + 3} : Finset (Fin 6))) :
        ∃ a, vert (octa.symm ((v, l), k)) a = q ∧
          (univ.erase a).image (vert (octa.symm ((v, l), k))) =
            ({p, p + 3, equator p k, equator p (k + 1)} : Finset (Fin 6)).erase q := by
      obtain ⟨hinj, himage, -⟩ := H (octa.symm ((v, l), k))
      simp only [Equiv.apply_symm_apply] at himage
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (show q ∈ univ.image
        (vert (octa.symm ((v, l), k))) by
          rw [himage]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          tauto)
      exact ⟨a, ha, by rw [Finset.image_erase hinj, himage, ha]⟩
    refine ⟨?_, fun i => ?_⟩
    · obtain ⟨k, q, hq, hno⟩ := hhex
      obtain ⟨a, ha, hs⟩ := key k q hq
      have hside := (H (octa.symm ((v, l), k))).2.2.2 a
      simp only [Equiv.apply_symm_apply] at hside
      have hgo := ((hside.2 (by simpa [ha] using hq)).2 fun i => hs ▸ hno i).1
      exact (hocta _ 0 k).trans _ _ _ ((hstep _ a).trans _ _ _ (hrep _ _ hgo))
    · obtain ⟨k, q, hq, hyes⟩ := hcorner i
      obtain ⟨a, ha, hs⟩ := key k q hq
      have hside := (H (octa.symm ((v, l), k))).2.2.2 a
      simp only [Equiv.apply_symm_apply] at hside
      have hgo := ((hside.2 (by simpa [ha] using hq)).1 i (hs.trans hyes)).1
      exact ⟨_, (hocta _ 0 k).trans _ _ _ ((hstep _ a).trans _ _ _ (hrep _ _ hgo))⟩
  have hblock (v : Fin g) (l l' : Bool) :
      R (octa.symm ((v, l), 0)) (octa.symm ((v, l'), 0)) := by
    rcases Bool.eq_or_eq_not l' l with rfl | rfl
    · exact .refl _
    · exact (hcross v l).1
  have hall (v w : Fin g) (l l' : Bool) :
      R (octa.symm ((v, l), 0)) (octa.symm ((w, l'), 0)) := by
    induction D.connected v w generalizing l' with
    | refl => exact hblock v l l'
    | @tail x y _ hxy ih =>
      obtain ⟨i, rfl⟩ := hxy
      obtain ⟨l'', h⟩ := (hcross x true).2 i
      exact (ih true).trans _ _ _ (h.trans _ _ _ (hblock _ l'' l'))
  exact (hrep t _ rfl).trans _ _ _ ((hall _ _ _ _).trans _ _ _ ((hrep t' _ rfl).symm _ _))

/-- Labels of the cusps that agree within every tetrahedron are constant when the tetrahedra are
linked through sides. -/
theorem cusp_label_eq_of_eqvGen
    (hconn : ∀ t t', Relation.EqvGen (fun t t' => ∃ a, (T.neighbourSide t a).1 = t') t t')
    {X : Type*} (w : T.Cusp → X) (hw : ∀ t a b, w (T.cuspAt t a) = w (T.cuspAt t b))
    (h h' : T.Cusp) : w h = w h' := by
  obtain ⟨⟨t, a⟩, rfl⟩ := Quot.mk_surjective h
  obtain ⟨⟨t', a'⟩, rfl⟩ := Quot.mk_surjective h'
  have key : w (T.cuspAt t 0) = w (T.cuspAt t' 0) := by
    induction hconn t t' with
    | rel x y hxy =>
      obtain ⟨b, rfl⟩ := hxy
      obtain ⟨c, hc⟩ := exists_ne b
      rw [hw x 0 c, ← T.cuspAt_neighbourSide hc]
      exact hw _ _ _
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (hw t a 0).trans (key.trans (hw t' 0 a'))

end SpineCalculus.OneLoop

end
