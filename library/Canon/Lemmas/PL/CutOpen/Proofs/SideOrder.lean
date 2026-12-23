/-
The sides of the simplices outside a subcomplex cut the complex open.
-/
import Canon.Lemmas.PL.CutOpen.Proofs.CutOrder
import Canon.Lemmas.PL.CutOpen.Side

/-!
# The order of the sides

The sides of the simplices of a complex that lie in no given subcomplex cut the ordered set of the
simplices open along this subcomplex.

## Main definitions

* `PL.Side.toFace`: the face of a side, with its one side in the whole complex.

## Main results

* `PL.Side.isOrderCut_toFace`: this map cuts the ordered set of the simplices open.
-/

open Set

namespace PL.Side

variable {V : Type*} {K R : Set (Finset V)}

/-- The simplices are ordered by inclusion. -/
theorem le_iff_face_subset (hK : ∀ t ∈ K, ∀ s ⊆ t, s.Nonempty → s ∈ K) {a b : Side K} :
    a ≤ b ↔ a.face ⊆ b.face := by
  have hmem (a : Side K) : a.face ∈ K := by
    obtain ⟨t, ht⟩ := a.side_nonempty
    exact hK t (mem_and_subset ht).1 _ (mem_and_subset ht).2 a.face_nonempty
  refine ⟨And.left, fun h => (le_iff ?_ (face_mem_side (hmem b))).2 h⟩
  rw [side_eq (face_mem_side (hmem a))]
  exact .of_subset (hmem a) (hmem b) subset_rfl h

variable (hK : ∀ t ∈ K, ∀ s ⊆ t, s.Nonempty → s ∈ K) (hRK : R ⊆ K)

/-- The face of a side, as a simplex of the whole complex. -/
def toFace (a : Side R) : Side K :=
  of (t := a.face) (s := a.face) (by
    obtain ⟨t, ht⟩ := a.side_nonempty
    exact hK t (hRK (mem_and_subset ht).1) _ (mem_and_subset ht).2 a.face_nonempty)
    subset_rfl a.face_nonempty

@[simp]
theorem face_toFace (a : Side R) : (toFace hK hRK a).face = a.face := rfl

/-- The sides cut the ordered set of the simplices open. -/
theorem isOrderCut_toFace (hR : ∀ s ∈ R, ∀ t ∈ K, s ⊆ t → t ∈ R) :
    IsOrderCut {a : Side K | a.face ∈ R} (toFace hK hRK) := by
  have hmem (a : Side K) : a.face ∈ K := by
    obtain ⟨t, ht⟩ := a.side_nonempty
    exact hK t (mem_and_subset ht).1 _ (mem_and_subset ht).2 a.face_nonempty
  have hge {a : Side R} {t : Finset V} (ht : t ∈ a.side) : ∃ b, a ≤ b ∧ b.face = t := by
    obtain ⟨htR, hat⟩ := mem_and_subset ht
    refine ⟨of htR subset_rfl (a.face_nonempty.mono hat), ?_, rfl⟩
    exact (le_iff ht (mem_side_of _ _ _)).2 hat
  refine ⟨fun a b h => (le_iff_face_subset hK).2 h.1, fun a x hx => ?_, fun {a b c} ha hb h => ?_,
    fun a b hab ha => hR _ ha _ (hmem b) hab.1,
    fun {a b} ha h => eq_of_mem ha (congrArg (face (R := K)) h), fun a ha x hx => ?_, fun a => ?_,
    fun {a b c} hab hac hb hc => ?_⟩
  · obtain ⟨b, hb, e⟩ := a.exists_le hx.1 x.face_nonempty
    exact ⟨b, hb, eq_of_mem (hmem _) e⟩
  · obtain ⟨t, ht⟩ := c.side_nonempty
    exact (le_iff (ha.2 ht) (hb.2 ht)).2 h.1
  · have h1 : x.face ∈ a.side := by
      rw [side_eq (face_mem_side ha)]
      exact .of_subset ha (hR _ ha _ (hmem x) hx.1) subset_rfl hx.1
    obtain ⟨b, hb, e⟩ := hge h1
    exact ⟨b, hb, eq_of_mem (hmem _) e⟩
  · obtain ⟨t, ht⟩ := a.side_nonempty
    obtain ⟨b, hb, rfl⟩ := hge ht
    exact ⟨b, hb, (mem_and_subset ht).1⟩
  · have hb' := hab.2 (face_mem_side hb)
    have hc' := hac.2 (face_mem_side hc)
    have h1 : SameSide R a.face b.face c.face := by rwa [side_eq hb'] at hc'
    suffices h2 : ∀ {t u : Finset V}, SameSide R a.face t u → ((t ∈ a.side ∧ ∀ d, a ≤ d →
        d.face = t → Relation.EqvGen (fun x y => a ≤ x ∧ x ≤ y ∧ x.face ∈ R) b d) ↔
        (u ∈ a.side ∧ ∀ d, a ≤ d → d.face = u →
          Relation.EqvGen (fun x y => a ≤ x ∧ x ≤ y ∧ x.face ∈ R) b d)) by
      exact ((h2 h1).1 ⟨hb', fun d _ h => eq_of_mem hb h.symm ▸ .refl b⟩).2 c hac rfl
    intro t u htu
    induction htu with
    | rel t u htu =>
      obtain ⟨htR, huR, hat, htu⟩ := htu
      have hs : SameSide R a.face t u := .of_subset htR huR hat htu
      have hdd {d d' : Side R} (hd : d.face = t) (hd' : d'.face = u) : d ≤ d' := by
        subst hd hd'
        have h1 : d'.face ∈ d.side := by
          rw [side_eq (face_mem_side htR)]
          exact .of_subset htR huR subset_rfl htu
        exact (le_iff h1 (face_mem_side huR)).2 htu
      constructor
      · rintro ⟨ht, h⟩
        obtain ⟨d, had, hd⟩ := hge ht
        exact ⟨side_eq ht ▸ hs, fun d' _ hd' => (h d had hd).trans _ _ _
          (.rel _ _ ⟨had, hdd hd hd', hd ▸ htR⟩)⟩
      · rintro ⟨hu, h⟩
        obtain ⟨d, had, hd⟩ := hge hu
        exact ⟨side_eq hu ▸ hs.symm, fun d' had' hd' => (h d had hd).trans _ _ _
          ((Relation.EqvGen.rel _ _ ⟨had', hdd hd' hd, hd' ▸ htR⟩).symm _ _)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end PL.Side
