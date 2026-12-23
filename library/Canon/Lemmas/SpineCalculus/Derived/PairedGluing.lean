/-
Glued tetrahedra read as a pairing of sides, with the bijection of the glued space.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Sides
import Canon.QuantumHyperbolic.DTriangulation
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The paired gluing of glued tetrahedra

`TuraevViro.GluedTetrahedra` lists the two sides of each face; `TetrahedralGluing` gives every side
its partner.  Without ideal vertices the glued space of the pairing maps onto the triangulated
space by the maps of the tetrahedra, and this map is a bijection.

## Main results

* `SpineCalculus.pairedMap_bijective`
-/

noncomputable section

open TuraevViro QuantumHyperbolic

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The sides of glued tetrahedra paired, each with the map of the vertices to its partner. -/
def pairedGluing : TetrahedralGluing T.Tet where
  partner := otherSide T
  vertexMap := sideGluing T
  partner_partner := otherSide_otherSide T
  partner_ne := otherSide_ne T
  vertexMap_self := sideGluing_apex T
  vertexMap_partner := sideGluing_otherSide T

/-- The partner of a side of a face is the other side. -/
theorem pairedGluing_partner_side (z : T.Face × Bool) :
    (pairedGluing T).partner (T.side z) = T.side (z.1, !z.2) := by
  simp [pairedGluing, otherSide]

/-- The vertex map out of a side is its gluing map. -/
theorem pairedGluing_vertexMap_side (z : T.Face × Bool) :
    (pairedGluing T).vertexMap (T.side z) = sideGluing T (T.side z) :=
  rfl

/-- Corners matched by a gluing are ideal together, in either direction. -/
theorem ideal_sideGluing (s : T.Tet × Fin 4) (v : Fin 4) (hv : v ≠ s.2) :
    T.ideal s.1 v ↔ T.ideal (otherSide T s).1 (sideGluing T s v) := by
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s
  · simpa using (T.ideal_perm f v hv).symm
  · have hne : (T.perm f).symm v ≠ (T.side (f, false)).2 := by
      rw [ne_eq, Equiv.symm_apply_eq, T.perm_apex f]
      exact hv
    simpa using T.ideal_perm f _ hne

variable {T} (hI : ∀ t a, ¬ T.ideal t a)

include hI in
/-- Points identified by the pairing are equal in the triangulated space. -/
theorem point_eq_of_glued {p q : Σ _ : T.Tet, stdSimplex ℝ (Fin 4)}
    (h : (pairedGluing T).Glued p q) : point T hI p.1 p.2 = point T hI q.1 q.2 := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨a, ha, ht, hc⟩ := h
  obtain ⟨⟨f, b⟩, hz⟩ := T.side.surjective (t, a)
  rw [← hz, pairedGluing_partner_side] at ht
  simp only [← hz, pairedGluing_vertexMap_side] at hc
  cases b
  · refine congrArg T.homeo (Quot.sound ⟨f, (congrArg Prod.fst hz).symm, ?_, ht.symm, ?_⟩)
    · rw [congrArg Prod.snd hz]
      exact ha
    · funext c
      have h := hc ((T.perm f).symm c)
      simp only [sideGluing_first, Equiv.apply_symm_apply] at h
      exact h
  · refine (congrArg T.homeo (Quot.sound ⟨f, ht.symm, ?_, (congrArg Prod.fst hz).symm, ?_⟩)).symm
    · have h := hc a
      rw [sideGluing_second,
        show (T.perm f).symm a = (T.side (f, false)).2 by
          rw [Equiv.symm_apply_eq, T.perm_apex f, hz]] at h
      exact h.trans ha
    · funext c
      have h := (hc c).symm
      rw [sideGluing_second] at h
      exact h

/-- The glued space of the pairing onto the triangulated space. -/
def pairedMap : (pairedGluing T).space → M :=
  Quot.lift (fun p => point T hI p.1 p.2) fun _ _ h => point_eq_of_glued hI h

/-- The map of the glued space of the pairing is a bijection. -/
theorem pairedMap_bijective : Function.Bijective (pairedMap hI) := by
  let back : GluedSpace T.side T.perm T.ideal → (pairedGluing T).space :=
    Quot.lift (fun p => Quot.mk _ (⟨p.1, p.2.1, p.2.2.1⟩ : Σ _ : T.Tet, stdSimplex ℝ (Fin 4)))
      fun p q h => by
        obtain ⟨f, h1, h2, h3, h4⟩ := h
        have hp : (p.1, (T.side (f, false)).2) = T.side (f, false) := Prod.ext h1 rfl
        refine Quot.sound ⟨(T.side (f, false)).2, h2, ?_, fun c => ?_⟩
        · show ((pairedGluing T).partner (p.1, _)).1 = q.1
          rw [hp, pairedGluing_partner_side]
          exact h3.symm
        · show (q.2 : Fin 4 → ℝ) ((pairedGluing T).vertexMap (p.1, _) c) = (p.2 : Fin 4 → ℝ) c
          rw [hp, pairedGluing_vertexMap_side, h4]
          simp
  refine Function.bijective_iff_has_inverse.2 ⟨back ∘ T.homeo.symm, ?_, ?_⟩
  · rintro ⟨p⟩
    change back (T.homeo.symm (T.homeo (Quot.mk _ ⟨p.1, ⟨p.2.1, p.2.2,
      fun a ha => absurd ha (hI p.1 a)⟩⟩))) = _
    exact (congrArg back (T.homeo.symm_apply_apply _)).trans rfl
  · intro q
    obtain ⟨⟨p⟩, rfl⟩ := T.homeo.surjective q
    exact (congrArg (fun z => pairedMap hI (back z)) (T.homeo.symm_apply_apply _)).trans rfl

end SpineCalculus

end
