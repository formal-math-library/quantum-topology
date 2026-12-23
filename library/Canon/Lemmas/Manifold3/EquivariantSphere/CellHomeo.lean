/-
Homeomorphisms which keep every simplex.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellMaps
import Canon.Lemmas.Jordan.Arc

/-!
# Bijections of every simplex

A map which maps every small simplex continuously and bijectively onto itself has such an
inverse.  It is continued over larger simplices by any continuous bijections with the given
values on the boundaries, in particular by cones, and ends in a homeomorphism of the polyhedron.

## Main definitions

* `EquivariantSphere.IsCellHomeo`: a map which is a homeomorphism of every small simplex.

## Main results

* `EquivariantSphere.IsCellHomeo.extendStep`, `EquivariantSphere.IsCellHomeo.bijOn_coneMap`: the
  continuations.
* `EquivariantSphere.IsCellHomeo.exists_homeomorph`: the homeomorphism of the polyhedron.
-/

open Set Filter Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*}

/-- A map which takes every simplex with at most `k` vertices continuously and bijectively onto
itself. -/
def IsCellHomeo (k : ℕ) (h : (V → ℝ) → (V → ℝ)) : Prop :=
  ∀ s : Finset V, s.card ≤ k → BijOn h (cell s) (cell s) ∧ ContinuousOn h (cell s)

variable {k : ℕ} {h : (V → ℝ) → (V → ℝ)} {φ : Finset V → (V → ℝ) → (V → ℝ)} {s : Finset V}

/-- A homeomorphism of the simplices keeps them. -/
theorem IsCellHomeo.isCellMap (hh : IsCellHomeo k h) : IsCellMap k h :=
  fun s hs => ⟨(hh s hs).1.mapsTo, (hh s hs).2⟩

/-- A simplex is compact. -/
theorem isCompact_cell (s : Finset V) : IsCompact (cell s) :=
  (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_cell s) fun _ hw v _ => ⟨hw.2.1 v, le_one_of_mem_cell hw v⟩

/-- The identity is a homeomorphism of the simplices. -/
theorem isCellHomeo_id (k : ℕ) : IsCellHomeo k (id : (V → ℝ) → (V → ℝ)) :=
  fun _ _ => ⟨bijOn_id _, continuousOn_id⟩

/-- A point of a simplex with image on a face lies on that face. -/
theorem IsCellHomeo.mem_cell_of_apply_mem (hh : IsCellHomeo k h) (hs : s.card ≤ k) {w : V → ℝ}
    (hw : w ∈ cell s) {f : Finset V} (hf : f ⊆ s) (hm : h w ∈ cell f) : w ∈ cell f := by
  obtain ⟨u, hu, he⟩ := (hh f ((Finset.card_le_card hf).trans hs)).1.surjOn hm
  rwa [← (hh s hs).1.injOn (cell_mono hf hu) hw he]

/-- On the boundary of a simplex with one vertex more it is still a bijection. -/
theorem IsCellHomeo.bijOn_rim (hh : IsCellHomeo k h) (hs : s.card ≤ k + 1) :
    BijOn h (rim s) (rim s) := by
  classical
  have hface : ∀ w ∈ rim s, ∃ f ⊆ s, f.card ≤ k ∧ w ∈ cell f := by
    rintro w ⟨hw, v, hv, h0⟩
    refine ⟨s.erase v, Finset.erase_subset v s, by rw [Finset.card_erase_of_mem hv]; omega,
      mem_cell_of_subset hw (Finset.erase_subset v s) fun u hu => ?_⟩
    by_cases huv : u = v
    · rw [huv, h0]
    · exact hw.1 u fun hus => hu (Finset.mem_erase.2 ⟨huv, hus⟩)
  refine ⟨hh.isCellMap.mapsTo_rim hs, fun w hw u hu he => ?_, fun y hy => ?_⟩
  · obtain ⟨f, hfs, hf, hwf⟩ := hface w hw
    obtain ⟨g, hgs, hg, hug⟩ := hface u hu
    have hcap : h w ∈ cell (f ∩ g) :=
      mem_cell_of_subset ((hh f hf).1.mapsTo hwf) Finset.inter_subset_left fun v hv => by
        rw [Finset.mem_inter, not_and_or] at hv
        rcases hv with hv | hv
        · exact ((hh f hf).1.mapsTo hwf).1 v hv
        · exact he ▸ ((hh g hg).1.mapsTo hug).1 v hv
    have hu' : u ∈ cell (f ∩ g) :=
      hh.mem_cell_of_apply_mem hg hug Finset.inter_subset_right (he ▸ hcap)
    exact (hh f hf).1.injOn hwf (cell_mono Finset.inter_subset_left hu') he
  · obtain ⟨f, hfs, hf, hyf⟩ := hface y hy
    obtain ⟨w, hw, he⟩ := (hh f hf).1.surjOn hyf
    obtain ⟨hys, v, hv, h0⟩ := hy
    have hw' : w ∈ cell (f.erase v) := hh.mem_cell_of_apply_mem hf hw (Finset.erase_subset v f)
      (he ▸ mem_cell_of_subset hyf (Finset.erase_subset v f) fun u hu => by
        by_cases huv : u = v
        · rw [huv, h0]
        · exact hyf.1 u fun h => hu (Finset.mem_erase.2 ⟨huv, h⟩))
    exact ⟨w, ⟨cell_mono hfs hw, v, hv, hw'.1 v (Finset.notMem_erase v f)⟩, he⟩

/-- The cone of a map bijective on the boundary is bijective on the simplex. -/
theorem IsCellHomeo.bijOn_coneMap (hh : IsCellHomeo k h) (hs : s.card ≤ k + 1) :
    BijOn (coneMap s h) (cell s) (cell s) := by
  classical
  have hr := hh.bijOn_rim hs
  have hm' : MapsTo (Function.invFunOn h (rim s)) (rim s) (rim s) := fun y hy =>
    Function.invFunOn_mem (hr.surjOn hy)
  have hl : EqOn (Function.invFunOn h (rim s) ∘ h) id (rim s) := fun w hw =>
    hr.injOn.leftInvOn_invFunOn hw
  have hrgt : EqOn (h ∘ Function.invFunOn h (rim s)) id (rim s) := fun y hy =>
    Function.invFunOn_eq (hr.surjOn hy)
  refine InvOn.bijOn (f' := coneMap s (Function.invFunOn h (rim s))) ⟨?_, ?_⟩ ?_ ?_
  · exact fun w hw => (coneMap_coneMap hr.mapsTo hw).trans (coneMap_of_eqOn_id hl hw)
  · exact fun w hw => (coneMap_coneMap hm' hw).trans (coneMap_of_eqOn_id hrgt hw)
  · exact mapsTo_coneMap hr.mapsTo
  · exact mapsTo_coneMap hm'

/-- The continuation by bijections of the simplices with one vertex more. -/
theorem IsCellHomeo.extendStep (hh : IsCellHomeo k h)
    (hφ : ∀ s : Finset V, s.card = k + 1 → BijOn (φ s) (cell s) (cell s) ∧
      ContinuousOn (φ s) (cell s) ∧ EqOn (φ s) h (rim s)) :
    IsCellHomeo (k + 1) (EquivariantSphere.extendStep (k + 1) h φ) := by
  intro s hs
  rcases hs.lt_or_eq with hs | hs
  · have hs' : s.card ≤ k := Nat.lt_succ_iff.1 hs
    have he : EqOn h (EquivariantSphere.extendStep (k + 1) h φ) (cell s) :=
      fun w hw => (extendStep_of_card_le hw hs').symm
    exact ⟨(hh s hs').1.congr he, (hh s hs').2.congr he.symm⟩
  · obtain ⟨hb, hc, he⟩ := hφ s hs
    have he' : EqOn (φ s) (EquivariantSphere.extendStep (k + 1) h φ) (cell s) :=
      fun w hw => (extendStep_of_card_eq he hw hs).symm
    exact ⟨hb.congr he', hc.congr he'.symm⟩

/-- A map bijective on every simplex is a homeomorphism of the polyhedron. -/
theorem IsCellHomeo.exists_homeomorph (hh : IsCellHomeo k h) {T : Set (Finset V)}
    (hfin : ∀ v, {t ∈ T | v ∈ t}.Finite) (hcard : ∀ t ∈ T, t.card ≤ k) :
    ∃ H : polyhedron T ≃ₜ polyhedron T, ∀ w, (H w : V → ℝ) = h w := by
  classical
  let h' : (V → ℝ) → V → ℝ := fun y => Function.invFunOn h (cell (carrier y)) y
  have hcar : ∀ s : Finset V, s.card ≤ k → ∀ y ∈ cell s, h' y ∈ cell (carrier y) ∧ h (h' y) = y :=
    fun s hs y hy => Function.invFunOn_pos
      ((hh _ ((Finset.card_le_card (carrier_subset hy)).trans hs)).1.surjOn (mem_cell_carrier hy))
  have hagree : ∀ s : Finset V, s.card ≤ k →
      EqOn h' (Function.invFunOn h (cell s)) (cell s) := fun s hs y hy => by
    obtain ⟨hm, he⟩ := hcar s hs y hy
    exact (hh s hs).1.injOn (cell_mono (carrier_subset hy) hm)
      (Function.invFunOn_mem ((hh s hs).1.surjOn hy))
      (he.trans (Function.invFunOn_eq ((hh s hs).1.surjOn hy)).symm)
  have hh' : IsCellMap k h' := fun s hs => by
    refine ⟨fun y hy => cell_mono (carrier_subset hy) (hcar s hs y hy).1, ?_⟩
    refine (Jordan.continuousOn_invFunOn (isCompact_cell s) (hh s hs).2
      (hh s hs).1.injOn).congr ?_ |>.mono ((hh s hs).1.image_eq.ge)
    exact fun y hy => hagree s hs ((hh s hs).1.image_eq.le hy)
  obtain ⟨H, hH⟩ := exists_homeomorph_polyhedron hfin hcard hh.isCellMap hh'
    (fun s hs w hw => (hh s hs).1.injOn
      (cell_mono (carrier_subset ((hh s hs).1.mapsTo hw)) (hcar s hs _ ((hh s hs).1.mapsTo hw)).1)
      hw (hcar s hs _ ((hh s hs).1.mapsTo hw)).2)
    (fun s hs y hy => (hcar s hs y hy).2)
  exact ⟨H, fun w => (hH w).1⟩

end EquivariantSphere
