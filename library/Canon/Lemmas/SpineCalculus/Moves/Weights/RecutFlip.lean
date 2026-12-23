/-
Flips found by the names of their vertices.
-/
import Canon.Lemmas.SpineCalculus.Moves.Grow
import Canon.Lemmas.SpineCalculus.Moves.Weights.Recut

/-!
# Flips found by names

Where the weights at the vertices separate the points of a region, two tetrahedra of the region
with a common face, told by its three corners, are glued along it. So in a recut region two sets of
names with three names in common give a 2–3 flip, which grows the star of the odd vertex of the
first, and the list after it follows from the names alone.

## Main results

* `SpineCalculus.neighbourSide_fst_eq_of_cornerPoint`: tetrahedra with a common face are glued.
* `SpineCalculus.LinkedTriangulation.Recut.exists_growFlip`: a 2–3 flip given by names.
-/

noncomputable section

open Finset TuraevViro QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- In a region whose points are told apart by weights, a tetrahedron with the corners of a side of
another is glued to it there. -/
theorem neighbourSide_fst_eq_of_cornerPoint {T : GluedTetrahedra M} {hT : T.IsQuasiRegular}
    {R : Set M} (hR : IsRegion hT R) (hinj : Set.InjOn (pointWeight hT) R) {t u : T.Tet}
    (ht : t ∈ cellsIn hT R) (hu : u ∈ cellsIn hT R) (htu : u ≠ t) {a : Fin 4}
    (h : ∀ b, b ≠ a → ∃ c, cornerPoint hT u c = cornerPoint hT t b) :
    (T.neighbourSide t a).1 = u := by
  classical
  choose g hg using h
  have hginj : Function.Injective fun b : {b // b ≠ a} => g b b.2 := fun b c e =>
    Subtype.ext (cornerPoint_injective hT t
      ((hg _ b.2).symm.trans ((congrArg (cornerPoint hT u) e).trans (hg _ c.2))))
  let σ : Equiv.Perm (Fin 4) := (Equiv.ofInjective _ hginj).extendSubtype
  have hσ : ∀ b, b ≠ a → cornerPoint hT u (σ b) = cornerPoint hT t b := fun b hb => by
    rw [show σ b = g b hb from Equiv.extendSubtype_apply_of_mem _ b hb, hg]
  let x : stdSimplex ℝ (Fin 4) := ⟨fun b => if b = a then 0 else 1 / 3,
    fun b => by dsimp only; split_ifs <;> norm_num, by simp [sum_ite, filter_ne']⟩
  have hw : pointWeight hT (tetMap hT u (renamePoint σ x)) = pointWeight hT (tetMap hT t x) := by
    funext d
    rw [pointWeight_tetMap, pointWeight_tetMap, cornerWeight, cornerWeight, ← Equiv.sum_comp σ]
    refine sum_congr rfl fun b _ => ?_
    have hx : (renamePoint σ x : Fin 4 → ℝ) (σ b) = (x : Fin 4 → ℝ) b :=
      congrArg x.1 (σ.symm_apply_apply b)
    rw [hx]
    obtain rfl | hb := eq_or_ne b a
    · have hx0 : (x : Fin 4 → ℝ) b = 0 := if_pos rfl
      rw [hx0]
      simp
    · rw [hσ b hb]
  have he := hinj (hR.tetMap_mem hu _) (hR.tetMap_mem ht _) hw
  show (otherSide T (t, a)).1 = u
  refine ((eq_or_of_tetrahedronMap_eq_of_side T (t, a) (x := simplexPoint hT t x) (fun b => ?_)
    he.symm).resolve_left fun h => htu h.1).1.symm
  show (if b = a then (0 : ℝ) else 1 / 3) = 0 ↔ b = a
  split_ifs <;> simp [*]

namespace LinkedTriangulation

variable [T2Space M] {n : ℕ} {T X : LinkedTriangulation M} {R : Set M} {pt : Fin n → M}
  {faces cells : Finset (Finset (Fin n))}

/-- Two sets of names in the list with the names `F` in common give a 2–3 flip. Its patch grows
the star of the vertex named `i`. -/
theorem Recut.exists_growFlip (H : Recut T R pt faces cells X) (hpt : Function.Injective pt)
    {i j : Fin n} {F : Finset (Fin n)} (hi : insert i F ∈ cells) (hj : insert j F ∈ cells)
    (hij : i ≠ j) (hiF : i ∉ F) (hjF : j ∉ F)
    (hkept : ∀ c ∈ cells, c ∉ ({i, j} : Finset (Fin n)).image (fun k => ({i, j} ∪ F).erase k) →
      ∃ k ∈ ({i, j} : Finset (Fin n)), k ∉ c)
    (hfaces : ∀ f ∈ faces, ∃ k ∈ F, k ∉ f) (ord : ↥polesᶜ → Equiv.Perm (Fin 4)) :
    ∃ s : X.FlipSite poles, IsGrowPatch X.quasiRegular (pt i) s.toPatch ∧
      Recut T R pt faces (flipCells {i, j} F cells) (s.flip ord) := by
  obtain ⟨t, ht, htr⟩ := H.exists_tet _ hi
  obtain ⟨u, hu, hur⟩ := H.exists_tet _ hj
  obtain ⟨a, ha⟩ := htr.symm.subset ⟨i, mem_insert_self _ _, rfl⟩
  have hui : ∀ b, cornerPoint X.quasiRegular u b ≠ pt i := fun b e => by
    obtain ⟨k, hk, hk'⟩ := hur.subset (Set.mem_range_self b)
    obtain rfl := hpt (hk'.trans e)
    exact (mem_insert.1 hk).elim hij hiF
  have hut : u ≠ t := fun e => hui a (e ▸ ha)
  have hn : (X.tri.neighbourSide t a).1 = u :=
    neighbourSide_fst_eq_of_cornerPoint H.isRegion H.injOn ht hu hut fun b hb => by
      obtain ⟨k, hk, hk'⟩ := htr.subset (Set.mem_range_self b)
      obtain rfl | hk := mem_insert.1 hk
      · exact absurd (cornerPoint_injective X.quasiRegular t (hk'.symm.trans ha.symm)) hb
      · exact (Set.ext_iff.1 hur _).2 ⟨k, mem_insert_of_mem hk, hk'⟩
  have hne : (X.tri.neighbourSide t a).1 ≠ t := hn.trans_ne hut
  let S := patchOfSide (t, a) hne
  have hfr : IsFrontier X.quasiRegular (pt i) (t, a) :=
    ⟨mem_vertexStar.2 ⟨a, ha⟩, fun h => by
      obtain ⟨b, hb⟩ := mem_vertexStar.1 (hn ▸ h)
      exact hui b hb⟩
  have hgrow : IsGrowPatch X.quasiRegular (pt i) S := hfr.isGrowPatch
  let s : X.FlipSite poles := growSite hgrow
  have hnear : s.tet nearPole = t := tet_patchOfSide_nearPole _ hne
  have hfar : s.tet farPole = u := (tet_patchOfSide_farPole _ hne).trans hn
  have hnr := s.range_cornerPoint_tet nearPole
  have hfr' := s.range_cornerPoint_tet farPole
  rw [hnear, htr] at hnr
  rw [hfar, hur] at hfr'
  have h0 : s.nameVertex 0 = pt i :=
    (s.cornerPoint_place (p := nearPole) (by decide)).symm.trans hgrow.cornerPoint_eq
  have h1 : s.nameVertex 1 = pt j := by
    obtain ⟨k, hk, hk'⟩ := hfr'.symm.subset ⟨1, by decide, rfl⟩
    obtain rfl | hk := mem_insert.1 hk
    · exact hk'.symm
    · obtain ⟨w, hw, hw'⟩ := hnr.subset ⟨k, mem_insert_of_mem hk, rfl⟩
      exact absurd (s.nameVertex_injective (hw'.trans hk')) hw
  refine ⟨s, hgrow, H.flip hpt s ord (fun p => ?_) ?_ ?_ hkept hfaces⟩
  · obtain rfl | rfl := eq_nearPole_or_farPole p
    exacts [hnear.symm ▸ ht, hfar.symm ▸ hu]
  · rw [coe_pair, coe_pair, Set.image_pair, Set.image_pair, h0, h1]
  · rw [show ((polesᶜ : Finset (Fin 5)) : Set (Fin 5)) = {w | w ≠ 1} \ {0} by ext; simp [and_comm],
      Set.image_sdiff s.nameVertex_injective, ← hnr, Set.image_singleton, h0, coe_insert,
      Set.image_insert_eq, Set.insert_sdiff_self_of_notMem]
    rintro ⟨k, hk, hk'⟩
    exact hiF (hpt hk' ▸ hk)

end LinkedTriangulation

end SpineCalculus

end
