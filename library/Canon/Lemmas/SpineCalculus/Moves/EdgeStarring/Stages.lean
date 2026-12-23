/-
The flips around an edge that leave cones from the new vertex.
-/
import Canon.Lemmas.SpineCalculus.Moves.EdgeStarring.Names
import Mathlib.Logic.Relation

/-!
# The flips around an edge

After a 1–4 move at a tetrahedron of the ring of an edge, 2–3 moves shorten the ring of the edge
one tetrahedron at a time, and a 3–2 move then removes the edge. The middle of the edge keeps its
weights until the last move, so the tetrahedra at it stay in the star.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_coneState`: flips leading to the cones.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra Relation SpineCalculus.EdgeStar
  SpineCalculus.EdgeStarring

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {X Z₀ Z : LinkedTriangulation M}
  {φ₀ : X.tri.Tet × Perm (Fin 4)} {m : M}

/-- The faces whose weights are kept until the edge is removed: those of `endFaces` and the
edge. -/
def keptFaces (n : ℕ) : Finset (Finset (Fin (n + 3))) :=
  insert {vert n 0, vert n 1} (endFaces n)

/-- While the edge is there, its middle read in a tetrahedron of the star is the old middle. -/
theorem tetMap_edgeMiddle_eq {cells : Finset (Finset (Fin (ringLength φ₀ + 3)))}
    (H : Recut Z₀ (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m)
      (keptFaces (ringLength φ₀)) cells Z)
    (hweight : pointWeight Z₀.quasiRegular
        (flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide))) =
      pointWeight X.quasiRegular
        (flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide))))
    {t : Z.tri.Tet} (ht : t ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀)) {a b : Fin 4}
    (ha : cornerPoint Z.quasiRegular t a = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0))
    (hb : cornerPoint Z.quasiRegular t b = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1))
    (hab : a ≠ b) :
    tetMap Z.quasiRegular t (edgeMiddle hab) =
      flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide)) := by
  classical
  set x₀ := edgeMiddle (show (0 : Fin 4) ≠ 1 by decide) with hx₀
  set q := flagPoint X.quasiRegular φ₀ x₀ with hqdef
  have hq : q ∈ ringSet X.quasiRegular φ₀ := flagPoint_mem_ringSet X.quasiRegular φ₀ 0 _
  -- the weights of the old middle: a half at each end
  have hWX : ∀ c, pointWeight X.quasiRegular q c =
      if c = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0) ∨
        c = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1) then 1 / 2 else 0 := fun c => by
    by_cases hc : ∃ k, cornerPoint X.quasiRegular φ₀.1 (φ₀.2 k) = c
    · obtain ⟨k, rfl⟩ := hc
      rw [hqdef, flagPoint, pointWeight_tetMap_cornerPoint]
      simp only [(cornerPoint_injective X.quasiRegular φ₀.1).eq_iff, φ₀.2.injective.eq_iff]
      show (x₀ : Fin 4 → ℝ) (φ₀.2.symm (φ₀.2 k)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rw [if_neg (not_or.2 ⟨fun e => hc ⟨0, e.symm⟩, fun e => hc ⟨1, e.symm⟩⟩)]
      refine pointWeight_tetMap_of_ne _ (fun d hd => ?_) _
      obtain ⟨k, rfl⟩ := φ₀.2.surjective d
      exact hc ⟨k, hd⟩
  have hWZ : pointWeight Z.quasiRegular q = pointWeight Z₀.quasiRegular q := by
    refine H.weight_face q hq _ (Finset.mem_insert_self _ _) fun c hc => ?_
    rw [hweight, hWX, if_neg]
    rintro (rfl | rfl)
    · exact hc ⟨vert _ 0, by simp, ringName_vert _ _ _ (by omega)⟩
    · exact hc ⟨vert _ 1, by simp, ringName_vert _ _ _ (by omega)⟩
  refine H.injOn (H.isRegion.tetMap_mem ht _) hq (funext fun c => ?_)
  rw [hWZ, hweight, hWX]
  by_cases hc : ∃ i, cornerPoint Z.quasiRegular t i = c
  · obtain ⟨i, rfl⟩ := hc
    rw [pointWeight_tetMap_cornerPoint, ← ha, ← hb]
    simp only [(cornerPoint_injective Z.quasiRegular t).eq_iff]
    rfl
  · rw [pointWeight_tetMap_of_ne _ fun i e => hc ⟨i, e⟩,
      if_neg (not_or.2 ⟨fun e => hc ⟨a, ha.trans e.symm⟩, fun e => hc ⟨b, hb.trans e.symm⟩⟩)]

variable [T2Space M]

/-- Flips lead from the state after the first move to the cones from the new vertex. -/
theorem exists_coneState {r : LinkedTriangulation M → LinkedTriangulation M → Prop}
    (hflip : ∀ {A : LinkedTriangulation M} {P : Finset (Fin 5)} (s : A.FlipSite P)
      (ord : ↥Pᶜ → Perm (Fin 4)), P.card ≠ 1 → Pᶜ.card ≠ 1 → r A (s.flip ord))
    (hn : 3 ≤ ringLength φ₀)
    (hinj : Set.InjOn (ringVertex X.quasiRegular φ₀) (Set.Iio (ringLength φ₀)))
    (hm : ∀ t a, cornerPoint X.quasiRegular t a ≠ m)
    (H₀ : Recut Z₀ (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m)
      (keptFaces (ringLength φ₀)) (stageCells (ringLength φ₀) 0) Z₀)
    (hoff : AgreesOff X Z₀ (ringSet X.quasiRegular φ₀))
    (hweight : pointWeight Z₀.quasiRegular
        (flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide))) =
      pointWeight X.quasiRegular
        (flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide))))
    (hlink : flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide)) ∉
      Z₀.carrier) :
    ∃ Z, EqvGen r Z₀ Z ∧ Recut Z₀ (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m)
      (endFaces (ringLength φ₀)) (coneCells (ringLength φ₀)) Z := by
  classical
  set n := ringLength φ₀ with hndef
  have hpt := ringName_injective hm hinj
  have hmid : (0 : Fin 4) ≠ 1 := by decide
  have hclosed : ∀ {cells : Finset (Finset (Fin (n + 3)))} {Z : LinkedTriangulation M},
      Recut Z₀ (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m) (keptFaces n) cells Z →
      ∀ t ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀), ∀ a,
        (∀ i ∈ ({vert n 0, vert n 1} : Finset (Fin (n + 3))),
          ∃ b, b ≠ a ∧ cornerPoint Z.quasiRegular t b = ringName X.quasiRegular φ₀ m i) →
        (Z.tri.neighbourSide t a).1 ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀) := by
    intro cells Z H t ht a h
    obtain ⟨b₀, hb₀, e₀⟩ := h (vert n 0) (by simp)
    obtain ⟨b₁, hb₁, e₁⟩ := h (vert n 1) (by simp)
    rw [ringName_vert _ _ _ (by omega)] at e₀ e₁
    have hne : b₀ ≠ b₁ := by
      rintro rfl
      exact (cornerPoint_injective X.quasiRegular φ₀.1).ne (φ₀.2.injective.ne hmid)
        (e₀.symm.trans e₁)
    have hq := tetMap_edgeMiddle_eq H hweight ht e₀ e₁ hne
    obtain ⟨y, hy⟩ := exists_tetMap_neighbour_eq (hT := Z.quasiRegular) (t := t) (a := a)
      (x := edgeMiddle hne) (by
        rw [pointWeight_tetMap_cornerPoint]
        exact if_neg (not_or.2 ⟨hb₀.symm, hb₁.symm⟩))
    by_contra hw
    obtain ⟨u, ρ, hρ⟩ :=
      (hoff.trans H.agreesOff).symm (isRegion_ringSet X.quasiRegular φ₀) _ hw
    refine notMem_cellsIn_of_tetMap_eq hw hρ ?_
    rw [cellsIn_ringSet]
    refine mem_ringTets_of_tetMap_eq X.quasiRegular φ₀ (i := 0)
      (x := edgeMiddle hmid) ?_ ?_ ((hρ y).symm.trans (hy.trans hq))
    all_goals
      refine lt_of_le_of_ne ((edgeMiddle hmid).2.1 _) (Ne.symm ?_)
      exact (edgeMiddle_ne_zero_iff hmid _).2 (by simp)
  have hfaces : ∀ (idx : Fin 5 → Fin (n + 3)) (P : Finset (Fin 5)) (i₀ i₁ : Fin 5),
      i₀ ∈ Pᶜ → i₁ ∈ Pᶜ → idx i₀ = vert n 0 → idx i₁ = vert n 1 →
        ∀ f ∈ endFaces n, ∃ q ∈ Pᶜ, idx q ∉ f := by
    intro idx P i₀ i₁ h₀ h₁ e₀ e₁ f hf
    simp only [endFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    exacts [⟨i₀, h₀, by simp [e₀]⟩, ⟨i₁, h₁, by simp [e₁]⟩]
  have hstage : ∀ k, k + 2 ≤ n → ∃ Z, EqvGen r Z₀ Z ∧
      Recut Z₀ (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m) (keptFaces n)
        (stageCells n k) Z := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Z₀, .refl _, H₀⟩
    | succ k ih =>
      intro hk
      have hk' : k + 3 ≤ n := by omega
      obtain ⟨Z, hZ, H⟩ := ih (by omega)
      have hf : ∀ f ∈ keptFaces n,
          ∃ q ∈ ({0, 1} : Finset (Fin 5))ᶜ, nextNames n k q ∉ f := by
          intro f hf
          rcases Finset.mem_insert.1 hf with rfl | hf
          · refine ⟨4, by decide, ?_⟩
            have e : (nextNames n k 4 : ℕ) = k + 3 := val_vert (by omega)
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, e,
              val_vert (show 0 ≤ n + 2 by omega), val_vert (show 1 ≤ n + 2 by omega)]
            simp
          · exact hfaces _ _ 2 3 (by decide) (by decide) rfl rfl f hf
      obtain ⟨s, ord, H'⟩ := H.exists_flip hpt (nextNames_injective hk') (P := {0, 1})
        (E := {vert n 0, vert n 1}) (by decide) (by decide)
        (fun p hp => nameSet_mem_next hk' hp) (fun p hp q hq hpq => shared_next hk' hp hq hpq)
        (hclosed H) (fun h => absurd h (by decide)) (fun c hc h => kept_next hk' hc h) hf
      rw [flipCells_next hk'] at H'
      exact ⟨_, hZ.trans _ _ _ (.rel _ _ (hflip s ord (by decide) (by decide))), H'⟩
  obtain ⟨Z, hZ, H⟩ := hstage (n - 2) (by omega)
  have hedge : ({0, 1, 2} : Finset (Fin 5))ᶜ.card ≤ 2 →
      ∀ t ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀), ∀ a b, a ≠ b →
        cornerPoint Z.quasiRegular t a ∈ ringName X.quasiRegular φ₀ m ''
            ↑(({0, 1, 2} : Finset (Fin 5))ᶜ.image (lastNames n)) →
          cornerPoint Z.quasiRegular t b ∈ ringName X.quasiRegular φ₀ m ''
            ↑(({0, 1, 2} : Finset (Fin 5))ᶜ.image (lastNames n)) →
            edgeOf Z.tri t a b ∉ Z.linkEdges := by
    -- the removed edge has the old middle, which is off the link
    intro _ t ht a b hab ha hb he
    rw [show ({0, 1, 2} : Finset (Fin 5))ᶜ.image (lastNames n) = {vert n 0, vert n 1} by
      rw [show ({0, 1, 2} : Finset (Fin 5))ᶜ = {3, 4} by decide, Finset.image_insert,
        Finset.image_singleton]
      rfl] at ha hb
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff,
      show ringName X.quasiRegular φ₀ m (vert n 0) = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0) from
        ringName_vert _ _ _ (by omega),
      show ringName X.quasiRegular φ₀ m (vert n 1) = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1) from
        ringName_vert _ _ _ (by omega)] at ha hb
    have key : ∀ (u v : Fin 4) (huv : u ≠ v),
        cornerPoint Z.quasiRegular t u = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0) →
        cornerPoint Z.quasiRegular t v = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1) →
        edgeOf Z.tri t u v ∉ Z.linkEdges := by
      intro u v huv hu hv hm
      refine hlink ?_
      rw [← H.carrier_eq, ← tetMap_edgeMiddle_eq H hweight ht hu hv huv]
      exact (mem_carrier_iff_of_inside Z huv (edgeMiddle_ne_zero_iff huv)).2 hm
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hab (cornerPoint_injective Z.quasiRegular t (ha.trans hb.symm))
    · exact key a b hab ha hb he
    · exact key b a hab.symm hb ha ((edgeOf_swap t a b).symm ▸ he)
    · exact hab (cornerPoint_injective Z.quasiRegular t (ha.trans hb.symm))
  obtain ⟨s, ord, H'⟩ := (H.mono_faces (Finset.subset_insert _ _)).exists_flip hpt
    (lastNames_injective hn) (P := {0, 1, 2}) (E := {vert n 0, vert n 1}) (by decide) (by decide)
    (fun p hp => nameSet_mem_last hn hp) (fun p hp q hq _ => shared_last hn hp hq)
    (hclosed H) hedge (fun c hc _ => kept_last hn hc)
    (hfaces _ _ 3 4 (by decide) (by decide) rfl rfl)
  rw [flipCells_last hn] at H'
  exact ⟨_, hZ.trans _ _ _ (.rel _ _ (hflip s ord (by decide) (by decide))), H'⟩

end SpineCalculus.LinkedTriangulation

end
