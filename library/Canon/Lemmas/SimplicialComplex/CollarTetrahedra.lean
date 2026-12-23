/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollarRealisation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The tetrahedra of a cone cylinder over a surface

A tetrahedron of the cone cylinder over a complex of dimension two, with the complex at the top,
has one, two or three vertices at one of the two ends and the centres of a chain of simplices
from that end part up to a triangle `{a, b, c}`.  If the order `(a, b, c)` is one of the given
orders of the triangle, an order of the tetrahedron is one of `collarOrderings` exactly when the
determinant of its frame, in the coordinates level, weight of `b` and weight of `c`, is positive.

## Main definitions

* `PreAbstractSimplicialComplex.CollarVertex.frameDet`: the homogeneous determinant.

## Main results

* `PreAbstractSimplicialComplex.exists_collarOrderings_iff_frameDet_pos`
-/

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U : Type*} [DecidableEq U]

namespace CollarVertex

/-- The determinant of four vertices of a cylinder in the homogeneous coordinates one, level,
weight of `b` and weight of `c`. -/
noncomputable def frameDet (b c : U) (w : Fin 4 → CollarVertex U U) : ℝ :=
  (Matrix.of fun i => ![1, (w i).level, (w i).weight b, (w i).weight c]).det

theorem frameDet_comp (b c : U) (w : Fin 4 → CollarVertex U U) (π : Equiv.Perm (Fin 4)) :
    frameDet b c (w ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * frameDet b c w := by
  unfold frameDet
  rw [← Matrix.det_permute π]
  rfl

end CollarVertex

/-- Each of the eight shapes of `collarOrderings` has a positive frame. -/
theorem frameDet_pos_of_shape {a b c : U} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {Z Zab Za Zb : {σ : Finset U // σ.Nonempty}} (hZ : Z.1 = {a, b, c}) (hZab : Zab.1 = {a, b})
    (hZa : Za.1 = {a}) (hZb : Zb.1 = {b}) {w : Fin 4 → CollarVertex U U}
    (hw : w = ![.bottom a, .bottom b, .bottom c, .centre Z] ∨
      w = ![.bottom b, .bottom a, .centre Zab, .centre Z] ∨
      w = ![.bottom a, .centre Za, .centre Zab, .centre Z] ∨
      w = ![.centre Zb, .bottom b, .centre Zab, .centre Z] ∨
      w = ![.top b, .top a, .top c, .centre Z] ∨
      w = ![.top a, .top b, .centre Zab, .centre Z] ∨
      w = ![.centre Za, .top a, .centre Zab, .centre Z] ∨
      w = ![.top b, .centre Zb, .centre Zab, .centre Z]) :
    0 < frameDet b c w ∧ (Finset.univ.image w).biUnion carrier = {a, b, c} := by
  have hu : ∀ {w : Fin 4 → CollarVertex U U}, (∀ i, (w i).carrier ⊆ {a, b, c}) →
      w 3 = centre Z → (Finset.univ.image w).biUnion carrier = {a, b, c} := fun {w} h h3 =>
    (Finset.biUnion_subset.2 fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact h i).antisymm fun x hx => Finset.mem_biUnion.2
        ⟨_, Finset.mem_image_of_mem w (Finset.mem_univ 3), by rwa [h3, carrier_centre, hZ]⟩
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, hu (fun i => by fin_cases i <;>
      simp [hZ, hZab, hZa, hZb, Finset.subset_iff]) rfl⟩ <;>
    simp [frameDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, weight, level,
      hZ, hZab, hZa, hZb, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] <;>
    norm_num

/-- Two lists of the same four distinct elements differ by a permutation. -/
private theorem exists_perm_comp_eq {α : Type*} [DecidableEq α] {v w : Fin 4 → α}
    (hv : Function.Injective v) (h : Finset.univ.image v = Finset.univ.image w) :
    ∃ π : Equiv.Perm (Fin 4), v = w ∘ π := by
  have hmem : ∀ i, ∃ j, w j = v i := fun i => by
    simpa using (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ i) :
      v i ∈ Finset.univ.image w)
  choose g hg using hmem
  have hinj : Function.Injective g := fun i j e => hv (by rw [← hg i, ← hg j, e])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj),
    funext fun i => (hg i).symm⟩

variable {L : PreAbstractSimplicialComplex U}

/-- A simplex with four vertices of the cylinder over a complex of dimension two is, up to the
order of its vertices, one of the eight shapes over one of the given orders of a triangle. -/
theorem exists_shape_of_card_eq_four (hdim : ∀ s ∈ L.faces, s.card ≤ 3) {pos : Set (Fin 3 → U)}
    (hpos : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ L.faces →
      ![a, b, c] ∈ pos ∨ ![b, a, c] ∈ pos)
    {t : Finset (CollarVertex U U)} (ht : t ∈ (collar L L.faces singleton id).faces)
    (h4 : t.card = 4) :
    ∃ a b c, ![a, b, c] ∈ pos ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ (Z Zab Za Zb : {σ : Finset U // σ.Nonempty}), Z.1 = {a, b, c} ∧ Zab.1 = {a, b} ∧
        Za.1 = {a} ∧ Zb.1 = {b} ∧ ∃ w : Fin 4 → CollarVertex U U, Finset.univ.image w = t ∧
      (w = ![.bottom a, .bottom b, .bottom c, .centre Z] ∨
        w = ![.bottom b, .bottom a, .centre Zab, .centre Z] ∨
        w = ![.bottom a, .centre Za, .centre Zab, .centre Z] ∨
        w = ![.centre Zb, .bottom b, .centre Zab, .centre Z] ∨
        w = ![.top b, .top a, .top c, .centre Z] ∨
        w = ![.top a, .top b, .centre Zab, .centre Z] ∨
        w = ![.centre Za, .top a, .centre Zab, .centre Z] ∨
        w = ![.top b, .centre Zb, .centre Zab, .centre Z]) := by
  obtain ⟨-, hun, hends, hcentre⟩ := mem_collar_self.1 ht
  -- one of the two ends, and the part of the simplex there
  obtain ⟨e, he, hcar, hside, he'⟩ : ∃ e : U → CollarVertex U U, Function.Injective e ∧
      (∀ v, (e v).carrier = {v}) ∧ (∀ x ∈ t, (∃ v, e v = x) ∨ ∃ σ, centre σ = x) ∧
      (e = bottom ∨ e = top) := by
    by_cases h : ∃ u, top u ∈ t
    · obtain ⟨u, hu⟩ := h
      refine ⟨top, top_injective, fun _ => rfl, fun x hx => ?_, Or.inr rfl⟩
      rcases x with v | v | σ
      exacts [Or.inl ⟨v, rfl⟩, absurd hx (hends u v hu), Or.inr ⟨σ, rfl⟩]
    · refine ⟨bottom, bottom_injective, fun _ => rfl, fun x hx => ?_, Or.inl rfl⟩
      rcases x with v | v | σ
      exacts [absurd ⟨v, hx⟩ h, Or.inl ⟨v, rfl⟩, Or.inr ⟨σ, rfl⟩]
  set P : Finset U := t.preimage e he.injOn with hP
  set C : Finset {σ : Finset U // σ.Nonempty} := centrePart t with hC
  have hene : ∀ v σ, e v ≠ centre σ := fun v σ h => by
    rcases he' with rfl | rfl <;> simp at h
  have hmemP : ∀ {v}, v ∈ P ↔ e v ∈ t := fun {v} => by simp [hP]
  have hsplit : t = P.image e ∪ C.image centre := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, hmemP, hC, mem_centrePart]
    exact ⟨fun hx => (hside x hx).imp (fun ⟨v, hv⟩ => ⟨v, hv ▸ hx, hv⟩)
      fun ⟨σ, hσ⟩ => ⟨σ, hσ ▸ hx, hσ⟩, by rintro (⟨v, hv, rfl⟩ | ⟨σ, hσ, rfl⟩) <;> assumption⟩
  have hcard : P.card + C.card = 4 := by
    rw [← h4, hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ he,
      Finset.card_image_of_injective _ centre_injective]
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨v, -, rfl⟩ ⟨σ, -, hσ⟩
    exact hene v σ hσ.symm
  -- the chain of the centres
  have hPσ : ∀ σ ∈ C, P ⊆ σ.1 := fun σ hσ v hv => by
    rcases hcentre σ (mem_centrePart.1 hσ) (e v) (hmemP.1 hv) with h | ⟨τ, hτ, -⟩
    · rwa [hcar, Finset.singleton_subset_iff] at h
    · exact absurd hτ (hene v τ)
  have hchain : ∀ σ ∈ C, ∀ τ ∈ C, σ.1.card ≤ τ.1.card → σ.1 ⊆ τ.1 := fun σ hσ τ hτ h => by
    rcases hcentre τ (mem_centrePart.1 hτ) _ (mem_centrePart.1 hσ) with h' | ⟨ρ, hρ, h'⟩
    · exact h'
    · obtain rfl := centre.inj hρ
      exact (Finset.eq_of_subset_of_card_le h' h).ge
  have hinj : Set.InjOn (fun σ : {σ : Finset U // σ.Nonempty} => σ.1.card) C := fun σ hσ τ hτ h =>
    Subtype.ext (Finset.eq_of_subset_of_card_le (hchain σ hσ τ hτ h.le) h.ge)
  have hsub : C.image (fun σ => σ.1.card) ⊆ Finset.Icc (max 1 P.card) 3 := by
    intro k hk
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_Icc.2 ⟨max_le σ.2.card_pos (Finset.card_le_card (hPσ σ hσ)),
      hdim _ (mem_faces_of_subset hun
        (Finset.subset_biUnion_of_mem carrier (mem_centrePart.1 hσ)) σ.2)⟩
  have hC4 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hC4
  have hp1 : 1 ≤ P.card := by omega
  have hP3 : P.card ≤ 3 := by
    rcases P.eq_empty_or_nonempty with h | h
    · simp [h]
    refine hdim _ (mem_faces_of_subset hun (fun v hv => ?_) h)
    exact Finset.mem_biUnion.2 ⟨e v, hmemP.1 hv, by simp [hcar]⟩
  have hfull : C.image (fun σ => σ.1.card) = Finset.Icc P.card 3 := by
    rw [max_eq_right hp1] at hsub
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hget : ∀ k, P.card ≤ k → k ≤ 3 → ∃ σ ∈ C, σ.1.card = k ∧
      ∀ τ ∈ C, τ.1.card = k → τ = σ := fun k h1 h3 => by
    have hk : k ∈ C.image fun σ => σ.1.card := hfull ▸ Finset.mem_Icc.2 ⟨h1, h3⟩
    obtain ⟨σ, hσ, hk⟩ := Finset.mem_image.1 hk
    exact ⟨σ, hσ, hk, fun τ hτ h => hinj hτ hσ (h.trans hk.symm)⟩
  have hCk : ∀ τ ∈ C, P.card ≤ τ.1.card ∧ τ.1.card ≤ 3 := fun τ hτ =>
    Finset.mem_Icc.1 (hfull ▸ Finset.mem_image_of_mem (fun σ => σ.1.card) hτ)
  obtain ⟨Z, hZC, hZ3, hZu⟩ := hget 3 hP3 le_rfl
  have hZL : Z.1 ∈ L.faces :=
    mem_faces_of_subset hun (Finset.subset_biUnion_of_mem carrier (mem_centrePart.1 hZC)) Z.2
  have himg : ∀ {w : Fin 4 → CollarVertex U U}, Finset.univ.image w =
      {w 0, w 1, w 2, w 3} := fun {w} => by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  obtain hp | hp | hp : P.card = 3 ∨ P.card = 2 ∨ P.card = 1 := by omega
  · have hPZ : P = Z.1 := Finset.eq_of_subset_of_card_le (hPσ Z hZC) (by omega)
    obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.1 hZ3
    have hCeq : C = {Z} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hZC, fun τ hτ => hZu τ hτ (by have := hCk τ hτ; omega)⟩
    obtain ⟨a, b, c, hor, hab, hac, hbc, habc⟩ : ∃ a b c, ![a, b, c] ∈ pos ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Z.1 = {a, b, c} := by
      rcases hpos a b c hab hac hbc (habc ▸ hZL) with h | h
      exacts [⟨a, b, c, h, hab, hac, hbc, habc⟩,
        ⟨b, a, c, h, hab.symm, hbc, hac, habc.trans (Finset.insert_comm ..)⟩]
    refine ⟨a, b, c, hor, hab, hac, hbc, Z, ⟨_, Finset.insert_nonempty a {b}⟩,
      ⟨_, Finset.singleton_nonempty a⟩, ⟨_, Finset.singleton_nonempty b⟩, habc, rfl, rfl, rfl, ?_⟩
    rcases he' with rfl | rfl
    · refine ⟨_, ?_, Or.inl rfl⟩
      rw [himg, hsplit, hPZ, habc, hCeq]
      ext x
      simp
    · refine ⟨_, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      rw [himg, hsplit, hPZ, habc, hCeq]
      ext x
      simp
      tauto
  · obtain ⟨Y, hYC, hY2, hYu⟩ := hget 2 (by omega) (by omega)
    have hPY : P = Y.1 := Finset.eq_of_subset_of_card_le (hPσ Y hYC) (by omega)
    obtain ⟨a, b, hab, hY⟩ := Finset.card_eq_two.1 hY2
    have hYZ := hchain Y hYC Z hZC (by omega)
    obtain ⟨c, hc, hcY⟩ : ∃ c ∈ Z.1, c ∉ Y.1 := Finset.not_subset.1 fun h => by
      have := Finset.card_le_card h
      omega
    rw [hY] at hYZ hcY
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcY
    have habc : Z.1 = {a, b, c} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (hYZ (by simp))
        (Finset.insert_subset (hYZ (by simp)) (Finset.singleton_subset_iff.2 hc)))
      (by rw [hZ3, Finset.card_eq_three.2 ⟨a, b, c, hab, Ne.symm hcY.1, Ne.symm hcY.2, rfl⟩])).symm
    have hCeq : C = {Y, Z} := by
      ext τ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hτ => ?_, by rintro (rfl | rfl) <;> assumption⟩
      obtain ⟨h1, h2⟩ := hCk τ hτ
      exact (show τ.1.card = 2 ∨ τ.1.card = 3 by omega).imp (hYu τ hτ) (hZu τ hτ)
    obtain ⟨a, b, c, hor, hab, hac, hbc, habc, hY⟩ : ∃ a b c, ![a, b, c] ∈ pos ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Z.1 = {a, b, c} ∧ Y.1 = {a, b} := by
      rcases hpos a b c hab (Ne.symm hcY.1) (Ne.symm hcY.2) (habc ▸ hZL) with h | h
      exacts [⟨a, b, c, h, hab, Ne.symm hcY.1, Ne.symm hcY.2, habc, hY⟩,
        ⟨b, a, c, h, hab.symm, Ne.symm hcY.2, Ne.symm hcY.1,
          habc.trans (Finset.insert_comm ..), hY.trans (Finset.pair_comm ..)⟩]
    refine ⟨a, b, c, hor, hab, hac, hbc, Z, Y, ⟨_, Finset.singleton_nonempty a⟩,
      ⟨_, Finset.singleton_nonempty b⟩, habc, hY, rfl, rfl, ?_⟩
    rcases he' with rfl | rfl
    · refine ⟨_, ?_, Or.inr (Or.inl rfl)⟩
      rw [himg, hsplit, hPY, hY, hCeq]
      ext x
      simp
      tauto
    · refine ⟨_, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
      rw [himg, hsplit, hPY, hY, hCeq]
      ext x
      simp
      tauto
  · obtain ⟨X, hXC, hX1, hXu⟩ := hget 1 (by omega) (by omega)
    obtain ⟨Y, hYC, hY2, hYu⟩ := hget 2 (by omega) (by omega)
    have hPX : P = X.1 := Finset.eq_of_subset_of_card_le (hPσ X hXC) (by omega)
    obtain ⟨a, hX⟩ := Finset.card_eq_one.1 hX1
    have hXY := hchain X hXC Y hYC (by omega)
    have hYZ := hchain Y hYC Z hZC (by omega)
    rw [hX, Finset.singleton_subset_iff] at hXY
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < Y.1.card) a
    have hY : Y.1 = {a, b} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hXY (Finset.singleton_subset_iff.2 hb))
      (by rw [hY2, Finset.card_pair hba.symm])).symm
    obtain ⟨c, hc, hcY⟩ : ∃ c ∈ Z.1, c ∉ Y.1 := Finset.not_subset.1 fun h => by
      have := Finset.card_le_card h
      omega
    rw [hY] at hYZ hcY
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcY
    have habc : Z.1 = {a, b, c} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (hYZ (by simp))
        (Finset.insert_subset (hYZ (by simp)) (Finset.singleton_subset_iff.2 hc)))
      (by rw [hZ3, Finset.card_eq_three.2
        ⟨a, b, c, hba.symm, Ne.symm hcY.1, Ne.symm hcY.2, rfl⟩])).symm
    have hCeq : C = {X, Y, Z} := by
      ext τ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hτ => ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
      obtain ⟨h1, h2⟩ := hCk τ hτ
      exact (show τ.1.card = 1 ∨ τ.1.card = 2 ∨ τ.1.card = 3 by omega).imp (hXu τ hτ)
        (Or.imp (hYu τ hτ) (hZu τ hτ))
    rcases hpos a b c hba.symm (Ne.symm hcY.1) (Ne.symm hcY.2) (habc ▸ hZL) with h | h
    · refine ⟨a, b, c, h, hba.symm, Ne.symm hcY.1, Ne.symm hcY.2, Z, Y, X,
        ⟨_, Finset.singleton_nonempty b⟩, habc, hY, hX, rfl, ?_⟩
      rcases he' with rfl | rfl
      · refine ⟨_, ?_, Or.inr (Or.inr (Or.inl rfl))⟩
        rw [himg, hsplit, hPX, hX, hCeq]
        ext x
        simp
        tauto
      · refine ⟨_, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
        rw [himg, hsplit, hPX, hX, hCeq]
        ext x
        simp
        tauto
    · refine ⟨b, a, c, h, hba, Ne.symm hcY.2, Ne.symm hcY.1, Z, Y,
        ⟨_, Finset.singleton_nonempty b⟩, X, habc.trans (Finset.insert_comm ..),
        hY.trans (Finset.pair_comm ..), rfl, hX, ?_⟩
      rcases he' with rfl | rfl
      · refine ⟨_, ?_, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
        rw [himg, hsplit, hPX, hX, hCeq]
        ext x
        simp
        tauto
      · refine ⟨_, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩
        rw [himg, hsplit, hPX, hX, hCeq]
        ext x
        simp
        tauto

/-- **The tetrahedra of the cylinder and their frames.**  For some given order of the triangle
below it, an order of a tetrahedron is one of `collarOrderings` exactly when its frame is
positive, and no frame is degenerate. -/
theorem exists_collarOrderings_iff_frameDet_pos (hdim : ∀ s ∈ L.faces, s.card ≤ 3)
    {pos : Set (Fin 3 → U)}
    (hpos : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ L.faces →
      ![a, b, c] ∈ pos ∨ ![b, a, c] ∈ pos)
    (hinj : ∀ p ∈ pos, Function.Injective p)
    {v : Fin 4 → CollarVertex U U} (hv : Function.Injective v)
    (hf : Finset.univ.image v ∈ (collar L L.faces singleton id).faces) :
    ∃ a b c, ![a, b, c] ∈ pos ∧ (Finset.univ.image v).biUnion carrier = {a, b, c} ∧
      frameDet b c v ≠ 0 ∧ (v ∈ collarOrderings id pos ↔ 0 < frameDet b c v) := by
  classical
  by_cases hmem : v ∈ collarOrderings id pos
  · obtain ⟨a, b, c, π, hor, hπ, Z, Zab, Za, Zb, hZ, hZab, hZa, hZb, hw⟩ := id hmem
    have hd := hinj _ hor
    have hab : a ≠ b := hd.ne (a₁ := 0) (a₂ := 1) (by decide)
    have hac : a ≠ c := hd.ne (a₁ := 0) (a₂ := 2) (by decide)
    have hbc : b ≠ c := hd.ne (a₁ := 1) (a₂ := 2) (by decide)
    obtain ⟨w, hw', rfl⟩ : ∃ w : Fin 4 → CollarVertex U U,
        (w = ![.bottom a, .bottom b, .bottom c, .centre Z] ∨
          w = ![.bottom b, .bottom a, .centre Zab, .centre Z] ∨
          w = ![.bottom a, .centre Za, .centre Zab, .centre Z] ∨
          w = ![.centre Zb, .bottom b, .centre Zab, .centre Z] ∨
          w = ![.top b, .top a, .top c, .centre Z] ∨
          w = ![.top a, .top b, .centre Zab, .centre Z] ∨
          w = ![.centre Za, .top a, .centre Zab, .centre Z] ∨
          w = ![.top b, .centre Zb, .centre Zab, .centre Z]) ∧ v = w ∘ π :=
      ⟨v ∘ ⇑π.symm, by
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Function.comp_assoc], by simp [Function.comp_assoc]⟩
    obtain ⟨hd', hu⟩ := frameDet_pos_of_shape hab hac hbc hZ hZab hZa hZb hw'
    have hpos' : 0 < frameDet b c (w ∘ π) := by rw [frameDet_comp, hπ]; simpa using hd'
    refine ⟨a, b, c, hor, ?_, hpos'.ne', iff_of_true hmem hpos'⟩
    rw [← hu, ← Finset.image_image, Finset.image_univ_equiv]
  · obtain ⟨a, b, c, hor, hab, hac, hbc, Z, Zab, Za, Zb, hZ, hZab, hZa, hZb, w, himg, hw⟩ :=
      exists_shape_of_card_eq_four hdim hpos hf
        (by rw [Finset.card_image_of_injective _ hv]; rfl)
    obtain ⟨π, rfl⟩ := exists_perm_comp_eq hv himg.symm
    obtain ⟨hd', hu⟩ := frameDet_pos_of_shape hab hac hbc hZ hZab hZa hZb hw
    refine ⟨a, b, c, hor, by rw [← himg, hu], ?_, iff_of_false hmem ?_⟩
    · rw [frameDet_comp]
      exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hd'.ne'
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
    · refine absurd ⟨a, b, c, π, hor, h1, Z, Zab, Za, Zb, hZ, hZab, hZa, hZb, ?_⟩ hmem
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [frameDet_comp, h1]
      simp [hd'.le]

end PreAbstractSimplicialComplex
