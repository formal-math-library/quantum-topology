/-
The piece coordinates of a surface solve the matching equations.
-/
import Canon.Lemmas.NormalSurface.Gluing.PieceWeight

/-!
# Piece coordinates solve the matching equations

A piece meets an edge of a face in as many points as it leaves arcs around the two ends of the
edge.  Glued edges are crossed in corresponding points, so glued faces have equal numbers of arcs
around the two ends of each of their three edges, hence around each corner
(`TetrahedralGluing.solvesAll_of_hasPieceCoordinates`).
-/

open Set

namespace NormalSurface

/-- A piece meets an edge of a face in as many points as it leaves arcs around its two ends. -/
theorem encard_inter_edgeOf {k : Fin 10} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsPieceOfType k D) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (D ∩ edgeOf b c).encard = ((arcNumber k a b + arcNumber k a c : ℕ) : ℕ∞) := by
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left k =>
    rw [show Fin.castAdd 3 k = k.castLE (by norm_num) from rfl] at h ⊢
    rw [isPieceOfType_disc] at h
    rw [arcNumber_add_arcNumber_disc k a b c hab hac hbc]
    have hD : IsNormalDisc D := h.isNormalDisc
      (by fin_cases k <;> simp [separatedCorners]) (by fin_cases k <;> decide)
    split_ifs with hsep
    · obtain ⟨p, hp⟩ := (h.inter_edgeOf_nonempty_iff hbc).2 hsep
      rw [(hD.inter_edgeOf_subsingleton hbc).eq_singleton_of_mem hp, encard_singleton]
      rfl
    · rw [not_nonempty_iff_eq_empty.1 fun hne => hsep ((h.inter_edgeOf_nonempty_iff hbc).1 hne),
        encard_empty]
      rfl
  | right k =>
    rw [arcNumber_add_arcNumber_octagon k a b c hab hac hbc]
    rw [isPieceOfType_octagon] at h
    have hcomm : ∀ i j : Fin 4, edgeOf i j = edgeOf j i := fun i j => by
      ext y; exact forall_congr' fun _ => forall_comm
    split_ifs with hd
    · refine le_antisymm (h.encard_inter_edgeOf_le hbc) ?_
      have hsub : ¬ (D ∩ edgeOf b c).Subsingleton := by
        have hpair : ∀ i j : Fin 4, ({b, c} : Finset (Fin 4)) = {i, j} →
            edgeOf b c = edgeOf i j := fun i j e => by
          have hb : b = i ∨ b = j := by simpa using (Finset.ext_iff.1 e b).1 (by simp)
          have hc : c = i ∨ c = j := by simpa using (Finset.ext_iff.1 e c).1 (by simp)
          rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
          · exact absurd rfl hbc
          · rfl
          · exact hcomm _ _
          · exact absurd rfl hbc
        rcases hd with e | e
        · rw [hpair _ _ e]; exact h.two_le_edge.1
        · rw [hpair _ _ e]; exact h.two_le_edge.2
      rw [← encard_le_one_iff_subsingleton, not_le] at hsub
      exact Order.add_one_le_of_lt hsub
    · suffices h1 : ∃! p, p ∈ D ∩ edgeOf b c by
        obtain ⟨p, hp, huniq⟩ := h1
        rw [eq_singleton_iff_unique_mem.2 ⟨hp, huniq⟩, encard_singleton]
        rfl
      obtain ⟨i, hi⟩ := (octagonPerm k).surjective b
      obtain ⟨j, hj⟩ := (octagonPerm k).surjective c
      subst hi hj
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hbc
          | exact absurd (Or.inl rfl) hd
          | exact absurd (Or.inr rfl) hd
          | exact absurd (Or.inl (Finset.pair_comm _ _)) hd
          | exact absurd (Or.inr (Finset.pair_comm _ _)) hd
          | exact h.once_edge (by decide) (by decide)
          | (rw [hcomm]; exact h.once_edge (by decide) (by decide))

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- A surface with piece coordinates meets an edge of a face in as many points as there are arcs
around its two ends. -/
theorem encard_tetrahedronPart_inter_edgeOf {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) (t : τ) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (g.tetrahedronPart t S ∩ edgeOf b c).encard =
      ((arcSum x (t, a) b + arcSum x (t, a) c : ℕ) : ℕ∞) := by
  classical
  obtain ⟨D, hD, hdisj, hpart⟩ := h t
  rw [hpart, iUnion_inter, encard_iUnion_of_finite fun p q hpq =>
    (hdisj hpq).mono inter_subset_left inter_subset_left, finsum_eq_sum_of_fintype]
  simp only [encard_inter_edgeOf (hD _) hab hac hbc, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, arcSum, ← Finset.sum_add_distrib]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Glued edges are crossed equally often. -/
theorem encard_tetrahedronPart_inter_edgeOf_partner (S : Set g.space) (t : τ) {a b c : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) :
    (g.tetrahedronPart (g.partner (t, a)).1 S ∩
        edgeOf (g.vertexMap (t, a) b) (g.vertexMap (t, a) c)).encard =
      (g.tetrahedronPart t S ∩ edgeOf b c).encard := by
  set σ := g.vertexMap (t, a)
  let f : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun y =>
    ⟨fun i => (y : Fin 4 → ℝ) (σ.symm i), fun i => coord_nonneg y _,
      (Equiv.sum_comp σ.symm _).trans (coord_sum y)⟩
  have hf : ∀ y i, (f y : Fin 4 → ℝ) (σ i) = (y : Fin 4 → ℝ) i := fun y i =>
    congrArg (y : Fin 4 → ℝ) (σ.symm_apply_apply i)
  have hfinj : Function.Injective f := fun y z e => Subtype.ext <| funext fun i => by
    exact (hf y i).symm.trans ((congrArg (fun w : stdSimplex ℝ (Fin 4) =>
      (w : Fin 4 → ℝ) (σ i)) e).trans (hf z i))
  have hmem : ∀ y : stdSimplex ℝ (Fin 4), (y : Fin 4 → ℝ) a = 0 →
      (f y ∈ g.tetrahedronPart (g.partner (t, a)).1 S ↔ y ∈ g.tetrahedronPart t S) := fun y hy => by
    have hglue : g.Glued ⟨t, y⟩ ⟨(g.partner (t, a)).1, f y⟩ := ⟨a, hy, rfl, hf y⟩
    exact iff_of_eq (congrArg (· ∈ S) (Quot.sound hglue).symm)
  have himage : g.tetrahedronPart (g.partner (t, a)).1 S ∩ edgeOf (σ b) (σ c) =
      f '' (g.tetrahedronPart t S ∩ edgeOf b c) := by
    ext z
    constructor
    · rintro ⟨hz, hze⟩
      let y : stdSimplex ℝ (Fin 4) := ⟨fun i => (z : Fin 4 → ℝ) (σ i), fun i => coord_nonneg z _,
        (Equiv.sum_comp σ _).trans (coord_sum z)⟩
      have hfy : f y = z :=
        Subtype.ext <| funext fun i => congrArg (z : Fin 4 → ℝ) (σ.apply_symm_apply i)
      have hye : y ∈ edgeOf b c := fun i hib hic =>
        hze _ (σ.injective.ne hib) (σ.injective.ne hic)
      exact ⟨y, ⟨(hmem y (hye a hab hac)).1 (hfy.symm ▸ hz), hye⟩, hfy⟩
    · rintro ⟨y, ⟨hy, hye⟩, rfl⟩
      refine ⟨(hmem y (hye a hab hac)).2 hy, fun i hib hic => ?_⟩
      obtain ⟨i, rfl⟩ := σ.surjective i
      rw [hf]
      exact hye i (fun e => hib (e ▸ rfl)) fun e => hic (e ▸ rfl)
  rw [himage, hfinj.encard_image]

/-- The piece coordinates of a surface solve the matching equations. -/
theorem arcSum_eq_of_hasPieceCoordinates {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) (f : τ × Fin 4) (b : Fin 4) :
    arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b) := by
  obtain ⟨t, a⟩ := f
  have hσa : g.vertexMap (t, a) a = (g.partner (t, a)).2 := g.vertexMap_self (t, a)
  have hedge : ∀ b c, a ≠ b → a ≠ c → b ≠ c → arcSum x (t, a) b + arcSum x (t, a) c =
      arcSum x (g.partner (t, a)) (g.vertexMap (t, a) b) +
        arcSum x (g.partner (t, a)) (g.vertexMap (t, a) c) := fun b c hab hac hbc => by
    have h1 := g.encard_tetrahedronPart_inter_edgeOf h t hab hac hbc
    have h2 := g.encard_tetrahedronPart_inter_edgeOf h (g.partner (t, a)).1
      (a := (g.partner (t, a)).2) (hσa ▸ (g.vertexMap (t, a)).injective.ne hab)
      (hσa ▸ (g.vertexMap (t, a)).injective.ne hac) ((g.vertexMap (t, a)).injective.ne hbc)
    rw [g.encard_tetrahedronPart_inter_edgeOf_partner S t hab hac, h1] at h2
    exact_mod_cast h2
  rcases eq_or_ne a b with rfl | hab
  · simp [arcSum, arcNumber, hσa]
  obtain ⟨c, d, hac, had, hbc, hbd, hcd⟩ :=
    (by decide : ∀ a b : Fin 4, a ≠ b → ∃ c d, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) a b hab
  have h1 := hedge b c hab hac hbc
  have h2 := hedge b d hab had hbd
  have h3 := hedge c d hac had hcd
  omega

/-- The piece coordinates of a surface are a solution of the matching equations. -/
theorem solvesAll_of_hasPieceCoordinates {n : ℕ} (g : TetrahedralGluing (Fin n)) {S : Set g.space}
    {x : Fin n × Fin 10 → ℕ} (h : g.HasPieceCoordinates S x) :
    SolvesAll g.matchingEquations x :=
  (g.solvesAll_matchingEquations_iff x).2 fun f b => g.arcSum_eq_of_hasPieceCoordinates h f b

end TetrahedralGluing
