/-
The number of pieces of a surface is bounded by its weight.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations

/-!
# Pieces bounded by the weight

Glued points have the same coordinates up to their order, so a point of the glued space comes from
at most `24` points of one tetrahedron.  Every piece crosses an edge, hence each coordinate of a
surface of weight `w` is at most `24 * w`: only finitely many coordinates have a given weight.
-/

open Set

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- Points with the same image in the glued space have the same coordinates up to a reordering of
the corners. -/
theorem exists_perm_of_mk_eq {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued p = Quot.mk g.Glued q) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i, (q.2 : Fin 4 → ℝ) (π i) = (p.2 : Fin 4 → ℝ) i := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel x y hxy => exact ⟨_, hxy.choose_spec.2.2⟩
  | refl x => exact ⟨1, fun _ => rfl⟩
  | symm x y _ ih =>
    obtain ⟨π, hπ⟩ := ih
    exact ⟨π.symm, fun i => by simpa using (hπ (π.symm i)).symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨π, hπ⟩ := ih₁
    obtain ⟨ρ, hρ⟩ := ih₂
    exact ⟨ρ * π, fun i => (hρ (π i)).trans (hπ i)⟩

/-- A surface meets an edge of a tetrahedron in at most `24` times as many points as its weight. -/
theorem encard_inter_edgeOf_le_surfaceWeight (S : Set g.space) (t : τ) {a b : Fin 4}
    (hab : a ≠ b) :
    (g.tetrahedronPart t S ∩ edgeOf a b).encard ≤ 24 * g.surfaceWeight S := by
  classical
  set q : stdSimplex ℝ (Fin 4) → g.space := fun y => Quot.mk g.Glued ⟨t, y⟩
  set T := g.tetrahedronPart t S ∩ edgeOf a b
  have himage : q '' T ⊆ S ∩ ⋃ (t : τ) (F : Finset (Fin 4)) (_ : F.card = 2), g.simplexSet t F := by
    rintro _ ⟨y, ⟨hy, hye⟩, rfl⟩
    refine ⟨hy, mem_iUnion.2 ⟨t, mem_iUnion₂.2 ⟨{a, b}, Finset.card_pair hab, y, ?_, rfl⟩⟩⟩
    exact fun i hi => hye i (fun e => hi (by simp [e])) fun e => hi (by simp [e])
  rcases eq_or_ne (g.surfaceWeight S) ⊤ with htop | htop
  · simp [htop]
  have hfinI : (q '' T).Finite :=
    encard_lt_top_iff.1 ((encard_le_encard himage).trans_lt htop.lt_top)
  refine le_trans ?_ (mul_le_mul le_rfl (encard_le_encard himage) zero_le zero_le)
  have hsub : T ⊆ ⋃ z ∈ hfinI.toFinset, T ∩ q ⁻¹' {z} := fun y hy =>
    mem_biUnion (hfinI.mem_toFinset.2 (mem_image_of_mem q hy)) ⟨hy, rfl⟩
  refine ((encard_le_encard hsub).trans (Finset.set_encard_biUnion_le _ _)).trans ?_
  rw [hfinI.encard_eq_coe_toFinset_card, mul_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
  obtain ⟨y, -, rfl⟩ := hfinI.mem_toFinset.1 hz
  have hfib : T ∩ q ⁻¹' {q y} ⊆ range fun π : Equiv.Perm (Fin 4) =>
      (⟨fun i => (y : Fin 4 → ℝ) (π i), fun i => coord_nonneg y _,
        (Equiv.sum_comp π _).trans (coord_sum y)⟩ : stdSimplex ℝ (Fin 4)) := by
    rintro z ⟨-, hz⟩
    obtain ⟨π, hπ⟩ := g.exists_perm_of_mk_eq (p := ⟨t, y⟩) (q := ⟨t, z⟩) (Eq.symm hz)
    exact ⟨π.symm, Subtype.ext <| funext fun i =>
      (hπ (π.symm i)).symm.trans (congrArg (z : Fin 4 → ℝ) (π.apply_symm_apply i))⟩
  refine (encard_le_encard hfib).trans ?_
  rw [← image_univ]
  refine (encard_image_le _ _).trans ?_
  rw [encard_univ]
  simp [Fintype.card_perm, Nat.factorial]

/-- Each piece coordinate of a surface is at most `24` times its weight. -/
theorem HasPieceCoordinates.apply_le {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) (t : τ) (k : Fin 10) :
    (x (t, k) : ℕ∞) ≤ 24 * g.surfaceWeight S := by
  obtain ⟨a, b, c, hab, hac, hbc, hpos⟩ :=
    (by decide : ∀ k : Fin 10, ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      0 < arcNumber k a b + arcNumber k a c) k
  refine le_trans ?_ (g.encard_inter_edgeOf_le_surfaceWeight S t hbc)
  rw [g.encard_tetrahedronPart_inter_edgeOf h t hab hac hbc, Nat.cast_le]
  simp only [arcSum, ← Finset.sum_add_distrib]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  rw [← add_mul]
  exact Nat.le_mul_of_pos_left _ hpos

end TetrahedralGluing
