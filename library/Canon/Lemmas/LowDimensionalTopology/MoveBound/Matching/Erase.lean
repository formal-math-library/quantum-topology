/-
Surfaces given by chord systems without some of their components.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Flags
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Canon.Lemmas.NormalSurfaces.Pattern.Birth

/-!
# Erasing closed parts

A set of interior points that is closed under the pairings of all levels carries closed components.
Without them the surface is still one of discs and spheres.
-/

namespace LowDimensionalTopology.Matching

open Equiv FlagSurface NormalSurfaces.Knottedness NormalSurfaces.FlagMove

variable {n : ℕ} {R : Rim n}

/-- The points of a level without some interior points. -/
theorem mem_levelPts_sdiff {pts X : Finset (Fin n × ℤ)} {k : ZMod n} {p : Point n} :
    p ∈ R.levelPts (pts \ X) k ↔ p ∈ R.levelPts pts k ∧ ∀ x ∈ X, p ≠ .inl x := by
  rcases p with x | x
  · simp
  · simp

namespace Sheet

variable (S : Sheet R)

/-- A set of interior points is closed under the pairings. -/
def IsClosedPart (X : Finset (Fin n × ℤ)) : Prop :=
  X ⊆ S.pts ∧ ∀ k, ∀ x ∈ X, ∃ y ∈ X, S.mate k (.inl x) = .inl y

variable {S} {X : Finset (Fin n × ℤ)}

/-- A chord keeps away from a closed set when its other end does. -/
theorem IsClosedPart.mate_ne (h : S.IsClosedPart X) {k : ZMod n} {p : Point n}
    (hp : p ∈ R.levelPts S.pts k) (hX : ∀ x ∈ X, p ≠ .inl x) :
    ∀ x ∈ X, S.mate k p ≠ .inl x := fun x hx e => by
  obtain ⟨y, hy, hxy⟩ := h.2 k x hx
  exact hX y hy (by rw [← hxy, ← e, S.mate_mate k p hp])

/-- The surface without a closed set of interior points. -/
abbrev erase (S : Sheet R) (X : Finset (Fin n × ℤ)) (h : S.IsClosedPart X) : Sheet R where
  pts := S.pts \ X
  mate := S.mate
  mate_mem k p hp := by
    obtain ⟨hp, hX⟩ := mem_levelPts_sdiff.1 hp
    exact mem_levelPts_sdiff.2 ⟨S.mate_mem k p hp, h.mate_ne hp hX⟩
  mate_mate k p hp := S.mate_mate k p (mem_levelPts_sdiff.1 hp).1
  mate_ne k p hp := S.mate_ne k p (mem_levelPts_sdiff.1 hp).1
  noncrossing k p hp q hq :=
    S.noncrossing k p (mem_levelPts_sdiff.1 hp).1 q (mem_levelPts_sdiff.1 hq).1
  mate_start := S.mate_start
  mate_end := S.mate_end

/-- **Without a closed set of interior points discs and spheres remain.** -/
theorem isSpherical_erase [NeZero n] (hS : S.IsSpherical) (h : S.IsClosedPart X) :
    (S.erase X h).IsSpherical := by
  classical
  let K : Set (R.Flag S.pts × Bool) := {u | ∀ x ∈ X, u.1.1.2.1 ≠ .inl x}
  have h₀ : ∀ u, S.doubleEnd u ∈ K ↔ u ∈ K := fun u => by
    refine ⟨fun hu => ?_, fun hu => h.mate_ne u.1.2.1 hu⟩
    have := h.mate_ne (S.mate_mem _ _ u.1.2.1) hu
    rwa [S.mate_mate _ _ u.1.2.1] at this
  have hnext : ∀ (q : Point n) x, (next q = .inl x ↔ q = .inl x) ∧
      (next.symm q = .inl x ↔ q = .inl x) := fun q x => by
    rw [Equiv.symm_apply_eq, ← Equiv.eq_symm_apply]
    simp
  have h₁ : ∀ u, doublePerm (R.changeSide S.pts) u ∈ K ↔ u ∈ K := by
    rintro ⟨⟨⟨k, p, b⟩, hp⟩, t⟩
    cases b <;> exact forall₂_congr fun x _ => not_congr (by
      first | exact (hnext p x).1 | exact (hnext p x).2)
  have h₂ : ∀ u, S.doublePolygon u ∈ K ↔ u ∈ K := fun u => by
    rw [doubleSwap_apply]
    by_cases hu : R.changePolygon S.pts u.1 = u.1
    · rw [if_pos hu]; exact Iff.rfl
    · rw [if_neg hu]
      simp only [K, Set.mem_ofPred_eq, Rim.changePolygon_val]
      split <;> exact Iff.rfl
  have hmem : ∀ u : R.Flag (S.pts \ X) × Bool,
      u.1.1.2.1 ∈ R.levelPts S.pts u.1.1.1 ∧ R.Meets u.1.1.2.1 u.1.1.2.2 :=
    fun u => ⟨(mem_levelPts_sdiff.1 u.1.2.1).1, u.1.2.2⟩
  let e : R.Flag (S.pts \ X) × Bool ≃ K :=
    { toFun := fun u => ⟨(⟨u.1.1, hmem u⟩, u.2), (mem_levelPts_sdiff.1 u.1.2.1).2⟩
      invFun := fun u => (⟨u.1.1.1, mem_levelPts_sdiff.2 ⟨u.1.1.2.1, u.2⟩, u.1.1.2.2⟩, u.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hK := S.isBorderedSurface.isFlagSurface_double
  have hsum := defect_eq_add (r₀ := S.doubleEnd) (r₁ := doublePerm (R.changeSide S.pts))
    (r₂ := S.doublePolygon) h₀ h₁ h₂
  have hge := defect_nonneg (isFlagSurface_subtypePerm hK h₀ h₁ h₂)
  have hge' := defect_nonneg (isFlagSurface_subtypePerm hK (apply_mem_compl_iff h₀)
    (apply_mem_compl_iff h₁) (apply_mem_compl_iff h₂))
  have heq := defect_congr (r₀ := (S.erase X h).doubleEnd)
    (r₁ := doublePerm (R.changeSide (S.pts \ X))) (r₂ := (S.erase X h).doublePolygon) e
    (s₀ := S.doubleEnd.subtypePerm h₀) (s₁ := (doublePerm (R.changeSide S.pts)).subtypePerm h₁)
    (s₂ := S.doublePolygon.subtypePerm h₂)
    (fun u => rfl) (fun u => rfl) fun u => by
      refine Subtype.ext ?_
      show ((⟨((S.erase X h).doublePolygon u).1.1, _⟩, _) : R.Flag S.pts × Bool) =
        S.doublePolygon (⟨u.1.1, hmem u⟩, u.2)
      by_cases hu : R.Meets u.1.1.2.1 (!u.1.1.2.2)
      · have a₁ : R.changePolygon (S.pts \ X) u.1 ≠ u.1 := fun e =>
          (R.changePolygon_eq_self_iff _ _).1 e hu
        have a₂ : R.changePolygon S.pts ⟨u.1.1, hmem u⟩ ≠ ⟨u.1.1, hmem u⟩ := fun e =>
          (R.changePolygon_eq_self_iff _ _).1 e hu
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [doubleSwap_apply, if_neg a₁, if_neg a₂, Rim.changePolygon_val]
        · simp only [doubleSwap_apply, if_neg a₁, if_neg a₂]
      · have a₁ : R.changePolygon (S.pts \ X) u.1 = u.1 :=
          (R.changePolygon_eq_self_iff _ _).2 hu
        have a₂ : R.changePolygon S.pts ⟨u.1.1, hmem u⟩ = ⟨u.1.1, hmem u⟩ :=
          (R.changePolygon_eq_self_iff _ _).2 hu
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [doubleSwap_apply, if_pos a₁, if_pos a₂]
        · simp only [doubleSwap_apply, if_pos a₁, if_pos a₂]
  unfold Sheet.IsSpherical NormalSurfaces.FlagMove.IsSpherical at hS ⊢
  refine heq.trans ?_
  linarith [hsum.symm.trans hS]

end Sheet

end LowDimensionalTopology.Matching
