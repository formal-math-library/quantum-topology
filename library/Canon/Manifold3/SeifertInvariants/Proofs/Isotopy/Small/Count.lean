/-
The count of returning arcs at a multiplicity without a partner.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.EulerNumber
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreBand.Count
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Level
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists

/-!
# Some arc returns

The group of a small fibration has no homomorphism onto the integers, so the slopes of blocks with
such invariants do not sum to zero. Hence, by the count of spanning arcs, the band of a core whose
multiplicity has no partner in the exceptional configurations has a returning arc on every regular
level in the range of the knot.

## Main results

* `Manifold3.SeifertIsotopy.sum_slope_ne_zero_of_isSmallBase`
* `Manifold3.SeifertIsotopy.exists_returning_arc`
-/

open Set Function Filter Topology NormalSurfaces.SeifertClass
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- The group of three cone points on the sphere has no character to the integers unless the
Euler number is zero. -/
theorem hom_eq_one_of_euler_ne_zero {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} {b : ℤ} (hα : ∀ i, α i ≠ 0)
    (he : (b : ℚ) + ∑ i, (β i : ℚ) / α i ≠ 0)
    (f : SeifertGroup true 0 α β b →* Multiplicative ℤ) : f = 1 := by
  set v : Fin 3 → ℤ := fun i => (f (PresentedGroup.of (some (cone i)))).toAdd
  set y : ℤ := (f (PresentedGroup.of none)).toAdd
  have hrel : ∀ w ∈ seifertRels true 0 α β b,
      (FreeGroup.lift (fun a => f (PresentedGroup.of a)) w).toAdd = 0 := fun w hw => by
    have h : FreeGroup.lift (fun a => f (PresentedGroup.of a)) =
        f.comp (PresentedGroup.mk (seifertRels true 0 α β b)) := by
      refine FreeGroup.ext_hom _ _ fun a => ?_
      simp only [FreeGroup.lift_apply_of, MonoidHom.comp_apply]
      rfl
    rw [h, MonoidHom.comp_apply, PresentedGroup.one_of_mem hw, map_one, toAdd_one]
  have hc : ∀ i, (α i : ℤ) * v i + β i * y = 0 := fun i => by
    have h := hrel _ (Or.inr (Or.inr ⟨i, rfl⟩))
    simpa [coneWord, liftWord, fibreGen, v, y] using h
  have hb : v 0 + v 1 + v 2 = b * y := by
    have h := hrel _ (Or.inr (Or.inl rfl))
    simp [baseWord, surfaceWord, List.finRange_succ, liftWord, fibreGen] at h
    simp only [v, y, cone]
    linarith
  have hy : y = 0 := by
    by_contra hy
    refine he ?_
    have hq : ∀ i, (α i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hα i)
    have h1 : ∀ i, (β i : ℚ) / α i = -(v i : ℚ) / y := fun i => by
      rw [div_eq_div_iff (hq i) (by exact_mod_cast hy)]
      have : ((α i : ℤ) : ℚ) * v i + β i * y = 0 := by exact_mod_cast hc i
      push_cast at this
      linarith
    have h2 : (v 0 : ℚ) + v 1 + v 2 = b * y := by exact_mod_cast hb
    simp only [h1, Fin.sum_univ_three]
    field_simp
    linarith
  refine PresentedGroup.ext fun a => Multiplicative.toAdd.injective ?_
  rw [MonoidHom.one_apply, toAdd_one]
  rcases a with _ | (i | p)
  · exact hy
  · have h := hc i
    rw [hy, mul_zero, add_zero, mul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast hα i)
  · exact p.1.elim0

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b}
  {hβ : ∀ i, 0 < β i} {I : SeifertSymbol} {ε : ℝ}

/-- **The slopes of small blocks do not sum to zero.** -/
theorem sum_slope_ne_zero_of_isSmallBase (hI : I.IsNormalised)
    (hB : (B.fibration hβ).HasInvariants o I) (hsmall : I.IsSmallBase) :
    ∑ l, (α l : ℝ) / β l ≠ 0 := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ho, hg, hc, he⟩ := hsmall
  obtain ⟨r, A, C, hp, ⟨P⟩⟩ := exists_markedPresentation hB
  obtain ⟨b₀, e, g, pairs⟩ := I
  obtain rfl : e = true := ho
  obtain rfl : g = 0 := hg
  dsimp only at hp hc P
  obtain rfl : r = 3 := by simpa [hp] using hc
  have hA : ∀ i, A i ≠ 0 := fun i => by
    obtain ⟨h0, h1, -⟩ := hI (A i, C i)
      (hp ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
    dsimp only at h0 h1
    omega
  have hne : (b₀ : ℚ) + ∑ i, (C i : ℚ) / A i ≠ 0 := by
    simpa [SeifertSymbol.eulerSum, hp, Finset.sum] using he
  have hhom : ∀ f : FundamentalGroup M (P.basePoint : M) →* Multiplicative ℤ, f = 1 := fun f => by
    have h := hom_eq_one_of_euler_ne_zero hA hne (f.comp P.presentation.toMonoidHom)
    refine MonoidHom.ext fun x => ?_
    have := DFunLike.congr_fun h (P.presentation.symm x)
    simpa using this
  have h := B.sum_slope_ne_zero (fun i => (hβ i).ne') hhom
  intro h0
  refine h ?_
  have h' : ((∑ i, (α i : ℚ) / β i : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by
    push_cast
    exact h0
  exact_mod_cast h'

/-- **Some arc of the band returns** on each regular level in the range of the image of a core
whose multiplicity has no partner in the exceptional configurations. -/
theorem exists_returning_arc (hI : I.IsNormalised) (hB : (B.fibration hβ).HasInvariants o I)
    (hsmall : I.IsSmallBase) (hβ2 : ∀ i, 2 ≤ β i) (hs : B.IsSweep ε)
    (hε : ε ≤ 1 / 8 ∧ IsSaddleProfile (SeifertBlocks.Sweep.profile ε)) {i : Fin 3} (hi : 3 ≤ β i)
    (hno : ∀ j, j ≠ i → ¬(β i = 4 ∧ β j = 2 ∨ β i = 3 ∧ (β j = 2 ∨ β j = 3)))
    (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {t : ℝ} (ht : t ∈ regularLevels ε)
    (htr : t ∈ range (B.height ε ∘ Ψ ∘ B.coreCurve i))
    (hg : IsRegularLevel (B.height ε ∘ Ψ ∘ B.coreBand i) t) :
    ∃ w, IsBandArc (B.height ε ∘ Ψ ∘ B.coreBand i) t w ∧ (w (-1)).1 = (w 1).1 := by
  by_contra! hspan
  obtain ⟨-, j, hj, hc⟩ := hs.coreBand_count hε.1 hε.2 hβ2
    (sum_slope_ne_zero_of_isSmallBase hI hB hsmall) hi Ψ ht.1 ht.2.1 ht.2.2 htr hg hspan
  exact hno j hj hc

end Manifold3.SeifertIsotopy

end
