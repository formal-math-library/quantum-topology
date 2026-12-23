/-
The effect of moving the basepoint on maps of infinity complexes given by coefficients.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Moving the basepoint on the infinity complexes

When the basepoint moves to another region the multiplicity of a class from `x` to `y` changes by
`a x - b y`.  On the infinity complexes the shift `[x, i] ↦ [x, i + a x]` carries one map given by
coefficients to the other, so if one of them is non-zero on `HF^∞` then so is the other.  For a
two-handle this carries one `Spin^c` structure of the cobordism to the next of its orbit.

## Main results

* `FloerAnalysis.BasepointChange.levelMap_rebase`: the shifts intertwine the maps.
* `FloerAnalysis.BasepointChange.exists_ne_zero_rebase`: being non-zero on `HF^∞` is kept.
-/

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.BasepointChange

open FlavourLevels

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- The pairs `[x, i]` renumbered by `i ↦ i + a x`. -/
def levelEquiv (a : G → ℤ) : G × Flavour.infinity.levels ≃ G × Flavour.infinity.levels where
  toFun p := (p.1, ⟨(p.2 : ℤ) + a p.1, trivial⟩)
  invFun p := (p.1, ⟨(p.2 : ℤ) - a p.1, trivial⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (add_sub_cancel_right (p.2 : ℤ) (a p.1)))
  right_inv p := Prod.ext rfl (Subtype.ext (sub_add_cancel (p.2 : ℤ) (a p.1)))

variable (R) in
/-- The renumbering of the chains of an infinity complex. -/
def rebase (a : G → ℤ) :
    (G × Flavour.infinity.levels →₀ R) ≃ₗ[R] (G × Flavour.infinity.levels →₀ R) :=
  Finsupp.domLCongr (levelEquiv a)

/-- The coefficients after the basepoint has moved. -/
def rebaseCoeff (a : G → ℤ) (b : G' → ℤ) (f : G → G' → ℤ → R) (x : G) (y : G') (n : ℤ) : R :=
  f x y (n + b y - a x)

/-- Finitely many multiplicities stay finitely many. -/
theorem finite_rebaseCoeff (a : G → ℤ) (b : G' → ℤ) {f : G → G' → ℤ → R}
    (hf : ∀ x y, {n | f x y n ≠ 0}.Finite) (x : G) (y : G') :
    {n | rebaseCoeff a b f x y n ≠ 0}.Finite :=
  ((hf x y).preimage (f := fun n => n + b y - a x)
    (fun m _ n _ (h : m + b y - a x = n + b y - a x) => by omega)).subset fun _ hn => hn

/-- **The renumberings intertwine the two maps.** -/
theorem levelMap_rebase [Finite G'] (a : G → ℤ) (b : G' → ℤ) {f : G → G' → ℤ → R}
    (hf : ∀ x y, {n | f x y n ≠ 0}.Finite) (v : G × Flavour.infinity.levels →₀ R) :
    levelMap (rebaseCoeff a b f) Flavour.infinity.levels (rebase R a v) =
      rebase R b (levelMap f Flavour.infinity.levels v) := by
  have hs := isSummable_of_finite hf Flavour.infinity.levels
  have hs' := isSummable_of_finite (finite_rebaseCoeff a b hf) Flavour.infinity.levels
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    rw [show rebase R a (Finsupp.single (x, i) r) =
        Finsupp.single (levelEquiv a (x, i)) r from Finsupp.domLCongr_single _ _ _,
      show rebase R b (levelMap f Flavour.infinity.levels (Finsupp.single (x, i) r)) (y, j) =
        levelMap f Flavour.infinity.levels (Finsupp.single (x, i) r) ((levelEquiv b).symm (y, j))
        from rfl]
    change levelMap (rebaseCoeff a b f) _ (Finsupp.single (x, _) r) (y, j) =
      levelMap f _ (Finsupp.single (x, i) r) (y, _)
    rw [levelMap_single_apply hs', levelMap_single_apply hs, rebaseCoeff]
    congr 2
    change (i : ℤ) + a x - j + b y - a x = i - (j - b y)
    ring

/-- The differentials are the maps with their own coefficients. -/
theorem levelDifferential_rebase [Finite G] (a : G → ℤ) {c : G → G → ℤ → R}
    (hc : ∀ x y, {n | c x y n ≠ 0}.Finite) (v : G × Flavour.infinity.levels →₀ R) :
    levelDifferential (rebaseCoeff a a c) Flavour.infinity.levels (rebase R a v) =
      rebase R a (levelDifferential c Flavour.infinity.levels v) :=
  levelMap_rebase a a hc v

/-- **A map that is non-zero on `HF^∞` stays so when the basepoint moves.** -/
theorem exists_ne_zero_rebase [Finite G] [Finite G'] (a : G → ℤ) (b : G' → ℤ)
    {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R}
    (hc : ∀ x y, {n | c x y n ≠ 0}.Finite) (hc' : ∀ x y, {n | c' x y n ≠ 0}.Finite)
    (hf : ∀ x y, {n | f x y n ≠ 0}.Finite)
    (h : ∃ v, levelDifferential c Flavour.infinity.levels v = 0 ∧
      levelMap f Flavour.infinity.levels v ∉
        LinearMap.range (levelDifferential c' Flavour.infinity.levels)) :
    ∃ v, levelDifferential (rebaseCoeff a a c) Flavour.infinity.levels v = 0 ∧
      levelMap (rebaseCoeff a b f) Flavour.infinity.levels v ∉
        LinearMap.range (levelDifferential (rebaseCoeff b b c') Flavour.infinity.levels) := by
  obtain ⟨v, hv, hne⟩ := h
  refine ⟨rebase R a v, by rw [levelDifferential_rebase a hc, hv, map_zero], ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨u, rfl⟩ := (rebase R b).surjective w
  rw [levelDifferential_rebase b hc', levelMap_rebase a b hf] at hw
  exact hne ⟨u, (rebase R b).injective hw⟩

end FloerAnalysis.BasepointChange

end
