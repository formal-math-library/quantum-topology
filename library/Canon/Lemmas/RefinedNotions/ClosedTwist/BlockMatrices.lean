/-
Matrices in blocks are exact when their blocks are.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.HatGroups

/-!
# Exact matrices

A square matrix whose entries between different blocks are zero is exact, that is, its kernel is its
image, when each block is.  The matrix of the signed numbers of discs of a diagram is exact when the
Floer group of the hat flavour is zero, also after a change of signs of the generators.

## Main results

* `RefinedNotions.ClosedTwist.exists_matrixMap_eq_of_blocks`: matrices in blocks.
* `RefinedNotions.ClosedTwist.exists_matrixMap_eq_of_subsingleton`: the matrix of a group that is zero.
-/

open FloerAnalysis HeegaardFloer RefinedNotions.SignedNaturality

namespace RefinedNotions.ClosedTwist

section Blocks

variable {R G ι : Type*} [CommRing R] {c : G → G → R} {σ : G → ι} {S : Set G}
  (hc : ∀ x y, c x y ≠ 0 → σ x = σ y) (hS : ∀ x ∈ S, ∀ y, σ y = σ x → y ∈ S)
include hc hS

/-- A column of a matrix in blocks, over a set that has the whole block of each of its points. -/
theorem finsum_eq_finsum_block (f : G → R) {y : G} (hy : y ∈ S) :
    ∑ᶠ x : S, f x * c x y = ∑ᶠ x : σ ⁻¹' {σ y}, f x * c x y := by
  rw [finsum_set_coe_eq_finsum_mem S (f := fun x => f x * c x y),
    finsum_set_coe_eq_finsum_mem (σ ⁻¹' {σ y}) (f := fun x => f x * c x y)]
  exact finsum_mem_inter_support_eq' _ _ _ fun x hx =>
    ⟨fun _ => hc _ _ (right_ne_zero_of_mul hx), fun h => hS y hy x h⟩

/-- **Matrices in blocks** are exact when the blocks are. -/
theorem exists_matrixMap_eq_of_blocks [Finite G]
    (h : ∀ x ∈ S, ∀ a, matrixMap (fun y z : σ ⁻¹' {σ x} => c y z) a = 0 →
      ∃ b, matrixMap (fun y z : σ ⁻¹' {σ x} => c y z) b = a)
    {a : S →₀ R} (h0 : matrixMap (fun x y : S => c x y) a = 0) :
    ∃ b, matrixMap (fun x y : S => c x y) b = a := by
  classical
  let f (x : G) : R := if h : x ∈ S then a ⟨x, h⟩ else 0
  have hf (x : S) : f x = a x := dif_pos x.2
  have key (i : ι) : ∃ b : σ ⁻¹' {i} →₀ R, ∀ x ∈ S, σ x = i → ∑ᶠ z, b z * c z x = f x := by
    by_cases hi : ∃ x ∈ S, σ x = i
    · obtain ⟨x, hx, rfl⟩ := hi
      obtain ⟨b, hb⟩ := h x hx (Finsupp.equivFunOnFinite.symm fun y => f y) <|
        Finsupp.ext fun y => by
          have hy := hS x hx y y.2
          have e := finsum_eq_finsum_block hc hS f hy
          rw [show σ y = σ x from y.2] at e
          refine (matrixMap_apply _ _ y).trans (e.symm.trans
            ((finsum_congr fun z => by rw [hf]).trans ?_))
          exact (matrixMap_apply _ a ⟨y, hy⟩).symm.trans (DFunLike.congr_fun h0 _)
      exact ⟨b, fun y _ e => (matrixMap_apply _ b ⟨y, e⟩).symm.trans (DFunLike.congr_fun hb _)⟩
    · exact ⟨0, fun x hx e => (hi ⟨x, hx, e⟩).elim⟩
  choose b hb using key
  have e : ∀ {i : ι} (z : σ ⁻¹' {i}), b (σ z) ⟨z, rfl⟩ = b i z := by rintro _ ⟨z, rfl⟩; rfl
  refine ⟨Finsupp.equivFunOnFinite.symm fun x : S => b (σ x) ⟨x, rfl⟩, Finsupp.ext fun y => ?_⟩
  refine (matrixMap_apply _ _ y).trans
    ((finsum_eq_finsum_block hc hS (fun x => b (σ x) ⟨x, rfl⟩) y.2).trans ?_)
  exact (finsum_congr fun z => by rw [e]).trans ((hb _ y y.2 rfl).trans (hf y))

end Blocks

/-- **Cycles are boundaries** when the Floer group is zero.  The matrix may differ from that of the
numbers of discs by signs of the generators. -/
theorem exists_matrixMap_eq_of_subsingleton {G : Type} [Finite G] {c : G → G → ℤ → ℤ}
    {d : G → G → ℤ} {ε : G → ℤˣ} (hc : ∀ x y, c x y 0 = (ε x * ε y : ℤˣ) * d x y)
    (h : Subsingleton (levelHomology c Flavour.hat.levels)) {a : G →₀ ℤ}
    (h0 : matrixMap d a = 0) : ∃ b, matrixMap d b = a := by
  let δ : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) := (hatComplex c).differential
  have key (s : G →₀ ℤ) : δ (signChange ε s) = signChange ε (matrixMap d s) := by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | single x r =>
      refine Finsupp.ext fun y => ?_
      have e : signChange ε (Finsupp.single x r) = (ε x * r : ℤ) • Finsupp.single x 1 :=
        (Finsupp.linearCombination_single ..).trans (by simp [mul_comm])
      rw [e, map_smul, Finsupp.smul_apply, signChange_apply, matrixMap_single_apply]
      refine (congrArg _ ((hatChains_levelMap c x y).trans (hc x y))).trans ?_
      have h2 : (ε x : ℤ) * ε x = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      rw [smul_eq_mul, Units.val_mul]
      linear_combination (r * ε y * d x y) * h2
  obtain ⟨t, ht⟩ : ∃ t, δ t = signChange ε a := (hatClass_eq_zero_iff (c := c)
    ((key a).trans ((congrArg _ h0).trans (map_zero _)))).1 (h.elim _ _)
  have e := key (signChange ε t)
  rw [signChange_signChange, ht] at e
  exact ⟨signChange ε t, by simpa only [signChange_signChange] using congrArg (signChange ε) e.symm⟩

end RefinedNotions.ClosedTwist
