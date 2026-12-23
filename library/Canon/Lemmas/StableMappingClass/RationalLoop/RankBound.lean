import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Rat.Defs

/-!
# Bounds on the rank of linear maps

The rank of a power of an endomorphism of the middle of an exact sequence is bounded by the ranks
on the two outer terms.

## Main definitions

* `StableMappingClass.RationalLoop.RankLE`: rank at most a given number.

## Main results

* `StableMappingClass.RationalLoop.RankLE.middle`: the bound on the middle of an exact sequence.
-/

noncomputable section

namespace StableMappingClass.RationalLoop

variable {U V W : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- The range of `f` has dimension at most `r`. -/
def RankLE (f : U →ₗ[ℚ] V) (r : ℕ) : Prop :=
  Module.rank ℚ (LinearMap.range f) ≤ r

/-- A bound may be weakened. -/
theorem RankLE.mono {f : U →ₗ[ℚ] V} {r s : ℕ} (h : RankLE f r) (hrs : r ≤ s) : RankLE f s :=
  le_trans h (by exact_mod_cast hrs)

/-- A map whose range lies in the image of a map of rank at most `r` has rank at most `r`. -/
theorem RankLE.of_range_le {f : U →ₗ[ℚ] V} {g : W →ₗ[ℚ] V} {r : ℕ} (h : RankLE g r)
    (hfg : LinearMap.range f ≤ LinearMap.range g) : RankLE f r :=
  le_trans (Submodule.rank_mono hfg) h

/-- The zero map has rank zero. -/
theorem rankLE_zero : RankLE (0 : U →ₗ[ℚ] V) 0 := by
  simp [RankLE]

/-- A map of rank at most zero is zero. -/
theorem RankLE.eq_zero {f : U →ₗ[ℚ] V} (h : RankLE f 0) : f = 0 := by
  rw [← LinearMap.range_eq_bot]
  exact Submodule.rank_eq_zero.1 (by simpa [RankLE] using h)

/-- A composite has at most the rank of its inner map. -/
theorem RankLE.comp_left {f : U →ₗ[ℚ] V} {r : ℕ} (h : RankLE f r) (g : V →ₗ[ℚ] W) :
    RankLE (g ∘ₗ f) r := by
  unfold RankLE at *
  rw [LinearMap.range_comp]
  have := lift_rank_map_le g (LinearMap.range f)
  simp only [Cardinal.lift_id] at this
  exact this.trans h

/-- A composite has at most the rank of its outer map. -/
theorem RankLE.comp_right {f : V →ₗ[ℚ] W} {r : ℕ} (h : RankLE f r) (g : U →ₗ[ℚ] V) :
    RankLE (f ∘ₗ g) r :=
  h.of_range_le (LinearMap.range_comp_le_range g f)

/-- The rank of a sum is at most the sum of the ranks. -/
theorem RankLE.add {f g : U →ₗ[ℚ] V} {r s : ℕ} (hf : RankLE f r) (hg : RankLE g s) :
    RankLE (f + g) (r + s) := by
  unfold RankLE at *
  calc Module.rank ℚ (LinearMap.range (f + g))
      ≤ Module.rank ℚ (LinearMap.range f ⊔ LinearMap.range g : Submodule ℚ V) :=
        Submodule.rank_mono (by
          rintro _ ⟨x, rfl⟩
          exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)
    _ ≤ _ + _ := Submodule.rank_add_le_rank_add_rank _ _
    _ ≤ _ := by push_cast; exact add_le_add hf hg

/-- The rank of a sum of maps of rank at most `r`. -/
theorem rankLE_sum {ι : Type} (s : Finset ι) (f : ι → U →ₗ[ℚ] V) (r : ℕ)
    (h : ∀ i ∈ s, RankLE (f i) r) : RankLE (∑ i ∈ s, f i) (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rankLE_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact ((h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).mono (by ring_nf; omega)

/-- A bound passes backwards along an injective map that commutes with the two maps. -/
theorem RankLE.of_injective {U' V' : Type} [AddCommGroup U'] [Module ℚ U'] [AddCommGroup V']
    [Module ℚ V'] {f : U →ₗ[ℚ] V} {g : U' →ₗ[ℚ] V'} {r : ℕ} (h : RankLE g r)
    (i : V →ₗ[ℚ] V') (j : U →ₗ[ℚ] U') (hi : Function.Injective i) (hc : i ∘ₗ f = g ∘ₗ j) :
    RankLE f r := by
  unfold RankLE at *
  have e : Module.rank ℚ (LinearMap.range f) = Module.rank ℚ ((LinearMap.range f).map i) :=
    (Submodule.equivMapOfInjective i hi _).rank_eq
  rw [e, ← LinearMap.range_comp, hc]
  exact (RankLE.comp_right h j : RankLE (g ∘ₗ j) r)

/-- In an exact sequence `A → B → C` with compatible endomorphisms, the rank of a power in the
middle is at most the sum of the ranks on the sides. -/
theorem RankLE.middle {i : U →ₗ[ℚ] V} {q : V →ₗ[ℚ] W}
    (hex : ∀ x, q x = 0 → ∃ a, i a = x) {a : U →ₗ[ℚ] U} {b : V →ₗ[ℚ] V} {c : W →ₗ[ℚ] W}
    (hi : b ∘ₗ i = i ∘ₗ a) (hq : c ∘ₗ q = q ∘ₗ b) {N r s : ℕ} (ha : RankLE (a ^ N) r)
    (hc : RankLE c s) : RankLE (b ^ (N + 1)) (r + s) := by
  unfold RankLE at *
  let R := LinearMap.range b
  let K : Submodule ℚ V := R ⊓ LinearMap.ker q
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (K.comap R.subtype)
  let C' : Submodule ℚ V := C.map R.subtype
  have hsum : R = K ⊔ C' := by
    have h := congrArg (Submodule.map R.subtype) hC.sup_eq_top
    rw [Submodule.map_sup, Submodule.map_subtype_top, Submodule.map_comap_subtype] at h
    rw [← h]
    simp [K, C']
  have hinj : Function.Injective (q ∘ₗ C'.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ hqx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyK : y ∈ K.comap R.subtype := ⟨y.2, hqx⟩
    have : y = 0 := by
      have h := hC.inf_eq_bot
      exact (Submodule.mem_bot ℚ).1 (h ▸ Submodule.mem_inf.2 ⟨hyK, hy⟩)
    exact Subtype.ext (by simp [this])
  have hCrank : Module.rank ℚ C' ≤ Module.rank ℚ (LinearMap.range c) := by
    refine LinearMap.rank_le_of_injective (LinearMap.codRestrict _ (q ∘ₗ C'.subtype) ?_) ?_
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz⟩ := y.2
      exact ⟨q z, by simpa [← hz] using LinearMap.congr_fun hq z⟩
    · exact fun x y hxy => hinj (congrArg Subtype.val hxy)
  have hK : K.map (b ^ N) ≤ (LinearMap.range (a ^ N)).map i := by
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hex x hx
    refine ⟨(a ^ N) u, ⟨u, rfl⟩, ?_⟩
    clear hx ha
    induction N generalizing u with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih (a u)]
      exact congrArg (b ^ n) (LinearMap.congr_fun hi u).symm
  have hrange : LinearMap.range (b ^ (N + 1)) = R.map (b ^ N) := by
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.range_comp]
  rw [hrange, hsum, Submodule.map_sup]
  refine (Submodule.rank_add_le_rank_add_rank _ _).trans ?_
  push_cast
  refine add_le_add ((Submodule.rank_mono hK).trans ?_) ?_
  · have := lift_rank_map_le i (LinearMap.range (a ^ N))
    simp only [Cardinal.lift_id] at this
    exact this.trans ha
  · have := lift_rank_map_le (b ^ N) C'
    simp only [Cardinal.lift_id] at this
    exact this.trans (hCrank.trans hc)

end StableMappingClass.RationalLoop
