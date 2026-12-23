/-
Maps of graded complexes with an action which are bijective on the homology in low degrees.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Graded

/-!
# Equivalences of graded complexes in low degrees

## Main results

* `MonopoleFloer.HasDegree.exists_apply_eq`: a value of a homogeneous map in some degrees is the
  value of a chain in the corresponding degrees.
* `MonopoleFloer.IsEquivalenceBelow.comp`: equivalences in low degrees compose.
-/

open Finsupp

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {G G' G'' : Type*}

/-- A map of degree `j` maps chains on `s` to chains on `t`, if `t` contains all generators whose
degree is that of a generator in `s` plus `j`. -/
theorem HasDegree.apply_mem {deg : G → ℤ} {deg' : G' → ℤ} {j : ℤ} {f : (G →₀ R) →ₗ[R] (G' →₀ R)}
    (hf : HasDegree deg deg' j f) {s : Set G} {t : Set G'}
    (h : ∀ x ∈ s, ∀ y, deg' y = deg x + j → y ∈ t) {x : G →₀ R} (hx : x ∈ supported R R s) :
    f x ∈ supported R R t := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← mul_one (x a), ← smul_eq_mul, ← smul_single, map_smul]
  exact Submodule.smul_mem _ _ (supported_mono (h a (hx ha)) (hf a))

/-- A value of a map of degree `j` which lies in some degrees is the value of a chain in these
degrees minus `j`. -/
theorem HasDegree.exists_apply_eq {deg : G → ℤ} {deg' : G' → ℤ} {j : ℤ}
    {f : (G →₀ R) →ₗ[R] (G' →₀ R)} (hf : HasDegree deg deg' j f) {s : Set ℤ} {x : G →₀ R}
    (hx : f x ∈ supported R R {y | deg' y ∈ s}) :
    ∃ z ∈ supported R R {z | deg z + j ∈ s}, f z = f x := by
  classical
  have h (p : G → Prop) [DecidablePred p] : x.filter p ∈ supported R R {z | p z} := fun z hz =>
    (Finset.mem_filter.1 (support_filter p x ▸ Finset.mem_coe.1 hz)).2
  refine ⟨_, h fun z => deg z + j ∈ s, ?_⟩
  have h1 : f (x.filter fun z => deg z + j ∈ s) ∈ supported R R {y | deg' y ∈ s} :=
    hf.apply_mem (fun z (hz : deg z + j ∈ s) y hy => show deg' y ∈ s from hy ▸ hz) (h _)
  have h2 : f (x.filter fun z => deg z + j ∉ s) ∈ supported R R {y | deg' y ∉ s} :=
    hf.apply_mem (fun z (hz : deg z + j ∉ s) y hy => show deg' y ∉ s from hy ▸ hz)
      (h fun z => deg z + j ∉ s)
  have h3 : f x = f (x.filter fun z => deg z + j ∈ s) + f (x.filter fun z => deg z + j ∉ s) := by
    rw [← map_add, filter_add_filter_not]
  have h4 := (disjoint_supported_supported (M := R) (R := R) (s := {y | deg' y ∈ s})
    (t := {y | deg' y ∉ s}) (Set.disjoint_left.2 fun y hy hy' => hy' hy)).le_bot
    ⟨(Submodule.add_mem_iff_right _ h1).1 (h3 ▸ hx), h2⟩
  rw [h3, (Submodule.mem_bot R).1 h4, add_zero]

/-- Equivalences in low degrees compose. -/
theorem IsEquivalenceBelow.comp {N : ℤ} {deg : G → ℤ} {δ V : Module.End R (G →₀ R)}
    {deg' : G' → ℤ} {δ' V' : Module.End R (G' →₀ R)} {deg'' : G'' → ℤ}
    {δ'' V'' : Module.End R (G'' →₀ R)} {f : (G →₀ R) →ₗ[R] (G' →₀ R)}
    {g : (G' →₀ R) →ₗ[R] (G'' →₀ R)} (h : IsGradedComplex deg δ V) (h' : IsGradedComplex deg' δ' V')
    (hg : IsEquivalenceBelow N deg' δ' V' deg'' δ'' V'' g)
    (hf : IsEquivalenceBelow N deg δ V deg' δ' V' f) :
    IsEquivalenceBelow N deg δ V deg'' δ'' V'' (g ∘ₗ f) := by
  have hle {x : G →₀ R} (hx : x ∈ supported R R {x | deg x ≤ N}) :
      f x ∈ supported R R {y | deg' y ≤ N} :=
    hf.hasDegree.apply_mem (fun a (ha : deg a ≤ N) b hb => show deg' b ≤ N by omega) hx
  have hlt {x : G →₀ R} (hx : x ∈ supported R R {x | deg x < N}) :
      f x ∈ supported R R {y | deg' y < N} :=
    hf.hasDegree.apply_mem (fun a (ha : deg a < N) b hb => show deg' b < N by omega) hx
  have hmono {x : G →₀ R} (hx : x ∈ supported R R {x | deg x < N}) :
      x ∈ supported R R {x | deg x ≤ N} := supported_mono (fun a (ha : deg a < N) => ha.le) hx
  have hcycle {x : G →₀ R} (hx : x ∈ supported R R {x | deg x < N}) (h0 : δ x = 0) :
      δ' (f x) = 0 := by rw [← hf.map_differential x (hmono hx), h0, map_zero]
  have hrange {y : G' →₀ R} (hy : y ∈ supported R R {y | deg' y < N})
      (h0 : y ∈ LinearMap.range δ') : g y ∈ LinearMap.range δ'' := by
    obtain ⟨z, rfl⟩ := h0
    obtain ⟨w, hw, hwz⟩ := h'.hasDegree_differential.exists_apply_eq (s := Set.Iio N) hy
    refine ⟨g w, ?_⟩
    rw [← hwz, hg.map_differential w (supported_mono (fun a (ha : deg' a + -1 < N) =>
      show deg' a ≤ N by omega) hw)]
  exact
  { hasDegree := fun x => hg.hasDegree.apply_mem (fun a (ha : deg' a = deg x + 0) b hb =>
      show deg'' b = deg x + 0 by omega) (hf.hasDegree x)
    map_differential := fun x hx => by
      rw [LinearMap.comp_apply, hf.map_differential x hx, hg.map_differential _ (hle hx),
        LinearMap.comp_apply]
    mem_range := fun x hx h0 hr =>
      hf.mem_range x hx h0 (hg.mem_range _ (hlt hx) (hcycle hx h0) hr)
    exists_sub_mem_range := fun y hy h0 => by
      obtain ⟨y', hy', h0', hr'⟩ := hg.exists_sub_mem_range y hy h0
      obtain ⟨x, hx, h1, hr⟩ := hf.exists_sub_mem_range y' hy' h0'
      refine ⟨x, hx, h1, ?_⟩
      rw [LinearMap.comp_apply, ← sub_add_sub_cancel _ (g y'), ← map_sub]
      exact Submodule.add_mem _ (hrange (Submodule.sub_mem _ (hlt hx) hy') hr) hr'
    map_action := fun x hx h0 => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_add_sub_cancel _ (g (V' (f x))),
        ← map_sub]
      refine Submodule.add_mem _ (hrange (Submodule.sub_mem _ (hlt ?_) ?_)
        (hf.map_action x hx h0)) (hg.map_action _ (hlt hx) (hcycle hx h0))
      · exact h.hasDegree_action.apply_mem (fun a (ha : deg a < N) b hb =>
          show deg b < N by omega) hx
      · exact h'.hasDegree_action.apply_mem (fun a (ha : deg' a < N) b hb =>
          show deg' b < N by omega) (hlt hx) }

end MonopoleFloer
