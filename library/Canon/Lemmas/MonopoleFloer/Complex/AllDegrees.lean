/-
Equivalences of graded complexes in low degrees and the homology in all degrees.
-/
import Canon.Lemmas.HeegaardFloer.HomogeneousClasses
import Canon.Lemmas.MonopoleFloer.Complex.Equivalence

/-!
# From low degrees to all degrees

Let the actions on two graded complexes be bijective on the chains of high degree.  Then a map that
is an equivalence in low degrees, up to some degrees where the actions are bijective, gives an
isomorphism of the homologies in all degrees.

## Main results

* `MonopoleFloer.IsEquivalenceBelow.nonempty_polynomialHomology_equiv`
-/

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open scoped Polynomial

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {G G' : Type*} {deg : G → ℤ} {deg' : G' → ℤ}

/-- A map of degree `j` commutes with taking homogeneous parts. -/
theorem HasDegree.map_filter {j : ℤ} {f : (G →₀ R) →ₗ[R] (G' →₀ R)} (hf : HasDegree deg deg' j f)
    (v : G →₀ R) (d : ℤ) :
    f (v.filter fun x => deg x = d) = (f v).filter fun y => deg' y = d + j := by
  have h (p : G → Prop) [DecidablePred p] : v.filter p ∈ supported R R {z | p z} := fun z hz =>
    (Finset.mem_filter.1 (support_filter p v ▸ Finset.mem_coe.1 hz)).2
  have h₁ : f (v.filter fun x => deg x = d) ∈ supported R R {y | deg' y = d + j} :=
    hf.apply_mem (fun x (hx : deg x = d) y hy => show deg' y = d + j from hx ▸ hy) (h _)
  have h₂ : f (v.filter fun x => ¬ deg x = d) ∈ supported R R {y | ¬ deg' y = d + j} :=
    hf.apply_mem (fun x (hx : ¬ deg x = d) y hy => show ¬ deg' y = d + j by omega)
      (h fun x => ¬ deg x = d)
  conv_rhs => rw [← filter_add_filter_not v fun x => deg x = d, map_add, filter_add]
  rw [(filter_eq_self_iff (fun y => deg' y = d + j) _).2 fun y hy => h₁ (mem_support_iff.2 hy),
    (filter_eq_zero_iff (fun y => deg' y = d + j) _).2 fun y hy => by_contra fun h0 =>
      h₂ (mem_support_iff.2 h0) hy, add_zero]

/-- A chain is the sum of its homogeneous parts. -/
theorem sum_filter {ι : Type*} [DecidableEq ι] (deg : G → ι) (v : G →₀ R) :
    ∑ d ∈ v.support.image deg, v.filter (fun x => deg x = d) = v := by
  ext x
  rw [finsetSum_apply]
  by_cases hx : x ∈ v.support
  · rw [Finset.sum_eq_single_of_mem (deg x) (Finset.mem_image_of_mem deg hx)
      fun d _ hd => filter_apply_neg (fun x => deg x = d) _ (Ne.symm hd)]
    exact filter_apply_pos (fun y => deg y = deg x) _ rfl
  · rw [notMem_support_iff.1 hx]
    exact Finset.sum_eq_zero fun d _ => by simp [filter_apply, notMem_support_iff.1 hx]

theorem HasDegree.pow {V : Module.End R (G →₀ R)} (hV : HasDegree deg deg (-2) V) (k : ℕ) :
    HasDegree deg deg (-(2 * k)) (V ^ k) := by
  induction k with
  | zero => exact fun x => single_mem_supported R _ (by simp)
  | succ k ih =>
    intro x
    rw [pow_succ]
    exact ih.apply_mem (fun y (hy : deg y = deg x + -2) z hz =>
      show deg z = deg x + -(2 * (k + 1 : ℕ)) by push_cast; omega) (hV x)

/-- Powers of an action that is bijective in high degrees. -/
theorem bijOn_pow {M : ℤ} {V : Module.End R (G →₀ R)}
    (hV : ∀ n ≥ M, Set.BijOn V (supported R R {x | deg x = n + 2}) (supported R R {x | deg x = n}))
    (k : ℕ) {n : ℤ} (hn : k = 0 ∨ M ≤ n) :
    Set.BijOn (V ^ k) (supported R R {x | deg x = n + 2 * k}) (supported R R {x | deg x = n}) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero, add_zero]
    exact Set.bijOn_id _
  | succ k ih =>
    rw [pow_succ]
    have h := hV (n + 2 * k) (by omega)
    rw [show n + 2 * (k : ℤ) + 2 = n + 2 * (k + 1 : ℕ) by push_cast; ring] at h
    exact (ih (by omega)).comp h

/-- **The homologies are isomorphic in all degrees.** -/
theorem IsEquivalenceBelow.nonempty_polynomialHomology_equiv {M N : ℤ}
    {δ V : Module.End R (G →₀ R)} {δ' V' : Module.End R (G' →₀ R)}
    {f : (G →₀ R) →ₗ[R] (G' →₀ R)} (hf : IsEquivalenceBelow N deg δ V deg' δ' V' f)
    (h : IsGradedComplex deg δ V) (h' : IsGradedComplex deg' δ' V') (hMN : M + 5 ≤ N)
    (hV : ∀ n ≥ M, Set.BijOn V (supported R R {x | deg x = n + 2}) (supported R R {x | deg x = n}))
    (hV' : ∀ n ≥ M,
      Set.BijOn V' (supported R R {x | deg' x = n + 2}) (supported R R {x | deg' x = n})) :
    Nonempty (polynomialHomology V δ ≃ₗ[R[X]] polynomialHomology V' δ') := by
  let e (d : ℤ) : ℕ := ((d - N + 2) / 2).toNat
  have he (d : ℤ) : e d = 0 ∧ d < N ∨ 0 < e d ∧ N - 2 ≤ d - 2 * e d ∧ d - 2 * e d < N := by
    simp only [e]
    omega
  have hpow (d : ℤ) {v : G →₀ R} (hv : v ∈ supported R R {x | deg x = d}) (k : ℕ) :
      (V ^ k) v ∈ supported R R {x | deg x = d - 2 * k} :=
    (h.hasDegree_action.pow k).apply_mem (fun x (hx : deg x = d) y hy =>
      show deg y = d - 2 * k by omega) hv
  have hf0 (d : ℤ) {v : G →₀ R} (hv : v ∈ supported R R {x | deg x = d}) :
      f v ∈ supported R R {x | deg' x = d} :=
    hf.hasDegree.apply_mem (fun x (hx : deg x = d) y hy => show deg' y = d by omega) hv
  -- the map in all degrees
  have hex (x : G) : ∃ y ∈ supported R R {y | deg' y = deg x},
      (V' ^ e (deg x)) y = f ((V ^ e (deg x)) (single x 1)) := by
    have h₁ := bijOn_pow hV' (e (deg x)) (n := deg x - 2 * e (deg x)) (by have := he (deg x); omega)
    rw [sub_add_cancel] at h₁
    exact h₁.surjOn (hf0 _ (hpow _ (single_mem_supported R _ rfl) _))
  choose y hy hy' using hex
  let F : (G →₀ R) →ₗ[R] (G' →₀ R) := Finsupp.linearCombination R y
  have hF (x : G) : F (single x 1) = y x := by simp [F]
  have hF0 : HasDegree deg deg' 0 F := fun x => by
    rw [hF, add_zero]
    exact hy x
  have hF' (d : ℤ) {v : G →₀ R} (hv : v ∈ supported R R {x | deg x = d}) :
      (V' ^ e d) (F v) = f ((V ^ e d) v) := by
    rw [supported_eq_span_single] at hv
    refine LinearMap.eqOn_span (f := (V' ^ e d) ∘ₗ F) (g := f ∘ₗ V ^ e d) ?_ hv
    rintro _ ⟨x, rfl, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hF, hy']
  have hFd (d : ℤ) {v : G →₀ R} (hv : v ∈ supported R R {x | deg x = d}) :
      F v ∈ supported R R {x | deg' x = d} :=
    hF0.apply_mem (fun x (hx : deg x = d) y hy => show deg' y = d by omega) hv
  have hδ' (d : ℤ) {v : G' →₀ R} (hv : v ∈ supported R R {x | deg' x = d}) :
      δ' v ∈ supported R R {x | deg' x = d - 1} :=
    h'.hasDegree_differential.apply_mem (fun x (hx : deg' x = d) y hy =>
      show deg' y = d - 1 by omega) hv
  have hc (k : ℕ) (v : G →₀ R) : (V ^ k) (δ v) = δ ((V ^ k) v) := by
    rw [← Module.End.mul_apply, (h.commute.pow_left k).eq, Module.End.mul_apply]
  have hc' (k : ℕ) (v : G' →₀ R) : (V' ^ k) (δ' v) = δ' ((V' ^ k) v) := by
    rw [← Module.End.mul_apply, (h'.commute.pow_left k).eq, Module.End.mul_apply]
  have hlow (d : ℤ) {v : G →₀ R} (hv : v ∈ supported R R {x | deg x = d}) :
      (V ^ e d) v ∈ supported R R {x | deg x < N} :=
    supported_mono (fun x (hx : deg x = d - 2 * e d) => show deg x < N by have := he d; omega)
      (hpow d hv _)
  -- cycles go to cycles
  have h₁ (d : ℤ) {v : G →₀ R} (hv : v ∈ supported R R {x | deg x = d}) (h0 : δ v = 0) :
      δ' (F v) = 0 := by
    have hb := bijOn_pow hV' (e d) (n := d - 1 - 2 * e d) (by have := he d; omega)
    rw [sub_add_cancel] at hb
    refine hb.injOn (hδ' d (hFd d hv)) (zero_mem _) ?_
    rw [hc', hF' d hv, ← hf.map_differential _ (supported_mono (fun x (hx : deg x < N) => hx.le)
      (hlow d hv)), ← hc, h0, map_zero, map_zero, map_zero]
  -- boundaries go to boundaries
  have h₂ (d : ℤ) {v : G →₀ R} (hv : v ∈ supported R R {x | deg x = d + 1}) :
      F (δ v) ∈ LinearMap.range δ' := by
    have hδv : δ v ∈ supported R R {x | deg x = d} := h.hasDegree_differential.apply_mem
      (fun x (hx : deg x = d + 1) y hy => show deg y = d by omega) hv
    have hb := bijOn_pow hV' (e d) (n := d + 1 - 2 * e d) (by have := he d; omega)
    have hb' := bijOn_pow hV' (e d) (n := d - 2 * e d) (by have := he d; omega)
    rw [sub_add_cancel] at hb hb'
    obtain ⟨z, hz, hz'⟩ := hb.surjOn (hf0 _ (hpow _ hv _))
    have hδz := hδ' _ hz
    rw [add_sub_cancel_right] at hδz
    refine ⟨z, hb'.injOn hδz (hFd d hδv) ?_⟩
    rw [hc', hz', hF' d hδv, hc, hf.map_differential]
    exact supported_mono (fun x (hx : deg x = d + 1 - 2 * e d) => show deg x ≤ N by
      have := he d; omega) (hpow _ hv _)
  -- the map commutes with the actions up to boundaries
  have h₃ (d : ℤ) {v : G →₀ R} (hv : v ∈ supported R R {x | deg x = d}) (h0 : δ v = 0) :
      F (V v) - V' (F v) ∈ LinearMap.range δ' := by
    have hVv : V v ∈ supported R R {x | deg x = d - 2} := by simpa using hpow d hv 1
    obtain ⟨hd, hd'⟩ | ⟨hd, hd'⟩ := he d
    · have h₄ := hF' d hv
      have h₅ := hF' (d - 2) hVv
      rw [show e (d - 2) = 0 by have := he (d - 2); omega] at h₅
      rw [hd] at h₄
      rw [show F (V v) = f (V v) from h₅, show F v = f v from h₄]
      exact hf.map_action v (supported_mono (fun x (hx : deg x = d) =>
        show deg x < N by omega) hv) h0
    · have hk : e d = e (d - 2) + 1 := by
        simp only [e] at hd ⊢
        omega
      have hb := bijOn_pow hV' (e (d - 2)) (n := d - 2 - 2 * e (d - 2))
        (by have := he (d - 2); omega)
      rw [sub_add_cancel] at hb
      have hV'F : V' (F v) ∈ supported R R {x | deg' x = d - 2} :=
        h'.hasDegree_action.apply_mem (fun x (hx : deg' x = d) y hy =>
          show deg' y = d - 2 by omega) (hFd d hv)
      rw [hb.injOn (hFd _ hVv) hV'F (by
        rw [hF' _ hVv, ← Module.End.mul_apply, ← pow_succ, ← hk, ← hF' d hv, hk, pow_succ,
          Module.End.mul_apply]), sub_self]
      exact zero_mem _
  -- the map is injective on the homology
  have h₄ (d : ℤ) {v : G →₀ R} (hv : v ∈ supported R R {x | deg x = d}) (h0 : δ v = 0)
      (hr : F v ∈ LinearMap.range δ') : v ∈ LinearMap.range δ := by
    obtain ⟨z, hz⟩ := hr
    obtain ⟨u, hu⟩ := hf.mem_range _ (hlow d hv) (by rw [← hc, h0, map_zero])
      ⟨(V' ^ e d) z, by rw [← hc', hz, hF' d hv]⟩
    obtain ⟨u', hu', huu'⟩ := h.hasDegree_differential.exists_apply_eq (s := {d - 2 * e d})
      (x := u) (hu ▸ hpow d hv _)
    have hb := bijOn_pow hV (e d) (n := d + 1 - 2 * e d) (by have := he d; omega)
    have hb' := bijOn_pow hV (e d) (n := d - 2 * e d) (by have := he d; omega)
    rw [sub_add_cancel] at hb hb'
    obtain ⟨w, hw, rfl⟩ := hb.surjOn (supported_mono (fun x (hx : deg x + -1 = d - 2 * e d) =>
      show deg x = d + 1 - 2 * e d by omega) hu')
    refine ⟨w, hb'.injOn (h.hasDegree_differential.apply_mem (fun x (hx : deg x = d + 1) y hy =>
      show deg y = d by omega) hw) hv ?_⟩
    rw [hc, huu', hu]
  -- the map is surjective on the homology
  have h₅ (d : ℤ) {w : G' →₀ R} (hw : w ∈ supported R R {x | deg' x = d}) (h0 : δ' w = 0) :
      ∃ v, δ v = 0 ∧ F v - w ∈ LinearMap.range δ' := by
    have hw' : (V' ^ e d) w ∈ supported R R {x | deg' x = d - 2 * e d} :=
      (h'.hasDegree_action.pow _).apply_mem (fun x (hx : deg' x = d) y hy =>
        show deg' y = d - 2 * e d by omega) hw
    obtain ⟨x, -, hx, z, hz⟩ := hf.exists_sub_mem_range _
      (supported_mono (fun x (hx : deg' x = d - 2 * e d) => show deg' x < N by
        have := he d; omega) hw') (by rw [← hc', h0, map_zero])
    have hb := bijOn_pow hV (e d) (n := d - 2 * e d) (by have := he d; omega)
    have hb₁ := bijOn_pow hV (e d) (n := d - 1 - 2 * e d) (by have := he d; omega)
    have hb' := bijOn_pow hV' (e d) (n := d + 1 - 2 * e d) (by have := he d; omega)
    have hb'' := bijOn_pow hV' (e d) (n := d - 2 * e d) (by have := he d; omega)
    rw [sub_add_cancel] at hb hb₁ hb' hb''
    obtain ⟨v, hv, hvx⟩ := hb.surjOn (filter_mem_supported x (d - 2 * e d))
    obtain ⟨u, hu, huz⟩ := hb'.surjOn (filter_mem_supported z (d + 1 - 2 * e d))
    refine ⟨v, hb₁.injOn (h.hasDegree_differential.apply_mem (fun x (hx : deg x = d) y hy =>
      show deg y = d - 1 by omega) hv) (zero_mem _) ?_, u, hb''.injOn ?_ ?_ ?_⟩
    · rw [hc, hvx, h.hasDegree_differential.map_filter, hx, filter_zero, map_zero]
    · simpa using hδ' _ hu
    · exact sub_mem (hFd d hv) hw
    · rw [hc', huz, h'.hasDegree_differential.map_filter, hz, map_sub, hF' d hv, hvx,
        hf.hasDegree.map_filter, show d + 1 - 2 * (e d : ℤ) + -1 = d - 2 * e d + 0 by ring,
        filter_sub, (filter_eq_self_iff _ ((V' ^ e d) w)).2 fun y hy => by
          rw [add_zero]
          exact hw' (mem_support_iff.2 hy)]
  -- all chains
  have hcyc (v : G →₀ R) (h0 : δ v = 0) (d : ℤ) : δ (v.filter fun x => deg x = d) = 0 := by
    rw [h.hasDegree_differential.map_filter, h0, filter_zero]
  obtain ⟨Φ, hΦ⟩ := exists_map h.commute h'.commute F (fun v h0 => by
      rw [← sum_filter deg v, map_sum, map_sum]
      exact Finset.sum_eq_zero fun d _ => h₁ d (filter_mem_supported v d) (hcyc v h0 d))
    (fun v => by
      rw [← sum_filter deg v, map_sum, map_sum]
      exact sum_mem fun d _ => h₂ (d - 1) (by simpa using filter_mem_supported v d))
    (fun v h0 => by
      rw [← sum_filter deg v, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact sum_mem fun d _ => h₃ d (filter_mem_supported v d) (hcyc v h0 d))
  refine ⟨LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun c hc0 => ?_, fun c => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h.commute c
    rw [hΦ, cycleClass_eq_zero] at hc0
    obtain ⟨z, hz⟩ := hc0
    rw [cycleClass_eq_zero, ← sum_filter deg v]
    refine sum_mem fun d _ => h₄ d (filter_mem_supported v d) (hcyc v hv d)
      ⟨z.filter fun y => deg' y = d + 1, ?_⟩
    rw [h'.hasDegree_differential.map_filter, hz, hF0.map_filter]
    simp
  · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq h'.commute c
    choose v hv hv' using fun d => h₅ d (filter_mem_supported w d)
      (by rw [h'.hasDegree_differential.map_filter, hw, filter_zero])
    refine ⟨cycleClass h.commute (∑ d ∈ w.support.image deg', v d) (by
      rw [map_sum]; exact Finset.sum_eq_zero fun d _ => hv d), ?_⟩
    rw [hΦ]
    refine cycleClass_eq _ ?_
    have hs := sum_mem fun d (_ : d ∈ w.support.image deg') => hv' d
    rwa [Finset.sum_sub_distrib, ← map_sum, sum_filter] at hs

end MonopoleFloer
