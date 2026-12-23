import Canon.Lemmas.PDG.StringSummands

/-!
# The finite core of a `p`-complex

If the identity of a `p`-complex differs from a map of finite rank by a homotopy sum, then all but
finitely many of its strings have length `p` (`PComplex.finite_short_strings`), so it is a
finite-dimensional `p`-complex plus a contractible one. In the stable category this is the case of
every compact object, as the identity then factors through finitely many strings. The core is
given by a homogeneous idempotent with the complementary one null-homotopic
(`PComplex.exists_core`).
-/

open Finset Module

namespace PComplex

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M] {a : ι → ℕ} {v : ι → M}
  (b : Basis (Σ t, Fin (a t + 1)) k M) {p : ℕ} {d : M →ₗ[k] M}

/-- If the identity is a map of finite rank plus a homotopy sum, only finitely many strings are
shorter than `p`. -/
theorem finite_short_strings (hp : 0 < p) (ha : ∀ t, a t < p) (hv : ∀ t, (d ^ (a t + 1)) (v t) = 0)
    (hb : ∀ x, b x = (d ^ (x.2 : ℕ)) (v x.1)) (f : M →ₗ[k] M)
    [FiniteDimensional k (LinearMap.range f)] {h : M →ₗ[k] M}
    (hh : LinearMap.id = f + ∑ i ∈ range p, (d ^ (p - 1 - i)).comp (h.comp (d ^ i))) :
    {t | a t ≠ p - 1}.Finite := by
  classical
  let s : Set ι := {t | a t ≠ p - 1}
  let w : s → M := fun t => b ⟨t, Fin.last (a t)⟩
  have hw : ∀ t, d (w t) = 0 := fun t => by
    simp only [w]
    rw [hb, ← Module.End.mul_apply, ← pow_succ']
    exact hv t
  have hker : ∀ x, d x = 0 → x - f x ∈ LinearMap.range (d ^ (p - 1)) := fun x hx => by
    refine ⟨h x, ?_⟩
    have h' := LinearMap.congr_fun hh x
    rw [LinearMap.id_apply, LinearMap.add_apply] at h'
    nth_rw 2 [h']
    rw [add_sub_cancel_left, LinearMap.sum_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [LinearMap.comp_apply, LinearMap.comp_apply, pow_succ, Module.End.mul_apply, hx,
        map_zero, map_zero, map_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hp) hnot
  have hli : LinearIndependent k fun t => f.rangeRestrict (w t) := by
    rw [linearIndependent_iff]
    intro c hc
    have hwli : LinearIndependent k w :=
      b.linearIndependent.comp _ fun t t' h => Subtype.ext (congrArg Sigma.fst h)
    refine linearIndependent_iff.mp hwli c ?_
    let x := Finsupp.linearCombination k w c
    have hfx : f x = 0 := by
      have h' := congrArg Subtype.val hc
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h'
      simpa [x, Finsupp.linearCombination_apply, Finsupp.sum] using h'
    have hdx : d x = 0 := by
      simp [x, Finsupp.linearCombination_apply, Finsupp.sum, hw]
    have h1 : x ∈ Submodule.span k (b '' {y | a y.1 = p - 1}) := by
      simpa [hfx] using range_pow_pred_le_span b ha hv hb (hker x hdx)
    have h2 : x ∈ Submodule.span k (b '' {y | a y.1 ≠ p - 1}) := by
      refine Submodule.span_le.mpr ?_ (Finsupp.range_linearCombination (R := k) (v := w) ▸
        LinearMap.mem_range_self _ c : x ∈ Submodule.span k (Set.range w))
      rintro _ ⟨t, rfl⟩
      exact Submodule.subset_span ⟨_, t.2, rfl⟩
    exact Submodule.disjoint_def.mp (b.linearIndependent.disjoint_span_image
      (s := {y | a y.1 = p - 1}) (t := {y | a y.1 ≠ p - 1})
      (Set.disjoint_left.mpr fun _ hy hy' => hy' hy)) x h1 h2
  exact Set.finite_coe_iff.mp hli.finite

/-- A graded `p`-complex whose identity is a map of finite rank plus a homotopy sum has a
homogeneous idempotent of finite rank that commutes with `d` and differs from the identity by a
homogeneous homotopy sum. -/
theorem exists_core (𝒜 : ℤ → Submodule k M) [DirectSum.Decomposition 𝒜] {δ : ℤ}
    (hd : ∀ n, ∀ m ∈ 𝒜 n, d m ∈ 𝒜 (n + δ)) (hp : 0 < p) (hdp : d ^ p = 0) (f : M →ₗ[k] M)
    [FiniteDimensional k (LinearMap.range f)] {h : M →ₗ[k] M}
    (hh : LinearMap.id = f + ∑ i ∈ range p, (d ^ (p - 1 - i)).comp (h.comp (d ^ i))) :
    ∃ P : M →ₗ[k] M, (∀ n, ∀ m ∈ 𝒜 n, P m ∈ 𝒜 n) ∧ P.comp P = P ∧ P.comp d = d.comp P ∧
      FiniteDimensional k (LinearMap.range P) ∧
      ∃ h' : M →ₗ[k] M, (∀ n, ∀ m ∈ 𝒜 n, h' m ∈ 𝒜 (n - (p - 1 : ℕ) * δ)) ∧
        LinearMap.id - P = ∑ i ∈ range p, (d ^ (p - 1 - i)).comp (h'.comp (d ^ i)) := by
  classical
  obtain ⟨ι, a, e, v, b, hv, hb⟩ := exists_string_basis 𝒜 hd hdp
  have hbd (x) : b x ∈ 𝒜 (e x.1 + (x.2 : ℕ) * δ) := hb x ▸ pow_mem hd _ (hv x.1).1
  have hfin := finite_short_strings b hp (fun t => (hv t).2.1) (fun t => (hv t).2.2) hb f hh
  set s := {t | a t ≠ p - 1} with hs
  obtain ⟨h', hh', hP⟩ := exists_homotopy_stringProj b (fun t => (hv t).2.2) hb hp
    (s := sᶜ) fun t ht => not_not.mp ht
  refine ⟨stringProj b s, fun n m hm => ?_, by rw [stringProj_comp, Set.inter_self],
    stringProj_comm b (fun t => (hv t).2.2) hb s, finiteDimensional_range_stringProj b hb hfin,
    h', fun n m hm => ?_, ?_⟩
  · rw [piece_eq_span b _ hbd n] at hm
    refine (Submodule.span_le (p := (𝒜 n).comap (stringProj b s))).mpr ?_ hm
    rintro _ ⟨x, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, stringProj_basis]
    split_ifs
    · exact hbd x
    · exact zero_mem _
  · rw [piece_eq_span b _ hbd n] at hm
    refine (Submodule.span_le (p := (𝒜 (n - (p - 1 : ℕ) * δ)).comap h')).mpr ?_ hm
    rintro _ ⟨x, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rcases hh' x with h0 | ⟨h0, hx⟩
    · rw [h0]
      exact zero_mem _
    · rw [h0, hx]
      simpa using (hv x.1).1
  · rw [← hP, ← stringProj_add_compl b s, add_sub_cancel_left]

end PComplex
