import Canon.Lemmas.Soergel.Singular.PolynomialAction

/-!
# Bimodule maps out of complexes with homogeneous generators

When the two rings applied to some homogeneous elements span a complex of bimodules, a map that
commutes with the variables keeps the bidegrees as soon as it does on these elements.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.GradedBimoduleComplex.IsBimodHom.of_generators`.
-/

open MvPolynomial

noncomputable section

namespace Soergel

namespace Internal

variable {k : Type*} [CommRing k] {ι ι' : Type*} [DecidableEq ι] {V W : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A linear map that sends homogeneous elements spanning the space to homogeneous ones of the
degrees given by a shift sends the pieces to pieces. -/
theorem mem_of_spanning {P : ι → Submodule k V} (hP : DirectSum.IsInternal P)
    (Q : ι' → Submodule k W) (σ : ι → ι') (f : V →ₗ[k] W) {α : Type*} (s : α → V) (deg : α → ι)
    (hs : ∀ x, s x ∈ P (deg x)) (hfs : ∀ x, f (s x) ∈ Q (σ (deg x)))
    (hspan : ∀ v, v ∈ Submodule.span k (Set.range s)) {i : ι} {v : V} (hv : v ∈ P i) :
    f v ∈ Q (σ i) := by
  have h : ∀ u ∈ Submodule.span k (Set.range s), f (proj P hP i u) ∈ Q (σ i) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      by_cases hx : i = deg x
      · rw [hx, proj_of_mem P hP (hs x)]
        exact hfs x
      · rw [proj_of_mem_ne P hP hx (hs x), map_zero]
        exact zero_mem _
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [map_add, map_add]; exact add_mem hu hw
    | smul c u _ hu => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hu
  simpa [proj_of_mem P hP hv] using h v (hspan v)

end Internal

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ : Type} {wl : ι → ℤ} {wm : κ → ℤ}
  {M N : GradedBimoduleComplex k wl wm}

/-- **A map that commutes with the variables and keeps the bidegrees of homogeneous generators
is a bimodule map.** -/
theorem IsBimodHom.of_generators {f : M.carrier →ₗ[k] N.carrier}
    (hl : ∀ i m, f (M.xl i m) = N.xl i (f m)) (hr : ∀ j m, f (M.xr j m) = N.xr j (f m))
    {V : Type} (e : V → M.carrier) (p h : V → ℤ) (he : ∀ v, e v ∈ M.piece (p v) (h v))
    (hfe : ∀ v, f (e v) ∈ N.piece (p v) (h v))
    (hspan : ∀ m, m ∈ Submodule.span k (Set.range fun x : V × MvPolynomial ι k × MvPolynomial κ k =>
      M.leftAct x.2.1 (M.rightAct x.2.2 (e x.1)))) :
    IsBimodHom M N 0 0 f := by
  classical
  refine ⟨hl, hr, fun a b m hm => ?_⟩
  rw [add_zero, add_zero]
  let s : V × (ι →₀ ℕ) × (κ →₀ ℕ) → M.carrier := fun x =>
    M.leftAct (monomial x.2.1 (1 : k)) (M.rightAct (monomial x.2.2 (1 : k)) (e x.1))
  let deg : V × (ι →₀ ℕ) × (κ →₀ ℕ) → ℤ × ℤ := fun x =>
    (p x.1 + Finsupp.weight wm x.2.2 + Finsupp.weight wl x.2.1, h x.1)
  refine Internal.mem_of_spanning (P := fun q : ℤ × ℤ => M.piece q.1 q.2) M.isInternal
    (fun q : ℤ × ℤ => N.piece q.1 q.2) (fun q => q) f s deg (fun x => ?_) (fun x => ?_)
        (fun m => ?_)
    (i := (a, b)) hm
  · exact M.leftAct_mem (isWeightedHomogeneous_monomial _ _ _ rfl)
      (M.rightAct_mem (isWeightedHomogeneous_monomial _ _ _ rfl) (he x.1))
  · have hx : f (s x) = N.leftAct (monomial x.2.1 (1 : k))
        (N.rightAct (monomial x.2.2 (1 : k)) (f (e x.1))) :=
      (map_varAct _ _ _ _ f hl _ _).trans (congrArg _ (map_varAct _ _ _ _ f hr _ _))
    rw [hx]
    exact N.leftAct_mem (isWeightedHomogeneous_monomial _ _ _ rfl)
      (N.rightAct_mem (isWeightedHomogeneous_monomial _ _ _ rfl) (hfe x.1))
  · refine Submodule.span_le.2 ?_ (hspan m)
    rintro _ ⟨⟨v, P, R⟩, rfl⟩
    show M.leftAct P (M.rightAct R (e v)) ∈ Submodule.span k (Set.range s)
    rw [P.as_sum, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [R.as_sum, map_sum, LinearMap.sum_apply, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← mul_one (coeff i P), ← mul_one (coeff j R), ← smul_eq_mul, ← smul_eq_mul, ← smul_monomial,
      ← smul_monomial,
      map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(v, i, j), rfl⟩))

end GradedBimoduleComplex

end Soergel
