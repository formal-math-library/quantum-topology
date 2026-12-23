/-
The linear algebra of the tangent space of a representation of a surface group: relator, orbit
directions, trace functions.
-/
import Canon.Lemmas.SU2Rep.TraceClass

/-!
# A frame of the tangent space at an irreducible representation of a surface group

Let `ρ` be a representation in `SU(2)` of the free group on the `2g` letters `a i`, `b i` that
sends the relator `R` of the surface group of genus `g` to `1` and two letters to matrices that
do not commute.  The tangent space of `SU(2)^(2g)` at `ρ` is `(ℝ³)^(2g)`: a vector `ξ` gives the
crossed homomorphism with values `ξ` on the letters.  Three linear maps are defined on it:

* `SU2Rep.relatorDiff ρ`, the differential of the relator, with values in `ℝ³`;
* `SU2Rep.orbitDiff ρ`, from `ℝ³`: the directions of the orbit of conjugation, the principal
  crossed homomorphisms;
* `SU2Rep.traceDiff ρ w`, the differential of the trace function of a word `w`.

The orbit map and the differentials of the trace functions are defined for the free group on
any set of letters.  The orbit directions are killed by the differential of the relator and by
the differentials of all trace functions, and a vector killed by the differentials of all trace
functions is an orbit direction.  Hence, for every left inverse `L` of the orbit map, there are
`6g - 6` words `w j` such that `ξ ↦ (relatorDiff ρ ξ, L ξ, (traceDiff ρ (w j) ξ)_j)` is a
bijection of `(ℝ³)^(2g)` onto `ℝ³ × ℝ³ × ℝ^(6g-6)`: `SU2Rep.exists_traceFrame`.
-/

open Matrix

namespace SU2Rep

/-- A family of linear forms on a space of finite dimension `n` with no common zero other than
`0` contains `n` forms with no common zero other than `0`. -/
theorem exists_fin_forall_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {W : Type*} (D : W → V →ₗ[ℝ] ℝ)
    (h : ∀ v, (∀ w, D w v = 0) → v = 0) :
    ∃ w : Fin (Module.finrank ℝ V) → W, ∀ v, (∀ j, D (w j) v = 0) → v = 0 := by
  classical
  have hspan : Submodule.span ℝ (Set.range D) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨v, rfl⟩ := (Module.evalEquiv ℝ V).surjective φ
    apply hφ0
    have hv : v = 0 := h v fun w => by
      have h1 := hφ (Submodule.subset_span (Set.mem_range_self w))
      simpa using h1
    rw [hv, map_zero]
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ (Set.range D)
  let B : Module.Basis b ℝ (Module.Dual ℝ V) :=
    Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hspan])
  have : Finite b := Module.Finite.finite_basis B
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank ℝ V := by
    rw [← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq]
  let e : Fin (Module.finrank ℝ V) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hsel : ∀ f : b, ∃ w, D w = f.1 := fun f => hbS f.2
  choose wsel hwsel using hsel
  refine ⟨fun j => wsel (e j), fun v hv => ?_⟩
  have hall : ∀ f : Module.Dual ℝ V, f v = 0 := by
    intro f
    have hf : f ∈ Submodule.span ℝ (b : Set (Module.Dual ℝ V)) := by
      rw [hbspan, hspan]
      trivial
    induction hf using Submodule.span_induction with
    | mem x hx =>
      have h1 := hv (e.symm ⟨x, hx⟩)
      simp only [Equiv.apply_symm_apply, hwsel] at h1
      exact h1
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  exact (Module.forall_dual_apply_eq_zero_iff ℝ v).1 hall

section Orbit

variable {ι : Type*} (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)

/-- The orbit directions at `ρ`, in coordinates: a vector `k` of `ℝ³`, the coordinates of a matrix
`K` of `su(2)`, is sent to the coordinates of the values `ρ(x) K ρ(x)⁻¹ - K` on the letters `x`
of the principal crossed homomorphism of `K`. -/
noncomputable def orbitDiff : (Fin 3 → ℝ) →ₗ[ℝ] (ι × Fin 3 → ℝ) :=
  LinearMap.pi fun p => su2CoordLin p.2 ∘ₗ
    LinearMap.proj (R := ℝ) (φ := fun _ : FreeGroup ι => Matrix (Fin 2) (Fin 2) ℂ)
      (FreeGroup.of p.1) ∘ₗ coboundaryMap ρ ∘ₗ su2.subtype ∘ₗ su2Equiv.toLinearMap

/-- The differential of the orbit map in coordinates: the coordinates of the values
`ρ x · X · (ρ x)⁻¹ - X` of the coboundary of `X` on the letters `x`. -/
theorem orbitDiff_apply (k : Fin 3 → ℝ) (p : ι × Fin 3) :
    orbitDiff ρ k p = su2CoordLin p.2 ((ρ (FreeGroup.of p.1)).1 * su2Mat (k 0) (k 1) (k 2) *
      (ρ (FreeGroup.of p.1))⁻¹.1 - su2Mat (k 0) (k 1) (k 2)) := rfl

/-- The differential at `ρ` of the trace function of a word `w`, in coordinates: a vector `ξ`,
the coordinates of the values on the letters of a crossed homomorphism `v`, is sent to
`Re tr (v w * ρ w)`. -/
noncomputable def traceDiff (w : FreeGroup ι) : (ι × Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  Complex.reLm ∘ₗ (Matrix.traceLinearMap (Fin 2) ℝ ℂ) ∘ₗ (LinearMap.mulRight ℝ (ρ w).1) ∘ₗ
    freeCocycleLin ρ w ∘ₗ su2Family ι

/-- The differential of the trace function of `w` in coordinates is `Re tr (v w * ρ w)` for the
crossed homomorphism `v` with the given values on the letters. -/
theorem traceDiff_apply (w : FreeGroup ι) (ξ : ι × Fin 3 → ℝ) :
    traceDiff ρ w ξ = ((freeCocycle ρ (su2Family ι ξ) w * (ρ w).1).trace).re :=
  rfl

/-- The matrices with the coordinates of an orbit direction: the values on the letters of a
principal crossed homomorphism. -/
theorem su2Family_orbitDiff (k : Fin 3 → ℝ) (j : ι) :
    su2Family ι (orbitDiff ρ k) j =
      (ρ (FreeGroup.of j)).1 * su2Mat (k 0) (k 1) (k 2) * (ρ (FreeGroup.of j))⁻¹.1 -
        su2Mat (k 0) (k 1) (k 2) := by
  rw [su2Family_apply]
  exact su2Mat_su2CoordLin
    (su2.sub_mem (conj_mem_su2 _ (su2Mat_mem _ _ _)) (su2Mat_mem _ _ _))

/-- The crossed homomorphism of an orbit direction is principal. -/
theorem freeCocycle_su2Family_orbitDiff (k : Fin 3 → ℝ) :
    freeCocycle ρ (su2Family ι (orbitDiff ρ k)) =
      fun w => (ρ w).1 * su2Mat (k 0) (k 1) (k 2) * (ρ w)⁻¹.1 - su2Mat (k 0) (k 1) (k 2) := by
  refine eq_of_cocycle_identity_of_generators ρ (freeCocycle_mul ρ _) ?_ ?_
  · intro v w
    exact coboundary_mul ρ _ v w
  · intro i
    rw [freeCocycle_of, su2Family_orbitDiff]

/-- The differentials of the trace functions vanish on the orbit directions. -/
theorem traceDiff_orbitDiff (w : FreeGroup ι) (k : Fin 3 → ℝ) :
    traceDiff ρ w (orbitDiff ρ k) = 0 := by
  rw [traceDiff_apply, freeCocycle_su2Family_orbitDiff]
  simp only
  rw [trace_conj_sub_mul_eq_zero (ρ w) rfl]
  simp

/-- The orbit map is injective when the images of two letters do not commute. -/
theorem orbitDiff_injective {k l : ι}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k)) :
    Function.Injective (orbitDiff ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hinv : invariants ρ = ⊥ := by
    apply invariants_eq_bot_of_not_commute ρ (g := FreeGroup.of k) (h := FreeGroup.of l)
    intro e
    apply hkl
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul]
    exact e
  have hK : su2Mat (x 0) (x 1) (x 2) ∈ invariants ρ := by
    refine (mem_invariants_iff ρ).2 ⟨su2Mat_mem _ _ _, ?_⟩
    have hgen : ∀ j : ι, FreeGroup.of j ∈ commutingSubgroup ρ (su2Mat (x 0) (x 1) (x 2)) := by
      intro j
      have h1 := su2Family_orbitDiff ρ x j
      rw [hx] at h1
      have h2 : su2Family ι 0 j = 0 := by
        rw [map_zero]
        rfl
      rw [h2] at h1
      exact (conj_eq_iff _ _).1 (sub_eq_zero.1 h1.symm)
    intro w
    have hw : w ∈ commutingSubgroup ρ (su2Mat (x 0) (x 1) (x 2)) := by
      induction w using FreeGroup.induction_on with
      | C1 => exact Subgroup.one_mem _
      | of j => exact hgen j
      | inv_of j ih => exact Subgroup.inv_mem _ ih
      | mul v w hv hw => exact Subgroup.mul_mem _ hv hw
    exact hw
  rw [hinv, Submodule.mem_bot, su2Mat_eq_zero_iff] at hK
  funext t
  fin_cases t
  · exact hK.1
  · exact hK.2.1
  · exact hK.2.2

/-- A tangent vector killed by the differentials of all trace functions is an orbit direction,
when the images of two letters do not commute. -/
theorem exists_orbitDiff_eq_of_traceDiff_eq_zero {k l : ι}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k))
    (ξ : ι × Fin 3 → ℝ) (h : ∀ w, traceDiff ρ w ξ = 0) :
    ∃ x : Fin 3 → ℝ, ξ = orbitDiff ρ x := by
  have hc : freeCocycle ρ (su2Family ι ξ) ∈ cocycles ρ :=
    freeCocycle_mem_cocycles ρ (su2Family_mem ξ)
  have hcob := mem_coboundaries_of_re_trace_eq_zero hkl hc fun w => h w
  obtain ⟨K, hK, hKeq⟩ := (mem_coboundaries_iff ρ).1 hcob
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hK
  refine ⟨![a, b, c], ?_⟩
  funext p
  rw [orbitDiff_apply, ← su2CoordLin_su2Family ξ p.1 p.2,
    ← freeCocycle_of ρ (su2Family ι ξ) p.1, hKeq]
  simp

end Orbit

variable {g : ℕ} (ρ : FreeGroup (Fin g ⊕ Fin g) →* specialUnitaryGroup (Fin 2) ℂ)

/-- The differential of the relator vanishes on the orbit directions, when `ρ` sends the relator
to `1`. -/
theorem relatorDiff_orbitDiff
    (hR : ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1) (k : Fin 3 → ℝ) :
    relatorDiff ρ (orbitDiff ρ k) = 0 := by
  funext t
  rw [relatorDiff_apply, freeCocycle_su2Family_orbitDiff]
  simp [hR]

/-- **The frame of the tangent space.**  Let `ρ` send the relator to `1` and two letters to
matrices that do not commute, and let `L` be a left inverse of the orbit map.  Then there are
`6g - 6` words `w j` such that the differential of the relator, `L` and the differentials of the
trace functions of the `w j` together form a bijection of `(ℝ³)^(2g)` onto
`ℝ³ × ℝ³ × ℝ^(6g-6)`. -/
theorem exists_traceFrame
    (hR : ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1) {k l : Fin g ⊕ Fin g}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k))
    (L : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hL : ∀ x, L (orbitDiff ρ x) = x) :
    ∃ w : Fin (6 * g - 6) → FreeGroup (Fin g ⊕ Fin g),
      Function.Bijective fun ξ : ((Fin g ⊕ Fin g) × Fin 3) → ℝ =>
        (relatorDiff ρ ξ, L ξ, fun j => traceDiff ρ (w j) ξ) := by
  classical
  set JL : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    (relatorDiff ρ).prod L with hJL
  have hJLa : ∀ ξ, JL ξ = (relatorDiff ρ ξ, L ξ) := fun ξ => rfl
  have hsurj : Function.Surjective JL := by
    rintro ⟨j, l'⟩
    obtain ⟨ξ₁, hξ₁⟩ := relatorDiff_surjective ρ hkl j
    refine ⟨ξ₁ + orbitDiff ρ (l' - L ξ₁), ?_⟩
    rw [hJLa, map_add, map_add, relatorDiff_orbitDiff ρ hR, hL, hξ₁]
    simp
  have hE : Module.finrank ℝ (((Fin g ⊕ Fin g) × Fin 3) → ℝ) = 6 * g := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
    ring
  have hker : Module.finrank ℝ (LinearMap.ker JL) + 6 = 6 * g := by
    have h1 := LinearMap.finrank_range_add_finrank_ker JL
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, hE] at h1
    simp at h1
    omega
  have hfin : Module.finrank ℝ (LinearMap.ker JL) = 6 * g - 6 := by omega
  obtain ⟨w', hw'⟩ := exists_fin_forall_eq_zero
    (fun w : FreeGroup (Fin g ⊕ Fin g) => (traceDiff ρ w).comp (LinearMap.ker JL).subtype) (by
      intro v hv
      obtain ⟨x, hx⟩ := exists_orbitDiff_eq_of_traceDiff_eq_zero ρ hkl v.1 fun w => hv w
      have h1 : JL v.1 = 0 := v.2
      rw [hJLa, Prod.mk_eq_zero, hx, hL] at h1
      apply Subtype.ext
      rw [hx, h1.2, map_zero]
      rfl)
  refine ⟨fun j => w' (Fin.cast hfin.symm j), ?_⟩
  set M : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ]
      (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (6 * g - 6) → ℝ) :=
    (relatorDiff ρ).prod (L.prod (LinearMap.pi fun j => traceDiff ρ (w' (Fin.cast hfin.symm j))))
    with hM
  have hMa : ∀ ξ, M ξ = (relatorDiff ρ ξ, L ξ,
      fun j => traceDiff ρ (w' (Fin.cast hfin.symm j)) ξ) := fun ξ => rfl
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    rw [hMa, Prod.mk_eq_zero, Prod.mk_eq_zero] at hξ
    obtain ⟨h1, h2, h3⟩ := hξ
    have hmem : ξ ∈ LinearMap.ker JL := by
      rw [LinearMap.mem_ker, hJLa, h1, h2]
      rfl
    have h4 := hw' ⟨ξ, hmem⟩ (by
      intro j
      have h5 := congrFun h3 (Fin.cast hfin j)
      simpa using h5)
    exact congrArg Subtype.val h4
  have hfr : Module.finrank ℝ (((Fin g ⊕ Fin g) × Fin 3) → ℝ) =
      Module.finrank ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (6 * g - 6) → ℝ)) := by
    rw [hE, Module.finrank_prod, Module.finrank_prod]
    simp
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj⟩

end SU2Rep
