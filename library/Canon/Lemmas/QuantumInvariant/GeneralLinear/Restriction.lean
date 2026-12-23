/-
The simple modules of `U_q(gl_N)` in matrix form, over `U_q(sl_N)`.
-/
import Canon.Lemmas.Checks.GlRestriction
import Canon.Lemmas.QuantumInvariant.GeneralLinear.Braiding
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists

/-!
# Simple modules of `U_q(gl_N)` in matrix form

A simple module of `U_q(gl_N)` given by matrices is spanned by the images of its highest weight
vector under the words in the `F_i`, and it is a simple module of `U_q(sl_N)` whose highest weight
is the family of the differences of two consecutive exponents.

## Main results

* `QuantumInvariant.exists_highest_span`.
* `QuantumInvariant.isHighestWeightSum_slRestrict`.
-/

open scoped Kronecker

namespace QuantumInvariant

open QuantumGroup QuantumSchurWeyl Checks.GlRestriction IsLinkValue

variable {K : Type*} [Field K]

/-- The module of `U_q(gl_N)` given by matrices. -/
noncomputable def glModule {N : ℕ} {q : Kˣ} {d : ℕ}
    (ρ : Uq K q (glLattice N) →ₐ[K] Matrix (Fin d) (Fin d) K) :
    Hopf.FDRep K (Uq K q (glLattice N)) where
  V := Fin d → K
  ρ := columnRep ρ

section Simple

variable {N d : ℕ} {q : Kˣ} {l : Fin N → ℤ}
  {ρ : Uq K q (glLattice N) →ₐ[K] Matrix (Fin d) (Fin d) K}

/-- The highest weight vector of a simple module generates it over the `F_i`. -/
theorem exists_highest_span (h : IsGlHighestWeightModule q l (glModule ρ)) :
    ∃ z : Fin d → K, z ≠ 0 ∧ IsGlWeightVector ρ l z ∧ IsGlSingular ρ z ∧
      Submodule.span K (Set.range fun w : List (Fin (N - 1)) =>
        (ρ (w.map (Uq.F K q (glLattice N))).prod).mulVec z) = ⊤ := by
  obtain ⟨v, hv0, hE, hK⟩ : ∃ v : RepModule (columnRep ρ), v ≠ 0 ∧
      (∀ i, Uq.E K q (glLattice N) i • v = 0) ∧
      ∀ j, Uq.K K q (glLattice N) (Pi.single j 1) • v = ((q ^ l j : Kˣ) : K) • v := by
    obtain ⟨v, hv0, hE, hK⟩ := h.exists_highest
    exact ⟨v, hv0, hE, fun j => by rw [Units.val_zpow_eq_zpow_val]; exact hK j⟩
  have hv := isHighestWeightVector_glWeight (q := q) (l := l) hv0 hE hK
  have hspan : Submodule.span (Uq K q (glLattice N)) {v} = ⊤ := by
    have hmem := Submodule.mem_span_singleton_self (R := Uq K q (glLattice N)) v
    rcases h.irreducible.2 ((Submodule.span (Uq K q (glLattice N)) {v}).restrictScalars K)
      fun a w hw => Submodule.smul_mem (Submodule.span (Uq K q (glLattice N)) {v}) a hw with hb | ht
    · rw [(Submodule.restrictScalars_eq_bot_iff ..).1 hb] at hmem
      exact absurd ((Submodule.mem_bot _).1 hmem) hv0
    · exact (Submodule.restrictScalars_eq_top_iff ..).1 ht
  have hF := Uq.span_prod_F_eq_top hv.2.1 hE hspan
  obtain ⟨z, rfl⟩ := (RepModule.of (columnRep ρ)).surjective v
  refine ⟨z, fun h0 => hv0 (by rw [h0, map_zero]), fun γ => ?_, fun i => ?_, ?_⟩
  · have := hv.2.1 γ
    rw [RepModule.smul_of, columnRep_apply, ← map_smul] at this
    exact (RepModule.of (columnRep ρ)).injective this
  · have := hE i
    rw [RepModule.smul_of, columnRep_apply] at this
    exact (map_eq_zero_iff _ (RepModule.of (columnRep ρ)).injective).1 this
  · refine Submodule.map_injective_of_injective (f := (RepModule.of (columnRep ρ)).toLinearMap)
      (RepModule.of (columnRep ρ)).injective ?_
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range, ← hF]
    rfl

/-- The sum of the exponents of a weight of a simple module is the one of its highest weight. -/
theorem IsGlWeightVector.sum_eq (h : IsGlHighestWeightModule q l (glModule ρ))
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {μ : Fin N → ℤ} {y : Fin d → K}
    (hy : IsGlWeightVector ρ μ y) (hy0 : y ≠ 0) : ∑ j, μ j = ∑ j, l j := by
  obtain ⟨z, -, hz, -, hspan⟩ := exists_highest_span h
  have h1 : (ρ (Uq.K K q (glLattice N) fun _ => 1)).mulVecLin =
      ((q ^ (∑ j, l j) : Kˣ) : K) • LinearMap.id := by
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨w, rfl⟩
    have hroot : ∑ j, (w.map (glLattice N).root).sum j = 0 := by
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.map_cons, List.sum_cons]
        simp only [Pi.add_apply, Finset.sum_add_distrib, ih, add_zero]
        simp [glLattice]
    rw [Matrix.mulVecLin_apply, hz.prod_F w, LinearMap.smul_apply, LinearMap.id_apply]
    simp [Finset.sum_sub_distrib, hroot]
  have h2 : ((q ^ (∑ j, μ j) : Kˣ) : K) • y = ((q ^ (∑ j, l j) : Kˣ) : K) • y := by
    have := hy fun _ => 1
    simp only [mul_one] at this
    rw [← this]
    exact congrArg (fun f => f y) h1
  exact val_zpow_injective (fun m hm => hq m (Nat.pos_of_ne_zero hm))
    (smul_left_injective K hy0 h2)

end Simple

variable {n : ℕ} (s : Kˣ) {β : Type*} [Fintype β] [DecidableEq β]

/-- The restriction to `U_q(sl_N)`, `N = n + 1`, of a module of `U_q(gl_N)`. -/
noncomputable def slRestrict
    (σ : Uq K (s ^ (CartanDatum.typeA n).index) (glLattice (n + 1)) →ₐ[K] Matrix β β K) :
    Uq K (s ^ (CartanDatum.typeA n).index) (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[K]
      Matrix β β K :=
  σ.comp (slHom (s ^ (CartanDatum.typeA n).index) (n + 1))

variable {s}
  (σ : Uq K (s ^ (CartanDatum.typeA n).index) (glLattice (n + 1)) →ₐ[K] Matrix β β K)

/-- The elements `E_i` in the restriction. -/
theorem slRestrict_E (i : Fin n) :
    slRestrict s σ (Uq.E K _ _ i) = σ (Uq.E K _ (glLattice (n + 1)) i) :=
  congrArg σ (Uq.mapLattice_E ..)

/-- The elements `F_i` in the restriction. -/
theorem slRestrict_F (i : Fin n) :
    slRestrict s σ (Uq.F K _ _ i) = σ (Uq.F K _ (glLattice (n + 1)) i) :=
  congrArg σ (Uq.mapLattice_F ..)

/-- The elements `K_i` of `U_q(sl_N)` act as `K_i K_(i+1)⁻¹`. -/
theorem slRestrict_K_single (i : Fin n) (z : ℤ) :
    slRestrict s σ (Uq.K K _ _ (Finsupp.single i z)) =
      σ (Uq.K K _ (glLattice (n + 1)) (z • (glLattice (n + 1)).root i)) := by
  refine congrArg σ ((Uq.mapLattice_K ..).trans (congrArg _ ?_))
  exact (Finsupp.liftAddHom_apply_single ..).trans rfl

/-- The matrices of the `E_i` on the tensor square agree. -/
theorem tensorE_slRestrict (i : Fin n) :
    tensorE (CartanDatum.typeA n) s (slRestrict s σ) i = glTensorE σ i := by
  rw [tensorE, slRestrict_E, slRestrict_K_single, one_smul]
  rfl

/-- The matrices of the `F_i` on the tensor square agree. -/
theorem tensorF_slRestrict (i : Fin n) :
    tensorF (CartanDatum.typeA n) s (slRestrict s σ) i = glTensorF σ i := by
  rw [tensorF, slRestrict_F, ← Finsupp.single_neg, slRestrict_K_single, neg_smul, one_smul]
  rfl

variable {σ}

/-- Singular vectors stay singular in the restriction. -/
theorem IsGlSingular.slRestrict {x : β → K} (h : IsGlSingular σ x) :
    IsSingular (CartanDatum.typeA n) s (slRestrict s σ) x := fun i => by
  rw [slRestrict_E]
  exact h i

/-- The weight in the restriction is the family of the differences of the exponents. -/
theorem IsGlWeightVector.slRestrict {μ : Fin (n + 1) → ℤ} {x : β → K}
    (h : IsGlWeightVector σ μ x) :
    IsWeightVector (CartanDatum.typeA n) s (slRestrict s σ) (diff μ) x := fun i => by
  rw [slRestrict_K_single, one_smul, h]
  have hd : ((CartanDatum.typeA n).d i : ℤ) = 1 := by simp [CartanDatum.typeA, CartanDatum.ofSymm]
  rw [hd, one_mul]
  congr 3
  exact glWeight_root μ i

/-- **The restriction to `U_q(sl_N)`** of a simple module of `U_q(gl_N)` in matrix form. -/
theorem isHighestWeightSum_slRestrict (h2 : (2 : K) ≠ 0)
    (hq : ∀ m : ℕ, 0 < m → (s ^ (CartanDatum.typeA n).index) ^ m ≠ 1) {l : Fin (n + 1) → ℤ} {d : ℕ}
    {ρ : Uq K (s ^ (CartanDatum.typeA n).index) (glLattice (n + 1)) →ₐ[K]
      Matrix (Fin d) (Fin d) K} (h : IsGlHighestWeightModule _ l (glModule ρ)) :
    IsHighestWeightSum (CartanDatum.typeA n) s (slRestrict s ρ) fun _ => diff l := by
  obtain ⟨z, hz0, hz, hzE, -⟩ := exists_highest_span h
  obtain ⟨-, e, he⟩ := exists_linearEquiv_simpleModule h2 hq h
  have : IsSimpleModule (Uq K (s ^ (CartanDatum.typeA n).index)
      (RootDatum.rootLattice (glCartan (n + 1)))) (SimpleModule (s ^ (CartanDatum.typeA n).index)
      (RootDatum.rootLattice (glCartan (n + 1))) ((glCartan (n + 1)).weight (diff l))) :=
    isSimpleModule_simpleModule (Uq.serreDatum_wt_ne_one
      (fun m hm => hq m (Nat.pos_of_ne_zero hm))
      (LatticeDatum.separates_rootLattice _ (CartanDatum.isFiniteType_typeA _)))
  refine ⟨fun u a b hab => absurd rfl hab, fun _ => ⟨⟨z, hz0, fun b hb => absurd rfl hb,
    hz.slRestrict, hzE.slRestrict⟩, fun y hy _ t _ => ?_⟩⟩
  have hspan := (eq_bot_or_eq_top (Submodule.span (Uq K (s ^ (CartanDatum.typeA n).index)
    (RootDatum.rootLattice (glCartan (n + 1)))) {e y})).resolve_left fun h0 =>
      hy ((map_eq_zero_iff e e.injective).1 (Submodule.span_singleton_eq_bot.1 h0))
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top : e t ∈ _)
  exact ⟨u, e.injective ((he u y).trans hu)⟩

end QuantumInvariant
