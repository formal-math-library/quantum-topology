/-
Complete reducibility of the weight modules of the unrolled quantum group of `sl(2)` whose
weights are not integers.
-/
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.Lemmas.QuantumGroup.UnrolledUniversal
import Canon.Lemmas.QuantumGroup.Eigenbasis
import Canon.ModifiedTrace
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Generic semisimplicity of the weight modules of `U_q^H sl(2)`

At `q = exp (π i / r)`, a finite-dimensional weight module on which `E ^ r` and `F ^ r` vanish
and none of whose weights is an integer is a direct sum of modules `V_γ` with `γ` not an integer.

The vectors killed by `E` have a basis `m_1, …, m_n` of weight vectors
(`WeightModuleB.exists_basis_ker_E`). A vector `m_i` of weight `λ_i` is the image of the highest
weight vector under a morphism `φ_i : V_(λ_i - r + 1) ⟶ M`, and the sum of the `φ_i` is a
bijection: it is injective because a vector of `V_γ`, `γ` not an integer, killed by `E` is a
multiple of the highest weight vector, and surjective because `M` is spanned by images of
morphisms from modules `V_γ`.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.exists_typicalModule_decomposition`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.exists_bicone_typicalModule`: the decomposition.
* `QuantumGroup.UnrolledSl2.WeightModuleB.exists_iso_typicalModule_of_isSimple`: a weight module
  of non-integral degree whose endomorphisms are the scalars is isomorphic to a module `V_γ`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.generic_semisimple`: in a degree that is not the class
  of an integer the weight modules are direct sums of simple ones, and non-isomorphic simple
  ones have no non-zero morphisms between them.
-/

open CategoryTheory CategoryTheory.Limits

namespace QuantumGroup

namespace UnrolledSl2

variable {r n : ℕ} {lam : ℂ}

/-- In a highest weight representation whose coefficients `c_j`, `0 < j < n`, do not vanish, the
vectors killed by `E` are the multiples of the highest weight vector `v_0`. -/
theorem highestWeightRep_eq_smul_single_of_E_apply (h : hwCoeff r lam n = 0)
    (hc : ∀ j, 0 < j → j < n → hwCoeff r lam j ≠ 0) (hn : 0 < n) {w : Fin n → ℂ}
    (hw : (highestWeightRep r n lam h).ρ E w = 0) :
    w = w ⟨0, hn⟩ • (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) := by
  ext i
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    simp
  · have hi' : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    obtain ⟨j, hj⟩ : ∃ j, (i : ℕ) = j + 1 := Nat.exists_eq_succ_of_ne_zero hi'
    have hjn : j + 1 < n := hj ▸ i.2
    have h1 := congrFun hw ⟨j, by omega⟩
    rw [highestWeightRep_E_apply, dif_pos hjn] at h1
    have h2 : w ⟨j + 1, hjn⟩ = 0 :=
      (mul_eq_zero.mp h1).resolve_left (hc _ (Nat.succ_pos j) hjn)
    have h3 : i = ⟨j + 1, hjn⟩ := Fin.ext hj
    rw [h3, h2]
    simp [Fin.ext_iff]

namespace WeightModuleB

/-- The underlying linear map of a finite sum of morphisms of weight modules. -/
theorem sum_hom_apply {M N : WeightModuleB r} {ι : Type*} (s : Finset ι)
    (f : ι → (M ⟶ N)) (x : M.obj.V) :
    (∑ i ∈ s, f i).hom.1 x = ∑ i ∈ s, (f i).hom.1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The vectors of a weight module killed by `E` (the highest weight vectors) have a basis of
weight vectors. -/
theorem exists_basis_ker_E (M : WeightModuleB r) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (LinearMap.ker (M.obj.ρ E))) (wt : Fin n → ℂ),
      ∀ i, M.obj.ρ H (b i : M.obj.V) = wt i • (b i : M.obj.V) := by
  have hK : ∀ x ∈ LinearMap.ker (M.obj.ρ E), M.obj.ρ H x ∈ LinearMap.ker (M.obj.ρ E) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h1 := congrArg (fun φ : Module.End ℂ M.obj.V => φ x) (rho_H_mul_E (V := M))
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, hx, map_zero,
      smul_zero, add_zero] at h1
    exact h1.symm
  have hT := Module.End.genEigenspace_restrict_eq_top hK (k := 1) M.property.1
  obtain ⟨ι, _, B, wt, hB⟩ := Module.End.exists_basis_of_iSup_eigenspace _ hT
  refine ⟨Fintype.card ι, B.reindex (Fintype.equivFin ι),
    fun i => wt ((Fintype.equivFin ι).symm i), fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact congrArg Subtype.val (hB _)


/-- In a weight module whose degree is not the class of an integer, no weight is an integer. -/
theorem ne_intCast_of_hasDegree {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {M : WeightModuleB r} (hM : hasDegree r g M) (μ : ℂ) (x : M.obj.V) (hx : x ≠ 0)
    (hμ : M.obj.ρ H x = μ • x) (a : ℤ) : μ ≠ a := by
  rintro rfl
  exact hg ⟨a, hM _ (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hμ, hx⟩)⟩

/-- The module `V_γ` has the degree of every weight module in which `γ + r - 1` is a weight. -/
theorem hasDegree_typicalModule_of_apply {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {M : WeightModuleB r} (hM : hasDegree r g M) {γ : ℂ} {x : M.obj.V} (hx : x ≠ 0)
    (hγ : M.obj.ρ H x = (γ + r - 1) • x) : hasDegree r g (typicalModule r γ) := by
  have h1 := hM _ (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hγ, hx⟩)
  rw [← h1]
  exact hasDegree_highestWeightRep _ le_rfl

variable [NeZero r]

/-- **Complete reducibility in non-integral degree.**  A weight module `M` none of whose weights
is an integer is the direct sum of finitely many modules `V_γ` with `γ` not an integer: there are
morphisms `ι i : V_(γ i) ⟶ M` and `π i : M ⟶ V_(γ i)` with `π i ∘ ι i = 1`, `π j ∘ ι i = 0` for
`i ≠ j` and `∑ ι i ∘ π i = 1`; each highest weight `γ i + r - 1` is a weight of `M`. -/
theorem exists_typicalModule_decomposition (M : WeightModuleB r)
    (hM : ∀ (μ : ℂ) (x : M.obj.V), x ≠ 0 → M.obj.ρ H x = μ • x → ∀ a : ℤ, μ ≠ a) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (ι : ∀ i, typicalModule r (γ i) ⟶ M)
      (π : ∀ i, M ⟶ typicalModule r (γ i)),
      (∀ i, ι i ≫ π i = 𝟙 (typicalModule r (γ i))) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
        ∑ i, π i ≫ ι i = 𝟙 M ∧ ∀ i, (∀ a : ℤ, γ i ≠ a) ∧
          ∃ x : M.obj.V, x ≠ 0 ∧ M.obj.ρ H x = (γ i + r - 1) • x := by
  have hr : 0 < r := Nat.pos_of_neZero r
  obtain ⟨n, b, wt, hb⟩ := exists_basis_ker_E M
  have hE : ∀ i, M.obj.ρ E (b i : M.obj.V) = 0 := fun i => LinearMap.mem_ker.mp (b i).2
  have hne : ∀ i, (b i : M.obj.V) ≠ 0 := fun i h0 => b.ne_zero i (Subtype.ext h0)
  have hH : ∀ i, M.obj.ρ H (b i : M.obj.V) = (wt i - r + 1 + r - 1) • (b i : M.obj.V) :=
    fun i => by
      rw [hb]
      congr 1
      ring
  have hγ : ∀ i, ∀ a : ℤ, wt i - r + 1 ≠ a := by
    intro i a ha
    refine hM (wt i) _ (hne i) (hb i) (a + r - 1) ?_
    push_cast
    linear_combination ha
  have hli : ∀ c : Fin n → ℂ, ∑ i, c i • (b i : M.obj.V) = 0 → ∀ i, c i = 0 := by
    intro c hc
    refine Fintype.linearIndependent_iff.mp b.linearIndependent c (Subtype.ext ?_)
    rw [Submodule.coe_sum, Submodule.coe_zero]
    simpa only [Submodule.coe_smul] using hc
  have hspan : ∀ x : M.obj.V, M.obj.ρ E x = 0 →
      ∃ c : Fin n → ℂ, x = ∑ i, c i • (b i : M.obj.V) := by
    intro x hx
    refine ⟨fun i => b.repr ⟨x, LinearMap.mem_ker.mpr hx⟩ i, ?_⟩
    have h1 := congrArg Subtype.val (b.sum_repr ⟨x, LinearMap.mem_ker.mpr hx⟩)
    rw [Submodule.coe_sum] at h1
    simpa only [Submodule.coe_smul] using h1.symm
  choose φ hφ using fun i => exists_hom_typicalModule (wt i - r + 1) M (hE i) (hH i)
  have hφ0 : ∀ i, (φ i).hom.1 (Pi.single ⟨0, hr⟩ 1) = (b i : M.obj.V) := fun i => by
    rw [hφ]
    rfl
  -- the sum of the morphisms `φ i`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → (Fin r → ℂ)) →ₗ[ℂ] M.obj.V,
      ∀ x : Fin n → (Fin r → ℂ), Φ x = ∑ i, (φ i).hom.1 (x i) :=
    ⟨∑ i, ((φ i).hom.1 : (Fin r → ℂ) →ₗ[ℂ] M.obj.V) ∘ₗ LinearMap.proj i, fun x => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]⟩
  have hΦρ : ∀ (a : UnrolledSl2 ℂ (rootQ r)) (x : Fin n → (Fin r → ℂ)),
      M.obj.ρ a (Φ x) = Φ (fun i => (typicalModule r (wt i - r + 1)).obj.ρ a (x i)) := by
    intro a x
    rw [hΦ, hΦ, map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg (fun ψ => ψ (x i)) ((φ i).hom.2 a)).symm
  have hΦpow : ∀ (a : UnrolledSl2 ℂ (rootQ r)) (k : ℕ) (x : Fin n → (Fin r → ℂ)),
      (M.obj.ρ a ^ k) (Φ x) =
        Φ (fun i => ((typicalModule r (wt i - r + 1)).obj.ρ a ^ k) (x i)) := by
    intro a k x
    have h1 := hΦρ (a ^ k) x
    simpa only [map_pow] using h1
  -- injectivity
  have hinj : ∀ k : ℕ, ∀ x : Fin n → (Fin r → ℂ), Φ x = 0 →
      (∀ i, ((typicalModule r (wt i - r + 1)).obj.ρ E ^ k) (x i) = 0) → x = 0 := by
    intro k
    induction k with
    | zero =>
      intro x _ hx
      funext i
      simpa using hx i
    | succ k ih =>
      intro x hx0 hx
      have hy : ∀ i, ((typicalModule r (wt i - r + 1)).obj.ρ E ^ k) (x i) =
          (((typicalModule r (wt i - r + 1)).obj.ρ E ^ k) (x i)) ⟨0, hr⟩ •
            (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) := fun i =>
        highestWeightRep_eq_smul_single_of_E_apply _
          (fun j hj hjr => hwCoeff_typical_ne_zero (Or.inl (hγ i)) hj hjr) hr (by
            rw [← Module.End.mul_apply, ← pow_succ']
            exact hx i)
      have h0 : Φ (fun i => ((typicalModule r (wt i - r + 1)).obj.ρ E ^ k) (x i)) = 0 := by
        rw [← hΦpow, hx0, map_zero]
      rw [hΦ] at h0
      have h1 : ∑ i, (((typicalModule r (wt i - r + 1)).obj.ρ E ^ k) (x i)) ⟨0, hr⟩ •
          (b i : M.obj.V) = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [hy i]
        rw [map_smul, hφ0 i]
      have h2 := hli _ h1
      refine ih x hx0 fun i => ?_
      rw [hy i, h2 i, zero_smul]
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hinj r x hx fun i => by
      rw [(typicalModule r (wt i - r + 1)).E_pow]
      rfl
  -- surjectivity
  have hΦsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← M.property.1]
    refine iSup_le fun μ x hx => ?_
    rw [Module.End.mem_eigenspace_iff] at hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    · refine Submodule.span_le.mpr ?_ (mem_span_range_hom_typicalModule hx (hM μ x hx0 hx))
      rintro _ ⟨α, g, w, rfl⟩
      -- the image of the highest weight vector
      have hg0 : M.obj.ρ E (g.hom.1 (Pi.single ⟨0, hr⟩ 1)) = 0 := by
        have h1 := congrArg (fun ψ => ψ (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) (g.hom.2 E)
        simp only [LinearMap.comp_apply] at h1
        rw [← h1, highestWeightRep_E_single_zero _ hr, map_zero]
      obtain ⟨c, hc⟩ := hspan _ hg0
      have hmem0 : g.hom.1 (Pi.single ⟨0, hr⟩ 1) ∈ LinearMap.range Φ := by
        refine ⟨fun i => c i • (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ), ?_⟩
        rw [hΦ, hc]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hφ0 i]
      have hmem : ∀ j : Fin r, g.hom.1 (Pi.single j 1) ∈ LinearMap.range Φ := by
        intro j
        have h1 := congrArg (fun ψ => ψ (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ))
          (g.hom.2 (F ^ (j : ℕ)))
        simp only [LinearMap.comp_apply, map_pow] at h1
        rw [highestWeightRep_F_pow_single_zero _ j.2] at h1
        rw [h1]
        obtain ⟨y, hy⟩ := hmem0
        exact ⟨_, ((hΦpow F j y).symm.trans (by rw [hy]))⟩
      change g.hom.1 w ∈ LinearMap.range Φ
      rw [pi_eq_sum_univ' w, map_sum]
      exact Submodule.sum_mem _ fun j _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (hmem j)
  -- the inverse and the projections
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin n → (Fin r → ℂ)) ≃ₗ[ℂ] M.obj.V, ∀ x, Ψ x = Φ x :=
    ⟨LinearEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩, fun x => rfl⟩
  have hπ : ∀ i, Hopf.IsRepHom M.obj.ρ (typicalModule r (wt i - r + 1)).obj.ρ
      (LinearMap.proj i ∘ₗ Ψ.symm.toLinearMap) := by
    intro i a
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Ψ.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply]
    rw [LinearEquiv.symm_apply_apply, hΨ, hΦρ, ← hΨ, LinearEquiv.symm_apply_apply]
  obtain ⟨π, hπ'⟩ : ∃ π : ∀ i, M ⟶ typicalModule r (wt i - r + 1),
      ∀ i y, (π i).hom.1 y = (Ψ.symm y) i :=
    ⟨fun i => ObjectProperty.homMk ⟨_, hπ i⟩, fun i y => rfl⟩
  have key : ∀ (j : Fin n) (w : Fin r → ℂ), Ψ.symm ((φ j).hom.1 w) = Pi.single j w := by
    intro j w
    rw [LinearEquiv.symm_apply_eq, hΨ, hΦ, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, map_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hιπ : ∀ j, φ j ≫ π j = 𝟙 (typicalModule r (wt j - r + 1)) := by
    intro j
    ext1
    refine Subtype.ext (LinearMap.ext fun w => ?_)
    change (π j).hom.1 ((φ j).hom.1 w) = w
    rw [hπ', key, Pi.single_eq_same]
  have hιπ' : ∀ j j', j ≠ j' → φ j ≫ π j' = 0 := by
    intro j j' hjj
    ext1
    refine Subtype.ext (LinearMap.ext fun w => ?_)
    change (π j').hom.1 ((φ j).hom.1 w) = 0
    rw [hπ', key, Pi.single_eq_of_ne (Ne.symm hjj)]
  have htotal : ∑ j, π j ≫ φ j = 𝟙 M := by
    ext1
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    rw [sum_hom_apply]
    change ∑ i, (φ i).hom.1 ((π i).hom.1 y) = y
    simp only [hπ']
    rw [← hΦ, ← hΨ, LinearEquiv.apply_symm_apply]
  exact ⟨n, fun i => wt i - r + 1, φ, π, hιπ, hιπ', htotal, fun i => ⟨hγ i, _, hne i, hH i⟩⟩

/-- A weight module none of whose weights is an integer is the point of a bilimit bicone over
finitely many modules `V_γ` with `γ` not an integer, each of whose highest weights `γ + r - 1` is
a weight of the module. -/
theorem exists_bicone_typicalModule (M : WeightModuleB r)
    (hM : ∀ (μ : ℂ) (x : M.obj.V), x ≠ 0 → M.obj.ρ H x = μ • x → ∀ a : ℤ, μ ≠ a) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (b : Bicone fun i => typicalModule r (γ i)),
      b.pt = M ∧ Nonempty b.IsBilimit ∧ ∀ i, (∀ a : ℤ, γ i ≠ a) ∧
        ∃ x : M.obj.V, x ≠ 0 ∧ M.obj.ρ H x = (γ i + r - 1) • x := by
  obtain ⟨n, γ, ι, π, h1, h2, h3, h4⟩ := exists_typicalModule_decomposition M hM
  refine ⟨n, γ, { pt := M, π := π, ι := ι, ι_π := fun j j' => ?_ }, rfl,
    ⟨isBilimitOfTotal _ h3⟩, h4⟩
  by_cases hjj : j = j'
  · subst hjj
    rw [dif_pos rfl, eqToHom_refl]
    exact h1 j
  · rw [dif_neg hjj]
    exact h2 j j' hjj

/-- The module `V_γ` is simple, for every complex `γ`: its endomorphisms are the scalars. -/
theorem isSimple_typicalModule (γ : ℂ) : ModifiedTrace.IsSimple ℂ (typicalModule r γ) :=
  typicalModule_smul_id_bijective (Nat.pos_of_neZero r) γ

/-- A simple weight module (one whose endomorphisms are the scalars) whose degree is not the
class of an integer is isomorphic to a module `V_γ` with `γ` not an integer. -/
theorem exists_iso_typicalModule_of_isSimple {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {V : WeightModuleB r} (hV : hasDegree r g V) (hs : ModifiedTrace.IsSimple ℂ V) :
    ∃ γ : ℂ, (∀ a : ℤ, γ ≠ a) ∧ Nonempty (V ≅ typicalModule r γ) := by
  obtain ⟨n, γ, ι, π, h1, -, h3, h4⟩ :=
    exists_typicalModule_decomposition V (ne_intCast_of_hasDegree hg hV)
  have hsc : ∀ i, ∃ a : ℂ, a • 𝟙 V = π i ≫ ι i := fun i => hs.2 _
  choose a ha using hsc
  have hidem : ∀ i, a i = 0 ∨ a i = 1 := by
    intro i
    have h5 : (π i ≫ ι i) ≫ (π i ≫ ι i) = π i ≫ ι i := by
      rw [Category.assoc, ← Category.assoc (ι i), h1, Category.id_comp]
    rw [← ha i, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h5
    have h6 : a i * a i = a i := hs.1 h5
    rcases mul_eq_zero.mp (by linear_combination h6 : a i * (a i - 1) = 0) with h7 | h7
    · exact Or.inl h7
    · exact Or.inr (by linear_combination h7)
  by_cases hall : ∀ i, a i = 0
  · exfalso
    have h5 : (1 : ℂ) • 𝟙 V = (0 : ℂ) • 𝟙 V := by
      rw [one_smul, zero_smul, ← h3]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← ha i, hall i, zero_smul]
    exact one_ne_zero (hs.1 h5)
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hi1 : a i = 1 := (hidem i).resolve_left hi
    refine ⟨γ i, (h4 i).1, ⟨⟨π i, ι i, ?_, h1 i⟩⟩⟩
    rw [← ha i, hi1, one_smul]

/-- Two simple weight modules of the same degree, not the class of an integer, that are not
isomorphic have no non-zero morphism between them. -/
theorem eq_zero_of_isSimple_of_isEmpty_iso {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {V W : WeightModuleB r} (hV : hasDegree r g V) (hW : hasDegree r g W)
    (hsV : ModifiedTrace.IsSimple ℂ V) (hsW : ModifiedTrace.IsSimple ℂ W)
    (hVW : IsEmpty (V ≅ W)) (f : V ⟶ W) : f = 0 := by
  have hr : 0 < r := Nat.pos_of_neZero r
  obtain ⟨γ, -, ⟨e1⟩⟩ := exists_iso_typicalModule_of_isSimple hg hV hsV
  obtain ⟨γ', hγ', ⟨e2⟩⟩ := exists_iso_typicalModule_of_isSimple hg hW hsW
  by_contra hf
  have hf' : e1.inv ≫ f ≫ e2.hom ≠ 0 := by
    intro h0
    apply hf
    have h1 : f = e1.hom ≫ (e1.inv ≫ f ≫ e2.hom) ≫ e2.inv := by simp
    rw [h1, h0, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : typicalModule r γ ⟶ typicalModule r γ', φ = e1.inv ≫ f ≫ e2.hom :=
    ⟨_, rfl⟩
  rw [← hφ] at hf'
  have hx0 : φ.hom.1 (Pi.single ⟨0, hr⟩ 1) ≠ 0 := by
    intro h0
    apply hf'
    refine typicalModule_hom_ext hr γ ?_
    rw [h0]
    rfl
  have hEx : (typicalModule r γ').obj.ρ E (φ.hom.1 (Pi.single ⟨0, hr⟩ 1)) = 0 := by
    have h1 := congrArg (fun ψ => ψ (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) (φ.hom.2 E)
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, highestWeightRep_E_single_zero _ hr, map_zero]
  have hHx : (typicalModule r γ').obj.ρ H (φ.hom.1 (Pi.single ⟨0, hr⟩ 1)) =
      (γ + r - 1) • φ.hom.1 (Pi.single ⟨0, hr⟩ 1) := by
    have h1 := congrArg (fun ψ => ψ (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) (φ.hom.2 H)
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, highestWeightRep_H_single, map_smul]
    simp
  have hx := highestWeightRep_eq_smul_single_of_E_apply _
    (fun j hj hjr => hwCoeff_typical_ne_zero (Or.inl hγ') hj hjr) hr hEx
  have hHx' : (typicalModule r γ').obj.ρ H (φ.hom.1 (Pi.single ⟨0, hr⟩ 1)) =
      (γ' + r - 1) • φ.hom.1 (Pi.single ⟨0, hr⟩ 1) := by
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [map_smul, highestWeightRep_H_single, smul_comm]
    simp
  have hγγ : γ = γ' := by
    have h2 : ((γ + r - 1) - (γ' + r - 1)) • φ.hom.1 (Pi.single ⟨0, hr⟩ 1) = 0 := by
      rw [sub_smul, ← hHx, ← hHx', sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 hx0
  subst hγγ
  exact hVW.false (e1 ≪≫ e2.symm)

/-- **Generic semisimplicity.**  In a degree that is not the class of an integer, every weight
module is a direct sum of finitely many simple weight modules of the same degree, and two simple
weight modules that are not isomorphic have no non-zero morphism between them. -/
theorem generic_semisimple {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    (∀ V : WeightModuleB r, hasDegree r g V → ∃ (n : ℕ) (W : Fin n → WeightModuleB r)
      (b : Bicone W), b.pt = V ∧ Nonempty b.IsBilimit ∧
        ∀ i, hasDegree r g (W i) ∧ ModifiedTrace.IsSimple ℂ (W i)) ∧
      ∀ V W : WeightModuleB r, hasDegree r g V → hasDegree r g W → ModifiedTrace.IsSimple ℂ V →
        ModifiedTrace.IsSimple ℂ W → IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0 := by
  refine ⟨fun V hV => ?_, fun V W hV hW hsV hsW hVW f =>
    eq_zero_of_isSimple_of_isEmpty_iso hg hV hW hsV hsW hVW f⟩
  obtain ⟨n, γ, b, hb, hbl, h4⟩ :=
    exists_bicone_typicalModule V (ne_intCast_of_hasDegree hg hV)
  refine ⟨n, fun i => typicalModule r (γ i), b, hb, hbl, fun i => ⟨?_, isSimple_typicalModule _⟩⟩
  obtain ⟨x, hx, hH⟩ := (h4 i).2
  exact hasDegree_typicalModule_of_apply hV hx hH

end WeightModuleB

end UnrolledSl2

end QuantumGroup
