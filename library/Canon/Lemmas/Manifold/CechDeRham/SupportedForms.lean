/-
Closed two-forms for the classes with compact support in an open set.
-/
import Canon.Lemmas.Duality.Oriented.RelativeInertia
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Manifold.CechDeRham.Evaluation
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# Forms for classes with compact support

On a closed manifold the Whitney form of a cochain which vanishes off a compact part of an open set
vanishes off a compact part of it too, if the partition of unity is fine.  In a closed oriented
four-manifold the rational classes of degree two with compact support in an open set are then the
combinations of finitely many closed two-forms with compact support in it, orthogonal to each other
for the integral of the wedge product.

## Main results

* `CechDeRham.Retract.exists_forall_form_eq_zero`: the support of a Whitney form.
* `CechDeRham.exists_supportedForms`: the forms.
-/

open Set Metric Module AlgebraicTopology QuadraticMap QuadraticForm
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham.Retract

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] (R : Retract n M)

/-- **The form of a cochain with compact support has nearly the same support** for fine partitions
of unity. -/
theorem exists_forall_form_eq_zero {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (δ : ℝ) (C : Set M), 0 < δ ∧ IsCompact C ∧ C ⊆ U ∧
      ∀ {A : Type} [Fintype A] {ρ : A → M → ℝ} {p : A → M},
        (∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ) →
          ∀ {k : ℕ} {φ : singularCochain M ℝ k}, IsVanishingOn φ Kᶜ → ∀ x ∉ C,
            R.form ρ p φ x = 0 := by
  have hemb := R.smooth_emb.continuous
  have hdisj : Disjoint (R.emb '' K) (R.emb '' Uᶜ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    exact hy (R.injective h ▸ hKU hx)
  obtain ⟨η, hη, hηd⟩ := hdisj.exists_cthickenings (hK.image hemb)
    (hU.isClosed_compl.isCompact.image hemb).isClosed
  obtain ⟨ε, hε, hεR, hεs⟩ := R.exists_forall_dist_straight (half_pos hη)
  refine ⟨min (ε / 2) (η / 2), R.emb ⁻¹' cthickening η (R.emb '' K), by positivity,
    (isClosed_cthickening.preimage hemb).isCompact, fun x hx => ?_,
    fun {A} _ {ρ p} hp {k φ} hφ x hx => ?_⟩
  · by_contra hxU
    exact Set.disjoint_left.1 hηd hx (self_subset_cthickening _ ⟨x, hxU, rfl⟩)
  · refine cochainForm_eq_zero fun a ha => hφ _ fun s hs => hx ?_
    have h1 : R.Near ε (p ∘ a) := (near_of_mem_tsupport R hp ha).mono (by
      linarith [min_le_left (ε / 2) (η / 2)])
    have h2 := hεs k _ h1 s 0
    have h3 := hp (a 0) x (ha 0)
    refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨_, ⟨_, hs, rfl⟩, ?_⟩)
    have h4 := dist_triangle_right (R.emb x) (R.emb (SingularSimplex.toMap (R.straight (p ∘ a)) s))
      (R.emb (p (a 0)))
    have h5 : dist (R.emb (SingularSimplex.toMap (R.straight (p ∘ a)) s)) (R.emb (p (a 0))) <
      η / 2 := h2
    linarith [min_le_right (ε / 2) (η / 2)]

end CechDeRham.Retract

namespace CechDeRham

open Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] {o : Orientation (𝓡 4) X}

/-- **The classes with compact support in an open set by closed two-forms.** -/
theorem exists_supportedForms
    (hO : IsOrientation fun (z : singularChain X 4) x => IsLocalCycleAt o z x) {U : Set X}
    (hU : IsOpen U) :
    ∃ (N : ℕ) (d : Fin N → ℚ) (a : Fin N → (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)
      (C : Set X), IsCompact C ∧ C ⊆ U ∧
      (∀ i, IsSmoothForm (𝓡 4) (a i) ∧ Manifold.extDeriv (𝓡 4) (a i) = 0 ∧ ∀ x ∉ C, a i x = 0) ∧
      (∀ i j, integral (𝓡 4) o (wedgeForms (a i) (a j)) = if i = j then (d i : ℝ) else 0) ∧
      (∀ Ψ ∈ compactSupportCocycles U 2, ∃ q : Fin N → ℚ,
        ∀ z : SmoothSimplex (𝓡 4) X 2 →₀ ℤ, chainBoundary 1 z = 0 →
          (Finsupp.linearCombination ℤ Ψ (toSingularChain 2 z) : ℝ) =
            ∑ i, (q i : ℝ) * chainIntegral (𝓡 4) (a i) z) ∧
      sigPos ((Oriented.selfPairing hO (k := 1 + 1) rfl).toQuadraticMap.restrict
        (classesIn U (1 + 1))) = (Finset.univ.filter fun i => 0 < d i).card ∧
      sigNeg ((Oriented.selfPairing hO (k := 1 + 1) rfl).toQuadraticMap.restrict
        (classesIn U (1 + 1))) = (Finset.univ.filter fun i => d i < 0).card := by
  classical
  have hk : (1 + 1) + (1 + 1) = 4 := rfl
  have := Oriented.finiteDimensional_middle hO (by norm_num) hk
  set B := Oriented.selfPairing hO hk
  set q : QuadraticForm ℚ (classesIn U (1 + 1)) := B.toQuadraticMap.restrict (classesIn U (1 + 1))
  have hB : B.IsSymm := Oriented.selfPairing_isSymm hO hk even_two
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (QuadraticForm.associated_isSymm ℚ q)
  have hqo : ∀ i j, i ≠ j → polar q (v i) (v j) = 0 := fun i j hij => by
    have h1 : associated (R := ℚ) q (v i) (v j) = 0 := hv hij
    have h2 := congrArg (fun L => L (v i) (v j)) (two_nsmul_associated ℚ q)
    simp only [LinearMap.smul_apply, h1, smul_zero] at h2
    exact h2.symm
  have hBo : ∀ i j, i ≠ j → B (v i) (v j) = 0 := fun i j hij => by
    have h1 := hqo i j hij
    have h2 : polar q (v i) (v j) = B (v i) (v j) + B (v j) (v i) := by
      simp only [polar, q, QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
        Submodule.coe_add, map_add, LinearMap.add_apply]
      ring
    have h3 : B (v i) (v j) = B (v j) (v i) := hB.eq _ _
    linarith
  have hspan : ∀ x, ∃ c : _ → ℚ, x - ∑ i, c i • v i ∈ q.radical := fun x =>
    ⟨fun i => v.repr x i, by rw [v.sum_repr, sub_self]; exact Submodule.zero_mem _⟩
  -- the forms
  choose E hE hEv using fun i => exists_mk_eq_of_mem_classesIn (v i).2
  choose K hK hKU hKv using fun i => (hE i).1
  obtain ⟨R⟩ := Retract.nonempty (n := 4) (M := X)
  obtain ⟨δ, C, hδ, hC, hCU, hform⟩ := R.exists_forall_form_eq_zero (isCompact_iUnion hK) hU
    (iUnion_subset hKU)
  obtain ⟨A, _, p, ρ, hρ, hp⟩ := R.exists_isPartition (lt_min hδ (half_pos R.radius_pos))
  have hp1 : ∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ := fun a x hx =>
    (hp a x hx).trans_le (min_le_left _ _)
  have hδR : 2 * min δ (R.radius / 2) ≤ R.radius := by linarith [min_le_right δ (R.radius / 2)]
  have hEd : ∀ i, singularCoboundary ℝ X ℝ 2 (realCochain (E i)) = 0 := fun i => by
    rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ,
      LinearMap.mem_ker.1 (hE i).2]
    funext τ
    simp
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace o finrank_euclideanSpace_fin
  refine ⟨_, fun i => q (v i), fun i => R.form ρ p (realCochain (E i)), C, hC, hCU, fun i =>
    ⟨R.isSmoothForm_form hρ _, R.extDeriv_form_eq_zero hρ hp hδR (hEd i), hform hp1 fun σ hσ => ?_⟩,
    fun i j => ?_, fun Ψ hΨ => ?_, sigPos_eq_card_of_span _ hqo hspan,
    sigNeg_eq_card_of_span _ hqo hspan⟩
  · have h := hKv i σ fun t ht => hσ t (mem_iUnion.2 ⟨i, ht⟩)
    simp [realCochain, h]
  · have hv' : IsVanishingOn (E j) (univ : Set X)ᶜ := by
      rw [compl_univ]
      exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
    have h := Oriented.selfPairing_mk_eq hO hk (hE i).2 (hE j).2 isCompact_univ hv' (z := z)
      ⟨by rw [hz.boundary_eq_zero]; exact Submodule.zero_mem _, fun x _ =>
        hz.2.2 x BoundarylessManifold.isInteriorPoint⟩
    rw [R.integral_wedgeForms_form o hρ hp hδR (hEd i) (hEd j) hz, cochainCup_realCochain,
      realCochain, linearCombination_comp_addMonoidHom, cochainCup_eq_cochainCupAux]
    refine (congrArg (Rat.castHom ℝ) (h.symm.trans
      (show B _ _ = if i = j then q (v i) else 0 from ?_))).trans (by split_ifs <;> simp)
    rw [← hEv i, ← hEv j]
    split_ifs with hij
    · rw [hij]
      rfl
    · exact hBo i j hij
  · have h1 := v.sum_repr ⟨_, mk_mem_classesIn hΨ⟩
    set c := v.repr ⟨_, mk_mem_classesIn hΨ⟩
    refine ⟨c, fun z hz => ?_⟩
    have h2 : Ψ - ∑ i, c i • E i ∈ singularCoboundariesB ℚ X ℚ 2 := by
      have h3 := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at h3
      have h4 : Submodule.mkQ ((singularCoboundariesB ℚ X ℚ 2).submoduleOf
          (singularCocyclesB ℚ X ℚ 2)) (⟨Ψ, hΨ.2⟩ - ∑ i, c i • ⟨E i, (hE i).2⟩) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        refine h3.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_smul, SetLike.val_smul, hEv i]
        rfl
      have h5 := (Submodule.Quotient.mk_eq_zero _).1 h4
      rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
        Submodule.coe_sum] at h5
      exact h5
    have hz' : singularChainBoundary X 2 (toSingularChain 2 z) = 0 := by
      rw [singularChainBoundary_toSingularChain, hz, map_zero]
    have h3 : Finsupp.linearCombination ℤ (Ψ - ∑ i, c i • E i) (toSingularChain 2 z) = 0 := by
      rw [← coboundariesOn_univ] at h2
      exact linearCombination_eq_zero_of_mem_coboundariesOn h2
        ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) hz'
    rw [← cochainEval_apply (R := ℚ), map_sub, map_sum, sub_eq_zero] at h3
    simp only [map_smul, cochainEval_apply, smul_eq_mul] at h3
    rw [h3, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [R.chainIntegral_form hρ hp hδR (hEd i) hz, realCochain, linearCombination_comp_addMonoidHom,
      Rat.cast_mul]
    rfl

end CechDeRham
