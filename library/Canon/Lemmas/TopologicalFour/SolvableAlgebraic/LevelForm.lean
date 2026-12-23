/-
The form of a surface with a half solution is metabolic.
-/
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.LevelClasses
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The level argument

The vectors orthogonal to the values of the classes of an interval of levels which extend over
`X` form a subspace of at least half the dimension, which shrinks with the interval.  In an
interval where its dimension is least it is the same for two disjoint subintervals, and for `x`
in the one of the lower and `y` in the one of the higher the product `x ⬝ V y` is, up to a
nonzero factor, the product of two compactly supported classes of `X` which avoid `G`, so zero.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_isotropic_of_levels`.
-/

open Set AlgebraicTopology Topology CategoryTheory Simplicial Opposite Module Matrix

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {β : C(ℝ × M, X)} {g : X → ℝ}
  {G : Set X} {level : M → ℝ} {r : ℕ} {γ : Fin r → C(Ioo (-1 : ℝ) 1 × unitInterval, M)}
  {V : Matrix (Fin r) (Fin r) ℚ}

/-- The vectors orthogonal to the values of the classes of an interval which extend over `X`. -/
def orthogonalValues (β : C(ℝ × M, X)) (g : X → ℝ)
    (γ : Fin r → C(Ioo (-1 : ℝ) 1 × unitInterval, M)) (a b : ℝ) :
    Submodule ℚ (Fin r → ℚ) :=
  (extendedValues β g γ a b).dualAnnihilator.comap (dotProductEquiv ℚ (Fin r)).toLinearMap

/-- Membership in the orthogonal subspace. -/
theorem mem_orthogonalValues {a b : ℝ} {x : Fin r → ℚ} :
    x ∈ orthogonalValues β g γ a b ↔ ∀ w ∈ extendedValues β g γ a b, x ⬝ᵥ w = 0 :=
  Submodule.mem_dualAnnihilator _

/-- The orthogonal subspace shrinks with the interval. -/
theorem orthogonalValues_mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    orthogonalValues β g γ a' b' ≤ orthogonalValues β g γ a b := fun x hx => by
  rw [mem_orthogonalValues] at hx ⊢
  rintro w ⟨α, hα, hw⟩
  exact hx w ⟨α, cocyclesOn_anti (band_mono ha hb) 1 hα,
    fun t ht => hw t (Ioo_subset_Ioo ha hb ht)⟩

section Classes

variable [T2Space M] {O : singularChain M 3 → M → Prop}

/-- A combination of the dual classes of the curves, with its primitive. -/
theorem exists_dual_combination (hO : IsOrientation O) (hS : SurfaceLevels O level γ V) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Fin r → ℚ) :
    ∃ φ ∈ compactSupportCocycles (band level a b) 2,
      (∀ α ∈ cocyclesOn (band level a b) 1, ∀ t : Ioo (-1 : ℝ) 1, (t : ℝ) ∈ Ioo a b →
        Oriented.cupPairing O (band level a b) α φ = x ⬝ᵥ curveValues γ t α) ∧
      ∃ η : singularCochain M ℚ 1, singularCoboundary ℚ M ℚ 1 η = φ ∧
        ∀ t : Ioo (-1 : ℝ) 1, b ≤ (t : ℝ) → curveValues γ t η = vecMul x V := by
  choose φ hφ hdual η hη hV using fun k => hS.exists_dual k a b ha hab hb
  have hsum : ∑ k, x k • φ k ∈ compactSupportCocycles (band level a b) 2 :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hφ k)
  refine ⟨∑ k, x k • φ k, hsum, fun α hα t ht => ?_, ∑ k, x k • η k, ?_, fun t ht => ?_⟩
  · obtain ⟨F, hF⟩ := Oriented.exists_linearMap_eq_cupPairing hO (hS.isOpen_band a b ha hb)
      (show 1 + 2 = 3 from rfl) hα
    rw [← hF _ hsum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hF _ (hφ k), hdual k α hα t ht]
    rfl
  · simp only [map_sum, map_smul, hη]
  · rw [map_sum]
    funext l
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    exact congrArg (x k * ·) (hV k l t ht)

end Classes

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M] [T2Space X]
  {O : singularChain M 3 → M → Prop} {O' : singularChain X 4 → X → Prop}

/-- The subspace of an interval has at least half the dimension. -/
theorem le_two_mul_finrank_orthogonalValues (hO : IsOrientation O) (hO' : IsOrientation O')
    (hS : SurfaceLevels O level γ V) (hE : EndLevels β level g G) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : r ≤ 2 * finrank ℚ (orthogonalValues β g γ a b) := by
  have h1 := two_mul_finrank_extendedValues_le hO hO' hS hE ha hab hb
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (extendedValues β g γ a b)
  have h3 : finrank ℚ (orthogonalValues β g γ a b) =
      finrank ℚ (extendedValues β g γ a b).dualAnnihilator := by
    rw [orthogonalValues, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  rw [Module.finrank_fin_fun] at h2
  omega

/-- **The form vanishes on the subspaces of two intervals, the first below the second.** -/
theorem dotProduct_mulVec_eq_zero (hO : IsOrientation O) (hO' : IsOrientation O')
    (hS : SurfaceLevels O level γ V) (hE : EndLevels β level g G) (hG : OrthogonalOn O' G)
    {a b c d : ℝ} (ha : -1 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hd : d ≤ 1)
    {x y : Fin r → ℚ} (hx : x ∈ orthogonalValues β g γ a b)
    (hy : y ∈ orthogonalValues β g γ c d) : x ⬝ᵥ V *ᵥ y = 0 := by
  have hb : b ≤ 1 := hbc.trans (hcd.le.trans hd)
  have hc : -1 ≤ c := ha.trans (hab.le.trans hbc)
  have hβ := hE.isOpenEmbedding
  -- the dual classes and their extensions
  have horth : ∀ {a b : ℝ}, -1 ≤ a → a < b → b ≤ 1 → ∀ {x : Fin r → ℚ},
      x ∈ orthogonalValues β g γ a b → ∀ {φ : singularCochain M ℚ 2},
      (∀ α ∈ cocyclesOn (band level a b) 1, ∀ t : Ioo (-1 : ℝ) 1, (t : ℝ) ∈ Ioo a b →
        Oriented.cupPairing O (band level a b) α φ = x ⬝ᵥ curveValues γ t α) →
      ∀ α ∈ cocyclesOn (band g a b) 1, Oriented.cupPairing O (band level a b)
        (singularCochainMap ℚ ℚ 1 (End.slice β (-1)) α) φ = 0 := by
    intro a b ha hab hb x hx φ hdual α hα
    obtain ⟨s, hs₁, hs₂⟩ := exists_between hab
    rw [hdual _ (hE.slice_mem_cocyclesOn hα _) ⟨s, ha.trans_lt hs₁, hs₂.trans_le hb⟩ ⟨hs₁, hs₂⟩]
    exact mem_orthogonalValues.1 hx _ ⟨α, hα, fun t ht =>
      curveValues_eq hS.level_curve hS.curve_closed (hE.slice_mem_cocyclesOn hα _) ht ⟨hs₁, hs₂⟩⟩
  obtain ⟨φx, hφx, hdx, ηx, hηx, hVx⟩ := exists_dual_combination hO hS ha hab hb x
  obtain ⟨φy, hφy, hdy, ηy, hηy, -⟩ := exists_dual_combination hO hS hc hcd hd y
  obtain ⟨⟨Kx, hKx, hKxU, hφxK⟩, hφxd⟩ := hφx
  obtain ⟨⟨Ky, hKy, hKyU, hφyK⟩, hφyd⟩ := hφy
  obtain ⟨Bx, Cx, Tx, hTx, hBx, hCx, hCxU, hKCx, hBxC, hBxT⟩ := exists_extension hO hO' hE ha hb
    (hS.isOpen_band a b ha hb) hφxd hKx hKxU hφxK (horth ha hab hb hx hdx)
  obtain ⟨By, Cy, Ty, hTy, hBy, hCy, hCyU, hKCy, hByC, hByT⟩ := exists_extension hO hO' hE hc hd
    (hS.isOpen_band c d hc hd) hφyd hKy hKyU hφyK (horth hc hcd hd hy hdy)
  set ζx := endSpread β ηx with hζx
  set ζy := endSpread β ηy with hζy
  set T := min Tx Ty
  set far : Set X := β '' (Iio T ×ˢ univ) with hfar
  have hfarband : far ⊆ End.band β :=
    image_mono (prod_mono (Iio_subset_Iio ((min_le_left _ _).trans hTx)) subset_rfl)
  -- the two classes of `X`
  have key : ∀ {B : singularCochain X ℚ 2} {C : Set X} {T' : ℝ} {φ : singularCochain M ℚ 2}
      {η : singularCochain M ℚ 1} {a b : ℝ}, -1 ≤ a → b ≤ 1 → T ≤ T' → T' ≤ 0 →
      singularCoboundary ℚ X ℚ 2 B = 0 → C ⊆ band g a b → IsVanishingOn B Cᶜ →
      IsVanishingOn (B - endSpread β φ) (β '' (Iio T' ×ˢ univ)) →
      singularCoboundary ℚ M ℚ 1 η = φ →
      B - singularCoboundary ℚ X ℚ 1 (endSpread β η) ∈ compactSupportCocycles univ 2 ∧
        IsVanishingOn (B - singularCoboundary ℚ X ℚ 1 (endSpread β η)) far ∧
        IsVanishingOn (B - singularCoboundary ℚ X ℚ 1 (endSpread β η)) G := by
    intro B C T' φ η a b ha hb hT hT' hB hC hBC hBT hη
    have hv : IsVanishingOn (B - singularCoboundary ℚ X ℚ 1 (endSpread β η)) far := by
      have h := (hBT.mono (image_mono (prod_mono (Iio_subset_Iio hT) subset_rfl))).sub
        ((isVanishingOn_singularCoboundary_endSpread hβ η).mono hfarband)
      rwa [hη, sub_sub_sub_cancel_right] at h
    refine ⟨⟨⟨farᶜ, hE.isCompact_core T, subset_univ _, by rwa [compl_compl]⟩, ?_⟩, hv, ?_⟩
    · show singularCoboundary ℚ X ℚ 2 _ = 0
      rw [map_sub, hB, singularCoboundary_singularCoboundary, sub_zero]
    · refine (hBC.mono fun p hp hpC => ?_).sub ?_
      · obtain ⟨h₁, h₂⟩ := hC hpC
        exact hE.level_avoid p hp ⟨ha.trans_lt h₁, h₂.trans_le hb⟩
      · refine ((isVanishingOn_endSpread hβ (S := univ) ?_).mono
          fun p hp hpb => ?_).singularCoboundary ℚ
        · rw [compl_univ]
          exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
        · exact disjoint_left.1 hE.disjoint_end hp (image_subset_range _ _ hpb)
  obtain ⟨hZx, hZxf, hZxG⟩ := key ha hb (min_le_left _ _) hTx hBx hCxU hBxC hBxT hηx
  obtain ⟨hZy, hZyf, hZyG⟩ := key hc hd (min_le_right _ _) hTy hBy hCyU hByC hByT hηy
  have hdisj : ∀ p, p ∈ Cxᶜ ∨ p ∈ Cyᶜ := fun p => by
    by_contra h
    simp only [mem_compl_iff, not_or, not_not] at h
    exact lt_irrefl (g p) ((hCxU h.1).2.trans_le hbc |>.trans (hCyU h.2).1)
  obtain ⟨u, hu, v, hv, huv⟩ := exists_isOrientedFundamentalChain_add hO'
    (hE.isCompact_core T) hCx.isOpen_compl hCy.isOpen_compl fun p _ => hdisj p
  have h0 := hG _ hZx _ hZy hZxG hZyG
  rw [Oriented.cupPairing_eq hO' isOpen_univ (show 2 + 2 = 4 from rfl)
    (by rw [cocyclesOn_univ]; exact hZx.2) hZy.2 (hE.isCompact_core T) (subset_univ _)
    (by rw [compl_compl]; exact hZyf)
    ((mem_singularChainsIn_iff (u + v)).2 fun _ _ _ => mem_univ _) huv] at h0
  have hbd : singularChainBoundary X 4 (u + v) ∈ singularChainsIn X far 3 := by
    have h := huv.1
    rwa [compl_compl] at h
  -- reduce to the boundary
  have hBB : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 Bx By)
      (u + v) = 0 := by
    rw [map_add, (hBxC.cochainCupAux_left _ 2 4 By).linearCombination_eq_zero hu,
      (hByC.cochainCupAux_right _ 2 4 Bx).linearCombination_eq_zero hv, add_zero]
  have L1 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (show 4 = 2 + 1 + 1 from rfl) Bx ζy (u + v)
  rw [hBx, map_zero, LinearMap.zero_apply, linearCombination_zero_cochain, zero_add,
    neg_one_sq, one_smul] at L1
  have L2 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (show 4 = 1 + 2 + 1 from rfl) ζx By (u + v)
  rw [hBy, map_zero, linearCombination_zero_cochain, smul_zero, add_zero] at L2
  have L3 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (show 4 = 1 + 2 + 1 from rfl) ζx (singularCoboundary ℚ X ℚ 1 ζy) (u + v)
  rw [singularCoboundary_singularCoboundary, map_zero, linearCombination_zero_cochain, smul_zero,
    add_zero] at L3
  have L4 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (show 3 = 1 + 1 + 1 from rfl) ζx ζy (singularChainBoundary X 4 (u + v))
  rw [singularChainBoundary_singularChainBoundary, map_zero, pow_one, neg_smul, one_smul] at L4
  have E1 := (hZxf.cochainCupAux_left (LinearMap.mul ℚ ℚ) 1 3 ζy).linearCombination_eq_zero hbd
  rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero] at E1
  have E2 := (hZyf.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 ζx).linearCombination_eq_zero hbd
  rw [map_sub, linearCombination_sub_cochain, sub_eq_zero] at E2
  simp only [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain] at h0
  rw [hBB, ← L1, ← L2, ← L3, E1, E2] at h0
  have hzero : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ζx
      (singularCoboundary ℚ X ℚ 1 ζy)) (singularChainBoundary X 4 (u + v)) = 0 := by
    linarith
  -- pass to `M`
  have hK : ∀ {K : Set M} {φ : singularCochain M ℚ 2} {η : singularCochain M ℚ 1} {C : Set X},
      IsVanishingOn φ Kᶜ → singularCoboundary ℚ M ℚ 1 η = φ → β '' (Iic 0 ×ˢ K) ⊆ C →
      IsVanishingOn (singularCoboundary ℚ X ℚ 1 (endSpread β η)) (End.band β ∩ Cᶜ) := by
    intro K φ η C hφK hη hKC
    have h := ((isVanishingOn_singularCoboundary_endSpread hβ η).mono inter_subset_left).add
      ((isVanishingOn_endSpread hβ hφK).mono (T := End.band β ∩ Cᶜ) fun p hp hp' =>
        hp.2 (hKC (image_mono (prod_mono Iio_subset_Iic_self subset_rfl) hp')))
    rwa [hη, sub_add_cancel] at h
  have hΘd : singularCoboundary ℚ X ℚ 3 (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ζx
      (singularCoboundary ℚ X ℚ 1 ζy)) = cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4
      (singularCoboundary ℚ X ℚ 1 ζx) (singularCoboundary ℚ X ℚ 1 ζy) := by
    refine (singularCoboundary_cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 ζx _).trans ?_
    rw [singularCoboundary_singularCoboundary, map_zero, smul_zero, add_zero]
  obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := exists_isOrientedFundamentalChain_add hO
    (isCompact_univ (X := M)) (hS.isOpen_band c d hc hd)
    (hCy.isOpen_compl.preimage (End.slice β (-1)).continuous) fun w _ => by
      by_cases hw : End.slice β (-1) w ∈ Cy
      · refine Or.inl ?_
        rw [← hE.preimage_band c d (-1)]
        exact hCyU hw
      · exact Or.inr hw
  have h := (linearCombination_boundary_eq_zero_iff hO hO' (by norm_num) hβ hE.isClosed_end
    (hE.isCompact_core 0) hCx.isOpen_compl hCy.isOpen_compl (fun p _ => hdisj p)
    (Θ := cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ζx (singularCoboundary ℚ X ℚ 1 ζy))
    (by rw [hΘd]; exact (hK hφxK hηx hKCx).cochainCupAux_left _ 2 4 _)
    (by rw [hΘd]; exact (hK hφyK hηy hKCy).cochainCupAux_right _ 2 4 _)
    (huv.mono (compl_subset_compl.2 hfarband))
    (singularChainBoundary_mem_singularChainsIn (n := 4) hu)
    (singularChainBoundary_mem_singularChainsIn (n := 4) hv) (map_add _ u v) (z₁ := z₁) (z₂ := z₂)
    (singularChainsIn_mono (fun w hw hwC => by
      have h₁ : g (β (-1, w)) < b := (hCxU hwC).2
      rw [hE.apply_end] at h₁
      linarith [show c < level w from hw.1]) _ hz₁)
    hz₂ hz).1 hzero
  rw [singularCochainMap_cochainCupAux, hζx, hζy, singularCochainMap_singularCoboundary,
    singularCochainMap_slice_endSpread hβ, singularCochainMap_slice_endSpread hβ, hηy] at h
  have hKyz : singularChainsIn M (End.slice β (-1) ⁻¹' Cyᶜ) 3 ≤ singularChainsIn M Kyᶜ 3 :=
    singularChainsIn_mono (fun w (hw : End.slice β (-1) w ∉ Cy) hwK => hw (hKCy
      ⟨(-1, w), ⟨(by norm_num : (-1 : ℝ) ≤ 0), hwK⟩, rfl⟩)) _
  have hηxc : ηx ∈ cocyclesOn (band level c d) 1 := by
    rw [mem_cocyclesOn, hηx]
    refine hφxK.mono fun w hw hwK => ?_
    linarith [show level w < b from (hKxU hwK).2, show c < level w from hw.1]
  rw [← cupPairing_eq_add hO (hS.isOpen_band c d hc hd) (show 1 + 2 = 3 from rfl) hηxc hφyd hKy
    hKyU hφyK (subset_univ Ky) hz₁ (hKyz hz₂) hz] at h
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hcd
  rw [hdy ηx hηxc ⟨s, hc.trans_lt hs₁, hs₂.trans_le hd⟩ ⟨hs₁, hs₂⟩,
    hVx _ (hbc.trans hs₁.le)] at h
  rw [dotProduct_mulVec, dotProduct_comm]
  exact h

/-- **The level argument.**  The form of a surface with a level function extending over a
manifold with orthogonality off the levels vanishes on a subspace of at least half the
dimension. -/
theorem exists_isotropic_of_levels (hO : IsOrientation O) (hO' : IsOrientation O')
    (hS : SurfaceLevels O level γ V) (hE : EndLevels β level g G) (hG : OrthogonalOn O' G) :
    ∃ P : Submodule ℚ (Fin r → ℚ), r ≤ 2 * finrank ℚ P ∧
      ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ V *ᵥ y = 0 := by
  classical
  have hex : ∃ n, ∃ a b : ℝ, -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      finrank ℚ (orthogonalValues β g γ a b) = n :=
    ⟨_, -1, 1, le_rfl, by norm_num, le_rfl, rfl⟩
  obtain ⟨a, b, ha, hab, hb, hn⟩ := Nat.find_spec hex
  have hmin : ∀ a' b', a ≤ a' → a' < b' → b' ≤ b →
      orthogonalValues β g γ a' b' = orthogonalValues β g γ a b := fun a' b' ha' hab' hb' =>
    Submodule.eq_of_le_of_finrank_le (orthogonalValues_mono ha' hb') (hn.le.trans
      (Nat.find_min' hex ⟨a', b', ha.trans ha', hab', hb'.trans hb, rfl⟩))
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hab
  refine ⟨orthogonalValues β g γ a b, le_two_mul_finrank_orthogonalValues hO hO' hS hE ha hab hb,
    fun x hx y hy => ?_⟩
  rw [← hmin a m le_rfl hm₁ hm₂.le] at hx
  rw [← hmin m b hm₁.le hm₂ le_rfl] at hy
  exact dotProduct_mulVec_eq_zero hO hO' hS hE hG ha hm₁ le_rfl hm₂ hb hx hy

end TopologicalFour.SolvableAlgebraic
