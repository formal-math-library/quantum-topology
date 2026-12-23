/-
Cocycles with compact support on the infinite cyclic covering, dual to the cycles of a level.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.CutReading
import Canon.Lemmas.MixedLemmas.HalfSolvable.LevelFilling
import Canon.Lemmas.MixedLemmas.HalfSolvable.RationalVectors

/-!
# Dual cocycles with compact support on the infinite cyclic covering

Let `V` be a closed oriented 3-manifold with a map `p` to the circle, with cycles `γ s i` on its
levels near `1` and cocycles of the bands dual to them, as in
`AlgebraicTopology.End.exists_isotropic_of_pages`.  On the covering space `LineCover p` every
combination `y` of the cycles at the height zero has a dual cocycle with compact support, in one
sheet over a band.  If `S x' = Sᵀ x`, the combination `x` of these cycles and the translate of the
combination `x'` by one turn cobound rationally, and the chain between them meets the dual cocycle
of `y` once, in `x · (S - Sᵀ) y`.

## Main results

* `MixedLemmas.HalfSolvable.LineCover.exists_turn_chain`: the chain.
* `MixedLemmas.HalfSolvable.LineCover.exists_dual_cocycles`: the dual cocycles and their values.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Matrix Opposite Set Simplicial Topology

noncomputable section

namespace MixedLemmas.HalfSolvable.LineCover

attribute [local instance] addAction

variable {V : Type} [TopologicalSpace V] [T2Space V] {p : C(V, Circle)} {a b : ℝ}

/-- A cocycle of `V` with compact support in a band is carried by one sheet of the covering. -/
theorem exists_sheet_cocycle {c : ℝ} (ha : c < a) (hb : b < c + 2 * Real.pi)
    {u : singularCochain V ℚ 2} (hu : u ∈ compactSupportCocycles (levelBand p a b) 2) :
    ∃ (K : Set (LineCover p)) (ω : singularCochain (LineCover p) ℚ 2), IsCompact K ∧
      K ⊆ slab p a b ∧ singularCoboundary ℚ (LineCover p) ℚ 2 ω = 0 ∧ IsVanishingOn ω Kᶜ ∧
      IsVanishingOn u (proj (isAddQuotientCoveringMap p) '' K)ᶜ ∧
      ∀ τ : (TopCat.toSSet.obj (TopCat.of (LineCover p))) _⦋2⦌,
        (∀ t, SingularSimplex.toMap τ t ∈ slab p c (c + 2 * Real.pi)) →
          ω τ = u (singularSimplexMap 2 (proj (isAddQuotientCoveringMap p)) τ) := by
  obtain ⟨⟨L, hL, hLS, huL⟩, hud⟩ := hu
  have hu0 : singularCoboundary ℚ V ℚ 2 u = 0 := hud
  set K : Set (LineCover p) := (fun z : LineCover p => z.1.1) ⁻¹' L ∩ height p ⁻¹' Icc a b
  have hK : IsCompact K := isCompact_inter hL a b
  have hcc : c + 2 * Real.pi - c ≤ 2 * Real.pi := by linarith
  have hKS : K ⊆ slab p a b := fun v hv => mem_slab_of_proj_mem hcc ha.le hb.le
    ⟨ha.trans_le hv.2.1, hv.2.2.trans_lt hb⟩ (hLS hv.1)
  have hKW : K ⊆ slab p c (c + 2 * Real.pi) := hKS.trans (slab_mono ha.le hb.le)
  obtain ⟨ω, hω, hωK, hωS⟩ := exists_cocycle_extension isOpen_slab hK.isClosed hKW
    (φ := singularCochainMap ℚ ℚ 2 (proj (isAddQuotientCoveringMap p)) u) (by
      rw [mem_cocyclesOn, ← singularCochainMap_singularCoboundary, hu0, map_zero]
      exact isVanishingOn_zero _ _) (fun τ hτ => huL _ fun t ht => (hτ t).2 (by
        have h1 := mem_slab_of_proj_mem hcc ha.le hb.le (hτ t).1 (hLS ht)
        exact ⟨ht, h1.1.le, h1.2.le⟩))
  refine ⟨K, ω, hK, hKS, hω, hωK, fun σ hσ => huL σ fun t ht => hσ t ?_, fun τ hτ => ?_⟩
  · obtain ⟨v, hv, hvt⟩ := image_slab.symm.subset (hLS ht)
    exact ⟨v, ⟨by rwa [mem_preimage, show v.1.1 = _ from hvt], hv.1.le, hv.2.le⟩, hvt⟩
  · exact sub_eq_zero.1 (hωS τ hτ)

variable [CompactSpace V] {O : singularChain V 3 → V → Prop} {δ : ℝ} {r : ℕ}
  {γ : ℝ → Fin r → singularChain V 1} {S : Matrix (Fin r) (Fin r) ℚ} {k : ℚ}

/-- If `S x' = Sᵀ x`, the combination `x` of the cycles at the height zero and the combination
`x'` of their translates one turn higher cobound rationally between them: a chain which begins on
the level `x`, passes once around the circle to a level below zero, and a cylinder up to zero. -/
theorem exists_turn_chain (hπ : δ < Real.pi) (hO : IsOrientation O)
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : End.IsLevelCylinder p δ γ)
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hu : End.IsLevelDual γ O p δ S k) (hk : k ≠ 0) {g : Fin r → singularChain (LineCover p) 1}
    (hg : ∀ i, g i ∈ singularChainsIn (LineCover p) (height p ⁻¹' {0}) 1)
    (hgγ : ∀ i, singularChainPush 1 (proj (isAddQuotientCoveringMap p)) (g i) = γ 0 i)
    {x x' : Fin r → ℤ}
    (hx : S *ᵥ (fun i => (x' i : ℚ)) = Sᵀ *ᵥ fun i => (x i : ℚ))
    {s c : ℝ} (hs : -δ < s) (hsc : s < c) (hc : c < 0) (ha : 0 < a) (ha' : a < δ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ A ∈ singularChainsIn (LineCover p) (slab p c (c + 2 * Real.pi)) 2,
      ∃ Z ∈ singularChainsIn (LineCover p) (slab p (-δ + 2 * Real.pi) (a + 2 * Real.pi)) 2,
      singularChainBoundary (LineCover p) 2 (A + Z) = m • (∑ i, x' i •
        singularChainPush 1 (deck (isAddQuotientCoveringMap p) 1) (g i) - ∑ i, x i • g i) ∧
      singularChainBoundary V 2 (singularChainPush 2 (proj (isAddQuotientCoveringMap p)) A) =
        m • (∑ i, x' i • γ s i - ∑ i, x i • γ 0 i) := by
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hδs : s ∈ Ioo (-δ) δ := ⟨hs, by linarith⟩
  obtain ⟨m, hm, A₀, hA₀, hA₀d⟩ := exists_zsmul_eq_boundary_of_mulVec_eq hπ hO hγ hspan hu hk hx
    (s' := s) (c := c) (s := 0) ⟨hs, hsc⟩ ⟨hc, hδ0.2⟩
  have hcc : c + 2 * Real.pi - c ≤ 2 * Real.pi := by linarith
  obtain ⟨A, hA, rfl⟩ := exists_lift hcc (singularChainsIn_mono (compl_level_subset p c) 2 hA₀)
  choose h hh hhγ using fun i => exists_level_lift (hγ s hδs i).1
  choose Z hZ hZd using fun i => exists_boundary_eq_sub hπ hcyl le_rfl ha'.le
    (⟨hs, by linarith⟩ : s ∈ Ioo (-δ) a) ⟨hδ0.1, ha⟩ (hh i) (hhγ i) (hg i) (hgγ i)
  set t := deck (isAddQuotientCoveringMap p) 1 with ht
  have hpt : (proj (isAddQuotientCoveringMap p)).comp t = proj (isAddQuotientCoveringMap p) :=
    ContinuousMap.ext fun v => (isAddQuotientCoveringMap p).map_vadd 1
  have hslab : ∀ i, singularChainPush 1 t (h i) ∈
      singularChainsIn (LineCover p) (slab p c (c + 2 * Real.pi)) 1 := fun i =>
    singularChainPush_mem_singularChainsIn 1 t (fun v (hv : height p v = s) => by
      have h1 : height p (t v) = height p v + (1 : ℤ) * (2 * Real.pi) := rfl
      rw [hv, Int.cast_one, one_mul] at h1
      exact mem_preimage.2 (h1 ▸ ⟨by linarith, by linarith⟩)) (hh i)
  have hslab' : ∀ i, g i ∈ singularChainsIn (LineCover p) (slab p c (c + 2 * Real.pi)) 1 :=
    fun i => singularChainsIn_mono (fun v (hv : height p v = 0) =>
      mem_preimage.2 (hv ▸ ⟨hc, by linarith⟩)) 1 (hg i)
  have hAd : singularChainBoundary (LineCover p) 2 A =
      m • (∑ i, x' i • singularChainPush 1 t (h i) - ∑ i, x i • g i) := by
    refine eq_of_singularChainPush_eq hcc (singularChainBoundary_mem_singularChainsIn hA)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hslab i))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hslab' i)))) ?_
    rw [← singularChainBoundary_singularChainPush, hA₀d]
    simp only [map_zsmul, map_sub, map_sum, ← singularChainPush_comp, hpt, hhγ, hgγ]
  refine ⟨m, hm, A, hA, m • ∑ i, x' i • singularChainPush 2 t (Z i),
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_), ?_, hA₀d⟩
  · have h1 := singularChainPush_deck_mem (hZ i) 1
    rwa [Int.cast_one, one_mul] at h1
  · simp only [map_add, map_zsmul, map_sum, hAd, singularChainBoundary_singularChainPush, hZd,
      map_sub, smul_sub, Finset.sum_sub_distrib]
    abel

/-- If `S x' = Sᵀ x`, a cocycle of the covering space has equal values on the combination `x` of the
cycles at the height zero and on the translate of the combination `x'` by one turn. -/
theorem dotProduct_eq_of_mulVec_eq (hδ : 0 < δ) (hπ : δ < Real.pi) (hO : IsOrientation O)
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : End.IsLevelCylinder p δ γ)
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hu : End.IsLevelDual γ O p δ S k) (hk : k ≠ 0) {g : Fin r → singularChain (LineCover p) 1}
    (hg : ∀ i, g i ∈ singularChainsIn (LineCover p) (height p ⁻¹' {0}) 1)
    (hgγ : ∀ i, singularChainPush 1 (proj (isAddQuotientCoveringMap p)) (g i) = γ 0 i)
    {x x' : Fin r → ℚ} (hx : S *ᵥ x' = Sᵀ *ᵥ x) {ψ : singularCochain (LineCover p) ℚ 1}
    (hψ : singularCoboundary ℚ (LineCover p) ℚ 1 ψ = 0) :
    x ⬝ᵥ (fun i => Finsupp.linearCombination ℤ ψ (g i)) =
      x' ⬝ᵥ fun i => Finsupp.linearCombination ℤ ψ
        (singularChainPush 1 (deck (isAddQuotientCoveringMap p) 1) (g i)) := by
  obtain ⟨N, u, u', hN, hu₀, hu'⟩ := exists_int_multiples x x'
  obtain ⟨m, hm, A, -, Z, -, hC, -⟩ := exists_turn_chain hπ hO hγ hcyl hspan hu hk hg hgγ
    (x := u) (x' := u') (by rw [hu₀, hu', mulVec_smul, mulVec_smul, hx])
    (s := -(3 * δ / 4)) (c := -(δ / 2)) (a := δ / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have h1 := linearCombination_singularCoboundary_eq (R := ℚ) 1 ψ (A + Z)
  rw [hψ, linearCombination_zero_cochain, hC] at h1
  simp only [map_zsmul, map_sub, map_sum, zsmul_eq_mul] at h1
  have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left (Int.cast_ne_zero.2 hm))
  have h3 : (fun i => (u' i : ℚ)) ⬝ᵥ (fun i => Finsupp.linearCombination ℤ ψ
      (singularChainPush 1 (deck (isAddQuotientCoveringMap p) 1) (g i))) =
        (fun i => (u i : ℚ)) ⬝ᵥ fun i => Finsupp.linearCombination ℤ ψ (g i) := h2
  rw [hu₀, hu', smul_dotProduct, smul_dotProduct] at h3
  exact (smul_right_injective ℚ (Int.cast_ne_zero.2 hN) h3).symm

/-- **The dual cocycles of the covering space.**  Every combination `y` of the cycles at the
height zero has a dual cocycle with compact support on the covering space.  If `S x' = Sᵀ x`, a
multiple of the difference of the translate of `x'` by one turn and of `x` bounds a chain on which
the dual cocycle of `y` has the value `x · (S - Sᵀ) y`, and zero on its translates. -/
theorem exists_dual_cocycles (hδ : 0 < δ) (hπ : δ < Real.pi) (hO : IsOrientation O)
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : End.IsLevelCylinder p δ γ)
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hu : End.IsLevelDual γ O p δ S k) (hk : k ≠ 0) {g : Fin r → singularChain (LineCover p) 1}
    (hg : ∀ i, g i ∈ singularChainsIn (LineCover p) (height p ⁻¹' {0}) 1)
    (hgγ : ∀ i, singularChainPush 1 (proj (isAddQuotientCoveringMap p)) (g i) = γ 0 i)
    {z : singularChain V 3} (hz : IsOrientedFundamentalChain O univ z) :
    ∃ ω : (Fin r → ℚ) → singularCochain (LineCover p) ℚ 2,
      (∀ y, ω y ∈ compactSupportCocycles (slab p 0 δ) 2) ∧
      (∀ y, ∀ ξ : singularCochain (LineCover p) ℚ 1,
        singularCoboundary ℚ (LineCover p) ℚ 1 ξ = 0 →
          Finsupp.linearCombination ℤ (transfer (isAddQuotientCoveringMap p)
            (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ (ω y))) z =
            k * ∑ j, y j * Finsupp.linearCombination ℤ ξ (g j)) ∧
      ∀ x x' : Fin r → ℤ, S *ᵥ (fun i => (x' i : ℚ)) = Sᵀ *ᵥ (fun i => (x i : ℚ)) →
        ∃ m : ℤ, m ≠ 0 ∧ ∃ C : singularChain (LineCover p) 2,
          singularChainBoundary (LineCover p) 2 C = m • (∑ i, x' i •
            singularChainPush 1 (deck (isAddQuotientCoveringMap p) 1) (g i) - ∑ i, x i • g i) ∧
          ∀ y, ∀ l : ℤ, Finsupp.linearCombination ℤ (ω y)
            (singularChainPush 2 (deck (isAddQuotientCoveringMap p) l) C) =
              if l = 0 then m * ((fun i => (x i : ℚ)) ⬝ᵥ (S - Sᵀ) *ᵥ y) else 0 := by
  set a := δ / 3 with ha
  set b := 2 * δ / 3 with hb
  have ha0 : 0 < a := by linarith
  have hab : a < b := by linarith
  have hbδ : b < δ := by linarith
  set c := -δ / 2 with hc
  have hca : c < a := by linarith
  have hbc : b < c + 2 * Real.pi := by linarith
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  obtain ⟨u, hucs, hupair, hu0, -, huL⟩ := hu a b (by linarith) hab hbδ.le
  have hy : ∀ y : Fin r → ℚ, ∑ j, y j • u j ∈ compactSupportCocycles (levelBand p a b) 2 :=
    fun y => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hucs j)
  choose K ω hK hKS hω hωK huK hωu using fun y => exists_sheet_cocycle hca hbc (hy y)
  refine ⟨ω, fun y => ⟨⟨K y, hK y, (hKS y).trans (slab_mono ha0.le hbδ.le), hωK y⟩, hω y⟩,
    fun y ξ hξ => ?_, fun x x' hx => ?_⟩
  · have hab' : b - a ≤ 2 * Real.pi := by linarith
    have hs : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hsδ : (a + b) / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have hbc := bandCochain_mem_cocyclesOn hab' hξ
    rw [← cupPairing_bandCochain hO hab' hξ (hω y) (hK y) (hKS y) (hωK y) (hy y).2 (huK y)
      (fun τ hτ => (hωu y τ fun t => slab_mono hca.le (by linarith) (hτ t)).symm) hz]
    obtain ⟨F, hF⟩ := Oriented.exists_linearMap_eq_cupPairing (q := 2) hO (isOpen_levelBand p a b)
      rfl hbc
    rw [← hF _ (hy y), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨A, hA, hAγ⟩ := exists_level_lift (hγ _ hsδ j).1
    rw [map_smul, hF _ (hucs j), hupair j _ hs _ hbc, smul_eq_mul, mul_left_comm, ← hAγ,
      linearCombination_bandCochain hab' ξ (singularChainsIn_mono
        (fun v (hv : height p v = _) => mem_preimage.2 (hv ▸ hs)) 1 hA),
      linearCombination_eq_of_level hπ hcyl hsδ hδ0 hA hAγ (hg j) (hgγ j) hξ]
  · obtain ⟨m, hm, A, hA, Z, hZ, hAZ, hAd⟩ := exists_turn_chain hπ hO hγ hcyl hspan hu hk hg hgγ hx
      (s := -(3 * δ / 4)) (c := c) (by linarith) (by linarith) (by linarith) ha0 (by linarith)
    refine ⟨m, hm, A + Z, hAZ, fun y l => ?_⟩
    have hZ0 : Finsupp.linearCombination ℤ (ω y)
        (singularChainPush 2 (deck (isAddQuotientCoveringMap p) l) Z) = 0 := by
      refine linearCombination_eq_zero_of_slab (hKS y) (hωK y) ?_ (singularChainPush_deck_mem hZ l)
      rcases lt_or_ge l 0 with hl | hl
      · have h1 : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hl
        exact Or.inl (by nlinarith [Real.pi_pos])
      · have h1 : (0 : ℝ) ≤ l := by exact_mod_cast hl
        exact Or.inr (by nlinarith [Real.pi_pos])
    rw [map_add, map_add, hZ0, add_zero]
    split_ifs with hl
    · have h0 : singularChainPush 2 (deck (isAddQuotientCoveringMap p) 0) A = A :=
        (congrArg (Finsupp.mapDomain · A) (funext fun σ =>
          SingularSimplex.ext_toMap fun t => zero_vadd ℤ _)).trans Finsupp.mapDomain_id
      have hωA : Finsupp.linearCombination ℤ (ω y) A = Finsupp.linearCombination ℤ
          (∑ j, y j • u j) (singularChainPush 2 (proj (isAddQuotientCoveringMap p)) A) := by
        rw [linearCombination_singularChainPush, Finsupp.linearCombination_apply,
          Finsupp.linearCombination_apply]
        exact Finset.sum_congr rfl fun τ hτ => congrArg (A τ • ·)
          (hωu y τ ((mem_singularChainsIn_iff A).1 hA τ hτ))
      rw [hl, h0, hωA]
      -- the cycles of both levels lie below the band
      choose D hD hDu using huL (-(3 * δ / 4)) ⟨by linarith, by linarith⟩
      choose D' hD' hD'u using huL 0 ⟨by linarith, ha0⟩
      have hval : ∀ j, Finsupp.linearCombination ℤ (u j)
          (singularChainPush 2 (proj (isAddQuotientCoveringMap p)) A) =
            m * ((S *ᵥ (fun i => (x' i : ℚ))) j - (S *ᵥ fun i => (x i : ℚ)) j) := fun j => by
        have h := hu0 j (singularChainPush 2 (proj (isAddQuotientCoveringMap p)) A -
          m • (∑ i, x' i • D i - ∑ i, x i • D' i)) (by
            simp only [map_sub, map_zsmul, map_sum, hAd, hD, hD', sub_self])
        simp only [map_sub, map_zsmul, map_sum, hDu, hD'u, sub_eq_zero] at h
        simp only [h, mulVec, dotProduct, zsmul_eq_mul, mul_comm]
      let ev : singularCochain V ℚ 2 →ₗ[ℚ] ℚ :=
        { toFun := fun φ => Finsupp.linearCombination ℤ φ
            (singularChainPush 2 (proj (isAddQuotientCoveringMap p)) A)
          map_add' := fun φ φ' => linearCombination_add_cochain φ φ' _
          map_smul' := fun q φ => linearCombination_smul_cochain q φ _ }
      show ev (∑ j, y j • u j) = _
      have hsum : (fun i => (x i : ℚ)) ⬝ᵥ (S - Sᵀ) *ᵥ y = ∑ j, y j *
          ((Sᵀ *ᵥ fun i => (x i : ℚ)) j - (S *ᵥ fun i => (x i : ℚ)) j) := by
        rw [dotProduct_mulVec, vecMul_sub, ← mulVec_transpose, vecMul_transpose]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [map_sum, hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, show ev (u j) = _ from hval j, hx, mul_left_comm]
    · refine linearCombination_eq_zero_of_slab (hKS y) (hωK y) ?_ (singularChainPush_deck_mem hA l)
      rcases lt_or_gt_of_ne hl with hl | hl
      · have h1 : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hl
        exact Or.inl (by nlinarith [Real.pi_pos])
      · have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
        exact Or.inr (by nlinarith [Real.pi_pos])

end MixedLemmas.HalfSolvable.LineCover
