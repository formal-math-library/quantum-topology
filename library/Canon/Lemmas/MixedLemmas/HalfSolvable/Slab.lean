/-
The part between two heights of the infinite cyclic covering given by a map to the circle.
-/
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.MixedLemmas.HalfSolvable.LineCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.Transfer

/-!
# Slabs of the infinite cyclic covering given by a map to the circle

The part of the covering space `LineCover p` between two heights `a` and `b` at most one turn apart
projects homeomorphically onto the band of the levels between `a` and `b`.  So chains over the band
lift to it, cochains of the covering space give cochains on the band, and the cup pairing on the
band is the value of a transfer on the fundamental class.

## Main definitions

* `MixedLemmas.HalfSolvable.LineCover.slab`: the part between two heights.
* `MixedLemmas.HalfSolvable.LineCover.bandCochain`: the cochain of a band.

## Main results

* `MixedLemmas.HalfSolvable.LineCover.isOpenEmbedding_proj_slab`: the projection of a slab.
* `MixedLemmas.HalfSolvable.LineCover.cupPairing_bandCochain`: the cup pairing on a band.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial Topology

noncomputable section

namespace MixedLemmas.HalfSolvable.LineCover

attribute [local instance] addAction

variable {V : Type} [TopologicalSpace V] {p : C(V, Circle)} {n : ℕ} {a b : ℝ}

/-- The part of the covering space with heights between `a` and `b`. -/
def slab (p : C(V, Circle)) (a b : ℝ) : Set (LineCover p) := height p ⁻¹' Ioo a b

/-- The part between two heights is open. -/
theorem isOpen_slab : IsOpen (slab p a b) := isOpen_Ioo.preimage (height p).continuous

/-- The part between two heights grows with the interval. -/
theorem slab_mono {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') : slab p a b ⊆ slab p a' b' :=
  preimage_mono (Ioo_subset_Ioo ha hb)

/-- The projection is injective on a part of height at most a full turn. -/
theorem injOn_slab (hab : b - a ≤ 2 * Real.pi) :
    InjOn (proj (isAddQuotientCoveringMap p)) (slab p a b) := by
  intro z hz w hw h
  obtain ⟨k, hk⟩ := (isAddQuotientCoveringMap p).apply_eq_iff_mem_orbit.1 h
  have h1 : height p z = height p w + k * (2 * Real.pi) := by
    rw [← hk]
    rfl
  have h2 : abs ((k : ℝ) * (2 * Real.pi)) < 2 * Real.pi := by
    rw [abs_lt]
    have := hz.1
    have := hz.2
    have := hw.1
    have := hw.2
    constructor <;> linarith
  rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h2
  obtain rfl := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [← hk]
  exact zero_vadd ℤ w

/-- The part between two heights projects onto the band of the levels between them. -/
theorem image_slab : proj (isAddQuotientCoveringMap p) '' slab p a b = levelBand p a b := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨height p z, hz, z.2.symm⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨(v, s), h.symm⟩, hs, rfl⟩

/-- The projection of a slab of height at most a turn is an open embedding. -/
theorem isOpenEmbedding_proj_slab (hab : b - a ≤ 2 * Real.pi) :
    IsOpenEmbedding ((proj (isAddQuotientCoveringMap p)).comp
      ((ContinuousMap.id (LineCover p)).restrict (slab p a b))) := by
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective
    ((isAddQuotientCoveringMap p).isCoveringMap.isLocalHomeomorph.comp
      isOpen_slab.isOpenEmbedding_subtypeVal.isLocalHomeomorph) fun z w h =>
    Subtype.ext (injOn_slab hab z.2 w.2 h)

/-- A chain over the levels between `a` and `b` has a lift with heights between `a` and `b`. -/
theorem exists_lift (hab : b - a ≤ 2 * Real.pi) {A : singularChain V n}
    (hA : A ∈ singularChainsIn V (levelBand p a b) n) :
    ∃ A' ∈ singularChainsIn (LineCover p) (slab p a b) n,
      singularChainPush n (proj (isAddQuotientCoveringMap p)) A' = A := by
  obtain ⟨c, hc⟩ := exists_singularChainPush_eq_of_isEmbedding
    (isOpenEmbedding_proj_slab (p := p) hab).isEmbedding (c := A) (by
      rwa [ContinuousMap.coe_comp, range_comp, ContinuousMap.coe_restrict, ContinuousMap.coe_id,
        range_domRestrict, image_id, image_slab])
  exact ⟨singularChainPush n _ c, ⟨c, rfl⟩, by rw [← singularChainPush_comp, hc]⟩

/-- A lift with heights between `a` and `b` is unique. -/
theorem eq_of_singularChainPush_eq (hab : b - a ≤ 2 * Real.pi)
    {A A' : singularChain (LineCover p) n}
    (hA : A ∈ singularChainsIn (LineCover p) (slab p a b) n)
    (hA' : A' ∈ singularChainsIn (LineCover p) (slab p a b) n)
    (h : singularChainPush n (proj (isAddQuotientCoveringMap p)) A =
      singularChainPush n (proj (isAddQuotientCoveringMap p)) A') : A = A' := by
  rw [singularChainsIn_eq_range_singularChainPush] at hA hA'
  obtain ⟨c, rfl⟩ := hA
  obtain ⟨c', rfl⟩ := hA'
  rw [← singularChainPush_comp, ← singularChainPush_comp] at h
  rw [singularChainPush_injective n (isOpenEmbedding_proj_slab hab).injective h]

/-- A simplex over the levels between `a` and `b` has a lift with heights between `a` and `b`. -/
theorem exists_simplex_lift (hab : b - a ≤ 2 * Real.pi)
    {σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ levelBand p a b) :
    ∃ τ : (TopCat.toSSet.obj (TopCat.of (LineCover p))) _⦋n⦌,
      (∀ t, SingularSimplex.toMap τ t ∈ slab p a b) ∧
        singularSimplexMap n (proj (isAddQuotientCoveringMap p)) τ = σ := by
  classical
  obtain ⟨A, hA, hAσ⟩ := exists_lift hab (single_mem_singularChainsIn_of_forall_mem σ hσ 1)
  have h1 : σ ∈ (singularChainPush n (proj (isAddQuotientCoveringMap p)) A).support := by
    rw [hAσ]
    exact Finsupp.mem_support_iff.2 (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
  obtain ⟨τ, hτ, h⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h1)
  exact ⟨τ, (mem_singularChainsIn_iff A).1 hA τ hτ, h⟩

/-- A lift of a simplex with heights between `a` and `b` is unique. -/
theorem eq_of_singularSimplexMap_eq (hab : b - a ≤ 2 * Real.pi)
    {σ τ : (TopCat.toSSet.obj (TopCat.of (LineCover p))) _⦋n⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ slab p a b)
    (hτ : ∀ t, SingularSimplex.toMap τ t ∈ slab p a b)
    (h : singularSimplexMap n (proj (isAddQuotientCoveringMap p)) σ =
      singularSimplexMap n (proj (isAddQuotientCoveringMap p)) τ) : σ = τ :=
  SingularSimplex.ext_toMap fun t => injOn_slab hab (hσ t) (hτ t)
    (congrArg (fun σ => SingularSimplex.toMap σ t) h)

/-- A chain on a level has a lift on each height over the level. -/
theorem exists_level_lift {s : ℝ} {A : singularChain V n}
    (hA : A ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) n) :
    ∃ A' ∈ singularChainsIn (LineCover p) (height p ⁻¹' {s}) n,
      singularChainPush n (proj (isAddQuotientCoveringMap p)) A' = A := by
  obtain ⟨c, rfl⟩ := hA
  let g : C(p ⁻¹' {Circle.exp s}, LineCover p) := ⟨fun v => ⟨(v, s), v.2⟩, by fun_prop⟩
  refine ⟨singularChainPush n g c,
    singularChainPush_mem_singularChainsIn_of_forall n g (fun v => rfl) c, ?_⟩
  rw [← singularChainPush_comp]
  rfl

/-- The cochain of the band given by a cochain of the covering space and the lifts with heights
between `a` and `b`. -/
def bandCochain (p : C(V, Circle)) (a b : ℝ) (ξ : singularCochain (LineCover p) ℚ n) :
    singularCochain V ℚ n :=
  Function.extend (fun τ : {τ : (TopCat.toSSet.obj (TopCat.of (LineCover p))) _⦋n⦌ //
    ∀ t, SingularSimplex.toMap τ t ∈ slab p a b} =>
      singularSimplexMap n (proj (isAddQuotientCoveringMap p)) τ.1) (fun τ => ξ τ.1) 0

/-- The cochain of the band on the projection of a simplex between the heights `a` and `b`. -/
theorem bandCochain_proj (hab : b - a ≤ 2 * Real.pi) (ξ : singularCochain (LineCover p) ℚ n)
    {τ : (TopCat.toSSet.obj (TopCat.of (LineCover p))) _⦋n⦌}
    (hτ : ∀ t, SingularSimplex.toMap τ t ∈ slab p a b) :
    bandCochain p a b ξ (singularSimplexMap n (proj (isAddQuotientCoveringMap p)) τ) = ξ τ :=
  Function.Injective.extend_apply
    (fun σ τ h => Subtype.ext (eq_of_singularSimplexMap_eq hab σ.2 τ.2 h)) _ _ ⟨τ, hτ⟩

/-- The transfer of a cochain supported between the heights `a` and `b`, on the simplices with a
lift there. -/
theorem transfer_proj_eq (hab : b - a ≤ 2 * Real.pi) {φ : singularCochain (LineCover p) ℚ n}
    {K : Set (LineCover p)} (hK : K ⊆ slab p a b) (hφ : IsVanishingOn φ Kᶜ)
    {σ : (TopCat.toSSet.obj (TopCat.of (LineCover p))) _⦋n⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ slab p a b) :
    transfer (isAddQuotientCoveringMap p) φ
      (singularSimplexMap n (proj (isAddQuotientCoveringMap p)) σ) = φ σ := by
  rw [transfer_apply, finsum_eq_single _ 0 fun k hk => hφ _ fun t ht => hk ?_]
  · congr 1
    exact SingularSimplex.ext_toMap fun t => zero_vadd ℤ _
  · have h1 := injOn_slab hab (hK ht) (hσ t) ((isAddQuotientCoveringMap p).map_vadd k)
    exact eq_zero_of_vadd_eq (isAddQuotientCoveringMap p) h1

/-- The value of the transfer of a cochain supported between the heights `a` and `b` on the image
of a chain there. -/
theorem linearCombination_transfer_proj (hab : b - a ≤ 2 * Real.pi)
    {φ : singularCochain (LineCover p) ℚ n} {K : Set (LineCover p)} (hK : K ⊆ slab p a b)
    (hφ : IsVanishingOn φ Kᶜ) {A : singularChain (LineCover p) n}
    (hA : A ∈ singularChainsIn (LineCover p) (slab p a b) n) :
    Finsupp.linearCombination ℤ (transfer (isAddQuotientCoveringMap p) φ)
        (singularChainPush n (proj (isAddQuotientCoveringMap p)) A) =
      Finsupp.linearCombination ℤ φ A := by
  rw [linearCombination_singularChainPush, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  exact congrArg (A σ • ·) (transfer_proj_eq hab hK hφ ((mem_singularChainsIn_iff A).1 hA σ hσ))

/-- The value of the cochain of the band on the image of a chain. -/
theorem linearCombination_bandCochain (hab : b - a ≤ 2 * Real.pi)
    (ξ : singularCochain (LineCover p) ℚ n) {A : singularChain (LineCover p) n}
    (hA : A ∈ singularChainsIn (LineCover p) (slab p a b) n) :
    Finsupp.linearCombination ℤ (bandCochain p a b ξ)
        (singularChainPush n (proj (isAddQuotientCoveringMap p)) A) =
      Finsupp.linearCombination ℤ ξ A := by
  rw [linearCombination_singularChainPush, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun σ hσ =>
    congrArg (A σ • ·) (bandCochain_proj hab ξ ((mem_singularChainsIn_iff A).1 hA σ hσ))

/-- A cocycle of the covering space gives a cocycle on the band. -/
theorem bandCochain_mem_cocyclesOn (hab : b - a ≤ 2 * Real.pi)
    {ξ : singularCochain (LineCover p) ℚ n}
    (hξ : singularCoboundary ℚ (LineCover p) ℚ n ξ = 0) :
    bandCochain p a b ξ ∈ cocyclesOn (levelBand p a b) n := by
  refine mem_cocyclesOn.2 fun σ hσ => ?_
  obtain ⟨τ, hτ, rfl⟩ := exists_simplex_lift hab hσ
  have h1 := congrFun hξ τ
  rw [singularCoboundary_apply] at h1 ⊢
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
  rw [δ_singularSimplexMap, bandCochain_proj hab ξ fun t => ?_]
  rw [SingularSimplex.toMap_δ_apply]
  exact hτ _

/-- The transfer of the product of two cocycles, the second one of bounded height, is a
cocycle. -/
theorem singularCoboundary_transfer_cochainCupAux {ξ : singularCochain (LineCover p) ℚ 1}
    (hξ : singularCoboundary ℚ (LineCover p) ℚ 1 ξ = 0)
    {φ : singularCochain (LineCover p) ℚ 2}
    (hφ : singularCoboundary ℚ (LineCover p) ℚ 2 φ = 0) {K : Set (LineCover p)}
    (hK : Bornology.IsBounded (height p '' K)) (hφK : IsVanishingOn φ Kᶜ) :
    singularCoboundary ℚ V ℚ 3 (transfer (isAddQuotientCoveringMap p)
      (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ φ)) = 0 := by
  have h := singularCoboundary_cochainCupAux (R := ℚ) (LinearMap.mul ℚ ℚ) 1 2 ξ φ
  rw [hξ, hφ, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero] at h
  rw [(isTurnHeight_height p).singularCoboundary_transfer _ hK
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 ξ hφK), h]
  funext σ
  exact (finsum_congr fun k => rfl).trans finsum_zero

/-- A point of a slab of height at most a turn lies as high as its level. -/
theorem mem_slab_of_proj_mem {a' b' : ℝ} (hab : b' - a' ≤ 2 * Real.pi) (ha : a' ≤ a) (hb : b ≤ b')
    {v : LineCover p} (hv : v ∈ slab p a' b')
    (h : proj (isAddQuotientCoveringMap p) v ∈ levelBand p a b) : v ∈ slab p a b := by
  rw [← image_slab] at h
  obtain ⟨w, hw, hwv⟩ := h
  rwa [← injOn_slab hab (slab_mono ha hb hw) hv hwv]

/-- Off one level there is a full turn of levels. -/
theorem compl_level_subset (p : C(V, Circle)) (c : ℝ) :
    (p ⁻¹' {Circle.exp c})ᶜ ⊆ levelBand p c (c + 2 * Real.pi) := by
  intro v hv
  obtain ⟨t, ht⟩ := Circle.exp_surjective (p v)
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t c
  have he : Circle.exp (t + m • (2 * Real.pi)) = p v := by
    rw [← ht, Circle.exp_eq_exp]
    exact ⟨m, by rw [zsmul_eq_mul]⟩
  refine ⟨_, ⟨lt_of_le_of_ne hm.1 fun h => hv ?_, hm.2⟩, he⟩
  rw [mem_preimage, mem_singleton_iff, ← he, ← h]

/-- The translates of the chains of a slab. -/
theorem singularChainPush_deck_mem {A : singularChain (LineCover p) n}
    (hA : A ∈ singularChainsIn (LineCover p) (slab p a b) n) (l : ℤ) :
    singularChainPush n (deck (isAddQuotientCoveringMap p) l) A ∈ singularChainsIn (LineCover p)
      (slab p (a + l * (2 * Real.pi)) (b + l * (2 * Real.pi))) n :=
  singularChainPush_mem_singularChainsIn n _ (fun v hv => by
    have h1 : height p (deck (isAddQuotientCoveringMap p) l v) =
      height p v + l * (2 * Real.pi) := rfl
    exact mem_preimage.2 (h1 ▸ ⟨by linarith [hv.1], by linarith [hv.2]⟩)) hA

/-- A cochain supported in a slab vanishes on the chains of the slabs above and below it. -/
theorem linearCombination_eq_zero_of_slab {φ : singularCochain (LineCover p) ℚ n}
    {K : Set (LineCover p)} (hK : K ⊆ slab p a b) (hφ : IsVanishingOn φ Kᶜ) {a' b' : ℝ}
    (h : b' ≤ a ∨ b ≤ a') {A : singularChain (LineCover p) n}
    (hA : A ∈ singularChainsIn (LineCover p) (slab p a' b') n) :
    Finsupp.linearCombination ℤ φ A = 0 := by
  refine hφ.linearCombination_eq_zero (singularChainsIn_mono (fun v hv hvK => ?_) n hA)
  have h1 := hK hvK
  have := h1.1
  have := h1.2
  have := hv.1
  have := hv.2
  rcases h with h | h <;> linarith

variable [T2Space V] [CompactSpace V] {O : singularChain V 3 → V → Prop}

/-- The pairing on a band of a cocycle of the covering space with a cocycle with compact support,
as the value of a transfer. -/
theorem cupPairing_bandCochain (hO : IsOrientation O) (hab : b - a ≤ 2 * Real.pi)
    {ξ : singularCochain (LineCover p) ℚ 1}
    (hξ : singularCoboundary ℚ (LineCover p) ℚ 1 ξ = 0)
    {φ : singularCochain (LineCover p) ℚ 2}
    (hφ : singularCoboundary ℚ (LineCover p) ℚ 2 φ = 0) {K : Set (LineCover p)}
    (hK : IsCompact K) (hKS : K ⊆ slab p a b) (hφK : IsVanishingOn φ Kᶜ)
    {u : singularCochain V ℚ 2} (hu : singularCoboundary ℚ V ℚ 2 u = 0)
    (huK : IsVanishingOn u (proj (isAddQuotientCoveringMap p) '' K)ᶜ)
    (huφ : ∀ τ : (TopCat.toSSet.obj (TopCat.of (LineCover p))) _⦋2⦌,
      (∀ t, SingularSimplex.toMap τ t ∈ slab p a b) →
        u (singularSimplexMap 2 (proj (isAddQuotientCoveringMap p)) τ) = φ τ)
    {z : singularChain V 3} (hz : IsOrientedFundamentalChain O univ z) :
    Oriented.cupPairing O (levelBand p a b) (bandCochain p a b ξ) u =
      Finsupp.linearCombination ℤ (transfer (isAddQuotientCoveringMap p)
        (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ φ)) z := by
  have hcK : IsVanishingOn (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ φ) Kᶜ :=
    IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 ξ hφK
  refine End.cupPairing_eq_linearCombination (p := 1) (q := 2) hO (isOpen_levelBand p a b) rfl
    (bandCochain_mem_cocyclesOn hab hξ) hu (hK.image (proj _).continuous)
    ((image_mono hKS).trans image_slab.subset) huK ?_
    (isVanishingOn_transfer (isAddQuotientCoveringMap p) hcK subset_rfl) (fun σ hσ => ?_) hz
  · exact singularCoboundary_transfer_cochainCupAux hξ hφ
      (hK.image (height p).continuous).isBounded hφK
  · obtain ⟨τ, hτ, rfl⟩ := exists_simplex_lift hab hσ
    rw [Pi.sub_apply, transfer_proj_eq hab hKS hcK hτ, sub_eq_zero]
    exact congrArg₂ (· * ·) (bandCochain_proj hab ξ (forall_toMap_map_mem _ hτ)).symm
      (huφ _ (forall_toMap_map_mem _ hτ)).symm

end MixedLemmas.HalfSolvable.LineCover
