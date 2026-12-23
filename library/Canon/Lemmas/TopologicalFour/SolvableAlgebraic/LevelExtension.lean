/-
Dual classes orthogonal to the restrictions extend over the manifold.
-/
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.LevelCurves
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.LevelStokes

/-!
# Extension of dual classes over an interval of levels

A class of `M` with compact support in an interval of levels which is orthogonal to the
restrictions of the first cohomology of the interval of levels in `X` is, near infinity, the
restriction of a cocycle of `X` which is supported in a closed set inside the interval: the
coboundary of its spreading has compact support in the interval, pairs to zero with every
cocycle there, and so is exact by Poincaré duality.

## Main definitions

* `TopologicalFour.SolvableAlgebraic.extendedValues`: the values on the loops of the classes of an
  interval of levels which extend over `X`.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_extension`.
-/

open Set AlgebraicTopology Topology CategoryTheory Simplicial Opposite

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

section General

variable {X : Type} [TopologicalSpace X]

/-- The cup product of cocycles on a set is a cocycle on it. -/
theorem cup_mem_cocyclesOn {W : Set X} {p q : ℕ} {φ : singularCochain X ℚ p}
    (hφ : φ ∈ cocyclesOn W p) {ψ : singularCochain X ℚ q} (hψ : ψ ∈ cocyclesOn W q) :
    (cochainCupAux (LinearMap.mul ℚ ℚ) p q (p + q) φ ψ : singularCochain X ℚ (p + q)) ∈
      cocyclesOn W (p + q) := by
  rw [mem_cocyclesOn, singularCoboundary_cochainCupAux]
  exact ((mem_cocyclesOn.1 hφ).cochainCupAux_left _ q _ ψ).add
    (((mem_cocyclesOn.1 hψ).cochainCupAux_right _ p _ φ).smul _)

/-- A compact set covered by two open sets has a fundamental chain small for them. -/
theorem exists_isOrientedFundamentalChain_add [T2Space X] {n : ℕ}
    {O : singularChain X n → X → Prop} (hO : IsOrientation O) {K A B : Set X} (hK : IsCompact K)
    (hA : IsOpen A) (hB : IsOpen B) (hKAB : K ⊆ A ∪ B) :
    ∃ x ∈ singularChainsIn X A n, ∃ y ∈ singularChainsIn X B n,
      IsOrientedFundamentalChain O K (x + y) := by
  obtain ⟨z, hz, hzK⟩ := exists_isOrientedFundamentalChain_sum hO hK (Finset.univ : Finset Bool)
    (W := fun i => bif i then A else B) (fun i _ => by cases i <;> assumption) (fun x hx => by
      rcases hKAB hx with h | h
      · exact mem_biUnion (Finset.mem_univ true) h
      · exact mem_biUnion (Finset.mem_univ false) h)
  refine ⟨z true, hz true, z false, hz false, ?_⟩
  rwa [Fintype.sum_bool] at hzK

/-- The cup pairing on an open set is computed by a small fundamental chain. -/
theorem cupPairing_eq_add [T2Space X] {n : ℕ} {O : singularChain X n → X → Prop}
    (hO : IsOrientation O) {W K K' : Set X} (hW : IsOpen W) {j q : ℕ} (hjq : j + q = n)
    {ψ : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain X ℚ q}
    (hφ : singularCoboundary ℚ X ℚ q φ = 0) (hK : IsCompact K) (hKW : K ⊆ W)
    (hφK : IsVanishingOn φ Kᶜ) (hKK' : K ⊆ K') {x y : singularChain X n}
    (hx : x ∈ singularChainsIn X W n) (hy : y ∈ singularChainsIn X Kᶜ n)
    (hxy : IsOrientedFundamentalChain O K' (x + y)) :
    Oriented.cupPairing O W ψ φ =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) (x + y) := by
  have h := (hxy.mono hKK').add_of_mem hO (Submodule.neg_mem _ hy)
  rw [add_neg_cancel_right] at h
  rw [Oriented.cupPairing_eq hO hW hjq hψ hφ hK hKW hφK hx h, map_add,
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) j n ψ hφK).linearCombination_eq_zero
      hy, add_zero]

end General

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {β : C(ℝ × M, X)} {g : X → ℝ}
  {G : Set X} {level : M → ℝ} {r : ℕ} {γ : Fin r → C(Ioo (-1 : ℝ) 1 × unitInterval, M)}

/-- The values on the loops of height in `(a, b)` of the cocycles of the band `g⁻¹ (a, b)`. -/
def extendedValues (β : C(ℝ × M, X)) (g : X → ℝ)
    (γ : Fin r → C(Ioo (-1 : ℝ) 1 × unitInterval, M)) (a b : ℝ) :
    Submodule ℚ (Fin r → ℚ) where
  carrier := {w | ∃ α ∈ cocyclesOn (band g a b) 1, ∀ t : Ioo (-1 : ℝ) 1, (t : ℝ) ∈ Ioo a b →
    curveValues γ t (singularCochainMap ℚ ℚ 1 (End.slice β (-1)) α) = w}
  zero_mem' := ⟨0, Submodule.zero_mem _, fun t _ => by rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨α, hα, h⟩ ⟨α', hα', h'⟩
    exact ⟨α + α', Submodule.add_mem _ hα hα', fun t ht => by
      rw [map_add, map_add, h t ht, h' t ht]⟩
  smul_mem' := by
    rintro c w ⟨α, hα, h⟩
    exact ⟨c • α, Submodule.smul_mem _ c hα, fun t ht => by rw [map_smul, map_smul, h t ht]⟩

/-- The slices carry an interval of levels onto the one in `X`. -/
theorem EndLevels.preimage_band (hE : EndLevels β level g G) (a b t : ℝ) :
    End.slice β t ⁻¹' band g a b = band level a b := by
  ext v
  show g (β (t, v)) ∈ Ioo a b ↔ level v ∈ Ioo a b
  rw [hE.apply_end]

/-- A cocycle of an interval of levels in `X` restricts to one in `M`. -/
theorem EndLevels.slice_mem_cocyclesOn (hE : EndLevels β level g G) {a b : ℝ} {k : ℕ}
    {α : singularCochain X ℚ k} (hα : α ∈ cocyclesOn (band g a b) k) (t : ℝ) :
    singularCochainMap ℚ ℚ k (End.slice β t) α ∈ cocyclesOn (band level a b) k := by
  rw [mem_cocyclesOn, ← singularCochainMap_singularCoboundary, ← hE.preimage_band a b t]
  exact (mem_cocyclesOn.1 hα).singularCochainMap ℚ _

/-- The spreading of a cocycle is a cocycle on the band. -/
theorem endSpread_mem_cocyclesOn (hβ : IsOpenEmbedding β) {q : ℕ} {φ : singularCochain M ℚ q}
    (hφ : singularCoboundary ℚ M ℚ q φ = 0) :
    endSpread β φ ∈ cocyclesOn (End.band β) q := by
  refine isVanishingOn_band hβ ?_
  rw [singularCochainMap_singularCoboundary, singularCochainMap_endSpread hβ,
    ← singularCochainMap_singularCoboundary, hφ, map_zero]

/-- The restriction of a spread cochain to the slice at height `-1`. -/
theorem singularCochainMap_slice_endSpread (hβ : IsOpenEmbedding β) {q : ℕ}
    (φ : singularCochain M ℚ q) :
    singularCochainMap ℚ ℚ q (End.slice β (-1)) (endSpread β φ) = φ :=
  End.singularCochainMap_slice_of_spread (singularCochainMap_endSpread hβ φ) (by norm_num)

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M] [T2Space X]
  {O : singularChain M 3 → M → Prop} {O' : singularChain X 4 → X → Prop}

/-- **Extension.**  A cocycle with compact support in an interval of levels of `M` which pairs to
zero with the restrictions of the cocycles of the interval in `X` agrees on a far part of the end
with a cocycle of `X` supported in a closed set inside the interval. -/
theorem exists_extension (hO : IsOrientation O) (hO' : IsOrientation O')
    (hE : EndLevels β level g G)
    {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hopen : IsOpen (band level a b)) {φ : singularCochain M ℚ 2}
    (hφ : singularCoboundary ℚ M ℚ 2 φ = 0) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ band level a b) (hφK : IsVanishingOn φ Kᶜ)
    (horth : ∀ α ∈ cocyclesOn (band g a b) 1, Oriented.cupPairing O (band level a b)
      (singularCochainMap ℚ ℚ 1 (End.slice β (-1)) α) φ = 0) :
    ∃ (B : singularCochain X ℚ 2) (C : Set X) (T : ℝ), T ≤ 0 ∧
      singularCoboundary ℚ X ℚ 2 B = 0 ∧ IsClosed C ∧ C ⊆ band g a b ∧
      β '' (Iic 0 ×ˢ K) ⊆ C ∧ IsVanishingOn B Cᶜ ∧
      IsVanishingOn (B - endSpread β φ) (β '' (Iio T ×ˢ univ)) := by
  have hβ := hE.isOpenEmbedding
  set U := band g a b with hUdef
  have hU : IsOpen U := hE.isOpen_band a b ha hb
  set C₀ : Set X := β '' (Iic 0 ×ˢ K) with hC₀
  have hC₀c : IsClosed C₀ := isClosed_end_prod hβ hE.isClosed_end 0 hK.isClosed
  have hC₀U : C₀ ⊆ U := by
    rintro _ ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩
    show g (β (t, v)) ∈ Ioo a b
    rw [hE.apply_end]
    exact hKU hv
  set χ := endSpread β φ with hχdef
  have hχd : χ ∈ cocyclesOn (End.band β) 2 := endSpread_mem_cocyclesOn hβ hφ
  have hχ0 : IsVanishingOn χ C₀ᶜ := (isVanishingOn_endSpread hβ hφK).mono
    (compl_subset_compl.2 (image_mono (prod_mono Iio_subset_Iic_self subset_rfl)))
  obtain ⟨Ψ, hΨd, hΨband, hΨ0'⟩ := exists_isVanishingOn_coboundary_union (R := ℚ)
    (End.isOpen_band hβ) hC₀c.isOpen_compl χ hχd (hχ0.singularCoboundary ℚ)
  have hΨ0 : IsVanishingOn Ψ C₀ᶜ := by
    have h := hΨ0'.add hχ0
    rwa [sub_add_cancel] at h
  -- the coboundary has compact support in the interval
  set K₃ : Set X := (End.band β)ᶜ ∩ C₀ with hK₃
  have hK₃c : IsCompact K₃ := (hE.isCompact_core 0).inter_right hC₀c
  have hΨK₃ : IsVanishingOn (singularCoboundary ℚ X ℚ 2 Ψ) K₃ᶜ := by
    rw [hK₃, compl_inter, compl_compl]
    exact hΨd
  have hK₃U : K₃ ⊆ U := inter_subset_right.trans hC₀U
  have hcs : singularCoboundary ℚ X ℚ 2 Ψ ∈ compactSupportCocycles U 3 :=
    ⟨⟨K₃, hK₃c, hK₃U, hΨK₃⟩, singularCoboundary_sq_apply ℚ X ℚ 2 Ψ⟩
  -- it pairs to zero with the cocycles of the interval
  have hzero : ∀ α ∈ cocyclesOn U 1,
      Oriented.cupPairing O' U α (singularCoboundary ℚ X ℚ 2 Ψ) = 0 := by
    intro α hα
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_isOrientedFundamentalChain_add hO'
      (hE.isCompact_core 0) hU hC₀c.isOpen_compl (fun p _ => by
        by_cases hp : p ∈ C₀
        · exact Or.inl (hC₀U hp)
        · exact Or.inr hp)
    have hxK : IsOrientedFundamentalChain O' K₃ x := by
      have h := (hxy.mono inter_subset_left).add_of_mem hO'
        (Submodule.neg_mem _ (singularChainsIn_mono (compl_subset_compl.2 inter_subset_right) _ hy))
      rwa [add_neg_cancel_right] at h
    set Θ : singularCochain X ℚ 3 := cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 α χ with hΘ
    rw [Oriented.cupPairing_eq hO' hU (by norm_num) hα hcs.2 hK₃c hK₃U hΨK₃ hx hxK]
    have hleib := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show 4 = 1 + 2 + 1 from rfl) α Ψ x
    rw [((mem_cocyclesOn.1 hα).cochainCupAux_left (LinearMap.mul ℚ ℚ) 2 4
      Ψ).linearCombination_eq_zero hx, zero_add, pow_one, neg_smul, one_smul] at hleib
    suffices h : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 α Ψ)
        (singularChainBoundary X 4 x) = 0 by
      rw [h] at hleib
      exact neg_eq_zero.1 hleib.symm
    have hby : singularChainBoundary X 4 y ∈ singularChainsIn X C₀ᶜ 3 :=
      singularChainBoundary_mem_singularChainsIn (n := 4) hy
    have hband : singularChainBoundary X 4 (x + y) ∈ singularChainsIn X (End.band β) 3 := by
      have h := hxy.1
      rwa [compl_compl] at h
    have e1 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 α Ψ)
        (singularChainBoundary X 4 x) =
        Finsupp.linearCombination ℤ Θ (singularChainBoundary X 4 (x + y)) := by
      have h1 := ((hΨband.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3
        α)).linearCombination_eq_zero hband
      rw [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h1
      rw [hΘ, ← h1, map_add (singularChainBoundary X 4), map_add,
        (hΨ0.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 α).linearCombination_eq_zero hby,
        add_zero]
    rw [e1]
    obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := exists_isOrientedFundamentalChain_add hO
      (isCompact_univ (X := M)) hopen hK.isClosed.isOpen_compl (fun v _ => by
        by_cases hv : v ∈ K
        · exact Or.inl (hKU hv)
        · exact Or.inr hv)
    refine (linearCombination_boundary_eq_zero_iff hO hO' (by norm_num) hβ hE.isClosed_end
      (hE.isCompact_core 0) hU hC₀c.isOpen_compl (fun p _ => ?_) ?_ ?_ hxy
      (singularChainBoundary_mem_singularChainsIn (n := 4) hx) hby (map_add _ x y) (z₁ := z₁)
      (z₂ := z₂) ?_ ?_ hz).2 ?_
    · by_cases hp : p ∈ C₀
      · exact Or.inl (hC₀U hp)
      · exact Or.inr hp
    · exact cup_mem_cocyclesOn (p := 1) (q := 2)
        (cocyclesOn_anti inter_subset_right 1 hα) (cocyclesOn_anti inter_subset_left 2 hχd)
    · exact ((hχ0.mono inter_subset_right).cochainCupAux_right _ 1 3 α).singularCoboundary ℚ
    · rwa [hUdef, hE.preimage_band]
    · refine singularChainsIn_mono (fun v hv => ?_) _ hz₂
      rintro ⟨p, ⟨-, hp⟩, he⟩
      exact hv ((show p.2 = v from (Prod.ext_iff.1 (hβ.injective he)).2) ▸ hp)
    · rw [hΘ, singularCochainMap_cochainCupAux, hχdef, singularCochainMap_slice_endSpread hβ,
        ← cupPairing_eq_add hO hopen (by norm_num) (hE.slice_mem_cocyclesOn hα _) hφ hK hKU hφK
          (subset_univ K) hz₁ hz₂ hz]
      exact horth α hα
  -- hence it is exact there
  obtain ⟨η, ⟨C₃, hC₃, hC₃U, hηC₃⟩, hη⟩ := mem_compactSupportCoboundaries_succ.1
    (mem_compactSupportCoboundaries_of_forall_cupPairing hO' (by norm_num) hU
      (show 1 + 3 = 4 from rfl) hcs hzero)
  obtain ⟨T, hT, hTC⟩ := exists_disjoint_far hβ hE.isClosed_end hC₃
  refine ⟨Ψ - η, C₀ ∪ C₃, T, hT, by rw [map_sub, hη, sub_self], hC₀c.union hC₃.isClosed,
    union_subset hC₀U hC₃U, subset_union_left, ?_, ?_⟩
  · rw [compl_union]
    exact (hΨ0.mono inter_subset_left).sub (hηC₃.mono inter_subset_right)
  · rw [sub_right_comm]
    exact (hΨband.mono (image_mono (prod_mono (Iio_subset_Iio hT) subset_rfl))).sub
      (hηC₃.mono fun x hx => disjoint_left.1 hTC hx)

end TopologicalFour.SolvableAlgebraic
