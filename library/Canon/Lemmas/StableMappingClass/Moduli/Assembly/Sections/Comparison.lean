/-
The comparison of two normal classes along a map of orbifolds, tested by cycles.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Diagonal
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Classes
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.TestCycles

/-!
# Comparison of two normal classes

Let `π ∘ s' = s ∘ q`, let `D = s_*1` and `Σ = s'_*1`, and let a closed set `T` of the target of
`π` contain the part of the preimage of `range s` off `range s'`.  When small cycles at densely
many points of `range s'` off `T` have value one on `π^*D` and on `Σ`, and those at densely many
points of `range s` have value one on `D` and all the same value on every class supported on
`range s`, then `-s'^*Σ - q^*(-s^*D)` is a multiple of `D`.

Route: `π^*D - Σ` vanishes off `range s'` away from `T` and on the test cycles, so by purity it
kills the cycles there; its pullback along `s'` is then supported on `range s`, and purity gives
the multiple.

## Main results

* `StableMappingClass.Moduli.exists_eq_pullback_add_smul_of_testCycles`: the comparison.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open ModuliIntersectionData

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- A chart shrunk, around its centre, into an open set. -/
theorem OrbifoldChart.InHyperplanes.exists_target_subset {d : ℕ} {X : Type u} [TopologicalSpace X]
    {c : OrbifoldChart d X} {S : Set X} (hc : c.InHyperplanes S) {O : Set X} (hO : IsOpen O)
    (hmem : c.toFun 0 ∈ O) :
    ∃ c' : OrbifoldChart d X, c'.InHyperplanes S ∧ c.toFun 0 ∈ c'.target ∧ c'.target ⊆ O := by
  obtain ⟨c', he, hsrc, hO'⟩ := c.exists_restrict hO hmem
  obtain ⟨n, ℓ, e, hce, hℓ, hS⟩ := hc
  exact ⟨c', ⟨n, ℓ, e, hsrc.trans hce, hℓ, fun v hv => by rw [he]; exact hS v (hsrc hv)⟩,
    congrFun he 0 ▸ c'.center_mem_target, hO'⟩

variable {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [CompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space W] [CompactSpace W]

/-- **The comparison of two normal classes**: `c_Y = q^*c_X + k D`. -/
theorem exists_eq_pullback_add_smul_of_testCycles
    {wY : Y → ℕ} {cY : Y → OrbifoldChart 2 Y} (hY : IsOrbifoldAtlas wY cY)
    {wW : W → ℕ} {cW : W → OrbifoldChart 3 W} (hW : IsOrbifoldAtlas wW cW)
    {q : C(Y, X)} {s : C(X, Y)} {π : C(W, Y)} {s2 : C(Y, W)} (hcomm : π.comp s2 = s.comp q)
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} {I' : ComplexCohomology Y →ₗ[ℂ] ℂ}
    {c : singularCohomologyB ℂ Y ℂ 2}
    (hc : IsPushforward s I hY.integral 1 (ComplexCohomology.of 2 c))
    {c2 : singularCohomologyB ℂ W ℂ 2}
    (hc2 : IsPushforward s2 I' hW.integral 1 (ComplexCohomology.of 2 c2))
    {cX' : ComplexCohomology X} {cY' : ComplexCohomology Y}
    (hX' : cX' = -ComplexCohomology.pullback s (ComplexCohomology.of 2 c))
    (hY' : cY' = -ComplexCohomology.pullback s2 (ComplexCohomology.of 2 c2))
    {Tset : Set W} (hTset : IsClosed Tset)
    (hb : ∀ w, π w ∈ range s → w ∈ range s2 ∨ w ∈ Tset)
    (hcT : ∀ y, s2 y ∈ Tset → y ∈ range s)
    (hSY : ∀ y, (cY y).InHyperplanes (range s))
    (hSW : ∀ w ∉ Tset, (cW w).InHyperplanes (range s2))
    (z₀ : singularChain Y 2) {G2 : Set Y} (hG2 : range s ⊆ closure G2)
    (htest2 : ∀ y ∈ G2, ∀ O : Set Y, IsOpen O → y ∈ O →
      ∃ z ∈ singularChainsIn Y O 2,
        singularChainBoundary Y 2 z ∈ singularChainsIn Y (O \ range s) 1 ∧
        (∀ T : singularCocyclesB ℂ Y ℂ 2, Submodule.Quotient.mk T = c →
          IsRelCocycleOn (range s) univ T.1 → Finsupp.linearCombination ℤ T.1 z = 1) ∧
        ∀ e : singularCochain Y ℂ 2, IsRelCocycleOn (range s) univ e →
          Finsupp.linearCombination ℤ e z = Finsupp.linearCombination ℤ e z₀)
    {G3 : Set W} (hG3 : range s2 \ Tset ⊆ closure G3)
    (htest3 : ∀ w ∈ G3, ∀ O : Set W, IsOpen O → w ∈ O →
      ∃ z ∈ singularChainsIn W O 2,
        singularChainBoundary W 2 z ∈ singularChainsIn W (O \ range s2) 1 ∧
        (∀ T : singularCocyclesB ℂ Y ℂ 2, Submodule.Quotient.mk T = c →
          IsRelCocycleOn (range s) univ T.1 →
          Finsupp.linearCombination ℤ T.1 (singularChainPush 2 π z) = 1) ∧
        ∀ T : singularCocyclesB ℂ W ℂ 2, Submodule.Quotient.mk T = c2 →
          IsRelCocycleOn (range s2) univ T.1 → Finsupp.linearCombination ℤ T.1 z = 1) :
    ∃ k : ℂ, cY' = ComplexCohomology.pullback q cX' + k • ComplexCohomology.of 2 c := by
  have := hY.small
  have := hW.small
  obtain ⟨TD, hTD, hTDrel⟩ :=
    hY.exists_isRelCocycleOn_of_isPushforward two_ne_zero (by norm_num) hc
  obtain ⟨TS, hTS, hTSrel⟩ :=
    hW.exists_isRelCocycleOn_of_isPushforward three_ne_zero (by norm_num) hc2
  have hd : ∀ {Z : Type u} [TopologicalSpace Z] (T : singularCocyclesB ℂ Z ℂ 2) (A : Set Z),
      IsVanishingOn (singularCoboundary ℂ Z ℂ 2 T.1) A := fun T A σ _ => by
    rw [mem_singularCocycles_iff.1 T.2]
    rfl
  have hSs : IsClosed (range s) := (isCompact_range s.continuous).isClosed
  have hSs2 : IsClosed (range s2) := (isCompact_range s2.continuous).isClosed
  -- the class on `W`
  set u := singularCocycleMap ℂ ℂ 2 π TD - TS with hu
  have hu1 : u.1 = singularCochainMap ℂ ℂ 2 π TD.1 - TS.1 := by
    rw [hu, Submodule.coe_sub, coe_singularCocycleMap]
  have hurel : ∀ A ⊆ Tsetᶜ, IsRelCocycleOn (range s2) A u.1 := fun A hA => by
    refine ⟨fun σ hσ => ?_, hd u A⟩
    rw [hu1, Pi.sub_apply, singularCochainMap_apply,
      hTDrel.1 _ fun t => ⟨mem_univ _, fun h => ((hb _ h).elim (hσ t).2 (hA (hσ t).1))⟩,
      hTSrel.1 σ fun t => ⟨mem_univ _, (hσ t).2⟩, sub_zero]
  -- purity on `W` away from `Tset`
  have hex : ∀ w : {w // w ∉ Tset}, ∃ c' : OrbifoldChart 3 W, c'.InHyperplanes (range s2) ∧
      (w : W) ∈ c'.target ∧ c'.target ⊆ Tsetᶜ := fun w => by
    have h := (hSW w w.2).exists_target_subset hTset.isOpen_compl
      (by rw [hW.apply_zero]; exact w.2)
    rwa [hW.apply_zero] at h
  choose cT hcTh hcTmem hcTsub using hex
  have hunion : (⋃ w, (cT w).target) = Tsetᶜ :=
    Subset.antisymm (iUnion_subset hcTsub) fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, hcTmem ⟨w, hw⟩⟩
  have hkillW : KillsRelCycles (range s2) Tsetᶜ u.1 := by
    rw [← hunion]
    refine killsRelCycles_of_testCycles hSs2 cT hcTh (T₀ := TS.1)
      (hurel _ (iUnion_subset hcTsub)) (hTSrel.mono (subset_univ _)) (D := G3)
      (by rw [hunion]; exact fun w hw => hG3 hw) fun w hw O hO hwO => ?_
    obtain ⟨z, hz, hdz, hTz, hT'z⟩ := htest3 w hw O hO hwO
    refine ⟨z, hz, hdz, ?_, by rw [hT'z TS hTS hTSrel]; exact one_ne_zero⟩
    rw [hu1, linearCombination_sub_cochain, linearCombination_singularCochainMap_eq,
      hTz TD hTD hTDrel, hT'z TS hTS hTSrel, sub_self]
  -- the difference is supported on the range of `s`
  obtain ⟨e, he, herel⟩ := exists_isRelCocycleOn_mk_eq (S := range s)
    (singularCocycleMap ℂ ℂ 2 s2 u) fun z hz hdz => by
      rw [coe_singularCocycleMap, linearCombination_singularCochainMap_eq]
      refine hkillW _ (singularChainPush_mem_singularChainsIn 2 s2 (S := (range s)ᶜ)
        (T := Tsetᶜ)
        (fun y hy h => hy (hcT y h)) hz) ?_
      rw [singularChainBoundary_singularChainPush, hdz, map_zero]
      exact Submodule.zero_mem _
  set k := Finsupp.linearCombination ℤ e.1 z₀
  -- purity on `Y`
  have hunivY : (⋃ y, (cY y).target) = univ := eq_univ_of_forall fun y =>
    mem_iUnion.2 ⟨y, by simpa [hY.apply_zero] using (cY y).center_mem_target⟩
  have hR : KillsRelCycles (range s) univ (e - k • TD).1 := by
    rw [← hunivY]
    refine killsRelCycles_of_testCycles hSs cY hSY (T₀ := TD.1)
      (IsRelCocycleOn.mono ⟨fun σ hσ => ?_, hd _ _⟩ (subset_univ _))
      (hTDrel.mono (subset_univ _)) (D := G2)
      (inter_subset_left.trans hG2) fun y hy O hO hyO => ?_
    · rw [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, herel.1 σ hσ,
        hTDrel.1 σ hσ, smul_zero, sub_zero]
    · obtain ⟨z, hz, hdz, hTz, hez⟩ := htest2 y hy O hO hyO
      refine ⟨z, hz, hdz, ?_, by rw [hTz TD hTD hTDrel]; exact one_ne_zero⟩
      rw [Submodule.coe_sub, Submodule.coe_smul, linearCombination_sub_cochain,
        linearCombination_smul_cochain, hTz TD hTD hTDrel, hez e.1 herel, smul_eq_mul, mul_one,
        sub_self]
  have h0 : ((singularCoboundariesB ℂ Y ℂ 2).submoduleOf _).mkQ (e - k • TD) = 0 :=
    mk_eq_zero_of_killsRelCycles hR
  rw [map_sub, map_smul, sub_eq_zero] at h0
  have hmk : (Submodule.Quotient.mk (singularCocycleMap ℂ ℂ 2 s2 u) :
      singularCohomologyB ℂ Y ℂ 2) = k • c :=
    he.symm.trans (h0.trans (congrArg (k • ·) hTD))
  have hpi : ComplexCohomology.pullback π (ComplexCohomology.of 2 c) -
      ComplexCohomology.of 2 c2 = ComplexCohomology.of 2 (Submodule.Quotient.mk u) := by
    rw [← hTD, ← hTS, show ComplexCohomology.pullback π
      (ComplexCohomology.of 2 (Submodule.Quotient.mk TD)) = ComplexCohomology.of 2
        (Submodule.Quotient.mk (singularCocycleMap ℂ ℂ 2 π TD)) from
      (singularCohomologyRingMap_of ℂ π 2 _).trans (congrArg _ (singularCohomologyB.map_mk ..))]
    exact ((congrArg _ (Submodule.Quotient.mk_sub _)).trans (map_sub _ _ _)).symm
  refine ⟨k, sub_eq_iff_eq_add'.1 ((sub_pullback_eq hcomm hX' hY').trans ?_)⟩
  rw [hpi, ← map_smul, ← hmk]
  exact (singularCohomologyRingMap_of ℂ s2 2 _).trans (congrArg _ (singularCohomologyB.map_mk ..))

end StableMappingClass.Moduli
