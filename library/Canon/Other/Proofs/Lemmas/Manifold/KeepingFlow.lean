import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# Flows that raise one function and keep two others on closed sets

Where a function is regular on a compact set, independent of a second one on a closed set, of a
third one on another and of both on the two together, some flow raises the first at unit speed
near the compact set and keeps the second and the third still on their sets.

## Main results

* `Canon.exists_flow_keeping`
* `Canon.surjective_mfderiv_pair_iff`, `Canon.surjective_mfderiv_triple_iff`
* `Canon.exists_pos_surjective_mfderiv`: independence holds on a neighbourhood of a closed set.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f g h : N → ℝ} {x : N}

/-- A pair of functions has differential onto the plane when two values can be prescribed. -/
theorem surjective_mfderiv_pair_iff (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) ↔
      ∀ a b : ℝ, ∃ v, mvfderiv (𝓡 3) f x v = a ∧ mvfderiv (𝓡 3) g x v = b := by
  refine ⟨fun hs a b => ?_, fun hs p => ?_⟩
  · obtain ⟨v, hv⟩ := hs (a, b)
    have e := (Sutured.mfderiv_pair_apply hf hg v).symm.trans hv
    exact ⟨v, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · obtain ⟨a, b⟩ := (p : ℝ × ℝ)
    obtain ⟨v, hva, hvb⟩ := hs a b
    exact ⟨v, (Sutured.mfderiv_pair_apply hf hg v).trans (Prod.ext hva hvb)⟩

/-- Three functions have differential onto space when three values can be prescribed. -/
theorem surjective_mfderiv_triple_iff (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((f y, g y), h y)) x) ↔
      ∀ a b c : ℝ, ∃ v, mvfderiv (𝓡 3) f x v = a ∧ mvfderiv (𝓡 3) g x v = b ∧
        mvfderiv (𝓡 3) h x v = c := by
  refine ⟨fun hs a b c => ?_, fun hs p => ?_⟩
  · obtain ⟨v, hv⟩ := hs ((a, b), c)
    have e := (Sutured.mfderiv_pair_apply (hf.prodMk_space hg) hh v).symm.trans hv
    have e' := (Sutured.mfderiv_pair_apply hf hg v).symm.trans (congrArg Prod.fst e)
    exact ⟨v, congrArg Prod.fst e', congrArg Prod.snd e', congrArg Prod.snd e⟩
  · obtain ⟨⟨a, b⟩, c⟩ := (p : (ℝ × ℝ) × ℝ)
    obtain ⟨v, hva, hvb, hvc⟩ := hs a b c
    exact ⟨v, (Sutured.mfderiv_pair_apply (hf.prodMk_space hg) hh v).trans
      (Prod.ext ((Sutured.mfderiv_pair_apply hf hg v).trans (Prod.ext hva hvb)) hvc)⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- Independence at the points of a compact set where a continuous function is not positive holds
where it is at most a small positive number. -/
theorem exists_pos_surjective_mfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {C : Set N}
    (hC : IsCompact C) {l : N → ℝ} (hl : Continuous l)
    (hreg : ∀ y ∈ C, l y ≤ 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G y)) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y ∈ C, l y ≤ τ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G y) := by
  set U := interior {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G y)}
  have hU : ∀ y, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G y) → y ∈ U := fun y hy =>
    mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv hG hy)
  rcases (C \ U).eq_empty_or_nonempty with he | hne
  · exact Eventually.of_forall fun τ y hy _ =>
      interior_subset (by_contra fun h => (he.le ⟨hy, h⟩ :))
  obtain ⟨z, hz, hmin⟩ := (hC.diff isOpen_interior).exists_isMinOn hne hl.continuousOn
  have hz0 : 0 < l z := lt_of_not_ge fun h => hz.2 (hU z (hreg z hz.1 h))
  filter_upwards [eventually_lt_nhds hz0] with τ hτ y hy hly
  exact interior_subset (by_contra fun h => ((hmin ⟨hy, h⟩ : l z ≤ l y).trans hly).not_gt hτ)

variable [T2Space N] [SigmaCompactSpace N] {f₀ f₁ f₂ : N → ℝ} {C A₁ A₂ : Set N}

/-- A flow raising one function at unit speed near a compact set and keeping two others on closed
sets. -/
theorem exists_flow_keeping (h₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀)
    (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₁) (h₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₂) (hC : IsCompact C)
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hreg : ∀ y ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ y ≠ 0)
    (hreg₁ : ∀ y ∈ C, y ∈ A₁ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (f₀ z, f₁ z)) y))
    (hreg₂ : ∀ y ∈ C, y ∈ A₂ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (f₀ z, f₂ z)) y))
    (hreg₁₂ : ∀ y ∈ C, y ∈ A₁ → y ∈ A₂ → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun z => ((f₀ z, f₁ z), f₂ z)) y)) :
    ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (V : Set N), IsFlowOf Φ X ∧ IsOpen V ∧
      C ⊆ V ∧ ∀ y ∈ V, mvfderiv (𝓡 3) f₀ y (X y) = 1 ∧
        (y ∈ A₁ → mvfderiv (𝓡 3) f₁ y (X y) = 0) ∧ (y ∈ A₂ → mvfderiv (𝓡 3) f₂ y (X y) = 0) := by
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q y := fun hq y => (hq y).mdifferentiableAt (by simp)
  refine exists_flow_mem_of_local hC
    (fun y => {v | mvfderiv (𝓡 3) f₀ y v = 1 ∧ (y ∈ A₁ → mvfderiv (𝓡 3) f₁ y v = 0) ∧
      (y ∈ A₂ → mvfderiv (𝓡 3) f₂ y v = 0)}) (fun y => ?_) fun x hx => ?_
  · intro v hv w hw s t _ _ hst
    simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hv hw ⊢
    exact ⟨by rw [hv.1, hw.1, mul_one, mul_one, hst],
      fun h => by rw [hv.2.1 h, hw.2.1 h, mul_zero, mul_zero, add_zero],
      fun h => by rw [hv.2.2 h, hw.2.2 h, mul_zero, mul_zero, add_zero]⟩
  have hpair : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (f₀ z, q z)) x) →
      ∃ (U : Set N) (Y : (y : N) → TangentSpace (𝓡 3) y), IsOpen U ∧ x ∈ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U ∧
        ∀ y ∈ U, mvfderiv (𝓡 3) f₀ y (Y y) = 1 ∧ mvfderiv (𝓡 3) q y (Y y) = 0 := by
    intro q hq hs
    obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
      (h₀.prodMk_space hq).contMDiffOn (mem_univ x) hs (((1 : ℝ), (0 : ℝ)))
    refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
    have e := (Sutured.mfderiv_pair_apply (hd h₀ y) (hd hq y) (Y y)).symm.trans (hYv y hy)
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  by_cases hx₁ : x ∈ A₁ <;> by_cases hx₂ : x ∈ A₂
  · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
      ((h₀.prodMk_space h₁).prodMk_space h₂).contMDiffOn (mem_univ x) (hreg₁₂ x hx hx₁ hx₂)
      ((((1 : ℝ), (0 : ℝ)), (0 : ℝ)))
    refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
    have e := (Sutured.mfderiv_pair_apply ((hd h₀ y).prodMk_space (hd h₁ y)) (hd h₂ y)
      (Y y)).symm.trans (hYv y hy)
    have e' := (Sutured.mfderiv_pair_apply (hd h₀ y) (hd h₁ y) (Y y)).symm.trans
      (congrArg Prod.fst e)
    exact ⟨congrArg Prod.fst e', fun _ => congrArg Prod.snd e', fun _ => congrArg Prod.snd e⟩
  · obtain ⟨U, Y, hU, hxU, hY, hYv⟩ := hpair h₁ (hreg₁ x hx hx₁)
    exact ⟨U ∩ A₂ᶜ, Y, hU.inter hA₂.isOpen_compl, ⟨hxU, hx₂⟩, hY.mono inter_subset_left,
      fun y hy => ⟨(hYv y hy.1).1, fun _ => (hYv y hy.1).2, fun h => absurd h hy.2⟩⟩
  · obtain ⟨U, Y, hU, hxU, hY, hYv⟩ := hpair h₂ (hreg₂ x hx hx₂)
    exact ⟨U ∩ A₁ᶜ, Y, hU.inter hA₁.isOpen_compl, ⟨hxU, hx₁⟩, hY.mono inter_subset_left,
      fun y hy => ⟨(hYv y hy.1).1, fun h => absurd h hy.2, fun _ => (hYv y hy.1).2⟩⟩
  · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ :=
      exists_local_field_mfderiv_eq_one isOpen_univ h₀.contMDiffOn (mem_univ x) (hreg x hx)
    exact ⟨U ∩ (A₁ᶜ ∩ A₂ᶜ), Y, hU.inter (hA₁.isOpen_compl.inter hA₂.isOpen_compl),
      ⟨hxU, hx₁, hx₂⟩, hY.mono inter_subset_left,
      fun y hy => ⟨hYv y hy.1, fun h => absurd h hy.2.1, fun h => absurd h hy.2.2⟩⟩

end Canon

end
