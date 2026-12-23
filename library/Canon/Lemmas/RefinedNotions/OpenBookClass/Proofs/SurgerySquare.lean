/-
Surgeries on two disjoint tubes of a three-manifold, in both orders.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.Knot.CoreGeneralPosition.Core
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SurgeredSteps

/-!
# Two surgeries in both orders

Surgery on a knot leaves another tube off it as it was. After surgeries on both knots the result
does not depend on the order: the later surgery on one of them is found from the other three.

## Main definition

* `RefinedNotions.IsSurgerySquare`: surgeries on two tubes, in both orders.

## Main results

* `RefinedNotions.IsSurgerySquare.toBase_tube`: the dual tubes of a square.
* `RefinedNotions.exists_carriedTube`: the other tube after surgery.
* `RefinedNotions.exists_isSurgerySquare`: the fourth surgery.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open FloerAnalysis Knot Knot.Tube

variable {X X₁ X₂ Z : BasedThreeManifold} {K C : Link (𝓡 3) X.carrier 1} {T : Tube K} {S : Tube C}
  {C₁ : Link (𝓡 3) X₁.carrier 1} {S₁ : Tube C₁} {K₂ : Link (𝓡 3) X₂.carrier 1} {T₂ : Tube K₂}

/-- **Surgeries on two tubes, in both orders**: the later surgery is along the other tube as it was,
and off the cores the two ways back agree. -/
structure IsSurgerySquare (E₁ : DualTube X X₁ T) (E₂ : DualTube X X₂ S) (E₃ : DualTube X₁ Z S₁)
    (E₄ : DualTube X₂ Z T₂) : Prop where
  toBase_second (p : ℝ × ℂ) : E₁.toBase (S₁ 0 p) = S 0 p
  toBase_first (p : ℝ × ℂ) : E₂.toBase (T₂ 0 p) = T 0 p
  toBase_eq (z : Z.carrier) (h : E₁.toBase (E₃.toBase z) ∉ range (K 0) ∪ range (C 0)) :
    E₂.toBase (E₄.toBase z) = E₁.toBase (E₃.toBase z)

namespace IsSurgerySquare

variable {E₁ : DualTube X X₁ T} {E₂ : DualTube X X₂ S} {E₃ : DualTube X₁ Z S₁}
  {E₄ : DualTube X₂ Z T₂}

/-- The square of two surgeries, read in the other order. -/
theorem symm (Q : IsSurgerySquare E₁ E₂ E₃ E₄) : IsSurgerySquare E₂ E₁ E₄ E₃ where
  toBase_second := Q.toBase_first
  toBase_first := Q.toBase_second
  toBase_eq z h := by
    let z' := E₃.toBase.symm (E₁.toBase.symm (E₂.toBase (E₄.toBase z)))
    have h1 : E₁.toBase (E₃.toBase z') = E₂.toBase (E₄.toBase z) := by simp [z']
    have h2 := Q.toBase_eq z' (by rw [h1, union_comm]; exact h)
    have h3 : z' = z := E₄.toBase.injective (E₂.toBase.injective (h2.trans h1))
    exact h3 ▸ h1

/-- **The fourth dual tube** of a square is the second one as it was. -/
theorem toBase_tube (Q : IsSurgerySquare E₁ E₂ E₃ E₄)
    (hTS : Disjoint (range (T 0)) (range (S 0))) (p : ℝ × ℂ) :
    E₄.toBase (E₃.tube 0 p) = E₂.tube 0 p := by
  have hoff : ∀ p : ℝ × ℂ, p.2 ≠ 0 → E₄.toBase (E₃.tube 0 p) = E₂.tube 0 p := fun p hp => by
    obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp⟩
    have h1 : E₁.toBase (E₃.toBase (E₃.tube 0 (dualPolarMap q))) =
        S 0 (dualPolarMap (dualTurn q)) := by
      rw [E₃.toBase_dualPolarMap, Q.toBase_second]
    refine E₂.toBase.injective ((Q.toBase_eq _ ?_).trans (h1.trans (E₂.toBase_dualPolarMap q).symm))
    rw [h1]
    rintro (⟨t, ht⟩ | h)
    · exact disjoint_left.1 hTS ⟨(t, 0), T.core 0 t⟩ (ht ▸ mem_range_self _)
    · exact Complex.exp_ne_zero _ (S.apply_mem_range_core_iff.1 h)
  obtain ⟨t, w⟩ := p
  by_cases hw : w = 0
  swap
  · exact hoff _ hw
  subst hw
  have hc : Continuous fun w : ℂ => E₃.tube 0 (t, w) := (E₃.tube.continuous 0).comp (by fun_prop)
  have h0 : E₃.tube 0 (t, 0) ∉ range (E₄.knot 0) := fun ⟨s, hs⟩ => by
    obtain ⟨w, hw, hw0⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _
      ((E₄.tube.isOpenMap 0).isOpen_range.preimage hc)
      ⟨0, (s, 0), (E₄.tube.core 0 s).trans hs⟩
    obtain ⟨p, hp⟩ := (E₄.toBase_mem_range_iff _).2 hw
    rw [hoff (t, w) hw0] at hp
    exact disjoint_left.1 hTS ⟨p, (Q.toBase_first p).symm.trans (congrArg E₂.toBase hp)⟩
      ((E₂.toBase_mem_range_iff _).2 (mem_range_self _))
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
    (f := fun w => E₄.toBase (E₃.tube 0 (t, w))) (g := fun w => E₂.tube 0 (t, w)) ?_ ?_
    (eventually_mem_nhdsWithin.mono fun w hw => hoff (t, w) hw)
  · exact ((E₄.contMDiffAt_toBase _ h0).continuousAt.comp (f := fun w : ℂ => E₃.tube 0 (t, w))
      hc.continuousAt).mono_left nhdsWithin_le_nhds
  · exact Continuous.continuousAt ((E₂.tube.continuous 0).comp (by fun_prop)) |>.mono_left
      nhdsWithin_le_nhds

end IsSurgerySquare

/-- **The other tube after surgery.** -/
theorem exists_carriedTube (E : DualTube X X₁ T) (h : Disjoint (range (S 0)) (range (K 0))) :
    ∃ (C₁ : Link (𝓡 3) X₁.carrier 1) (S₁ : Tube C₁), ∀ p, E.toBase (S₁ 0 p) = S 0 p := by
  let f : ℝ × ℂ → X₁.carrier := fun p => E.toBase.symm (S 0 p)
  have hf : ∀ p, E.toBase (f p) = S 0 p := fun p => E.toBase.apply_symm_apply _
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f := fun p =>
    (DualTube.contMDiffAt_symm E (disjoint_left.1 h (mem_range_self p))).comp p (S.contMDiff 0 p)
  have hfd : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p) := fun p => by
    have h1 := S.mfderiv_injective 0 p
    have h2 : f p ∉ range (E.knot 0) := fun h0 =>
      disjoint_left.1 h (mem_range_self p) (hf p ▸ (E.toBase_mem_core_iff _).2 h0)
    rw [show S 0 = E.toBase ∘ f from (funext hf).symm,
      mfderiv_comp p ((E.contMDiffAt_toBase _ h2).mdifferentiableAt (by simp))
        (hfs.mdifferentiable (by simp) p)] at h1
    exact Injective.of_comp h1
  have hfi : ∀ {s t : ℝ} {w w' : ℂ}, f (s, w) = f (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun he =>
    (S.injective ((hf _).symm.trans ((congrArg E.toBase he).trans (hf _)))).2
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ fun t : ℝ => (t, (0 : ℂ)) :=
    contMDiff_id.prodMk contMDiff_const
  let C₁ : Link (𝓡 3) X₁.carrier 1 :=
    { toFun := fun _ t => f (t, 0)
      contMDiff' := fun _ => hfs.comp hc
      periodic' := fun _ t => congrArg E.toBase.symm (S.periodic 0 t 0)
      mfderiv_ne_zero' := fun _ t h0 => by
        have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ fun t : ℝ => (t, (0 : ℂ))) t (1 : ℝ) = 0 :=
          DFunLike.congr_fun h0 (1 : ℝ)
        rw [mfderiv_comp t (hfs.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) t)] at h1
        have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t : ℝ => (t, (0 : ℂ))) t (1 : ℝ) =
          0 := hfd _ (h1.trans (map_zero _).symm)
        rw [mfderiv_prodMk (f := fun t : ℝ => t) mdifferentiableAt_id mdifferentiableAt_const] at h2
        have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) t (1 : ℝ) = 0 := congrArg Prod.fst h2
        rw [show (fun t : ℝ => t) = id from rfl, mfderiv_id] at h3
        exact one_ne_zero (α := ℝ) h3
      injective' := fun i j _ _ he => ⟨Subsingleton.elim i j, (hfi he).2⟩ }
  exact ⟨C₁, { toFun := fun _ => f
               contMDiff' := fun _ => hfs
               periodic' := fun _ t w => congrArg E.toBase.symm (S.periodic 0 t w)
               mfderiv_injective' := fun _ => hfd
               injective' := fun i j _ _ _ _ he => ⟨Subsingleton.elim i j, hfi he⟩
               core' := fun _ _ => rfl }, hf⟩

/-- **The fourth surgery.** Three surgeries of a square give the later one on the second knot. -/
theorem exists_isSurgerySquare (E₁ : DualTube X X₁ T) (E₂ : DualTube X X₂ S) (E₄ : DualTube X₂ Z T₂)
    (hT : ∀ p, E₂.toBase (T₂ 0 p) = T 0 p) (hTS : Disjoint (range (T 0)) (range (S 0)))
    (hw : X.basepoint ∉ range (K 0)) :
    ∃ (C₁ : Link (𝓡 3) X₁.carrier 1) (S₁ : Tube C₁) (E₃ : DualTube X₁ Z S₁),
      IsSurgerySquare E₁ E₂ E₃ E₄ := by
  classical
  have hrange : ∀ {N : BasedThreeManifold} {L : Link (𝓡 3) N.carrier 1} (T : Tube L),
      range (L 0) ⊆ range (T 0) := fun T => by
    rintro _ ⟨t, rfl⟩
    exact ⟨(t, 0), T.core 0 t⟩
  have hKS : Disjoint (range (S 0)) (range (K 0)) := hTS.symm.mono_right (hrange T)
  obtain ⟨C₁, S₁, hS⟩ := exists_carriedTube E₁ hKS
  let β : Z.carrier ≃ X₁.carrier := E₄.toBase.trans (E₂.toBase.trans E₁.toBase.symm)
  have hβ : ∀ z, E₁.toBase (β z) = E₂.toBase (E₄.toBase z) := fun z => E₁.toBase.apply_symm_apply _
  -- the cores
  have hK₂ : ∀ y, E₂.toBase y ∈ range (K 0) ↔ y ∈ range (K₂ 0) := fun y =>
    ⟨fun ⟨t, ht⟩ => ⟨t, E₂.toBase.injective (by rw [← T₂.core, hT, T.core, ht])⟩,
      fun ⟨t, ht⟩ => ⟨t, by rw [← ht, ← T₂.core, hT, T.core]⟩⟩
  have hC₁ : ∀ y, E₁.toBase y ∈ range (C 0) ↔ y ∈ range (C₁ 0) := fun y =>
    ⟨fun ⟨t, ht⟩ => ⟨t, E₁.toBase.injective (by rw [← S₁.core, hS, S.core, ht])⟩,
      fun ⟨t, ht⟩ => ⟨t, by rw [← ht, ← S₁.core, hS, S.core]⟩⟩
  have hcore : ∀ z, β z ∈ range (E₁.knot 0) ↔ z ∈ range (E₄.knot 0) := fun z => by
    rw [← E₁.toBase_mem_core_iff, hβ, hK₂, E₄.toBase_mem_core_iff]
  -- the way back to the first surgery
  let f : Z.carrier → X₁.carrier := fun z =>
    if z ∈ range (E₄.knot 0) then E₄.tube.dualDescend (E₁.tube 0) z else β z
  have hfβ : ∀ z ∉ range (E₄.knot 0), f z = β z := fun z hz => if_neg hz
  have hfT : ∀ p, f (E₄.tube 0 p) = E₁.tube 0 p := fun p => by
    by_cases hp : p.2 = 0
    · exact (if_pos (E₄.tube.apply_mem_range_core_iff.2 hp)).trans
        (E₄.tube.dualDescend_apply (fun t w => E₁.tube.periodic 0 t w) p)
    · obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp⟩
      rw [hfβ _ fun h => hp (E₄.tube.apply_mem_range_core_iff.1 h)]
      exact E₁.toBase.injective (by rw [hβ, E₄.toBase_dualPolarMap, hT, E₁.toBase_dualPolarMap])
  have hfc : ∀ z, f z ∈ range (E₁.knot 0) ↔ z ∈ range (E₄.knot 0) := fun z => by
    by_cases hz : z ∈ range (E₄.knot 0)
    · refine iff_of_true ?_ hz
      obtain ⟨t, rfl⟩ := hz
      rw [← E₄.tube.core 0 t, hfT, E₁.tube.core]
      exact mem_range_self t
    · rw [hfβ z hz, hcore]
  have hbij : Bijective f := by
    refine ⟨fun z z' he => ?_, fun y => ?_⟩
    · by_cases hz : z ∈ range (E₄.knot 0)
      · obtain ⟨t', rfl⟩ := (hfc z').1 (he ▸ (hfc z).2 hz)
        obtain ⟨t, rfl⟩ := hz
        rw [← E₄.tube.core 0 t, ← E₄.tube.core 0 t'] at he ⊢
        rw [hfT, hfT] at he
        exact E₄.tube.apply_eq_iff.2 (E₁.tube.apply_eq_iff.1 he)
      · have hz' : z' ∉ range (E₄.knot 0) := fun h => hz ((hfc z).1 (he ▸ (hfc z').2 h))
        rw [hfβ z hz, hfβ z' hz'] at he
        exact β.injective he
    · by_cases hy : y ∈ range (E₁.knot 0)
      · obtain ⟨t, rfl⟩ := hy
        exact ⟨E₄.tube 0 (t, 0), by rw [hfT, E₁.tube.core]⟩
      · refine ⟨β.symm y, ?_⟩
        rw [hfβ _ fun h => hy ?_, β.apply_symm_apply]
        rwa [← hcore, β.apply_symm_apply] at h
  -- the dual tube of the second knot
  have hE₂K : ∀ p, E₂.tube 0 p ∉ range (K₂ 0) := fun p h => disjoint_right.1 hKS
    ((hK₂ _).2 h) ((E₂.toBase_mem_range_iff _).2 (mem_range_self p))
  obtain ⟨L, V, hV⟩ := exists_carriedTube E₄ (S := E₂.tube) (disjoint_left.2 (by
    rintro _ ⟨p, rfl⟩ h
    exact hE₂K p h))
  have hVK : ∀ p, V 0 p ∉ range (E₄.knot 0) := fun p h =>
    hE₂K p (hV p ▸ (E₄.toBase_mem_core_iff _).2 h)
  have hL : ∀ z, E₄.toBase z ∈ range (E₂.knot 0) ↔ z ∈ range (L 0) := fun z =>
    ⟨fun ⟨t, ht⟩ => ⟨t, E₄.toBase.injective (by rw [← V.core, hV, E₂.tube.core, ht])⟩,
      fun ⟨t, ht⟩ => ⟨t, by rw [← ht, ← V.core, hV, E₂.tube.core]⟩⟩
  have hsm : ∀ z ∉ range (L 0), ContMDiffAt (𝓡 3) (𝓡 3) ∞ f z ∧
      Z.orientation.PreservesAt X₁.orientation f z := fun z hz => by
    by_cases hzK : z ∈ range (E₄.knot 0)
    · obtain ⟨t, rfl⟩ := hzK
      rw [← E₄.tube.core 0 t]
      have h1 : f ∘ E₄.tube 0 = E₁.tube 0 := funext hfT
      have h2 := E₄.tube.isLocalDiffeomorphAt_self 0 (t, 0)
      have h3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (E₄.tube 0 (t, 0)) :=
        h2.contMDiffAt_comp_iff.1 (h1 ▸ (E₁.tube.contMDiff_self 0).contMDiffAt)
      exact ⟨h3, (E₄.preservesOrientation 0 (t, 0)).of_comp_right
        (h1 ▸ E₁.preservesOrientation 0 (t, 0)) (h3.mdifferentiableAt (by simp))
        (h2.contMDiffAt.mdifferentiableAt (by simp))⟩
    · have h1 : E₂.toBase (E₄.toBase z) ∉ range (K 0) := fun h =>
        hzK ((E₄.toBase_mem_core_iff z).1 ((hK₂ _).1 h))
      have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => E₂.toBase (E₄.toBase z)) z :=
        (E₂.contMDiffAt_toBase _ fun h => hz ((hL z).1 h)).comp z (E₄.contMDiffAt_toBase z hzK)
      have h3 : f =ᶠ[𝓝 z] fun z => E₁.toBase.symm (E₂.toBase (E₄.toBase z)) := by
        filter_upwards [(E₄.knot.isCompact_range_component 0).isClosed.isOpen_compl.mem_nhds hzK]
          with y hy using hfβ y hy
      have h4 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f z :=
        ((DualTube.contMDiffAt_symm E₁ h1).comp z h2).congr_of_eventuallyEq h3
      have h5 : f z ∉ range (E₁.knot 0) := fun h => hzK ((hfc z).1 h)
      have h6 : E₁.toBase ∘ f =ᶠ[𝓝 z] E₂.toBase ∘ E₄.toBase := by
        filter_upwards [h3] with y hy
        exact (congrArg E₁.toBase hy).trans (E₁.toBase.apply_symm_apply _)
      have h7 := (E₂.preservesAt_toBase _ fun h => hz ((hL z).1 h)).comp
        (E₄.preservesAt_toBase z hzK)
        ((E₂.contMDiffAt_toBase _ fun h => hz ((hL z).1 h)).mdifferentiableAt (by simp))
        ((E₄.contMDiffAt_toBase z hzK).mdifferentiableAt (by simp))
      exact ⟨h4, (E₁.preservesAt_toBase _ h5).of_comp_left (h7.congr_of_eventuallyEq h6.symm)
        ((E₁.contMDiffAt_toBase _ h5).mdifferentiableAt (by simp))
        (h4.mdifferentiableAt (by simp))⟩
  have hKC : ∀ x ∈ range (K 0), x ∉ range (C 0) := fun x hx h =>
    disjoint_left.1 hKS (hrange S h) hx
  refine ⟨C₁, S₁,
    { knot := L
      tube := V
      preservesOrientation := fun i p => ?_
      toBase := Equiv.ofBijective f hbij
      toBase_dualPolarMap := fun q => ?_
      toBase_mem_core_iff := fun y => ?_
      contMDiffAt_toBase := fun y hy => (hsm y hy).1
      preservesAt_toBase := fun y hy => (hsm y hy).2
      toBase_basepoint := ?_ }, hS, hT, fun z h => ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    have h1 : E₄.toBase ∘ V 0 = E₂.tube 0 := funext hV
    exact (E₄.preservesAt_toBase _ (hVK p)).of_comp_left (h1 ▸ E₂.preservesOrientation 0 p)
      ((E₄.contMDiffAt_toBase _ (hVK p)).mdifferentiableAt (by simp))
      ((V.contMDiff_self 0).contMDiffAt.mdifferentiableAt (by simp))
  · refine E₁.toBase.injective ?_
    change E₁.toBase (f _) = _
    rw [hfβ _ (hVK _), hβ, hV, E₂.toBase_dualPolarMap, hS]
  · change f y ∈ _ ↔ _
    rw [← hC₁]
    by_cases hy : y ∈ range (E₄.knot 0)
    · refine iff_of_false (hKC _ ((E₁.toBase_mem_core_iff _).2 ((hfc y).2 hy))) ?_
      rintro ⟨t, rfl⟩
      exact hVK (t, 0) (V.core 0 t ▸ hy)
    · rw [hfβ y hy, hβ, E₂.toBase_mem_core_iff, hL]
  · change f _ = _
    have h1 : Z.basepoint ∉ range (E₄.knot 0) := fun h => hw (by
      rw [← E₂.toBase_basepoint, ← E₄.toBase_basepoint, hK₂]
      exact (E₄.toBase_mem_core_iff _).2 h)
    refine E₁.toBase.injective ?_
    rw [hfβ _ h1, hβ, E₄.toBase_basepoint, E₂.toBase_basepoint, E₁.toBase_basepoint]
  · change E₂.toBase (E₄.toBase z) = E₁.toBase (f z)
    have h1 : z ∉ range (E₄.knot 0) := fun hz =>
      h (.inl ((E₁.toBase_mem_core_iff _).2 ((hfc z).2 hz)))
    rw [hfβ z h1, hβ]

end RefinedNotions

end
