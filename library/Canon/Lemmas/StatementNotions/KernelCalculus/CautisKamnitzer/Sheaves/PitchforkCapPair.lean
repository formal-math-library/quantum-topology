/-
The pitchforks of the sheaves of caps and crossings.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.PitchforkCap

/-!
# The pitchforks of the sheaves of caps and crossings

For the twisted sheaf at the right of a cap the outer bundle is the product of the steps `i` and
`i + 1` of the longer chains with the dual step `i` of the shorter ones, and so it is for `O_Z` at
the left of the cap one place to the right, by an antisymmetric contraction.  So the second
pitchfork of sheaves holds.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_pitchfork_twistedCrossingSheaf`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain

variable {N n i : ℕ} (hi : i + 1 ≤ n) (hn : n ≤ N) (hN : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- **The twisted sheaf at the right of a cap**: the bundle is the product of steps. -/
theorem nonempty_twisted_conv_cap_pair :
    Nonempty ((((chartDiagram hn d w).prod (chartDiagram hN d w)).derivedTwist d).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (twistedCrossingSheaf d w hN ⟨i + 1, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN ⟨i, by omega⟩ :))) ≅
      pitchforkObject hn hN d w i (pitchforkPairData hi hn hN d w)) := by
  rw [capSheaf, twistedCrossingSheaf]
  let p : Fin (n + 1) := ⟨i, by omega⟩
  let q : Fin (n + 1) := ⟨i + 1, by omega⟩
  refine nonempty_twist_capCross_iso hn hN d w (p := p) (q := q) (by simp [p, q])
    (pitchforkRel_iff_exists hi hN) ((lineData hN d w p.castSucc).pullbackSpan (Map.snd _ _))
    (((dualLineData hN d w q.succ).pullbackSpan (Map.fst _ _)).tensorSpan
      ((lineData hN d w q.castSucc).pullbackSpan (Map.snd _ _)))
    (pitchforkPairData hi hn hN d w) d
    (fun U => (exists_isTrivialisedBy_lineData hN d w p.castSucc U.2).elim
      fun g ⟨φ, η, h⟩ => ⟨_, _, η, h.pullback _⟩)
    (fun U => (exists_isTrivialisedBy_dualLineData hN d w q.succ U.1).elim
      fun g ⟨φ, η, h⟩ => (exists_isTrivialisedBy_lineData hN d w q.castSucc U.2).elim
        fun g' ⟨φ', η', h'⟩ => ⟨_, _, _, (h.pullback _).tensor (h'.pullback _)⟩)
    (exists_isTrivialisedBy_pitchforkPairData hi hn hN d w) ?_
  refine nonempty_twist_restrictToComposite_iso hn hN hN d w (isClosedRelation_cap p hN)
    (isClosedRelation_crossing q) (hasComponents_capIdeal hn hN d w p)
    (hasComponents_crossingLocus hN d w q) _ _ d (fun C _ => middleShiftMap C)
    (fun C C' _ _ g v => funext fun s => congrFun (shift_comp g _) s.2)
    (fun U v k hv s => by
      convert shift_mem_piece_dual (k := k - torusWeight d w s.1.1 - torusWeight d w s.1.2) d w
        (v := fun t => v (s.1.1, t, s.1.2)) (fun t => by
          convert hv (s.1.1, t, s.1.2) using 2
          show k - torusWeight d w s.1.1 - torusWeight d w s.1.2 - -torusWeight d w t =
            k - (torusWeight d w s.1.1 + (-torusWeight d w t + torusWeight d w s.1.2))
          ring) s.2 using 2
      show k + d - (torusWeight d w s.1.1 + torusWeight d w s.1.2 + -torusWeight d w s.2) =
        k - torusWeight d w s.1.1 - torusWeight d w s.1.2 + d - -torusWeight d w s.2
      · ring
      · rfl) fun U => ?_
  obtain ⟨c₀, e₀, η₀, hL₀, he₀, hc₀⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i < n + 2 by omega)
  obtain ⟨c₂, e₂, η₂, hL₂, he₂, hc₂⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i + 2 < n + 2 by omega)
  obtain ⟨d₀, f₀, μ₀, hK₀, hf₀, hd₀⟩ := exists_isStepBasis_homogeneous hN d w U.2.2
    (show i < n + 2 by omega)
  obtain ⟨d₁, f₁, μ₁, hK₁, hf₁, hd₁⟩ := exists_isStepBasis_homogeneous hN d w U.2.2
    (show i + 1 < n + 2 by omega)
  obtain ⟨cM, eM, ν, hM, heM, hcM⟩ := exists_isStepBasis_homogeneous hn d w U.2.1
    (show i < n by omega)
  refine ⟨_, _, _, _, _, _,
    (((isTrivialisedBy_lineData hN d w (k := p.castSucc) hL₀ he₀ hc₀).pullback _).pullback _).tensor
      ((((isTrivialisedBy_dualLineData hN d w (k := q.succ) hL₂ he₂ hc₂).pullback _).tensor
        ((isTrivialisedBy_lineData hN d w (k := q.castSucc) hK₁ hf₁ hd₁).pullback _)).pullback _),
    ((((isTrivialisedBy_lineData hN d w (k := ⟨i, by omega⟩) hK₀ hf₀ hd₀).pullback _).tensor
      ((isTrivialisedBy_lineData hN d w (k := ⟨i + 1, by omega⟩) hK₁ hf₁ hd₁).pullback _)).tensor
      ((isTrivialisedBy_dualLineData hn d w (k := ⟨i, by omega⟩) hM heM hcM).pullback
        _)).pullback _,
    fun C _ θ h₁ h₂ => ?_⟩
  have e₀' := h₂ i (by omega) (by dsimp only [q]; omega)
  have e₁' := h₂ (i + 1) (by omega) (by dsimp only [q]; omega)
  refine ⟨_, _, _, _,
    (isSeenAs_midOf₁ d w hn hN hN θ (isSeenAs_lineData hN d w _ p.castSucc)).tensor
      (Subquotient.IsSeenAs.tensor_pullback _
        (isSeenAs_midOf₂ d w hn hN hN θ (isSeenAs_dualLineData hN d w _ q.succ))
        (isSeenAs_lastOf₂ d w hn hN hN θ (isSeenAs_lineData hN d w _ q.castSucc))),
    Subquotient.IsSeenAs.tensor_pullback _ (Subquotient.IsSeenAs.tensor_pullback _
      (isSeenAs_lastOuter d w hn hN hN θ (isSeenAs_lineData hN d w _ ⟨i, by omega⟩))
      (isSeenAs_lastOuter d w hn hN hN θ (isSeenAs_lineData hN d w _ ⟨i + 1, by omega⟩)))
      (isSeenAs_firstOuter d w hn hN hN θ (isSeenAs_dualLineData hn d w _ ⟨i, by omega⟩)),
    Subquotient.productSubmodule_le_comap_left fun a ha =>
      Subquotient.productSubmodule_le_comap fun c hcm b hbm => ?_,
    sup_le (Subquotient.productSubmodule_le_comap_left fun a ha =>
      Subquotient.productSubmodule_le_comap fun c hcm b hbm => ?_)
      (Subquotient.productSubmodule_le_comap_left fun a ha => sup_le
        (Subquotient.productSubmodule_le_comap fun c hcm b hbm => ?_)
        (Subquotient.productSubmodule_le_comap fun c hcm b hbm => ?_)), ?_⟩
  all_goals try show middleShiftMap C (fun p => a p.1 * (c p.2.1 * b p.2.2)) ∈ _
  all_goals try rw [middleShiftMap_mul]
  · exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨a, e₁' ▸ ha, b, hbm, rfl⟩, _,
      annihilator_shift (by omega) (by omega) (h₁.2 i le_rfl (by omega)) hcm, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, Submodule.mem_sup_left
      (Submodule.subset_span ⟨a, e₀' ▸ ha, b, hbm, rfl⟩), _,
      annihilator_shift (by omega) (by omega) (h₁.2 i le_rfl (by omega)) hcm, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, Submodule.subset_span
      ⟨a, e₁' ▸ ha, b, hbm, rfl⟩, _,
      annihilator_shift (by omega) (by omega) (h₁.2 (i + 1) (show i ≤ i + 1 by omega) hi) hcm, rfl⟩)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, Submodule.mem_sup_right
      (Submodule.subset_span ⟨a, e₁' ▸ ha, b, hbm, rfl⟩), _,
      annihilator_shift (by omega) (by omega) (h₁.2 i le_rfl (by omega)) hcm, rfl⟩)
  · refine (congrArg IsUnit ?_).mpr (isUnit_dot_middleShiftMap hi hN h₁ h₂
      (hM.map (firstPoint d w hn hN hN θ)) (hL₀.map (midPoint d w hn hN hN θ))
      (hL₂.map (midPoint d w hn hN hN θ)) (hK₀.map (lastPoint d w hn hN hN θ))
      (hK₁.map (lastPoint d w hn hN hN θ)))
    refine congrArg₂ (fun u v => u ⬝ᵥ middleShiftMap C v) (funext fun t => ?_) (funext fun t => ?_)
    · show θ ((Map.snd _ _).app U (_ * _ * _)) = _
      simp only [map_mul]
      rfl
    · show θ (_ * _) = _
      rw [map_mul]
      refine congrArg₂ (· * ·) (RingHom.congr_fun (comp_proj₁₂_snd d w hn hN hN θ) (e₀ t.1)) ?_
      refine (map_comp_mul _ _ _ _ _).trans ?_
      exact congrArg₂ (· * ·) (RingHom.congr_fun (comp_proj₂₃_fst d w hn hN hN θ) (c₂ t.2.1))
        (RingHom.congr_fun (comp_proj₂₃_snd d w hn hN hN θ) (f₁ t.2.2))

/-- **The sheaf `O_Z` at the left of a cap**: the product of steps contracts to the bundle. -/
theorem nonempty_crossing_conv_cap_pair :
    Nonempty ((((chartDiagram hn d w).prod (chartDiagram hN d w)).derivedTwist 0).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (crossingSheaf d w hN ⟨i, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN ⟨i + 1, by omega⟩ :))) ≅
      pitchforkObject hn hN d w i (pitchforkPairData hi hn hN d w)) := by
  rw [capSheaf, crossingSheaf]
  let p : Fin (n + 1) := ⟨i + 1, by omega⟩
  let q : Fin (n + 1) := ⟨i, by omega⟩
  refine nonempty_twist_capCross_iso hn hN d w (p := p) (q := q) (by simp [p, q])
    (pitchforkRel_iff_exists_succ hi hN) ((lineData hN d w p.castSucc).pullbackSpan (Map.snd _ _))
    (Subquotient.unit _) (pitchforkPairData hi hn hN d w) 0
    (fun U => (exists_isTrivialisedBy_lineData hN d w p.castSucc U.2).elim
      fun g ⟨φ, η, h⟩ => ⟨_, _, η, h.pullback _⟩)
    (fun U => ⟨_, _, 0, Subquotient.isTrivialisedBy_unit U⟩)
    (exists_isTrivialisedBy_pitchforkPairData hi hn hN d w) ?_
  refine (nonempty_twist_restrictToComposite_iso hn hN hN d w (isClosedRelation_cap p hN)
    (isClosedRelation_crossing q) (hasComponents_capIdeal hn hN d w p)
    (hasComponents_crossingLocus hN d w q) _ _ 0 (fun C _ => contractMap C)
    (fun C C' _ _ g v => funext fun z => by simp [contractMap, LinearMap.funLeft])
    (fun U v k hv x => by
      simp only [contractMap, LinearMap.coe_sum, Finset.sum_apply]
      refine Submodule.sum_mem _ fun y _ => sub_mem ?_ ?_
      · convert hv ((y, x.1), y) using 2
        show k + 0 - (torusWeight d w x.1 + 0) =
          k - (torusWeight d w y + torusWeight d w x.1 + -torusWeight d w y)
        · ring
        · rfl
      · convert hv ((x.1, y), y) using 2
        show k + 0 - (torusWeight d w x.1 + 0) =
          k - (torusWeight d w x.1 + torusWeight d w y + -torusWeight d w y)
        · ring
        · rfl) fun U => ?_).map fun e =>
    ((GradedRingDiagram.twist _ 0).mapIso e.symm) ≪≫ twistTwistIso _ (by simp)
  obtain ⟨c₁, e₁, η₁, hL₁, he₁, hc₁⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i + 1 < n + 2 by omega)
  obtain ⟨d₀, f₀, μ₀, hK₀, hf₀, hd₀⟩ := exists_isStepBasis_homogeneous hN d w U.2.2
    (show i < n + 2 by omega)
  obtain ⟨d₁, f₁, μ₁, hK₁, hf₁, hd₁⟩ := exists_isStepBasis_homogeneous hN d w U.2.2
    (show i + 1 < n + 2 by omega)
  obtain ⟨cM, eM, ν, hM, heM, hcM⟩ := exists_isStepBasis_homogeneous hn d w U.2.1
    (show i < n by omega)
  refine ⟨_, _, _, _, _, _,
    ((((isTrivialisedBy_lineData hN d w (k := ⟨i, by omega⟩) hK₀ hf₀ hd₀).pullback _).tensor
      ((isTrivialisedBy_lineData hN d w (k := ⟨i + 1, by omega⟩) hK₁ hf₁ hd₁).pullback _)).tensor
      ((isTrivialisedBy_dualLineData hn d w (k := ⟨i, by omega⟩) hM heM hcM).pullback
        _)).pullback _,
    (((isTrivialisedBy_lineData hN d w (k := p.castSucc) hL₁ he₁ hc₁).pullback _).pullback _).tensor
      ((Subquotient.isTrivialisedBy_unit _).pullback _),
    fun C _ θ h₁ h₂ => ?_⟩
  let M := firstPoint d w hn hN hN θ
  let L := midPoint d w hn hN hN θ
  let K := lastPoint d w hn hN hN θ
  refine ⟨_, _, _, _,
    Subquotient.IsSeenAs.tensor_pullback _ (Subquotient.IsSeenAs.tensor_pullback _
      (isSeenAs_lastOuter d w hn hN hN θ (isSeenAs_lineData hN d w _ ⟨i, by omega⟩))
      (isSeenAs_lastOuter d w hn hN hN θ (isSeenAs_lineData hN d w _ ⟨i + 1, by omega⟩)))
      (isSeenAs_firstOuter d w hn hN hN θ (isSeenAs_dualLineData hn d w _ ⟨i, by omega⟩)),
    (isSeenAs_midOf₁ d w hn hN hN θ (isSeenAs_lineData hN d w _ p.castSucc)).tensor
      ((Subquotient.isSeenAs_unit _).pullback _),
    Subquotient.productSubmodule_le_comap_right fun c hcm =>
      Subquotient.productSubmodule_le_comap fun a ha b hbm => ?_,
    sup_le (Subquotient.productSubmodule_le_comap_right fun c hcm => sup_le
        (Subquotient.productSubmodule_le_comap fun a ha b hbm => ?_)
        (Subquotient.productSubmodule_le_comap fun a ha b hbm => ?_))
      (Subquotient.productSubmodule_le_comap_right fun c hcm =>
        Subquotient.productSubmodule_le_comap fun a ha b hbm => ?_), ?_⟩
  all_goals try show contractMap C (fun p => a p.1.1 * b p.1.2 * c p.2) ∈ _
  all_goals try rw [contractMap_mul]
  · exact mem_productSubmodule_unit C (contract_mem_member hi h₂ ha hbm)
  · exact Submodule.mem_sup_left
      (mem_productSubmodule_unit C (contract_mem_of_member hi h₁ h₂ hcm ha))
  · exact Submodule.mem_sup_left
      (mem_productSubmodule_unit C (contract_mem_of_step hi h₁ h₂ (hK₀.map K) hcm ha hbm))
  · exact Submodule.mem_sup_left
      (mem_productSubmodule_unit C (contract_mem_of_annihilator hi h₁ h₂ (hL₁.map L) hcm ha hbm))
  · refine (congrArg IsUnit ?_).mpr (isUnit_dot_contractMap hi h₁ h₂ (hM.map M) (hL₁.map L)
      (hK₀.map K) (hK₁.map K))
    refine congrArg₂ (fun u v => u ⬝ᵥ contractMap C v) (funext fun t => ?_) (funext fun t => ?_)
    · show θ (_ * _) = _
      rw [map_mul]
      exact congrArg₂ (· * ·) (RingHom.congr_fun (comp_proj₁₂_snd d w hn hN hN θ) (c₁ t.1))
        (map_comp_one _ _ _)
    · show θ ((Map.snd _ _).app U (_ * _ * _)) = _
      simp only [map_mul]
      rfl

/-- **The pitchfork of a cap and the twisted sheaf on its right.** -/
theorem nonempty_pitchfork_twistedCrossingSheaf :
    Nonempty ((((chartDiagram hn d w).prod (chartDiagram hN d w)).derivedTwist d).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
          (twistedCrossingSheaf d w hN ⟨i + 1, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN ⟨i, by omega⟩ :))) ≅
      kernelComp ((DerivedCategory.singleFunctor _ 0).obj
        (crossingSheaf d w hN ⟨i, by omega⟩ :))
        ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN ⟨i + 1, by omega⟩ :))) :=
  ⟨(nonempty_twisted_conv_cap_pair hi hn hN d w).some ≪≫
    (nonempty_crossing_conv_cap_pair hi hn hN d w).some.symm ≪≫ (derivedTwistZeroIso _).app _⟩

end KernelCalculus.CautisKamnitzer

end
