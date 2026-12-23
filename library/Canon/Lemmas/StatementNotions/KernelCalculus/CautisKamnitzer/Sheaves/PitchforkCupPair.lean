/-
The pitchforks of the sheaves of crossings and cups.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.PitchforkCup

/-!
# The pitchforks of the sheaves of crossings and cups

For the twisted sheaf at the left of a cup the outer bundle is the product of the dual steps
`i + 1` and `i + 2` of the longer chains with the step `i` of the shorter ones, and so it is, with
a twist, for `O_Z` at the right of the cup one place to the left, by an antisymmetric contraction.
So the second pitchfork of sheaves holds.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_pitchforkCup_twistedCrossingSheaf`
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

/-- The dual steps `i + 1` and `i + 2` of the longer chains times the step `i` of the shorter. -/
@[reducible] def pitchforkDualPairData :
    ((chartDiagram hN d w).prod (chartDiagram hn d w)).Subquotient
      (((Fin 2 × Fin N) × (Fin 2 × Fin N)) × (Fin 2 × Fin N)) :=
  (((dualLineData hN d w ⟨i + 1, by omega⟩).pullbackSpan (Map.fst _ _)).tensorSpan
    ((dualLineData hN d w ⟨i + 2, by omega⟩).pullbackSpan (Map.fst _ _))).tensorSpan
      ((lineData hn d w ⟨i, by omega⟩).pullbackSpan (Map.snd _ _))

/-- The outer product of dual steps is trivialised on every intersection of charts. -/
theorem exists_isTrivialisedBy_pitchforkDualPairData (V : ChartSet (n + 2) × ChartSet n) :
    ∃ g φ η, (pitchforkDualPairData hi hn hN d w).IsTrivialisedBy V g φ η := by
  obtain ⟨g, φ, η, h⟩ := exists_isTrivialisedBy_dualLineData hN d w ⟨i + 1, by omega⟩ V.1
  obtain ⟨g', φ', η', h'⟩ := exists_isTrivialisedBy_dualLineData hN d w ⟨i + 2, by omega⟩ V.1
  obtain ⟨g'', φ'', η'', h''⟩ := exists_isTrivialisedBy_lineData hn d w ⟨i, by omega⟩ V.2
  exact ⟨_, _, _, ((h.pullback _).tensor (h'.pullback _)).tensor (h''.pullback _)⟩

/-- **The twisted sheaf at the left of a cup**: the bundle is the product of steps. -/
theorem nonempty_twisted_conv_cup_pair :
    Nonempty ((((chartDiagram hN d w).prod (chartDiagram hn d w)).derivedTwist 0).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (cupSheaf hn d w hN ⟨i + 1, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj
            (twistedCrossingSheaf d w hN ⟨i, by omega⟩ :))) ≅
      pitchforkCupObject hn hN d w i (pitchforkDualPairData hi hn hN d w)) := by
  rw [cupSheaf, twistedCrossingSheaf]
  let p : Fin (n + 1) := ⟨i + 1, by omega⟩
  let q : Fin (n + 1) := ⟨i, by omega⟩
  refine nonempty_twist_crossCup_iso hn hN d w (i := i) (p := p) (q := q) (by simp [p, q])
    (pitchforkRel_iff_exists_succ hi hN)
    (((dualLineData hN d w q.succ).pullbackSpan (Map.fst _ _)).tensorSpan
      ((lineData hN d w q.castSucc).pullbackSpan (Map.snd _ _)))
    ((dualLineData hN d w p.succ).pullbackSpan (Map.fst _ _)) (pitchforkDualPairData hi hn hN d w) 0
    (fun U => (exists_isTrivialisedBy_dualLineData hN d w q.succ U.1).elim
      fun g ⟨φ, η, h⟩ => (exists_isTrivialisedBy_lineData hN d w q.castSucc U.2).elim
        fun g' ⟨φ', η', h'⟩ => ⟨_, _, _, (h.pullback _).tensor (h'.pullback _)⟩)
    (fun U => (exists_isTrivialisedBy_dualLineData hN d w p.succ U.1).elim
      fun g ⟨φ, η, h⟩ => ⟨_, _, η, h.pullback _⟩)
    (exists_isTrivialisedBy_pitchforkDualPairData hi hn hN d w) ?_
  refine nonempty_twist_restrictToComposite_iso hN hN hn d w (isClosedRelation_crossing q)
    (isClosedRelation_cup p hN) (hasComponents_crossingLocus hN d w q)
    (hasComponents_cupIdeal hn hN d w p) _ _ 0 (fun C _ => swapLastMap C)
    (fun _ _ _ _ _ _ => rfl)
    (fun U v k hv s => by
      convert hv ((s.1.1, s.2), s.1.2) using 2
      show k + 0 - (-torusWeight d w s.1.1 + -torusWeight d w s.1.2 + torusWeight d w s.2) =
        k - (-torusWeight d w s.1.1 + torusWeight d w s.2 + -torusWeight d w s.1.2)
      · ring
      · rfl) fun U => ?_
  obtain ⟨c₀, e₀, η₀, hL₀, he₀, hc₀⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i < n + 2 by omega)
  obtain ⟨c₂, e₂, η₂, hL₂, he₂, hc₂⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i + 2 < n + 2 by omega)
  obtain ⟨d₁, f₁, μ₁, hK₁, hf₁, hd₁⟩ := exists_isStepBasis_homogeneous hN d w U.2.1
    (show i + 1 < n + 2 by omega)
  obtain ⟨d₂, f₂, μ₂, hK₂, hf₂, hd₂⟩ := exists_isStepBasis_homogeneous hN d w U.2.1
    (show i + 2 < n + 2 by omega)
  obtain ⟨cM, eM, ν, hM, heM, hcM⟩ := exists_isStepBasis_homogeneous hn d w U.2.2
    (show i < n by omega)
  refine ⟨_, _, _, _, _, _,
    ((((isTrivialisedBy_dualLineData hN d w (k := q.succ) hK₁ hf₁ hd₁).pullback _).tensor
      ((isTrivialisedBy_lineData hN d w (k := q.castSucc) hL₀ he₀ hc₀).pullback _)).pullback
        _).tensor
      (((isTrivialisedBy_dualLineData hN d w (k := p.succ) hL₂ he₂ hc₂).pullback _).pullback _),
    ((((isTrivialisedBy_dualLineData hN d w (k := ⟨i + 1, by omega⟩) hK₁ hf₁ hd₁).pullback _).tensor
      ((isTrivialisedBy_dualLineData hN d w (k := ⟨i + 2, by omega⟩) hK₂ hf₂ hd₂).pullback
        _)).tensor
      ((isTrivialisedBy_lineData hn d w (k := ⟨i, by omega⟩) hM heM hcM).pullback _)).pullback _,
    fun C _ θ h₁ h₂ => ?_⟩
  have e₂' := h₁ (i + 2) (by omega) (by dsimp only [q]; omega)
  have e₃' := h₁ (i + 2 + 1) (by omega) (by dsimp only [q]; omega)
  refine ⟨_, _, _, _,
    (Subquotient.IsSeenAs.tensor_pullback _
        (isSeenAs_firstOf₁ d w hN hN hn θ (isSeenAs_dualLineData hN d w _ q.succ))
        (isSeenAs_midOf₁ d w hN hN hn θ (isSeenAs_lineData hN d w _ q.castSucc))).tensor
      (isSeenAs_midOf₂ d w hN hN hn θ (isSeenAs_dualLineData hN d w _ p.succ)),
    Subquotient.IsSeenAs.tensor_pullback _ (Subquotient.IsSeenAs.tensor_pullback _
      (isSeenAs_firstOuter d w hN hN hn θ (isSeenAs_dualLineData hN d w _ ⟨i + 1, by omega⟩))
      (isSeenAs_firstOuter d w hN hN hn θ (isSeenAs_dualLineData hN d w _ ⟨i + 2, by omega⟩)))
      (isSeenAs_lastOuter d w hN hN hn θ (isSeenAs_lineData hn d w _ ⟨i, by omega⟩)),
    Subquotient.productSubmodule_le_comap_right fun x hx =>
      Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_,
    sup_le (Subquotient.productSubmodule_le_comap_right fun x hx => sup_le
        (Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_)
        (Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_))
      (Subquotient.productSubmodule_le_comap_right fun x hx =>
        Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_), ?_⟩
  all_goals try show swapLastMap C (fun p => a p.1.1 * b p.1.2 * x p.2) ∈ _
  all_goals try rw [swapLastMap_mul]
  · exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨a, ha, x, e₂'.symm ▸ hx, rfl⟩, b,
      h₂.1 (i + 1) le_rfl ▸ hb₀, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, Submodule.mem_sup_left
      (Submodule.subset_span ⟨a, ha, x, e₂'.symm ▸ hx, rfl⟩), b,
      h₂.1 (i + 1) le_rfl ▸ hb₀, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, Submodule.subset_span
      ⟨a, ha, x, e₂'.symm ▸ hx, rfl⟩, b, h₂.1 i (show i ≤ i + 1 by omega) ▸ hb₀, rfl⟩)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, Submodule.mem_sup_right
      (Submodule.subset_span ⟨a, ha, x, e₃'.symm ▸ hx, rfl⟩), b,
      h₂.1 (i + 1) le_rfl ▸ hb₀, rfl⟩)
  · refine (congrArg IsUnit ?_).mpr (isUnit_dot_swapLastMap hi h₂ h₁.symm
      (hM.map (lastPoint d w hN hN hn θ)) (hL₀.map (midPoint d w hN hN hn θ))
      (hL₂.map (midPoint d w hN hN hn θ)) (hK₁.map (firstPoint d w hN hN hn θ))
      (hK₂.map (firstPoint d w hN hN hn θ)))
    refine congrArg₂ (fun u v => u ⬝ᵥ swapLastMap C v) (funext fun t => ?_) (funext fun t => ?_)
    · show θ ((Map.snd _ _).app U (_ * _ * _)) = _
      simp only [map_mul]
      rfl
    · show θ (_ * _) = _
      rw [map_mul]
      refine congrArg₂ (· * ·) ?_ (RingHom.congr_fun (comp_proj₂₃_fst d w hN hN hn θ) (c₂ t.2))
      refine (map_comp_mul _ _ _ _ _).trans ?_
      exact congrArg₂ (· * ·) (RingHom.congr_fun (comp_proj₁₂_fst d w hN hN hn θ) (d₁ t.1.1))
        (RingHom.congr_fun (comp_proj₁₂_snd d w hN hN hn θ) (e₀ t.1.2))

/-- **The sheaf `O_Z` at the right of a cup**: the product of steps contracts to the bundle. -/
theorem nonempty_crossing_conv_cup_pair :
    Nonempty ((((chartDiagram hN d w).prod (chartDiagram hn d w)).derivedTwist (-d)).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (cupSheaf hn d w hN ⟨i, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj (crossingSheaf d w hN ⟨i + 1, by omega⟩ :))) ≅
      pitchforkCupObject hn hN d w i (pitchforkDualPairData hi hn hN d w)) := by
  rw [cupSheaf, crossingSheaf]
  let p : Fin (n + 1) := ⟨i, by omega⟩
  let q : Fin (n + 1) := ⟨i + 1, by omega⟩
  refine nonempty_twist_crossCup_iso hn hN d w (i := i) (p := p) (q := q) (by simp [p, q])
    (pitchforkRel_iff_exists hi hN) (Subquotient.unit _)
    ((dualLineData hN d w p.succ).pullbackSpan (Map.fst _ _))
    (pitchforkDualPairData hi hn hN d w) (-d)
    (fun U => ⟨_, _, 0, Subquotient.isTrivialisedBy_unit U⟩)
    (fun U => (exists_isTrivialisedBy_dualLineData hN d w p.succ U.1).elim
      fun g ⟨φ, η, h⟩ => ⟨_, _, η, h.pullback _⟩)
    (exists_isTrivialisedBy_pitchforkDualPairData hi hn hN d w) ?_
  refine (nonempty_twist_restrictToComposite_iso hN hN hn d w (isClosedRelation_crossing q)
    (isClosedRelation_cup p hN) (hasComponents_crossingLocus hN d w q)
    (hasComponents_cupIdeal hn hN d w p) _ _ d (fun C _ => contractUpMap C)
    (fun C C' _ _ g v => funext fun s => by
      simp only [contractUpMap, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine (congrFun (comp_shiftUp g _) y).trans (congrArg (fun u => shiftUp C' N u y) ?_)
      exact funext fun t => map_sub g _ _)
    (fun U v k hv s => by
      simp only [contractUpMap, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply]
      refine Submodule.sum_mem _ fun y _ => ?_
      convert shiftUp_mem_piece (k := k + torusWeight d w s.2 + torusWeight d w y) d w
        (fun t => ?_) y using 2
      · show k + d - (0 + -torusWeight d w s.2) =
          k + torusWeight d w s.2 + torusWeight d w y + d - torusWeight d w y
        ring
      · refine sub_mem ?_ ?_
        · convert hv ((s.2, y), t) using 2
          show k + torusWeight d w s.2 + torusWeight d w y - torusWeight d w t =
            k - (-torusWeight d w s.2 + -torusWeight d w y + torusWeight d w t)
          · ring
          · rfl
        · convert hv ((y, s.2), t) using 2
          show k + torusWeight d w s.2 + torusWeight d w y - torusWeight d w t =
            k - (-torusWeight d w y + -torusWeight d w s.2 + torusWeight d w t)
          · ring
          · rfl) fun U => ?_).map fun e =>
    ((GradedRingDiagram.twist _ (-d)).mapIso e.symm) ≪≫ twistTwistIso _ (by simp)
  obtain ⟨c₁, e₁, η₁, hL₁, he₁, hc₁⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i + 1 < n + 2 by omega)
  obtain ⟨c₂, e₂, η₂, hL₂, he₂, hc₂⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i + 2 < n + 2 by omega)
  obtain ⟨d₁, f₁, μ₁, hK₁, hf₁, hd₁⟩ := exists_isStepBasis_homogeneous hN d w U.2.1
    (show i + 1 < n + 2 by omega)
  obtain ⟨d₂, f₂, μ₂, hK₂, hf₂, hd₂⟩ := exists_isStepBasis_homogeneous hN d w U.2.1
    (show i + 2 < n + 2 by omega)
  obtain ⟨cM, eM, ν, hM, heM, hcM⟩ := exists_isStepBasis_homogeneous hn d w U.2.2
    (show i < n by omega)
  refine ⟨_, _, _, _, _, _,
    ((((isTrivialisedBy_dualLineData hN d w (k := ⟨i + 1, by omega⟩) hK₁ hf₁ hd₁).pullback _).tensor
      ((isTrivialisedBy_dualLineData hN d w (k := ⟨i + 2, by omega⟩) hK₂ hf₂ hd₂).pullback
        _)).tensor
      ((isTrivialisedBy_lineData hn d w (k := ⟨i, by omega⟩) hM heM hcM).pullback _)).pullback _,
    ((Subquotient.isTrivialisedBy_unit _).pullback _).tensor
      (((isTrivialisedBy_dualLineData hN d w (k := p.succ) hL₁ he₁ hc₁).pullback _).pullback _),
    fun C _ θ h₁ h₂ => ?_⟩
  refine ⟨_, _, _, _,
    Subquotient.IsSeenAs.tensor_pullback _ (Subquotient.IsSeenAs.tensor_pullback _
      (isSeenAs_firstOuter d w hN hN hn θ (isSeenAs_dualLineData hN d w _ ⟨i + 1, by omega⟩))
      (isSeenAs_firstOuter d w hN hN hn θ (isSeenAs_dualLineData hN d w _ ⟨i + 2, by omega⟩)))
      (isSeenAs_lastOuter d w hN hN hn θ (isSeenAs_lineData hn d w _ ⟨i, by omega⟩)),
    ((Subquotient.isSeenAs_unit _).pullback _).tensor
      (isSeenAs_midOf₂ d w hN hN hn θ (isSeenAs_dualLineData hN d w _ p.succ)),
    Subquotient.productSubmodule_le_comap_right fun x hx =>
      Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_,
    sup_le (Subquotient.productSubmodule_le_comap_right fun x hx => sup_le
        (Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_)
        (Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_))
      (Subquotient.productSubmodule_le_comap_right fun x hx =>
        Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_), ?_⟩
  all_goals try show contractUpMap C (fun p => a p.1.1 * b p.1.2 * x p.2) ∈ _
  all_goals try rw [contractUpMap_mul]
  · exact mem_productSubmodule_unit_left C (contractUp_mem hi h₁.symm ha hb₀)
  · exact Submodule.mem_sup_right (mem_productSubmodule_unit_left C
      (contractUp_mem_den_of_step hi hN h₂ h₁.symm (hK₂.map _) ha hb₀ hx))
  · exact Submodule.mem_sup_right (mem_productSubmodule_unit_left C
      (contractUp_mem_den_of_annihilator hi hN h₂ h₁.symm hb₀ hx))
  · exact Submodule.mem_sup_right (mem_productSubmodule_unit_left C
      (contractUp_mem_den_of_member hi hN h₂ h₁.symm (hL₁.map _) ha hb₀ hx))
  · refine (congrArg IsUnit ?_).mpr (isUnit_dot_contractUpMap hi hN h₂ h₁.symm
      (hM.map (lastPoint d w hN hN hn θ)) (hL₁.map (midPoint d w hN hN hn θ))
      (hL₂.map (midPoint d w hN hN hn θ)) (hK₁.map (firstPoint d w hN hN hn θ))
      (hK₂.map (firstPoint d w hN hN hn θ)))
    refine congrArg₂ (fun u v => u ⬝ᵥ contractUpMap C v) (funext fun t => ?_) (funext fun t => ?_)
    · show θ (_ * _) = _
      rw [map_mul]
      exact congrArg₂ (· * ·) (map_comp_one _ _ _)
        (RingHom.congr_fun (comp_proj₂₃_fst d w hN hN hn θ) (e₁ t.2))
    · show θ ((Map.snd _ _).app U (_ * _ * _)) = _
      simp only [map_mul]
      rfl

/-- **The pitchfork of a cup and the twisted sheaf on its left.** -/
theorem nonempty_pitchforkCup_twistedCrossingSheaf :
    Nonempty (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
        (cupSheaf hn d w hN ⟨i + 1, by omega⟩ :))
        ((DerivedCategory.singleFunctor _ 0).obj
          (twistedCrossingSheaf d w hN ⟨i, by omega⟩ :)) ≅
      (((chartDiagram hN d w).prod (chartDiagram hn d w)).derivedTwist (-d)).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
          (cupSheaf hn d w hN ⟨i, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj
            (crossingSheaf d w hN ⟨i + 1, by omega⟩ :)))) :=
  ⟨(derivedTwistZeroIso _).symm.app _ ≪≫ (nonempty_twisted_conv_cup_pair hi hn hN d w).some ≪≫
    (nonempty_crossing_conv_cup_pair hi hn hN d w).some.symm⟩

end KernelCalculus.CautisKamnitzer

end
