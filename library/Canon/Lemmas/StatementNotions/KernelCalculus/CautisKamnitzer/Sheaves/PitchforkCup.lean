/-
The step of a pitchfork of the sheaves of a crossing and a cup.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Loci.PitchforkCupSteps
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.PitchforkCap

/-!
# The step of a pitchfork of the sheaves of a crossing and a cup

A crossing followed by a cup next to it is the correspondence of the pitchfork, the longer chain in
the first factor.  For `O_Z` on the left of the cup and for the twisted sheaf on its right the
bundles become the dual step `i + 2` of the longer chains.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_crossing_conv_cup_step`,
  `CautisKamnitzer.nonempty_twisted_conv_cup_step`
* `KernelCalculus.CautisKamnitzer.nonempty_pitchforkCup_crossingSheaf`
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

/-- The dual step `i + 2` of the longer chains, on the outer factors of a pitchfork of cups. -/
@[reducible] def pitchforkDualData :
    ((chartDiagram hN d w).prod (chartDiagram hn d w)).Subquotient (Fin 2 × Fin N) :=
  (dualLineData hN d w ⟨i + 2, by omega⟩).pullbackSpan (Map.fst _ _)

/-- The bundles of an outer correspondence of a pitchfork of cups, as sheaves on it. -/
@[reducible] def pitchforkCupObject {κ : Type} (i : ℕ)
    (W : ((chartDiagram hN d w).prod (chartDiagram hn d w)).Subquotient κ) :
    DerivedCategory ((chartDiagram hN d w).prod (chartDiagram hn d w)).Modules :=
  (DerivedCategory.singleFunctor _ 0).obj
    (restrictToLocus d w hN hn (fun C _ K M => PitchforkRel i (A := C) M K) W).toModule

/-- The outer dual step is trivialised on every intersection of charts. -/
theorem exists_isTrivialisedBy_pitchforkDualData (V : ChartSet (n + 2) × ChartSet n) :
    ∃ g φ η, (pitchforkDualData hi hn hN d w).IsTrivialisedBy V g φ η := by
  obtain ⟨g, φ, η, h⟩ := exists_isTrivialisedBy_dualLineData hN d w ⟨i + 2, by omega⟩ V.1
  exact ⟨_, _, η, h.pullback _⟩

/-- **The sheaf `O_Z` at the left of a cup**: the bundle is the dual step `i + 2`. -/
theorem nonempty_crossing_conv_cup_step :
    Nonempty ((((chartDiagram hN d w).prod (chartDiagram hn d w)).derivedTwist 0).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (cupSheaf hn d w hN ⟨i + 1, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj (crossingSheaf d w hN ⟨i, by omega⟩ :))) ≅
      pitchforkCupObject hn hN d w i (pitchforkDualData hi hn hN d w)) := by
  rw [cupSheaf, crossingSheaf]
  let p : Fin (n + 1) := ⟨i + 1, by omega⟩
  let q : Fin (n + 1) := ⟨i, by omega⟩
  refine nonempty_twist_crossCup_iso hn hN d w (i := i) (p := p) (q := q) (by simp [p, q])
    (pitchforkRel_iff_exists_succ hi hN) (Subquotient.unit _)
    ((dualLineData hN d w p.succ).pullbackSpan (Map.fst _ _)) (pitchforkDualData hi hn hN d w) 0
    (fun U => ⟨_, _, 0, Subquotient.isTrivialisedBy_unit U⟩)
    (fun U => (exists_isTrivialisedBy_dualLineData hN d w p.succ U.1).elim
      fun g ⟨φ, η, h⟩ => ⟨_, _, η, h.pullback _⟩)
    (exists_isTrivialisedBy_pitchforkDualData hi hn hN d w) ?_
  refine nonempty_twist_restrictToComposite_iso hN hN hn d w (isClosedRelation_crossing q)
    (isClosedRelation_cup p hN) (hasComponents_crossingLocus hN d w q)
    (hasComponents_cupIdeal hn hN d w p) _ _ 0 (fun C _ => unitLeftMap C)
    (fun _ _ _ _ _ _ => rfl)
    (fun U v k hv x => by
      convert hv (PUnit.unit, x) using 2
      show k + 0 - -torusWeight d w x = k - (0 + -torusWeight d w x)
      · ring
      · rfl) fun U => ?_
  obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i + 2 < n + 2 by omega)
  obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hN d w U.2.1
    (show i + 2 < n + 2 by omega)
  refine ⟨_, _, _, _, _, _,
    ((Subquotient.isTrivialisedBy_unit _).pullback _).tensor
      (((isTrivialisedBy_dualLineData hN d w (k := p.succ) hb he hc).pullback _).pullback _),
    ((isTrivialisedBy_dualLineData hN d w (k := ⟨i + 2, by omega⟩) hb' he' hc').pullback _).pullback
      _,
    fun C _ θ h₁ h₂ => ?_⟩
  refine ⟨_, _, _, _,
    ((Subquotient.isSeenAs_unit _).pullback _).tensor
      (isSeenAs_midOf₂ d w hN hN hn θ (isSeenAs_dualLineData hN d w _ p.succ)),
    isSeenAs_firstOuter d w hN hN hn θ (isSeenAs_dualLineData hN d w _ ⟨i + 2, by omega⟩),
    Subquotient.productSubmodule_le_comap fun b _ x hx => ?_,
    sup_le (Subquotient.productSubmodule_le_comap fun b hb0 x _ => ?_)
      (Subquotient.productSubmodule_le_comap fun b _ x hx => ?_), ?_⟩
  · rw [unitLeftMap_mul, h₁ (i + 2) (by omega) (by dsimp only [q]; omega)]
    exact Submodule.smul_mem _ _ hx
  · obtain rfl := (Submodule.mem_bot _).1 hb0
    rw [unitLeftMap_mul]
    exact (zero_smul C x).symm ▸ zero_mem _
  · rw [unitLeftMap_mul, h₁ (i + 2 + 1) (by omega) (by dsimp only [q]; omega)]
    exact Submodule.smul_mem _ _ hx
  · refine (congrArg IsUnit ?_).mpr (isUnit_dot_unitLeftMap (hb.map (midPoint d w hN hN hn θ))
      (hb'.map (firstPoint d w hN hN hn θ)) (h₁ (i + 2) (by omega) (by dsimp only [q]; omega)).symm
      (h₁ (i + 2 + 1) (by omega) (by dsimp only [q]; omega)).symm)
    refine congrArg₂ (fun u v => u ⬝ᵥ unitLeftMap C v) rfl (funext fun x => ?_)
    show θ (_ * _) = _
    rw [map_mul]
    exact congrArg₂ (· * ·) (map_comp_one _ _ _)
      (RingHom.congr_fun (comp_proj₂₃_fst d w hN hN hn θ) (c x.2))

/-- **The twisted sheaf at the right of a cup**: the bundle is the dual step `i + 2`. -/
theorem nonempty_twisted_conv_cup_step :
    Nonempty ((((chartDiagram hN d w).prod (chartDiagram hn d w)).derivedTwist 0).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (cupSheaf hn d w hN ⟨i, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj
            (twistedCrossingSheaf d w hN ⟨i + 1, by omega⟩ :))) ≅
      pitchforkCupObject hn hN d w i (pitchforkDualData hi hn hN d w)) := by
  rw [cupSheaf, twistedCrossingSheaf]
  let p : Fin (n + 1) := ⟨i, by omega⟩
  let q : Fin (n + 1) := ⟨i + 1, by omega⟩
  refine nonempty_twist_crossCup_iso hn hN d w (i := i) (p := p) (q := q) (by simp [p, q])
    (pitchforkRel_iff_exists hi hN)
    (((dualLineData hN d w q.succ).pullbackSpan (Map.fst _ _)).tensorSpan
      ((lineData hN d w q.castSucc).pullbackSpan (Map.snd _ _)))
    ((dualLineData hN d w p.succ).pullbackSpan (Map.fst _ _)) (pitchforkDualData hi hn hN d w) 0
    (fun U => (exists_isTrivialisedBy_dualLineData hN d w q.succ U.1).elim
      fun g ⟨φ, η, h⟩ => (exists_isTrivialisedBy_lineData hN d w q.castSucc U.2).elim
        fun g' ⟨φ', η', h'⟩ => ⟨_, _, _, (h.pullback _).tensor (h'.pullback _)⟩)
    (fun U => (exists_isTrivialisedBy_dualLineData hN d w p.succ U.1).elim
      fun g ⟨φ, η, h⟩ => ⟨_, _, η, h.pullback _⟩)
    (exists_isTrivialisedBy_pitchforkDualData hi hn hN d w) ?_
  refine nonempty_twist_restrictToComposite_iso hN hN hn d w (isClosedRelation_crossing q)
    (isClosedRelation_cup p hN) (hasComponents_crossingLocus hN d w q)
    (hasComponents_cupIdeal hn hN d w p) _ _ 0 (fun C _ => evalLastMap C)
    (fun C C' _ _ g v => funext fun z => by simp [evalLastMap, LinearMap.funLeft])
    (fun U v k hv z => by
      simp only [evalLastMap, LinearMap.coe_sum, Finset.sum_apply]
      refine Submodule.sum_mem _ fun y _ => ?_
      convert hv ((z, y), y) using 2
      show k + 0 - -torusWeight d w z =
        k - (-torusWeight d w z + torusWeight d w y + -torusWeight d w y)
      · ring
      · rfl) fun U => ?_
  obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i + 1 < n + 2 by omega)
  obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hN d w U.2.1
    (show i + 2 < n + 2 by omega)
  refine ⟨_, _, _, _, _, _,
    ((((isTrivialisedBy_dualLineData hN d w (k := q.succ) hb' he' hc').pullback _).tensor
      ((isTrivialisedBy_lineData hN d w (k := q.castSucc) hb he hc).pullback _)).pullback _).tensor
      (((isTrivialisedBy_dualLineData hN d w (k := p.succ) hb he hc).pullback _).pullback _),
    ((isTrivialisedBy_dualLineData hN d w (k := ⟨i + 2, by omega⟩) hb' he' hc').pullback _).pullback
      _,
    fun C _ θ h₁ h₂ => ?_⟩
  refine ⟨_, _, _, _,
    (Subquotient.IsSeenAs.tensor_pullback _
        (isSeenAs_firstOf₁ d w hN hN hn θ (isSeenAs_dualLineData hN d w _ q.succ))
        (isSeenAs_midOf₁ d w hN hN hn θ (isSeenAs_lineData hN d w _ q.castSucc))).tensor
      (isSeenAs_midOf₂ d w hN hN hn θ (isSeenAs_dualLineData hN d w _ p.succ)),
    isSeenAs_firstOuter d w hN hN hn θ (isSeenAs_dualLineData hN d w _ ⟨i + 2, by omega⟩),
    Subquotient.productSubmodule_le_comap_right fun x hx =>
      Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_,
    sup_le (Subquotient.productSubmodule_le_comap_right fun x hx => sup_le
        (Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_)
        (Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_))
      (Subquotient.productSubmodule_le_comap_right fun x hx =>
        Subquotient.productSubmodule_le_comap fun a ha b hb₀ => ?_), ?_⟩
  all_goals try show evalLastMap C (fun p => a p.1.1 * b p.1.2 * x p.2) ∈ _; rw [evalLastMap_mul]
  · exact Submodule.smul_mem _ _ ha
  · exact Submodule.smul_mem _ _ ha
  · rw [show x ⬝ᵥ b = 0 from hx b hb₀, zero_smul]
    exact zero_mem _
  · rw [show x ⬝ᵥ b = 0 from hx b hb₀, zero_smul]
    exact zero_mem _
  · refine (congrArg IsUnit ?_).mpr (isUnit_dot_evalLastMap (hb.map (midPoint d w hN hN hn θ))
      (hb'.map (firstPoint d w hN hN hn θ)))
    refine congrArg₂ (fun u v => u ⬝ᵥ evalLastMap C v) rfl (funext fun t => ?_)
    show θ (_ * _) = _
    rw [map_mul]
    refine congrArg₂ (· * ·) ?_ (RingHom.congr_fun (comp_proj₂₃_fst d w hN hN hn θ) (c t.2))
    refine (map_comp_mul _ _ _ _ _).trans ?_
    exact congrArg₂ (· * ·) (RingHom.congr_fun (comp_proj₁₂_fst d w hN hN hn θ) (c' t.1.1))
      (RingHom.congr_fun (comp_proj₁₂_snd d w hN hN hn θ) (e t.1.2))

/-- **The pitchfork of a cup and `O_Z` on its left.** -/
theorem nonempty_pitchforkCup_crossingSheaf :
    Nonempty (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
        (cupSheaf hn d w hN ⟨i + 1, by omega⟩ :))
        ((DerivedCategory.singleFunctor _ 0).obj (crossingSheaf d w hN ⟨i, by omega⟩ :)) ≅
      kernelComp ((DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn d w hN ⟨i, by omega⟩ :))
        ((DerivedCategory.singleFunctor _ 0).obj
          (twistedCrossingSheaf d w hN ⟨i + 1, by omega⟩ :))) :=
  ⟨(derivedTwistZeroIso _).symm.app _ ≪≫ (nonempty_crossing_conv_cup_step hi hn hN d w).some ≪≫
    (nonempty_twisted_conv_cup_step hi hn hN d w).some.symm ≪≫ (derivedTwistZeroIso _).app _⟩

end KernelCalculus.CautisKamnitzer

end
