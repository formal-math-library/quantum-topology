/-
The step of a pitchfork of the sheaves of a cap and a crossing.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Loci.PitchforkSteps
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.PitchforkComposite

/-!
# The step of a pitchfork of the sheaves of a cap and a crossing

A cap followed by a crossing next to it on its right, and the cap moved one place to the right
followed by the crossing on its left, are the correspondence of the pitchfork.  On it either pair of
bundles becomes one of the outer factors; for `O_Z` on the right and for the twisted sheaf on
the left it is the step `i` of the longer chains.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_crossing_conv_cap_step`,
  `CautisKamnitzer.nonempty_twisted_conv_cap_step`
* `KernelCalculus.CautisKamnitzer.nonempty_pitchfork_crossingSheaf`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain

variable {N n i : ℕ} (hi : i + 1 ≤ n)

include hi in
/-- The relation of the pitchfork is the composite of a cap and the crossing on its right. -/
theorem pitchforkRel_iff_exists (hN : n + 2 ≤ N) (R : Type) [CommRing R] (M : Chain R N n)
    (K : Chain R N (n + 2)) :
    PitchforkRel i M K ↔ ∃ L : Chain R N (n + 2), CapRel i M L ∧ CrossRel (i + 1) L K :=
  ⟨fun h => ((existsUnique_pitchfork_iff hi hN).2 h).exists, fun ⟨L, h, h'⟩ =>
    (existsUnique_pitchfork_iff hi hN).1 ⟨L, ⟨h, h'⟩, fun L' ⟨k, k'⟩ => k.right_unique h <| by
      rw [k' _ (by omega) (by omega), h' _ (by omega) (by omega)]⟩⟩

include hi in
/-- The relation of the pitchfork is the composite of a cap and the crossing on its left. -/
theorem pitchforkRel_iff_exists_succ (hN : n + 2 ≤ N) (R : Type) [CommRing R] (M : Chain R N n)
    (K : Chain R N (n + 2)) :
    PitchforkRel i M K ↔ ∃ L : Chain R N (n + 2), CapRel (i + 1) M L ∧ CrossRel i L K :=
  ⟨fun h => ((existsUnique_pitchfork_succ_iff hi hN).2 h).exists, fun ⟨L, h, h'⟩ =>
    (existsUnique_pitchfork_succ_iff hi hN).1 ⟨L, ⟨h, h'⟩, fun L' ⟨k, k'⟩ => k.right_unique h <| by
      rw [k' _ (by omega) (by omega), h' _ (by omega) (by omega)]⟩⟩

/-- Homomorphisms carry the coordinates of a structure sheaf to one. -/
theorem map_comp_one {R S T F ι : Type*} [Semiring R] [Semiring S] [Semiring T] [FunLike F R S]
    [RingHomClass F R S] (θ : S →+* T) (f : F) (x : ι) : θ ((f ∘ fun _ => (1 : R)) x) = 1 := by
  rw [Function.comp_apply, map_one, map_one]

/-- Homomorphisms carry the coordinates of a product to products. -/
theorem map_comp_mul {R S T F α β : Type*} [Semiring R] [Semiring S] [Semiring T] [FunLike F R S]
    [RingHomClass F R S] (θ : S →+* T) (f : F) (a : α → R) (b : β → R) (t : α × β) :
    θ ((f ∘ fun p => a p.1 * b p.2) t) = θ (f (a t.1)) * θ (f (b t.2)) := by
  rw [Function.comp_apply, map_mul, map_mul]

variable (hn : n ≤ N) (hN : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The step `i` of the longer chains, on the outer factors of a pitchfork. -/
@[reducible] def pitchforkStepData :
    ((chartDiagram hn d w).prod (chartDiagram hN d w)).Subquotient (Fin 2 × Fin N) :=
  (lineData hN d w ⟨i, by omega⟩).pullbackSpan (Map.snd _ _)

/-- The steps `i` and `i + 1` of the longer chains times the dual step `i` of the shorter. -/
@[reducible] def pitchforkPairData :
    ((chartDiagram hn d w).prod (chartDiagram hN d w)).Subquotient
      (((Fin 2 × Fin N) × (Fin 2 × Fin N)) × (Fin 2 × Fin N)) :=
  (((lineData hN d w ⟨i, by omega⟩).pullbackSpan (Map.snd _ _)).tensorSpan
    ((lineData hN d w ⟨i + 1, by omega⟩).pullbackSpan (Map.snd _ _))).tensorSpan
      ((dualLineData hn d w ⟨i, by omega⟩).pullbackSpan (Map.fst _ _))

/-- The bundles of an outer correspondence of a pitchfork, as sheaves on it. -/
@[reducible] def pitchforkObject {κ : Type} (i : ℕ)
    (W : ((chartDiagram hn d w).prod (chartDiagram hN d w)).Subquotient κ) :
    DerivedCategory ((chartDiagram hn d w).prod (chartDiagram hN d w)).Modules :=
  (DerivedCategory.singleFunctor _ 0).obj
    (restrictToLocus d w hn hN (fun C _ M K => PitchforkRel i (A := C) M K) W).toModule

/-- The outer step is trivialised on every intersection of charts. -/
theorem exists_isTrivialisedBy_pitchforkStepData (V : ChartSet n × ChartSet (n + 2)) :
    ∃ g φ η, (pitchforkStepData hi hn hN d w).IsTrivialisedBy V g φ η := by
  obtain ⟨g, φ, η, h⟩ := exists_isTrivialisedBy_lineData hN d w ⟨i, by omega⟩ V.2
  exact ⟨_, _, η, h.pullback _⟩

/-- The outer product of steps is trivialised on every intersection of charts. -/
theorem exists_isTrivialisedBy_pitchforkPairData (V : ChartSet n × ChartSet (n + 2)) :
    ∃ g φ η, (pitchforkPairData hi hn hN d w).IsTrivialisedBy V g φ η := by
  obtain ⟨g, φ, η, h⟩ := exists_isTrivialisedBy_lineData hN d w ⟨i, by omega⟩ V.2
  obtain ⟨g', φ', η', h'⟩ := exists_isTrivialisedBy_lineData hN d w ⟨i + 1, by omega⟩ V.2
  obtain ⟨g'', φ'', η'', h''⟩ := exists_isTrivialisedBy_dualLineData hn d w ⟨i, by omega⟩ V.1
  exact ⟨_, _, _, ((h.pullback _).tensor (h'.pullback _)).tensor (h''.pullback _)⟩

/-- **The sheaf `O_Z` at the right of a cap**: the bundle is the step `i` of the longer chains. -/
theorem nonempty_crossing_conv_cap_step :
    Nonempty ((((chartDiagram hn d w).prod (chartDiagram hN d w)).derivedTwist 0).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (crossingSheaf d w hN ⟨i + 1, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN ⟨i, by omega⟩ :))) ≅
      pitchforkObject hn hN d w i (pitchforkStepData hi hn hN d w)) := by
  rw [capSheaf, crossingSheaf]
  let p : Fin (n + 1) := ⟨i, by omega⟩
  let q : Fin (n + 1) := ⟨i + 1, by omega⟩
  refine nonempty_twist_capCross_iso hn hN d w (i := i) (p := p) (q := q) (by simp [p, q])
    (pitchforkRel_iff_exists hi hN) ((lineData hN d w p.castSucc).pullbackSpan (Map.snd _ _))
    (Subquotient.unit _) (pitchforkStepData hi hn hN d w) 0
    (fun U => (exists_isTrivialisedBy_lineData hN d w p.castSucc U.2).elim
      fun g ⟨φ, η, h⟩ => ⟨_, _, η, h.pullback _⟩)
    (fun U => ⟨_, _, 0, Subquotient.isTrivialisedBy_unit U⟩)
    (exists_isTrivialisedBy_pitchforkStepData hi hn hN d w) ?_
  refine nonempty_twist_restrictToComposite_iso hn hN hN d w (isClosedRelation_cap p hN)
    (isClosedRelation_crossing q) (hasComponents_capIdeal hn hN d w p)
    (hasComponents_crossingLocus hN d w q) _ _ 0 (fun C _ => unitMap C) (fun _ _ _ _ _ _ => rfl)
    (fun U v k hv x => by
      convert hv (x, PUnit.unit) using 2
      show k + 0 - torusWeight d w x = k - (torusWeight d w x + 0)
      · ring
      · rfl) fun U => ?_
  obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i < n + 2 by omega)
  obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hN d w U.2.2
    (show i < n + 2 by omega)
  refine ⟨_, _, _, _, _, _,
    (((isTrivialisedBy_lineData hN d w (k := p.castSucc) hb he hc).pullback _).pullback _).tensor
      ((Subquotient.isTrivialisedBy_unit _).pullback _),
    ((isTrivialisedBy_lineData hN d w (k := ⟨i, by omega⟩) hb' he' hc').pullback _).pullback _,
    fun C _ θ h₁ h₂ => ?_⟩
  refine ⟨_, _, _, _,
    (isSeenAs_midOf₁ d w hn hN hN θ (isSeenAs_lineData hN d w _ p.castSucc)).tensor
      ((Subquotient.isSeenAs_unit _).pullback _),
    isSeenAs_lastOuter d w hn hN hN θ (isSeenAs_lineData hN d w _ ⟨i, by omega⟩),
    Subquotient.productSubmodule_le_comap fun x hx b _ => ?_,
    sup_le (Subquotient.productSubmodule_le_comap fun x hx b _ => ?_)
      (Subquotient.productSubmodule_le_comap fun x _ b hb0 => ?_), ?_⟩
  · rw [unitMap_mul, ← h₂ (i + 1) (by omega) (by dsimp only [q]; omega)]
    exact Submodule.smul_mem _ _ hx
  · rw [unitMap_mul, ← h₂ i (by omega) (by dsimp only [q]; omega)]
    exact Submodule.smul_mem _ _ hx
  · obtain rfl := (Submodule.mem_bot _).1 hb0
    rw [unitMap_mul]
    exact (zero_smul C x).symm ▸ zero_mem _
  · refine (congrArg IsUnit ?_).mpr (isUnit_dot_unitMap (hb.map (midPoint d w hn hN hN θ))
      (hb'.map (lastPoint d w hn hN hN θ)) (h₂ i (by omega) (by dsimp only [q]; omega))
      (h₂ (i + 1) (by omega) (by dsimp only [q]; omega)))
    refine congrArg₂ (fun u v => u ⬝ᵥ unitMap C v) rfl (funext fun x => ?_)
    show θ (_ * _) = _
    rw [map_mul]
    exact congrArg₂ (· * ·) (RingHom.congr_fun (comp_proj₁₂_snd d w hn hN hN θ) (e x.1))
      (map_comp_one _ _ _)

/-- **The twisted sheaf at the left of a cap**: the bundle is the step `i` of the longer chains. -/
theorem nonempty_twisted_conv_cap_step :
    Nonempty ((((chartDiagram hn d w).prod (chartDiagram hN d w)).derivedTwist 0).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (twistedCrossingSheaf d w hN ⟨i, by omega⟩ :))
          ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN ⟨i + 1, by omega⟩ :))) ≅
      pitchforkObject hn hN d w i (pitchforkStepData hi hn hN d w)) := by
  rw [capSheaf, twistedCrossingSheaf]
  let p : Fin (n + 1) := ⟨i + 1, by omega⟩
  let q : Fin (n + 1) := ⟨i, by omega⟩
  refine nonempty_twist_capCross_iso hn hN d w (i := i) (p := p) (q := q) (by simp [p, q])
    (pitchforkRel_iff_exists_succ hi hN) ((lineData hN d w p.castSucc).pullbackSpan (Map.snd _ _))
    (((dualLineData hN d w q.succ).pullbackSpan (Map.fst _ _)).tensorSpan
      ((lineData hN d w q.castSucc).pullbackSpan (Map.snd _ _)))
    (pitchforkStepData hi hn hN d w) 0
    (fun U => (exists_isTrivialisedBy_lineData hN d w p.castSucc U.2).elim
      fun g ⟨φ, η, h⟩ => ⟨_, _, η, h.pullback _⟩)
    (fun U => (exists_isTrivialisedBy_dualLineData hN d w q.succ U.1).elim
      fun g ⟨φ, η, h⟩ => (exists_isTrivialisedBy_lineData hN d w q.castSucc U.2).elim
        fun g' ⟨φ', η', h'⟩ => ⟨_, _, _, (h.pullback _).tensor (h'.pullback _)⟩)
    (exists_isTrivialisedBy_pitchforkStepData hi hn hN d w) ?_
  refine nonempty_twist_restrictToComposite_iso hn hN hN d w (isClosedRelation_cap p hN)
    (isClosedRelation_crossing q) (hasComponents_capIdeal hn hN d w p)
    (hasComponents_crossingLocus hN d w q) _ _ 0 (fun C _ => evalMap C)
    (fun C C' _ _ g v => funext fun z => by simp [evalMap, LinearMap.funLeft])
    (fun U v k hv z => by
      simp only [evalMap, LinearMap.coe_sum, Finset.sum_apply]
      refine Submodule.sum_mem _ fun x _ => ?_
      convert hv (x, x, z) using 2
      show k + 0 - torusWeight d w z =
        k - (torusWeight d w x + (-torusWeight d w x + torusWeight d w z))
      · ring
      · rfl) fun U => ?_
  obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show i + 1 < n + 2 by omega)
  obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hN d w U.2.2
    (show i < n + 2 by omega)
  refine ⟨_, _, _, _, _, _,
    (((isTrivialisedBy_lineData hN d w (k := p.castSucc) hb he hc).pullback _).pullback _).tensor
      ((((isTrivialisedBy_dualLineData hN d w (k := q.succ) hb he hc).pullback _).tensor
        ((isTrivialisedBy_lineData hN d w (k := q.castSucc) hb' he' hc').pullback _)).pullback _),
    ((isTrivialisedBy_lineData hN d w (k := ⟨i, by omega⟩) hb' he' hc').pullback _).pullback _,
    fun C _ θ h₁ h₂ => ?_⟩
  refine ⟨_, _, _, _,
    (isSeenAs_midOf₁ d w hn hN hN θ (isSeenAs_lineData hN d w _ p.castSucc)).tensor
      (Subquotient.IsSeenAs.tensor_pullback _
        (isSeenAs_midOf₂ d w hn hN hN θ (isSeenAs_dualLineData hN d w _ q.succ))
        (isSeenAs_lastOf₂ d w hn hN hN θ (isSeenAs_lineData hN d w _ q.castSucc))),
    isSeenAs_lastOuter d w hn hN hN θ (isSeenAs_lineData hN d w _ ⟨i, by omega⟩),
    Subquotient.productSubmodule_le_comap_left fun a _ =>
      Subquotient.productSubmodule_le_comap fun c _ b hb'' => ?_,
    sup_le (Subquotient.productSubmodule_le_comap_left fun a ha =>
      Subquotient.productSubmodule_le_comap fun c hcm b _ => ?_)
      (Subquotient.productSubmodule_le_comap_left fun a ha => sup_le
        (Subquotient.productSubmodule_le_comap fun c hcm b _ => ?_)
        (Subquotient.productSubmodule_le_comap fun c _ b hb'' => ?_)), ?_⟩
  all_goals try show evalMap C (fun p => a p.1 * (c p.2.1 * b p.2.2)) ∈ _; rw [evalMap_mul]
  · exact Submodule.smul_mem _ _ hb''
  · rw [dotProduct_comm, show c ⬝ᵥ a = 0 from hcm a ha, zero_smul]
    exact zero_mem _
  · rw [dotProduct_comm, show c ⬝ᵥ a = 0 from hcm a ha, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ hb''
  · refine (congrArg IsUnit ?_).mpr (isUnit_dot_evalMap (hb.map (midPoint d w hn hN hN θ))
      (hb'.map (lastPoint d w hn hN hN θ)))
    refine congrArg₂ (fun u v => u ⬝ᵥ evalMap C v) rfl (funext fun t => ?_)
    show θ (_ * _) = _
    rw [map_mul]
    refine congrArg₂ (· * ·) (RingHom.congr_fun (comp_proj₁₂_snd d w hn hN hN θ) (e t.1)) ?_
    refine (map_comp_mul _ _ _ _ _).trans ?_
    exact congrArg₂ (· * ·) (RingHom.congr_fun (comp_proj₂₃_fst d w hn hN hN θ) (c t.2.1))
      (RingHom.congr_fun (comp_proj₂₃_snd d w hn hN hN θ) (e' t.2.2))

/-- **The pitchfork of a cap and `O_Z` on its right.** -/
theorem nonempty_pitchfork_crossingSheaf :
    Nonempty (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
        (crossingSheaf d w hN ⟨i + 1, by omega⟩ :))
        ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN ⟨i, by omega⟩ :)) ≅
      kernelComp ((DerivedCategory.singleFunctor _ 0).obj
        (twistedCrossingSheaf d w hN ⟨i, by omega⟩ :))
        ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN ⟨i + 1, by omega⟩ :))) :=
  ⟨(derivedTwistZeroIso _).symm.app _ ≪≫ (nonempty_crossing_conv_cap_step hi hn hN d w).some ≪≫
    (nonempty_twisted_conv_cap_step hi hn hN d w).some.symm ≪≫ (derivedTwistZeroIso _).app _⟩

end KernelCalculus.CautisKamnitzer

end
