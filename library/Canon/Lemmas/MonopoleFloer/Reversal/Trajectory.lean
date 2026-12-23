/-
The trajectories on the reversed manifold.
-/
import Canon.Lemmas.MonopoleFloer.Reversal.BlowUp
import Canon.Lemmas.MonopoleFloer.Reversal.Tame
import Canon.MonopoleFloer.Trajectory

/-!
# Trajectories on the reversed manifold

As the vector field on the blow-up changes its sign, the trajectories on the reversed manifold are
those of the manifold, with the opposite one-forms and run backwards.  The same holds for the
solutions of the linearised equation.  So the moduli spaces have the same dimensions, and the same
perturbations are regular.

## Main definitions

* `MonopoleFloer.mirrorPath γ`: the path with the opposite one-forms, run backwards.
* `MonopoleFloer.reverseVariation v`: the same for variations.

## Main results

* `MonopoleFloer.isTrajectory_reverse`: the trajectories.
* `MonopoleFloer.isRegularAt_reverse`: regular trajectories.
* `MonopoleFloer.hasDimension_reverse`, `MonopoleFloer.hasReducibleDimension_reverse`: dimensions.
* `MonopoleFloer.isAdmissiblePerturbation_reverse`: regular perturbations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace MonopoleFloer

/-- The path in the blow-up with the opposite one-forms, run backwards. -/
def mirrorPath {Y : Type*} (γ : ℝ → BlownUp Y) (t : ℝ) : BlownUp Y :=
  (γ (-t)).mirror

/-- The path of variations with the opposite one-forms, run backwards. -/
def reverseVariation {Y : Type*} (v : ℝ → Tangent Y) (t : ℝ) : Tangent Y :=
  mirror (v (-t))

section Linear

variable {Y V : Type*} [AddCommGroup V]

theorem mirror_neg (x : (Y → Fin 3 → ℝ) × V) : mirror (-x) = -mirror x :=
  rfl

theorem mirror_add (x y : (Y → Fin 3 → ℝ) × V) : mirror (x + y) = mirror x + mirror y :=
  Prod.ext (neg_add x.1 y.1) rfl

theorem mirror_eq_zero_iff {x : (Y → Fin 3 → ℝ) × V} : mirror x = 0 ↔ x = 0 :=
  mirror_involutive.injective.eq_iff' (Prod.ext neg_zero rfl)

theorem mirror_sum_smul [Module ℝ V] {n : ℕ} (r : Fin n → ℝ) (x : Fin n → (Y → Fin 3 → ℝ) × V) :
    mirror (∑ i, r i • x i) = ∑ i, r i • mirror (x i) := by
  refine Prod.ext ?_ ?_ <;> simp [mirror, Prod.fst_sum, Prod.snd_sum]

end Linear

theorem mirrorPath_involutive {Y : Type*} :
    Function.Involutive (mirrorPath : (ℝ → BlownUp Y) → ℝ → BlownUp Y) := fun γ =>
  funext fun t => (BlownUp.mirror_involutive _).trans (congrArg γ (neg_neg t))

theorem reverseVariation_involutive {Y : Type*} :
    Function.Involutive (reverseVariation : (ℝ → Tangent Y) → ℝ → Tangent Y) := fun v =>
  funext fun t => (mirror_involutive _).trans (congrArg v (neg_neg t))

theorem coordinates_mirrorPath {Y : Type*} (γ : ℝ → BlownUp Y) :
    coordinates (mirrorPath γ) = reverseVariation (coordinates γ) :=
  rfl

theorem tangentTimeDeriv_reverse {Y : Type*} (v : ℝ → Tangent Y) (t : ℝ) :
    tangentTimeDeriv (reverseVariation v) t = -mirror (tangentTimeDeriv v (-t)) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · have h := deriv_comp_neg (fun s => (v s).1 y k) t
    simp only [tangentTimeDeriv, reverseVariation, mirror, Pi.neg_apply, deriv.fun_neg, h,
      Prod.fst_neg, neg_neg]
  · exact deriv_comp_neg (fun s => (v s).2.1) t
  · exact deriv_comp_neg (fun s => (v s).2.2 y) t

section Limits

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem iteratedFrameDeriv_neg_map (w : List (Fin 3)) (f : Y → V) :
    iteratedFrameDeriv e w (-f) = -iteratedFrameDeriv e w f := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (congrArg (frameDeriv e i) ih).trans (frameDeriv_neg_map i _)

theorem iteratedFrameDeriv_neg_frame (w : List (Fin 3)) :
    (∀ f : Y → V, iteratedFrameDeriv (-e) w f = iteratedFrameDeriv e w f) ∨
      ∀ f : Y → V, iteratedFrameDeriv (-e) w f = -iteratedFrameDeriv e w f := by
  induction w with
  | nil => exact .inl fun f => rfl
  | cons i w ih =>
    refine ih.symm.imp (fun h f => ?_) fun h f => ?_
    · refine (congrArg (frameDeriv (-e) i) (h f)).trans ?_
      rw [frameDeriv_neg, frameDeriv_neg_map, neg_neg]
      rfl
    · refine (congrArg (frameDeriv (-e) i) (h f)).trans ?_
      rw [frameDeriv_neg]
      rfl

variable {e} {l l' : Filter ℝ} {f : ℝ → Y → V} {g : Y → V}

theorem tendsSmoothly_neg (hl : l.map Neg.neg = l') :
    TendsSmoothly (-e) l (fun t => f (-t)) g ↔ TendsSmoothly e l' f g := by
  have h (w : List (Fin 3)) (f g : Y → V) (x : Y) :
      ‖iteratedFrameDeriv (-e) w f x - iteratedFrameDeriv (-e) w g x‖ =
        ‖iteratedFrameDeriv e w f x - iteratedFrameDeriv e w g x‖ := by
    obtain h | h := iteratedFrameDeriv_neg_frame (V := V) e w
    · rw [h, h]
    · rw [h, h, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  subst hl
  simp only [TendsSmoothly, h, eventually_map]

theorem tendsSmoothly_neg_map :
    TendsSmoothly e l (fun t => -f t) (-g) ↔ TendsSmoothly e l f g := by
  simp only [TendsSmoothly, iteratedFrameDeriv_neg_map, Pi.neg_apply, neg_sub_neg, norm_sub_rev]

theorem map_neg_atBot : map Neg.neg (atBot : Filter ℝ) = atTop :=
  map_eq_of_inverse Neg.neg (funext neg_neg) tendsto_neg_atBot_atTop tendsto_neg_atTop_atBot

theorem map_neg_atTop : map Neg.neg (atTop : Filter ℝ) = atBot :=
  map_eq_of_inverse Neg.neg (funext neg_neg) tendsto_neg_atTop_atBot tendsto_neg_atBot_atTop

theorem tendsToPoint_reverse (hl : l.map Neg.neg = l') {γ : ℝ → BlownUp Y} {c : BlownUp Y} :
    TendsToPoint (-e) l (mirrorPath γ) c.mirror ↔ TendsToPoint e l' γ c := by
  refine and_congr ((tendsSmoothly_neg hl (f := fun t => -(γ t).form)).trans
    tendsSmoothly_neg_map) (and_congr ?_ (tendsSmoothly_neg hl (f := fun t => (γ t).spinor)))
  rw [← hl]
  exact tendsto_map'_iff.symm

theorem tendsToTangent_reverse (hl : l.map Neg.neg = l') {v : ℝ → Tangent Y} {w : Tangent Y} :
    TendsToTangent (-e) l (reverseVariation v) (mirror w) ↔ TendsToTangent e l' v w := by
  refine and_congr ((tendsSmoothly_neg hl (f := fun t => -(v t).1)).trans
    tendsSmoothly_neg_map) (and_congr ?_ (tendsSmoothly_neg hl (f := fun t => (v t).2.2)))
  rw [← hl]
  exact tendsto_map'_iff.symm

end Limits

section Smooth

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {v : ℝ → Tangent Y}

theorem IsSmoothTangentPath.reverse (h : IsSmoothTangentPath v) :
    IsSmoothTangentPath (reverseVariation v) := by
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun p : ℝ × Y => (-p.1, p.2)) := contMDiff_fst.neg.prodMk contMDiff_snd
  exact ⟨⟨(h.1.1.comp hφ).neg, h.1.2.comp hφ⟩, h.2.comp contDiff_neg⟩

theorem isSmoothTangentPath_reverse :
    IsSmoothTangentPath (reverseVariation v) ↔ IsSmoothTangentPath v :=
  ⟨fun h => reverseVariation_involutive v ▸ h.reverse, fun h => h.reverse⟩

end Smooth

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a b : CriticalClass he u q}
  {γ : ℝ → BlownUp Y} {v : ℝ → Tangent Y} {n : ℕ}

/-- The ends of the reversed paths. -/
theorem exists_tendsToPoint_reverse {l l' : Filter ℝ} (hl : l.map Neg.neg = l') :
    (∃ c, (mirrorClass he u q a).IsRepresentedBy he.neg (-u) (reverse q) c ∧
      TendsToPoint (-e) l (mirrorPath γ) c) ↔
        ∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e l' γ c :=
  BlownUp.mirror_involutive.surjective.exists.trans <| exists_congr fun _ =>
    and_congr isRepresentedBy_mirrorClass (tendsToPoint_reverse hl)

/-- **The trajectories on the reversed manifold** run backwards. -/
theorem isTrajectory_reverse :
    IsTrajectory he.neg (-u) (reverse q) (mirrorClass he u q b) (mirrorClass he u q a)
      (mirrorPath γ) ↔ IsTrajectory he u q a b γ := by
  refine and_congr (isSmoothTangentPath_reverse (v := coordinates γ)) (and_congr ?_ (and_congr ?_
    (and_comm.trans
    (and_congr (exists_tendsToPoint_reverse map_neg_atTop)
      (exists_tendsToPoint_reverse map_neg_atBot)))))
  · exact (Equiv.neg ℝ).forall_congr fun t => isConfiguration_mirror he _
  · refine (Equiv.neg ℝ).forall_congr fun t => ?_
    rw [coordinates_mirrorPath, tangentTimeDeriv_reverse, mirrorPath, blownGradient_mirror he,
      neg_inj, ← mirror_neg, mirror_involutive.injective.eq_iff]
    rfl

/-- Variations tangent to the blow-up. -/
theorem isTangentAlong_reverse (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    IsTangentAlong (-e) (mirrorPath γ) (reverseVariation v) ↔ IsTangentAlong e γ v :=
  and_congr isSmoothTangentPath_reverse
    ((Equiv.neg ℝ).forall_congr fun _ => isTangent_mirror he _ _)

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The ends of the reversed variations. -/
theorem exists_tendsToTangent_reverse {l l' : Filter ℝ} (hl : l.map Neg.neg = l') :
    (∃ c w, TendsToPoint (-e) l (mirrorPath γ) c ∧ IsOrbitTangent he.neg (-u) c w ∧
      TendsToTangent (-e) l (reverseVariation v) w) ↔
        ∃ c w, TendsToPoint e l' γ c ∧ IsOrbitTangent he u c w ∧ TendsToTangent e l' v w :=
  BlownUp.mirror_involutive.surjective.exists.trans <| exists_congr fun _ =>
    mirror_involutive.surjective.exists.trans <| exists_congr fun _ =>
      and_congr (tendsToPoint_reverse hl) (and_congr (isOrbitTangent_mirror he u _ _)
        (tendsToTangent_reverse hl))

/-- Decaying variations. -/
theorem isDecaying_reverse :
    IsDecaying he.neg (-u) (mirrorPath γ) (reverseVariation v) ↔ IsDecaying he u γ v :=
  and_congr (isTangentAlong_reverse he) <| and_comm.trans <|
    and_congr (exists_tendsToTangent_reverse map_neg_atTop)
      (exists_tendsToTangent_reverse map_neg_atBot)

variable (he u q γ v) in
/-- The linearised flow equation. -/
theorem linearisedFlow_reverse :
    linearisedFlow he.neg (-u) (reverse q) (mirrorPath γ) (reverseVariation v) =
      -reverseVariation (linearisedFlow he u q γ v) := by
  funext t
  rw [linearisedFlow, tangentTimeDeriv_reverse, mirrorPath, reverseVariation, hessian_mirror he,
    ← neg_add, ← mirror_add]
  rfl

/-- Solutions of the linearised equation. -/
theorem linearisedFlow_reverse_eq {w : ℝ → Tangent Y} :
    linearisedFlow he.neg (-u) (reverse q) (mirrorPath γ) (reverseVariation v) =
      -reverseVariation w ↔ linearisedFlow he u q γ v = w := by
  rw [linearisedFlow_reverse, neg_inj, reverseVariation_involutive.injective.eq_iff]

/-- The opposite of a path of variations tangent to the blow-up. -/
theorem IsTangentAlong.neg (h : IsTangentAlong e γ v) : IsTangentAlong e γ (-v) := by
  refine ⟨⟨⟨h.1.1.1.neg, h.1.1.2.neg⟩, h.1.2.neg⟩,
    fun t => ⟨⟨(h.2 t).1.1.neg, (h.2 t).1.2.neg⟩, ?_⟩⟩
  simp [inner_neg_right, integral_neg, (h.2 t).2]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- Variations along the boundary. -/
theorem reverseVariation_mem_boundaryVariations (v : ℝ → Tangent Y) :
    reverseVariation v ∈ boundaryVariations ↔ v ∈ boundaryVariations :=
  (Equiv.neg ℝ).forall_congr fun _ => Iff.rfl

/-- The linearised equation is solvable for the reversed path if it is for the path. -/
theorem isRegularWithin_reverse {T : Set (ℝ → Tangent Y)} (hT : ∀ v, reverseVariation v ∈ T ↔ v ∈ T)
    (hT' : ∀ v, -v ∈ T ↔ v ∈ T) :
    IsRegularWithin he.neg (-u) (reverse q) T (mirrorPath γ) ↔ IsRegularWithin he u q T γ := by
  have hs : Function.Involutive fun v : ℝ → Tangent Y => -reverseVariation v := fun v =>
    (neg_neg (reverseVariation (reverseVariation v))).trans (reverseVariation_involutive v)
  refine hs.surjective.forall.trans (forall_congr' fun w => ?_)
  rw [hT', hT]
  refine forall_congr' fun _ => imp_congr ?_ (imp_congr ?_ ?_)
  · rw [← isTangentAlong_reverse he]
    exact ⟨fun h => neg_neg (reverseVariation w) ▸ h.neg, fun h => h.neg⟩
  · refine exists_congr fun R => (Equiv.neg ℝ).forall_congr fun t => imp_congr ?_ ?_
    · rw [Equiv.neg_apply, abs_neg]
    · exact neg_eq_zero.trans mirror_eq_zero_iff
  · refine reverseVariation_involutive.surjective.exists.trans (exists_congr fun v => ?_)
    rw [hT, isDecaying_reverse (he := he), linearisedFlow_reverse_eq]

/-- The dimensions of the spaces of decaying solutions. -/
theorem hasDimensionWithin_reverse {T : Set (ℝ → Tangent Y)}
    (hT : ∀ v, reverseVariation v ∈ T ↔ v ∈ T) :
    HasDimensionWithin he.neg (-u) (reverse q) T (mirrorPath γ) n ↔
      HasDimensionWithin he u q T γ n := by
  have h0 (v : ℝ → Tangent Y) :
      linearisedFlow he.neg (-u) (reverse q) (mirrorPath γ) (reverseVariation v) = 0 ↔
        linearisedFlow he u q γ v = 0 := by
    rw [← linearisedFlow_reverse_eq (he := he), show reverseVariation (0 : ℝ → Tangent Y) = 0 from
      funext fun _ => mirror_eq_zero_iff.2 rfl, neg_zero]
  have hs : Function.Involutive fun (v : Fin n → ℝ → Tangent Y) i => reverseVariation (v i) :=
    fun v => funext fun i => reverseVariation_involutive (v i)
  refine hs.surjective.exists.trans (exists_congr fun v => and_congr (forall_congr' fun i => ?_)
    (reverseVariation_involutive.surjective.forall.trans (forall_congr' fun w => ?_)))
  · rw [hT, isDecaying_reverse (he := he), h0]
  · rw [hT, isDecaying_reverse (he := he), h0]
    refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      existsUnique_congr fun x => exists_congr fun f => and_congr_right fun _ =>
        (Equiv.neg ℝ).forall_congr fun t => ?_
    have h : mirror (w (-t)) = ∑ i, x i • mirror (v i (-t)) +
        mirror (gaugeDirection he u (γ (-t)) f) ↔
          w (-t) = ∑ i, x i • v i (-t) + gaugeDirection he u (γ (-t)) f := by
      rw [← mirror_sum_smul, ← mirror_add, mirror_involutive.injective.eq_iff]
    rwa [← gaugeDirection_mirror he] at h

/-- Regular trajectories. -/
theorem isRegularAt_reverse :
    IsRegularAt he.neg (-u) (reverse q) (mirrorClass he u q b) (mirrorClass he u q a)
      (mirrorPath γ) ↔ IsRegularAt he u q a b γ := by
  unfold IsRegularAt
  rw [mirrorClass_mem_stableClasses, mirrorClass_mem_unstableClasses,
    and_comm (a := b ∈ unstableClasses he u q),
    isRegularWithin_reverse (he := he) reverseVariation_mem_boundaryVariations
      fun v => forall_congr' fun t => neg_eq_zero,
    isRegularWithin_reverse (he := he) (fun v => Iff.rfl) fun v => Iff.rfl]

/-- **The dimension of moduli spaces.** -/
theorem hasDimension_reverse :
    HasDimension he.neg (-u) (reverse q) (mirrorPath γ) n ↔ HasDimension he u q γ n :=
  hasDimensionWithin_reverse fun _ => Iff.rfl

/-- The dimension of reducible moduli spaces. -/
theorem hasReducibleDimension_reverse :
    HasReducibleDimension he.neg (-u) (reverse q) (mirrorPath γ) n ↔
      HasReducibleDimension he u q γ n :=
  hasDimensionWithin_reverse reverseVariation_mem_boundaryVariations

/-- **Regular perturbations.** -/
theorem isAdmissiblePerturbation_reverse :
    IsAdmissiblePerturbation he.neg (-u) (reverse q) ↔ IsAdmissiblePerturbation he u q := by
  refine and_congr ?_ (and_congr ?_ (imp_congr (hasFlatConnection_neg he u).not ?_))
  · exact BlownUp.mirror_involutive.surjective.forall.trans <| forall_congr' fun c =>
      imp_congr (isCriticalPoint_mirror he u q c) (isNondegenerate_mirror he u q c)
  · refine forall_comm.trans ((mirrorClass he u q).surjective.forall.trans <| forall_congr' fun a =>
      (mirrorClass he u q).surjective.forall.trans <| forall_congr' fun b =>
        mirrorPath_involutive.surjective.forall.trans <| forall_congr' fun γ =>
          imp_congr isTrajectory_reverse isRegularAt_reverse)
  · exact BlownUp.mirror_involutive.surjective.forall.trans <| forall_congr' fun c =>
      imp_congr_left (isCriticalPoint_mirror he u q c)

end MonopoleFloer
