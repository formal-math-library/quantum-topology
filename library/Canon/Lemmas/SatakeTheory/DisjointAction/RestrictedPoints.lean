import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationPrestack

/-!
# Points over operations that satisfy a condition

Let a category of operators map to another one and let a space lie over the operations of the
second.  A condition on its points over the operations of the first that is kept by all edges gives
restricted points.  A map of operations moves them with all points, and when along it the condition
on the image implies that on the point, the restricted map is a base change of that of all points.

## Main definitions and results

* `SatakeTheory.DisjointAction.restrictedPoints`: the restricted points.
* `SatakeTheory.DisjointAction.exists_restrictedMap`: their maps are base changes.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace SatakeTheory.DisjointAction

variable {O K : Type (u + 1)} [Category.{0} O] [Category.{0} K] {π : O ⥤ FinPtd.{u + 1}}
  {π' : K ⥤ FinPtd.{u + 1}} (F : Operation π' ⥤ Operation π) {W : SSet.{u + 1}}
  (ω : W ⟶ nerve (Operation π)) (P : Set ((pullback (nerveMap F) ω : SSet.{u + 1}) _⦋0⦌))

/-- The points over the operations of the first category that satisfy the condition. -/
abbrev restrictedPoints : SSet.{u + 1} :=
  (InfinityCat.fullSubcomplex (pullback (nerveMap F) ω) P : SSet.{u + 1})

/-- The operation of a restricted point. -/
abbrev restrictedPoints.toOperation : restrictedPoints F ω P ⟶ nerve (Operation π') :=
  (InfinityCat.fullSubcomplex _ P).ι ≫ pullback.fst _ _

/-- The point under a restricted point. -/
abbrev restrictedPoints.toWhole : restrictedPoints F ω P ⟶ W :=
  (InfinityCat.fullSubcomplex _ P).ι ≫ pullback.snd _ _

/-- The point under a restricted point lies over the image of its operation. -/
theorem restrictedPoints.toWhole_comp :
    toWhole F ω P ≫ ω = toOperation F ω P ≫ nerveMap F :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans
    (Category.assoc _ _ _).symm)

variable {F ω P}

/-- A map of operations as an edge. -/
theorem const_nerveMap (ρ : Operation π') :
    (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve (Operation π')) ≫ nerveMap F =
      SSet.const (nerveEquiv.symm (F.obj ρ)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The points over one operation, as points over operations of the first category. -/
def operationInclusion (ρ : Operation π') :
    operationPoints ω (F.obj ρ) ⟶ pullback (nerveMap F) ω :=
  pullback.lift (pullback.fst _ _ ≫ SSet.const (nerveEquiv.symm ρ)) (pullback.snd _ _) (by
    rw [Category.assoc, const_nerveMap]
    exact pullback.condition)

/-- The restricted points over one operation are points over its image. -/
def restrictedInclusion (ρ : Operation π') :
    operationPoints (restrictedPoints.toOperation F ω P) ρ ⟶ operationPoints ω (F.obj ρ) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ restrictedPoints.toWhole F ω P) (by
    rw [Category.assoc, restrictedPoints.toWhole_comp, ← pullback.condition_assoc, const_nerveMap])

/-- The restricted points over one operation are those of its points that satisfy the
condition. -/
theorem isPullback_restrictedInclusion (ρ : Operation π') :
    IsPullback (pullback.snd _ _ : operationPoints (restrictedPoints.toOperation F ω P) ρ ⟶ _)
      (restrictedInclusion ρ) (InfinityCat.fullSubcomplex _ P).ι (operationInclusion ρ) := by
  refine IsPullback.mk' ?_ (fun T a b h₁ _ => ?_) fun T a b w => ?_
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, ← pullback.condition, Category.assoc, operationInclusion,
        pullback.lift_fst, restrictedInclusion, pullback.lift_fst_assoc]
    · rw [Category.assoc, Category.assoc, operationInclusion, pullback.lift_snd,
        restrictedInclusion, pullback.lift_snd]
  · exact pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) h₁
  · refine ⟨pullback.lift (b ≫ pullback.fst _ _) a ?_, pullback.lift_snd _ _ _, ?_⟩
    · have h := congrArg (· ≫ pullback.fst _ _) w
      simp only [Category.assoc, operationInclusion, pullback.lift_fst] at h
      rw [Category.assoc, h]
    · refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      have h := congrArg (· ≫ pullback.snd _ _) w
      simp only [Category.assoc, operationInclusion, pullback.lift_snd] at h
      rw [Category.assoc, restrictedInclusion, pullback.lift_snd, pullback.lift_snd_assoc, h]

/-- Restricted points have the base of the points under them. -/
theorem restrictedInclusion_base {B : SSet.{u + 1}} {β : W ⟶ B} (ρ : Operation π') :
    restrictedInclusion ρ ≫ operationPoints.base ω β (F.obj ρ) =
      operationPoints.base (restrictedPoints.toOperation F ω P)
        (restrictedPoints.toWhole F ω P ≫ β) ρ :=
  (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- Restricted points are determined by the points under them. -/
instance mono_restrictedInclusion (ρ : Operation π') :
    Mono (restrictedInclusion (F := F) (ω := ω) (P := P) ρ) where
  right_cancellation a b h := by
    refine (isPullback_restrictedInclusion ρ).hom_ext
      ((cancel_mono (InfinityCat.fullSubcomplex _ P).ι).1 ?_) h
    rw [Category.assoc, (isPullback_restrictedInclusion ρ).w, Category.assoc,
      (isPullback_restrictedInclusion ρ).w, ← Category.assoc, h, Category.assoc]

/-- They are a left fibration over the points when the condition is kept by all edges. -/
theorem leftFibrations_restrictedInclusion (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P)
    (ρ : Operation π') :
    leftFibrations (restrictedInclusion (F := F) (ω := ω) (P := P) ρ) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_restrictedInclusion ρ)
    (leftFibrations_fullSubcomplex_ι P hP)

/-- **Restricted maps are base changes.** Let `h` move the points along a map of operations, with a
path `L` over a constant path in `B`.  If the condition is kept by all edges, then `h` restricts to
the restricted points, and the restricted map is a base change of `h` when the condition is also
reflected by the edges over this map of operations and over constant edges of `B`. -/
theorem exists_restrictedMap (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) {B : SSet.{u + 1}} {β : W ⟶ B}
    {ρ σ : Operation π'} (f : ρ ⟶ σ)
    (hf : ∀ e : (pullback (nerveMap F) ω : SSet.{u + 1}) _⦋1⦌,
      (pullback.fst (nerveMap F) ω).app _ e = ComposableArrows.mk₁ f →
        (∃ b, (pullback.snd (nerveMap F) ω ≫ β).app _ e = B.σ 0 b) →
          (pullback (nerveMap F) ω : SSet.{u + 1}).δ 0 e ∈ P →
            (pullback (nerveMap F) ω : SSet.{u + 1}).δ 1 e ∈ P)
    {h : operationPoints ω (F.obj ρ) ⟶ operationPoints ω (F.obj σ)}
    {L : operationPoints ω (F.obj ρ) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W}
    (hω : L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (F.map f)).edge)
    (hβ : L ≫ β = fst _ _ ≫ pullback.snd _ _ ≫ β)
    (h₀ : ι₀ ≫ L = pullback.snd _ _) (h₁ : ι₁ ≫ L = h ≫ pullback.snd _ _) :
    ∃ (h' : operationPoints (restrictedPoints.toOperation F ω P) ρ ⟶
        operationPoints (restrictedPoints.toOperation F ω P) σ)
      (L' : operationPoints (restrictedPoints.toOperation F ω P) ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        restrictedPoints F ω P),
      L' ≫ restrictedPoints.toOperation F ω P =
          snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
        L' ≫ restrictedPoints.toWhole F ω P = restrictedInclusion ρ ▷ Δ[1] ≫ L ∧
        ι₀ ≫ L' = pullback.snd _ _ ∧ ι₁ ≫ L' = h' ≫ pullback.snd _ _ ∧
        IsPullback (restrictedInclusion ρ) h' h (restrictedInclusion σ) := by
  have hedge : SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ≫ nerveMap F =
      SSet.yonedaEquiv.symm (nerve.edgeMk (F.map f)).edge :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  -- the path on all points, seen over the first operations
  let J : operationPoints ω (F.obj ρ) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback (nerveMap F) ω :=
    pullback.lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) L
      ((Category.assoc _ _ _).trans ((congrArg (snd _ _ ≫ ·) hedge).trans hω.symm))
  have J₁ : J ≫ pullback.fst _ _ = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge :=
    pullback.lift_fst _ _ _
  have J₂ : J ≫ pullback.snd _ _ = L := pullback.lift_snd _ _ _
  have hs : ∀ {Z : SSet.{u + 1}}, (ι₀ : Z ⟶ _) ≫ snd _ _ ≫
      SSet.yonedaEquiv.symm (nerve.edgeMk f).edge = SSet.const (nerveEquiv.symm ρ) := fun {Z} => by
    rw [ι₀_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq]
  have ht : ∀ {Z : SSet.{u + 1}}, (ι₁ : Z ⟶ _) ≫ snd _ _ ≫
      SSet.yonedaEquiv.symm (nerve.edgeMk f).edge = SSet.const (nerveEquiv.symm σ) := fun {Z} => by
    rw [ι₁_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
  have J₀ : ι₀ ≫ J = operationInclusion ρ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, J₁, hs, operationInclusion, pullback.lift_fst]
      rfl
    · rw [Category.assoc, J₂, h₀, operationInclusion, pullback.lift_snd]
  have J₀' : ι₁ ≫ J = h ≫ operationInclusion σ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, J₁, ht, Category.assoc, operationInclusion, pullback.lift_fst]
      rfl
    · rw [Category.assoc, J₂, h₁, Category.assoc, operationInclusion, pullback.lift_snd]
  -- the path on the restricted points
  let r := restrictedInclusion (F := F) (ω := ω) (P := P)
  have hr : ∀ τ, pullback.snd _ _ ≫ (InfinityCat.fullSubcomplex _ P).ι =
      r τ ≫ operationInclusion τ := fun τ => (isPullback_restrictedInclusion τ).w
  obtain ⟨L', hL, hL₀⟩ := exists_lift_ι₀ (leftFibrations_fullSubcomplex_ι P hP)
    (pullback.snd _ _ : operationPoints (restrictedPoints.toOperation F ω P) ρ ⟶ _)
    (r ρ ▷ Δ[1] ≫ J) ((hr ρ).trans (congrArg (r ρ ≫ ·) J₀.symm))
  have hLω : L' ≫ restrictedPoints.toOperation F ω P =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
    rw [← Category.assoc, hL, Category.assoc, J₁, whiskerRight_snd_assoc]
  let h' : operationPoints (restrictedPoints.toOperation F ω P) ρ ⟶
      operationPoints (restrictedPoints.toOperation F ω P) σ :=
    pullback.lift (stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ L') (by
      rw [Category.assoc, hLω, ht]
      rfl)
  have hh' : h' ≫ pullback.snd _ _ = ι₁ ≫ L' := pullback.lift_snd _ _ _
  have comm : r ρ ≫ h = h' ≫ r σ := by
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    have e : r σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ restrictedPoints.toWhole F ω P :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, ← h₁, Category.assoc, e, ← Category.assoc h', hh', ← J₂, Category.assoc,
      ← Category.assoc L', hL]
    rfl
  refine ⟨h', L', hLω, ?_, hL₀, hh'.symm, IsPullback.mk' comm
    (fun T a b h₁ _ => (cancel_mono (r ρ)).1 h₁) fun T a b w => ?_⟩
  · rw [← Category.assoc, hL, Category.assoc, J₂]
  · have hT : Subcomplex.range (a ≫ operationInclusion ρ) ≤ InfinityCat.fullSubcomplex _ P := by
      refine range_le_fullSubcomplex _ fun t => ?_
      let e := SSet.yonedaEquiv (lift (SSet.const (a.app _ t)) (𝟙 Δ[1]) ≫ J)
      have e₁ : (pullback (nerveMap F) ω : SSet.{u + 1}).δ 1 e =
          (a ≫ operationInclusion ρ).app _ t :=
        (δ_one_component J (a.app _ t)).trans
          (congrArg (fun m : operationPoints ω (F.obj ρ) ⟶ _ => m.app _ (a.app _ t)) J₀)
      have e₀ : (pullback (nerveMap F) ω : SSet.{u + 1}).δ 0 e =
          (a ≫ h ≫ operationInclusion σ).app _ t :=
        (δ_zero_component J (a.app _ t)).trans
          (congrArg (fun m : operationPoints ω (F.obj ρ) ⟶ _ => m.app _ (a.app _ t)) J₀')
      rw [← e₁]
      refine hf e ?_ ⟨(pullback.snd _ _ ≫ β).app _ (a.app _ t), ?_⟩ ?_
      · have h₂ : (lift (SSet.const (a.app _ t)) (𝟙 Δ[1]) ≫ J) ≫ pullback.fst (nerveMap F) ω =
            SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
          rw [Category.assoc, J₁, lift_snd_assoc, Category.id_comp]
        exact (SSet.yonedaEquiv_comp _ _).symm.trans
          ((congrArg SSet.yonedaEquiv h₂).trans (Equiv.apply_symm_apply _ _))
      · have h₂ : (lift (SSet.const (a.app _ t)) (𝟙 Δ[1]) ≫ J) ≫ pullback.snd (nerveMap F) ω ≫ β =
            SSet.const ((pullback.snd _ _ ≫ β).app _ (a.app _ t)) := by
          rw [Category.assoc, ← Category.assoc J, J₂, hβ, lift_fst_assoc, SSet.const_comp]
        exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv h₂).trans
          (congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => B.map g.op _)
            (Subsingleton.elim _ _)))
      · rw [e₀, ← Category.assoc, w, Category.assoc, ← hr]
        exact (vertex_mem_fullSubcomplex_iff _).1 ((b ≫ pullback.snd _ _).app _ t).2
    have hl := (isPullback_restrictedInclusion ρ).lift_snd
      (Subcomplex.lift (a ≫ operationInclusion ρ) hT) a (Subcomplex.lift_ι _ _)
    refine ⟨_, hl, (cancel_mono (r σ)).1 ?_⟩
    rw [Category.assoc, ← comm, ← Category.assoc, hl, w]

end SatakeTheory.DisjointAction

end
