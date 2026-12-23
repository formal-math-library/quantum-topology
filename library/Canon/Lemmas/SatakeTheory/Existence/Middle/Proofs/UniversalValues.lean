import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.RestrictedValue
import Canon.Lemmas.SatakeTheory.Existence.Middle.Transport

/-!
# Universal values on spaces that are constant along pushes

Let `M` be a left fibration over a space `W` of points over operations and animated algebras that is
constant along the path of a map of operations, and let the map of the points of `W` be universally
left adjointable.  Then so is that of the points of `M`, and the pullback to `M` of a section on `W`
with a universal value at the map of operations has a universal value there.

## Main definitions and results

* `SatakeTheory.operationPrestackMap`: the prestacks of points over one operation.
* `SatakeTheory.exists_constantPrestackTransport`: transport on them.
* `SatakeTheory.HasAdjointablePush`: points that move by a universally left adjointable map.
* `SatakeTheory.hasUniversalPushes_of_isConstantOver`: universal pushes.
* `SatakeTheory.isUniversalValue_comp_map`: universal values pull back.
* `SatakeTheory.isUniversalEdge_pullback`: edges with universal values pull back to such edges.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k} {g : M ⟶ W}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : SSet.leftFibrations (lift ω a))
  (hM : SSet.leftFibrations (lift ω' a'))

/-- The prestacks of points over one operation under a map of spaces. -/
def operationPrestackMap (ρ : Operation π) :
    operationPrestack ω' a' hM ρ ⟶ operationPrestack ω a hW ρ :=
  ObjectProperty.homMk (Over.homMk (operationPointsMap hω ρ) (by
    refine (operationPointsMap_snd_assoc hω ρ a).trans ?_
    rw [ha]
    rfl))

section Transport

variable {ρ σ : Operation π} {f : ρ ⟶ σ}
  {h : operationPrestack ω a hW ρ ⟶ operationPrestack ω a hW σ}
  {L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W}
  (hLω : L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
  (hLa : L ≫ a = fst _ _ ≫ operationPoints.base ω a _) (h₀ : ι₀ ≫ L = pullback.snd _ _)
  (h₁ : ι₁ ≫ L = Prestack.Hom.points h ≫ pullback.snd _ _) (hc : IsConstantAlong g L)

include hLω hLa h₀ h₁ hc in
/-- **Transport of points on a space that is constant along it**, as a base change of prestacks. -/
theorem exists_constantPrestackTransport :
    ∃ (h' : operationPrestack ω' a' hM ρ ⟶ operationPrestack ω' a' hM σ)
      (L' : operationPoints ω' ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ M),
      L' ≫ g = operationPointsMap hω ρ ▷ Δ[1] ≫ L ∧
        L' ≫ ω' = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
        L' ≫ a' = fst _ _ ≫ operationPoints.base ω' a' _ ∧ ι₀ ≫ L' = pullback.snd _ _ ∧
        ι₁ ≫ L' = Prestack.Hom.points h' ≫ pullback.snd _ _ ∧
        IsPullback (operationPrestackMap hω ha hW hM ρ).hom.left h'.hom.left h.hom.left
          (operationPrestackMap hω ha hW hM σ).hom.left := by
  obtain ⟨h', L', e, e₀, e₁, sq⟩ := hc.exists_transport hω h₀ h₁
  have hb : ∀ τ, operationPointsMap hω τ ≫ operationPoints.base ω a τ =
      operationPoints.base ω' a' τ := fun τ => Over.w (operationPrestackMap hω ha hW hM τ).hom
  have ea : L' ≫ a' = fst _ _ ≫ operationPoints.base ω' a' ρ :=
    (congrArg (L' ≫ ·) ha.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a) e).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hLa).trans
        ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (hb ρ)))))))
  refine ⟨ObjectProperty.homMk (Over.homMk h' ?_), L', e, ?_, ea, e₀, e₁, sq⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a') e₁.symm).trans ?_)
    rw [Category.assoc, ea, ι₁_fst_assoc]
    rfl
  · exact (congrArg (L' ≫ ·) hω.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ω) e).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hLω).trans
        (whiskerRight_snd_assoc _ _ _)))))

end Transport

variable [CharZero k]

/-- A strict base change along a map that is a left fibration on points is universally left
adjointable with the map. -/
theorem isUniversallyLeftAdjointable_of_isPullback {A B A' B' : Prestack k} {φ : A ⟶ B}
    {φ' : A' ⟶ B'} {u : A' ⟶ A} {v : B' ⟶ B} (hv : SSet.leftFibrations v.hom.left)
    (sq : IsPullback u.hom.left φ'.hom.left φ.hom.left v.hom.left)
    (hφ : Prestack.IsUniversallyLeftAdjointable φ) : Prestack.IsUniversallyLeftAdjointable φ' := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w : u ≫ φ = φ' ≫ v := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  exact (hφ.baseChange v).of_square (isPointwiseEquivalence_lift_right hv sq w)
    (Prestack.isPointwiseEquivalence_id _)
    ((Prestack.fibreProduct.lift_snd u φ' w).trans (Category.comp_id _).symm)

variable (hg : SSet.leftFibrations g)

omit [CharZero k] in
include hg in
/-- The points over one operation form a left fibration over those below. -/
theorem leftFibrations_operationPrestackMap (ρ : Operation π) :
    SSet.leftFibrations (operationPrestackMap hω ha hW hM ρ).hom.left :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (isPullback_operationPointsMap hω ρ) hg

/-- Along a map of operations the points of `W` move by a universally left adjointable map. -/
def HasAdjointablePush (hW : SSet.leftFibrations (lift ω a)) {ρ σ : Operation π} (f : ρ ⟶ σ) :
    Prop :=
  ∃ (h : operationPrestack ω a hW ρ ⟶ operationPrestack ω a hW σ)
    (L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W),
    L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
      L ≫ a = fst _ _ ≫ operationPoints.base ω a _ ∧ ι₀ ≫ L = pullback.snd _ _ ∧
      ι₁ ≫ L = Prestack.Hom.points h ≫ pullback.snd _ _ ∧ Prestack.IsUniversallyLeftAdjointable h

include hω ha hg hM in
/-- **Universal pushes** on a left fibration that is constant over the pushes. -/
theorem hasUniversalPushes_of_isConstantOver {σ : ComposableArrows O 1}
    (hU : ∀ c : Fin (π.obj (σ.obj 1)).card,
      HasAdjointablePush hW ((SubOperation.toOperation σ).map (pushHom c)))
    (hc : ∀ c : Fin (π.obj (σ.obj 1)).card,
      IsConstantOver ω a g ((SubOperation.toOperation σ).map (pushHom c))) :
    HasUniversalPushes (pullback.fst a' (toAnimated k) ≫ ω') (pullback.snd a' (toAnimated k))
      (moduleFamilyProj k) σ := by
  refine hasUniversalPushes_dgPoints hM fun c => ?_
  obtain ⟨h, L, hLω, hLa, h₀, h₁, hadj⟩ := hU c
  obtain ⟨h', L', -, e₁, e₂, e₃, e₄, sq⟩ :=
    exists_constantPrestackTransport hω ha hW hM hLω hLa h₀ h₁ (hc c L _ hLω hLa)
  exact ⟨h', L', e₁.trans (congrArg (snd _ _ ≫ ·) (Hecke.partEdge_toOperation _).symm), e₂, e₃, e₄,
    isUniversallyLeftAdjointable_of_isPullback
      (leftFibrations_operationPrestackMap hω ha hW hM hg _) sq hadj⟩

section Values

variable {G : pullback a' (toAnimated k) ⟶ pullback a (toAnimated k)}
  (hG : IsPullback (pullback.fst a' (toAnimated k)) G g (pullback.fst a (toAnimated k)))
  (hGω : G ≫ pullback.fst a (toAnimated k) ≫ ω = pullback.fst a' (toAnimated k) ≫ ω')
  (hGa : G ≫ pullback.snd a (toAnimated k) = pullback.snd a' (toAnimated k))
  {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ} {f : x ⟶ y}
  (hy : (SubOperation.toFinPtd σ).obj y = FinPtd.of 1)
  (hU : HasAdjointablePush hW ((SubOperation.toOperation σ).map f))
  (hc : IsConstantOver ω a g ((SubOperation.toOperation σ).map f))
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) σ s)

include hGa in
omit [CharZero k] in
/-- The dg points over one operation, under a map of spaces. -/
theorem operationDGPointsIso_hom_map (hGg : G ≫ pullback.fst a (toAnimated k) =
    pullback.fst a' (toAnimated k) ≫ g) (ρ : Operation π) :
    (operationDGPointsIso hM ρ).hom ≫ operationPointsMap hGω ρ =
      Prestack.dgPointsMap (operationPrestackMap hω ha hW hM ρ) ≫
        (operationDGPointsIso hW ρ).hom := by
  have hf : operationPointsMap hGω ρ ≫ operationDGPointsForget ω a ρ =
      operationDGPointsForget ω' a' ρ ≫ operationPointsMap hω ρ := by
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, Category.assoc, operationDGPointsForget_snd, operationPointsMap_snd,
      operationPointsMap_snd_assoc, operationDGPointsForget_snd_assoc, hGg]
  have hd : Prestack.dgPointsMap (operationPrestackMap hω ha hW hM ρ) ≫
      (Prestack.dgPoints _).ι ≫ fst _ _ =
        (Prestack.dgPoints _).ι ≫ fst _ _ ≫ operationPointsMap hω ρ := by
    rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
    rfl
  refine (isPullback_operationDGPointsForget ρ).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, hf, operationDGPointsIso_hom_forget]
    exact (operationDGPointsIso_hom_forget_assoc hM ρ _).trans
      ((Category.assoc _ _ _).trans hd.symm)
  · rw [Category.assoc, Category.assoc, operationPointsMap_base hGω hGa,
      operationDGPointsIso_hom_base, operationDGPointsIso_hom_base, Prestack.dgPointsMap_algebra]

omit [CharZero k] in
/-- The points over a part under a map of spaces. -/
theorem partChange_map (z : SubOperation π σ) :
    partChange (partPoints.map G hGω σ) (𝟭 _) (pullback.lift_fst _ _ _) z =
      operationPointsMap hGω ((SubOperation.toOperation σ).obj z) := by
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
  refine (congrArg (toPoints _ σ z ≫ ·) (pullback.lift_snd _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ G) (pullback.lift_snd _ _ _)

include hω ha hM hg hG hy hU hc in
/-- **Universal values pull back** to a left fibration that is constant over the map of
operations. -/
theorem isUniversalValue_comp_map (hu : IsUniversalValue hs f (𝟙 _)) :
    IsUniversalValue (hs.comp_map (moduleFamilyProj k) G hGω hGa) f (𝟙 _) := by
  obtain ⟨h, L, hLω, hLa, h₀, h₁, hadj⟩ := hU
  obtain ⟨T', hT'⟩ := exists_partTransport_operationPrestack hW f h L
    (hLω.trans (congrArg (snd _ _ ≫ ·) (Hecke.partEdge_toOperation _).symm)) hLa h₀ h₁
  obtain ⟨φ', -, -, -, -, -, -, sq⟩ :=
    exists_constantPrestackTransport hω ha hW hM hLω hLa h₀ h₁ (hc L _ hLω hLa)
  have hcd : IsConstantAlong G T'.path := by
    refine IsConstantAlong.of_isPullback hG (hc (T'.path ≫ pullback.fst a _)
      (partSpace.base _ (pullback.snd a (toAnimated k)) x ≫ toAnimated k) ?_ ?_)
    · exact (Category.assoc _ _ _).trans (T'.path_toOperation.trans
        (congrArg (snd _ _ ≫ ·) (Hecke.partEdge_toOperation _)))
    · rw [Category.assoc, pullback.condition, ← Category.assoc, T'.path_base, Category.assoc]
  obtain ⟨t, L', e, e₀, e₁, sqd⟩ := hcd.exists_transport hGω T'.ι₀_path T'.ι₁_path
  let T : PartTransport (pullback.fst a' (toAnimated k) ≫ ω') (pullback.snd a' (toAnimated k)) f :=
    { target := t
      path := L'
      path_toOperation := (congrArg (L' ≫ ·) hGω.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst a _ ≫ ω) e).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) T'.path_toOperation).trans (whiskerRight_snd_assoc _ _ _)))))
      path_base := (congrArg (L' ≫ ·) hGa.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd a _) e).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) T'.path_base).trans ((whiskerRight_fst_assoc _ _ _).trans
            (congrArg (fst _ _ ≫ ·) (operationPointsMap_base hGω hGa _)))))))
      ι₀_path := e₀
      ι₁_path := e₁ }
  have hv := operationDGPointsIso_hom_map hω ha hW hM hGω hGa hG.w.symm
  let j' := operationDGPointsIso hM ((SubOperation.toOperation σ).obj y)
  have hd := (Prestack.isPullback_dgPointsMap_of_points sq
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w))).of_iso (Iso.refl _)
      (operationDGPointsIso hW _) j' (operationDGPointsIso hW _) (Category.id_comp _).symm
      (Category.id_comp _).symm hT'.symm (hv _).symm
  let i' := hd.isoIsPullback _ _ sqd
  have hi : i'.hom ≫ T.target = Prestack.dgPointsMap φ' ≫ j'.hom :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine DisjointAction.isUniversalValue_of_isPullback (partPoints.map G hGω σ) (𝟭 _)
    (pullback.lift_fst _ _ _) ?_ rfl (hs.comp_map (moduleFamilyProj k) G hGω hGa) hs rfl hy T T' ?_
    hadj (v := operationPrestackMap hω ha hW hM _) (ξ := operationPrestackMap hω ha hW hM _)
    (φ' := φ') (leftFibrations_operationPrestackMap hω ha hW hM hg _) sq
    (operationDGPointsIso hW _) (operationDGPointsIso_hom_base hW _) (operationDGPointsIso hW _)
    (operationDGPointsIso_hom_base hW _) i' ?_ j' (operationDGPointsIso_hom_base hM _) hT' hi ?_ ?_
    (hu.forall_transport hs hm.1 (leftFibrations_dgLift hW) T')
  · exact (pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hGa))
  · refine (congrArg (partsPoints _ _ _ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ G) (pullback.lift_snd _ _ _)).trans (e.trans ?_)
    rw [partChange_map]
  · rw [← T.target_base, ← Category.assoc, hi, Category.assoc]
    exact (congrArg (_ ≫ ·) (operationDGPointsIso_hom_base hM _)).trans
      (Prestack.dgPointsMap_algebra _)
  · exact (congrArg (i'.hom ≫ ·) (partChange_map hGω x)).trans
      (IsPullback.isoIsPullback_hom_fst _ _ _ _)
  · exact (congrArg (j'.hom ≫ ·) (partChange_map hGω y)).trans (hv _)

end Values

include hω ha hM hg in
/-- **Edges with universal values pull back** to such edges. -/
theorem isUniversalEdge_pullback {G : pullback a' (toAnimated k) ⟶ pullback a (toAnimated k)}
    (hG : IsPullback (pullback.fst a' (toAnimated k)) G g (pullback.fst a (toAnimated k)))
    (hGω : G ≫ pullback.fst a (toAnimated k) ≫ ω = pullback.fst a' (toAnimated k) ≫ ω')
    (hGa : G ≫ pullback.snd a (toAnimated k) = pullback.snd a' (toAnimated k))
    {e : (correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k)) _⦋1⦌}
    (hU : ∀ c : Fin (π.obj (e.1.obj 1)).card,
      HasAdjointablePush hW ((SubOperation.toOperation e.1).map (pushHom c)))
    (hc : ∀ c : Fin (π.obj (e.1.obj 1)).card,
      IsConstantOver ω a g ((SubOperation.toOperation e.1).map (pushHom c)))
    (he : IsUniversalEdge _ _ _ e) : IsUniversalEdge _ _ _
      ((correspondenceFamily.pullback (moduleFamilyProj k) G hGω hGa).app _ e) :=
  fun c => isUniversalValue_comp_map hω ha hW hM hg hG hGω hGa (toFinPtd_endPart c) (hU c) (hc c)
    e.2.2 (he c)

end SatakeTheory

end
