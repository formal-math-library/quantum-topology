import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.LanglandsTheory.Family.PartPointsGlue
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Doubling
import Canon.Lemmas.SatakeTheory.Existence.SectionFamilies

/-!
# Squares of values of pointwise operations

An operation on the values of sections out of two copies of each tuple, such as a tensor product
position by position, gives an arrow of sections at every part.  These arrows commute with the
arrows of sections of a map of parts.

## Main definitions and results

* `SatakeTheory.startObj`, `SatakeTheory.startHom`: the values on two copies, with the arrow of a map.
* `SatakeTheory.operationHom`: the arrow of an operation at a part, a universal one.
* `SatakeTheory.startHom_comp`: these arrows commute with those of a map of parts.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory InfinityCat.PointwiseTensor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {B E K C Y : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {ν : C ⟶ NFin.{w}}

/-- The two ways around a square agree in the homotopy category. -/
theorem homMk_square_eq {X : SSet.{w}} (φ : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X) {a b c d : X _⦋0⦌}
    (top : SSet.Edge a b) (right : SSet.Edge b d) (left : SSet.Edge a c) (bot : SSet.Edge c d)
    (htop : top.edge = SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ φ))
    (hright : right.edge = SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ φ))
    (hleft : left.edge = SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ φ))
    (hbot : bot.edge = SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ φ)) :
    HomotopyCategory.homMk top.toTruncated ≫ HomotopyCategory.homMk right.toTruncated =
      HomotopyCategory.homMk left.toTruncated ≫ HomotopyCategory.homMk bot.toTruncated := by
  have key := SSet.homMk_square φ top right left bot
    (SSet.Edge.mk (SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ φ)) ?_ ?_) htop hright hleft hbot rfl
  · exact key.1.trans key.2.symm
  · rw [LanglandsSpectral.δ_one_yonedaEquiv, ← top.src_eq, htop,
      LanglandsSpectral.δ_one_yonedaEquiv, comp_lift_assoc, comp_lift_assoc, SSet.comp_const,
      Category.comp_id]
  · rw [LanglandsSpectral.δ_zero_yonedaEquiv, ← right.tgt_eq, hright,
      LanglandsSpectral.δ_zero_yonedaEquiv, comp_lift_assoc, comp_lift_assoc, SSet.comp_const,
      Category.comp_id]

/-- Points at the start of an interval. -/
theorem lift_const_zero {N : SSet.{w}} (g : C ⟶ N) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : C ⟶ Δ[1]) = g ≫ ι₀ := by
  ext : 1 <;> simp

/-- Points at the end of an interval. -/
theorem lift_const_one {N : SSet.{w}} (g : C ⟶ N) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : C ⟶ Δ[1]) = g ≫ ι₁ := by
  ext : 1 <;> simp

/-- A pair of maps followed by a map of its first member. -/
theorem lift_comp_lift_fst {A A' N : SSet.{w}} (u : C ⟶ A) (v : C ⟶ A') (g : A ⟶ N) :
    lift u v ≫ lift (fst A A' ≫ g) (snd A A') = lift (u ≫ g) v := by
  simp

section Operation

variable {b : Y ⟶ B ⊗ NFin.{w}} {α : double.{w} ⟶ 𝟭 FinPtd.{w}} {d₀ d₁ : Y ⟶ E}
  {d : Y ⊗ Δ[1] ⟶ E} (hd : IsOperation p b α d₀ d₁ d) {Θ : K ⊗ C ⟶ Y}
  (hΘ : Θ ≫ b = K ◁ ν ≫ a ▷ NFin.{w}) (δ : C ⟶ Δ[1])
  (h₀ : ∀ (e : K _⦋1⦌) (y : C _⦋0⦌), IsCoCartesianEdge p (d₀.app _ (Θ.app _ (e, C.σ 0 y))))
  (h₁ : ∀ (e : K _⦋1⦌) (y : C _⦋0⦌), IsCoCartesianEdge p (d₁.app _ (Θ.app _ (e, C.σ 0 y))))

include hd hΘ h₀ h₁ in
/-- Points moved by an operation on the values are a family of sections. -/
theorem isSectionFamily_operation :
    IsSectionFamily p a (lift ν δ ≫ nerveHomotopy α) (lift Θ (snd K C ≫ δ) ≫ d) where
  comp := by
    rw [Category.assoc, hd.comp_family, operationMap]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst_assoc, reassoc_of% hΘ]
      simp
    · rw [Category.assoc, Category.assoc, lift_snd]
      have e : lift Θ (snd K C ≫ δ) ≫ (b ≫ snd B NFin.{w}) ▷ Δ[1] = snd K C ≫ lift ν δ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp [reassoc_of% hΘ]
        · simp
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveHomotopy α) e).trans ?_)
      rw [whiskerRight_snd]
      exact (Category.assoc _ _ _).trans (whiskerLeft_snd _ _).symm
  isCoCartesianEdge e y := by
    have key : ∀ (t : (Δ[1] : SSet.{w}) _⦋0⦌) (u : Y _⦋1⦌), IsCoCartesianEdge p (d₀.app _ u) →
        IsCoCartesianEdge p (d₁.app _ u) →
          IsCoCartesianEdge p (d.app _ (u, (Δ[1] : SSet.{w}).σ 0 t)) := fun t u k₀ k₁ => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      have e : ∀ v : (Δ[1] : SSet.{w}) _⦋0⦌, d.app _ (u, (Δ[1] : SSet.{w}).σ 0 v) =
          (lift (𝟙 Y) (SSet.const v) ≫ d).app _ u := fun v => by
        rw [NatTrans.comp_app_apply, lift_id_const_app_one]
      rw [e]
      fin_cases i
      · exact (congrArg (fun g : Y ⟶ E => IsCoCartesianEdge p (g.app _ u)) hd.start).mpr k₀
      · exact (congrArg (fun g : Y ⟶ E => IsCoCartesianEdge p (g.app _ u)) hd.finish).mpr k₁
    have h := key (δ.app _ y) _ (h₀ e y) (h₁ e y)
    rwa [← σ_naturality_apply] at h

include hd in
/-- The points of an operation at its start. -/
theorem whiskerLeft_operation_zero {C' : SSet.{w}} (φ : C' ⟶ C)
    (hφ : φ ≫ δ = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) :
    K ◁ φ ≫ lift Θ (snd K C ≫ δ) ≫ d = (K ◁ φ ≫ Θ) ≫ d₀ ∧
      φ ≫ lift ν δ ≫ nerveHomotopy α = (φ ≫ ν) ≫ (nerveMap double.{w} : NFin.{w} ⟶ NFin.{w}) := by
  refine ⟨?_, ?_⟩
  · rw [← hd.start, ← Category.assoc, ← Category.assoc, comp_lift, whiskerLeft_snd_assoc, hφ,
      SSet.comp_const, lift_const_zero]
  · refine Eq.trans ?_ (congrArg ((φ ≫ ν) ≫ ·) (ι₀_nerveHomotopy α))
    refine (Category.assoc _ _ _).symm.trans
      (Eq.trans (congrArg (· ≫ nerveHomotopy α) ?_) (Category.assoc _ _ _))
    rw [comp_lift, hφ]
    exact lift_const_zero _

include hd in
/-- The points of an operation at its end. -/
theorem whiskerLeft_operation_one {C' : SSet.{w}} (φ : C' ⟶ C)
    (hφ : φ ≫ δ = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) :
    K ◁ φ ≫ lift Θ (snd K C ≫ δ) ≫ d = (K ◁ φ ≫ Θ) ≫ d₁ ∧
      φ ≫ lift ν δ ≫ nerveHomotopy α = φ ≫ ν := by
  refine ⟨?_, ?_⟩
  · rw [← hd.finish, ← Category.assoc, ← Category.assoc, comp_lift, whiskerLeft_snd_assoc, hφ,
      SSet.comp_const, lift_const_one]
  · refine Eq.trans ?_ ((congrArg ((φ ≫ ν) ≫ ·) (ι₁_nerveHomotopy α)).trans (Category.comp_id _))
    refine (Category.assoc _ _ _).symm.trans
      (Eq.trans (congrArg (· ≫ nerveHomotopy α) ?_) (Category.assoc _ _ _))
    rw [comp_lift, hφ]
    exact lift_const_one _

omit hd in
/-- The points at the start of the operations are a family of sections. -/
theorem isSectionFamily_start (hd₀ : d₀ ≫ p = b ≫ doubleMap B)
    (hΘ : Θ ≫ b = K ◁ ν ≫ a ▷ NFin.{w})
    (h₀ : ∀ (e : K _⦋1⦌) (y : C _⦋0⦌), IsCoCartesianEdge p (d₀.app _ (Θ.app _ (e, C.σ 0 y)))) :
    IsSectionFamily p a (ν ≫ (nerveMap double.{w} : NFin.{w} ⟶ NFin.{w})) (Θ ≫ d₀) where
  comp := by
    have key : ∀ {N : SSet.{w}} (ν : C ⟶ N) (μ : N ⟶ N),
        K ◁ ν ≫ a ▷ N ≫ B ◁ μ = K ◁ (ν ≫ μ) ≫ a ▷ N := fun ν μ => by
      rw [← MonoidalCategory.whisker_exchange, MonoidalCategory.whiskerLeft_comp_assoc]
    rw [Category.assoc, hd₀, reassoc_of% hΘ, doubleMap]
    exact key ν _
  isCoCartesianEdge := h₀

end Operation

/-- Equal families have equal maps to the sections. -/
theorem IsSectionFamily.value_congr {ν' : C ⟶ NFin.{w}} {T T' : K ⊗ C ⟶ E}
    (h : IsSectionFamily p a ν T) (h' : IsSectionFamily p a ν' T') (e : T = T') (e' : ν = ν') :
    h.value = h'.value := by
  subst e e'
  rfl

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {s : partPoints ω σ ⟶ E}

/-- The values of a section at the points over a family of parts are a family of sections. -/
theorem partsValue_eq_value (γ : C ⟶ nerve (SubOperation π σ)) (H : K ⊗ C ⟶ W)
    (hω : H ≫ ω = snd K C ≫ γ ≫ nerveMap (SubOperation.toOperation σ))
    (hβ : H ≫ β = fst K C ≫ a) (hs : IsCorrespondenceSection ω β p σ s) {T : K ⊗ C ⟶ E}
    (h : IsSectionFamily p a ν T) (e : partsPoints γ H hω ≫ s = T) (e' : partsPositions γ = ν) :
    partsValue γ H hω a hβ hs = h.value := by
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_partsValue, h.uncurry_value, e]
  · exact (partsValue_proj γ H hω a hβ hs).trans (e'.trans h.value_proj.symm)

variable {x y : SubOperation π σ} {f : x ⟶ y} (h : PartTransport ω β f)

/-- The path of a transport starts at the points over the first part. -/
theorem whiskerLeft_zero_partsPoints (L : SSet.{w}) :
    partSpace ω x ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : L ⟶ Δ[1]) ≫
      partsPoints (partEdge f) h.path h.path_toOperation = fst _ _ ≫ toPoints ω σ x := by
  have e : partSpace ω x ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : L ⟶ Δ[1]) =
      fst (partSpace ω x) L ≫ ι₀ := by
    ext : 1 <;> simp
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, whiskerLeft_snd_assoc, SSet.const_comp,
      yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq, Category.assoc, toPoints,
      pullback.lift_fst]
    rfl
  · rw [Category.assoc, pullback.lift_snd, e, Category.assoc, h.ι₀_path, Category.assoc,
      toPoints_snd]

/-- The path of a transport ends at the points over the second part. -/
theorem whiskerLeft_one_partsPoints (L : SSet.{w}) :
    partSpace ω x ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : L ⟶ Δ[1]) ≫
      partsPoints (partEdge f) h.path h.path_toOperation =
        h.target ▷ L ≫ fst _ _ ≫ toPoints ω σ y := by
  have e : partSpace ω x ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : L ⟶ Δ[1]) =
      fst (partSpace ω x) L ≫ ι₁ := by
    ext : 1 <;> simp
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, whiskerLeft_snd_assoc, SSet.const_comp,
      yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq, Category.assoc, Category.assoc, toPoints,
      pullback.lift_fst]
    rfl
  · rw [Category.assoc, pullback.lift_snd, e, Category.assoc, h.ι₁_path, Category.assoc,
      Category.assoc, toPoints_snd, whiskerRight_fst_assoc]

/-- The points over a part, as those over a constant family of parts. -/
theorem partsPoints_partVertex (x : SubOperation π σ) :
    partsPoints (partVertex x) (fst (partSpace ω x) Δ[0] ≫ pullback.snd _ _)
      (partVertex_toOperation x) = fst _ _ ≫ toPoints ω σ x := by
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst, Category.assoc, toPoints, pullback.lift_fst]
    rfl
  · rw [pullback.lift_snd, Category.assoc, toPoints_snd]

/-- The pointed set of a part. -/
abbrev partIndex (x : SubOperation π σ) (L : SSet.{w}) : L ⟶ NFin.{w} :=
  SSet.const (nerveEquiv.symm ((SubOperation.toFinPtd σ).obj x))

/-- The positions of a part, as those of a constant family of parts. -/
theorem partsPositions_partVertex (x : SubOperation π σ) :
    partsPositions (partVertex x) = partIndex x Δ[0] :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The points over a part lie over its space and its pointed set. -/
theorem toPoints_base (x : SubOperation π σ) (L : SSet.{w}) :
    (fst (partSpace ω x) L ≫ toPoints ω σ x) ≫ partPoints.base ω β σ =
      partSpace ω x ◁ partIndex x L ≫ partSpace.base ω β x ▷ NFin.{w} := by
  rw [partPoints.base]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, whiskerRight_fst,
      whiskerLeft_fst_assoc, reassoc_of% (toPoints_snd (ω := ω) x)]
  · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, whiskerRight_snd,
      whiskerLeft_snd]
    have e : (SSet.const (nerveEquiv.symm x) : partSpace ω x ⟶ nerve (SubOperation π σ)) ≫
        (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}) = partIndex x _ :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
    exact congrArg (fst _ _ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans e)

/-- Edges of points that stay over one part keep the level. -/
theorem isLevelEdge_toPoints (x : SubOperation π σ) (e : (partSpace ω x) _⦋1⦌) :
    SubOperation.IsLevelEdge ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _
      ((toPoints ω σ x).app _ e)) :=
  congrArg SubOperation.level ((fst_toPoints_obj x e 0).trans (fst_toPoints_obj x e 1).symm)

/-- Edges of points over a family of parts that stay at one index keep the level. -/
theorem isLevelEdge_partsPoints (γ : C ⟶ nerve (SubOperation π σ)) (H : K ⊗ C ⟶ W)
    (hω : H ≫ ω = snd K C ≫ γ ≫ nerveMap (SubOperation.toOperation σ)) (e : K _⦋1⦌)
    (y : C _⦋0⦌) :
    SubOperation.IsLevelEdge ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _
      ((partsPoints γ H hω).app _ (e, C.σ 0 y))) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst (f := nerveMap (SubOperation.toOperation σ)) (g := ω)
      (snd K C ≫ γ) H _ : partsPoints γ H hω ≫ _ = _) (op ⦋1⦌))
    ((e, C.σ 0 y) : (K ⊗ C) _⦋1⦌)
  refine (congrArg SubOperation.IsLevelEdge h).mpr ?_
  exact (congrArg SubOperation.IsLevelEdge
    (NatTrans.naturality_apply γ (SimplexCategory.σ 0).op y)).mpr rfl

section Square

variable {d₀ : partPoints ω σ ⟶ E} (hd₀ : d₀ ≫ p = partPoints.base ω β σ ≫ doubleMap B)
  (hc₀ : ∀ e : (partPoints ω σ) _⦋1⦌,
    SubOperation.IsLevelEdge ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e) →
      IsCoCartesianEdge p (d₀.app _ e))

include hd₀ hc₀ in
/-- The doubled values at a part. -/
theorem isSectionFamily_startPart (x : SubOperation π σ) :
    IsSectionFamily p (partSpace.base ω β x)
      (partIndex x Δ[0] ≫ (nerveMap double.{w} : NFin.{w} ⟶ NFin.{w}))
      ((fst _ _ ≫ toPoints ω σ x) ≫ d₀) :=
  isSectionFamily_start hd₀ (toPoints_base x _) fun e _ => hc₀ _ (isLevelEdge_toPoints x e)

include hd₀ hc₀ in
/-- The doubled values along a map of parts. -/
theorem isSectionFamily_startPath :
    IsSectionFamily p (partSpace.base ω β x)
      (partsPositions (partEdge f) ≫ (nerveMap double.{w} : NFin.{w} ⟶ NFin.{w}))
      (partsPoints (partEdge f) h.path h.path_toOperation ≫ d₀) :=
  isSectionFamily_start hd₀ (partsPoints_base _ _ _ _ h.path_base) fun e y =>
    hc₀ _ (isLevelEdge_partsPoints _ _ _ e y)

/-- The positions along a map of parts start at those of the first. -/
theorem const_zero_partsPositions (L : SSet.{w}) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : L ⟶ Δ[1]) ≫
      partsPositions (partEdge f) = partIndex x L := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  refine (NatTrans.comp_app_apply _ _ _ _).trans ((congrArg _
    ((yonedaEquiv_symm_app_zero _).trans (nerve.edgeMk f).src_eq)).trans ?_)
  exact ComposableArrows.ext₀ rfl

/-- The positions along a map of parts end at those of the second. -/
theorem const_one_partsPositions (L : SSet.{w}) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : L ⟶ Δ[1]) ≫
      partsPositions (partEdge f) = partIndex y L := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  refine (NatTrans.comp_app_apply _ _ _ _).trans ((congrArg _
    ((yonedaEquiv_symm_app_one _).trans (nerve.edgeMk f).tgt_eq)).trans ?_)
  exact ComposableArrows.ext₀ rfl

/-- The edge of doubled values of a transport. -/
def startEdge : SSet.Edge
    (SSet.yonedaEquiv (isSectionFamily_startPart hd₀ hc₀ x).value)
    ((h.restrict p).app _ (SSet.yonedaEquiv (isSectionFamily_startPart hd₀ hc₀ y).value)) :=
  Edge.mk (SSet.yonedaEquiv (isSectionFamily_startPath h hd₀ hc₀).value)
    (by
      refine (LanglandsSpectral.δ_one_yonedaEquiv _).trans (congrArg SSet.yonedaEquiv ?_)
      rw [← IsSectionFamily.value_whiskerLeft]
      refine IsSectionFamily.value_congr _ _ ?_ ?_
      · rw [← Category.assoc, whiskerLeft_zero_partsPoints]
      · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (const_zero_partsPositions _)))
    (by
      refine (LanglandsSpectral.δ_zero_yonedaEquiv _).trans
        (Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _))
      rw [← IsSectionFamily.value_whiskerLeft, ← IsSectionFamily.value_pullback]
      refine IsSectionFamily.value_congr _ _ ?_ ?_
      · rw [← Category.assoc, whiskerLeft_one_partsPoints]
        simp only [Category.assoc]
      · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (const_one_partsPositions _)))

variable {α : double.{w} ⟶ 𝟭 FinPtd.{w}} {d : partPoints ω σ ⊗ Δ[1] ⟶ E}
  (hd : IsOperation p (partPoints.base ω β σ) α d₀ s d) (hs : IsCorrespondenceSection ω β p σ s)

include hc₀ hd hs in
/-- The operation at a part. -/
theorem isSectionFamily_operationPart (x : SubOperation π σ) :
    IsSectionFamily p (partSpace.base ω β x) (lift (partIndex x Δ[1]) (𝟙 _) ≫ nerveHomotopy α)
      (lift (fst _ _ ≫ toPoints ω σ x) (snd _ _ ≫ 𝟙 _) ≫ d) :=
  isSectionFamily_operation hd (toPoints_base x _) (𝟙 _)
    (fun e _ => hc₀ _ (isLevelEdge_toPoints x e)) fun e _ => hs.2 _ (isLevelEdge_toPoints x e)

include hc₀ hd hs in
/-- The operation along a map of parts. -/
theorem isSectionFamily_operationPath :
    IsSectionFamily p (partSpace.base ω β x)
      (lift (fst Δ[1] Δ[1] ≫ partsPositions (partEdge f)) (snd _ _) ≫ nerveHomotopy α)
      (lift (partSpace ω x ◁ fst Δ[1] Δ[1] ≫ partsPoints (partEdge f) h.path h.path_toOperation)
        (snd _ _ ≫ snd _ _) ≫ d) :=
  isSectionFamily_operation hd
    (by
      rw [Category.assoc, partsPoints_base _ _ _ _ h.path_base,
        MonoidalCategory.whiskerLeft_comp_assoc])
    (snd _ _) (fun e y => hc₀ _ (isLevelEdge_partsPoints _ _ _ e y.1))
    fun e y => hs.2 _ (isLevelEdge_partsPoints _ _ _ e y.1)

/-- The edge of the operation at a part. -/
def operationEdge (x : SubOperation π σ) : SSet.Edge
    (SSet.yonedaEquiv (isSectionFamily_startPart hd₀ hc₀ x).value)
    (SSet.yonedaEquiv (partValue x hs)) :=
  Edge.mk (SSet.yonedaEquiv (isSectionFamily_operationPart hc₀ hd hs x).value)
    (by
      refine (LanglandsSpectral.δ_one_yonedaEquiv _).trans (congrArg SSet.yonedaEquiv ?_)
      rw [← IsSectionFamily.value_whiskerLeft]
      have h := whiskerLeft_operation_zero (K := partSpace ω x) (ν := partIndex x Δ[1]) hd
        (Θ := fst _ _ ≫ toPoints ω σ x) (𝟙 _)
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{w}) ⟶ _)
        (Category.comp_id _)
      exact IsSectionFamily.value_congr _ _ h.1 h.2)
    (by
      refine (LanglandsSpectral.δ_zero_yonedaEquiv _).trans (congrArg SSet.yonedaEquiv ?_)
      rw [← IsSectionFamily.value_whiskerLeft]
      have h := whiskerLeft_operation_one (K := partSpace ω x) (ν := partIndex x Δ[1]) hd
        (Θ := fst _ _ ≫ toPoints ω σ x) (𝟙 _)
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{w}) ⟶ _)
        (Category.comp_id _)
      refine (partsValue_eq_value _ _ _ _ hs _ ?_ ?_).symm
      · refine Eq.trans (congrArg (· ≫ s) (partsPoints_partVertex x)) (Eq.trans ?_ h.1.symm)
        rw [whiskerLeft_fst_assoc]
      · exact (partsPositions_partVertex x).trans ((SSet.comp_const _ _).symm.trans h.2.symm))

/-- The doubled values at a part in the homotopy category. -/
abbrev startObj (x : SubOperation π σ) : PartSections ω β p x :=
  HomotopyCategory.mk (SSet.yonedaEquiv (isSectionFamily_startPart hd₀ hc₀ x).value)

/-- The arrow of doubled values of a transport. -/
def startHom : startObj hd₀ hc₀ x ⟶ (h.pullFunctor p).obj (startObj hd₀ hc₀ y) :=
  HomotopyCategory.homMk (startEdge h hd₀ hc₀).toTruncated

/-- The arrow of the operation at a part. -/
def operationHom (x : SubOperation π σ) : startObj hd₀ hc₀ x ⟶ valueObj hs x :=
  HomotopyCategory.homMk (operationEdge hd₀ hc₀ hd hs x).toTruncated

/-- **The operation commutes with the arrows of a map of parts.** -/
theorem startHom_comp :
    startHom h hd₀ hc₀ ≫ (h.pullFunctor p).map (operationHom hd₀ hc₀ hd hs y) =
      operationHom hd₀ hc₀ hd hs x ≫ h.valueHom hs := by
  have Q := isSectionFamily_operationPath h hc₀ hd hs
  refine homMk_square_eq Q.value (startEdge h hd₀ hc₀)
    ((operationEdge hd₀ hc₀ hd hs y).map (h.restrict p)) (operationEdge hd₀ hc₀ hd hs x)
    (h.valueEdge hs) (congrArg SSet.yonedaEquiv ?_)
    ?_ (congrArg SSet.yonedaEquiv ?_) (congrArg SSet.yonedaEquiv ?_)
  · rw [← IsSectionFamily.value_whiskerLeft]
    obtain ⟨e₁, e₂⟩ := whiskerLeft_operation_zero (K := partSpace ω x)
      (ν := fst Δ[1] Δ[1] ≫ partsPositions (partEdge f)) hd
      (Θ := partSpace ω x ◁ fst Δ[1] Δ[1] ≫ partsPoints (partEdge f) h.path h.path_toOperation)
      (snd _ _) (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (lift_snd _ _)
    refine IsSectionFamily.value_congr _ _ (Eq.trans ?_ e₁.symm) (Eq.trans ?_ e₂.symm)
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    · rw [lift_fst_assoc, Category.id_comp]
      rfl
  · refine Eq.trans (SSet.yonedaEquiv_comp (isSectionFamily_operationPart hc₀ hd hs y).value
      (h.restrict p)).symm (congrArg SSet.yonedaEquiv ?_)
    rw [← IsSectionFamily.value_whiskerLeft, ← IsSectionFamily.value_pullback]
    refine IsSectionFamily.value_congr _ _ ?_ ?_
    · simp only [← Category.assoc]
      refine congrArg (· ≫ d) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, Category.assoc, lift_fst, lift_fst,
          ← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst, whiskerLeft_one_partsPoints]
      · simp
    · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveHomotopy α) ?_) |>.symm
      exact (lift_comp_lift_fst _ _ _).trans (congrArg (lift · _) (const_one_partsPositions _))
  · rw [← IsSectionFamily.value_whiskerLeft]
    refine IsSectionFamily.value_congr _ _ ?_ ?_
    · simp only [← Category.assoc]
      refine congrArg (· ≫ d) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, lift_fst, lift_fst,
          ← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst, whiskerLeft_zero_partsPoints]
      · simp
    · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveHomotopy α) ?_) |>.symm
      exact (lift_comp_lift_fst _ _ _).trans (congrArg (lift · _) (const_zero_partsPositions _))
  · rw [← IsSectionFamily.value_whiskerLeft]
    obtain ⟨e₁, e₂⟩ := whiskerLeft_operation_one (K := partSpace ω x)
      (ν := fst Δ[1] Δ[1] ≫ partsPositions (partEdge f)) hd
      (Θ := partSpace ω x ◁ fst Δ[1] Δ[1] ≫ partsPoints (partEdge f) h.path h.path_toOperation)
      (snd _ _) (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (lift_snd _ _)
    refine partsValue_eq_value _ _ _ _ hs _ (Eq.trans ?_ e₁.symm) (Eq.trans ?_ e₂.symm)
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    · rw [lift_fst_assoc, Category.id_comp]

/-- The arrow of doubled values lies over the doubled map of positions. -/
theorem isHomLift_startHom :
    (PartSections.index ω β p x).IsHomLift (double.map ((SubOperation.toFinPtd σ).map f))
      (startHom h hd₀ hc₀) := by
  refine isHomLift_homMk _ (startEdge h hd₀ hc₀) _ ?_
  refine (SSet.yonedaEquiv_comp (isSectionFamily_startPath h hd₀ hc₀).value _).symm.trans
    ((congrArg SSet.yonedaEquiv (isSectionFamily_startPath h hd₀ hc₀).value_proj).trans ?_)
  refine (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans
    ((SSet.yonedaEquiv_comp _ _).trans ?_)
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The arrow of the operation lies over the natural map of pointed sets. -/
theorem isHomLift_operationHom (x : SubOperation π σ) :
    (PartSections.index ω β p x).IsHomLift (α.app ((SubOperation.toFinPtd σ).obj x))
      (operationHom hd₀ hc₀ hd hs x) := by
  refine isHomLift_homMk _ (operationEdge hd₀ hc₀ hd hs x) _ ?_
  refine (SSet.yonedaEquiv_comp (isSectionFamily_operationPart hc₀ hd hs x).value _).symm.trans
    ((congrArg SSet.yonedaEquiv (isSectionFamily_operationPart hc₀ hd hs x).value_proj).trans ?_)
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id _

/-- The arrow of the operation is universal. -/
theorem isUniversalArrow_operationHom [Quasicategory B] (hq : IsCoCartesianFamily p)
    (x : SubOperation π σ) :
    IsUniversalArrow (PartSections.index ω β p x) (operationHom hd₀ hc₀ hd hs x) := by
  refine isUniversalArrow_edgeClass (sectionsCategory hq (partSpace.base ω β x))
    (e := operationEdge hd₀ hc₀ hd hs x) ?_
  have := quasicategory_tensor_NFin B
  refine (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_
  have hu := congrArg (fun r => r.app (op ⦋1⦌)
      ((partSpace ω x).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))
    (isSectionFamily_operationPart hc₀ hd hs x).uncurry_value
  rw [uncurry_eq_familiesMap] at hu
  refine Eq.mpr (congrArg (IsCoCartesianEdge p) hu) ?_
  refine (congrArg (IsCoCartesianEdge p) ?_).mp (hd.component ((toPoints ω σ x).app _ v))
  exact congrArg (fun z => d.app (op ⦋1⦌) (z, SSet.yonedaEquiv (𝟙 Δ[1])))
    ((InfinityCat.const_app_one (A := (Δ[1] : SSet.{w})) ((toPoints ω σ x).app _ v)
      (SSet.yonedaEquiv (𝟙 Δ[1]))).trans (σ_naturality_apply (toPoints ω σ x) 0 v).symm)

end Square

end SatakeTheory

end
