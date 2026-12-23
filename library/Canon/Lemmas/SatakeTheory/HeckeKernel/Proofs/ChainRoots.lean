import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.CurveRoots
import Canon.Lemmas.SatakeTheory.HeckeKernel.EndRoots
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.StepFunctor

/-!
# Chains with roots by which one Hecke colour acts

A chain with roots of a line over an operation by which one colour acts is a modification with
roots of the line at both bundles and a tuple of points at all labels.

## Main definitions

* `SatakeTheory.HeckeKernel.chainRoots`: the modification of a chain with the roots at its ends and
  its tuple.

## Main results

* `SatakeTheory.HeckeKernel.faithful_chainRoots`, `SatakeTheory.HeckeKernel.full_chainRoots`
* `SatakeTheory.HeckeKernel.reachesPoints_chainRoots`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre LanglandsTheory.BunPicard

namespace SatakeTheory.HeckeKernel

section Two

/-- A family over a type with two elements, from its values. -/
theorem exists_family_of_two {α : Type*} {P : α → Type*} {s f : α} (h : ∀ D, D = s ∨ D = f)
    (hne : f ≠ s) (x : P s) (y : P f) : ∃ u : ∀ D, P D, u s = x ∧ u f = y := by
  classical
  refine ⟨fun D => if hD : D = s then hD ▸ x else (h D).resolve_left hD ▸ y, ?_, ?_⟩
  · exact dif_pos rfl
  · exact dif_neg hne

/-- The two cuts of a step differ. -/
theorem IsStep.finish_ne_start {ρ : ModuleOperation.{u + 1}} {ι : Type u} {l : ι → Fin ρ.tgt.size}
    (h : IsStep l) : finish ρ ≠ GlobalCut.start ρ := fun e => by
  obtain ⟨a, ha, -⟩ := h.exists_actingInputs
  have h₁ : a ∈ (finish ρ).1.inputs := ha.ge (Set.mem_singleton a)
  rw [e] at h₁
  exact h₁

end Two

section Elements

variable {k : Type u} [CommRing k]

/-- Elements with a morphism over an identity are equal, and the morphism is the identity. -/
theorem eq_of_isHomLift_id {F : CommAlgCat.{u} k ⥤ Type u} {R : CommAlgCat.{u} k} {x y : F.obj R}
    (i : @Quiver.Hom (ClassicalPrestack.ofFunctor F).obj _ ⟨R, x⟩ ⟨R, y⟩)
    (h : (ClassicalPrestack.ofFunctor F).p.IsHomLift (𝟙 R) i) : i.val = 𝟙 R ∧ x = y := by
  have hv : i.val = 𝟙 R :=
    (IsHomLift.fac' (ClassicalPrestack.ofFunctor F).p (𝟙 R) i).trans (by simp; rfl)
  have := i.2
  rw [hv, F.map_id] at this
  exact ⟨hv, this⟩

end Elements

section Projection

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (L : StackLine (bunStack X G))
  {ρ : ModuleOperation.{u + 1}}

/-- The bundle under the root at a cut is that of the chain. -/
def rootFunctorProj (c : GlobalCut ρ) : (forgetCurveRoots L ρ).comp (cutFunctor c) ⟶
    (rootFunctor L c).comp (squareRootGerbeProj L) where
  app a := 𝟙 ((cutFunctor c).obj ((forgetCurveRoots L ρ).obj a))
  naturality _ _ φ := (Category.comp_id _).trans
    ((rootHom_point φ c).symm.trans (Category.id_comp _).symm)
  isHomLift' _ := IsHomLift.id rfl

end Projection

section Step

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  (L : StackLine (bunStack X (hopfGroup k H)))

/-- The modifications with roots of a line at both bundles. -/
abbrev rootedModification : ClassicalPrestack k :=
  endRoots (heckeSource X (hopfGroup k H) ι) (heckeModified X (hopfGroup k H) ι) L

/-- The tuple of points of a modification with roots. -/
abbrev rootedModificationPoints : (rootedModification (ι := ι) L).toBasedCategory ⥤ᵇ
    (pointsStack X ι).toBasedCategory :=
  (ClassicalPrestack.fiberProductFst _ _).comp ((ClassicalPrestack.fiberProductFst _ _).comp
    (heckePoints X (hopfGroup k H) ι))

/-- **The modification of a chain with roots, with the roots at its ends.** -/
def chainEnds (h : IsStep l) : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
    (rootedModification (ι := ι) L).toBasedCategory :=
  pairLift (p := (ClassicalPrestack.fiberProductFst _ _).comp (heckeSource X (hopfGroup k H) ι))
    (pairLift (p := heckeModified X (hopfGroup k H) ι)
      ((forgetCurveRoots L ρ).comp (stepFunctor X H h)) (rootFunctor L (finish ρ))
      (rootFunctorProj L (finish ρ)))
    (rootFunctor L (GlobalCut.start ρ)) (rootFunctorProj L (GlobalCut.start ρ))

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Fintype ι] in
variable (X l) in
/-- The map from the tuples at all labels to those at the labels of a step. -/
abbrev stepTuple : (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).toBasedCategory ⥤ᵇ
    (pointsStack X ι).toBasedCategory :=
  pointsStackMap X fun i => ULift.up.{u} (l i)

/-- The points of the modification of a chain are those at the labels. -/
def chainEndsPoints (h : IsStep l) : (chainEnds L h).comp (rootedModificationPoints L) ⟶
    ((forgetCurveRoots L ρ).comp (tupleFunctor X (hopfGroup k H) ρ)).comp (stepTuple X l) where
  app a := 𝟙 ((stepTuple X l).obj ((tupleFunctor X (hopfGroup k H) ρ).obj
    ((forgetCurveRoots L ρ).obj a)))
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  isHomLift' _ := IsHomLift.id rfl

variable (l) in
/-- The modifications with roots at both bundles and a tuple of points with theirs. -/
abbrev stepTarget : ClassicalPrestack k :=
  ClassicalPrestack.fiberProduct (rootedModificationPoints (ι := ι) L) (stepTuple X l)

/-- **The modification of a chain with roots, with the roots at its ends and its tuple.** -/
def chainRoots (h : IsStep l) :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ (stepTarget l L).toBasedCategory :=
  pairLift (p := rootedModificationPoints L) (q := stepTuple X l) (chainEnds L h)
    ((forgetCurveRoots L ρ).comp (tupleFunctor X (hopfGroup k H) ρ)) (chainEndsPoints L h)

/-- It is faithful. -/
theorem faithful_chainRoots (h : IsStep l) : (chainRoots L h).toFunctor.Faithful where
  map_injective {a b φ ψ} e := by
    have e₁ := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e
    have e₀ := congrArg ClassicalPrestack.FiberProductPoint.Hom.snd e₁
    have e₂ := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e₁
    have e₃ := congrArg ClassicalPrestack.FiberProductPoint.Hom.snd e₂
    refine hom_ext_rootHom (stepFunctor_map_injective h
      (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e₂)) fun D => ?_
    rcases h.eq_start_or_eq_finish D with rfl | rfl
    exacts [e₀, e₃]

/-- It is full. -/
theorem full_chainRoots (h : IsStep l) : (chainRoots L h).toFunctor.Full where
  map_surjective {a b} m := by
    let a' := (forgetCurveRoots L ρ).obj a
    let b' := (forgetCurveRoots L ρ).obj b
    let m₂ : (stepFunctor X H h).obj a' ⟶ (stepFunctor X H h).obj b' := m.fst.fst.fst
    let τ : (tupleFunctor X (hopfGroup k H) ρ).obj a' ⟶ (tupleFunctor X (hopfGroup k H) ρ).obj b' :=
      m.snd
    let m₁ : a.1.rootPoint (cutAt a' (finish ρ)) ⟶ b.1.rootPoint (cutAt b' (finish ρ)) :=
      m.fst.fst.snd
    let m₀ : a.1.rootPoint (cutAt a' (GlobalCut.start ρ)) ⟶
      b.1.rootPoint (cutAt b' (GlobalCut.start ρ)) := m.fst.snd
    have h₁ : m₁.point = (heckeModified X (hopfGroup k H) ι).map m₂ :=
      ((Category.comp_id _).symm.trans (m.fst.fst.w.trans (Category.id_comp _))).symm
    have h₀ : m₀.point = (heckeSource X (hopfGroup k H) ι).map m₂ :=
      ((Category.comp_id _).symm.trans (m.fst.w.trans (Category.id_comp _))).symm
    have hτ : HeckePoint.Hom.map m₂ = τ.val :=
      congrArg Subtype.val ((Category.comp_id _).symm.trans (m.w.trans (Category.id_comp _)))
    obtain ⟨φ, hφ⟩ := exists_map_stepFunctor h m₂ τ hτ
    obtain ⟨u, hu₀, hu₁⟩ := exists_family_of_two (P := fun D =>
      a.1.rootPoint (cutAt a' D) ⟶ b.1.rootPoint (cutAt b' D)) h.eq_start_or_eq_finish
      h.finish_ne_start m₀ m₁
    have hu : ∀ D, (u D).point = (cutFunctor D).map φ := fun D => by
      rcases h.eq_start_or_eq_finish D with rfl | rfl
      · rw [hu₀, h₀, ← hφ]
        rfl
      · rw [hu₁, h₁, ← hφ]
        rfl
    obtain ⟨χ, hχ, hχ'⟩ := exists_rootHom_eq φ u hu
    have e₂ : (stepFunctor X H h).map ((forgetCurveRoots L ρ).map χ) = m₂ :=
      (congrArg (fun z => (stepFunctor X H h).map z) hχ).trans hφ
    have e₃ : (tupleFunctor X (hopfGroup k H) ρ).map ((forgetCurveRoots L ρ).map χ) = τ :=
      CategoryOfElements.ext _ _ _ ((congrArg (fun z => HeckePoint.Hom.map z) e₂).trans hτ)
    exact ⟨χ, ClassicalPrestack.FiberProductPoint.Hom.ext
      (ClassicalPrestack.FiberProductPoint.Hom.ext
        (ClassicalPrestack.FiberProductPoint.Hom.ext e₂ ((hχ' _).trans hu₁))
        ((hχ' _).trans hu₀)) e₃⟩

/-- Every modification with a tuple of points and roots at both bundles is that of a chain. -/
theorem exists_rootedChain (h : IsStep l) {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    {S Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
    (β : S.pullback (offLabels l x) ≅ Q.pullback (offLabels l x)) (γ δ : SquareRootPoint L)
    (u₀ : γ.point ⟶ (heckeSource X (hopfGroup k H) ι).obj ⟨R, fun i => x (l i), S, Q, β⟩)
    (u₁ : δ.point ⟶ (heckeModified X (hopfGroup k H) ι).obj ⟨R, fun i => x (l i), S, Q, β⟩) :
    ∃ (b : (rootedCurveFibre L ρ).obj) (e : R = b.1.chain.algebra)
      (g : (⟨R, fun i => x (l i), S, Q, β⟩ : HeckePoint X (hopfGroup k H) ι) ⟶
        (stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj b))
      (n₀ : γ ⟶ b.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj b) (GlobalCut.start ρ)))
      (n₁ : δ ⟶ b.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj b) (finish ρ))),
      HeckePoint.Hom.map g = eqToHom e ∧
        (∀ j, b.1.chain.points (labelAt ((forgetCurveRoots L ρ).obj b) j) =
          testHom (eqToHom e) ≫ x j) ∧
        n₀.point = u₀ ≫ (heckeSource X (hopfGroup k H) ι).map g ∧
        n₁.point = u₁ ≫ (heckeModified X (hopfGroup k H) ι).map g := by
  obtain ⟨a, e, g, hg, ha⟩ := exists_hom_stepFunctor h x β
  obtain ⟨R₀, n₀, hn₀⟩ := exists_rootAt_push γ (b := (cutFunctor (GlobalCut.start ρ)).obj a)
    (u₀ ≫ (heckeSource X (hopfGroup k H) ι).map g)
  obtain ⟨R₁, n₁, hn₁⟩ := exists_rootAt_push δ (b := (cutFunctor (finish ρ)).obj a)
    (u₁ ≫ (heckeModified X (hopfGroup k H) ι).map g)
  obtain ⟨Rt, rfl, rfl⟩ := exists_family_of_two (P := fun D => RootAt L ((cutFunctor D).obj a))
    h.eq_start_or_eq_finish h.finish_ne_start R₀ R₁
  obtain ⟨m₀, hm₀⟩ := exists_withRootsHom a Rt (GlobalCut.start ρ)
  obtain ⟨m₁, hm₁⟩ := exists_withRootsHom a Rt (finish ρ)
  refine ⟨withRoots a Rt, e, g, n₀ ≫ m₀, n₁ ≫ m₁, hg, ha, ?_, ?_⟩
  · exact (congrArg₂ (· ≫ ·) hn₀ hm₀).trans (Category.comp_id _)
  · exact (congrArg₂ (· ≫ ·) hn₁ hm₁).trans (Category.comp_id _)

/-- It reaches every point. -/
theorem reachesPoints_chainRoots (h : IsStep l) : ReachesPoints (chainRoots L h) :=
  reachesPoints_of_exists_hom fun w => by
    obtain ⟨⟨⟨P, δ, i₁, h₁⟩, γ, i₀, h₀⟩, ⟨R', x⟩, i, hi⟩ := w
    obtain ⟨R, y, S, Q, β⟩ := P
    have hR : R' = R := ClassicalPrestack.FiberProductPoint.base_eq
      (F := rootedModificationPoints L) (G := stepTuple X l) ⟨_, ⟨R', x⟩, i, hi⟩
    subst hR
    obtain ⟨hv, hy⟩ : i.hom.val = 𝟙 R' ∧ y = fun i => x ⟨l i⟩ := eq_of_isHomLift_id _ hi
    subst hy
    let x' : Fin ρ.tgt.size → (testScheme R' ⟶ X) := fun j => x ⟨j⟩
    obtain ⟨b, e, g, n₀, n₁, hg, hx, hn₀, hn₁⟩ := exists_rootedChain L h x' β γ δ i₀.inv i₁.inv
    let τ : @Quiver.Hom (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).obj _ ⟨R', x⟩
        ((tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj b)) :=
      ⟨eqToHom e, funext fun j => (hx j.down).symm⟩
    refine ⟨b, ⟨⟨⟨g, n₁, ?_⟩, n₀, ?_⟩, τ, ?_⟩, ?_⟩
    · refine (Category.comp_id _).trans (Eq.trans ?_ (congrArg (i₁.hom ≫ ·) hn₁).symm)
      exact (i₁.hom_inv_id_assoc _).symm
    · refine (Category.comp_id _).trans (Eq.trans ?_ (congrArg (i₀.hom ≫ ·) hn₀).symm)
      exact (i₀.hom_inv_id_assoc _).symm
    · refine (Category.comp_id _).trans (CategoryOfElements.ext _ _ _ ?_)
      exact hg.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ eqToHom e) hv.symm))
    · exact IsHomLift.of_fac' _ _ _ rfl e.symm (hg.trans (by simp; rfl))

end Step

end SatakeTheory.HeckeKernel

end
