import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.HomotopyFiber

/-!
# Homotopy pullback squares from path lifting after a deformation

A pullback square of Kan complexes is a homotopy pullback when its corners carry compatible
deformations after which homotopies in the base lift along one side from a prescribed start: the
deformed path of a point of the homotopy fibre product lifts, and its end is a point of the
pullback.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace Canon

variable {B W X Y Z : SSet.{0}} [SSet.KanComplex Z] {f : X ⟶ Z} {g : Y ⟶ Z}

/-- A map into a homotopy fibre product is given by its two components and its family of paths. -/
theorem eq_toFiberProduct (u : B ⟶ homotopyFiberProduct f g) {x : B ⟶ X} {y : B ⟶ Y}
    {γ : B ⊗ Δ[1] ⟶ Z} {h₀ : SSet.ι₀ ≫ γ = x ≫ f} {h₁ : SSet.ι₁ ≫ γ = y ≫ g}
    (hx : u ≫ hofibSource f g = x) (hy : u ≫ hofibTarget f g = y)
    (hγ : u ▷ Δ[1] ≫ hofibEval f g = γ) : u = toFiberProduct x y γ h₀ h₁ :=
  hofib_hom_ext hx hy (hγ.trans (toFiberProduct_whiskerRight_hofibEval _ _ _ h₀ h₁).symm)

/-- The tautological path of the image of a point of a square is constant. -/
theorem lift_whiskerRight_hofibEval (p : W ⟶ X) (q : W ⟶ Y) (w : p ≫ f = q ≫ g) :
    homotopyFiberProduct.lift p q w ▷ Δ[1] ≫ hofibEval f g = fst _ _ ≫ p ≫ f := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  apply SSet.yonedaEquiv.symm.injective
  refine (SSet.yonedaEquiv.symm_apply_apply _).trans ?_
  change lift (𝟙 _) _ ≫ fst _ _ ≫ _ = _
  rw [lift_fst_assoc, Category.id_comp]
  rfl

/-- A pullback square of Kan complexes is a homotopy pullback when, after compatible deformations,
paths in the base lift along the first leg from a prescribed start. -/
theorem isHomotopyPullback_of_deformed_pathLifting [SSet.KanComplex W] [SSet.KanComplex X]
    [SSet.KanComplex Y] {p : W ⟶ X} {q : W ⟶ Y} (pb : IsPullback p q f g) (HW : W ⊗ Δ[1] ⟶ W)
    (HX : X ⊗ Δ[1] ⟶ X) (HY : Y ⊗ Δ[1] ⟶ Y) (HZ : Z ⊗ Δ[1] ⟶ Z) (hW : SSet.ι₀ ≫ HW = 𝟙 W)
    (hX : SSet.ι₀ ≫ HX = 𝟙 X) (hY : SSet.ι₀ ≫ HY = 𝟙 Y) (hZ : SSet.ι₀ ≫ HZ = 𝟙 Z)
    (hp : p ▷ _ ≫ HX = HW ≫ p) (hq : q ▷ _ ≫ HY = HW ≫ q) (hf : f ▷ _ ≫ HZ = HX ≫ f)
    (hg : g ▷ _ ≫ HZ = HY ≫ g)
    (hlift : ∀ (l : ℕ) (x : Δ[l] ⟶ X) (γ : Δ[l] ⊗ Δ[1] ⟶ Z), SSet.ι₀ ≫ γ = x ≫ f →
      ∃ K : Δ[l] ⊗ Δ[1] ⟶ X,
        SSet.ι₀ ≫ K = x ≫ SSet.ι₁ ≫ HX ∧ K ≫ f = γ ≫ SSet.ι₁ ≫ HZ) :
    IsHomotopyPullback p q pb.w := by
  have := kanComplex_homotopyFiberProduct f g
  let ev := hofibEval f g
  let Γ : (hofib f g ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z :=
    lift (fst _ _ ▷ Δ[1] ≫ ev) (fst _ _ ≫ snd _ _) ≫ HZ
  have hΓ₀ : SSet.ι₀ ≫ Γ = (hofibSource f g ▷ _ ≫ HX) ≫ f := by
    rw [Category.assoc, ← hf, ← comp_whiskerRight_assoc, ← ι₀_hofibEval]
    exact SSet.hom_ext fun _ ↦ rfl
  have hΓ₁ : SSet.ι₁ ≫ Γ = (hofibTarget f g ▷ _ ≫ HY) ≫ g := by
    rw [Category.assoc, ← hg, ← comp_whiskerRight_assoc, ← ι₁_hofibEval]
    exact SSet.hom_ext fun _ ↦ rfl
  let HB : hofib f g ⊗ Δ[1] ⟶ hofib f g := toFiberProduct _ _ Γ hΓ₀ hΓ₁
  have hB : SSet.ι₀ ≫ HB = 𝟙 _ := by
    refine (comp_toFiberProduct _ _ _ _ _ _).trans (eq_toFiberProduct _ ?_ ?_ ?_).symm
    · rw [SSet.ι₀_comp_assoc, hX]; simp
    · rw [SSet.ι₀_comp_assoc, hY]; simp
    · refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hZ a) (ev.app a b)).symm
  refine isWeakEquivalence_of_deformed_lifts _ HW HB hW hB ?_ fun l σ τ hστ ↦ ?_
  · -- the deformations commute with the map into the homotopy fibre product
    refine (comp_toFiberProduct _ _ _ _ _ _).trans (eq_toFiberProduct _ ?_ ?_ ?_).symm
    · rw [Category.assoc]
      exact hp.symm.trans (by rw [← comp_whiskerRight_assoc]; rfl)
    · rw [Category.assoc]
      exact hq.symm.trans (by rw [← comp_whiskerRight_assoc]; rfl)
    · rw [comp_whiskerRight, Category.assoc, lift_whiskerRight_hofibEval]
      refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b, e⟩, e'⟩ ↦ ?_
      refine ((congrArg (f.app a) (ConcreteCategory.congr_hom (NatTrans.congr_app hp a)
          (Prod.mk b e : _ × _))
        ).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hf a)
          (Prod.mk (p.app a b) e : _ × _)).symm).trans ?_
      exact congrArg (fun z : Z.obj a ↦ HZ.app a (Prod.mk z e : _ × _)) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (lift_whiskerRight_hofibEval p q pb.w) a) (Prod.mk b e' : _ × _)).symm
  -- the deformed family of paths
  let x := τ ≫ hofibSource f g
  let y := τ ≫ hofibTarget f g
  let γ := τ ▷ Δ[1] ≫ ev
  have hγ₀ : SSet.ι₀ ≫ γ = x ≫ f := by
    simp only [γ, ev, SSet.ι₀_comp_assoc, ι₀_hofibEval, x, Category.assoc]
  have hγ₁ : SSet.ι₁ ≫ γ = y ≫ g := by
    simp only [γ, ev, SSet.ι₁_comp_assoc, ι₁_hofibEval, y, Category.assoc]
  obtain ⟨K, hK₀, hK⟩ := hlift l x γ hγ₀
  let y' := y ≫ SSet.ι₁ ≫ HY
  have hy' : y' ≫ g = SSet.ι₁ ≫ γ ≫ SSet.ι₁ ≫ HZ := by
    rw [reassoc_of% hγ₁, ← SSet.ι₁_comp_assoc, hg]
    simp only [y', Category.assoc]
  have eL : (SSet.ι₁ ≫ K) ≫ f = y' ≫ g := by rw [Category.assoc, hK, hy']
  have hσx : ∂Δ[l].ι ≫ x = σ ≫ p := by
    rw [← reassoc_of% hστ]; rfl
  have hσy : ∂Δ[l].ι ≫ y = σ ≫ q := by
    rw [← reassoc_of% hστ]; rfl
  have hσγ : ∂Δ[l].ι ▷ _ ≫ γ = fst _ _ ≫ σ ≫ p ≫ f := by
    rw [← comp_whiskerRight_assoc, ← hστ, comp_whiskerRight_assoc, lift_whiskerRight_hofibEval,
      whiskerRight_fst_assoc]
  have eS : (∂Δ[l].ι ▷ _ ≫ K) ≫ f = (fst _ _ ≫ ∂Δ[l].ι ≫ y') ≫ g := by
    rw [Category.assoc, hK, reassoc_of% hσγ]
    simp only [y', Category.assoc]
    rw [← hg, reassoc_of% hσy, reassoc_of% pb.w, SSet.ι₁_comp_assoc]
  let G' : ((Δ[l] : SSet.{0}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z := intervalSquare intervalMax (γ ≫ SSet.ι₁ ≫ HZ)
  have hG₀ : SSet.ι₀ ≫ G' = K ≫ f := by
    rw [hK]
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine congrArg ((γ ≫ SSet.ι₁ ≫ HZ).app a) (Prod.ext ?_ ?_)
    · rfl
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ sup_bot_eq _)))
  have hG₁ : SSet.ι₁ ≫ G' = (fst _ _ ≫ y') ≫ g := by
    rw [Category.assoc, hy']
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine congrArg ((γ ≫ SSet.ι₁ ≫ HZ).app a) (Prod.ext ?_ ?_)
    · rfl
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ sup_top_eq _)))
  refine ⟨pb.lift _ _ eL, toFiberProduct K (fst _ _ ≫ y') G' hG₀ hG₁, pb.lift _ _ eS,
    pb.hom_ext ?_ ?_, pb.hom_ext ?_ ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, pb.lift_fst, SSet.ι₀_comp_assoc, hK₀, reassoc_of% hσx]
    simp only [Category.assoc, ← hp, SSet.ι₁_comp_assoc]
  · rw [Category.assoc, pb.lift_snd, reassoc_of% SSet.ι₀_fst, reassoc_of% hσy]
    simp only [Category.assoc, ← hq, SSet.ι₁_comp_assoc]
  · simp only [Category.assoc, pb.lift_fst, SSet.ι₁_comp_assoc]
  · rw [Category.assoc, pb.lift_snd, reassoc_of% SSet.ι₁_fst, Category.assoc, pb.lift_snd]
  · -- the start
    refine (comp_toFiberProduct _ _ _ _ _ _).trans (Eq.symm ?_)
    refine eq_toFiberProduct _ ?_ ?_ ?_
    · rw [hK₀]; simp only [x, Category.assoc, ← SSet.ι₁_comp_assoc]; rfl
    · rw [reassoc_of% SSet.ι₀_fst]; simp only [y', y, Category.assoc, ← SSet.ι₁_comp_assoc]; rfl
    · rw [← Category.assoc τ, comp_whiskerRight, Category.assoc,
        toFiberProduct_whiskerRight_hofibEval]
      refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
      refine congrArg ((γ ≫ SSet.ι₁ ≫ HZ).app a) (Prod.ext ?_ ?_)
      · rfl
      exact (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ bot_sup_eq _)))).symm
  · -- the end
    refine (comp_toFiberProduct _ _ _ _ _ _).trans (Eq.symm ?_)
    refine eq_toFiberProduct _ ?_ ?_ ?_
    · exact pb.lift_fst _ _ _
    · rw [reassoc_of% SSet.ι₁_fst]; exact pb.lift_snd _ _ _
    · rw [comp_whiskerRight, Category.assoc, lift_whiskerRight_hofibEval, whiskerRight_fst_assoc,
        pb.lift_fst_assoc, Category.assoc, hK]
      refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
      refine congrArg ((γ ≫ SSet.ι₁ ≫ HZ).app a) (Prod.ext ?_ ?_)
      · rfl
      exact (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ top_sup_eq _)))).symm
  · refine (comp_toFiberProduct _ _ _ _ _ _).trans (Eq.symm ?_)
    refine eq_toFiberProduct _ ?_ ?_ ?_
    · exact pb.lift_fst _ _ _
    · rw [whiskerRight_fst_assoc]; exact pb.lift_snd _ _ _
    · rw [comp_whiskerRight, Category.assoc, lift_whiskerRight_hofibEval, whiskerRight_fst_assoc,
        pb.lift_fst_assoc, Category.assoc, hK, reassoc_of% hσγ]
      refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b, e⟩, e'⟩ ↦ ?_
      exact congrArg ((SSet.ι₁ ≫ HZ).app a) ((ConcreteCategory.congr_hom (NatTrans.congr_app hσγ a)
        (Prod.mk b (intervalMax.app a (Prod.mk e e' : _ × _)) : _ × _)).trans rfl).symm

end Canon
