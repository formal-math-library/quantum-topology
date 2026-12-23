import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.CollapsingPrism

/-!
# Families with empty boundary as loops of bordisms

The prisms of a family with empty boundary are constant at the empty family on all strings under
an arrow collapsing an outer direction, so they form a strict loop of the fibrant replacement of
the bordisms. A natural choice of such families gives a map into the loops.

## Main definitions

* `Canon.Bordism.innerIndex`: the indices with the outer directions fixed at `[1]`.
* `Canon.Bordism.prismLoop`: the strict loop of a family with empty boundary.
* `Canon.Bordism.loopPrismMap`: the map into the loops given by a natural family of them.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace Canon.Bordism

open MultiSimplicialSpace (mem_loopsSubcomplex)

variable {d r : ℕ}

/-- The indices of `r` directions among those of `d + r`, the first `d` being held at `[1]`. -/
abbrev innerIndex (d r : ℕ) :
    SegalGamma × (MultiSimplex r)ᵒᵖ ⥤ SegalGamma × (MultiSimplex (d + r))ᵒᵖ :=
  (𝟭 SegalGamma).prod (MultiSimplex.innerIncl fun _ : Fin d ↦ ⦋1⦌).op

variable (e : ((PBord (d + r)).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)

/-- A family without parts reindexes to the empty family on its grid. -/
theorem reindex_point (σ : BordismFamily (d + r) 0 (fun _ : Fin (d + r) ↦ 0) 0)
    {j : SegalGamma × (MultiSimplex (d + r))ᵒᵖ}
    (ψ : ((SegalGamma.mk 0, op fun _ ↦ ⦋0⦌) : SegalGamma × (MultiSimplex (d + r))ᵒᵖ) ⟶ j)
    {L : SimplexCategory} (g : L ⟶ ⦋0⦌) :
    BordismFamily.reindex (b := L) (σ.reindex (b := ⦋0⦌) some (fun _ ↦ OrderHom.id) g) ψ.1.toFun
      (indexMap ψ) (𝟙 L) = BordismFamily.empty j.1.card (constantGrid σ j L) := by
  rw [BordismFamily.reindex_reindex, Category.id_comp]
  refine BordismFamily.ext ?_ (funext fun β ↦ eq_empty_iff_forall_notMem.2 ?_)
  · show IntervalGrid.reindex _ _ _ = constantGrid σ j L
    unfold constantGrid
    congr 1
    · funext i
      exact OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
    · exact Subsingleton.elim _ _
  · rintro _ ⟨-, γ, -, -⟩
    exact γ.elim0

/-- Every structure map carries the point at `⟨0⟩` to the empty family on its grid. -/
theorem map_point {j : SegalGamma × (MultiSimplex (d + r))ᵒᵖ}
    (ψ : ((SegalGamma.mk 0, op fun _ ↦ ⦋0⦌) : SegalGamma × (MultiSimplex (d + r))ᵒᵖ) ⟶ j)
    {L : SimplexCategory} (g : L ⟶ ⦋0⦌) :
    ((PBord (d + r)).map ψ).app (op L) (((PBord (d + r)).obj _).map g.op e) =
      BordismFamily.empty j.1.card (constantGrid e j L) :=
  reindex_point e ψ g

variable {M : SegalGamma} {j : MultiSimplex r} {L : SimplexCategoryᵒᵖ}

/-- The strict loop given by the prisms of a family with empty boundary. -/
def prismLoop (w : ((PBord (d + r)).obj ((innerIndex d r).obj (M, op j))).obj L)
    (hw : BordismFamily.HasEmptyBoundary w) :
    ((GammaSpace.strictLoops (InjectiveReplacement.obj (PBord (d + r)))
      (GammaSpace.replacedPoint e)).obj (M, op j)).obj L :=
  ⟨prismFamily w e hw, by
    refine mem_loopsSubcomplex.2 fun p f hf ↦ (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.const L.unop ⦋0⦌ 0, ?_⟩
    refine InjectiveReplacement.Family.ext' fun q τ c ↦ SSet.hom_ext fun L' ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    let b₀ : (innerIndex d r).obj (M, op j) ⟶
        ((M, op p) : SegalGamma × (MultiSimplex (d + r))ᵒᵖ) := (𝟙 M, f.op)
    have h₀ : IsCollapsed b₀ := hf
    have hc : IsCollapsed (b₀ ≫ c) := h₀.comp c
    refine Eq.trans (map_point e _ (SSet.stdSimplex.objEquiv x.1 ≫
      SimplexCategory.const L.unop ⦋0⦌ 0)) ?_
    show _ = prismValue w e _ _ _
    unfold prismValue
    rw [if_pos (hc.comp _), collapseMass_of_first _ _ hc, ContinuousMap.const_comp,
      ContinuousMap.const_comp, show ContinuousMap.const (TopologicalSimplex L'.unop.len)
        (1 : unitInterval) * ContinuousMap.const _ 1 = ContinuousMap.const _ 1 from one_mul _,
      IntervalGrid.combine_one]⟩

/-- Whether an arrow collapses an outer direction is unchanged by an inner map before it. -/
theorem isCollapsed_innerIndex_comp {A B : SegalGamma × (MultiSimplex r)ᵒᵖ} (g : A ⟶ B)
    {j' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} (c : (innerIndex d r).obj B ⟶ j') :
    IsCollapsed ((innerIndex d r).map g ≫ c) ↔ IsCollapsed c := by
  let φ := (MultiSimplex.innerIncl (n := r) fun _ : Fin d ↦ ⦋1⦌).map g.2.unop
  constructor
  · rintro ⟨i, t, ht⟩
    have : IsIso (φ (Fin.castAdd r i)) := by
      have h : Fin.addCases (motive := fun _ ↦ MultiSimplex r ⥤ SimplexCategory)
          (fun _ : Fin d ↦ (Functor.const (MultiSimplex r)).obj ⦋1⦌)
          (fun i ↦ Pi.eval (fun _ : Fin r ↦ SimplexCategory) i) (Fin.castAdd r i) =
            (Functor.const (MultiSimplex r)).obj ⦋1⦌ := Fin.addCases_left i
      show IsIso ((Fin.addCases (motive := fun _ ↦ MultiSimplex r ⥤ SimplexCategory)
          (fun _ : Fin d ↦ (Functor.const (MultiSimplex r)).obj ⦋1⦌)
          (fun i ↦ Pi.eval (fun _ : Fin r ↦ SimplexCategory) i) (Fin.castAdd r i)).map g.2.unop)
      rw [Functor.congr_hom h g.2.unop]
      exact (eqToIso (congrArg (fun F ↦ F.obj B.2.unop) h) ≪≫ Iso.refl ⦋1⦌ ≪≫
        eqToIso (congrArg (fun F ↦ F.obj A.2.unop) h).symm).isIso_hom
    refine ⟨i, (inv (φ (Fin.castAdd r i))).toOrderHom t, ?_⟩
    have h : c.2.unop (Fin.castAdd r i) ≫ φ (Fin.castAdd r i) = _ := ht
    rw [← IsIso.eq_comp_inv] at h
    rw [h]
    rfl
  · rintro ⟨i, t, ht⟩
    refine ⟨i, (φ (Fin.castAdd r i)).toOrderHom t, ?_⟩
    show c.2.unop (Fin.castAdd r i) ≫ φ (Fin.castAdd r i) = _
    rw [ht]
    rfl

variable {X : GammaSpace.{0} r} (V : X ⟶ innerIndex d r ⋙ PBord (d + r))
  (hV : ∀ A L x, BordismFamily.HasEmptyBoundary ((V.app A).app L x))

/-- A natural choice of families with empty boundary gives a map into the loops of the fibrant
replacement of the bordisms at `e`. -/
def loopPrismMap : X ⟶ GammaSpace.strictLoops (InjectiveReplacement.obj (PBord (d + r)))
    (GammaSpace.replacedPoint e) where
  app A :=
    { app := fun L ↦ ↾fun x ↦ prismLoop e ((V.app A).app L x) (hV A L x)
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        have hx : (V.app A).app L' ((X.obj A).map g x) =
            BordismFamily.reindex ((V.app A).app L x) some (fun _ ↦ OrderHom.id) g.unop :=
          NatTrans.naturality_apply (V.app A) g x
        refine Subtype.ext ?_
        refine Eq.trans ?_ (weightedPrism_precomp _ e (hV A L x) _ g.unop (hx ▸ hV A L' _)).symm
        show prismFamily ((V.app A).app L' ((X.obj A).map g x)) e (hV A L' _) = _
        simp only [hx, prismFamily, ContinuousMap.const_comp] }
  naturality {A B} g := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    have hx : (V.app B).app L ((X.map g).app L x) =
        BordismFamily.reindex ((V.app A).app L x) ((innerIndex d r).map g).1.toFun
          (indexMap ((innerIndex d r).map g)) (𝟙 _) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (V.naturality g) L) x
    refine Subtype.ext ?_
    refine Eq.trans ?_ ((weightedPrism_mapIndex _ e (hV A L x) (ContinuousMap.const _ 1)
      ((innerIndex d r).map g)
      (hx ▸ hV B L _) fun _ c ↦ isCollapsed_innerIndex_comp g c).symm.trans ?_)
    · show prismFamily ((V.app B).app L ((X.map g).app L x)) e (hV B L _) = _
      simp only [hx, prismFamily]
    · rfl

end Canon.Bordism
