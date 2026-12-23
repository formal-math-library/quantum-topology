import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantChains
import Canon.Lemmas.SatakeTheory.PowerFamily.Sections

/-!
# Evaluation of families of functors on correspondences

The simplices of the family on correspondences of the functors from `L` to the fibres of `p` have
values in the family on correspondences of `p` at the simplices of `L`: a point over a part goes to
its value at the level of the part.  Over a tuple these are the values of coCartesian sections.

## Main definitions and results

* `SatakeTheory.evalFamily`: the values.
* `SatakeTheory.toFamily_evalFamily`: the values over a tuple.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {n m : ℕ}
  {σ : ComposableArrows O n}

/-- The value of a section at a simplex of `L`. -/
def evalSection (s : partPoints ω σ ⟶ relativeDiagrams p L) (l : Δ[n] ⟶ L) : partPoints ω σ ⟶ E :=
  lift (pullback.fst _ _ ≫ SubOperation.levelMap σ ≫ l) s ≫ relativeDiagrams.diagram (𝟙 _)

/-- Values restrict to faces. -/
theorem restrict_evalSection (s : partPoints ω σ ⟶ relativeDiagrams p L) (l : Δ[n] ⟶ L)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    partPoints.restrict ω σ θ.toOrderHom ≫ evalSection s l =
      evalSection (partPoints.restrict ω σ θ.toOrderHom ≫ s) (SSet.stdSimplex.map θ ≫ l) := by
  rw [evalSection, evalSection, comp_lift_assoc]
  refine congrArg (fun t => lift t _ ≫ _) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ SubOperation.levelMap _ ≫ l) (pullback.lift_fst _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (fun t => pullback.fst _ _ ≫ t ≫ l) (SubOperation.restrict_levelMap σ θ)

/-- The value of a restricted family. -/
theorem evalSection_comp {Y : SSet.{w}} (τ : partPoints ω σ ⟶ Y) (s : Y ⟶ relativeDiagrams p L)
    (l : Δ[n] ⟶ L) : evalSection (τ ≫ s) l =
      lift (pullback.fst _ _ ≫ SubOperation.levelMap σ ≫ l) τ ≫ relativeDiagrams.diagram s := by
  rw [evalSection, ← lift_whiskerLeft, Category.assoc, ← relativeDiagrams.diagram_natural,
    Category.comp_id]

/-- The value at an object of `L`. -/
theorem evalSection_const (s : partPoints ω σ ⟶ relativeDiagrams p L) (l : L _⦋0⦌) :
    evalSection s (SSet.const l) = s ≫ powerValue p l := by
  rw [evalSection, powerValue, SSet.comp_const, SSet.comp_const, comp_lift_assoc, SSet.comp_const,
    Category.comp_id]

variable [Quasicategory (B ⊗ NFin.{w})]

/-- The values of a section are sections. -/
theorem isCorrespondenceSection_evalSection (hp : IsCoCartesianFibration p)
    {s : partPoints ω σ ⟶ relativeDiagrams p L}
    (hs : IsCorrespondenceSection ω β (powerProj p L) σ s) (l : Δ[n] ⟶ L) :
    IsCorrespondenceSection ω β p σ (evalSection s l) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [evalSection, Category.assoc, relativeDiagrams.diagram_comp, lift_snd_assoc,
      relativeDiagrams.base, Category.id_comp, hs.1]
  · let v : (Δ[n] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm
      (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e).obj 0).level
    have hv : (pullback.fst _ _ ≫ SubOperation.levelMap σ ≫ l).app _ e = L.σ 0 (l.app _ v) :=
      (congrArg (l.app (op ⦋1⦌)) (SubOperation.levelMap_eq_of_isLevelEdge _ he)).trans
        (σ_naturality_apply l 0 v)
    have h := (isCoCartesianEdge_power_iff hp (𝟙 _) (s.app _ e)).1 (hs.2 e he) (l.app _ v)
    rw [← hv] at h
    exact h

/-- **The value at a simplex of `L`** of a simplex of the family of functors. -/
def evalFamily (hp : IsCoCartesianFibration p) :
    L ⊗ correspondenceFamily ω β (powerProj p L) ⟶ correspondenceFamily ω β p where
  app d := ↾fun x => ⟨x.2.1, evalSection x.2.2.1 (SSet.yonedaEquiv.symm x.1),
    isCorrespondenceSection_evalSection hp x.2.2.2 _⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.ext ω β p ?_ ?_
    · rfl
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (restrict_evalSection _ _ θ.unop).symm
    exact congrArg (evalSection _) (SSet.yonedaEquiv_symm_naturality_left θ.unop x.1).symm

/-- Values lie over the same chains. -/
theorem evalFamily_proj (hp : IsCoCartesianFibration p) :
    evalFamily (L := L) (ω := ω) (β := β) hp ≫ correspondenceFamily.proj ω β p =
      snd _ _ ≫ correspondenceFamily.proj ω β _ :=
  rfl

/-- The simplex of a pair. -/
theorem yonedaEquiv_symm_pair {X Y : SSet.{w}} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    SSet.yonedaEquiv.symm ((x, y) : (X ⊗ Y) _⦋n⦌) =
      lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) :=
  CartesianMonoidalCategory.hom_ext _ _
    ((SSet.yonedaEquiv_symm_comp _ _).trans (lift_fst _ _).symm)
    ((SSet.yonedaEquiv_symm_comp _ _).trans (lift_snd _ _).symm)

variable {σ₀ : ComposableArrows O 0}

/-- **The values over a tuple** are the values of coCartesian sections. -/
theorem toFamily_evalFamily (hp : IsCoCartesianFibration p) :
    L ◁ toFamily ω β (powerProj p L) σ₀ ≫ evalFamily hp =
      evalSectionsAt L _ hp _ ≫ toFamily ω β p σ₀ := by
  ext ⟨⟨n⟩⟩ ⟨l, z⟩
  refine CorrespondenceSimplex.ext ω β p ?_ ?_
  · rfl
  refine Eq.trans ?_ (Category.id_comp _).symm
  let l' : Δ[n] ⟶ L := SSet.yonedaEquiv.symm l
  let z' : Δ[n] ⟶ vertexSections ω β (powerProj p L) σ₀ := SSet.yonedaEquiv.symm z
  have hz : SSet.yonedaEquiv.symm ((evalSectionsAt L _ hp _).app _ (l, z)) =
      lift l' (𝟙 _) ≫ L ◁ z' ≫ evalSectionsAt L _ hp _ := by
    rw [lift_whiskerLeft_assoc, Category.id_comp, ← yonedaEquiv_symm_pair]
    exact (SSet.yonedaEquiv_symm_comp _ _).symm
  refine Eq.trans (b := toLevel ω σ₀ n ≫ _ ◁ (lift l' (𝟙 _) ≫ L ◁ z' ≫ evalSectionsAt L _ hp _) ≫
    vertexFamily ω β p σ₀) ?_ (congrArg (toLevel ω σ₀ n ≫ _ ◁ · ≫ vertexFamily ω β p σ₀) hz.symm)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_evalSectionsAt_family]
  change evalSection (toLevel ω σ₀ n ≫ _ ◁ z' ≫ vertexFamily ω β (powerProj p L) σ₀) l' = _
  refine (evalSection_comp (toLevel ω σ₀ n)
    (_ ◁ z' ≫ vertexFamily ω β (powerProj p L) σ₀) l').trans ?_
  have e : lift (pullback.fst _ _ ≫ SubOperation.levelMap _ ≫ l') (toLevel ω σ₀ n) =
      toLevel ω σ₀ n ≫ _ ◁ lift l' (𝟙 _) ≫ exchangeFirst _ L _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp
    · simp
  rw [e, Category.assoc, Category.assoc]

end SatakeTheory

end
