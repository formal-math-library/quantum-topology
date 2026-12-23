import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalLoops
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BoundaryCriterion
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DeloopedLoops
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Components
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Inner
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Transport

/-!
# The loops of the composite algebras at the unit

The loops in the first directions of the composite algebras in the powers of a symmetric monoidal
quasicategory at the unit are its classifying diagram: every loop is cocartesian, as its boundary
is, and the cocartesian components are those of the delooped classifying diagram, whose loops are
its cells.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.exists_classifyingGamma_moritaLoops`
* `Canon.SymmetricMonoidalQuasicategory.subsingleton_π₀_moritaGamma_zero`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex MultiSimplicialSpace

/-- A homotopy left inverse of a weak equivalence is a right inverse on components. -/
theorem π₀_mk_app_inverse {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X} (hf : IsWeakEquivalence f)
    (h : IsHomotopic (f ≫ g) (𝟙 X)) (v : Y _⦋0⦌) :
    SSet.π₀.mk (f.app (op ⦋0⦌) (g.app (op ⦋0⦌) v)) = SSet.π₀.mk v := by
  obtain ⟨c, hc⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨u, rfl⟩ := c.mk_surjective
  have h₁ : SSet.π₀.mk (g.app (op ⦋0⦌) v) = SSet.π₀.mk u :=
    (congrArg (SSet.mapπ₀ g) hc).symm.trans (h.π₀_mk_eq u)
  exact (congrArg (SSet.mapπ₀ f) h₁).trans hc

/-- Let a diagram of loops be equivalent to one of cells, and let `W` map to the cells. The cell of
the image under a map `G` of the loop at `W x` is the image of `W x` under `G`, up to a path. -/
theorem GammaSpace.π₀_mk_loopsι_strictLoopsMap {n : ℕ} {D M : GammaSpace.{u} (n + 1)} (G : D ⟶ M)
    (d₀ : (D.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
    (hι : IsLevelwiseWeakEquivalence
      (GammaSpace.loopsι (k := n) (n := 1) (InjectiveReplacement.obj D) (replacedPoint d₀)))
    (g : GammaSpace.cellFunctor n 1 ⋙ InjectiveReplacement.obj D ⟶
      GammaSpace.strictLoops (InjectiveReplacement.obj D) (replacedPoint d₀))
    (hg : ∀ y, IsHomotopic ((GammaSpace.loopsι (k := n) (n := 1) (InjectiveReplacement.obj D)
      (replacedPoint d₀)).app y ≫ g.app y) (𝟙 _))
    {C : GammaSpace.{u} 1} (W : C ⟶ GammaSpace.cellFunctor n 1 ⋙ D)
    (y : SegalGamma × (MultiSimplex 1)ᵒᵖ) (x : (C.obj y) _⦋0⦌) :
    SSet.π₀.mk (((GammaSpace.loopsι (InjectiveReplacement.obj M) (replacedPoint
        ((G.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) d₀))).app y).app (op ⦋0⦌)
          (((W ≫ Functor.whiskerLeft (GammaSpace.cellFunctor n 1) (InjectiveReplacement.unit D) ≫
            g ≫ GammaSpace.strictLoopsMap (InjectiveReplacement.map G)
              (GammaSpace.map_replacedPoint G d₀)).app y).app (op ⦋0⦌) x)) =
      SSet.π₀.mk (((InjectiveReplacement.unit M).app ((GammaSpace.cellFunctor n 1).obj y)).app
        (op ⦋0⦌) ((G.app ((GammaSpace.cellFunctor n 1).obj y)).app (op ⦋0⦌)
          ((W.app y).app (op ⦋0⦌) x))) := by
  have hv := π₀_mk_app_inverse (hι y) (hg y) (((InjectiveReplacement.unit D).app
    ((GammaSpace.cellFunctor n 1).obj y)).app (op ⦋0⦌) ((W.app y).app (op ⦋0⦌) x))
  refine (congrArg (SSet.mapπ₀ ((InjectiveReplacement.map G).app
    ((GammaSpace.cellFunctor n 1).obj y))) hv).trans (congrArg SSet.π₀.mk ?_)
  exact InjectiveReplacement.map_unit_apply G _ _

/-- The degenerate units of a diagram are its images of the point at `⟨0⟩`. -/
theorem GammaSpace.degenerate_levelUnit_eq {n : ℕ} {A : GammaSpace.{u} (n + 1)}
    (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) (m : SegalGamma)
    (b : MultiSimplex (n + 1)) :
    degenerate (GammaSpace.levelUnit (k := n) (n := 1) A e m) b =
      (A.map ((⟨Fin.elim0⟩, (toZero b).op) :
        ((SegalGamma.mk 0, op (MultiSimplex.zero (n + 1))) :
          SegalGamma × (MultiSimplex (n + 1))ᵒᵖ) ⟶ (m, op b))).app (op ⦋0⦌) e := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _) (op ⦋0⦌)) e).symm.trans
    (congrArg (fun f ↦ (A.map f).app (op ⦋0⦌) e) (Prod.ext ?_ ?_))
  · exact Category.comp_id _
  · exact Category.id_comp _

namespace SymmetricMonoidalQuasicategory

variable {S : SymmetricMonoidalQuasicategory.{u}} {n : ℕ}

/-- A cocartesian point is in the component of a generated family. -/
theorem exists_π₀_mk_generatedFamilies_eq {m : SegalGamma} {v : MultiSimplex (n + 1)}
    {x : ((S.moritaGamma n).obj (m, op v)) _⦋0⦌} (hx : IsCocartesianObject x) :
    ∃ d : ((S.deloopedClassifying n).obj (m, op v)) _⦋0⦌,
      SSet.π₀.mk (X := (S.moritaGamma n).obj (m, op v))
        (((S.generatedFamilies n).app (m, op v)).app _ d) = SSet.π₀.mk x := by
  have hx' : x ∈ (S.cocartesianPart (n := n) m v).obj (op ⦋0⦌) := fun i ↦ by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ _ i) (𝟙 ⦋0⦌), op_id,
      CategoryTheory.Functor.map_id]
    exact π₀_mk_mem_cocartesianPart.2 hx
  obtain ⟨c, hc⟩ := (isWeakEquivalence_toCocartesianPart (n := n) (S := S) (m := m)
    (v := v)).bijective_mapπ₀.2 (SSet.π₀.mk ⟨x, hx'⟩)
  obtain ⟨d, rfl⟩ := c.mk_surjective
  exact ⟨d, congrArg (SSet.mapπ₀ (S.cocartesianPart (n := n) m v).ι) hc⟩

/-- At `⟨0⟩` all points are cocartesian. -/
theorem isCocartesianObject_of_card_eq_zero {m : SegalGamma} (hm : m.card = 0)
    {v : MultiSimplex (n + 1)} (x : ((S.moritaGamma n).obj (m, op v)) _⦋0⦌) :
    IsCocartesianObject x := fun i e _ _ ↦ by
  have key : ∀ (a : SegalGamma), a.card = 0 → ∀ w : (S.diagram.obj a) _⦋1⦌,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' w) := by
    rintro ⟨N⟩ rfl w
    have := S.isQuasicategory (SegalGamma.mk 0)
    have : SSet.Quasicategory (∏ᶜ fun _ : Fin 0 ↦ S.diagram.obj (SegalGamma.mk 1)) :=
      @SSet.quasicategory_pi _ _ _ fun _ ↦ S.isQuasicategory _
    exact (S.segal 0).isEquivalenceEdge_of_app _ (SSet.isEquivalenceEdge_pi _ fun i ↦ i.elim0)
  refine key _ ?_ _
  show m.card * _ = 0
  rw [hm, Nat.zero_mul]

/-- The points of the composite algebras at `⟨0⟩` form one component. -/
theorem subsingleton_π₀_moritaGamma_zero :
    Subsingleton (SSet.π₀ ((S.moritaGamma n).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌))) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := a.mk_surjective
  obtain ⟨y, rfl⟩ := b.mk_surjective
  obtain ⟨d, hd⟩ := exists_π₀_mk_generatedFamilies_eq
    (isCocartesianObject_of_card_eq_zero rfl x)
  obtain ⟨d', hd'⟩ := exists_π₀_mk_generatedFamilies_eq
    (isCocartesianObject_of_card_eq_zero rfl y)
  rw [← hd, ← hd']
  have h := (S.isWeakEquivalence_terminal_deloopedClassifying n (SegalGamma.mk 0)
    (fun _ ↦ ⦋0⦌) (Or.inl rfl)).bijective_mapπ₀.1
  refine congrArg (SSet.mapπ₀ ((S.generatedFamilies n).app _)) (h (a₁ := SSet.π₀.mk d)
    (a₂ := SSet.π₀.mk d') (congrArg SSet.π₀.mk ?_))
  exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- In a diagram equivalent to the composite algebras a loop at a generated unit is in a component
which the generated families meet. -/
theorem mem_range_mapπ₀_of_loop {R T : GammaSpace.{u} (n + 1)} (η : S.moritaGamma n ⟶ R)
    (hη : IsLevelwiseWeakEquivalence η) (α : S.deloopedClassifying n ⟶ T) (φ : T ⟶ R)
    (hφ : ∀ p, α.app p ≫ φ.app p = (S.generatedFamilies n).app p ≫ η.app p)
    (d₀ : ((S.deloopedClassifying n).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
    {m : SegalGamma} {j : MultiSimplex 1}
    (σ : (loopsSubcomplex (k := n) (n := 1) (R.levels.obj m) (GammaSpace.levelUnit R
      ((η.app _).app _ (((S.generatedFamilies n).app _).app _ d₀)) m) j : SSet) _⦋0⦌) :
    SSet.π₀.mk σ.1 ∈ Set.range (SSet.mapπ₀ (((Functor.curry.map φ).app m).app
      (op ((innerIncl fun _ : Fin n ↦ ⦋1⦌).obj j)))) := by
  let b := (innerIncl fun _ : Fin n ↦ ⦋1⦌).obj j
  obtain ⟨c, hc⟩ := (hη (m, op b)).bijective_mapπ₀.2 (SSet.π₀.mk σ.1)
  obtain ⟨x, rfl⟩ := c.mk_surjective
  have hx : IsCocartesianObject x := isCocartesianObject_of_boundary
    (fun i ↦ innerIncl_obj_castAdd _ j i) x fun i a ↦ by
    let f : b ⟶ b := Function.update (𝟙 b) i.castSucc (SimplexCategory.const _ _ a)
    let g : (m, op b) ⟶ (m, op b) := (𝟙 m, f.op)
    let u₀ : ((SegalGamma.mk 0, op (MultiSimplex.zero (n + 1))) :
        SegalGamma × (MultiSimplex (n + 1))ᵒᵖ) ⟶ (m, op b) := (⟨Fin.elim0⟩, (toZero b).op)
    let d := ((S.deloopedClassifying n).map u₀).app (op ⦋0⦌) d₀
    have nat : ∀ {A B : GammaSpace.{u} (n + 1)} (φ : A ⟶ B) {p q : SegalGamma ×
        (MultiSimplex (n + 1))ᵒᵖ} (h : p ⟶ q) (z : (A.obj p) _⦋0⦌),
        (φ.app q).app (op ⦋0⦌) ((A.map h).app (op ⦋0⦌) z) =
          (B.map h).app (op ⦋0⦌) ((φ.app p).app (op ⦋0⦌) z) := fun {_ _} φ {p q} h z ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality h) _) z
    have hdeg : degenerate (GammaSpace.levelUnit R
        ((η.app _).app _ (((S.generatedFamilies n).app _).app _ d₀)) m) b =
        (η.app (m, op b)).app _ (((S.generatedFamilies n).app (m, op b)).app _ d) :=
      (GammaSpace.degenerate_levelUnit_eq (A := R) ((η.app
        (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌)
        (((S.generatedFamilies n).app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) d₀))
          m b).trans
        ((nat η u₀ _).symm.trans
          (congrArg ((η.app (m, op b)).app (op ⦋0⦌))
            (nat (S.generatedFamilies n) u₀ d₀).symm))
    have hσ := mem_loopsSubcomplex_iff_const.1 σ.2 b f ⟨i, a, Function.update_self _ _ _⟩
    have hπ : SSet.mapπ₀ (R.map g) (SSet.π₀.mk σ.1) = SSet.π₀.mk
        ((η.app (m, op b)).app _ (((S.generatedFamilies n).app (m, op b)).app _ d)) := by
      refine congrArg SSet.π₀.mk (hσ.trans ?_)
      rw [Subsingleton.elim (SimplexCategory.const (op ⦋0⦌).unop ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id,
        CategoryTheory.Functor.map_id]
      exact hdeg
    rw [← hc] at hπ
    have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality g) (op ⦋0⦌)) x
    refine (isCocartesianObject_iff_of_π₀_eq (fun _ ↦ S.isQuasicategory _)
      ((hη (m, op b)).bijective_mapπ₀.1 ?_)).2 (isCocartesianObject_generatedFamily d)
    exact (congrArg SSet.π₀.mk hnat).trans hπ
  obtain ⟨d, hd⟩ := exists_π₀_mk_generatedFamilies_eq hx
  let q : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ := (m, op b)
  have h₁ : SSet.π₀.mk (X := R.obj q) ((φ.app q).app (op ⦋0⦌) ((α.app q).app (op ⦋0⦌) d)) =
      SSet.π₀.mk (X := R.obj q)
        ((η.app q).app (op ⦋0⦌) (((S.generatedFamilies n).app q).app (op ⦋0⦌) d)) :=
    congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app (hφ q) (op ⦋0⦌)) d)
  have h₂ : SSet.π₀.mk (X := R.obj q)
      ((η.app q).app (op ⦋0⦌) (((S.generatedFamilies n).app q).app (op ⦋0⦌) d)) =
      SSet.mapπ₀ (η.app q) (SSet.π₀.mk x) :=
    (SSet.mapπ₀_mk (η.app q) _).symm.trans (congrArg (SSet.mapπ₀ (η.app q)) hd)
  exact ⟨SSet.π₀.mk ((α.app q).app (op ⦋0⦌) d),
    (SSet.mapπ₀_mk (φ.app q) _).trans ((h₁.trans h₂).trans hc)⟩

variable (S n)

/-- The `n`-fold loops of the composite algebras at a unit are the classifying diagram, when
their spaces are Kan complexes, and the cell of the loop of an object is the family of algebras
that the object generates. -/
theorem exists_classifyingGamma_moritaLoops
    (hM : ∀ p, SSet.KanComplex ((S.moritaGamma n).obj p)) :
    ∃ (e : ((S.moritaGamma n).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
      (w : classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram) ⟶
        GammaSpace.symmetricMonoidalLoops (k := n) (n := 1) (S.moritaGamma n) e),
      IsLevelwiseWeakEquivalence w ∧
      ∀ (y : SegalGamma × (MultiSimplex 1)ᵒᵖ)
        (x : ((classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram)).obj y) _⦋0⦌),
        SSet.π₀.mk (((GammaSpace.loopsι (InjectiveReplacement.obj (S.moritaGamma n))
            (GammaSpace.replacedPoint e)).app y).app (op ⦋0⦌) ((w.app y).app (op ⦋0⦌) x)) =
          SSet.π₀.mk (((InjectiveReplacement.unit (S.moritaGamma n)).app
            ((GammaSpace.cellFunctor n 1).obj y)).app (op ⦋0⦌)
              (((S.generatedFamilies n).app ((GammaSpace.cellFunctor n 1).obj y)).app (op ⦋0⦌)
                (((S.classifyingCells n).app y).app (op ⦋0⦌) x))) := by
  let D := S.deloopedClassifying n
  let RD := InjectiveReplacement.obj D
  let RM := InjectiveReplacement.obj (S.moritaGamma n)
  let G := S.generatedFamilies n
  let RG : RD ⟶ RM := InjectiveReplacement.map G
  let ηD := InjectiveReplacement.unit D
  let ηM := InjectiveReplacement.unit (S.moritaGamma n)
  have hD : ∀ p, SSet.KanComplex (D.obj p) := S.kanComplex_deloopedClassifying n
  have hRD : IsInjectivelyFibrant RD := InjectiveReplacement.isInjectivelyFibrant hD
  have hRM : IsInjectivelyFibrant RM := InjectiveReplacement.isInjectivelyFibrant hM
  have hηD := InjectiveReplacement.isLevelwiseWeakEquivalence_unit D
  have hηM := InjectiveReplacement.isLevelwiseWeakEquivalence_unit (S.moritaGamma n)
  obtain ⟨c, -⟩ := (S.isWeakEquivalence_terminal_deloopedClassifying n (SegalGamma.mk 0)
    (fun _ ↦ ⦋0⦌) (Or.inl rfl)).bijective_mapπ₀.2
      (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨d₀, rfl⟩ := c.mk_surjective
  let e := (G.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) d₀
  -- the map of loops
  let L := GammaSpace.strictLoopsMap (k := n) (n := 1) RG (GammaSpace.map_replacedPoint G d₀)
  have hsq : ∀ p, ηD.app p ≫ RG.app p = G.app p ≫ ηM.app p := fun p ↦ by
    rw [← NatTrans.comp_app, InjectiveReplacement.unit_map]
    rfl
  have hL : IsLevelwiseWeakEquivalence L := fun y ↦ by
    refine isLevelwiseWeakEquivalence_loopsMapTo_of_components
      ((Functor.curry.map RG).app y.1) (hRD.gammaLevel y.1) (hRM.gammaLevel y.1) (fun v ↦ ?_)
      ((GammaSpace.map_levelUnit RG _ y.1).trans
        (congrArg (GammaSpace.levelUnit RM · y.1) (GammaSpace.map_replacedPoint G d₀)))
      (fun j σ ↦ ?_) y.2
    · have := hM (y.1, v)
      have : SSet.KanComplex (RM.obj (y.1, v)) := hRM.kanComplex_obj _
      exact isWeakEquivalence_componentsLift_range
        (isWeakEquivalence_toCocartesianPart (n := n) (S := S) (m := y.1) (v := v.unop))
        (hηD (y.1, v)) (hηM (y.1, v)) (hsq (y.1, v))
    · exact mem_range_mapπ₀_of_loop ηM hηM ηD RG hsq d₀ σ
  -- the loops of the delooped classifying diagram are its cells
  let e₀ := GammaSpace.replacedPoint d₀
  have hι : IsLevelwiseWeakEquivalence (GammaSpace.loopsι RD e₀) := fun y ↦
    isWeakEquivalence_loopsSubcomplex_ι (hRD.gammaLevel y.1) (fun v i hi ↦ by
      refine (IsWeakEquivalence.comp_iff_right (hηD (y.1, op v))).1 ?_
      exact Eq.mp (congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
        (S.isWeakEquivalence_terminal_deloopedClassifying n y.1 v (Or.inr ⟨i, hi⟩)))
      _ y.2.unop
  obtain ⟨g, hg, hgι⟩ := exists_levelwise_inverse hι
    (GammaSpace.isInjectivelyFibrant_strictLoops _ _ hRD)
  refine ⟨e, S.classifyingCells n ≫ Functor.whiskerLeft (GammaSpace.cellFunctor n 1) ηD ≫ g ≫ L,
    fun p ↦ (S.isLevelwiseWeakEquivalence_classifyingCells n p).comp
      ((hηD _).comp ((hg p).comp (hL p))), fun y x ↦ ?_⟩
  exact GammaSpace.π₀_mk_loopsι_strictLoopsMap G d₀ hι g hgι (S.classifyingCells n) y x

end SymmetricMonoidalQuasicategory

end Canon
