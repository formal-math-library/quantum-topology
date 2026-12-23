import Canon.InfinityCat.CorrespondenceFibre
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.MainEquivalence.TensorLinear.MarkedSections
import Canon.Lemmas.MainEquivalence.TensorLinear.ModuleMarks

/-!
# Objects over the points as kernels at the module

An object over the points of the spaces over the operations of Hecke actions, all of whose edges are
coCartesian, extends to a section over the parts of all operations: at the module it is this object,
and at the other colours it is the unit.

## Main results

* `SatakeTheory.MainEquivalence.exists_sectionAtModule`: objects over the points with the module as
  output.
* `SatakeTheory.MainEquivalence.exists_pointKernel`: objects over all points.
-/

universe w

open CategoryTheory Limits SSet Simplicial CartesianMonoidalCategory MonoidalCategory InfinityCat
  Opposite LanglandsStatement LanglandsTheory.FamilyTransform

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The homotopy of an identification of constant functors is constant. -/
theorem nerveHomotopy_eq_const {J D : Type w} [Category.{0} J] [Category.{0} D] {F G : J ⥤ D}
    {c : D} (hF : F = (Functor.const J).obj c) (hG : G = (Functor.const J).obj c) (γ : F ⟶ G)
    (h : ∀ x, γ.app x = eqToHom ((Functor.congr_obj hF x).trans (Functor.congr_obj hG x).symm)) :
    InfinityCat.nerveHomotopy γ = SSet.const (nerveEquiv.symm c) := by
  subst hF hG
  obtain rfl : γ = 𝟙 _ := NatTrans.ext (funext h)
  exact (nerveHomotopy_id _).trans ((congrArg _ (nerveMap_const _)).trans (SSet.comp_const _ _))

/-- A map between tuples of one position that drops none is the identification. -/
theorem eq_eqToHom_of_isSome {a b : FinPtd.{w}} (ha : a = FinPtd.of 1) (hb : b = FinPtd.of 1)
    (f : a ⟶ b) (h : ∀ i : Fin a.card, ((f : Fin a.card → Option (Fin b.card)) i).isSome) :
    f = eqToHom (ha.trans hb.symm) := by
  subst ha hb
  funext i
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (h i)
  exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- Under an output that is the module there is a module in between. -/
theorem isSome_leafOfModule {x : UniversalPart HeckeActionOperad.toFinPtd.{w}}
    (h : x.root = modulePosition x.tgt) : (leafOfModule x).isSome := by
  rw [leafOfModule, dif_pos (modulePosition_mem_leaves.2 h)]
  rfl

/-- Maps over the category keep the sides. -/
theorem exists_comp_sidePart {D : Type w} [Category.{0} D] (χ : D ⥤ Fin 2) {Y Z : SSet.{w}}
    {g : Y ⟶ Z} {t : Z ⟶ nerve D} {t' : Y ⟶ nerve D} (h : g ≫ t = t') (i : Fin 2) :
    ∃ j : (sidePart χ t' i : SSet.{w}) ⟶ (sidePart χ t i : SSet.{w}),
      j ≫ (sidePart χ t i).ι = (sidePart χ t' i).ι ≫ g := by
  subst h
  exact ⟨SSet.Subcomplex.lift ((sidePart χ (g ≫ t) i).ι ≫ g) (range_le_fullSubcomplex _ fun x =>
    (vertex_mem_fullSubcomplex_iff x.1).1 x.2), SSet.Subcomplex.lift_ι _ _⟩

/-- The points over the parts of a constant chain of modules without labels have the module as
output. -/
theorem exists_lift_ofParts {W : SSet.{w}}
    (ω : W ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{w})) (n : ℕ) :
    ∃ j : partPoints ω (constChain (HeckeActionOperad.moduleObject.{w} 0) n) ⟶
        (sidePart outputSide (pullback.fst _ ω) 0 : SSet.{w}),
      j ≫ (sidePart outputSide (pullback.fst _ ω) 0).ι = universalPoints.ofParts ω _ := by
  let σ : ComposableArrows HeckeActionOperad.{w} n :=
    constChain (HeckeActionOperad.moduleObject.{w} 0) n
  let t : universalPoints ω ⟶ nerve (UniversalPart HeckeActionOperad.toFinPtd.{w}) :=
    pullback.fst _ ω
  have ht : universalPoints.ofParts ω σ ≫ t =
      pullback.fst _ _ ≫ nerveMap (UniversalPart.ofPart σ) := pullback.lift_fst _ _ _
  have hmem : ∀ x : (partPoints ω σ) _⦋0⦌,
      outputSide.obj (nerveEquiv (t.app _ ((universalPoints.ofParts ω σ).app _ x))) = 0 := fun x =>
    (congrArg (fun c => outputSide.obj (nerveEquiv c)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app ht (op ⦋0⦌)) x)).trans (if_pos (Subsingleton.elim (α := Fin 1) _ _))
  exact ⟨SSet.Subcomplex.lift (universalPoints.ofParts ω σ) (range_le_fullSubcomplex _ hmem),
    SSet.Subcomplex.lift_ι _ _⟩

/-- The module in between moves by the identity over a chain of modules without labels. -/
theorem whiskerRight_ofPart_moduleLeaf (n : ℕ) :
    nerveMap (UniversalPart.ofPart (constChain (HeckeActionOperad.moduleObject.{w} 0) n)) ▷ Δ[1] ≫
      InfinityCat.nerveHomotopy moduleLeaf = SSet.const (NFin.pt 1) := by
  let σ : ComposableArrows HeckeActionOperad.{w} n :=
    constChain (HeckeActionOperad.moduleObject.{w} 0) n
  have hr : ∀ x : SubOperation HeckeActionOperad.toFinPtd.{w} σ,
      ((UniversalPart.ofPart σ).obj x).root = modulePosition ((UniversalPart.ofPart σ).obj x).tgt :=
    fun x => Subsingleton.elim (α := Fin 1) _ _
  have hG : UniversalPart.ofPart σ ⋙ UniversalPart.toFinPtd _ =
      (Functor.const _).obj (FinPtd.of.{w} 1) :=
    SubOperation.toFinPtd_constChain (π := HeckeActionOperad.toFinPtd.{w})
      (X := HeckeActionOperad.moduleObject.{w} 0) (r := modulePosition _)
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) n
  have hF : UniversalPart.ofPart σ ⋙ moduleMark = (Functor.const _).obj (FinPtd.of.{w} 1) := by
    have h : UniversalPart.ofPart σ ⋙ outputSide = (Functor.const _).obj 0 :=
      CategoryTheory.Functor.ext (fun x => if_pos (hr x)) fun _ _ _ => Subsingleton.elim _ _
    exact (congrArg (· ⋙ markChain.{w}) h).trans
      (Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (markChain.map_id 0))
  exact (whiskerRight_nerveMap_comp_nerveHomotopy _ _).trans (nerveHomotopy_eq_const hF hG _
    fun x => eq_eqToHom_of_isSome (Functor.congr_obj hF x) (Functor.congr_obj hG x) _ fun _ =>
      isSome_leafOfModule (hr x))

variable {E B W W₀ Z : SSet.{w}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}}
  (hp : IsCoCartesianFamily p) {U : B ⊗ NFin.{w} ⟶ E} (hU : U ≫ p = 𝟙 _)
  (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e))

include hp hU hUc in
/-- **An object over the points with the module as output, as a kernel**: the unit at the other
colours, and the object at the module without labels. -/
theorem exists_sectionAtModule (t : Z ⟶ nerve (UniversalPart HeckeActionOperad.toFinPtd.{w}))
    (b : Z ⟶ B) {a : (sidePart outputSide t 0 : SSet.{w}) ⟶ E}
    (ha : a ≫ p = (sidePart outputSide t 0).ι ≫ lift b (SSet.const (NFin.pt 1)))
    (hac : ∀ e, IsCoCartesianEdge p (a.app (op ⦋1⦌) e)) :
    ∃ s : Z ⟶ E, s ≫ p = lift b (t ≫ nerveMap (UniversalPart.toFinPtd _)) ∧
      (∀ e, IsCoCartesianEdge p (s.app (op ⦋1⦌) e)) ∧
      (sidePart outputSide t 1).ι ≫ s = (sidePart outputSide t 1).ι ≫
        lift b (t ≫ nerveMap (UniversalPart.toFinPtd _)) ≫ U ∧
      ∀ {K : SSet.{w}} {n : ℕ} {j : K ⟶ (sidePart outputSide t 0 : SSet.{w})}
        {q : K ⟶ nerve (SubOperation HeckeActionOperad.toFinPtd.{w}
          (constChain (HeckeActionOperad.moduleObject.{w} 0) n))},
        j ≫ (sidePart outputSide t 0).ι ≫ t = q ≫ nerveMap (UniversalPart.ofPart _) →
          AreNaturallyEquivalentOver p (j ≫ a) (j ≫ (sidePart outputSide t 0).ι ≫ s) := by
  obtain ⟨s, hs, hsc, hs₁, H, H₀, H₁, Hp, Hc⟩ := exists_markedSection hp hU hUc outputSide
    moduleLeaf t b ha hac
  refine ⟨s, hs, hsc, hs₁, fun {K n j q} hj => ?_⟩
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp.1).2
    ⟨j ▷ Δ[1] ≫ H, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, Hp, Category.assoc, ha, comp_lift, comp_lift, comp_lift]
    refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
    · rw [whiskerRight_fst_assoc]
    · rw [← comp_whiskerRight_assoc, hj]
      exact (comp_whiskerRight_assoc _ _ _ _).trans ((congrArg (_ ≫ ·)
        (whiskerRight_ofPart_moduleLeaf n)).trans ((SSet.comp_const _ _).trans
          (by simp only [SSet.comp_const]; rfl)))
  · rw [lift_whiskerRight_assoc, const_comp]
    exact Hc _
  · rw [ι₀_comp_assoc, H₀]
  · rw [ι₁_comp_assoc, H₁]

variable {ω : W ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{w})} {β : W ⟶ B}

include hp hU hUc in
/-- **An object over all points as a kernel.**  If it comes from another space, the kernel is
constant along the loops that are constant there. -/
theorem exists_pointKernel {c : W ⟶ W₀} {β₀ : W₀ ⟶ B} (hβ : c ≫ β₀ = β) {ε : W₀ ⟶ E}
    (hε : ε ≫ p = lift β₀ (SSet.const (NFin.pt 1)))
    (hεc : ∀ e, IsCoCartesianEdge p (ε.app (op ⦋1⦌) e)) :
    ∃ s : universalPoints ω ⟶ E, s ≫ p = universalPoints.base ω β ∧
      (∀ e, IsCoCartesianEdge p (s.app (op ⦋1⦌) e)) ∧
      (sidePart outputSide (pullback.fst _ ω) 1).ι ≫ s =
        (sidePart outputSide (pullback.fst _ ω) 1).ι ≫ universalPoints.base ω β ≫ U ∧
      (∀ n, AreNaturallyEquivalentOver p (pullback.snd _ _ ≫ c ≫ ε)
        (universalPoints.ofParts ω (constChain (HeckeActionOperad.moduleObject.{w} 0) n) ≫ s)) ∧
      ∃ s₀ : nerve (UniversalPart HeckeActionOperad.toFinPtd.{w}) ⊗ W₀ ⟶ E,
        s = lift (pullback.fst _ _) (pullback.snd _ _ ≫ c) ≫ s₀ := by
  let t : (nerve (UniversalPart HeckeActionOperad.toFinPtd.{w}) ⊗ W₀ : SSet.{w}) ⟶ _ := fst _ _
  let g : universalPoints ω ⟶ nerve (UniversalPart HeckeActionOperad.toFinPtd.{w}) ⊗ W₀ :=
    lift (pullback.fst _ _) (pullback.snd _ _ ≫ c)
  have hg : g ≫ t = pullback.fst _ _ := lift_fst _ _
  obtain ⟨s, hs, hsc, hs₁, h⟩ := exists_sectionAtModule hp hU hUc t (snd _ _ ≫ β₀)
    (a := (sidePart outputSide t 0).ι ≫ snd _ _ ≫ ε)
    (by simp only [Category.assoc, hε, comp_lift, SSet.comp_const]) fun e => hεc _
  have hb : g ≫ lift (snd _ _ ≫ β₀) (t ≫ nerveMap (UniversalPart.toFinPtd _)) =
      universalPoints.base ω β := by
    rw [comp_lift, lift_snd_assoc, Category.assoc, hβ, reassoc_of% hg]
    rfl
  refine ⟨g ≫ s, (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hs).trans hb), fun e => hsc _, ?_,
    fun n => ?_, s, rfl⟩
  · obtain ⟨j, hj⟩ := exists_comp_sidePart outputSide hg 1
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) hj).symm.trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hs₁).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hj).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg ((sidePart outputSide _ 1).ι ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) hb)))
  · obtain ⟨i, hi⟩ := exists_comp_sidePart outputSide hg 0
    obtain ⟨j, hj⟩ := exists_lift_ofParts ω n
    have hk {T : SSet.{w}} (f : _ ⟶ T) : (j ≫ i) ≫ (sidePart outputSide t 0).ι ≫ f =
        universalPoints.ofParts ω _ ≫ g ≫ f :=
      (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) hi).trans (Category.assoc _ _ _)))).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g ≫ f) hj)))
    refine (congrArg₂ (AreNaturallyEquivalentOver p) ((hk _).trans ?_) (hk s)).mp
      (h (j := j ≫ i) (q := pullback.fst _ _) ((hk t).trans ?_))
    · exact (congrArg (_ ≫ ·) ((lift_snd_assoc _ _ _).trans (Category.assoc _ _ _))).trans
        (pullback.lift_snd_assoc _ _ _ _)
    · exact (congrArg (_ ≫ ·) hg).trans (pullback.lift_fst _ _ _)

end SatakeTheory.MainEquivalence
