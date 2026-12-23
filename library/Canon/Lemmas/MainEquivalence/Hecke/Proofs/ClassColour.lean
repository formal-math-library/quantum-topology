import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineValues
import Canon.Lemmas.MainEquivalence.Hecke.PolynomialRoots
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KernelValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PairCrystal

/-!
# The colour of a chain depends on its point and its loop alone

Let one colour act in two chains on the curve over a polynomial ring with coefficients in an
algebraically closed field, at one point.  If both change their last bundles, which have sections on
the disc at the point, by one loop, then the colours of the chains are isomorphic.

## Main results

* `SatakeTheory.MainEquivalence.exists_chainColour_hom`: maps of discs are maps of colours.
* `SatakeTheory.MainEquivalence.exists_chainColour_hom_of_class`: chains with the same loop.
* `SatakeTheory.MainEquivalence.exists_chainColour_hom_of_hom`: images of a chain.
* `SatakeTheory.MainEquivalence.exists_kernel_of_mvPolynomial`: kernels along affine spaces.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry SSet
  LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.ChainMoves (Disc)
open LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
open SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.PointFibre
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

section Loops

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V)
  (ht : IsCoordinate X.hom t) {A B : RootedGrassmannianPoint k H X 0} (hA : IsLabelIn V A)
  (hB : IsLabelIn V B) {g : LoopGroup k H A.point.chain.algebra}

/-- A point of the Grassmannian with the class of a loop has a section of its second bundle. -/
theorem exists_lastSection (h : openClass hV ht hA = loopTorsorClass k H _ g) :
    ∃ r : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot,
      r ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _ := by
  have h' : seriesClass hV ht hA.isDiscIn (modification A).toClass = loopTorsorClass k H _ g := h
  obtain ⟨r, hr, -⟩ := TrivialisedTorsor.exists_section_of_toClass_eq
    ((bijective_seriesClass hV ht hA.isDiscIn).1
      (h'.trans (seriesClass_discLoop hV ht hA.isDiscIn g).symm))
  exact ⟨r, hr⟩

/-- **Points of the Grassmannian with one label and one loop** have isomorphic chains. -/
theorem exists_chainHom_of_loop (h : openClass hV ht hA = loopTorsorClass k H _ g)
    (φ : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i j, B.point.chain.points i = testHom φ ≫ A.point.chain.points j)
    (h' : openClass hV ht hB = loopTorsorClass k H _ ((loopGroupPresheaf k H).map φ g)) :
    ∃ f : ChainPoint.Hom A.point.chain B.point.chain,
      f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm) ∧ f.map = φ := by
  obtain ⟨r, hr⟩ := exists_lastSection hV ht hA h
  obtain ⟨r', hr'⟩ := exists_lastSection hV ht hB h'
  obtain ⟨f, ⟨hf, hm⟩, -⟩ := existsUnique_isFramed hV ht hA hB hr hr' φ (fun i => hp i _)
    ((congrArg _ h).trans ((OneLabel.map_loopTorsorClass φ g).trans h'.symm))
  exact ⟨f, hf.operation_eq, hm⟩

end Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {R : CommAlgCat.{u} k}
  (r : R ≅ CommAlgCat.of k (MvPolynomial (Fin 1) K)) {c d : (actionFibre L e).obj}
  (hc : c.1.chain.algebra = R) (hd : d.1.chain.algebra = R)

include r hc hd in
/-- **Maps of the discs of two chains are maps of their colours**, over polynomial rings. -/
theorem exists_chainColour_hom
    (f : ChainPoint.Hom (colourDisc hG c).point.chain (colourDisc hG d).point.chain)
    (ho : f.operation =
      eqToHom ((colourDisc_operation hG c).trans (colourDisc_operation hG d).symm))
    (hf : ∃ h, f.map = eqToHom h) :
    ∃ m : (chainColour hG e).obj c ⟶ (chainColour hG e).obj d,
      (colourFibre hG s).p.IsHomLift (𝟙 R) m := by
  have hcd : (colourDisc hG c).operation = (colourDisc hG d).operation :=
    (discPoint_obj_operation hG s _).trans (discPoint_obj_operation hG s _).symm
  let F : (colourDisc hG c).colourChain ⟶ (colourDisc hG d).colourChain := ⟨eqToHom hcd, f, by
    change _ ≫ f.operation ≫ _ = _
    rw [ho, eqToHom_trans, eqToHom_trans, eqToHom_map]⟩
  obtain ⟨h₁, h₁'⟩ := exists_map_crossDisc hG c
  obtain ⟨h₂, hf⟩ := hf
  obtain ⟨Z, hZ⟩ := exists_rootedCrossChain_of_mvPolynomial hχ ((crossDisc hG c).chain.postcomp F)
    (Grassmannian.not_isSplit_identity (colourDisc_operation hG d))
    (CommAlgCat.algEquivOfIso (eqToIso hc ≪≫ r)).toRingEquiv
    (CommAlgCat.algEquivOfIso (eqToIso ((h₁.trans h₂).symm.trans hc) ≪≫ r)).toRingEquiv
  have key : ∀ {ρ : ModuleOperation.{u + 1}} {τ τ' : ColourOperation.{u + 1}} (h : τ = τ')
      (o : CrossMap ρ τ), HEq (o.postcomp (eqToHom h)) o := by
    rintro ρ τ _ rfl o
    exact heq_of_eq
      (Category.comp_id (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{u + 1}) _)
  have hZ' : IsMapOver (HeckeChain.toBase χ hχ) (toActing.{u} e)
      (show ((chainInclusion hG (mapOperation (colourAction.{u + 1} 0 e))).obj c).1 ⟶
        (colourChainInclusion χ hχ).obj (colourDisc hG d) from Z) := by
    refine ⟨((chainInclusion hG _).obj c).2,
      congrArg (fun τ : ColourOperation.{u + 1} => τ.whole) (operation_crossDisc hG d).1,
      h₁.trans h₂, Prod.ext (eq_of_heq (HEq.trans ?_
        ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)) ?_⟩
    · exact (heq_of_eq (congrArg (fun x => x.operation) hZ)).trans
        ((key hcd _).trans (operation_crossDisc hG c).2)
    · exact (congrArg (fun x => x.map) hZ).trans
        ((congrArg₂ (· ≫ ·) h₁' hf).trans (eqToHom_trans _ _))
  obtain ⟨w, ⟨hw, -⟩, -⟩ := (isMapOver_toColourDisc hG c).existsUnique_factor
    (existsUnique_factor_of_leftFibrations hG) (hZ'.congr (Category.comp_id _).symm)
  have key' : ∀ {a b a' b' : HeckeChain χ hχ} (_ : a = a') (_ : b = b') {m : a ⟶ b},
      IsMapOver (HeckeChain.toBase χ hχ) (𝟙 (actingColour.{u} s).whole) m →
        ∃ m' : a' ⟶ b', IsMapOver (HeckeChain.toBase χ hχ) (𝟙 (actingColour.{u} s).whole) m' := by
    rintro a b _ _ rfl rfl m h
    exact ⟨m, h⟩
  obtain ⟨w', hw'⟩ := key' (colourChainInclusion_obj_discPoint hG s ((chainColour hG e).obj c))
    (colourChainInclusion_obj_discPoint hG s ((chainColour hG e).obj d)) hw
  obtain ⟨φ, -⟩ := exists_fiberHom (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG)
    (a := ⟨(chainColour hG e).obj c, ((chainColour hG e).w_obj c).trans hc⟩)
    (b := ⟨(chainColour hG e).obj d, ((chainColour hG e).w_obj d).trans hd⟩) hw'
  exact ⟨φ.1, φ.2⟩

variable [IsAlgClosed k] [Algebra.FinitePresentation k H]
  {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).obj}
  {a : Fin (besideColour.{u + 1} s).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 e)) = {a})
  (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
    ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))
  (n' : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
    ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj d))
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v))]
  (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v) i = x)
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

include r in
/-- **Chains that change their last bundles by one loop at one point** have isomorphic colours. -/
theorem exists_chainColour_hom_of_class
    (hp : actingPoint d = testHom (eqToHom (hc.trans hd.symm)) ≫ actingPoint c)
    {g : LoopGroup k H c.1.chain.algebra}
    (hg : (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g)
    (hg' : (lastClass ha hy σ hV ht hx).cls (lastPoint d n') =
      loopTorsorClass k H _ ((loopGroupPresheaf k H).map (eqToHom (hc.trans hd.symm)) g)) :
    ∃ m : (chainColour hG e).obj c ⟶ (chainColour hG e).obj d,
      (colourFibre hG s).p.IsHomLift (𝟙 R) m := by
  have key : ∀ {A B C D : CommAlgCat.{u} k} (h : A = B) (h₁ : A = C) (h₂ : B = D) (h₃ : C = D)
      (g : LoopGroup k H A), (loopGroupPresheaf k H).map (eqToHom h₂)
        ((loopGroupPresheaf k H).map (eqToHom h) g)⁻¹ =
          (loopGroupPresheaf k H).map (eqToHom h₃)
            ((loopGroupPresheaf k H).map (eqToHom h₁) g⁻¹) := by
    rintro A _ _ _ rfl rfl rfl _ g
    rw [eqToHom_refl, Functor.map_id_apply, Functor.map_id_apply, Functor.map_id_apply]
    exact congrArg (·⁻¹) (Functor.map_id_apply (loopGroupPresheaf k H) A g)
  obtain ⟨τ, hτ⟩ := exists_actionPoint_class hG ha n σ hy hV ht hx hg
  obtain ⟨τ', hτ'⟩ := exists_actionPoint_class hG ha n' σ hy hV ht hx hg'
  obtain ⟨h₁, h₁'⟩ := exists_map_crossDisc hG c
  obtain ⟨h₂, h₂'⟩ := exists_map_crossDisc hG d
  have hA := isLabelIn_actionPoint hG τ (V := V) (fun _ _ => hx trivial)
    (actingPoint_id (actingPoint_eq_chainPoint ha n hy))
  have hB := isLabelIn_actionPoint hG τ' (V := V) (fun _ _ => hx trivial)
    (actingPoint_id (actingPoint_eq_chainPoint ha n' hy))
  have h := h₁.symm.trans ((hc.trans hd.symm).trans h₂)
  have h₃ (i j) : (colourDisc hG d).point.chain.points i =
      testHom (eqToHom h) ≫ (colourDisc hG c).point.chain.points j := by
    refine (colourDisc_points_eq hG d i).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (colourDisc_points_eq hG c j).symm))
    rw [hp, h₁', h₂', ← Category.assoc, ← Category.assoc, ← PuncturedDiscData.testHom_comp,
      ← PuncturedDiscData.testHom_comp, eqToHom_trans, eqToHom_trans]
  have h₄ : openClass hV ht hB = loopTorsorClass k H _ ((loopGroupPresheaf k H).map (eqToHom h)
      ((loopGroupPresheaf k H).map (crossDisc hG c).chain.map g⁻¹)) := by
    refine (hτ' hB).trans (congrArg (loopTorsorClass k H _) ?_)
    rw [h₁', h₂']
    exact key _ _ _ _ g
  obtain ⟨f, hf, hm⟩ := exists_chainHom_of_loop hV ht hA hB (hτ hA) (eqToHom h) h₃ h₄
  exact exists_chainColour_hom hG r hc hd f hf ⟨h, hm⟩

omit [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] in
/-- The classes of chains are natural. -/
theorem map_lastClass_cls (m : c ⟶ d)
    (h : n ≫ (lastChain L (colourAction.{u + 1} 0 e)).map ((toRootedTarget _).map m) = n') :
    (torsorGrassmannian (hopfGroup k H)).map ((actionFibre L e).p.map m)
      ((lastClass ha hy σ hV ht hx).cls (lastPoint c n)) =
        (lastClass ha hy σ hV ht hx).cls (lastPoint d n') :=
  (lastClass ha hy σ hV ht hx).map_cls (a := lastPoint c n) (b := lastPoint d n')
    ⟨(toRootedTarget _).map m, h⟩

include r in
/-- **The colours of two images of a chain** are isomorphic if its point and its loop, over a
smaller algebra, have the same images. -/
theorem exists_chainColour_hom_of_hom {S : CommAlgCat.{u} k} {f : S ⟶ (actionFibre L e).p.obj c}
    {y : testScheme S ⟶ X} (hcy : actingPoint c = testHom f ≫ y) {g : LoopGroup k H S}
    (hg : (lastClass ha hy σ hV ht hx).cls (lastPoint c n) =
      loopTorsorClass k H _ ((loopGroupPresheaf k H).map f g)) {c₁ c₂ : (actionFibre L e).obj}
    (m₁ : c ⟶ c₁) (m₂ : c ⟶ c₂) (h₁ : (actionFibre L e).p.obj c₁ = R)
    (h₂ : (actionFibre L e).p.obj c₂ = R)
    (h : (f ≫ (actionFibre L e).p.map m₁) ≫ eqToHom (h₁.trans h₂.symm) =
      f ≫ (actionFibre L e).p.map m₂) :
    ∃ m : (chainColour hG e).obj c₁ ⟶ (chainColour hG e).obj c₂,
      (colourFibre hG s).p.IsHomLift (𝟙 R) m := by
  let ν {d : (actionFibre L e).obj} (m : c ⟶ d) :=
    n ≫ (lastChain L (colourAction.{u + 1} 0 e)).map ((toRootedTarget (toEnd _)).map m)
  have hν {d : (actionFibre L e).obj} (m : c ⟶ d) :
      (lastClass ha hy σ hV ht hx).cls (lastPoint d (ν m)) = loopTorsorClass k H _
        ((loopGroupPresheaf k H).map (f ≫ (actionFibre L e).p.map m) g) := by
    have h₀ : (loopGroupPresheaf k H).map (f ≫ (actionFibre L e).p.map m) g =
        (loopGroupPresheaf k H).map ((actionFibre L e).p.map m)
          ((loopGroupPresheaf k H).map f g) := Functor.map_comp_apply (loopGroupPresheaf k H) _ _ _
    rw [h₀]
    refine (map_lastClass_cls ha n (ν m) hy σ hV ht hx m rfl).symm.trans ((congrArg _ hg).trans ?_)
    exact OneLabel.map_loopTorsorClass _ _
  have hpt {d : (actionFibre L e).obj} (m : c ⟶ d) :
      actingPoint d = testHom (f ≫ (actionFibre L e).p.map m) ≫ y := by
    refine (actingPoint_eq m).trans ((congrArg (_ ≫ ·) hcy).trans ?_)
    rw [PuncturedDiscData.testHom_comp, Category.assoc]
    rfl
  refine exists_chainColour_hom_of_class hG r h₁ h₂ ha (ν m₁) (ν m₂) hy σ hV ht hx ?_ (hν m₁) ?_
  · rw [hpt m₁, hpt m₂, ← h, PuncturedDiscData.testHom_comp _ (eqToHom _), Category.assoc]
    rfl
  · refine (hν m₂).trans (congrArg (loopTorsorClass k H _) ?_)
    rw [← h]
    exact Functor.map_comp_apply (loopGroupPresheaf k H) _ _ g

variable [CharZero k]

/-- **The kernel of a colour is constant along affine spaces** at a chain that changes its last
bundle by a loop which is, if the moving point is so too. -/
theorem exists_kernel_of_mvPolynomial (J : HoCrystals (colourFibre hG s)) {R : CommAlgCat.{u} k}
    [Algebra.Smooth k R] {τ : Type u} [Finite τ]
    (i : CommAlgCat.of k (MvPolynomial τ R) ≅ (actionFibre L e).p.obj c)
    {f : R ⟶ (actionFibre L e).p.obj c}
    (hf : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (MvPolynomial τ R)) ≫ i.hom = f)
    {y : testScheme R ⟶ X} (hc : actingPoint c = testHom f ≫ y) {g : LoopGroup k H R}
    (hg : (lastClass ha hy σ hV ht hx).cls (lastPoint c n) =
      loopTorsorClass k H _ ((loopGroupPresheaf k H).map f g)) :
    ∃ N : SchemeCrystals (testScheme R), Nonempty ((chartRestriction c).obj
      ((hoPull (deRhamMap (chainColour hG e))).obj J) ≅ (schemeInverse (testHom f)).obj N) :=
  exists_value_of_polynomials (chainColour hG e) i hf
    (fun r _ _ m₁ m₂ => exists_chainColour_hom_of_hom hG r ha n hy σ hV ht hx hc hg m₁ m₂) J

end SatakeTheory.MainEquivalence

end
