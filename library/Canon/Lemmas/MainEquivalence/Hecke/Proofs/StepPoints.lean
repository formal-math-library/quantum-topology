import Canon.Lemmas.MainEquivalence.Hecke.DiscClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ClassPoints
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscColour
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDisc
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ModifiedClasses

/-!
# The steps of a modification are points of the affine Grassmannian

A colour acts on a bundle by a modification at several labels, which agree along a map of labels and
are disjoint otherwise.  The disc of the colour is then made of one step for each label that is
left, and these steps are points of the affine Grassmannian with the classes of the modification.

## Main results

* `SatakeTheory.MainEquivalence.hasLabelClass_labelsDiscChain`: the disc of a chain on the curve.
* `SatakeTheory.MainEquivalence.exists_openPoint_of_hasModification`: the steps as points of the
  affine Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral SSet
  LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (colour identity)
open SatakeTheory.HeckeKernel SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.OneLabel
open SatakeTheory.OpenWindow

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- **The disc of a chain on the curve** has the classes of its modification. -/
theorem hasLabelClass_labelsDiscChain {c : (labelsActionFibre L e).obj}
    {x : testScheme ((labelsActionFibre L e).p.obj c) ⟶ X}
    (hx : ∀ i, ((labelsModification L e).obj c).points i = x ∨
      LiesOffGraphs (fun _ : PUnit.{1} => x.left) (𝟙 _)
        (((labelsModification L e).obj c).points i).left)
    {i : Fin (n + 1)} (hi : ((labelsModification L e).obj c).points ⟨i⟩ = x)
    {a : PointClass (hopfGroup k H) x}
    (h : HasCurveClass ((labelsModification L e).obj c) (𝟙 _) a) :
    HasLabelClass hL ((labelsDiscChain hL hG n s).obj ((labelsChainColour hG e).obj c)) i a := by
  have ht := isMapOver_transportHom (exists_isHomLift_of_leftFibrations hG) (toColourPart.{u} e)
    ((chainInclusion hG (mapOperation (colourAction.{u + 1} n e))).obj c)
  obtain ⟨B, hB, hB', f, hf, h', hf'⟩ := exists_crossChain_of_isMapOver ht (A := c.1) rfl
  obtain rfl : B = (labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c) :=
    Sum.inl.inj (Collage.right.inj (hB.trans
      (colourChainInclusion_obj_labelsDiscPoint hG ((labelsChainColour hG e).obj c)).symm))
  let B := (labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c)
  have hh : (colour B.colourChain.chain.operation).isHecke = true := by
    rw [B.colourChain.operation_eq, show B.colourChain.operation = _ from hB']
    rfl
  let x₀ := (forgetCurveRoots L _).obj c
  have h₀ := lift_labelsNodes (B := B.colourChain) hB' x₀ hf hh
  obtain ⟨φ, hφ, hl, hl', hφl⟩ := exists_discLabels (B := B.colourChain) (e := e) hB'
  have hf₁ : f.map ≫ eqToHom h'.symm = 𝟙 _ := (congrArg (· ≫ _) hf').trans (eqToHom_trans _ _)
  have hp (i : Fin (n + 1)) : testHom (eqToHom h'.symm) ≫ B.colourChain.chain.points
      (B.colourChain.label (φ i)) = ((labelsModification L e).obj c).points ⟨i⟩ := by
    have h₁ := (f.points_eq (φ i)).trans (congrArg (fun j => testHom f.map ≫ c.1.chain.points j)
      (hφl x₀ hf i))
    refine (congrArg (testHom (eqToHom h'.symm) ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((PuncturedDiscData.testHom_comp _ _).symm.trans
        ((congrArg testHom hf₁).trans (PuncturedDiscData.testHom_id _)))).trans
          (Category.id_comp _)))
  have key := h.hasDiscClass (A := x₀.1) f hh h₀.1 h₀.2.1 h₀.2.2 (φ := eqToHom h'.symm)
    ((congrArg (· ≫ _) hf').trans (eqToHom_trans _ _))
    { map := eqToHom h'.symm
      exists_eq q hq :=
        ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, Set.mem_univ _, rfl⟩,
          (hp i).trans (hi.trans (Finset.mem_singleton.1 hq).symm)⟩
      mem_punctured p hq := by
        obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        obtain ⟨i, rfl⟩ := (hl.comp hφ) j
        rcases hx ⟨i⟩ with h | h
        · exact Or.inl (Finset.mem_singleton.2 ((hp i).trans h))
        · refine Or.inr fun t q => ?_
          change _ ≠ _ ≫ _ ≫ q.1.left
          rw [Finset.mem_singleton.1 q.2]
          exact (hp i).symm ▸ h t PUnit.unit } rfl
  exact ⟨hh, h'.symm, (congrArg (fun l => testHom (eqToHom h'.symm) ≫ B.colourChain.chain.points l)
    (hl' (labelsDiscPoint_operation hG _) i)).trans ((hp i).trans hi), key⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Points over a composite. -/
private theorem testHom_comp_eq {R R' S : CommAlgCat.{u} k} {φ : R ⟶ R'} {ψ : R' ⟶ S} {η : R ⟶ S}
    (h : φ ≫ ψ = η) {p : testScheme R ⟶ X} {q : testScheme R' ⟶ X} (hp : testHom φ ≫ p = q) :
    testHom η ≫ p = testHom ψ ≫ q := by
  rw [← h, ← hp, PuncturedDiscData.testHom_comp, Category.assoc]

omit [IsAlgClosed k] [Algebra.FiniteType k H] [IsSmoothProjectiveCurve X.hom] in
/-- A moved point over a composite. -/
private theorem testHom_movedPoint {P : BunPoint X (hopfGroup k H)} (x : testScheme P.algebra ⟶ X)
    {A R S : CommAlgCat.{u} k} (φ : P.algebra →ₐ[k] A) (f : A ⟶ R) (g : R ⟶ S) :
    testHom g ≫ testHom f ≫ movedPoint x φ = testHom (CommAlgCat.ofHom φ ≫ f ≫ g) ≫ x :=
  (testHom_comp_eq (φ := CommAlgCat.ofHom φ ≫ f) (Category.assoc _ _ _)
    (testHom_comp_eq rfl rfl)).symm

omit [IsAlgClosed k] in
variable {hL} in
/-- The label of a chain that maps to one of the affine Grassmannian over an open of the curve. -/
theorem points_openPoint {V : X.left.Opens} {b : (openGrassmannian H V).obj}
    {a : (localFibre hL (identity (heckeColour.{u} 0))).obj} (m : a ⟶ openPointChain hL b)
    (l : FactorisationOperation.Label b.obj.obj.point.chain.operation) :
    b.obj.obj.point.chain.points l = testHom
      ((localFibre hL (identity (heckeColour.{u} 0))).p.map m) ≫
        LocalHecke.labelPoint hL (0 : Fin 1) a := by
  have e : LocalHecke.labelPoint hL (0 : Fin 1) (openPointChain hL b) = b.obj.obj.point.chain.points
    (FactorisationOperation.labelMap (eqToHom b.obj.obj.operation_eq) (0 : Fin 1)) := rfl
  exact ((b.property.eq_point l).trans (b.property.eq_point _).symm).trans
    (e.symm.trans (labelPoint_map hL (0 : Fin 1) m).symm)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)}
  {hq : Function.Surjective q}

include hH in
/-- **Steps with a class** at a point over an open of the curve with a coordinate are points of the
affine Grassmannian. -/
theorem exists_openPoint_of_hasLabelClass {V : X.left.Opens} {t : Γ(X.left, V)}
    (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
    {a : (localFibre hL (identity (heckeColour.{u} 0))).obj} {R : CommAlgCat.{u} k}
    {x : testScheme R ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {c : PointClass (hopfGroup k H) x}
    (h : HasLabelClass hL a (0 : Fin 1) c) :
    ∃ (b : (openGrassmannian H V).obj) (m : a ⟶ openPointChain hL b)
      (ψ : R ⟶ (openGrassmannian H V).p.obj b)
      (e : R = (localFibre hL (identity (heckeColour.{u} 0))).p.obj a),
        eqToHom e ≫ (localFibre hL (identity (heckeColour.{u} 0))).p.map m = ψ ∧
          IsIso ((localFibre hL (identity (heckeColour.{u} 0))).p.map m) ∧
          (∀ l, b.obj.obj.point.chain.points l = testHom ψ ≫ x) ∧
          (movingClass hV ht).cls b = (torsorGrassmannian (hopfGroup k H)).map ψ
            (seriesClass hV ht (isDiscIn_pointDisc hx) c) := by
  obtain ⟨ha, e, hp, h⟩ := h
  have h' : (localFibre hL (identity (heckeColour.{u} 0))).p.obj a = R := e
  have := (eqToIso h').isIso_hom
  obtain ⟨b, m, ψ, hψ, hm, hb⟩ := exists_openPoint_of_hasDiscClass hH hL hV ht ha
    (φ := eqToHom h') hx h
  exact ⟨b, m, ψ, h'.symm, (congrArg (eqToHom h'.symm ≫ ·) hm.symm).trans
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp ψ)),
      hm ▸ (eqToIso h' ≪≫ asIso ψ).isIso_hom,
        fun l => (points_openPoint m l).trans (testHom_comp_eq hm hp), hb⟩

include hH in
/-- **The steps of a modification at its labels** are points of the affine Grassmannian with the
classes of the modification. -/
theorem exists_openPoint_of_hasModification {B : BunPoint X (hopfGroup k H)}
    {G : ULift.{u} (Fin (r + 1)) → FramedPoint B} (hB : AreApart fun j => (G j).point)
    {A : CommAlgCat.{u} k} {M : Modification A (fun j => (G j).point) B.torsor} (i : Fin (n + 1))
    {g : (torsorGrassmannian (hopfGroup k H)).obj A} (hg : (G ⟨q i⟩).HasClass M g)
    {c : (labelsActionFibre L e).obj} {φ : A ⟶ (labelsActionFibre L e).p.obj c}
    (hc : HasModification ((labelsModification L e).obj c) M φ)
    (hp : ∀ i, ((labelsModification L e).obj c).points ⟨i⟩ =
      testHom (CommAlgCat.ofHom M.map ≫ φ) ≫ (G ⟨q i⟩).point)
    {w : (localFibre hL (identifyApart.{u} hq)).obj}
    {m₀ : w.1 ⟶ ((labelsDiscChain hL hG n s).obj ((labelsChainColour hG e).obj c)).1}
    (h₀ : IsMapOver (RootedChainPoint.toBase k H X) (identifyStep hq) m₀)
    {o : (localFibre hL (colourIdentity (.single ⟨r, ⊥, true⟩) (0 : Fin 1))).obj} {m₁ : w.1 ⟶ o.1}
    (h₁ : IsMapOver (RootedChainPoint.toBase k H X) (toOutputIdentity (0 : Fin 1)
      (identifyLabels q hq ≫ separateLabels r)) m₁)
    {x : (localFibre hL (apartSteps.{u} r)).obj} {m₂ : x.1 ⟶ o.1}
    (h₂ : IsMapOver (RootedChainPoint.toBase k H X)
      (toOutputIdentity (0 : Fin 1) (separateSteps r)) m₂)
    {z : (localFibre hL (colourIdentity (steps (r + 1)) (q i))).obj}
    {m₃ : x.1 ⟶ z.1} (h₃ : IsMapOver (RootedChainPoint.toBase k H X) (toStep r (q i)) m₃)
    {w' : (localFibre hL (memberOperation.{u} r (q i))).obj} {m₄ : w'.1 ⟶ z.1}
    (h₄ : IsMapOver (RootedChainPoint.toBase k H X) (memberStep r (q i)) m₄)
    {a : (localFibre hL (identity (heckeColour.{u} 0))).obj} {m₅ : w'.1 ⟶ a.1}
    (h₅ : IsMapOver (RootedChainPoint.toBase k H X) (aloneStep r (q i)) m₅) :
    ∃ (b : (openGrassmannian H (G ⟨q i⟩).chart).obj) (m : a ⟶ openPointChain hL b)
      (ψ : A ⟶ (openGrassmannian H (G ⟨q i⟩).chart).p.obj b)
      (h : (labelsActionFibre L e).p.obj c =
        (localFibre hL (identity (heckeColour.{u} 0))).p.obj a),
        φ ≫ eqToHom h ≫ (localFibre hL (identity (heckeColour.{u} 0))).p.map m = ψ ∧
          IsIso ((localFibre hL (identity (heckeColour.{u} 0))).p.map m) ∧
          (∀ l, b.obj.obj.point.chain.points l =
            testHom (CommAlgCat.ofHom M.map ≫ ψ) ≫ (G ⟨q i⟩).point) ∧
          (movingClass (G ⟨q i⟩).isAffineOpen (G ⟨q i⟩).isCoordinate).cls b =
            (torsorGrassmannian (hopfGroup k H)).map ψ g := by
  have hp' (i) : ((labelsModification L e).obj c).points ⟨i⟩ =
      testHom φ ≫ movedPoint (G ⟨q i⟩).point M.map :=
    (hp i).trans ((congrArg (· ≫ (G ⟨q i⟩).point) (PuncturedDiscData.testHom_comp _ _)).trans
      (Category.assoc _ _ _))
  have hy (l : ULift.{u} (Fin (n + 1))) : ((labelsModification L e).obj c).points l =
      testHom φ ≫ movedPoint (G ⟨q i⟩).point M.map ∨
        LiesOffGraphs (fun _ : PUnit.{1} => (testHom φ ≫ movedPoint (G ⟨q i⟩).point M.map).left)
          (𝟙 _) (((labelsModification L e).obj c).points l).left := by
    rcases eq_or_ne (q i) (q l.1) with h | h
    · exact Or.inl (h ▸ hp' l.1)
    · refine Or.inr ?_
      rw [hp' l.1]
      exact ((hB (i := ⟨q i⟩) (j := ⟨q l.1⟩) fun h' => h (congrArg ULift.down h')).restrict
        (testHom (CommAlgCat.ofHom M.map)).left).restrict (testHom φ).left
  obtain ⟨g', hg', h⟩ := hg.hasCurveClass hc hy
  have h₆ := hasLabelClass_step h₀ h₁ h₂ i h₃ h₄ h₅
    (hasLabelClass_labelsDiscChain hL hG hy (hp' i) h)
  have hV : ⊤ ≤ (testHom φ ≫ movedPoint (G ⟨q i⟩).point M.map).left ⁻¹ᵁ (G ⟨q i⟩).chart :=
    fun _ _ => (G ⟨q i⟩).le_preimage trivial
  have key := exists_openPoint_of_hasLabelClass hL hH (G ⟨q i⟩).isAffineOpen
    (G ⟨q i⟩).isCoordinate hV h₆
  obtain ⟨b, m, ψ, e', hm, hm', hl, hb⟩ := key
  exact ⟨b, m, φ ≫ ψ, e', congrArg (φ ≫ ·) hm, hm',
    fun l => (hl l).trans (testHom_movedPoint (G ⟨q i⟩).point M.map φ ψ),
    hb.trans ((congrArg _ (hg' _)).trans (Functor.map_comp_apply ..).symm)⟩

end SatakeTheory.MainEquivalence

end
