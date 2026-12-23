import Canon.Lemmas.SatakeTheory.Existence.Spinor.OuterForm

/-!
# Changes of the chart of half forms

The residue forms of two charts correspond under multiplication of sections by the quotient of the
generators of the half forms.  So a morphism of chains at one point and charts of its source and
target give a semilinear isometry of the sections off the points, functorially.

## Main definitions

* `SatakeTheory.chartPush`: the isometry.

## Main results

* `SatakeTheory.outerForm_chartPush`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral QuadraticMap
open LanglandsTheory.Hecke (topNode)
open LanglandsTheory.LoopFamilies (imageHom imageHom_map)
open LanglandsTheory.PointsDescend (toPunctureAll)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (functions_square wholeDisc wholeDisc_punctured wholeDiscHom)

namespace SatakeTheory

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  {hA : (colour A.operation).isHecke = true} {hB : (colour B.operation).isHecke = true}
  (c : (functionsFunctor.obj ((topNode hB).disc B.points) : Type u))

/-- Multiplication of the sections off the points by a function. -/
def scaleOuter : OuterSections B hB →ₗ[B.algebra] OuterSections B hB where
  toFun s := c • s
  map_add' := smul_add _
  map_smul' r s := smul_comm c (((topNode hB).disc B.points).baseHom r) s

theorem scaleOuter_apply (s : OuterSections B hB) : scaleOuter c s = c • s :=
  rfl

/-- The map of sections off the points of a morphism of chains, times a function. -/
def scaledPush (f : ChainPoint.Hom A B) (h : topNode hA ≤ (topNode hB).lift f.operation) :
    OuterSections A hA →ₛₗ[f.map.hom.toRingHom] OuterSections B hB :=
  (scaleOuter c).comp (nodePush f h)

theorem scaledPush_apply (f : ChainPoint.Hom A B) (h : topNode hA ≤ (topNode hB).lift f.operation)
    (s : OuterSections A hA) : scaledPush c f h s = c • nodePush f h s :=
  LinearMap.comp_apply _ _ _

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {𝒜 : HalfFormAtlas X}

variable {A B C : ChainPoint.{u, w} X (hopfGroup k H)} {hA : (colour A.operation).isHecke = true}
  {hB : (colour B.operation).isHecke = true} {hC : (colour C.operation).isHecke = true}

variable (𝒜 B) in
/-- The quotient of the generators of two charts off the points of a chain. -/
def outerChange (hB : (colour B.operation).isHecke = true) (i j : 𝒜.Chart) :
    (functionsFunctor.obj ((topNode hB).disc B.points) : Type u) :=
  (functionsFunctor.map (toPunctureAll (wholeDisc B))).hom (𝒜.change i j (wholeDisc B))

/-- Multiplication of the sections off the points by the quotient of the generators. -/
def outerScale (i j : 𝒜.Chart) : OuterSections B hB →ₗ[B.algebra] OuterSections B hB :=
  scaleOuter (outerChange 𝒜 B hB i j)

/-- The map of sections off the points of a morphism of chains and of two charts. -/
def chartPush (f : ChainPoint.Hom A B) (h : topNode hA ≤ (topNode hB).lift f.operation)
    (i j : 𝒜.Chart) : OuterSections A hA →ₛₗ[f.map.hom.toRingHom] OuterSections B hB :=
  scaledPush (outerChange 𝒜 B hB i j) f h

variable (f : ChainPoint.Hom A B) (h : topNode hA ≤ (topNode hB).lift f.operation) (i j : 𝒜.Chart)

theorem outerScale_apply (s : OuterSections B hB) :
    outerScale i j s = outerChange 𝒜 B hB i j • s :=
  rfl

theorem chartPush_apply (s : OuterSections A hA) :
    chartPush f h i j s = outerChange 𝒜 B hB i j • nodePush f h s :=
  have e : chartPush f h i j = scaledPush (outerChange 𝒜 B hB i j) f h := rfl
  (DFunLike.congr_fun e s).trans (scaledPush_apply _ f h s)

theorem outerScale_nodePush (s : OuterSections A hA) :
    outerScale i j (nodePush f h s) = chartPush f h i j s :=
  (outerScale_apply i j _).trans (chartPush_apply f h i j s).symm

/-- With one chart nothing is multiplied. -/
theorem chartPush_id {i : 𝒜.Chart} (hi : 𝒜.mem i (wholeDisc A))
    (h : topNode hA ≤ (topNode hA).lift (ChainPoint.Hom.id A).operation)
    (s : OuterSections A hA) : chartPush (ChainPoint.Hom.id A) h i i s = s := by
  have e : outerChange 𝒜 A hA i i = 1 := by
    rw [outerChange, 𝒜.change_self hi, Units.val_one, map_one]
  rw [chartPush_apply, e, one_smul, nodePush_id]

/-- The isometries compose. -/
theorem chartPush_chartPush (g : ChainPoint.Hom B C)
    (h' : topNode hB ≤ (topNode hC).lift g.operation)
    (h'' : topNode hA ≤ (topNode hC).lift (ChainPoint.Hom.comp f g).operation) {i j l : 𝒜.Chart}
    (hi : 𝒜.mem i (wholeDisc B)) (hj : 𝒜.mem j (wholeDisc B)) (hl : 𝒜.mem l (wholeDisc C))
    (s : OuterSections A hA) :
    chartPush g h' j l (chartPush f h i j s) = chartPush (ChainPoint.Hom.comp f g) h'' i l s := by
  have e : (functionsFunctor.map (imageHom g h')).hom (outerChange 𝒜 B hB i j) =
      outerChange 𝒜 C hC i j :=
    (functions_square (D₁ := punctureAll (wholeDisc B)) (toPunctureAll _) (imageHom g h')
      (wholeDiscHom g) (toPunctureAll (wholeDisc C)) ((Category.id_comp _).trans
        ((imageHom_map g h').trans (Category.comp_id _).symm)) _).trans
      (congrArg (functionsFunctor.map (toPunctureAll (wholeDisc C))).hom
        (𝒜.map_change (wholeDiscHom g) hi hj))
  have e' : outerChange 𝒜 C hC j l * outerChange 𝒜 C hC i j = outerChange 𝒜 C hC i l := by
    rw [outerChange, outerChange, ← map_mul, ← Units.val_mul, mul_comm,
      𝒜.change_mul (𝒜.mem_of_hom (wholeDiscHom g) hi) (𝒜.mem_of_hom (wholeDiscHom g) hj) hl]
    rfl
  rw [chartPush_apply, chartPush_apply, chartPush_apply, nodePush_smul, e,
    nodePush_nodePush f g h h' h'', smul_smul, e']

/-- The quotient of the generators on the sections of a bundle around the points. -/
theorem outerScale_nodeRestrict {L : Set (Label B.operation)} (hL : L = Set.univ)
    {m : ChainNode B.operation} (hm : m.around L ≤ topNode hB) (s : B.SectionsOn L m) :
    outerScale i j (nodeRestrict hm s) = nodeRestrict hm
      ((𝒜.change i j (B.discOn L) : functionsFunctor.obj (B.discOn L)) • s) := by
  subst hL
  exact (nodeRestrict_smul hm _ _).symm

/-- The isometry on the sections of a bundle around the points. -/
theorem chartPush_nodeRestrict {L : Set (Label B.operation)} (hL : L = Set.univ)
    {n : ChainNode A.operation} {m : ChainNode B.operation} (hn : n ≤ topNode hA)
    (hm : m.around L ≤ topNode hB) (h' : n ≤ (m.around L).lift f.operation)
    (s : NodeSections A n) :
    chartPush f h i j (nodeRestrict hn s) = nodeRestrict hm
      ((𝒜.change i j (B.discOn L) : functionsFunctor.obj (B.discOn L)) • nodePush f h' s) :=
  (chartPush_apply f h i j _).trans ((outerScale_apply i j _).symm.trans ((congrArg (outerScale i j)
    (nodePush_nodeRestrict f hn hm h' h s)).trans (outerScale_nodeRestrict i j hL hm _)))

variable [CharZero k] [IsAlgClosed k] {d : ℕ} (b : Module.Basis (Fin d) k (adjointComodule k H))
  {β : Matrix (Fin d) (Fin d) k}
  (hβ : (Matrix.of (FDComod.coeff (adjointComodule k H) b)).transpose * β.map (algebraMap k H) *
    Matrix.of (FDComod.coeff (adjointComodule k H) b) = β.map (algebraMap k H))

omit [IsAlgClosed k] in
/-- Multiplication by the quotient of the generators is self-adjoint. -/
theorem polar_outerScale (hsymm : β.IsSymm) {l : 𝒜.Chart} (s t : OuterSections B hB) :
    polar (outerForm 𝒜 B hB l b hβ) (outerScale i j s) t =
      polar (outerForm 𝒜 B hB l b hβ) s (outerScale i j t) := by
  have e : discForm (B.torsor (topNode hB)) b hβ (outerScale i j s) t =
      discForm (B.torsor (topNode hB)) b hβ s (outerScale i j t) :=
    (LinearMap.map_smul₂ _ _ _ _).trans (map_smul _ _ _).symm
  rw [polar_outerForm 𝒜 B hB l b hβ hsymm, polar_outerForm 𝒜 B hB l b hβ hsymm, e]

/-- **The quadratic forms of the charts correspond.** -/
theorem outerForm_chartPush (hone : (wholeDisc A).points.card = 1)
    (hone' : (wholeDisc B).points.card = 1) {i j : 𝒜.Chart} (hi : 𝒜.mem i (wholeDisc A))
    (hj : 𝒜.mem j (wholeDisc B)) (s : OuterSections A hA) :
    outerForm 𝒜 B hB j b hβ (chartPush f h i j s) =
      f.map.hom (outerForm 𝒜 A hA i b hβ s) := by
  refine (isUnit_two (wholeDisc B)).mul_left_cancel ?_
  have e : f.map.hom (2 * outerForm 𝒜 A hA i b hβ s) =
      2 * f.map.hom (outerForm 𝒜 A hA i b hβ s) := by rw [map_mul, map_ofNat]
  have e₁ := two_mul_residueForm (D := wholeDisc A) 𝒜 i (A.torsor (topNode hA)) b hβ s
  have e₂ := two_mul_residueForm (D := wholeDisc B) 𝒜 j (B.torsor (topNode hB)) b hβ
    (chartPush f h i j s)
  have e₃ := residue_change (D := wholeDisc A) (wholeDiscHom f) (imageHom f h) (imageHom_map f h) hi
    hj (wholeDisc_punctured A) hone (wholeDisc_punctured B) hone' (toPunctureAll _) rfl
    (discForm (A.torsor (topNode hA)) b hβ s s)
  refine e₂.trans (Eq.trans ?_ (e₃.trans ((congrArg f.map.hom e₁).symm.trans e)))
  refine congrArg (residue 𝒜 j (wholeDisc B)) ?_
  have e₄ := discForm_nodePush b hβ f h s s
  rw [chartPush_apply, map_smul, LinearMap.map_smul₂, e₄, smul_smul, ← pow_two]
  rfl

/-- The quadratic forms of two charts of one chain correspond. -/
theorem outerForm_outerScale (hone : (wholeDisc B).points.card = 1) {i j : 𝒜.Chart}
    (hi : 𝒜.mem i (wholeDisc B)) (hj : 𝒜.mem j (wholeDisc B)) (s : OuterSections B hB) :
    outerForm 𝒜 B hB j b hβ (outerScale i j s) = outerForm 𝒜 B hB i b hβ s := by
  have h : topNode hB ≤ (topNode hB).lift (ChainPoint.Hom.id B).operation :=
    (ChainNode.lift_id _).ge
  have e := outerForm_chartPush (ChainPoint.Hom.id B) h b hβ hone hone hi hj s
  have e' : chartPush (ChainPoint.Hom.id B) h i j s = outerScale i j s := by
    rw [chartPush_apply, nodePush_id, outerScale_apply]
  exact (congrArg _ e').symm.trans e

end SatakeTheory
