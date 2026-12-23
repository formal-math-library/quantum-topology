import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ProductLayout
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.SplitTransform
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleLabels
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.UntwistProduct
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ClassTransform
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusTransform

/-!
# Transforms to half-twisted crystals with a tuple of points

Let a class of sheaves on `W × B_dR` give a transform from sheaves on `W` to crystals on `B`, and
let a line on `B` be trivialised.  With a tuple of points of a curve as a parameter the transform
goes from sheaves on `W × (X^ι)_dR` to half-twisted crystals on `B × X^ι`.

## Main definitions

* `SatakeTheory.Tori.IsTupleTransform`: the transform of a class with a tuple of points.

## Main results

* `SatakeTheory.Tori.exists_isTupleTransform`: transforms exist.
* `SatakeTheory.Tori.IsTupleTransform.isEquivalence`: they are equivalences if the one without tuples
  is.
* `SatakeTheory.Tori.IsTupleTransform.relabel`: changes of labels.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack InfinityCat
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory LanglandsStatement

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {B : ClassicalPrestack k} (ι : Type u)
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {L : StackLine B}
  (e : StackLine.Iso (StackLine.trivial B) L) (c : SheafClasses (prod W B.deRham))

/-- **The transform of a class with a tuple of points**, with values in half-twisted crystals. -/
def IsTupleTransform (D : (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1})) : Prop :=
  IsTransform hq (prod.map (𝟙 W) (tuplePart B ι))
    (pullbackClass (prod.map (𝟙 W) (bundlePart X B ι)) c)
    (D ≫ (halfTwistedProd L (pointsStack X ι)).ι ≫
      ClassicalPrestack.dmodPullback (prodSection (pointsStack X ι) e))

variable {hq} in
/-- **Transforms exist.** -/
theorem exists_isTupleTransform (hW : IsPerfectArtinStack W) :
    ∃ D, IsTupleTransform (X := X) ι hq e c D := by
  obtain ⟨Φ, hΦ⟩ := exists_isTransform (hq := hq) hW (prod.map (𝟙 W) (tuplePart B ι))
    (pullbackClass (prod.map (𝟙 W) (bundlePart X B ι)) c)
  obtain ⟨-, -, G, -, h⟩ := isEquivalence_halfTwistedProd_prodSection (pointsStack X ι) e
  have := h.comp_left Φ
  rw [Category.comp_id, ← Category.assoc] at this
  exact ⟨Φ ≫ G, hΦ.of_areNaturallyEquivalent this⟩

variable {ι hq e c} {D : (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}) ⟶
  (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1})}

/-- **The class determines the transform.** -/
theorem IsTupleTransform.areNaturallyEquivalent (h : IsTupleTransform ι hq e c D)
    {D' : (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1})}
    (h' : IsTupleTransform ι hq e c D') : AreNaturallyEquivalent D D' := by
  obtain ⟨hQ, -, G, hG, -⟩ := isEquivalence_halfTwistedProd_prodSection (pointsStack X ι) e
  have h₁ := (IsTransform.areNaturallyEquivalent h h').comp_right G
  have h₂ := hG.comp_left D
  have h₃ := hG.comp_left D'
  rw [Category.comp_id] at h₂ h₃
  simp only [Category.assoc] at h₁ h₂ h₃
  exact h₂.trans (h₁.trans h₃.symm)

/-- **The transform with a tuple is an equivalence** if it is one without. -/
theorem IsTupleTransform.isEquivalence (hW : IsPerfectArtinStack W) (w : point k ⟶ W)
    {K : (QCoh (prod W B.deRham) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle _ K)
    (hT : IsTransformKernel hq K) (h : IsTupleTransform ι hq e (sheafClass K) D) :
    IsEquivalence D := by
  let T := tuplesDeRham X ι
  let u := prod.lift (bundlePart X B ι) (tuplePart B ι)
  have : IsIso u := isIso_lift_bundlePart X B ι
  obtain ⟨S, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW (prod B.deRham T)
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod W (prod B.deRham T)))
  obtain ⟨K₁, hK₁⟩ := exists_sheafClass_eq
    (pullbackClass (prod.map (𝟙 W) (prod.fst B.deRham T)) (sheafClass K))
  have h₁ := isEquivalence_relativeKernel_swap (hq := hq) hW T
    (fun adj' T' hT' K' hK' => isEquivalence_relativeKernel_of_forall hq hW w hK @hT T adj' hT' K'
      hK') adj hT₁ K₁ hK₁
  have h₀ : IsTransform hq (prod.map (𝟙 W) (prod.snd B.deRham T))
      (pullbackClass (prod.map (𝟙 W) (prod.fst B.deRham T)) (sheafClass K)) _ :=
    ⟨S, adj, T₁, hT₁, K₁, hK₁, areNaturallyEquivalent_refl _⟩
  have h₂ := h₀.restrict hW u
  rw [pullbackClass_pullbackClass, prod.map_id_comp, prod.map_id_comp, prod.lift_fst,
    prod.lift_snd] at h₂
  exact (isEquivalence_halfTwistedProd_prodSection (pointsStack X ι) e).of_comp_right
    ((h₁.comp (isEquivalence_underlyingPullback_of_isIso hq u)).of_areNaturallyEquivalent
      (h₂.areNaturallyEquivalent h))

section Labels

section Stacks

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (B : ClassicalPrestack k)
  {ι κ : Type u} (φ : ι → κ)

/-- The section of the gerbe commutes with changes of labels. -/
theorem prodSection_comp_relabel {H : Type u} [CommRing H] [HopfAlgebra k H]
    {L : StackLine (bunStack X (hopfGroup k H))}
    (e : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L) :
    (prodSection (pointsStack X κ) e).comp (ModuleFibre.relabel L φ) =
      (bundleRelabel _ φ).comp (prodSection (pointsStack X ι) e) :=
  rfl

variable {B} [CharZero k] [Quasicategory (DGAlgebra k)] {W : Prestack k}
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {L : StackLine B}
  {e : StackLine.Iso (StackLine.trivial B) L} {c : SheafClasses (prod W B.deRham)}

/-- Changes of labels, after untwisting. -/
theorem IsTupleTransform.comp_bundleRelabel (hW : IsPerfectArtinStack W)
    {D : (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1})} (h : IsTupleTransform ι hq e c D)
    {D' : (QCoh (prod W (tuplesDeRham X κ)) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X κ) : SSet.{u + 1})} (h' : IsTupleTransform κ hq e c D') :
    AreNaturallyEquivalent
      ((D ≫ (halfTwistedProd L _).ι ≫ ClassicalPrestack.dmodPullback (prodSection _ e)) ≫
        ClassicalPrestack.dmodPullback (bundleRelabel B φ))
      (underlyingPullback (prod.map (𝟙 W) (tuplesDiagonal X φ)) ≫ D' ≫
        (halfTwistedProd L _).ι ≫ ClassicalPrestack.dmodPullback (prodSection _ e)) := by
  have h₁ := IsTransform.restrict hW h (ClassicalPrestack.deRhamMap (bundleRelabel (X := X) B φ))
  have h₂ := IsTransform.comp_pullback h' (prod.map (𝟙 W) (tuplesDiagonal X φ))
  rw [prod.map_id_comp, bundleRelabel_tuplePart, pullbackClass_pullbackClass, prod.map_id_comp,
    bundleRelabel_bundlePart] at h₁
  rw [prod.map_id_comp] at h₂
  exact h₁.areNaturallyEquivalent h₂

end Stacks

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {L : StackLine (bunStack X (hopfGroup k H))}
  {e : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L}
  {c : SheafClasses (prod W (bunStack X (hopfGroup k H)).deRham)} {n m : ℕ} (φ : Fin n → Fin m)

omit [Quasicategory (DGAlgebra k)] in
/-- Changes of labels of half-twisted crystals, after untwisting. -/
theorem labelPullback_prodSection (φ : Fin n → Fin m) : ModuleFibre.labelPullback L φ ≫
    (halfTwistedProd L _).ι ≫ ClassicalPrestack.dmodPullback (prodSection _ e) =
      (halfTwistedProd L _).ι ≫ ClassicalPrestack.dmodPullback (prodSection _ e) ≫
        ClassicalPrestack.dmodPullback
          (bundleRelabel _ fun i : ULift.{u} (Fin n) => ULift.up (φ i.down)) := by
  rw [← Category.assoc, ModuleFibre.labelPullback_ι, Category.assoc, ← dmodPullback_comp_eq,
    prodSection_comp_relabel, dmodPullback_comp_eq]

/-- **Changes of labels**: the transform commutes with pullback along maps of tuples. -/
theorem IsTupleTransform.relabel (hW : IsPerfectArtinStack W)
    {D : (QCoh (prod W (tuplesDeRham X (ULift.{u} (Fin n)))) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1})}
    (h : IsTupleTransform (ULift.{u} (Fin n)) hq e c D)
    {D' : (QCoh (prod W (tuplesDeRham X (ULift.{u} (Fin m)))) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X (ULift.{u} (Fin m))) : SSet.{u + 1})}
    (h' : IsTupleTransform (ULift.{u} (Fin m)) hq e c D') :
    AreNaturallyEquivalent (D ≫ ModuleFibre.labelPullback L φ)
      (underlyingPullback (prod.map (𝟙 W)
        (tuplesDiagonal X fun i : ULift.{u} (Fin n) => ULift.up (φ i.down))) ≫ D') := by
  let ψ : ULift.{u} (Fin n) → ULift.{u} (Fin m) := fun i => ULift.up (φ i.down)
  obtain ⟨hQ, -, G, hG, -⟩ :=
    isEquivalence_halfTwistedProd_prodSection (pointsStack X (ULift.{u} (Fin m))) e
  have h₁ := (h.comp_bundleRelabel ψ hW h').comp_right G
  have h₂ := hG.comp_left (D ≫ ModuleFibre.labelPullback L φ)
  have h₃ := hG.comp_left (underlyingPullback (prod.map (𝟙 W) (tuplesDiagonal X ψ)) ≫ D')
  have h₄ := labelPullback_prodSection (e := e) φ
  rw [Category.comp_id] at h₂ h₃
  simp only [Category.assoc] at h₁ h₂ h₃
  rw [reassoc_of% h₄] at h₂
  exact h₂.trans (h₁.trans h₃.symm)

end Labels

end SatakeTheory.Tori

end
