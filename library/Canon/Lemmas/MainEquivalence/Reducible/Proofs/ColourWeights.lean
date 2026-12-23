import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.ColourTwists
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AddedLabel
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.BoundedColours

/-!
# Weights of colours on the local systems of a parabolic subgroup

Let `P` be a parabolic subgroup of an affine group `G` with Levi subgroup `M`, and `F` the stack of
the local systems of `P` with a reduction to `M` at a point `x`.  A sheaf on `F` has weights at most
`b` if it is built from the inverse images of colours of `M` of weights at most `b`.  So has the
inverse image of a colour of `G` whose representations have such weights.

## Main definitions and results

* `MainEquivalence.ParabolicStack.weightsLE D x ζ b`: weights at most `b`.
* `SatakeTheory.MainEquivalence.IsColour.weightsLE`: colours of `G`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.Tori _root_.MainEquivalence
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Products with a class of sheaves pull localizing subcategories back to such. -/
theorem isLocalizing_inverseImage_tensorClass {Y : Prestack k}
    (𝒬 : ObjectProperty (StableHomotopy (isStableCategory_qcoh Y))) [𝒬.IsLocalizing.{u}]
    (c : SheafClasses Y) : (𝒬.inverseImage (C := StableHomotopy (isStableCategory_qcoh Y))
      (tensorClass c)).IsLocalizing.{u} := by
  obtain ⟨U, hU, hc⟩ := exists_tensorClass_eq_map c
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh Y) hU
  have (J : Type u) : PreservesColimitsOfShape (Discrete J)
      (StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_qcoh Y) U) :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _) hU J
  rw [hc]
  exact 𝒬.isLocalizing_inverseImage _

variable {X : Over (Spec (CommRingCat.of k))} {BG BM : Prestack k} {H Λ A B : Type u} [CommRing H]
  [HopfAlgebra k H] [AddCommGroup Λ] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}

/-- Sheaves on the local systems of a parabolic subgroup, reduced to the Levi subgroup at a point,
**with weights at most `b`**. -/
def _root_.MainEquivalence.ParabolicStack.weightsLE (D : ParabolicStack π ι ρ η ηM)
    (x : point k ⟶ schemeDeRham X) (ζ : B →ₐc[k] AddMonoidAlgebra k ℤ) (b : ℤ) :
    ObjectProperty (StableHomotopy (isStableCategory_qcoh (reducedSystems x D.ofLevi))) :=
  ObjectProperty.localizingClosure.{u} fun Z => ∃ d ≤ b, ∃ E, IsWeightColour X ηM ζ d E ∧
    Z = (inverseImage (D.toLeviSystems X x)).obj E

variable [Algebra.FiniteType k A] (hD : IsLeviDatum φ l π ι ρ ζ) (hηM : IsClassifyingStack k B ηM)
  (D : ParabolicStack π ι ρ η ηM)

include hD hηM

/-- **The inverse image of a colour of the group**, times a value at the point, has weights bounded
by those of its representations. -/
theorem IsColour.weightsLE [IsProper X.hom] {m : ℕ} {V : Labels.{u} m → FDComod.{u, u} k H}
    {w : Labels.{u} m → ℤ} {v : Labels.{u} m → SheafClasses BG}
    (hv : ∀ i, IsRepresentationClass η (degreeZero (V i)) (v i))
    (hw : ∀ i, HasWeightsLE (ζ.comp (ι.comp π)) (w i) (V i).toComod)
    {N : qcohHo.obj (op (tuplesDeRham X (Labels.{u} m)))}
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hE : IsColour (universalMap X BG) v N E) (x : point k ⟶ schemeDeRham X) {b : ℤ}
    {U : FDComod.{u, u} k B} [Simple U] (hU : HasWeight ζ b U) {c : SheafClasses BM}
    (hc : IsRepresentationClass ηM (degreeZero U) c) :
    D.weightsLE x ζ (∑ i, w i + b) ((tensorClass (pullbackClass (D.toLeviSystems X x ≫
      evaluationAt x BM) c)).obj ((inverseImage (D.toWholeSystems X x)).obj E)) := by
  let r : reducedSystems x D.ofLevi ⟶ localSystems X D.stack := fibreProduct.fst _ _
  let t := D.toLeviSystems X x
  intro 𝒬 h𝒬 hS
  let 𝒬' := 𝒬.inverseImage (C := StableHomotopy (isStableCategory_qcoh (reducedSystems x D.ofLevi)))
    (tensorClass (pullbackClass (t ≫ evaluationAt x BM) c))
  have : 𝒬'.IsLocalizing.{u} := isLocalizing_inverseImage_tensorClass 𝒬 _
  have hE' := hE.pullback (D.toWholeSystems X x)
  rw [show D.toWholeSystems X x = r ≫ localSystemsMap X D.toWhole from rfl,
    prodMap_comp_universalMap] at hE'
  refine hE'.prop_of_levi hD hηM D hv hw 𝒬' fun U' d v' E' hU' h' => ?_
  obtain ⟨E₁, hE₁⟩ := exists_isColour (universalMap X BM) v' N
  have h₁ := hE₁.pullback t
  rw [show t = r ≫ localSystemsMap X D.toLevi from rfl, prodMap_comp_universalMap] at h₁
  obtain ⟨e⟩ := h'.nonempty_iso h₁
  obtain ⟨i⟩ := nonempty_tensorClass_comp_sheafPullback_iso t (pullbackClass (evaluationAt x BM) c)
  rw [pullbackClass_pullbackClass] at i
  refine 𝒬.prop_of_iso ((tensorClass _).mapIso e ≪≫ (i.app E₁).symm).symm
    (hS _ ⟨∑ i, d i + b, by gcongr with i; exact (hU' i).2.2.2, _, ?_, rfl⟩)
  exact IsWeightColour.tensor_value ⟨m, U', d, v', N, fun i => ⟨(hU' i).1, (hU' i).2.1,
    (hU' i).2.2.1⟩, rfl, hE₁⟩ hU hc x

end SatakeTheory.MainEquivalence
