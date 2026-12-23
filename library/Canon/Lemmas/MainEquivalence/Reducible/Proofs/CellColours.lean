import Canon.Lemmas.MainEquivalence.ParabolicComodules.KernelClass
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ManyPoints
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExactValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TupleIntegrals

/-!
# Colours of representations of an attractor

Let `P` be the attractor of a one-parameter group `l` of an affine group `G`, with a cell function
of character `g`, and let `σ` be a family of `P`-local systems on a proper curve.  The colours of
representations of `P` whose weights under `l` have a bound on their sum are built from those of
restrictions of representations of `G`, twisted by powers of `g`, with the same bound.

## Main results

* `SatakeTheory.MainEquivalence.prop_values_of_isCellFunction`: products of values.
* `SatakeTheory.MainEquivalence.IsColour.prop_of_isCellFunction`: colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.Tori _root_.MainEquivalence HopfAlgebra

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {T BP : Prestack k} {ι : Type u} [Fintype ι]
  {H Λ : Type u} [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup Λ] {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
  {η : classifyingPoints k (ParabolicFunctions φ l) ⟶ BP.obj} (hη : IsClassifyingStack k _ η)
  {d : H} {g : GroupLike k (ParabolicFunctions φ l)} (hd : IsCellFunction φ l d g) {m : ℤ}
  (hm : parabolicCocharacter φ l g = AddMonoidAlgebra.single m 1) {w : ι → ℤ} {W : ℤ}
  (hw : ∑ i, w i ≤ W) {U : ι → FDComod.{u, u} k (ParabolicFunctions φ l)}
  (hU : ∀ i, HasWeightsLE (parabolicCocharacter φ l) (w i) (U i).toComod)
  {v : ι → SheafClasses BP} (hv : ∀ i, IsRepresentationClass η (degreeZero (U i)) (v i))

/-- A representation of the group, restricted to the attractor and twisted by a character. -/
abbrev twistedRep (V : FDComod.{u, u} k H) (g : GroupLike k (ParabolicFunctions φ l)) :
    FDComod.{u, u} k (ParabolicFunctions φ l) :=
  { toComod := twistedRestriction V.toComod g
    isFinite := inferInstanceAs (Module.Finite k (TensorProduct k V k)) }

include hη hd hm hw hU hv

/-- **Values of representations of an attractor** are built from those of twisted restrictions of
representations of the group, with the same bound on the sum of the weights. -/
theorem prop_values_of_isCellFunction (f : ι → (T ⟶ BP))
    (M : StableHomotopy (isStableCategory_qcoh T))
    (𝒬 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒬.IsLocalizing.{u}]
    (h𝒬 : ∀ (w : ι → ℤ) (V : ι → FDComod.{u, u} k H) (b : ι → ℕ) (v : ι → SheafClasses BP),
      ∑ i, w i ≤ W → (∀ i, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)
        (w i + b i * m) (V i).toComod) →
      (∀ i, IsRepresentationClass η (degreeZero (twistedRep (V i) (g ^ (-b i : ℤ)))) (v i)) →
        𝒬 ((tensorClass (∏ i, pullbackClass (f i) (v i))).obj M)) :
    𝒬 ((tensorClass (∏ i, pullbackClass (f i) (v i))).obj M) := by
  classical
  obtain ⟨Ψ, -, -, hΨ, hc, hV⟩ := _root_.MainEquivalence.exists_representationSheaves hη
  let c (N : Comod.{u, u, u} k (ParabolicFunctions φ l)) : SheafClasses BP :=
    sheafClass (Ψ.obj N).as.as
  have hcv {V : FDComod.{u, u} k (ParabolicFunctions φ l)} {x : SheafClasses BP}
      (h : IsRepresentationClass η (degreeZero V) x) : c V.toComod = x := by
    obtain ⟨x, rfl⟩ := exists_sheafClass_eq x
    exact sheafClass_eq_iff.2 (hV V.toComod x h)
  have key := IsCellFunction.prop_of_sum_le hm hd
    (Z := fun N => 𝒬 ((tensorClass (∏ i, pullbackClass (f i) (c (N i)))).obj M)) (fun N i => ?_)
    (fun w V b hw hV₀ hw' => ?_) hw (fun i => (U i).toComod) (fun i => ?_) hU
  · simpa only [hcv (hv _)] using key
  · obtain ⟨Θ, hΘ, hx⟩ := exists_tensorClass_update f M (fun j => c (N j)) i
    let F := StableHomotopy.map (isStableCategory_qcoh BP) (isStableCategory_qcoh T) Θ
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh BP)
      (hD := isStableCategory_qcoh T) hΘ
    have (J : Type u) : PreservesColimitsOfShape (Discrete J) F :=
      FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _) hΘ J
    have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh T)
      (isCocomplete_qcoh _)
    have h := isKernelClass_inverseImage (Ψ ⋙ F) (fun S hS => by
      obtain ⟨δ, hδ⟩ := hΨ S hS
      exact ⟨_, F.map_distinguished _ hδ⟩) 𝒬
    refine (congrArg IsKernelClass.{u} (funext fun N' => propext ?_)).mp h
    obtain ⟨e⟩ := hx (Ψ.obj N').as.as
    have e' : ∏ j, pullbackClass (f j) (Function.update (fun j => c (N j)) i (c N') j) =
        ∏ j, pullbackClass (f j) (c (Function.update N i N' j)) :=
      Finset.prod_congr rfl fun j _ => congrArg (pullbackClass (f j)) (by
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj])
    exact (𝒬.prop_iff_of_iso e.symm).trans
      (Iff.of_eq (congrArg (fun c => 𝒬 ((tensorClass c).obj M)) e'))
  · obtain ⟨r, hr, -⟩ := exists_isRepresentationClass hη
    let V' (i : ι) : FDComod.{u, u} k H := { toComod := V i, isFinite := hV₀ i }
    exact h𝒬 w V' b (fun i => c (twistedRep (V' i) (g ^ (-b i : ℤ))).toComod) hw hw' fun i =>
      hcv (hr _) ▸ hr _
  · exact (Module.rank_lt_aleph0 k (U i)).le

/-- **Colours of representations of an attractor** are built from those of twisted restrictions of
representations of the group, with the same bound on the sum of the weights. -/
theorem IsColour.prop_of_isCellFunction {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {σ : prod T (schemeDeRham X) ⟶ BP} {N : qcohHo.obj (op (tuplesDeRham X ι))}
    {E : StableHomotopy (isStableCategory_qcoh T)} (h : IsColour σ v N E)
    (𝒬 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒬.IsLocalizing.{u}]
    (h𝒬 : ∀ (w : ι → ℤ) (V : ι → FDComod.{u, u} k H) (b : ι → ℕ) (v : ι → SheafClasses BP) (E' : _),
      ∑ i, w i ≤ W → (∀ i, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)
        (w i + b i * m) (V i).toComod) →
      (∀ i, IsRepresentationClass η (degreeZero (twistedRep (V i) (g ^ (-b i : ℤ)))) (v i)) →
        IsColour σ v N E' → 𝒬 E') : 𝒬 E := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨Φ, hΦ, ⟨adj⟩⟩ := exists_integral X T ι
  have := isLocalizing_inverseImage_map hΦ 𝒬
  have h := prop_values_of_isCellFunction hη hd hm hw hU hv
    (fun i => prod.map (𝟙 T) (entryPoint X i) ≫ σ)
    ((sheafPullback (prod.snd T (tuplesDeRham X ι))).obj N)
    (𝒬.inverseImage (StableHomotopy.map _ _ Φ)) fun w V b v hw hV hv => by
      obtain ⟨E', hE'⟩ := exists_isColour σ v N
      obtain ⟨θ', hθ'⟩ := id hE'
      obtain ⟨e⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) hθ'
        (adj.isUniversalArrowTo_unit _)
      exact 𝒬.prop_of_iso e (h𝒬 w V b v E' hw hV hv hE')
  obtain ⟨e⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) hθ (adj.isUniversalArrowTo_unit _)
  exact 𝒬.prop_of_iso e.symm h

end SatakeTheory.MainEquivalence
