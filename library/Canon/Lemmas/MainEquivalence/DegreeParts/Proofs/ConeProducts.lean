import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SplitPowers
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConeFunctions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SplitFunctions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SplitNearPoints
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.FiniteOrder

/-!
# Products of functions of weight one on a cone

On the cone of highest weight vectors, the product of the functions of weight one maps to the
functions of a degree near tuples of points, and the map splits where points coincide.

## Main result

* `MainEquivalence.exists_hom_nearPoint_cone`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite SSet DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence SatakeTheory.Parabolic AlgebraicGeometry
  ClassicalLanglands HopfAlgebra
open LanglandsTheory.RanTuples (Labels)
open scoped TensorProduct Simplicial

namespace MainEquivalence

/-- Maps between isomorphic objects which a functor splits. -/
theorem isSplitEpi_map_iso_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b c d : C}
    (i : a ≅ b) {ν : b ⟶ c} (j : c ≅ d) (hν : IsSplitEpi (F.map ν)) :
    IsSplitEpi (F.map (i.hom ≫ ν ≫ j.hom)) := by
  rw [F.map_comp, F.map_comp]
  infer_instance

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {BG BL Z : Prestack k}
  {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {η : classifyingPoints k H ⟶ BG.obj} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {g : GroupLike k (ParabolicFunctions T.torus l)}
  {c : (SheafClasses BL)ˣ} {ζ' : (ClassicalPrestack.quotient (affineAction
    (invariantCoaction (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ prod BG BL} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The product of the functions of weight one on the cone** maps to the functions of a degree,
and the map splits where points coincide. -/
theorem exists_hom_nearPoint_cone (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    (hηL : IsClassifyingStack k _ ηL) (hl : T.IsDominant l)
    (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    (hc : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c : SheafClasses BL))
    {V : ℕ → FDComod.{u, u} k H} [∀ n, Simple (V n)] {v : ∀ n, V n} (hv₀ : ∀ n, v n ≠ 0)
    (hv : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor
      (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {𝒱 𝒱' : ℕ → sheafColours BG} [∀ n, ExactPairing (𝒱 n) (𝒱' n)]
    (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
    {b : qcohHo.obj (op (ranSpread X (prod BG BL)))}
    {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X Z)}
    (D : FunctionDegrees c β) (π : point k ⟶ BL) {m : ℕ}
    {N N' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hN : Prestack.sheafClass N = spreadClass X fun _ => toSkeleton (𝒱' 1))
    (hN' : Prestack.sheafClass N' = toSkeleton (D.nearPoint π m).obj) :
    ∃ ν : hoObj N ⟶ hoObj N', ∀ {r : ℕ} {q : Fin (m + 1) → Fin (r + 1)}, Function.Surjective q →
      IsSplitEpi ((sheafPullback (distinctSpreadInclusion X BG _ ≫
        spreadDiagonal X BG fun i : Labels.{u} m => (⟨q i.down⟩ : Labels.{u} r))).map ν) := by
  choose A w hw hA using fun n =>
    exists_isDegreePart_of_semiInvariant hηL hc hH hη hl hf (hv₀ n) (hv n) (𝒱' := 𝒱' n) (h𝒱 n)
  obtain ⟨hΓ, hΓ'⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have := hH.1
  have := hΓ.1
  have hη₂ := isClassifyingStack_productClassifyingMap hη hηL
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have hd : ∀ n, toSkeleton (𝒱' n) ∈ dualisableClasses BG := fun n =>
    ⟨_, _, ⟨BraidedCategory.exactPairing_swap (𝒱 n) (𝒱' n)⟩, rfl⟩
  obtain ⟨E, μ, hE, hμ⟩ := D.exists_hom_isSplitEpi hη₂ hΓ (isPerfectArtinStack_localSystems hΓ hη₂)
    hη hH (isPerfectArtinStack_localSystems hH hη) hf.isUniversalMapTo.2.1 hηL.2.1
    (isPerfectArtinStack_of_isClassifyingStack hηL) hf.leftFibrations_points
    (hf.isAffineMorphism hη₂) (hasWeights_of_isRepresentationClass hηL hc) m
    (fun n => hA n ▸ mul_mem (pullbackClass_mem_dualisableClasses _ (hd n))
      (pullbackClass_mem_dualisableClasses _ (unit_mem_dualisableClasses _))) hw
    fun n => splitsOnto_cone hηL hc hH hη hl hf (𝒱' := 𝒱' 1) (𝒰' := 𝒱' n) (h𝒱 1) (h𝒱 n)
      (by simpa using hw 1) (by simpa using hA 1) (hw n) (hA n)
  obtain ⟨N₁, N₁', ν, h₁, h₂, h₃⟩ := D.exists_hom_nearPoint π hE hμ
  have h₀ : pullbackClass (prod.lift (𝟙 BG) (toPoint BG ≫ π)) (toSkeleton ((toSheafColours _).obj
      (A 1))) = toSkeleton (𝒱' 1) := by
    rw [hA 1, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, prod.lift_fst,
      prod.lift_snd, pow_one, ← pullbackClass_pullbackClass, pullbackClass_character hηL hc π,
      map_one, mul_one, pullbackClass_id]
  obtain ⟨i⟩ := sheafClass_eq_iff.1 (hN.trans ((h₁.trans (by simp only [h₀])).symm))
  obtain ⟨i'⟩ := sheafClass_eq_iff.1 (h₂.trans hN'.symm)
  exact ⟨i.hom ≫ ν ≫ i'.hom, fun hq => isSplitEpi_map_iso_comp _ i i' (h₃ hq)⟩

end MainEquivalence

end
