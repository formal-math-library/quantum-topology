import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Functions
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitTelescope
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationSections
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RetractionQuotient
import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.LeviDatum.StandardForm
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellUnion
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.ExteriorCharacters
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback

/-!
# Functions on the orbit of a highest weight vector

Let `P` be a parabolic subgroup of a reductive group `G`, with the Levi subgroup `M`.  The cone of a
highest weight vector is a quotient stack over the classifying stack of `G × 𝔾ₘ`, and its part where
the vector does not vanish is the classifying stack of `P`.  The functions of `M`, pushed forward to
the cone, are the telescope of the representations of the multiples of the highest weight.

## Main results

* `MainEquivalence.exists_functions_orbit`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Pretriangulated Triangulated.CompactThick Opposite
  Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  SatakeTheory.DerivedFoundations Functor.LaxMonoidal Functor.OplaxMonoidal HopfAlgebra
  PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours hasCoproductsColours

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {BM : Prestack k} {B Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {d : H} {g : GroupLike k (ParabolicFunctions T.torus l)}
  [CommRing B] [HopfAlgebra k B] {BL : Prestack k}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj} {ι : ParabolicFunctions T.torus l →ₐc[k] B}
  {ρ : B →ₐc[k] ParabolicFunctions T.torus l} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **S.3.C3** The functions of `M` on the cone are the telescope of the multiples of the highest
weight. -/
theorem exists_functions_orbit (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    (hηL : IsClassifyingStack k _ ηL) (hηM : IsClassifyingStack k B ηM) (hl : T.IsDominant l)
    (hD : IsLeviDatum T.torus l
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ ζ)
    (D : ParabolicStack
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ η ηM)
    (hd : IsCellFunction T.torus l d g) {j : D.stack ⟶ prod BG BL}
    (hj : IsInducedClassifyingMap (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g) D.toStack (productClassifyingMap η ηL) j)
    {f : Z ⟶ prod BG BL} {V : ℕ → FDComod.{u, u} k H} [∀ n, Simple (V n)] {v : ∀ n, V n}
    (hv : ∀ n, v n ≠ 0)
    (hvg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor
      (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {O : ℕ → ColoursQCoh hm (prod BG BL)} (hO : ∀ n, IsRepresentationClass
      (productClassifyingMap η ηL) (degreeZero (FDComod.externalTensor (V n)
        (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
          (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton (O n)))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj (O 1)} {p : ∀ n, O 1 ⊗ O n ⟶ O (n + 1)}
    (hp : ∀ n, p n ≠ 0)
    -- the part where `κ` splits
    {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hSκ : ∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ))
    {t : D.stack ⟶ subprestack Z hS} (ht : InfinityCat.IsEquivalence (Hom.points t))
    (htj : t ≫ subprestackMap Z hS ≫ f = j) {E : ColoursQCoh hm Z} {a : _ ⟶ E} {b : E ⟶ _}
    (hE : Triangle.mk (telescopeMap.{u} (fun n => (pullbackColourMap hm f).obj (O n)) fun n =>
      (λ_ _).inv ≫ κ ▷ _ ≫ μ (pullbackColourMap hm f) _ _ ≫ (pullbackColourMap hm f).map (p n))
        a b ∈ distTriang (ColoursQCoh hm Z)) :
    ∃ α : (pullbackColourMap hm (D.ofLevi ≫ t ≫ subprestackMap Z hS)).obj E ⟶ 𝟙_ _, ∀ N,
      Function.Bijective fun φ : N ⟶ E =>
        (pullbackColourMap hm (D.ofLevi ≫ t ≫ subprestackMap Z hS)).map φ ≫ α := by
  obtain ⟨hΓ, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have hηΓ := isClassifyingStack_productClassifyingMap hη hηL
  obtain ⟨q, w, hq, hw, hQ, hw'⟩ := hd.exists_union hH T hl hv hvg
  obtain ⟨-, e, -, he, -⟩ := hD.exists_bialgEquiv
  let σ : B →ₐc[k] H ⧸ fixedIdeal (innerAction T.torus) l := e.symm
  have hσ : σ.comp ι = inclusionHom (attractorIdeal_le_fixedIdeal _ l) := BialgHom.ext fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact e.symm_apply_eq.2 (he a).symm
  have : IsIso (classifyingPointsMap σ) := ⟨classifyingPointsMap (e : _ →ₐc[k] B), by
    rw [← classifyingPointsMap_comp, ← classifyingPointsMap_id]
    exact congrArg _ (BialgHom.ext e.symm_apply_apply), by
    rw [← classifyingPointsMap_comp, ← classifyingPointsMap_id]
    exact congrArg _ (BialgHom.ext e.apply_symm_apply)⟩
  have hM : IsClassifyingStack k _ (classifyingPointsMap σ ≫ ηM) := ⟨hηM.1, hηM.2.1,
    fun W hW hP => (isLocalAlong_of_isIso hW _).comp (hηM.2.2 W hW hP)⟩
  have hi : IsInducedClassifyingMap (inclusionHom (attractorIdeal_le_fixedIdeal _ l))
      (classifyingPointsMap σ ≫ ηM) D.toStack D.ofLevi := by
    rw [← hσ, ← Category.id_comp D.ofLevi]
    have := SSet.leftFibrations.innerFibration BM.property
    exact Tori.isInducedClassifyingMap_comp
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _) D.isInduced_ofLevi
  obtain ⟨Z', ζ', i', e', hi', he', h⟩ := exists_isAffineQuotient_of_retraction
    D.isClassifyingStack hM (ρ := leviHom (innerAction T.torus) l)
      (BialgHom.ext (inclusionHom_leviHom _ l)) hi
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  have := simple_characterComodule (k := k) (g := AddMonoidAlgebra.single ((1 : ℕ) : ℤ) (1 : k))
    (AddMonoidAlgebra.isGroupLikeElem_single_one _)
  have := FDComod.simple_externalTensor (V 1) (characterComodule
    (AddMonoidAlgebra.single ((1 : ℕ) : ℤ) (1 : k))
      (AddMonoidAlgebra.isGroupLikeElem_single_one _))
  refine exists_couniversal_of_orbit hΓ hηΓ D.isClassifyingStack (hO 1) hO hp hS hSκ hE ht
    (fun n => ?_) hq hw hQ hw'
    (hi'.exists_functions D.isClassifyingStack) he' h
  rw [htj]
  obtain ⟨i⟩ := nonempty_restrict_externalTensor_iso (V n)
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) g
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (n : ℤ))
  rw [zpow_natCast] at i
  exact isRepresentationClass_pullbackClass D.isClassifyingStack hj i (hO n)

end MainEquivalence
