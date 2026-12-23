import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameTelescopes
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StructureSheafImages
import Canon.Lemmas.MainEquivalence.Doubled.ImageEquivalences
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.DiagonalLifts
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.WordImages
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.Lemmas.MainEquivalence.Reducible.LiftedProducts

/-!
# Values of a Levi subgroup with two equal blocks, from words

Let `M` be a Levi subgroup with two equal blocks of a larger group.  The sheaves on the local
systems of a block have two inverse images on those of `M`, and both map to the direct image along
the diagonal.  If two functors on the sheaves on the local systems of `M` agree on words, then they
see the same equalities between values of the two inverse images in the direct image, at all
products of labels.

## Main results

* `SatakeTheory.MainEquivalence.exists_transfer_of_agreeOnWords`: functors that agree on words.
-/

noncomputable section

universe t u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits Pretriangulated
  DerivedGeometry.Prestack HopfAlgebra SatakeTheory.Parabolic SatakeTheory.CoarseFunctor
  MonoidalCategory _root_.MainEquivalence
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

attribute [local instance low] Module.dual_free Module.dual_finite

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}

variable [Algebra.FiniteType k Hd]
  {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)]
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  (hG₂ : HopfAlgebra.IsReductive k H₂) {P₂ : HopfAlgebra.Pinning k H₂ Λ₂}
  (hGd₂ : HopfAlgebra.IsReductive k Hd₂) {Pd₂ : HopfAlgebra.Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  (hdual₂ : P₂.IsDual Pd₂) {l : Λ₂ →+ ℤ} (hl : P₂.IsDominant l) {m : Module.Dual ℤ Λ₂ →+ ℤ}
  (hm : Pd₂.IsDominant m)
  (hdual' : (leviPinning hG₂ P₂ hl).IsDual (leviPinning hGd₂ Pd₂ hm))
  {M : DoubledGroup Z P Pd (leviPinning hG₂ P₂ hl) (leviPinning hGd₂ Pd₂ hm)}
  {n : ℕ} {β : Fin n → Module.Dual ℤ Λ} {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂}
  (hM : M.IsBlockLevi Pd₂ m β β')


-- the parabolic subgroup
variable {m' : Module.Dual ℤ Λ₂ →+ ℤ} (hm' : Pd₂.IsDominant m') {A : Type u} [CommRing A]
  [HopfAlgebra k A] {π : Hd₂ →ₐc[k] A} {ι : A →ₐc[k] Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m}
  {ρ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k] A}
  {ζ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum Pd₂.torus m' π ι ρ ζ)
  (hι : ι.comp π = Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd₂.torus) m))
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k m').comp Pd₂.torus) (ι.comp π))

include hGd hM hm' hD hι

/-- **Values transfer** between functors on the local systems of a Levi subgroup with two equal
blocks, if the functors agree on words. -/
theorem exists_transfer_of_agreeOnWords {BM B₂ : Prestack k}
    {ηM : classifyingPoints k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m) ⟶ BM.obj}
    {η₂ : classifyingPoints k Hd₂ ⟶ B₂.obj} (hηM : IsClassifyingStack k _ ηM)
    (S : BlockStacks M ηM η₂) (x : point k ⟶ schemeDeRham X) {G : _} (hG : IsRealisation ηM G)
    {G₀ : _} (hG₀ : IsRealisation S.η G₀) {R : _}
    (a : hoPull (localSystemsMap X S.diagonal) ⊣ R) :
    ∃ (i₁ : hoPull (localSystemsMap X S.fst) ⋙ hoPull (localSystemsMap X S.diagonal) ≅ 𝟭 _)
      (i₂ : hoPull (localSystemsMap X S.snd) ⋙ hoPull (localSystemsMap X S.diagonal) ≅ 𝟭 _),
      ∀ N, IsLabelProduct x hG₀.sheaves ((_root_.MainEquivalence.toColours _).obj N) →
        ∀ {F F' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤ AddCommGrpCat.{t}}
          [F.IsHomological] [F'.IsHomological]
          [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
          [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F'],
          AgreeOnWords x hG.sheaves D₀.functor (ofSheafColours _ ⋙ F) (ofSheafColours _ ⋙ F') →
          ∀ y : F'.obj ((hoPull (localSystemsMap X S.fst)).obj N),
            ∃ b : F.obj ((hoPull (localSystemsMap X S.fst)).obj N),
              ∀ b' : F.obj ((hoPull (localSystemsMap X S.snd)).obj N),
                F.map (toImage a i₁ (𝟙 N)) b = F.map (toImage a i₂ (𝟙 N)) b' →
                  ∃ y' : F'.obj ((hoPull (localSystemsMap X S.snd)).obj N),
                    F'.map (toImage a i₁ (𝟙 N)) y = F'.map (toImage a i₂ (𝟙 N)) y' := by
  have := quasicategory_dgAlgebra k
  have hL := isReductive_levi hGd₂ Pd₂.toBorelTorus m
  have : Algebra.Smooth k Hd := hGd.1
  have : Algebra.Smooth k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m) := hL.1
  have hY := isPerfectArtinStack_localSystems (X := X) hL hηM
  have hY₀ := isPerfectArtinStack_localSystems (X := X) hGd S.isClassifyingStack
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BM)) hY.2.1.2.1
  -- the labels of the functions on the diagonal
  obtain ⟨O, b, hb⟩ := exists_isDirectImage_of_isPerfectArtinStack
    (f := localSystemsMap X S.diagonal) hY₀ hY (𝟙_ _)
  obtain ⟨χ, hχ, J, T, L, φ, γ, hT, hi⟩ :=
    exists_diagonalLifts hGd hM hm' hD hι D₀ hηM S x hG hG₀ hb
  -- the two retractions
  have hq {q : BM ⟶ S.BG} (h : S.diagonal ≫ q = 𝟙 _) :
      localSystemsMap X S.diagonal ≫ localSystemsMap X q = 𝟙 _ :=
    (localSystemsMap_comp X _ _).symm.trans ((congrArg _ h).trans (localSystemsMap_id X))
  obtain ⟨i₁, _, hi₁⟩ := exists_colourPullback_id (hq S.diagonal_fst)
  obtain ⟨i₂, _, hi₂⟩ := exists_colourPullback_id (hq S.diagonal_snd)
  obtain ⟨h₀, h₁⟩ := hi (fun N => ⟨_, hi₁ N⟩) (fun N => ⟨_, hi₂ N⟩)
  obtain ⟨s⟩ := nonempty_ofSheafColours_comp_inverseImage (f := localSystemsMap X S.diagonal)
  obtain ⟨s₁⟩ := nonempty_ofSheafColours_comp_inverseImage (f := localSystemsMap X S.fst)
  obtain ⟨s₂⟩ := nonempty_ofSheafColours_comp_inverseImage (f := localSystemsMap X S.snd)
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let a₀ := colourAdjunction (hm := hm) a
  have := quasicategory_qcoh (localSystems X S.BG)
  have := InfinityCat.Operators.isEquivalence_underlyingToColours
    (LanglandsSpectral.sheafTensor (localSystems X S.BG))
  have : (toSheafColours (localSystems X S.BG)).IsEquivalence := this
  have : (ofSheafColours (localSystems X BM)).IsEquivalence :=
    (isEquivalence_and_additive_ofSheafColours hm _).1
  have : (ofSheafColours (localSystems X S.BG)).IsEquivalence :=
    (isEquivalence_and_additive_ofSheafColours hm _).1
  obtain ⟨j₁, j₂, hj⟩ := exists_toImage_comp_iso s a₀ a s₁ s₂ i₁ i₂
  refine ⟨j₁, j₂, fun N ⟨w, ⟨e⟩⟩ F F' _ _ _ _ h y => ?_⟩
  obtain ⟨t, n, k₁, k₂⟩ := exists_hasLift_labelProduct
    (C₀ := labelIntegrals hG₀.sheaves (𝟭 _)) h₀ h₁ w
  obtain ⟨b₁, b₂, r, w₁, w₂⟩ := hj N _ ((ofSheafColours _).mapIso e.symm ≪≫
    (toSheafColours (localSystems X S.BG)).asEquivalence.unitIso.symm.app N)
  obtain ⟨Φ₁, Φ₂, Θ, f₁, f₂⟩ := h.exists_toImage hL hηM hY₀ x hG hχ hb hT a₀ n k₁ k₂
  exact exists_forall_map_eq b₁ b₂ r w₁ w₂ Φ₁ Φ₂ Θ f₁ f₂ y


end SatakeTheory.MainEquivalence

end
