import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitLabels
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.BlockStacks
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.LiftedRepresentations
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.MatrixLabels
import Canon.Lemmas.MainEquivalence.HighestParts.TwistedProducts

/-!
# Labels for the diagonal of a doubled group

The dual of a doubled group of type `A` maps to the dual group of the blocks in two ways, with a
common section, the diagonal.  The functions on the local systems of the diagonal are a telescope of
products of labels.  Labels of the blocks lift to products of labels along both maps, with the same
restriction to the diagonal.

## Main results

* `SatakeTheory.MainEquivalence.exists_diagonalLifts`: the telescope and the lifts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral MonoidalCategory SatakeTheory SatakeTheory.CoarseFunctor FDComod
  HopfAlgebra SatakeTheory.Parabolic Pretriangulated _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- The determinant is homogeneous. -/
private theorem isHomogeneous_det_mvPolynomialX (k : Type u) [Field k] (n : ℕ) :
    (Matrix.mvPolynomialX (Fin n) (Fin n) k).det.IsHomogeneous n := by
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
    (fun i => Matrix.mvPolynomialX (Fin n) (Fin n) k (σ i) i) (fun _ => 1)
    fun i _ => MvPolynomial.isHomogeneous_X k (σ i, i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  obtain h' | h' := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa [h'] using h
  · rw [h', Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact (MvPolynomial.homogeneousSubmodule (Fin n × Fin n) k n).neg_mem h

/-- Telescopes over equal arrows. -/
private theorem exists_hasValues_of_eq {𝒟 𝒲 𝒞 𝒯 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟]
    [Category* 𝒲] [MonoidalCategory 𝒲] [Category* 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
    [Category* 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{u} 𝒯] (Ψ : 𝒟 ⥤ 𝒞)
    [Ψ.Monoidal] {J : 𝒟} {C : 𝒞} {ι ι' : Ψ.obj J ⟶ C} {Q : 𝒞 ⥤ 𝒯} {A : 𝒞} {F : 𝒞 ⥤ 𝒲} [F.Monoidal]
    (h : ι = ι') {T : LabelTelescope.{u} ι' Q (Q.obj A)} {β : F.obj A ⟶ 𝟙_ 𝒲} {l : 𝒟}
    {φ : (Ψ ⋙ F).obj l ⟶ 𝟙_ 𝒲} {γ : F.obj C ⟶ 𝟙_ 𝒲} (hT : T.HasValues F β φ γ) :
    ∃ T : LabelTelescope.{u} ι Q (Q.obj A), T.HasValues F β φ γ := by
  subst h
  exact ⟨T, hT⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)]
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  (hGd : HopfAlgebra.IsReductive k Hd) {hG₂ : HopfAlgebra.IsReductive k H₂}
  {P₂ : HopfAlgebra.Pinning k H₂ Λ₂} {hGd₂ : HopfAlgebra.IsReductive k Hd₂}
  {Pd₂ : HopfAlgebra.Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {l : Λ₂ →+ ℤ} {hl : P₂.IsDominant l}
  {m : Module.Dual ℤ Λ₂ →+ ℤ} {hm : Pd₂.IsDominant m}
  {M : DoubledGroup Z P Pd (leviPinning hG₂ P₂ hl) (leviPinning hGd₂ Pd₂ hm)} {n : ℕ}
  {β : Fin n → Module.Dual ℤ Λ} {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂}
  (hM : M.IsBlockLevi Pd₂ m β β')
  -- the parabolic subgroup
  {m' : Module.Dual ℤ Λ₂ →+ ℤ} (hm' : Pd₂.IsDominant m') {A : Type u} [CommRing A] [HopfAlgebra k A]
  {π : Hd₂ →ₐc[k] A} {ι : A →ₐc[k] Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m}
  {ρ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k] A}
  {ζ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum Pd₂.torus m' π ι ρ ζ)
  (hι : ι.comp π = Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd₂.torus) m))
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k m').comp Pd₂.torus) (ι.comp π))

include hGd hM hm' hD hι

/-- **Labels for the diagonal of a doubled group.** -/
theorem exists_diagonalLifts {BM B₂ : Prestack k}
    {ηM : classifyingPoints k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m) ⟶ BM.obj}
    {η₂ : classifyingPoints k Hd₂ ⟶ B₂.obj} (hηM : IsClassifyingStack k _ ηM)
    (S : BlockStacks M ηM η₂) (x : point k ⟶ schemeDeRham X) {G : _} (hG : IsRealisation ηM G)
    {G₀ : _} (hG₀ : IsRealisation S.η G₀) {O : sheafColours (localSystems X BM)}
    {b : (colourPullback (localSystemsMap X S.diagonal)).obj O ⟶ 𝟙_ _}
    (hb : IsDirectImage (localSystemsMap X S.diagonal) b)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BM)))] :
    ∃ χ : AddMonoidAlgebra k ℤ →ₐc[k] Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m,
      D₀.functor.essImage ((corestrict χ.toCoalgHom).obj
        (characterObj (.single (-1) 1) (AddMonoidAlgebra.isGroupLikeElem_single_one _))) ∧
      let i := insertTwisted D₀.functor χ x hG.sheaves
      ∃ (J : _) (T : LabelTelescope.{u} (Ψ := hG.sheaves ⋙ colourPullback (evaluationAt x BM))
          (J := D₀.functor.obj J) (i.app J) (ofSheafColours _) ((ofSheafColours _).obj O))
        (L : FDComod k _) (φ : _) (γ : (colourPullback (localSystemsMap X S.diagonal)).obj
          ((labelIntegrals hG.sheaves (twistedLabels D₀.functor χ)).obj ((J, 𝟙_ _), 𝟙_ _)) ⟶ 𝟙_ _),
        T.HasValues (colourPullback (localSystemsMap X S.diagonal)) b (l := L) φ γ ∧
        ∀ {i₁ : colourPullback (localSystemsMap X S.fst) ⋙
            colourPullback (localSystemsMap X S.diagonal) ≅ 𝟭 _}
          {i₂ : colourPullback (localSystemsMap X S.snd) ⋙
            colourPullback (localSystemsMap X S.diagonal) ≅ 𝟭 _}
          (_ : ∀ N, ∃ h, i₁.hom.app N = eqToHom h) (_ : ∀ N, ∃ h, i₂.hom.app N = eqToHom h),
          (∀ U, ∃ (t : _) (n : (colourPullback (localSystemsMap X S.diagonal)).obj
              (labelProduct (hG.sheaves ⋙ colourPullback (evaluationAt x BM)) _ t) ≅
                (hG₀.sheaves ⋙ colourPullback (evaluationAt x S.BG)).obj U),
            HasLift i i₁ γ n.hom ∧ HasLift i i₂ γ n.hom) ∧
          ∀ U, ∃ (t : _) (n : (colourPullback (localSystemsMap X S.diagonal)).obj
              (labelProduct (hG.sheaves ⋙ colourPullback (evaluationAt x BM)) _ t) ≅
                (labelIntegrals hG₀.sheaves (𝟭 _)).obj U),
            HasLift i i₁ γ n.hom ∧ HasLift i i₂ γ n.hom := by
  have hL := hD.isReductive (P := Pd₂.toBorelTorus) hGd₂
  have := hD.connectedSpace
  have := hD.finiteType
  have h₁ := D₀.exists_twisted (T := Pd₂.toBorelTorus) hGd₂ hm' hD
  obtain ⟨χ, hχ, hE⟩ := h₁
  have h₂ := hM.exists_matrixLabel hm' hD hι D₀ hGd
  obtain ⟨J, b', w, c, z, ξ, hb', hc, hz, hδ, hv, hξ, hξ', hκ⟩ := h₂
  have h₃ := IsRealisation.exists_sheaves_iso S.isInduced_diagonal hG hG₀
  obtain ⟨e, _⟩ := h₃
  have h₄ := hv.nonempty_characterComodule_iso hz hδ
  obtain ⟨ρ₀⟩ := h₄
  have h₅ := hv.exists_labelTelescope x hb' hc hξ hξ' hL hGd hηM S.isClassifyingStack
    S.isInduced_diagonal hG hG₀ e (isHomogeneous_det_mvPolynomialX k _)
    (aeval_det_mvPolynomialX k _) hz hδ ρ₀.hom
    (isUniversalArrowTo_twistedUnit D₀.functor χ hG.sheaves J) hb
  obtain ⟨T₀, γ, hγ, hT₀⟩ := h₅
  have h₆ := exists_hasValues_of_eq (hG.sheaves ⋙ colourPullback (evaluationAt x BM))
    (J := D₀.functor.obj J) (C := (labelIntegrals hG.sheaves (twistedLabels D₀.functor χ)).obj
      ((J, 𝟙_ _), 𝟙_ _)) (insertTwisted_app (x := x) D₀.functor χ hG.sheaves J) hT₀
  obtain ⟨T, hT⟩ := h₆
  refine ⟨χ, hχ, J, T, _, _, γ, hT, fun hi₁ hi₂ => ⟨fun U => ?_, fun U => ?_⟩⟩
  · have h := hκ U
    obtain ⟨K, y, h⟩ := h
    have h₁ := h M.fst (.inl rfl)
    have h₂ := h M.snd (.inr rfl)
    obtain ⟨s₁, f₁, hf₁⟩ := h₁
    obtain ⟨s₂, f₂, hf₂⟩ := h₂
    have hn := exists_hasLift_of_retraction (x := x) hG hG₀ e hγ y
    obtain ⟨n, hn⟩ := hn
    exact ⟨fixedLabel K, n, hn S.isInduced_fst S.diagonal_fst hi₁ f₁ hf₁,
      hn S.isInduced_snd S.diagonal_snd hi₂ f₂ hf₂⟩
  · have h := hκ U.1
    obtain ⟨K, y, h⟩ := h
    have h₁ := h M.fst (.inl rfl)
    have h₂ := h M.snd (.inr rfl)
    obtain ⟨s₁, f₁, hf₁⟩ := h₁
    obtain ⟨s₂, f₂, hf₂⟩ := h₂
    have h₃ := hE fun i : Option Bool => i.elim K fun b =>
      cond b (corestrictObj M.fst.toCoalgHom U.1) (corestrictObj M.snd.toCoalgHom U.1)
    obtain ⟨w, hw, hw'⟩ := h₃
    have hn := exists_hasLift_integral_of_retraction (x := x) hG hG₀ e hγ y (hw none).some U.2
    obtain ⟨n, hn⟩ := hn
    exact ⟨movingLabel (w none, U.2), n,
      hn S.isInduced_fst S.diagonal_fst hi₁ f₁ hf₁ (hw (some true)).some (hw' _ _ _ _),
      hn S.isInduced_snd S.diagonal_snd hi₂ f₂ hf₂ (hw (some false)).some (hw' _ _ _ _)⟩

end SatakeTheory.MainEquivalence

end
