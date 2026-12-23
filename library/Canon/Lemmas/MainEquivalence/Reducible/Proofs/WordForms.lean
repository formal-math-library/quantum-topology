import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.ExteriorCharacters
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CharacterForms
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordConditions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordLines
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordProjections

/-!
# Words and forms on characters

Let `W n` be labels for the multiples of a highest weight and `χ n` the powers of a character of a
parabolic subgroup.  Words of labels project to the words of the highest parts on the local systems
of the Levi subgroup, and forms on `χ n ⊠ W n` fit together with these projections.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_product_eq`: products that come from maps of the objects.
* `SatakeTheory.MainEquivalence.exists_characterPowers`: the powers of a character.
* `SatakeTheory.MainEquivalence.exists_wordForms`: the projections of words and the forms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  SatakeTheory.CoarseFunctor FDComod _root_.MainEquivalence Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- A nonzero map from a product of values of a monoidal functor comes from a map of the objects,
with all properties of the nonzero ones, if the functor is full there. -/
theorem exists_map_product_eq {C D : Type*} [Category* C] [MonoidalCategory C]
    [HasZeroMorphisms C] [Category* D] [MonoidalCategory D] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.Monoidal] [F.PreservesZeroMorphisms] {U V W : C}
    (h : ∀ f : F.obj (U ⊗ V) ⟶ F.obj W, ∃ g, F.map g = f) {p : F.obj U ⊗ F.obj V ⟶ F.obj W}
    (hp : p ≠ 0) {P : (U ⊗ V ⟶ W) → Prop} (hP : ∀ g ≠ 0, P g) :
    ∃ g, μ F U V ≫ F.map g = p ∧ P g := by
  obtain ⟨g, hg⟩ := h (δ F U V ≫ p)
  have h' : μ F U V ≫ F.map g = p := by rw [hg, Functor.Monoidal.μ_δ_assoc]
  exact ⟨g, h', hP g fun hg₀ => hp (by rw [← h', hg₀, F.map_zero, comp_zero])⟩

attribute [local instance] preadditiveColours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {BG BM BL : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}

/-- The sheaves of labels preserve zero maps. -/
theorem preservesZeroMorphisms_labels [Algebra.FiniteType k H] {G : _} (hG : IsRealisation η G)
    {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} :
    let V : (levelRepresentations ψ).FullSubcategory ⥤ ColoursQCoh hm BG :=
      (levelRepresentations ψ).ι ⋙ corestrict (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves
    V.PreservesZeroMorphisms := by
  have hz (I : HasZeroMorphisms (sheafColours BG)) : hG.sheaves.PreservesZeroMorphisms := by
    obtain rfl : I = @Preadditive.preadditiveHasZeroMorphisms _ _ (additiveColours BG) :=
      Subsingleton.elim _ _
    have := hG.additive_sheaves
    infer_instance
  exact ⟨fun A B => (hz _).map_zero _ _⟩

/-- **The powers of the character of weight one** of the multiplicative group. -/
theorem exists_characterPowers (hηL : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηL) :
    ∃ (χ : ℕ → ColoursQCoh hm BL) (_ : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (_ : 𝟙_ _ ≅ χ 0),
      ∀ n : ℕ, IsRepresentationClass ηL (degreeZero (characterComodule
        (AddMonoidAlgebra.single (n : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
          (toSkeleton (χ n)) := by
  obtain ⟨G, hG⟩ := exists_isRealisation hηL
  exact ⟨fun n => hG.sheaves.obj (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
      (AddMonoidAlgebra.isGroupLikeElem_single_one _)),
    fun n => Functor.Monoidal.μIso hG.sheaves _ _ ≪≫ hG.sheaves.mapIso (characterProduct _ _ ≪≫
      eqToIso (by
        congr 1
        rw [AddMonoidAlgebra.single_mul_single, one_mul, Nat.cast_one, add_comm, Nat.cast_succ])),
    Functor.Monoidal.εIso hG.sheaves ≪≫ hG.sheaves.mapIso (isoOfLinearEquiv (.refl k k) rfl),
    fun n => hG.isRepresentationClass_sheaves _⟩

/-- **Projections of words and forms.** On the local systems of a Levi subgroup words project to the
words of the highest parts, compatibly with maps and products.  Nonzero forms on `χ 1` and `W 1`
factor over the projection of `W 1`.  For words of degree `w m`, times the label `W N` and the value
of `χ (N + w)`, the cone of the projection is built from sheaves of negative weights. -/
theorem exists_wordForms [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {Λ A B : Type u} [AddCommGroup Λ] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] [ConnectedSpace (PrimeSpectrum B)] (hB : HopfAlgebra.IsReductive k B)
    {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
    {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum φ l π ι ρ ζ)
    {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
    -- a parabolic subgroup with a character
    {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] {π' : H →ₐc[k] A'}
    {ι' : A' →ₐc[k] B} {ρ' : B →ₐc[k] A'} (D : ParabolicStack π' ι' ρ' η ηM) {g : GroupLike k A'}
    {r : D.stack ⟶ BL} (hr : IsInducedClassifyingMap (groupLikeHom g⁻¹) D.toStack ηL r)
    (x : point k ⟶ schemeDeRham X)
    (hb : IsInducedClassifyingMap (ι.comp π) ηM η (D.ofLevi ≫ D.toWhole))
    -- the labels
    {G : _} (hG : IsRealisation η G) {G' : _} (hG' : IsRealisation ηM G')
    (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (ι.comp π))
    {W : ℕ → (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      φ)).FullSubcategory} {m : ℤ} (hgm : ζ (ι' g.1) = AddMonoidAlgebra.single m 1)
    (i₀ : W 0 ≅ 𝟙_ _) (hW : ∀ n : ℕ, HasWeight (degreeCocharacter k H) (n * m) (W n).obj)
    (hW₁ : Module.finrank k (D₀.functor.obj (W 1)) = 1)
    -- the powers of the character
    {χ : ℕ → ColoursQCoh hm BL} (hχ : ∀ n : ℕ, IsRepresentationClass ηL
      (degreeZero (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton (χ n))) (i : 𝟙_ _ ≅ χ 0) :
    let V := (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).ι ⋙
      corestrict (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves
    let V' := D₀.functor ⋙ hG'.sheaves
    let q := pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ D.toWhole))
    ∀ {f : ∀ n, (pullbackColourMap hm (D.ofLevi ≫ r)).obj (χ n) ⊗
        (pullbackColourMap hm (D.ofLevi ≫ D.toWhole)).obj (V.obj (W n)) ⟶ 𝟙_ _} (_ : ∀ n, f n ≠ 0),
      ∃ (τ : V ⋙ colourPullback (D.ofLevi ≫ D.toWhole) ⟶ V')
        (Φ : ∀ a : LabelWord x _, q.obj (a.sheaf V) ⟶ a.sheaf V')
        (e₁ : pulledValue x (D.ofLevi ≫ r) (χ 1) ⊗
          (pullbackColourMap hm (evaluationAt x BM)).obj (V'.obj (W 1)) ≅ 𝟙_ _),
        (∀ {a a'} (i : a ⟶ a'), q.map (LabelWord.Hom.value (V := V) i) ≫ Φ a' =
          Φ a ≫ LabelWord.Hom.value (V := V') i) ∧
        (∀ L a, q.map (multiplyWord x V (𝟭 _) L _ _ _).hom ≫ Φ ((LabelWord.mul L).obj a) =
          δ q _ _ ≫ (projectValue x τ L ⊗ₘ Φ a) ≫ (multiplyWord x V' (𝟭 _) L _ _ _).hom) ∧
        IsIso (f 0) ∧ valueForm x _ _ (f 1) = _ ◁ projectValue x τ (W 1) ≫ e₁.hom ∧
        ∀ {N w : ℕ} {a : LabelWord x _}, HasDegree a (w * m) →
          (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy (isStableCategory_qcoh
            (localSystems X BM)) => ∃ d < 0, IsWeightColour X ηM ζ d E).trW ((ofSheafColours _).map
              (pulledValue x (D.ofLevi ≫ r) (χ (N + w)) ◁
                LabelWord.projectWith τ Φ (W N) ((LabelWord.mul (W 0)).obj a))) := by
  intro V V' q f hf
  by_contra hn
  obtain ⟨τ, Φ, hΦ, hΦ', hτ, hτ'⟩ := exists_wordProjection hB hD x hb hG hG' D₀
  obtain ⟨h₀, φ₁, hφ₁⟩ := exists_highestForms hG' hηM D hr hG D₀ hτ' hgm i₀ (by simpa using hW 1)
    hW₁ hχ i hf
  obtain ⟨e₁, he₁⟩ := exists_valueForm_eq (x := x) (τ.app (W 1)) φ₁
  refine hn ⟨τ, Φ, e₁, hΦ, hΦ', h₀, (congrArg (valueForm x _ _) hφ₁).trans he₁, ?_⟩
  rintro N w a ⟨b, c, hb, hc, h⟩
  refine prop_map_projectWith hηM D hr hG' (hχ (N + w)) (hΦ' (W N) _) hgm fun hK _ => hτ _ hK
    ⟨_, c, (hW N).tensor ((hW 0).tensor hb), hc, ?_⟩
  rw [Nat.cast_zero, zero_mul, zero_add, add_assoc, Nat.cast_add, add_mul]
  exact congrArg (_ + ·) h

end SatakeTheory.MainEquivalence

end
