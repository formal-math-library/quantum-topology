import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.Multiples
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.ColourTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CharacterLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExactProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SectionImages
import Canon.Lemmas.MainEquivalence.Reducible.TelescopeImagesOfLifts

/-!
# Words and maps to direct images

Two functors on the sheaves on local systems may agree on words.  Then they have equal values at the
maps from `q^*N` to the direct image of `N` along a section `d` of `q`, if the functions on `d` are
a telescope of a label and `N` lifts to products of labels.

## Main results

* `SatakeTheory.MainEquivalence.AgreeOnWords.exists_toImage`
* `SatakeTheory.MainEquivalence.exists_forall_map_eq`: elements with equal images.
-/

noncomputable section

universe t u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
  HopfAlgebra LanglandsSpectral LanglandsStatement Limits MonoidalCategory SatakeTheory.CoarseFunctor
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- Elements with equal images, for two functors with equal values at two maps. -/
theorem exists_forall_map_eq {𝒯 : Type*} [Category* 𝒯] {F F' : 𝒯 ⥤ AddCommGrpCat.{t}}
    {A₁ A₂ C B₁ B₂ C' : 𝒯} {t₁ : A₁ ⟶ C} {t₂ : A₂ ⟶ C} {s₁ : B₁ ⟶ C'} {s₂ : B₂ ⟶ C'}
    (b₁ : A₁ ≅ B₁) (b₂ : A₂ ≅ B₂) (r : C ≅ C') (w₁ : b₁.hom ≫ s₁ = t₁ ≫ r.hom)
    (w₂ : b₂.hom ≫ s₂ = t₂ ≫ r.hom) (Φ₁ : F.obj A₁ ≅ F'.obj A₁) (Φ₂ : F.obj A₂ ≅ F'.obj A₂)
    (Θ : F.obj C ≅ F'.obj C) (h₁ : F.map t₁ ≫ Θ.hom = Φ₁.hom ≫ F'.map t₁)
    (h₂ : F.map t₂ ≫ Θ.hom = Φ₂.hom ≫ F'.map t₂) (x : F'.obj B₁) :
    ∃ b : F.obj B₁, ∀ b' : F.obj B₂, F.map s₁ b = F.map s₂ b' →
      ∃ x' : F'.obj B₂, F'.map s₁ x = F'.map s₂ x' := by
  have key {A B : 𝒯} {s : A ⟶ C} {s' : B ⟶ C'} (b : A ≅ B) (w : b.hom ≫ s' = s ≫ r.hom)
      (Φ : F.obj A ≅ F'.obj A) (h : F.map s ≫ Θ.hom = Φ.hom ≫ F'.map s) :
      F.map s' ≫ (F.map r.inv ≫ Θ.hom ≫ F'.map r.hom) =
        (F.map b.inv ≫ Φ.hom ≫ F'.map b.hom) ≫ F'.map s' := by
    have hs : s' ≫ r.inv = b.inv ≫ s := by
      rw [Iso.comp_inv_eq, Category.assoc, ← w, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, ← F'.map_comp, w]
    rw [← F.map_comp_assoc, hs, F.map_comp_assoc, reassoc_of% h, F'.map_comp]
  let Ψ : F.obj B₁ ≅ F'.obj B₁ := F.mapIso b₁.symm ≪≫ Φ₁ ≪≫ F'.mapIso b₁
  refine ⟨Ψ.inv x, fun b' hb => ⟨(F.map b₂.inv ≫ Φ₂.hom ≫ F'.map b₂.hom) b', ?_⟩⟩
  have k₁ := ConcreteCategory.congr_hom (key b₁ w₁ Φ₁ h₁) (Ψ.inv x)
  have k₂ := ConcreteCategory.congr_hom (key b₂ w₂ Φ₂ h₂) b'
  have hx : Ψ.hom (Ψ.inv x) = x := ConcreteCategory.congr_hom Ψ.inv_hom_id x
  refine (congrArg (F'.map s₁) hx.symm).trans (k₁.symm.trans (Eq.trans ?_ k₂))
  exact congrArg (F.map r.inv ≫ Θ.hom ≫ F'.map r.hom) hb

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : Type u} [CommRing L] [HopfAlgebra k L] [Algebra.FiniteType k L]
  [ConnectedSpace (PrimeSpectrum L)] {BG BM : Prestack k} {ηM : classifyingPoints k L ⟶ BM.obj}
  {𝒲 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲]

/-- **Functors that agree on words** agree on the maps to direct images along the diagonal. -/
theorem AgreeOnWords.exists_toImage (hL : HopfAlgebra.IsReductive k L)
    (hηM : IsClassifyingStack k L ηM) (hBG : IsPerfectArtinStack (localSystems X BG))
    (x : point k ⟶ schemeDeRham X) {G : _} (hG : IsRealisation ηM G)
    {E : 𝒲 ⥤ FDComod.{u, u} k L} [E.Monoidal] {χ : AddMonoidAlgebra k ℤ →ₐc[k] L}
    (hχ : E.essImage ((FDComod.corestrict χ.toCoalgHom).obj
      (FDComod.characterObj (.single (-1) 1) (AddMonoidAlgebra.isGroupLikeElem_single_one _))))
    {F F' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤ AddCommGrpCat.{t}}
    [F.IsHomological] [F'.IsHomological]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F']
    (h : AgreeOnWords x hG.sheaves E (ofSheafColours _ ⋙ F) (ofSheafColours _ ⋙ F'))
    -- the diagonal and its functions
    {d : BG ⟶ BM} {O : sheafColours (localSystems X BM)}
    {b : (colourPullback (localSystemsMap X d)).obj O ⟶ 𝟙_ _}
    (hb : IsDirectImage (localSystemsMap X d) b)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BM)))]
    {J : 𝒲} {T : LabelTelescope.{u} (Ψ := hG.sheaves ⋙ colourPullback (evaluationAt x BM))
      (J := E.obj J) ((insertTwisted E χ x hG.sheaves).app J) (ofSheafColours _)
        ((ofSheafColours _).obj O)} {l : FDComod k L} {φ : _}
    {γ : (colourPullback (localSystemsMap X d)).obj
      ((labelIntegrals hG.sheaves (twistedLabels E χ)).obj ((J, 𝟙_ _), 𝟙_ _)) ⟶ 𝟙_ _}
    (hT : T.HasValues (colourPullback (localSystemsMap X d)) b (l := l) φ γ)
    {q₁ q₂ : sheafColours (localSystems X BG) ⥤ sheafColours (localSystems X BM)}
    {i₁ : q₁ ⋙ colourPullback (localSystemsMap X d) ≅ 𝟭 _}
    {i₂ : q₂ ⋙ colourPullback (localSystemsMap X d) ≅ 𝟭 _} {R : _}
    (a : colourPullback (localSystemsMap X d) ⊣ R) {N : _} {t : _}
    (n : (colourPullback (localSystemsMap X d)).obj
      (labelProduct (hG.sheaves ⋙ colourPullback (evaluationAt x BM)) _ t) ≅ N)
    (h₁ : HasLift (insertTwisted E χ x hG.sheaves) i₁ γ n.hom)
    (h₂ : HasLift (insertTwisted E χ x hG.sheaves) i₂ γ n.hom) :
    ∃ (Φ₁ : F.obj ((ofSheafColours _).obj (q₁.obj N)) ≅ F'.obj ((ofSheafColours _).obj (q₁.obj N)))
      (Φ₂ : F.obj ((ofSheafColours _).obj (q₂.obj N)) ≅ F'.obj ((ofSheafColours _).obj (q₂.obj N)))
      (Θ : F.obj ((ofSheafColours _).obj (R.obj N)) ≅ F'.obj ((ofSheafColours _).obj (R.obj N))),
      F.map ((ofSheafColours _).map (toImage a i₁ (𝟙 N))) ≫ Θ.hom =
          Φ₁.hom ≫ F'.map ((ofSheafColours _).map (toImage a i₁ (𝟙 N))) ∧
        F.map ((ofSheafColours _).map (toImage a i₂ (𝟙 N))) ≫ Θ.hom =
          Φ₂.hom ≫ F'.map ((ofSheafColours _).map (toImage a i₂ (𝟙 N))) := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k L := hL.1
  have hY := isPerfectArtinStack_localSystems (X := X) hL hηM
  have hℕ : HasColimitsOfShape (Discrete ℕ)
      (StableHomotopy (isStableCategory_qcoh (localSystems X BM))) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have h₃ (E : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤ AddCommGrpCat.{t})
      (hE : ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) E) :
      Limits.PreservesColimitsOfShape (Discrete ℕ) E :=
    have := hE (ULift ℕ)
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) E
  have := h₃ F inferInstance
  have := h₃ F' inferInstance
  have : (ofSheafColours (localSystems X BM)).IsEquivalence :=
    (isEquivalence_and_additive_ofSheafColours (isCoCartesianFamily_moduleFamilyProj k) _).1
  exact T.exists_agree_toImage F F' (fun n hn M => @isIso_nsmul_id k _ _ _
    (inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_qcoh _)))) n hn M)
    exists_tensorRight_functor hT (fun P => hb.vectorMul hBG hY P)
    (h.agreeOnLabels_twisted hL hηM hG hχ) a i₁ i₂ n h₁ h₂

end SatakeTheory.MainEquivalence

end
