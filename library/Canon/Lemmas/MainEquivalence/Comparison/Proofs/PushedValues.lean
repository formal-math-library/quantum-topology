import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProjectionFormula
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ValueProducts

/-!
# Values at sheaves on a product

Let `q` be a map from the stack of local systems of one group to that of another one, and let `e`
and `e₁` be the left adjoints of their Langlands functors.  Suppose that `e` and `e₁`, followed by
Langlands functors `c'` and `c₁'`, are tensor products with `q^* A` and with `A`.  Then the maps to
`e N` from the object that corepresents the sections of `c'` are those of the second group at the
pushforward of `N`.

## Main results

* `MainEquivalence.nonempty_pushedSections_iso`: sections of tensor products with an inverse image.
* `MainEquivalence.exists_pushedValues`: the maps.
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} {q : Y ⟶ Z}
  {R : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
  (adj : hoPull q ⊣ R) {a : SheafClasses Z} (hY : IsPerfectArtinStack Y)
  (hZ : IsPerfectArtinStack Z)

include adj hY hZ

/-- **Sections of tensor products with an inverse image** are those of the direct images. -/
theorem nonempty_pushedSections_iso [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Γ : ColoursQCoh hm Y ⥤ ColoursQCoh hm (point k)}
    (adjY : pullbackColourMap hm (toPoint Y) ⊣ Γ)
    {ΓZ : ColoursQCoh hm Z ⥤ ColoursQCoh hm (point k)}
    (adjZ : pullbackColourMap hm (toPoint Z) ⊣ ΓZ)
    {T : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (t : Nonempty (T ≅ Tori.tensorClass (pullbackClass q a)))
    {T' : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
    (t' : Nonempty (T' ≅ Tori.tensorClass a)) :
    Nonempty (T ⋙ toColours hm Y ⋙ Γ ≅ R ⋙ T' ⋙ toColours hm Z ⋙ ΓZ) := by
  obtain ⟨t⟩ := t
  obtain ⟨t'⟩ := t'
  obtain ⟨_, _, -, hl⟩ := exists_pushforward_perfect hm q hY hZ
  have : (pullbackColourMap hm q).IsLeftAdjoint := hl
  let adj' := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm q)
  let i : CategoryTheory.Functor.rightAdjoint (pullbackColourMap hm q) ⋙ ΓZ ≅ Γ :=
    ((adjZ.comp adj').ofNatIsoLeft (pullbackColourMapComp hm _ _ ≪≫
      eqToIso (congrArg (pullbackColourMap hm) (toPoint_ext _ _)))).rightAdjointUniq adjY
  obtain ⟨p⟩ := nonempty_tensorClass_comp_pushforward_iso hY hZ adj a
  exact ⟨Functor.isoWhiskerLeft (T ⋙ toColours hm Y) i.symm ≪≫ Functor.isoWhiskerLeft T
    (Functor.isoWhiskerRight (rightAdjointIso adj adj' (toColoursPull hm q).symm).symm ΓZ) ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight t R ≪≫ p ≪≫
        Functor.isoWhiskerLeft R t'.symm) (toColours hm Z ⋙ ΓZ)⟩

/-- **The values at a sheaf on a product** are those at its pushforward, naturally in the sheaf, if
the second factor contributes nothing. -/
theorem exists_pushedValues {C C₁ : Type*} [Category* C] [Category* C₁] [Preadditive C]
    [Preadditive C₁] [Linear k C] [Linear k C₁] [HasShift C ℤ] [HasShift C₁ ℤ]
    {e e' : StableHomotopy (isStableCategory_qcoh Y) ⥤ C}
    {c' : C ⥤ StableHomotopy (isStableCategory_qcoh Y)} (b : e' ⊣ c') [c'.CommShift ℤ] [c'.Additive]
    [c'.Linear k] (t : Nonempty (e ⋙ c' ≅ Tori.tensorClass (pullbackClass q a)))
    {e₁ e₁' : StableHomotopy (isStableCategory_qcoh Z) ⥤ C₁}
    {c₁' : C₁ ⥤ StableHomotopy (isStableCategory_qcoh Z)} (b₁ : e₁' ⊣ c₁') [c₁'.CommShift ℤ]
    [c₁'.Additive] [c₁'.Linear k] (t₁ : Nonempty (e₁ ⋙ c₁' ≅ Tori.tensorClass a)) :
    ∃ Θ : ∀ (N : StableHomotopy (isStableCategory_qcoh Y)) (m : ℤ),
        (e'.obj (unitObject Y) ⟶ (e.obj N)⟦m⟧) ≃ₗ[k]
          (e₁'.obj (unitObject Z) ⟶ (e₁.obj (R.obj N))⟦m⟧),
      ∀ {N N' : StableHomotopy (isStableCategory_qcoh Y)} (f : N ⟶ N') (m : ℤ)
        (x : e'.obj (unitObject Y) ⟶ (e.obj N)⟦m⟧),
        Θ N' m (x ≫ (e.map f)⟦m⟧' ) = Θ N m x ≫ (e₁.map (R.map f))⟦m⟧' := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := isLeftAdjoint_pullback_toPoint hm Y hY
  have := isLeftAdjoint_pullback_toPoint hm Z hZ
  let adjY := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint Y))
  let adjZ := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint Z))
  obtain ⟨J⟩ := nonempty_pushedSections_iso adj hY hZ adjY adjZ t t₁
  exact (isMapsFrom_sections hm adjY b).exists_linearEquiv (isMapsFrom_sections hm adjZ b₁)
    (e' := R ⋙ e₁) J

end MainEquivalence

end
