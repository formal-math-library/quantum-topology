import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitLinearFunctions
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.CoverPoints
import Canon.Lemmas.MainEquivalence.Reducible.ImageValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LiftedIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LiftedValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistedLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UniversalLabels

/-!
# Lifts of the labels of a subgroup

Let `P` be a subgroup of an affine group `M`, with a retraction `p`.  A representation `U` of `P` is
a representation of `M` along `p`.  Assume that it maps to the product of a representation `K` and a
power of `J`, such that the value for a linear function on `J` that `P` fixes is an isomorphism.
Then the values of local systems in `U`, and their integrals, lift to products of labels of `M`.

## Main results

* `SatakeTheory.MainEquivalence.exists_hasLift_of_retraction`: the values at a point.
* `SatakeTheory.MainEquivalence.exists_hasLift_integral_of_retraction`: the integrals.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory BraidRep AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor FDComod HopfAlgebra Functor.LaxMonoidal Functor.OplaxMonoidal
  _root_.MainEquivalence

open SatakeTheory.Tori (universalMap prodMap_localSystemsMap_universal)

namespace SatakeTheory.MainEquivalence

section Transport

variable {𝒲 𝒱₀ 𝒮 𝒮₀ : Type*} [Category* 𝒲] [Category* 𝒱₀] [Category* 𝒮] [Category* 𝒮₀]

/-- An isomorphism with an object of the image of a retraction, changed so that its restriction is
inverse to a given one. -/
private theorem exists_iso_of_retraction {D : 𝒮 ⥤ 𝒮₀} {Q : 𝒮₀ ⥤ 𝒮} (h : Q ⋙ D = 𝟭 𝒮₀) {N₀ : 𝒮₀}
    {N : 𝒮} (a₀ : Q.obj N₀ ≅ N) (t : D.obj N ≅ N₀) :
    ∃ a : Q.obj N₀ ≅ N, eqToHom (Functor.congr_obj h N₀).symm ≫ D.map a.hom ≫ t.hom = 𝟙 N₀ := by
  let θ : N₀ ≅ N₀ := eqToIso (Functor.congr_obj h N₀).symm ≪≫ D.mapIso a₀ ≪≫ t
  refine ⟨Q.mapIso θ.symm ≪≫ a₀, ?_⟩
  have h₁ := Functor.congr_hom h θ.inv
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, D.map_comp]
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h₁
  rw [h₁]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact θ.inv_hom_id

variable [MonoidalCategory 𝒲] [MonoidalCategory 𝒱₀] [MonoidalCategory 𝒮₀] {Φ : 𝒲 ⥤ 𝒮₀}
  [Φ.Monoidal] {F : 𝒲 ⥤ 𝒱₀} [F.Monoidal] {V₀ : 𝒱₀ ⥤ 𝒮₀} [V₀.Monoidal]

/-- **Products of vectors and functions** for isomorphic functors. -/
theorem map_comp_vectorMul_app (e : Φ ⟶ F ⋙ V₀) [NatTrans.IsMonoidal e] {w w' J : 𝒲} {U : 𝒱₀}
    {s : ℕ} (f : w ⟶ w' ⊗ tensorPow J s) (y : F.obj w' ⟶ U) (j : F.obj J ⟶ 𝟙_ 𝒱₀) :
    Φ.map f ≫ vectorMul Φ (e.app w' ≫ V₀.map y)
      (functionPower Φ (e.app J ≫ V₀.map j ≫ η V₀) s) =
        e.app w ≫ V₀.map (F.map f ≫ vectorMul F y (functionPower F j s)) := by
  rw [app_comp_functionPower e, ← app_comp_vectorMul, functionPower_comp,
    ← _root_.MainEquivalence.map_vectorMul, e.naturality_assoc, V₀.map_comp]
  rfl

/-- An isomorphism, such that the products of vectors and functions are the identity. -/
private theorem exists_iso_comp_vectorMul {D : 𝒮 ⥤ 𝒮₀} {Q : 𝒮₀ ⥤ 𝒮} (h : Q ⋙ D = 𝟭 𝒮₀)
    (e : Φ ≅ F ⋙ V₀) [NatTrans.IsMonoidal e.hom] {w w' J : 𝒲} {U : 𝒱₀} (y : F.obj w' ≅ U)
    (j : F.obj J ⟶ 𝟙_ 𝒱₀) {s : ℕ} (f : w ⟶ w' ⊗ tensorPow J s)
    (hf : IsIso (F.map f ≫ vectorMul F y.hom (functionPower F j s))) {S : 𝒮} (t : D.obj S ≅ Φ.obj w)
    (a₀ : Q.obj (V₀.obj U) ≅ S) : ∃ a : Q.obj (V₀.obj U) ≅ S, ∀ r, t.hom ≫ Φ.map f = r →
      eqToHom (Functor.congr_obj h _).symm ≫ (D.map a.hom ≫ r) ≫
        vectorMul Φ (e.app w' ≪≫ V₀.mapIso y).hom
          (functionPower Φ (e.hom.app J ≫ V₀.map j ≫ η V₀) s) = 𝟙 _ := by
  obtain ⟨a, ha⟩ := exists_iso_of_retraction h a₀
    (t ≪≫ e.app w ≪≫ V₀.mapIso (asIso (F.map f ≫ vectorMul F y.hom (functionPower F j s))))
  refine ⟨a, fun r hr => ?_⟩
  rw [← hr, Category.assoc, Category.assoc]
  exact (congrArg (fun g => eqToHom (Functor.congr_obj h _).symm ≫ D.map a.hom ≫ t.hom ≫ g)
    (map_comp_vectorMul_app e.hom f y.hom j)).trans ha

end Transport

/-- **Products of vectors and functions** for labels. -/
theorem map_comp_vectorMul_lift {𝒲 𝒱 𝒱₀ : Type*} [Category* 𝒲] [Category* 𝒱] [Category* 𝒱₀]
    [MonoidalCategory 𝒲] [MonoidalCategory 𝒱] [MonoidalCategory 𝒱₀] {E : 𝒲 ⥤ 𝒱} [E.Monoidal]
    {F : 𝒱 ⥤ 𝒱₀} [F.Monoidal] {w w' J' : 𝒲} {K K' J : 𝒱} (a : E.obj w ≅ K) (b : E.obj w' ≅ K')
    (l : E.obj J' ≅ J) {s : ℕ} {f₀ : K ⟶ K' ⊗ tensorPow J s} {f : w ⟶ w' ⊗ tensorPow J' s}
    (hf : E.map f = a.hom ≫ f₀ ≫ (b.inv ⊗ₘ tensorPowMap l.inv s ≫ (tensorPowIso E J' s).hom) ≫
      μ E _ _) {U : 𝒱₀} (y : F.obj K' ⟶ U) (j : F.obj J ⟶ 𝟙_ _) :
    (E ⋙ F).map f ≫ vectorMul (E ⋙ F) (F.map b.hom ≫ y)
      (functionPower (E ⋙ F) (F.map l.hom ≫ j) s) =
        F.map a.hom ≫ F.map f₀ ≫ vectorMul F y (functionPower F j s) := by
  have h₁ : F.map (tensorPowMap l.inv s ≫ (tensorPowIso E J' s).hom) ≫
      functionPower (E ⋙ F) (F.map l.hom ≫ j) s = functionPower F j s := by
    rw [F.map_comp, Category.assoc, map_tensorPowIso_comp_functionPower,
      map_tensorPowMap_comp_functionPower, ← F.map_comp_assoc, l.inv_hom_id, F.map_id,
      Category.id_comp]
  rw [comp_vectorMul, Functor.comp_map, hf, ← F.map_comp_assoc]
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id, F.map_comp]
  refine congrArg (F.map a.hom ≫ F.map f₀ ≫ ·) ?_
  rw [MonoidalCategory.tensorHom_def, F.map_comp, Category.assoc, map_whiskerLeft_comp_vectorMul,
    map_whiskerRight_comp_vectorMul, ← F.map_comp_assoc, b.inv_hom_id, F.map_id, Category.id_comp]
  exact congrArg (vectorMul F y) h₁

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X}

section Units

variable {L : Type u} [CommRing L] [HopfAlgebra k L] {𝒲 : Type*} [Category* 𝒲]
  (E : 𝒲 ⥤ FDComod.{u, u} k L) (χ : AddMonoidAlgebra k ℤ →ₐc[k] L)

/-- Moving labels without the character. -/
def unitLabelIso (W : 𝒲) : (twistedLabels E χ).obj (W, 𝟙_ _) ≅ E.obj W :=
  whiskerLeftIso (E.obj W) (Functor.Monoidal.εIso (corestrict χ.toCoalgHom)).symm ≪≫ ρ_ _

variable {B : Prestack k} (V : FDComod.{u, u} k L ⥤ sheafColours B) (W : 𝒲)

variable (X) in
/-- The value in a label maps to the pullback of its integral, without the character. -/
def twistedUnit : (colourPullback (universalMap X B)).obj (V.obj (E.obj W)) ⟶
    (colourPullback (prod.fst _ _)).obj
      ((labelIntegrals V (twistedLabels E χ)).obj ((W, 𝟙_ _), 𝟙_ _)) :=
  (colourPullback (universalMap X B)).map (V.map (unitLabelIso E χ W).inv) ≫
    (integralUnit X V (twistedLabels E χ)).app (W, 𝟙_ _)

/-- Labels at `x` that begin to move. -/
theorem insertTwisted_app :
    (insertTwisted E χ x V).app W = insertSheaf x (twistedUnit X E χ V W) :=
  (insertSheaf_map_comp x _ _).symm

/-- The map of the value in a label to its integral is universal. -/
theorem isUniversalArrowTo_twistedUnit :
    (colourPullback (prod.fst (localSystems X B) (schemeDeRham X))).IsUniversalArrowTo
      (twistedUnit X E χ V W) :=
  (CategoryTheory.Functor.IsUniversalArrowTo.precomp_iff _ _).2
    (isUniversalArrowTo_integralUnit V (twistedLabels E χ) (W, 𝟙_ _))

end Units

section Representations

variable {L P : Type u} [CommRing L] [HopfAlgebra k L] [CommRing P] [HopfAlgebra k P]
  {BM BG : Prestack k} {ηM : classifyingPoints k L ⟶ BM.obj} {ηG : classifyingPoints k P ⟶ BG.obj}
  {G : _} {G₀ : _} (hG : IsRealisation ηM G) (hG₀ : IsRealisation ηG G₀)
  {𝒲 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] {E : 𝒲 ⥤ FDComod.{u, u} k L} [E.Monoidal]
  {χ : AddMonoidAlgebra k ℤ →ₐc[k] L} {π : L →ₐc[k] P} {d : BG ⟶ BM}
  (e : hG.sheaves ⋙ colourPullback d ≅ restrictRep π ⋙ hG₀.sheaves) [NatTrans.IsMonoidal e.hom]
  {J : 𝒲} {j : (restrictRep π).obj (E.obj J) ⟶ 𝟙_ _}
  {γ : (colourPullback (localSystemsMap X d)).obj ((labelIntegrals hG.sheaves
    (twistedLabels E χ)).obj ((J, 𝟙_ _), 𝟙_ _)) ⟶ 𝟙_ _}
  (hγ : (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map
    (twistedUnit X E χ hG.sheaves J) ≫ restrictFunctions (prod.map_fst _ _).symm γ =
      restrictFunctions (prodMap_localSystemsMap_universal X d).symm
        (e.hom.app _ ≫ hG₀.sheaves.map j ≫ η _))
  {U : FDComod.{u, u} k P} {K : FDComod.{u, u} k L} (y : (restrictRep π).obj K ≅ U)

include hγ

/-- **Values at `x` in representations of a subgroup** lift to products of labels. -/
theorem exists_hasLift_of_retraction :
    ∃ n : (colourPullback (localSystemsMap X d)).obj
        ((hG.sheaves ⋙ colourPullback (evaluationAt x BM)).obj K) ≅
          (hG₀.sheaves ⋙ colourPullback (evaluationAt x BG)).obj U,
      ∀ {p : P →ₐc[k] L} {q : BM ⟶ BG} (_ : IsInducedClassifyingMap p ηM ηG q) (_ : d ≫ q = 𝟙 BG)
        {i : colourPullback (localSystemsMap X q) ⋙ colourPullback (localSystemsMap X d) ≅ 𝟭 _}
        (_ : ∀ N, ∃ h, i.hom.app N = eqToHom h) {s : ℕ}
        (f : corestrictObj p.toCoalgHom U ⟶ K ⊗ tensorPow (E.obj J) s),
        IsIso ((restrictRep π).map f ≫ vectorMul _ y.hom (functionPower _ j s)) →
          HasLift (insertTwisted E χ x hG.sheaves) i γ (t := fixedLabel K) n.hom := by
  have h := map_insertSheaf_comp x hγ
  rw [← insertTwisted_app] at h
  obtain ⟨n, hn⟩ := exists_hasLift_value hG₀.sheaves (insertTwisted E χ x hG.sheaves) h
    (e.app K ≪≫ hG₀.sheaves.mapIso y)
  refine ⟨n, fun hq hdq _ hi _ f hf => ?_⟩
  obtain ⟨a₀, -⟩ := IsRealisation.exists_sheaves_iso hq hG₀ hG
  obtain ⟨a, ha⟩ := exists_iso_comp_vectorMul (colourPullback_of_comp_id hdq) e y j f hf
    (Iso.refl _) (a₀.app U)
  refine hn hdq hi a f ?_
  rw [Functor.map_comp]
  exact ha _ (Category.id_comp _)

omit [MonoidalCategory 𝒲] [E.Monoidal] [NatTrans.IsMonoidal e.hom] in
/-- The value for moving labels with the unit. -/
private theorem map_integralUnit_comp :
    (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map
      ((integralUnit X hG.sheaves (twistedLabels E χ)).app (J, 𝟙_ _)) ≫
        restrictFunctions (prod.map_fst _ _).symm γ =
      restrictFunctions (prodMap_localSystemsMap_universal X d).symm
        (e.hom.app _ ≫ hG₀.sheaves.map ((restrictRep π).map (unitLabelIso E χ J).hom ≫ j) ≫
          η _) := by
  have h₁ := comp_restrictFunctions (prodMap_localSystemsMap_universal X d).symm
    (hG.sheaves.map (unitLabelIso E χ J).hom) (e.hom.app _ ≫ hG₀.sheaves.map j ≫ η _)
  have h₂ : (colourPullback d).map (hG.sheaves.map (unitLabelIso E χ J).hom) ≫ e.hom.app _ =
    e.hom.app _ ≫ hG₀.sheaves.map ((restrictRep π).map _) := e.hom.naturality _
  have h₃ {A B : FDComod.{u, u} k L} (l : A ≅ B) {C : sheafColours _}
      (u : (colourPullback (universalMap X BM)).obj (hG.sheaves.obj A) ⟶ C) :
      (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map
          ((colourPullback (universalMap X BM)).map (hG.sheaves.map l.hom)) ≫
        (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map
          ((colourPullback (universalMap X BM)).map (hG.sheaves.map l.inv) ≫ u) =
      (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map u := by
    rw [← Functor.map_comp, ← Functor.map_comp_assoc, ← Functor.map_comp, l.hom_inv_id]
    simp
  rw [← hγ, reassoc_of% h₂, ← hG₀.sheaves.map_comp_assoc] at h₁
  refine Eq.trans ?_ h₁
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (h₃ _ _).symm

/-- **Integrals of representations of a subgroup** lift to products of labels. -/
theorem exists_hasLift_integral_of_retraction {w' : 𝒲 × FDComod.{u, u} k (AddMonoidAlgebra k ℤ)}
    (b : (twistedLabels E χ).obj w' ≅ K) (Q : sheafColours (schemeDeRham X)) :
    ∃ n : (colourPullback (localSystemsMap X d)).obj
        ((labelIntegrals hG.sheaves (twistedLabels E χ)).obj (w', Q)) ≅
          (labelIntegrals hG₀.sheaves (𝟭 _)).obj (U, Q),
      ∀ {p : P →ₐc[k] L} {q : BM ⟶ BG} (_ : IsInducedClassifyingMap p ηM ηG q) (_ : d ≫ q = 𝟙 BG)
        {i : colourPullback (localSystemsMap X q) ⋙ colourPullback (localSystemsMap X d) ≅ 𝟭 _}
        (_ : ∀ N, ∃ h, i.hom.app N = eqToHom h) {s : ℕ}
        (f : corestrictObj p.toCoalgHom U ⟶ K ⊗ tensorPow (E.obj J) s)
        (_ : IsIso ((restrictRep π).map f ≫ vectorMul _ y.hom (functionPower _ j s)))
        {w : 𝒲 × FDComod.{u, u} k (AddMonoidAlgebra k ℤ)}
        (_ : (twistedLabels E χ).obj w ≅ corestrictObj p.toCoalgHom U)
        (_ : ∀ f : (twistedLabels E χ).obj w ⟶ (twistedLabels E χ).obj
          (w' ⊗ tensorPow (J, 𝟙_ _) s), ∃ f', (twistedLabels E χ).map f' = f),
          HasLift (insertTwisted E χ x hG.sheaves) i γ (t := movingLabel (w', Q)) n.hom := by
  let e' : twistedLabels E χ ⋙ hG.sheaves ⋙ colourPullback d ≅
      (twistedLabels E χ ⋙ restrictRep π) ⋙ hG₀.sheaves :=
    Functor.isoWhiskerLeft (twistedLabels E χ) e ≪≫ (Functor.associator _ _ _).symm
  have : NatTrans.IsMonoidal e'.hom := by
    dsimp only [e', Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  have he' (w) : e'.hom.app w = e.hom.app ((twistedLabels E χ).obj w) := Category.comp_id _
  let y' : (twistedLabels E χ ⋙ restrictRep π).obj w' ≅ U := (restrictRep π).mapIso b ≪≫ y
  have h := map_integralUnit_comp hG hG₀ e hγ
  rw [← he'] at h
  obtain ⟨n, hn⟩ := exists_hasLift_integral hG₀.sheaves (insertTwisted E χ x hG.sheaves) h
    (e'.app w' ≪≫ hG₀.sheaves.mapIso y') Q
  refine ⟨n, fun hq hdq _ hi s f hf _ a₁ hw => ?_⟩
  obtain ⟨f', hf'⟩ := hw (a₁.hom ≫ f ≫ (b.inv ⊗ₘ tensorPowMap (unitLabelIso E χ J).inv s ≫
    (tensorPowIso (twistedLabels E χ) _ s).hom) ≫ μ (twistedLabels E χ) _ _)
  obtain ⟨a₀, -⟩ := IsRealisation.exists_sheaves_iso hq hG₀ hG
  have h₁ := map_comp_vectorMul_lift a₁ b (unitLabelIso E χ J) hf' y.hom j
  obtain ⟨a, ha⟩ := exists_iso_comp_vectorMul (colourPullback_of_comp_id hdq) e' y'
    ((restrictRep π).map (unitLabelIso E χ J).hom ≫ j) f' (h₁ ▸ inferInstance) (Iso.refl _)
    (a₀.app U ≪≫ hG.sheaves.mapIso a₁.symm)
  refine hn hdq hi a f' ?_
  rw [Functor.map_comp]
  exact ha _ (Category.id_comp _)

end Representations

end SatakeTheory.MainEquivalence

end
