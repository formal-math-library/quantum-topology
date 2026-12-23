import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PointValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CrystalDuality

/-!
# Sheaves on a product at a point of the second factor

Let `Y` and `D` be prestacks and `z` a point of `D` such that sheaves on the point have images on
`D`, and `N` the image of the ground field.  Then sheaves on `Y` have images on `Y × D`, a full
subcategory, and restriction to `Y × z` followed by this image is the tensor product with `N`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* II, Chapter 4.

## Main results

* `CategoryTheory.Adjunction.nonempty_comp_leftAdjoint_iso`: the projection formula.
* `SatakeTheory.MainEquivalence.exists_pointImages`: images of sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Simplicial
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SSet

noncomputable section

/-- **Projection formula.**  A monoidal right adjoint followed by its left adjoint is the tensor
product with an object, if the values of the products have universal arrows from those of the other
factor. -/
theorem CategoryTheory.Adjunction.nonempty_comp_leftAdjoint_iso {C D : Type*} [Category* C]
    [Category* D] [MonoidalCategory C] [MonoidalCategory D] {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G)
    [G.Monoidal] {P : C} {d : D} (i : 𝟙_ C ≅ P) (u : P ⟶ G.obj d)
    (h : ∀ K, G.IsUniversalArrowTo (u ▷ G.obj K ≫ Functor.LaxMonoidal.μ G d K)) :
    Nonempty (G ⋙ L ≅ tensorLeft d) := by
  let α (K : D) : G.obj K ⟶ G.obj (d ⊗ K) :=
    ((λ_ (G.obj K)).inv ≫ i.hom ▷ G.obj K) ≫ u ▷ G.obj K ≫ Functor.LaxMonoidal.μ G d K
  have hα (K : D) : IsIso ((adj.homEquiv _ _).symm (α K)) :=
    (adj.isUniversalArrowTo_iff _).1 ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 (h K))
  refine ⟨NatIso.ofComponents (fun K => @asIso _ _ _ _ _ (hα K)) fun {K K'} f => ?_⟩
  have : G.map f ≫ α K' = α K ≫ G.map (d ◁ f) := by
    simp only [α, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      Functor.LaxMonoidal.μ_natural_right]
  rw [asIso_hom, asIso_hom]
  exact (adj.homEquiv_naturality_left_symm _ _).symm.trans ((congrArg _ this).trans
    (adj.homEquiv_naturality_right_symm _ _))

/-- **Functors on full subcategories**: a functor `T` on `E₁` that factors through a full
subcategory `D₁`, by a retraction of `w`, restricts to one that factors through `D`. -/
theorem CategoryTheory.Functor.full_faithful_comp_of_factor {D E D₁ E₁ : Type*} [Category* D]
    [Category* E] [Category* D₁] [Category* E₁] {J : D ⥤ D₁} {J' : E ⥤ E₁} [J.Full] [J.Faithful]
    [J'.Full] [J'.Faithful] {p : D ⥤ E} {i : E ⥤ D} {τ : E ⥤ E} {w l : D₁ ⥤ E₁} {j : E₁ ⥤ D₁}
    [l.Full] [l.Faithful] {T : E₁ ⥤ E₁} (hp : p ⋙ J' ≅ J ⋙ w) (hi : i ⋙ J ≅ J' ⋙ j)
    (hτ : τ ⋙ J' ≅ J' ⋙ T) (hw : w ⋙ j ≅ 𝟭 _) (hj : j ⋙ l ≅ T) :
    (p ⋙ τ).Full ∧ (p ⋙ τ).Faithful ∧ Nonempty (i ⋙ p ⋙ τ ≅ τ) := by
  let e : (p ⋙ τ) ⋙ J' ≅ J ⋙ l := Functor.isoWhiskerLeft p hτ ≪≫
    Functor.isoWhiskerRight hp T ≪≫ Functor.isoWhiskerLeft (J ⋙ w) hj.symm ≪≫
      Functor.isoWhiskerLeft J (Functor.isoWhiskerRight hw l ≪≫ l.leftUnitor)
  exact ⟨.of_comp_faithful_iso e, .of_comp_iso e,
    ⟨((Functor.FullyFaithful.ofFullyFaithful J').whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft i e ≪≫ Functor.isoWhiskerRight hi l ≪≫
        Functor.isoWhiskerLeft J' hj ≪≫ hτ.symm)⟩⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y T D : Prestack k} {a : T ⟶ Y} {f : T ⟶ D}
  {z : point k ⟶ D} {j : Y ⟶ T} {N : (QCoh D : SSet.{u + 1}) _⦋0⦌}
  {θ : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj ((hoToColours hm D).obj (hoObj N))}

/-- **Images of sheaves at a point of the second factor** of a product `T` of prestacks `Y`, `D`. -/
theorem exists_pointImages (h : IsIso (prod.lift a f)) (hj : j ≫ a = 𝟙 Y)
    (hz : j ≫ f = toPoint Y ≫ z) (hz₁ : IsUniversallyLeftAdjointable z)
    (hz₂ : leftFibrations (Hom.points z))
    (hθ : (pullbackColourMap hm z).IsUniversalArrowTo θ) :
    ∃ (l : ColoursQCoh hm Y ⥤ ColoursQCoh hm T) (_ : l ⊣ pullbackColourMap hm j), l.Full ∧
      l.Faithful ∧ Nonempty (pullbackColourMap hm j ⋙ l ≅
        tensorLeft ((pullbackColourMap hm f).obj ((hoToColours hm D).obj (hoObj N)))) := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  have sq := isPullback_slice h hj hz
  have : Mono z.hom.left := by
    have : Mono (z.hom.left ≫ D.obj.hom) := by
      rw [Over.w]
      exact inferInstanceAs (Mono (𝟙 _))
    exact mono_of_mono _ D.obj.hom
  have hj₁ : IsUniversallyLeftAdjointable j := hz₁.of_isPullback hz₂ sq
  have hj₂ : leftFibrations (Hom.points j) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hz₂
  have : Mono (Hom.points j) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _) sq ‹_›
  have : (pullbackColourMap hm j).IsRightAdjoint := isRightAdjoint_colourPullback hm hj₁
  let adj := Adjunction.ofIsRightAdjoint (pullbackColourMap hm j)
  have := isIso_unit_of_mono hj₁ hj₂ adj
  obtain ⟨b, -, hb⟩ := exists_colourPullback_square
    (show toPoint _ ≫ z = j ≫ f from hz.symm)
  exact ⟨_, adj, adj.fullyFaithfulLOfIsIsoUnit.full, adj.fullyFaithfulLOfIsIsoUnit.faithful,
    adj.nonempty_comp_leftAdjoint_iso
      (Functor.Monoidal.εIso (pullbackColourMap hm (toPoint Y)))
      ((pullbackColourMap hm _).map θ ≫ b.hom.app _)
      (isUniversalArrowTo_pullback_tensor hz₁ hz₂ sq (fun A => ⟨_, hb A⟩) hθ)⟩

/-- **Exterior products with the image `N` of the ground field** embed the sheaves on `Y`, and the
tensor product with `N` depends only on the restriction to the point. -/
theorem full_faithful_tensorClass (h : IsIso (prod.lift a f)) (hj : j ≫ a = 𝟙 Y)
    (hz : j ≫ f = toPoint Y ≫ z) (hz₁ : IsUniversallyLeftAdjointable z)
    (hz₂ : leftFibrations (Hom.points z))
    (hθ : (pullbackColourMap hm z).IsUniversalArrowTo θ) :
    let t := Tori.tensorClass (pullbackClass f (sheafClass N))
    (sheafPullback a ⋙ t).Full ∧ (sheafPullback a ⋙ t).Faithful ∧
      Nonempty (sheafPullback j ⋙ sheafPullback a ⋙ t ≅ t) := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨l, -, _, _, ⟨c⟩⟩ := exists_pointImages h hj hz hz₁ hz₂ hθ
  obtain ⟨i₀, -, -⟩ := exists_colourPullback_id hj
  have hU (Y : Prestack k) : (hoToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  obtain ⟨T₀, hT₀⟩ := exists_tensorProduct (qcohMonoidal hm T)
  obtain ⟨i⟩ := nonempty_tensorRight_iso hT₀ ((underlyingPullback f).app _ N)
  obtain ⟨i'⟩ := Tori.nonempty_twist_iso_tensorClass hm hT₀ ((underlyingPullback f).app _ N)
  rw [← pullbackClass_sheafClass] at i'
  exact Functor.full_faithful_comp_of_factor (J := hoToColours hm Y) (J' := hoToColours hm T)
    (Tori.hoToColoursSquare hm a) (Tori.hoToColoursSquare hm j)
    (Functor.isoWhiskerRight i'.symm _ ≪≫ i.symm ≪≫ Functor.isoWhiskerLeft _
      ((tensoringRight _).mapIso ((Tori.hoToColoursSquare hm f).app (hoObj N))))
    i₀ (c ≪≫ BraidedCategory.tensorLeftIsoTensorRight _)

end SatakeTheory.MainEquivalence

end
