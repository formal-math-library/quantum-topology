import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.LabelSheaf
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddlePushes
import Canon.Lemmas.SatakeTheory.Existence.SpaceAction
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush

/-!
# Maps over one label into products with a sheaf without global sections

Sheaves on the spectral space over one label act by tensor product on the sheaves on the middle
space. Let `E` be a sheaf on the target `W` without global sections. From a sheaf pulled back from
the local Hecke space there is only one map over the label to the product of `E` with another such
sheaf (`hom_eq_of_isZero_sections`).
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack InfinityFoundations
  LanglandsSpectral.RankOne InfinityCat.Operators
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

section Colour

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ν : V ⟶ nerve FactorisationOperation.{u + 1}} {b : V ⟶ animatedAlgebras k}
  (hV : SSet.leftFibrations (lift ν b)) {c : FactorisationOperad.{u + 1}}
  {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj c).card} (hi : ∀ s, s = i)

/-- Objects over one colour are given by sheaves. -/
theorem exists_eq_colourObjects {u : (sheafFamily ν b) _⦋0⦌}
    (hu : (indexFunctor (sheafFamily.proj ν b)).obj (HomotopyCategory.mk u) = c) :
    ∃ x, u = ((colourObjects hV hi).app _ x).1 := by
  obtain ⟨x, hx⟩ := exists_colourObjects_eq hV hi ⟨u, (vertex_mem_fibre_iff (sheafFamily.proj ν b)
    (nerveEquiv.symm c) u).2 (nerveEquiv.injective hu)⟩
  exact ⟨x, (congrArg Subtype.val hx).symm⟩

end Colour

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : Prestack k}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {R₀ : ColoursQCoh hq W ⥤ ColoursQCoh hq (point k)}
  (adj₀ : pullbackColourMap hq (toPoint W) ⊣ R₀)

omit [Quasicategory (DGAlgebra k)] in
/-- Sheaves on the middle space over one label pulled back from the local Hecke space. -/
theorem fromChains_colourObjects
    (hA : leftFibrations (lift (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))
    (hM : leftFibrations (lift (middleSpace.toOperation k H (spectralSpace X W))
      (middleSpace.toAlgebras k H (spectralSpace X W)))) (u) :
    (middleSheaves.fromChains k H (spectralSpace X W)).app _
        ((colourObjects hA eq_oneLabelPosition).app (op ⦋0⦌) u).1 =
      ((colourObjects hM eq_oneLabelPosition).app _ ((underlyingPullback (operationPrestackMap
        (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl hA hM oneLabelOperation)).app _
          u)).1 :=
  pullback_colourObjects (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl hA hM
    eq_oneLabelPosition (dgPointsOverMap_operation rfl rfl) (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _) u

include hL adj₀ in
/-- **There is only one map** from a sheaf on the local Hecke spaces over one label to the tensor
product of such a sheaf with one from `W` without global sections. -/
theorem hom_eq_of_isZero_sections (hW : IsPerfectArtinStack W)
    (τ : PointwiseTensor (moduleFamilyProj k))
    {E : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hE : IsZero (R₀.obj (objColour (C := qcohMonoidal hq W) E)))
    {O : (spaceSheaves (spectralSpace X W)) _⦋0⦌} (hO : O.1 = wholeVertex 0)
    (e : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (eqToHom (congrArg (partPoints _) hO.symm) ≫ O.2.1)
      (onePart ≫ dgValue _ (oneClassValue_proj X W) ≫ sectionMap W E))
    {z : (Limits.pullback (spaceSheaves.proj (spectralSpace X W))
      (middleSheaves.proj k H (spectralSpace X W))) _⦋0⦌}
    (i₁ : HomotopyCategory.mk (V := (truncation 2).obj (spaceSheaves (spectralSpace X W)))
        ((pullback.fst (spaceSheaves.proj (spectralSpace X W))
          (middleSheaves.proj k H (spectralSpace X W))).app _ z) ≅ HomotopyCategory.mk O)
    (h₁ : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) i₁.hom)
    {a b : (localHeckeSheaves k H X) _⦋0⦌}
    (i₂ : HomotopyCategory.mk (V := (truncation 2).obj (middleSheaves k H (spectralSpace X W)))
        ((pullback.snd (spaceSheaves.proj (spectralSpace X W))
          (middleSheaves.proj k H (spectralSpace X W))).app _ z) ≅
      HomotopyCategory.mk ((middleSheaves.fromChains k H (spectralSpace X W)).app _ a))
    (h₂ : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
      i₂.hom)
    {d d' : HomotopyCategory.mk (V := (truncation 2).obj (middleSheaves k H (spectralSpace X W)))
        ((middleSheaves.fromChains k H (spectralSpace X W)).app _ b) ⟶
      HomotopyCategory.mk ((spaceAction (spectralSpace X W) H τ).app _ z)}
    (hd : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d)
    (hd' : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d') :
    d = d' := by
  have hA := leftFibrations_localPoints hL
  have hM := leftFibrations_middleSpace W hL
  have := innerFibration_sheafFamily_proj hM
  let V := spectralSpace X W
  let Q := indexFunctor (middleSheaves.proj k H V)
  have hF : ∀ u, Q.obj (HomotopyCategory.mk ((middleSheaves.fromChains k H V).app _ u)) =
      (indexFunctor (sheafFamily.proj _ _)).obj (HomotopyCategory.mk u) := fun u =>
    congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
      (middleSheaves.fromChains_proj k H V) _) u)
  have hS : ∀ u, Q.obj (HomotopyCategory.mk ((middleSheaves.fromSpace k H V).app _ u)) =
      (indexFunctor (spaceSheaves.proj V)).obj (HomotopyCategory.mk u) := fun u =>
    congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
      (middleSheaves.fromSpace_proj k H V) _) u)
  obtain ⟨b, rfl⟩ := exists_eq_colourObjects hA eq_oneLabelPosition
    ((hF b).symm.trans (IsHomLift.domain_eq Q (𝟙 _) d))
  obtain ⟨a, rfl⟩ := exists_eq_colourObjects hA eq_oneLabelPosition
    ((hF a).symm.trans (IsHomLift.codomain_eq Q (𝟙 _) i₂.hom))
  obtain ⟨y, hy⟩ := exists_eq_colourObjects hM eq_oneLabelPosition
    (IsHomLift.domain_eq Q (𝟙 _) i₂.hom)
  obtain ⟨m, hm⟩ := exists_eq_colourObjects hM eq_oneLabelPosition
    ((hS O).trans (IsHomLift.codomain_eq _ (𝟙 _) i₁.hom))
  obtain ⟨m', hm'⟩ := exists_eq_colourObjects hM eq_oneLabelPosition
    ((hS _).trans (IsHomLift.domain_eq _ (𝟙 _) i₁.hom))
  let φ := operationPrestackMap (g := middleSpace.toChains k H V) rfl rfl hA hM oneLabelOperation
  have hG := fromChains_colourObjects hA hM
  have c₁ : sheafClass m = pullbackClass (oneLabelValue H W rfl hM) (sheafClass E) :=
    sheafClass_fromSpace H W hM hO e hm.symm
  have hlift : (mapHomotopyCategory ((truncation 2).map (middleSheaves.fromSpace k H V)) ⋙
      Q).IsHomLift (𝟙 (steps 1)) i₁.hom := by
    rw [(mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg indexFunctor (middleSheaves.fromSpace_proj k H V))]
    exact h₁
  have c₂ : sheafClass m' = sheafClass m := sheafClass_eq_of_colourIso hm' hm
    ((mapHomotopyCategory ((truncation 2).map (middleSheaves.fromSpace k H V))).mapIso i₁)
      (isHomLift_map_of_comp (mapHomotopyCategory ((truncation 2).map
        (middleSheaves.fromSpace k H V))) Q (𝟙 (steps 1)) i₁.hom)
  have c₃ : sheafClass y = sheafClass ((underlyingPullback φ).app _ a) :=
    sheafClass_eq_of_colourIso hy (hG a) i₂ h₂
  have p₁ : actionPair V H ≫ pullback.fst _ _ = pullback.fst _ _ ≫ middleSheaves.fromSpace k H V :=
    pullback.lift_fst _ _ _
  have p₂ : actionPair V H ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  obtain ⟨t, ht, htt⟩ := exists_sheafTensor_colourObjects hM eq_oneLabelPosition τ (x := m')
    (y := y) (z := (actionPair V H).app _ z)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app p₁ (op ⦋0⦌)) z).trans hm')
    ((ConcreteCategory.congr_hom (NatTrans.congr_app p₂ (op ⦋0⦌)) z).trans hy)
  have c₄ : sheafClass t = sheafClass m' * sheafClass y := sheafClass_eq_mul_iff.2
    ((isTensorOf_pair_iff (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)).1 htt)
  obtain ⟨ε, hε₁, hε₂⟩ := exists_iso_prod_middle H W (ρ := oneLabelOperation) rfl hA hM
  have key := subsingleton_hom_of_class adj₀ hW hE ε b a (t := t) (by
    rw [hε₁, hε₂]
    exact c₄.trans (congrArg₂ (· * ·) (c₂.trans c₁) (c₃.trans (pullbackClass_sheafClass φ a).symm)))
  rw [hε₂] at key
  exact hom_eq_of_colour (hG b) ht key hd hd'

end SatakeTheory

end
