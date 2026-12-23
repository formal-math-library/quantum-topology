import Canon.Lemmas.CategoryTheory.Monoidal.PulledExterior
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedConvolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.AdjointableCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SmoothUnits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorCouniversal

/-!
# Couniversal arrows on framed bundles

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
An arrow from the exterior product of a colour and a sheaf on the bundles near finite subsets is
couniversal if maps to this sheaf are the same as maps from exterior products with the colour.  Such
arrows stay couniversal on the bundles near subsets that contain `x` with a frame at `x`, if the
colour is compact there.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main results

* `SatakeTheory.CoarseFunctor.HasCompactGenerators.exists_rightAdjoint`: right adjoints of functors
  that keep compact objects.
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_of_torsor`: torsors detect compact sheaves.
* `SatakeTheory.CoarseFunctor.bijective_pullExterior_of_torsor`: torsors over adjointable maps.
* `SatakeTheory.CoarseFunctor.bijective_pullExterior_framedBundles`: framed bundles.
-/

universe w u

open CategoryTheory Limits MonoidalCategory SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne InfinityCat FurtherNotions
  LanglandsStatement
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open CategoryTheory.CartesianMonoidalCategory (fst snd)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {C D : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [HasCoproducts.{w} C] [Category* D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  [LocallySmall.{w} D]

/-- **Functors that keep compact objects** have right adjoints that preserve coproducts. -/
theorem HasCompactGenerators.exists_rightAdjoint (hC : HasCompactGenerators.{w} C) (Φ : C ⥤ D)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Φ]
    (hΦ : ∀ X, factorsFiniteSums.{w} C X → factorsFiniteSums.{w} D (Φ.obj X)) :
    ∃ S, Nonempty (Φ ⊣ S) ∧ ∀ J : Type w, PreservesColimitsOfShape (Discrete J) S := by
  obtain ⟨_, ι, G, hG, hdet⟩ := hC
  have : Φ.IsLeftAdjoint := isLeftAdjoint_of_compact_generators G hG hdet
  let a := Adjunction.ofIsLeftAdjoint Φ
  have : Φ.rightAdjoint.Additive := a.right_adjoint_additive
  have h (i : ι × ℤ) : factorsFiniteSums.{w} C ((G i.1)⟦i.2⟧) :=
    ObjectProperty.le_shift _ i.2 _ (hG i.1)
  exact ⟨_, ⟨a⟩, preservesCoproducts_of_compact a (fun i : ι × ℤ => (G i.1)⟦i.2⟧)
    (fun i n => ⟨⟨i.1, i.2 + n⟩, ⟨(shiftFunctorAdd C i.2 n).app _⟩⟩)
    (fun Z hZ => hdet Z fun i n => hZ ⟨i, n⟩) h fun i => hΦ _ (h i)⟩

end

section

variable {C D D' : Type*} [Category* C] [Category* D] [MonoidalCategory D] [Category* D']
  [MonoidalCategory D']

/-- Right adjoints of products with an object after a monoidal equivalence. -/
theorem exists_rightAdjoint_of_isEquivalence {P : C ⥤ D} (G : D ⥤ D') [G.Monoidal] [G.IsEquivalence]
    {c : D} (h : ∃ R, Nonempty (P ⋙ tensorRight c ⊣ R) ∧
      ∀ J : Type w, PreservesColimitsOfShape (Discrete J) R) :
    ∃ R, Nonempty ((P ⋙ G) ⋙ tensorRight (G.obj c) ⊣ R) ∧
      ∀ J : Type w, PreservesColimitsOfShape (Discrete J) R := by
  obtain ⟨R, ⟨adj⟩, hR⟩ := h
  exact ⟨G.inv ⋙ R, ⟨(adj.comp G.asEquivalence.toAdjunction).ofNatIsoLeft
    (Functor.isoWhiskerLeft P (Functor.Monoidal.commTensorRight G c).symm)⟩, fun J => inferInstance⟩

end

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftRightColours
  isTriangulatedRightColours isTriangulatedColours commShiftPullback hasCoproductsColours
  isTriangulated_pullbackColourMap preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k]

/-- Products of pullbacks with a sheaf have a right adjoint that preserves coproducts if they keep
compact sheaves. -/
theorem exists_rightAdjoint_tensor [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k}
    [LocallySmall.{u} (ColoursQCoh hm Y)] (hZ : HasCompactGenerators.{u} (ColoursQCoh hm Z))
    (f : Y ⟶ Z) {c : ColoursQCoh hm Y} (hc : ∀ K, factorsFiniteSums.{u} (ColoursQCoh hm Z) K →
      factorsFiniteSums.{u} (ColoursQCoh hm Y) ((pullbackColourMap hm f).obj K ⊗ c)) :
    ∃ R, Nonempty (pullbackColourMap hm f ⋙ tensorRight c ⊣ R) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R :=
  hZ.exists_rightAdjoint _ hc

/-- Such right adjoints exist after pullback along isomorphisms. -/
theorem exists_rightAdjoint_of_isIso [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Y' Z C : Prestack k} (e : Y' ⟶ Y) [IsIso e]
    {r : Y ⟶ Z} {r' : Y' ⟶ Z} (hr : e ≫ r = r') {b : Y ⟶ C} {b' : Y' ⟶ C} (hb : e ≫ b = b')
    {c : ColoursQCoh hm C} (h : ∃ R, Nonempty (pullbackColourMap hm r ⋙
      tensorRight ((pullbackColourMap hm b).obj c) ⊣ R) ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R) :
    ∃ R, Nonempty (pullbackColourMap hm r' ⋙
      tensorRight ((pullbackColourMap hm b').obj c) ⊣ R) ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R :=
  have := isEquivalence_pullbackColourMap_of_isIso hm e
  have h' := exists_rightAdjoint_of_isEquivalence (pullbackColourMap hm e) h
  have e₁ := pullbackColourMap_comp hm hr
  have e₂ := Functor.congr_obj (pullbackColourMap_comp hm hb) c
  e₁ ▸ e₂ ▸ h'

/-- Pullback along composites. -/
theorem exists_colourPullback_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ e : colourPullback g ⋙ colourPullback f ≅ colourPullback (f ≫ g),
      NatTrans.IsMonoidal e.hom ∧ ∀ A, ∃ h, e.hom.app A = eqToHom h :=
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  ⟨pullbackColourMapComp hm f g, inferInstance, exists_pullbackColourMapComp_app hm f g⟩

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H) {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)

include hH hη

section Torsor

variable {Y Y' S S' P' : Prestack k} {v : S ⟶ B} {s : S ⟶ Y}
  (hs : IsUniversallyLeftAdjointable s) (hs' : leftFibrations (Hom.points s)) {r : Y' ⟶ Y}
  {b : S' ⟶ Y'} {r₁ : S' ⟶ S}
  (sq₁ : IsPullback (Hom.points r₁) (Hom.points b) (Hom.points s) (Hom.points r))
  {r₂ : P' ⟶ torsor η v} {a : P' ⟶ S'}
  (sq₂ : IsPullback (Hom.points r₂) (Hom.points a) (Hom.points (torsor.proj η v)) (Hom.points r₁))

include hs hs' sq₁ sq₂

/-- **Couniversal arrows stay couniversal on torsors over adjointable maps.** -/
theorem bijective_baseChangeArrow_of_torsor_comp
    {e : colourPullback r ⋙ colourPullback (a ≫ b) ≅
      colourPullback (torsor.proj η v ≫ s) ⋙ colourPullback r₂}
    (he : ∀ A, ∃ h, e.hom.app A = eqToHom h) {h : sheafColours Y} {c M : sheafColours Y'}
    {ε : (colourPullback r).obj h ⊗ c ⟶ M}
    (hε : ∀ Z, Function.Bijective fun f : Z ⟶ h => (colourPullback r).map f ▷ c ≫ ε)
    (hR : ∃ R, Nonempty (colourPullback r₁ ⋙ tensorRight ((colourPullback b).obj c) ⊣ R) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R) (N : sheafColours (torsor η v)) :
    Function.Bijective fun g : N ⟶ (colourPullback (torsor.proj η v ≫ s)).obj h =>
      (colourPullback r₂).map g ▷ (colourPullback (a ≫ b)).obj c ≫ baseChangeArrow e ε := by
  obtain ⟨R, ⟨adj⟩, hR⟩ := hR
  obtain ⟨e₁, -, he₁⟩ := exists_colourPullback_square
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq₁.w.symm) : b ≫ r = r₁ ≫ s)
  obtain ⟨e₂, -, he₂⟩ := exists_colourPullback_square
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq₂.w.symm) : a ≫ r₁ = r₂ ≫ torsor.proj η v)
  obtain ⟨σ, -, hσ⟩ := exists_colourPullback_comp (torsor.proj η v) s
  obtain ⟨τ, hτ', hτ⟩ := exists_colourPullback_comp a b
  exact bijective_baseChangeArrow_comp_of_eqToHom e₁ e₂ e σ τ ε (fun A => ⟨_, he₁ A⟩)
    (fun A => ⟨_, he₂ A⟩) he hσ hτ (bijective_baseChangeArrow_of_torsor hH hη sq₂
      (fun A => ⟨_, he₂ A⟩) (bijective_baseChangeArrow_of_adjointable hs hs' sq₁
        (fun A => ⟨_, he₁ A⟩) hε) adj hR N)

/-- **Pullbacks of couniversal arrows to torsors over adjointable maps.** -/
theorem bijective_pullExterior_of_torsor [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {C P : Prestack k} {t : Y' ⟶ C} {q : P' ⟶ P}
    {p : P ⟶ C} (w : (a ≫ b) ≫ t = q ≫ p) (w₁ : (a ≫ b) ≫ r = r₂ ≫ torsor.proj η v ≫ s)
    {c₀ : ColoursQCoh hm C} {h : ColoursQCoh hm Y} {M : ColoursQCoh hm Y'}
    {θ : ((colourPullbacks hm).map t).obj c₀ ⊗ ((colourPullbacks hm).map r).obj h ⟶ M}
    (hθ : ∀ Z, Function.Bijective fun f : Z ⟶ h => _ ◁ ((colourPullbacks hm).map r).map f ≫ θ)
    {C' : Prestack k} {b' : S' ⟶ C'} {t' : C' ⟶ C} (w₂ : b' ≫ t' = b ≫ t)
    (hR : ∃ R, Nonempty (pullbackColourMap hm r₁ ⋙ tensorRight ((pullbackColourMap hm b').obj
      ((pullbackColourMap hm t').obj c₀)) ⊣ R) ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R)
    {c : ColoursQCoh hm P} {d : ColoursQCoh hm (torsor η v)} {z : ColoursQCoh hm P'}
    (f : c ⟶ ((colourPullbacks hm).map p).obj c₀)
    (f₁ : d ⟶ ((colourPullbacks hm).map (torsor.proj η v ≫ s)).obj h)
    (g : ((colourPullbacks hm).map (a ≫ b)).obj M ⟶ z) (hf : IsIso f) (hf₁ : IsIso f₁)
    (hg : IsIso g) (N : ColoursQCoh hm (torsor η v)) :
    Function.Bijective fun φ : N ⟶ d => _ ◁ ((colourPullbacks hm).map r₂).map φ ≫
      TensorPullback.pullExterior w w₁ f f₁ θ g := by
  have e := Functor.congr_obj ((pullbackColourMap_comp hm w₂).trans
    (pullbackColourMap_comp hm rfl).symm) c₀
  exact (isStrict_colourPullbacks hm).bijective_pullExterior w w₁ f f₁ θ g fun _ he =>
    bijective_baseChangeArrow_of_torsor_comp hH hη hs hs' sq₁ sq₂ he
      (fun Z => bijective_whiskerRight_braiding (hθ Z)) (e ▸ hR) N

end Torsor

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Torsors detect compact sheaves.** -/
theorem factorsFiniteSums_of_torsor {Y Z : Prestack k} (v : Y ⟶ B) (t : Y ⟶ Z)
    {K : ColoursQCoh hm Z} {c : ColoursQCoh hm (torsor η v)} (hc : factorsFiniteSums.{u} _ c)
    (f : c ⟶ (pullbackColourMap hm (torsor.proj η v ≫ t)).obj K) (hf : IsIso f) :
    factorsFiniteSums.{u} _ ((pullbackColourMap hm t).obj K) := by
  obtain ⟨Γ, adj, -⟩ := exists_torsor_adjunction v hη
  obtain ⟨r⟩ := nonempty_retract_torsor v hη hH adj
  have : (pullbackColourMap hm (torsor.proj η v)).Faithful := faithful_of_retract r
  refine Vanishing.factorsFiniteSums_of_faithful (F := pullbackColourMap hm (torsor.proj η v)) ?_
  have e := Functor.congr_obj (pullbackColourMap_comp hm (rfl : torsor.proj η v ≫ t = _)) K
  exact (factorsFiniteSums.{u} _).prop_of_iso (asIso f ≪≫ eqToIso e.symm) hc

open FramedFamily

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {x : (algebraPoints X).sections} {ι κ : Type u} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
  (hL : IsPerfectArtinStack (localSystems X B))

include hL

section

variable {V : FramedFamily x} {t : V ⟶ tuples x κ} {t₁ : V ⟶ tuples x ι}
  (hV : IsLimit (BinaryFan.mk t t₁))

include hV

omit [Algebra.FiniteType k H] in
/-- Exterior products with a compact sheaf have a right adjoint that preserves coproducts. -/
theorem exists_rightAdjoint_tuples {c : ColoursQCoh hm ((spreads X B).obj (tuples x κ).obj)}
    (hc : factorsFiniteSums.{u} _ c) :
    ∃ R, Nonempty (pullbackColourMap hm ((spreads X B).map t₁.hom) ⋙
      tensorRight ((pullbackColourMap hm ((spreads X B).map t.hom)).obj c) ⊣ R) ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨e, rfl, rfl⟩ := exists_iso_of_isLimit hV
  let j := (joinTuples x κ ι).hom
  have : IsIso (Hom.points ((functorDeRham k).map j.index)) := inferInstanceAs
    (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map ((functorDeRham k).map j.index)))
  have : IsIso ((spreads X B).map j) := isIso_of_isIso_points (spreadOver.isPullback_shrink_toBase B
    j.index (joinTuples_subset x κ ι) j.subset_le).isIso_fst_of_isIso
  have h (ι : Type u) [Finite ι] [Nonempty ι] :=
    (generatesAlong_toBase_tuples (hm := hm) x ι hη hH hL).hasCompactGenerators
      (hasCompactGenerators_index x ι)
  have := ((h (κ ⊕ ι)).of_iso (asIso ((spreads X B).map j))).1
  have : IsIso ((spreads X B).map e.hom.hom) :=
    (((ContainsPoint x).ι ⋙ spreads X B).mapIso e).isIso_hom
  exact exists_rightAdjoint_of_isIso ((spreads X B).map e.hom.hom) ((spreads X B).map_comp _ _).symm
    ((spreads X B).map_comp _ _).symm (exists_rightAdjoint_tensor (h ι) _ fun K hK =>
      (factorsFiniteSums.{u} _).prop_of_iso (β_ _ _)
        (factorsFiniteSums_tuples x κ ι hη hH hL hc hK))

/-- **Couniversal arrows stay couniversal on framed bundles.** -/
theorem bijective_pullExterior_framedBundles {T : SubsetFamily X} {i : (tuples x ι).obj ⟶ T}
    (hi : IsAdjointableMap i) {c₀ : ColoursQCoh hm ((spreads X B).obj (.tuples X κ))}
    {h : ColoursQCoh hm ((spreads X B).obj T)}
    {M : ColoursQCoh hm ((spreads X B).obj (T.union (.tuples X κ)))}
    {θ : ((colourPullbacks hm).map ((spreads X B).map SubsetFamily.union.snd)).obj c₀ ⊗
      ((colourPullbacks hm).map ((spreads X B).map SubsetFamily.union.fst)).obj h ⟶ M}
    (hθ : ∀ Z, Function.Bijective fun f : Z ⟶ h =>
      _ ◁ ((colourPullbacks hm).map ((spreads X B).map SubsetFamily.union.fst)).map f ≫ θ)
    {c : ColoursQCoh hm ((framedBundles x η).obj (tuples x κ))} (hc : factorsFiniteSums.{u} _ c)
    {d : ColoursQCoh hm ((framedBundles x η).obj (tuples x ι))}
    {z : ColoursQCoh hm ((framedBundles x η).obj V)}
    (f : c ⟶ ((colourPullbacks hm).map (forgetPoint x _ _ _)).obj c₀)
    (f₁ : d ⟶ ((colourPullbacks hm).map (forgetTo _ _ i)).obj h)
    (g : ((colourPullbacks hm).map (forgetTo _ _ (unionMap t t₁ i))).obj M ⟶ z) [IsIso f]
    [IsIso f₁] [IsIso g] (N : ColoursQCoh hm ((framedBundles x η).obj (tuples x ι))) :
    Function.Bijective fun φ : N ⟶ d => _ ◁ ((framedPullbacks hm _ _).map t₁).map φ ≫
      TensorPullback.pullExterior (F := colourPullbacks hm) (forgetTo_unionMap_snd t t₁ i _ _)
        (forgetTo_unionMap_fst t t₁ i _ _) f f₁ θ g := by
  have sq₁ := isPullback_spreads_map B (isPullback_unionMap i hV) (unionMap_subset hV hi.subset)
    hi.subset
  have sq₂ := isPullback_forgetFrame (pointValue x B)
    (pointSlice.toBase B (η.left.app _ (trivialTorsor k H))) (pointSlice.leftFibrations_points B _)
      t₁
  have hc' : factorsFiniteSums.{u} (ColoursQCoh hm ((spreads X B).obj (tuples x κ).obj))
      ((pullbackColourMap hm ((spreads X B).map SubsetFamily.union.snd)).obj c₀) :=
    factorsFiniteSums_of_torsor hH hη ((pointValue x B).app (tuples x κ)) _ hc f ‹_›
  exact bijective_pullExterior_of_torsor hH hη (hi.spreads B) (leftFibrations_spreads_map B _)
    sq₁.flip sq₂ hm _ _ hθ (map_unionMap_snd t t₁ i B) (exists_rightAdjoint_tuples hH hη hL hV hc')
      f f₁ g ‹_› ‹_› ‹_› N

end

end SatakeTheory.CoarseFunctor

end
