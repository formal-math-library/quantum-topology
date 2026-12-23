import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemeValues
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.Hecke.ModifiedBundles
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopImage
import Canon.Lemmas.MainEquivalence.Hecke.SmoothLoops
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetWindows
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal

/-!
# Direct images of crystals on the modifications of a bundle

Let the points of a prestack be the modifications of a bundle at a moving point, and let the bundle
have a section on the disc at this point.  A crystal supported on the modifications of level `N` is
one on the product of the lattice ambient of this level and the scheme of the bundle, with the same
direct images to this scheme.  Its values at the modifications are those at their lattices.  An
algebra may act on the crystal.

## Main results

* `SatakeTheory.MainEquivalence.hoPull_comp_chartRestriction`: inverse images from a scheme at points.
* `SatakeTheory.MainEquivalence.IsModifications.exists_universal`: the direct images and the values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral HopfAlgebra LanglandsTheory MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.ClassicalPrestack (ofFunctorMap restrictPointsι deRhamMap pointSpec
  pointFunctor pointFunctor_comp)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (zeroCrystals avoiding)
open SatakeTheory.OpenWindow SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

/-- An isomorphism between the values of two functors at objects on which a set acts, after further
functors. -/
theorem exists_iso_of_square {A P M L R : Type*} [Category* P] [Category* M] [Category* L]
    [Category* R] {q : P ⥤ L} {w : M ⥤ L} {r : L ⥤ R} {s : P ⥤ R} {t : M ⥤ R} (i₁ : q ⋙ r ≅ s)
    (i₂ : w ⋙ r ≅ t) {E : P} {G : M} (j : q.obj E ≅ w.obj G) {γ : A → (E ⟶ E)} {α : A → (G ⟶ G)}
    (h : ∀ a, q.map (γ a) ≫ j.hom = j.hom ≫ w.map (α a)) :
    ∃ i : s.obj E ≅ t.obj G, ∀ a, s.map (γ a) ≫ i.hom = i.hom ≫ t.map (α a) := by
  refine ⟨(i₁.app E).symm ≪≫ r.mapIso j ≪≫ i₂.app G, fun a => ?_⟩
  have h₁ := i₁.inv.naturality (γ a)
  have h₂ := i₂.hom.naturality (α a)
  dsimp at h₁ h₂ ⊢
  rw [reassoc_of% h₁, ← r.map_comp_assoc, h, r.map_comp_assoc, h₂]
  simp

section Points

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}

/-- **Inverse images from a scheme, at a point**, are those along the map of this point. -/
theorem hoPull_comp_chartRestriction {S : Over (Spec (CommRingCat.of k))}
    (Φ : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (.of k)).obj S)).toBasedCategory) (b : W.obj) :
    hoPull (deRhamMap Φ) ⋙ chartRestriction b =
      schemeInverse (S := pointSpec b) (ClassicalPrestack.valueAt Φ b) :=
  hoPull_comp ((deRhamMap_comp_eq _ _).trans (congrArg deRhamMap (pointFunctor_comp Φ b)))

/-- Inverse images along maps of prestacks, at a point. -/
theorem nonempty_chartRestriction_iso {W' : ClassicalPrestack k}
    (F : W'.toBasedCategory ⥤ᵇ W.toBasedCategory) (b : W'.obj)
    (e : (algSpec (CommRingCat.of k)).obj (.op (W.p.obj (F.obj b))) ⟶ pointSpec b) [IsIso e]
    (he : (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj b)).op ≫ e = 𝟙 _) : Nonempty
      (hoPull (deRhamMap F) ⋙ chartRestriction b ≅ hoPull (deRhamMap (pointFunctor W e))) := by
  have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh W.deRham)
    (hD := isStableCategory_qcoh _) (Frame.areNaturallyEquivalent_pointFunctor_comp F
      (𝟙 (pointSpec b)) e he)
  rwa [StableHomotopy.map_comp (hD := isStableCategory_qcoh W'.deRham)] at h

end Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {W : ClassicalPrestack k} {P : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}
  {I : Type u} [Fintype I] [Nonempty I] {y : I → (testScheme P.algebra ⟶ X)}
  {M : ∀ w : W.obj, Modification (W.p.obj w) y P.torsor}

namespace IsModifications

variable (h : IsModifications W P y M) (hy : ∀ i, y i = x) (σ : PointSection P x)
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- **The class of a modification is that of a loop smooth locally.** -/
theorem holdsSmoothLocally_hasLoop :
    HoldsSmoothLocally (hasLoop (h.naturalClass hy σ hV hs hx)) := fun w p => by
  let c := h.naturalClass hy σ hV hs hx
  obtain ⟨S, φ, hφ, hφ', g, hg⟩ := exists_smooth_loopClass hV hs (x := movedPoint x (M w).map)
    (fun _ _ => hx trivial) (c.cls w)
  obtain ⟨q, rfl⟩ := hφ' p
  obtain ⟨w', m, e, hm, hm', hq⟩ := exists_smooth_map w φ hφ q
  refine ⟨w', m, ⟨_, (map_loopTorsorClass (eqToHom e) g).symm.trans ((congrArg _ hg).trans ?_)⟩,
    hm', hq⟩
  rw [← Functor.map_comp_apply, ← hm]
  exact c.map_cls m

variable [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {Z : Over (Spec (CommRingCat.of k))} (hZ : Z = testScheme P.algebra)
  {π : W.toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (.of k)).obj Z)).toBasedCategory}
  (hπ : ∀ w, ClassicalPrestack.valueAt π w ≫ eqToHom hZ = param M w)
  {ρ : MatrixRealisation k H} {N : ℕ}

include hH T hπ in
/-- **The direct image of a crystal on the modifications of a bundle** is that of a crystal on the
product of the lattice ambient and the scheme of the bundle. -/
theorem exists_universal {A : Type*} [Semiring A] [Algebra k A]
    {G : StableHomotopy (isStableCategory_qcoh W.deRham)} (α : A →ₐ[k] End G)
    (hG : ZeroOver {w | hasLoop (h.naturalClass hy σ hV hs hx) w ∧
      w ∈ avoiding W {w | (h.naturalClass hy σ hV hs hx).level ρ N w}} G)
    {F : SchemeCrystals Z} (β : A →ₐ[k] End F)
    {η : G ⟶ (hoPull (deRhamMap π)).obj F} (hη : (hoPull (deRhamMap π)).IsUniversalArrowTo η)
    (hαβ : ∀ r, (α r : G ⟶ G) ≫ η = η ≫ (hoPull (deRhamMap π)).map (β r : F ⟶ F)) :
    ∃ (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ Z)) (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ Z)).obj F),
      vanishesOff _ (loopClosed Z ρ N) E ∧ (schemeInverse (snd _ Z)).IsUniversalArrowTo ε ∧
        (∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ Z)).map (β r : F ⟶ F)) ∧
        ∀ (w : W.obj) {g : LoopGroup k H (W.p.obj w)} (hg : HasLevel ρ N g),
          loopTorsorClass k H _ g = (h.naturalClass hy σ hV hs hx).cls w →
            ∃ i : (schemeInverse (S := pointSpec w)
                (lift (loopPointOver hg) (ClassicalPrestack.valueAt π w))).obj E ≅
                  (chartRestriction w).obj G,
              ∀ r, (schemeInverse _).map (γ r : E ⟶ E) ≫ i.hom =
                i.hom ≫ (chartRestriction w).map (α r : G ⟶ G) := by
  subst hZ
  replace hπ (w) : ClassicalPrestack.valueAt π w = param M w :=
    (Category.comp_id _).symm.trans (hπ w)
  let c := h.naturalClass hy σ hV hs hx
  let ι := restrictPointsι W (hasLoop c) (hasLoop_of_hom c)
  let K := hoPull (deRhamMap ι)
  have : K.IsEquivalence := StableHomotopy.isEquivalence_map
    (isEquivalence_dmodPullback_restrictPointsι (hasLoop_of_hom c)
      (h.holdsSmoothLocally_hasLoop hy σ hV hs hx))
  let e : hoPull (deRhamMap π) ⋙ K ≅ 𝟭 _ ⋙ hoPull (deRhamMap (ι.comp π)) :=
    eqToIso (hoPull_comp (deRhamMap_comp_eq _ _)) ≪≫ (Functor.leftUnitor _).symm
  have hη' := (Functor.IsUniversalArrowTo.map_equivalence_iff (K := K) (U := 𝟭 _) e η).2 hη
  have hG' : (K.obj G).as.as ∈ zeroCrystals (loopPart c)
      (avoiding (loopPart c) {a | (c.restrict (hasLoop_of_hom c)).level ρ N a}) :=
    mem_zeroCrystals_iff.2 fun y hy => zeroOver_pullback_iff.2 (fun z hz => hG z hz.1) y
      ⟨(ClassicalPrestack.classicalPointAt y).property, fun b f hb =>
        hy ⟨b, hasLoop_of_hom c f (ClassicalPrestack.classicalPointAt y).property⟩
          (ObjectProperty.homMk f) hb⟩
  obtain ⟨E, γ, ε, j, hE, hε, h₁, h₂⟩ := (h.isLoopFamily hy σ hV hs hx hπ).exists_universal
    (ρ := ρ) (N := N) hH T X ((K.mapEndAlgHom G).comp α) (M := K.obj G) hG' β hη' fun r => by
      have h₁ := e.hom.naturality (β r : F ⟶ F)
      have h₂ := congrArg K.map (hαβ r)
      rw [K.map_comp, K.map_comp] at h₂
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.app F) h₂).trans
        ((Category.assoc _ _ _).trans ((congrArg (K.map η ≫ ·) h₁).trans
          (Category.assoc _ _ _).symm)))
  refine ⟨E, γ, ε, hE, hε, h₁, fun w g hg hw => ?_⟩
  -- values at the modifications
  let b : ((c.restrict (hasLoop_of_hom c)).levelPart ρ N).obj := ⟨⟨w, g, hw⟩, g, hg, hw⟩
  let ι' := restrictPointsι (loopPart c) ((c.restrict (hasLoop_of_hom c)).level ρ N)
    (c.restrict (hasLoop_of_hom c)).level_of_hom
  let e' : (algSpec (CommRingCat.of k)).obj (.op (W.p.obj ((ι'.comp ι).obj b))) ⟶ pointSpec b :=
    𝟙 (pointSpec w)
  have : IsIso e' := inferInstanceAs (IsIso (𝟙 (pointSpec w)))
  obtain ⟨i⟩ := nonempty_chartRestriction_iso (ι'.comp ι) b e'
    ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _))
  have hv : pairPoint (ClassicalPrestack.valueAt (ι.comp π) b.obj) b.property =
      lift (loopPointOver hg) (ClassicalPrestack.valueAt π w) :=
    congrArg₂ lift (Over.OverMorphism.ext (classWindow_left b.property hg hw))
      ((ClassicalPrestack.valueAt_comp _ _ _).trans (Functor.map_id_apply _ _ _))
  exact exists_iso_of_square (eqToIso ((hoPull_comp_chartRestriction _ b).trans (congrArg _
      ((ClassicalPrestack.valueAt_toFunctor _ _ b).trans hv))))
    (eqToIso (congrArg (· ⋙ _) (hoPull_comp (deRhamMap_comp_eq _ _))) ≪≫ i) j h₂

end IsModifications

end SatakeTheory.MainEquivalence

end
