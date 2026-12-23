import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AdaptedNeighbourhoods
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ClosedImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CompatiblePoints

/-!
# Covectors of crystals on a product with a smooth scheme, given by modifications on a closed part

Let a closed subscheme `S` of a smooth scheme `T` map to the scheme of types of modifications.  The
characteristic covectors of the direct image to `T` of a crystal given by modifications come from
those of the crystal that is modified.

## Main results

* `SatakeTheory.Transforms.exists_forall_isCompatiblePoint`: the statement.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory Opposite
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open AlgebraicGeometry (Spec Scheme IsClosedImmersion IsOpenImmersion IsSeparated
  LocallyOfFiniteType QuasiCompact algSpec)
open CategoryTheory.Limits (IsZero)
open LanglandsTheory.Kashiwara (cutOut_pointsLandingIn)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

section Support

variable {Q Q' : Over (Spec (.of k))}

theorem support_schemeMap (φ : Q ⟶ Q') (q : (schemePoints Q).obj) :
    support ((schemeMap φ).obj q) = φ.left '' support q :=
  Set.range_comp φ.left q.2.left

/-- The support of a point over a larger algebra. -/
theorem support_subset_of_hom {q q' : (schemePoints Q).obj} (f : q ⟶ q') :
    support q' ⊆ support q :=
  DerivedGeometry.ClosedSupport.pointRange_subset f

/-- The support of a point with values in a field is not empty. -/
theorem support_nonempty {q : (schemePoints Q).obj} (h : IsField ((schemePoints Q).p.obj q)) :
    (support q).Nonempty :=
  have : Nontrivial q.1 := h.nontrivial
  ⟨_, (Classical.arbitrary (PrimeSpectrum q.1)), rfl⟩

theorem image_range_left {X Y W : Over (Spec (.of k))} (φ : X ⟶ Y) (ψ : Y ⟶ W) :
    ψ.left '' Set.range φ.left = Set.range (φ ≫ ψ).left :=
  (Set.range_comp ψ.left φ.left).symm

theorem support_schemePoint {R : CommAlgCat.{u} k} (q : (algSpec (.of k)).obj (op R) ⟶ Q) :
    support (schemePoint q) = Set.range q.left := rfl

/-- The support of an image that receives a map from a point over a map of algebras. -/
theorem support_obj_subset {P : ClassicalPrestack k}
    (τ : P.toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory) {a : P.obj} {R F : CommAlgCat.{u} k}
    {u : (algSpec (.of k)).obj (op R) ⟶ Q} (n : schemePoint u ⟶ τ.obj a) {ρ : R ⟶ F}
    {ψ : F ⟶ P.p.obj a} (h : imageMap τ n = ρ ≫ ψ) :
    support (τ.obj a) ⊆ support (schemePoint ((algSpec (.of k)).map ρ.op ≫ u)) := by
  let l : schemePoint u ⟶ schemePoint ((algSpec (.of k)).map ρ.op ≫ u) := ⟨ρ, rfl⟩
  obtain ⟨b, -⟩ := (schemePoints Q).exists_factor l n (ψ ≫ eqToHom (τ.w_obj a).symm) (by
    have h₁ := congrArg (· ≫ eqToHom (τ.w_obj a).symm) h
    exact ((Category.assoc _ _ _).trans ((congrArg ((schemePoints Q).p.map n ≫ ·)
      (eqToHom_trans _ _)).trans (Category.comp_id _))).symm.trans
        (h₁.trans (Category.assoc _ _ _)))
  exact support_subset_of_hom b

end Support

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Γ S T : Over (Spec (.of k))} {E E' E'' B Z : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {N : Crystals B} {P : Crystals E}
  {ν : A →ₐ[k] End N} {π : A →ₐ[k] End P}

omit [IsNoetherianRing A] in
/-- Covectors that are compatible with an extension of a covector are so with this one. -/
theorem IsCompatiblePoint.of_isExtension {W Y : ClassicalPrestack k}
    {p : W.toBasedCategory ⥤ᵇ Z.toBasedCategory} {g : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {q : W.toBasedCategory ⥤ᵇ B.toBasedCategory} {x x' : Z.obj} {m : x ⟶ x'} {ξ : Covector x}
    {ξ' : Covector x'} (hξ : ξ.IsExtension m ξ') {χ : A →ₐ[k] Z.p.obj x} {w : W.obj}
    (h : IsCompatiblePoint p g q ν ((Z.p.map m).hom.comp χ) ξ' w) :
    IsCompatiblePoint p g q ν χ ξ w := by
  obtain ⟨m', hw, hc, hw', η, ⟨ξ₁, hξ₁, h₁⟩, hη⟩ := h
  have hχ : imageCharacter p q ((Z.p.map m).hom.comp χ) m' = imageCharacter p q χ (m ≫ m') := by
    simp [imageCharacter, pointCharacter, AlgHom.comp_assoc]
  exact ⟨m ≫ m', hw, hc, hw', η, ⟨ξ₁, hξ.comp hξ₁, h₁⟩, hχ ▸ hη⟩

variable (hE : IsProduct s t) (hB : B.HasFibreProducts)
    (hB' : HasCharts B) (hZ : Z.HasFibreProducts) [AlgebraicGeometry.Smooth T.hom]
    [IsSeparated T.hom] [QuasiCompact T.hom] {i : S ⟶ T}
    [IsClosedImmersion i.left] {g : S ⟶ Γ} {s' : E'.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t' : E'.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory} (hE' : IsProduct s' t')
    {s'' : E''.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t'' : E''.toBasedCategory ⥤ᵇ (schemePoints S).toBasedCategory} (hE'' : IsProduct s'' t'')
    {f : E''.toBasedCategory ⥤ᵇ E'.toBasedCategory} (hf : f.comp s' = s'')
    (hf' : f.comp t' = t''.comp (schemeMap i)) {f' : E''.toBasedCategory ⥤ᵇ E.toBasedCategory}
    (hg : f'.comp s = s'') (hg' : f'.comp t = t''.comp (schemeMap g))
    {L : Crystals (schemePoints S)} {G : Crystals E'} {γ : A →ₐ[k] End G}
    (hG : IsPushed f (tensorAction ((Crystals.pull t'').obj L) (mapAction (Crystals.pull f') π)) γ)
    {x : Z.obj} (hx' : Crystals.HasChartAt x) {χ : A →ₐ[k] Z.p.obj x}
    {ξ : Covector x} {e : E'.obj} (he : IsMet s' t' γ χ ξ e)

include hE hB hB' hZ hE' hE'' hf hf' hg hg' hG hx' he

/-- The statement near one point, on an open part of the types. -/
theorem LocalModification.exists_of_isMet {U : Γ.left.Opens}
    {K : Crystals (schemePoints (openPart U))} (M : LocalModification s t ν π U K) {σ : S.left}
    (hσ : support (t'.obj e) = {i.left σ}) {Q : Over (Spec (.of k))} (j : Q ⟶ openPart U)
    [IsOpenImmersion j.left] (hj : g.left σ ∈ Set.range (j ≫ openPartι U).left) :
    ¬ IsZero ((Crystals.pull (schemeMap j)).obj K) ∧ ∃ w : M.points.obj,
      IsCompatiblePoint M.base M.kind M.result ν χ ξ w ∧
        support (t.obj (M.inclusion.obj (M.forget.obj w))) = {g.left σ} := by
  obtain ⟨m₀, hF, hF', ξ', η, hξ', hchar⟩ := he
  obtain ⟨z, hz, hzs, ⟨gz⟩⟩ := hx'
  have ht : IsField ((schemePoints T).p.obj (t'.obj e)) :=
    MulEquiv.isField hF (algebraIso t' e).toMulEquiv
  have : IsOpenImmersion (j ≫ openPartι U).left := inferInstanceAs (IsOpenImmersion (j.left ≫ U.ι))
  obtain ⟨R, r, I, r', u, ρ, hR, hr, hI, hu, hρ, hρσ⟩ :=
    exists_adapted_neighbourhood i g (j ≫ openPartι U) ht (t'.obj e).2 hσ hj
  let mI : R ⟶ .of k (R ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  let n : schemePoint r ⟶ t'.obj e := ⟨mI ≫ ρ, by
    refine Eq.trans ?_ hρ
    rw [hI.w]
    exact (congrArg (· ≫ r) ((algSpec (.of k)).map_comp ρ.op mI.op)).trans (Category.assoc _ _ _)⟩
  obtain ⟨ê, mê, nê, hmê, hnê⟩ := M.isProduct.exists_point (s'.obj e) (y := schemePoint (u ≫ j))
    (ρ ≫ eqToHom ((t'.w_obj e).trans (s'.w_obj e).symm))
  have hx : IsField (Z.p.obj (s'.obj e)) := MulEquiv.isField hF (algebraIso s' e).toMulEquiv
  have hê : IsField (M.part.p.obj ê) := MulEquiv.isField hx
    (CommAlgCat.algEquivOfIso (asIso (imageMap (M.inclusion.comp s) mê))).symm.toMulEquiv
  have hn : mI ≫ imageMap M.type nê =
      imageMap t' n ≫ eqToHom (s'.w_obj e).symm ≫ imageMap (M.inclusion.comp s) mê := by
    have h₁ : imageMap t' n ≫ eqToHom (s'.w_obj e).symm =
        mI ≫ ρ ≫ eqToHom ((t'.w_obj e).trans (s'.w_obj e).symm) :=
      (Category.assoc _ _ _).trans ((congrArg ((mI ≫ ρ) ≫ ·) (eqToHom_trans _ _)).trans
        (Category.assoc _ _ _))
    exact (congrArg (mI ≫ ·) hnê).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ imageMap (M.inclusion.comp s) mê) h₁.symm).trans (Category.assoc _ _ _)))
  obtain ⟨hK, w, hw, ⟨a⟩⟩ := M.exists_isCompatiblePoint hE hB hB' hZ hE' hE'' hf hf' hg hg' hG hI
    (u := u ≫ j) ((Category.assoc _ _ _).trans hu) hF n hê mê nê hn hz (gz ≫ m₀) hchar
  refine ⟨fun hK' => hK ?_, w, hw.of_isExtension hξ', ?_⟩
  · rw [← schemeMap_comp, Crystals.pull_comp]
    exact (Crystals.pull (schemeMap u)).map_isZero hK'
  · have h₁ := support_obj_subset M.type nê (hnê.trans (Category.assoc _ _ _))
    have h₂ : support (t.obj (M.inclusion.obj ê)) ⊆ {g.left σ} := by
      have h₃ : t.obj (M.inclusion.obj ê) = (schemeMap (openPartι U)).obj (M.type.obj ê) :=
        Functor.congr_obj (congrArg BasedFunctor.toFunctor M.inclusion_comp) ê
      rw [h₃, support_schemeMap]
      refine (Set.image_mono h₁).trans ?_
      have h₄ : ((algSpec (.of k)).map ρ.op ≫ u ≫ j) ≫ openPartι U =
          ((algSpec (.of k)).map ρ.op ≫ r') ≫ g := by
        rw [Category.assoc, Category.assoc, Category.assoc, hu]
      rw [support_schemePoint, image_range_left, h₄, ← image_range_left, hρσ, Set.image_singleton]
    obtain ⟨-, hw', -⟩ := hw
    have hw₁ : IsField (M.points.p.obj w) :=
      MulEquiv.isField hw' (algebraIso M.result w).symm.toMulEquiv
    exact (support_nonempty (MulEquiv.isField hw₁ (algebraIso
      (M.forget.comp (M.inclusion.comp t)) w).toMulEquiv)).subset_singleton_iff.1
        ((support_subset_of_hom (t.map (M.inclusion.map a))).trans h₂)

omit hE hB hB' hZ hE' hE'' hf hg hg' hx' in
/-- A point where a covector comes from the product lies on the closed part. -/
theorem exists_support_eq : ∃ σ, support (t'.obj e) = {i.left σ} := by
  obtain ⟨m₀, hF, hF', ξ', η, hξ', hchar⟩ := he
  have ht : IsField ((schemePoints T).p.obj (t'.obj e)) :=
    MulEquiv.isField hF (algebraIso t' e).toMulEquiv
  obtain ⟨τ, hτ⟩ : ∃ τ, support (t'.obj e) = {τ} := by
    let _ : Field (t'.obj e).1 := ht.toField
    exact ⟨_, Set.range_unique (ι := PrimeSpectrum (t'.obj e).1)⟩
  by_cases h : τ ∈ Set.range i.left
  · obtain ⟨σ, rfl⟩ := h
    exact ⟨σ, hτ⟩
  · have hO : IsOpen (Set.range i.left)ᶜ := i.left.isClosedEmbedding.isClosed_range.isOpen_compl
    refine (hG.isDirectImage.not_isCharacteristic (cutOut_pointsLandingIn t' hO)
      (fun f h => ?_) (fun f h => ?_) (fun y => ?_) ?_ hF hchar).elim
    · exact (support_subset_of_hom (t'.map f)).trans h
    · exact (support_subset_of_hom (t'.map f)).trans h
    · have h₁ : t'.obj (f.obj y) = (schemeMap i).obj (t''.obj y) :=
        Functor.congr_obj (congrArg BasedFunctor.toFunctor hf') y
      have h₂ : support (t'.obj (f.obj y)) ⊆ (Set.range i.left)ᶜᶜ := by
        rw [h₁, support_schemeMap, compl_compl]
        exact Set.image_subset_range _ _
      exact h₂
    · exact hτ.le.trans (Set.singleton_subset_iff.2 h)

variable (i g) in
/-- **Covectors on a product with a smooth scheme** of crystals that are given by modifications on a
closed part. -/
theorem exists_forall_isCompatiblePoint :
    ∃ σ : S.left, support (t'.obj e) = {i.left σ} ∧
      ∀ {U : Γ.left.Opens} {K : Crystals (schemePoints (openPart U))}
        (M : LocalModification s t ν π U K), g.left σ ∈ U →
          (∃ w : M.points.obj, IsCompatiblePoint M.base M.kind M.result ν χ ξ w ∧
            support (t.obj (M.inclusion.obj (M.forget.obj w))) = {g.left σ}) ∧
          ∀ V : (openPart U).left.Opens, IsZero ((openPull V).obj K) →
            ∀ u ∈ V, U.ι u ≠ g.left σ := by
  obtain ⟨σ, hσ⟩ := exists_support_eq hf' hG he
  refine ⟨σ, hσ, fun {U K} M hU => ⟨?_, fun V hV u hu h => ?_⟩⟩
  · have : IsOpenImmersion (Over.Hom.left (𝟙 (openPart U))) :=
      inferInstanceAs (IsOpenImmersion (𝟙 _))
    exact (M.exists_of_isMet hE hB hB' hZ hE' hE'' hf hf' hg hg' hG hx' he hσ (𝟙 (openPart U)) (by
      rw [Category.id_comp]
      exact ⟨⟨_, hU⟩, rfl⟩)).2
  · have : IsOpenImmersion (openPartι V).left := inferInstanceAs (IsOpenImmersion V.ι)
    exact (M.exists_of_isMet hE hB hB' hZ hE' hE'' hf hf' hg hg' hG hx' he hσ (openPartι V)
      ⟨⟨u, hu⟩, h⟩).1 hV

end SatakeTheory.Transforms

end
