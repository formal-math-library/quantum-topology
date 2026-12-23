import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.EtaleChow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.BirationalImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CoverHits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModificationHits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.TwistedModifications

/-!
# The lower bound for characteristic covectors of direct images of modified crystals

A crystal `P` on the product of a prestack `Z` and a proper scheme `Γ` may be given, locally on `Γ`,
by a crystal on `Γ` and the inverse image of a crystal `N` on another prestack under modifications
of the points of `Z`.  If the compatible points of a covector lie over finitely many general points
of `Γ` and all modifications of one type have characteristic covectors with the same pullback, then
the covector is characteristic for the direct image of `P` on `Z`.

## Main results

* `SatakeTheory.Transforms.exists_forall_isCharacteristic`: the statement.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open scoped AlgebraicGeometry
open AlgebraicGeometry (Spec Scheme IsClosedImmersion IsIntegral IsOpenImmersion IsProper Etale
  Smooth SmoothOfRelativeDimension morphismRestrict_base_coe morphismRestrict_ι_assoc)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {Γ : Over (Spec (.of k))}

section OpenParts

variable {O : Γ.left.Opens}

/-- Inverse images along maps into an open part. -/
theorem exists_pull_eq {S : Over (Spec (.of k))} (φ : S ⟶ Γ) (h : Set.range φ.left ⊆ O) :
    ∃ ψ : S ⟶ openPart O, Crystals.pull (schemeMap φ) =
      openPull O ⋙ Crystals.pull (schemeMap ψ) := by
  have : IsOpenImmersion (openPartι O).left := inferInstanceAs (IsOpenImmersion O.ι)
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_range_subset (openPartι O) φ
    (h.trans_eq (Scheme.Opens.range_ι O).symm)
  exact ⟨ψ, by rw [← Crystals.pull_comp, schemeMap_comp, hψ]⟩

/-- Retracts over an open part restrict to smaller ones. -/
theorem nonempty_retract_of_le {O' : Γ.left.Opens} (h : O' ≤ O) {K : Crystals (schemePoints Γ)}
    {d : ℤ} (r : Retract ((𝟙_ (Crystals _))⟦d⟧) ((openPull O).obj K)) :
    Nonempty (Retract ((𝟙_ (Crystals _))⟦d⟧) ((openPull O').obj K)) := by
  obtain ⟨ψ, hψ⟩ := exists_pull_eq (O := O) (openPartι O')
    ((Scheme.Opens.range_ι O').trans_subset h)
  let F := Crystals.pull (schemeMap ψ)
  have e : (𝟙_ (Crystals _))⟦d⟧ ≅ F.obj ((𝟙_ (Crystals _))⟦d⟧) :=
    (shiftFunctor _ d).mapIso (Functor.Monoidal.εIso F) ≪≫ ((F.commShiftIso d).app _).symm
  rw [openPull, hψ]
  exact ⟨(Retract.ofIso e).trans (r.map F)⟩

/-- Tensor products with a crystal that vanishes on an open part. -/
theorem isZero_openPull_tensor {L : Crystals (schemePoints Γ)} (hL : IsZero ((openPull O).obj L))
    (U : Γ.left.Opens) (K : Crystals (schemePoints (openPart U))) :
    IsZero ((openPull (U.ι ⁻¹ᵁ O)).obj ((openPull U).obj L ⊗ K)) := by
  obtain ⟨ψ, hψ⟩ := exists_pull_eq (O := O) (openPartι (U.ι ⁻¹ᵁ O) ≫ openPartι U) (by
    rintro _ ⟨u, rfl⟩
    exact u.2)
  rw [← schemeMap_comp, Crystals.pull_comp] at hψ
  exact ((tensorRight _).map_isZero (((Crystals.pull (schemeMap ψ)).map_isZero hL).of_iso
    (eqToIso (Functor.congr_obj hψ L)))).of_iso (Functor.Monoidal.μIso (openPull _) _ _).symm

end OpenParts

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [IsProper Γ.hom] {ι : Type*} {U : ι → Γ.left.Opens} (hU : ∀ γ, ∃ i, γ ∈ U i)
  {K : ∀ i, Crystals (schemePoints (openPart (U i)))}

section Covers

variable {T T' : Scheme.{u}} {p : T ⟶ Spec (.of k)} {p' : T' ⟶ Spec (.of k)} [Smooth p] [IsProper p]
  [Smooth p'] [IsProper p'] {S : Over (Spec (.of k))} (g : S ⟶ Γ)
  (i : S ⟶ Over.mk (pullback.fst p p' ≫ p)) [IsProper g.left] [IsClosedImmersion i.left]
  {O : Γ.left.Opens} [IsIso (g.left ∣_ O)]
  (hO : Etale ((g.left ⁻¹ᵁ O).ι ≫ i.left ≫ pullback.fst p p'))

include hU hO

/-- **The lower bound for covers**: covectors of the tensor product with the direct image of the
structure sheaf of a scheme that is closed in a product with two factors and étale over the first of
them on an open set. -/
theorem isCharacteristic_of_isHit (hp : HasLowerBound k (Over.mk p))
    (hp' : HasUpperBound k (Over.mk p')) {Z E B : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory} (hE : IsProduct s t)
    {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {N : Crystals B}
    {ν : A →ₐ[k] End N} {P : Crystals E} {π : A →ₐ[k] End P}
    (M : ∀ i, LocalModification s t ν π (U i) (K i)) (hB : B.HasFibreProducts) (hB' : HasCharts B)
    (hZ : Z.HasFibreProducts) {L : Crystals (schemePoints Γ)}
    (hL : IsDirectImage (schemeMap g) (𝟙_ _) L) {V : Crystals Z} {β : A →ₐ[k] End V}
    (hV : IsPushed s (tensorAction ((Crystals.pull t).obj L) π) β) {x : Z.obj}
    (hx : IsField (Z.p.obj x)) (hx' : Crystals.HasChartAt x) [IsDomain (Z.p.obj x)]
    {χ : A →ₐ[k] Z.p.obj x} {ξ : Covector x} {F : Set Γ.left} (hF : F.Finite) (hF' : F ⊆ O)
    (h : ∀ i w, IsCompatiblePoint (M i).base (M i).kind (M i).result ν χ ξ w →
      support (t.obj ((M i).inclusion.obj ((M i).forget.obj w))) ⊆ F) {e : E.obj}
    (he : support (t.obj e) ⊆ O) (h' : IsHit s π χ ξ e) : Crystals.IsCharacteristic β χ ξ := by
  let q := prodFst p p'
  let s₁ := fiberProductFst Z.toFinal (schemePoints (Over.mk p)).toFinal
  let t₁ := fiberProductSnd Z.toFinal (schemePoints (Over.mk p)).toFinal
  have h₁ : IsProduct s₁ t₁ := isProduct_prod Z _
  let s₂ := fiberProductFst Z.toFinal (schemePoints (Over.mk (pullback.fst p p' ≫ p))).toFinal
  let t₂ := fiberProductSnd Z.toFinal (schemePoints (Over.mk (pullback.fst p p' ≫ p))).toFinal
  have h₂ : IsProduct s₂ t₂ := isProduct_prod Z _
  let s₃ := fiberProductFst Z.toFinal (schemePoints S).toFinal
  let t₃ := fiberProductSnd Z.toFinal (schemePoints S).toFinal
  have h₃ : IsProduct s₃ t₃ := isProduct_prod Z _
  obtain ⟨a, ha, ha'⟩ := h₁.exists_lift s₂ (t₂.comp (schemeMap q))
  obtain ⟨f, hf, hf'⟩ := h₂.exists_lift s₃ (t₃.comp (schemeMap i))
  obtain ⟨f', hg, hg'⟩ := hE.exists_lift s₃ (t₃.comp (schemeMap g))
  have : IsProper (Over.mk p).hom := ‹IsProper p›
  have : Smooth (Over.mk p).hom := ‹Smooth p›
  have : IsProper (Over.mk p').hom := ‹IsProper p'›
  have : IsProper (Over.mk (pullback.fst p p' ≫ p)).hom :=
    inferInstanceAs (IsProper (pullback.fst p p' ≫ p))
  have : Smooth (Over.mk (pullback.fst p p' ≫ p)).hom :=
    inferInstanceAs (Smooth (pullback.fst p p' ≫ p))
  have : IsProper q.left := inferInstanceAs (IsProper (pullback.fst p p'))
  have : IsProper (i ≫ q).left := inferInstanceAs (IsProper (i.left ≫ q.left))
  obtain ⟨G, δ, hG, hδ⟩ := exists_isPushed_isPushed hE h₂ h₃ g i hf hf' hg hg' hL hV
  obtain ⟨G', δ', hG'⟩ := ((hasDirectImages_schemeMap q).of_isCartesian
    (IsPullback.flip (h₁.isCartesian h₂ ha ha'))).exists_isPushed δ
  rw [← ha] at hδ
  refine hp s₁ t₁ h₁ hZ (hG'.of_comp hδ) hx hx' ((i ≫ q).left '' (g.left ⁻¹' F)) ?_
    (fun K' e' he' => ?_) ?_
  · -- the cover has one point over each point of the open set
    refine (hF.preimage fun σ hσ σ' hσ' hσσ' => congrArg Subtype.val
      ((g.left ∣_ O).isOpenEmbedding.injective (a₁ := ⟨σ, hF' hσ⟩) (a₂ := ⟨σ', hF' hσ'⟩)
        (Subtype.ext ?_))).image _
    exact (morphismRestrict_base_coe g.left O ⟨σ, _⟩).trans
      (hσσ'.trans (morphismRestrict_base_coe g.left O ⟨σ', _⟩).symm)
  · -- the covector is met at the images of these points only
    obtain ⟨K₂, e₂, m, h₄⟩ := hp'.exists_isMet hasDirectImages_toFinal h₂ h₁ hZ ha ha' hG' hx' he'
    obtain ⟨σ, hσ, h₅⟩ := exists_forall_isCompatiblePoint hE hB hB' hZ i g h₂ h₃ hf hf' hg hg'
      (hG.tensor_schemeMap h₂ h₃ i hf hf' K₂) hx' h₄
    obtain ⟨j, hj⟩ := hU (g.left σ)
    obtain ⟨⟨w, hw, hw'⟩, -⟩ := h₅ (M j) hj
    obtain ⟨_, h₆, -⟩ := he'
    obtain ⟨_, h₇, -⟩ := h₄
    refine (support_subset (t₁.map m) (isField_map t₁ h₆)
      (isField_map t₁ (isField_map a h₇))).trans ?_
    have h₈ : support (t₁.obj (a.obj e₂)) = q.left '' support (t₂.obj e₂) :=
      (congrArg support (Functor.congr_obj (congrArg BasedFunctor.toFunctor ha') e₂)).trans
        (support_schemeMap _ _)
    rw [h₈, hσ]
    rintro _ ⟨_, rfl, rfl⟩
    exact ⟨σ, h j w hw (hw'.ge rfl), rfl⟩
  · -- the covector is hit
    refine ((hG.comp hG').of_actionIso (actionIso_tensor_unit _ t₃).symm (.refl δ')).exists_isHit hE
      h₁ h₃ g (i ≫ q) hO ((congrArg f.comp ha).trans hf) ?_ hg hg' hZ hx' he h'
    rw [← schemeMap_comp]
    exact (congrArg f.comp ha').trans (congrArg (·.comp (schemeMap q)) hf')

end Covers

include hU

/-- **The lower bound**: if a shifted structure sheaf is a retract of the crystal on the proper
scheme near some point, there is an open set such that a covector is characteristic for the direct
image if its compatible points lie over finitely many points of the set and all modifications over
one point have, over larger fields, characteristic covectors with the same pullback. -/
theorem exists_forall_isCharacteristic [IsAlgClosed k] [IsIntegral Γ.left] (i : ι)
    (hK : ∃ (O : (openPart (U i)).left.Opens) (_ : Nonempty O) (n : ℤ),
      Nonempty (Retract ((𝟙_ (Crystals _))⟦n⟧) ((openPull O).obj (K i)))) :
    ∃ O : Γ.left.Opens, (O : Set Γ.left).Nonempty ∧ ∀ {Z E B : ClassicalPrestack k}
      {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
      {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory} (_ : IsProduct s t)
      {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {N : Crystals B}
      {ν : A →ₐ[k] End N} {P : Crystals E} {π : A →ₐ[k] End P}
      (M : ∀ i, LocalModification s t ν π (U i) (K i)) (_ : B.HasFibreProducts) (_ : HasCharts B)
      (_ : Z.HasFibreProducts) {V : Crystals Z} {β : A →ₐ[k] End V} (_ : IsPushed s π β) {x : Z.obj}
      (_ : IsField (Z.p.obj x)) (_ : Crystals.HasChartAt x) [IsDomain (Z.p.obj x)]
      {χ : A →ₐ[k] Z.p.obj x} {ξ : Covector x} (S : Set Γ.left) (_ : S.Finite) (_ : S ⊆ O)
      (_ : ∀ i w, IsCompatiblePoint (M i).base (M i).kind (M i).result ν χ ξ w →
        support (t.obj ((M i).inclusion.obj ((M i).forget.obj w))) ⊆ S) {e : (M i).part.obj}
      (m : x ⟶ s.obj ((M i).inclusion.obj e)) (_ : IsField ((M i).part.p.obj e))
      (_ : ∀ (w : (M i).points.obj) (n : e ⟶ (M i).forget.obj w), IsField ((M i).points.p.obj w) →
        ∃ (v : (M i).points.obj) (f : w ⟶ v), IsEqualPoint (M i).base (M i).result ν χ ξ
          (m ≫ ((M i).inclusion.comp s).map (n ≫ (M i).forget.map f))),
      Crystals.IsCharacteristic β χ ξ := by
  obtain ⟨O₀, ⟨u⟩, d, ⟨r⟩⟩ := hK
  have : Nonempty ((U i).ι ''ᵁ O₀ : Γ.left.Opens) := ⟨⟨(U i).ι u.1, u.1, u.2, rfl⟩⟩
  obtain ⟨T, T', p, p', S, g, j, O, ⟨_, _, -, hp⟩, ⟨_, _, hp', -⟩, _, _, hO, hO', _, hg⟩ :=
    exists_chow_etale (fun Q q => Smooth q ∧ IsProper q ∧ HasUpperBound k (Over.mk q) ∧
        HasLowerBound k (Over.mk q))
      ⟨inferInstance, inferInstance, hasUpperBound_point, hasLowerBound_point⟩
      ⟨SmoothOfRelativeDimension.smooth 1 _, inferInstance, hasUpperBound_projectiveLine,
        hasLowerBound_projectiveLine⟩
      (fun Q R q r ⟨_, _, hq, hq'⟩ ⟨_, _, hr, hr'⟩ => ⟨inferInstance, inferInstance,
        have : IsProper (Over.mk r).hom := ‹IsProper r›
        ⟨hq.prod hasDirectImages_toFinal hr, .prod hasDirectImages_toFinal hr hq' hr'⟩⟩)
      ((U i).ι ''ᵁ O₀)
  refine ⟨O, Set.nonempty_coe_sort.1 hO', ?_⟩
  intro Z E B s t hE A _ _ _ N ν P π M hB hB' hZ V β hV x hx hx' _ χ ξ F hF hF' h e m he hw
  have : Smooth (O.ι ≫ Γ.hom) := by
    have h₁ : O.ι ≫ Γ.hom =
        inv (g.left ∣_ O) ≫ ((g.left ⁻¹ᵁ O).ι ≫ j.left ≫ pullback.fst p p') ≫ p := by
      rw [IsIso.eq_inv_comp, morphismRestrict_ι_assoc, Over.w, ← Over.w j, Category.assoc,
        Category.assoc]
      rfl
    rw [h₁]
    infer_instance
  obtain ⟨e', he', h₁⟩ := (M i).exists_isHit hE hB hB' hZ O d (nonempty_retract_of_le
    (((U i).ι.preimage_mono hO).trans_eq ((U i).ι.preimage_image_eq O₀)) r) hx hx'
      (fun w hw => (h i w hw).trans hF') m he hw
  have hd := hE.hasDirectImages hasDirectImages_toFinal
  obtain ⟨N', L, a, b, c, hT, hL, hN'⟩ := exists_triangle_of_isIso g O
  obtain ⟨V₁, β₁, hV₁⟩ := hd.exists_isPushed (tensorAction ((Crystals.pull t).obj N') π)
  obtain ⟨V₂, β₂, hV₂⟩ := hd.exists_isPushed (tensorAction ((Crystals.pull t).obj L) π)
  refine (IsPushed.isCharacteristic_of_distinguished hd ((tensorRight P).map_distinguished _
    ((Crystals.pull t).map_distinguished _ hT))
      (fun a => whisker_exchange ((Crystals.pull t).map _) (π a))
      (fun a => whisker_exchange ((Crystals.pull t).map _) (π a)) hV₁ hV₂
        (hV.of_actionIso (actionIso_tensor_unit π t) (.refl β))
        (isCharacteristic_of_isHit hU g j hg hp hp' hE M hB hB' hZ hL hV₂ hx hx' hF hF' h he'
          h₁)).resolve_left fun h₂ => ?_
  -- the rest has no compatible points over the open set
  obtain ⟨l, w, hw, hw'⟩ := exists_isCompatible hU hE (fun j => (M j).tensor N') hB hB' hZ hV₁ hx h₂
  exact hw' ((U l).ι ⁻¹ᵁ O) (isZero_openPull_tensor hN' _ _) fun u hu => hF' (h l w hw
    (((M l).support_inclusion _).ge ⟨u, hu, rfl⟩))

end SatakeTheory.Transforms

end
