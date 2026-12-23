import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ActionIsomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineMaps

/-!
# Crystals given by modifications on a closed part, on a chart

Let a closed subscheme `S` of a scheme `T` map to the scheme of types of modifications.  On a chart
of the product with `T` the direct image of a crystal given by modifications is the product of the
inverse image of a crystal on an affine scheme over `T` with that of the crystal that is modified.

## Main results

* `SatakeTheory.Transforms.LocalModification.exists_actionIso`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint Opposite
open AlgebraicGeometry (Spec Scheme IsClosedImmersion IsSeparated LocallyOfFiniteType QuasiCompact
  algSpec)
open CategoryTheory.Limits (IsZero)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

/-- **Base changes of maps of products.** -/
theorem isCartesian_of_comp {D D' E E' X Y Y' : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hE : IsProduct s t) {s' : E'.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t' : E'.toBasedCategory ⥤ᵇ Y'.toBasedCategory} (hE' : IsProduct s' t')
    {f : E'.toBasedCategory ⥤ᵇ E.toBasedCategory} {i : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hf : f.comp s = s') (hf' : f.comp t = t'.comp i) {H : D'.toBasedCategory ⥤ᵇ E'.toBasedCategory}
    {p : D'.toBasedCategory ⥤ᵇ D.toBasedCategory} {F : D.toBasedCategory ⥤ᵇ E.toBasedCategory}
    (hH : H.comp f = p.comp F) (h : IsCartesian (H.comp t') p i (F.comp t)) : IsCartesian H p f F :=
  IsPullback.of_right (h₁₂ := ClassicalPrestack.pointsMap t')
    (h₂₂ := ClassicalPrestack.pointsMap t) h (congrArg ClassicalPrestack.pointsMap hH)
    (hE.isCartesian hE' hf hf').flip

/-- The direct image of zero is zero. -/
theorem IsDirectImage.isZero [CharZero k] {X Y : ClassicalPrestack k}
    {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {M : Crystals X} {V : Crystals Y}
    (h : IsDirectImage f M V) (hM : IsZero M) : IsZero V := by
  obtain ⟨η, hη⟩ := h
  exact (Limits.IsZero.iff_id_eq_zero V).2 ((hη V).1 (hM.eq_of_src _ _))

variable [CharZero k] {Γ S T : Over (Spec (.of k))}
  {E E' E'' B Z : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory}
  {A : Type u} [CommRing A] [Algebra k A] {N : Crystals B} {P : Crystals E}
  {ν : A →ₐ[k] End N} {π : A →ₐ[k] End P}

/-- **The crystal on a chart** of the product with a smooth scheme is a product. -/
theorem LocalModification.exists_actionIso (hE : IsProduct s t)
    [IsSeparated T.hom] [QuasiCompact T.hom] [LocallyOfFiniteType T.hom] {i : S ⟶ T}
    [IsClosedImmersion i.left] {g : S ⟶ Γ} {s' : E'.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t' : E'.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory} (hE' : IsProduct s' t')
    {s'' : E''.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t'' : E''.toBasedCategory ⥤ᵇ (schemePoints S).toBasedCategory} (hE'' : IsProduct s'' t'')
    {f : E''.toBasedCategory ⥤ᵇ E'.toBasedCategory} (hf : f.comp s' = s'')
    (hf' : f.comp t' = t''.comp (schemeMap i)) {f' : E''.toBasedCategory ⥤ᵇ E.toBasedCategory}
    (hg : f'.comp s = s'') (hg' : f'.comp t = t''.comp (schemeMap g))
    {L : Crystals (schemePoints S)} {G : Crystals E'} {γ : A →ₐ[k] End G}
    (hG : IsPushed f (tensorAction ((Crystals.pull t'').obj L) (mapAction (Crystals.pull f') π)) γ)
    {U : Γ.left.Opens} {K : Crystals (schemePoints (openPart U))}
    (M : LocalModification s t ν π U K)
    {R R' : CommAlgCat.{u} k} {κ : R ⟶ R'} {r : (algSpec (.of k)).obj (op R) ⟶ T}
    {r' : (algSpec (.of k)).obj (op R') ⟶ S} (hr : IsPullback r' ((algSpec (.of k)).map κ.op) i r)
    {u : (algSpec (.of k)).obj (op R') ⟶ openPart U} (hu : u ≫ openPartι U = r' ≫ g)
    {z : Z.obj} {b : B.obj} {w : M.points.obj} {m : z ⟶ M.base.obj w}
    {n : schemePoint u ⟶ M.kind.obj w} {l : b ⟶ M.result.obj w}
    (hP : ActionIso (mapAction (atPoint M.forget w) (mapAction (Crystals.pull M.inclusion) π))
      (tensorAction ((atPoint M.kind w).obj K) (mapAction (atPoint M.result w) ν)))
    {C C' : CommAlgCat.{u} k} {φ : R ⟶ C} {φ' : Z.p.obj z ⟶ C} {ψ : B.p.obj b ⟶ C} {p : C ⟶ C'}
    {σ : R' ⟶ C'} (hC : IsPushout φ κ p σ) {ω : M.points.p.obj w ⟶ C'}
    (hn : imageMap M.kind n ≫ ω = σ) (hm : imageMap M.base m ≫ ω = φ' ≫ p)
    (hl : imageMap M.result l ≫ ω = ψ ≫ p)
    {F : (affinePoints C).toBasedCategory ⥤ᵇ E'.toBasedCategory}
    (hF : F.comp s' = (affineMap φ').comp (pointPrestack z))
    (hF' : F.comp t' = schemeMap ((algSpec (.of k)).map φ.op ≫ r)) :
    ∃ V : Crystals (affinePoints R), (IsZero ((Crystals.pull (schemeMap u)).obj K) → IsZero V) ∧
      ActionIso (mapAction (Crystals.pull F) γ) (tensorAction ((Crystals.pull (affineMap φ)).obj V)
        (mapAction (Crystals.pull ((affineMap ψ).comp (pointPrestack b))) ν)) := by
  have hi : HasDirectImages (schemeMap i) := hasDirectImages_schemeMap i
  have hf₁ : HasDirectImages f := hi.of_isCartesian (hE'.isCartesian hE'' hf hf').flip
  have sq₀ := isPullback_algSpec hC
  have sq₁ := isCartesian_schemeMap sq₀
  have sq₂ := sq₀.paste_horiz hr
  -- the square over the chart
  obtain ⟨H, hHs, hHt⟩ := hE''.exists_lift
    ((affineMap p).comp ((affineMap φ').comp (pointPrestack z)))
    (schemeMap ((algSpec (.of k)).map σ.op ≫ r'))
  have hH : H.comp f = (affineMap p).comp F := by
    refine hE'.hom_ext ?_ ?_
    · change H.comp (f.comp s') = (affineMap p).comp (F.comp s')
      rw [hf, hF, hHs]
    · change H.comp (f.comp t') = (affineMap p).comp (F.comp t')
      rw [hf', hF']
      change (H.comp t'').comp (schemeMap i) = _
      rw [hHt, schemeMap_comp, schemeMap_comp, sq₂.w]
  have sq : IsCartesian H (affineMap p) f F := isCartesian_of_comp hE' hE'' hf hf' hH (by
    rw [hHt, hF']
    exact isCartesian_schemeMap sq₂)
  have hG' := hG.baseChange hf₁ sq
  -- the map to the part over the open set
  obtain ⟨H₁, hHs₁, hHt₁⟩ := M.isProduct.exists_lift
    ((affineMap p).comp ((affineMap φ').comp (pointPrestack z)))
    (schemeMap ((algSpec (.of k)).map σ.op ≫ u))
  have hH₁ : H₁.comp M.inclusion = H.comp f' := by
    refine hE.hom_ext ?_ ?_
    · change H₁.comp (M.inclusion.comp s) = H.comp (f'.comp s)
      rw [hHs₁, hg, hHs]
    · change H₁.comp (M.inclusion.comp t) = H.comp (f'.comp t)
      rw [M.inclusion_comp, hg']
      change (H₁.comp M.type).comp (schemeMap (openPartι U)) = (H.comp t'').comp (schemeMap g)
      rw [hHt, hHt₁, schemeMap_comp, schemeMap_comp, Category.assoc, Category.assoc, hu]
  -- the universal point comes from the point with a modification
  obtain ⟨mz, hmz⟩ : ∃ mz : M.base.obj w ⟶ (H₁.comp (M.inclusion.comp s)).obj (universalPoint C'),
      imageMap (H₁.comp (M.inclusion.comp s)) mz = eqToHom (M.base.w_obj w) ≫ ω := by
    obtain ⟨n₀, hn₀⟩ := exists_hom_affineMap z (φ' ≫ p)
    have h₀ : H₁.comp (M.inclusion.comp s) = (affineMap (φ' ≫ p)).comp (pointPrestack z) := by
      rw [← affineMap_comp]
      exact hHs₁
    rw [h₀]
    obtain ⟨m₁, -, h₁⟩ := exists_hom_of_imageMap_eq M.base _ m n₀ (hn₀.trans hm.symm)
    exact ⟨m₁, h₁⟩
  obtain ⟨mt, hmt⟩ : ∃ mt : M.kind.obj w ⟶ (H₁.comp M.type).obj (universalPoint C'),
      imageMap (H₁.comp M.type) mt = eqToHom (M.kind.w_obj w) ≫ ω := by
    obtain ⟨n₀, hn₀⟩ := exists_hom_schemeMap u σ
    rw [hHt₁]
    obtain ⟨m₁, -, h₁⟩ := exists_hom_of_imageMap_eq M.kind _ n n₀ (hn₀.trans hn.symm)
    exact ⟨m₁, h₁⟩
  obtain ⟨m₁, -, -, hm₁⟩ := M.isProduct.exists_hom_obj M.forget H₁ mz mt hmz hmt
  obtain ⟨iP⟩ := nonempty_pull_iso_atPoint H₁ M.forget m₁ hm₁
  obtain ⟨n₀, hn₀⟩ := exists_hom_schemeMap u σ
  obtain ⟨iK⟩ := nonempty_pull_iso_of_hom (schemeMap ((algSpec (.of k)).map σ.op ≫ u)) M.kind n n₀
    (hn₀.trans hn.symm)
  obtain ⟨l₀, hl₀⟩ := exists_hom_affineMap b (ψ ≫ p)
  obtain ⟨iN⟩ := nonempty_pull_iso_of_hom _ M.result l l₀ (hl₀.trans hl.symm)
  -- the source of the direct image
  have eL : (Crystals.pull H).obj ((Crystals.pull t'').obj L) =
      (Crystals.pull (affineMap σ)).obj ((Crystals.pull (schemeMap r')).obj L) := by
    change (Crystals.pull t'' ⋙ Crystals.pull H).obj L =
      (Crystals.pull (schemeMap r') ⋙ Crystals.pull (affineMap σ)).obj L
    rw [← Crystals.pull_comp, ← Crystals.pull_comp, hHt, schemeMap_comp]
  have eK : (Crystals.pull (schemeMap ((algSpec (.of k)).map σ.op ≫ u))).obj K =
      (Crystals.pull (affineMap σ)).obj ((Crystals.pull (schemeMap u)).obj K) := by
    change _ = (Crystals.pull (schemeMap u) ⋙ Crystals.pull (affineMap σ)).obj K
    rw [← Crystals.pull_comp, schemeMap_comp]
  have eP : Crystals.pull f' ⋙ Crystals.pull H = Crystals.pull M.inclusion ⋙ Crystals.pull H₁ := by
    rw [← Crystals.pull_comp, ← Crystals.pull_comp, hH₁]
  have eN : Crystals.pull ((affineMap (ψ ≫ p)).comp (pointPrestack b)) =
      Crystals.pull ((affineMap ψ).comp (pointPrestack b)) ⋙ Crystals.pull (affineMap p) := by
    rw [← Crystals.pull_comp, ← affineMap_comp]
    rfl
  let LR := (Crystals.pull (schemeMap r')).obj L
  let KR := (Crystals.pull (schemeMap u)).obj K
  let νB := mapAction (Crystals.pull ((affineMap ψ).comp (pointPrestack b))) ν
  have h₂ : ActionIso (mapAction (Crystals.pull H) (mapAction (Crystals.pull f') π))
      (mapAction (Crystals.pull H₁) (mapAction (Crystals.pull M.inclusion) π)) :=
    actionIso_of_iso π (eqToIso eP)
  have h₃ : ActionIso (mapAction (Crystals.pull H₁) (mapAction (Crystals.pull M.inclusion) π))
      (mapAction (Crystals.pull (affineMap ω)) (mapAction (atPoint M.forget w)
        (mapAction (Crystals.pull M.inclusion) π))) :=
    actionIso_of_iso _ iP
  have h₄ := (hP.map (Crystals.pull (affineMap ω))).trans (actionIso_pull_tensor (affineMap ω) _ _)
  have h₅ : ActionIso (mapAction (Crystals.pull (affineMap ω)) (mapAction (atPoint M.result w) ν))
      (mapAction (Crystals.pull (affineMap p)) νB) :=
    actionIso_of_iso ν (iN.symm ≪≫ eqToIso eN)
  have h₆ : (Crystals.pull (affineMap ω)).obj ((atPoint M.kind w).obj K) ≅
      (Crystals.pull (affineMap σ)).obj KR := (iK.app K).symm ≪≫ eqToIso eK
  have h₇ := (actionIso_pull_tensor H ((Crystals.pull t'').obj L)
    (mapAction (Crystals.pull f') π)).trans ((ActionIso.tensor (eqToIso eL)
      (h₂.trans (h₃.trans (h₄.trans (ActionIso.tensor h₆ h₅))))).trans
        ((actionIso_tensor_tensor _ _ _).trans (ActionIso.tensor
          (Functor.Monoidal.μIso (Crystals.pull (affineMap σ)) LR KR) (ActionIso.refl _))))
  have hκ : HasDirectImages (affineMap κ) := hi.of_isCartesian (isCartesian_schemeMap hr)
  obtain ⟨V, β, hV⟩ := hκ.exists_isPushed (Algebra.ofId k (End (LR ⊗ KR)))
  exact ⟨V, fun h => hV.isDirectImage.isZero ((tensorLeft LR).map_isZero h),
    (hG'.of_actionIso h₇ (ActionIso.refl _)).actionIso
      (hV.isDirectImage.baseChange_tensor hκ sq₁ νB)⟩

end SatakeTheory.Transforms

end
