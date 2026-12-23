import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.LineBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ChowCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.LocalBound

/-!
# The upper bound for characteristic covectors of direct images of modified crystals

A crystal `P` on the product of a prestack `Z` and a proper scheme `Γ` may be given, locally on `Γ`,
by a crystal on `Γ` and the inverse image of a crystal `N` on another prestack under modifications
of the points of `Z`.  Then the characteristic covectors of the direct image of `P` on `Z` come from
those of `N`.

## Main results

* `SatakeTheory.Transforms.exists_isCompatible`: the statement.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open AlgebraicGeometry (Spec Scheme IsClosedImmersion IsProper IsSeparated LocallyOfFiniteType
  QuasiCompact Smooth SmoothOfRelativeDimension)

namespace SatakeTheory.Transforms

open Crystals

variable {k : Type u} [Field k] [CharZero k]

section Products

variable {Γ S T : Over (Spec (.of k))} [IsSeparated T.hom] [LocallyOfFiniteType T.hom]
  [QuasiCompact T.hom] {E E' E'' Z : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory} (hE : IsProduct s t)
  {s' : E'.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t' : E'.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory} (hE' : IsProduct s' t')
  {s'' : E''.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t'' : E''.toBasedCategory ⥤ᵇ (schemePoints S).toBasedCategory} (hE'' : IsProduct s'' t'')
  (g : S ⟶ Γ) (i : S ⟶ T) [IsProper i.left] {f : E''.toBasedCategory ⥤ᵇ E'.toBasedCategory}
  (hf : f.comp s' = s'') (hf' : f.comp t' = t''.comp (schemeMap i)) {A : Type u} [CommRing A]
  [Algebra k A] {L : Crystals (schemePoints S)}

include hE' hE'' hf hf'

/-- Direct images of tensor products with inverse images from a scheme. -/
theorem IsPushed.tensor_schemeMap {M : Crystals E''} {α : A →ₐ[k] End M} {G : Crystals E'}
    {γ : A →ₐ[k] End G} (hG : IsPushed f (tensorAction ((pull t'').obj L) α) γ)
    (K : Crystals (schemePoints T)) :
    IsPushed f (tensorAction ((pull t'').obj ((pull (schemeMap i)).obj K ⊗ L)) α)
      (tensorAction ((pull t').obj K) γ) := by
  have hp : pull t' ⋙ pull f = pull (schemeMap i) ⋙ pull t'' :=
    (pull_comp _ _).symm.trans ((congrArg pull hf').trans (pull_comp _ _))
  exact (hG.tensor ((hasDirectImages_schemeMap i).of_isCartesian
    (IsPullback.flip (hE'.isCartesian hE'' hf hf'))) ((pull t').obj K)).of_actionIso
      ((actionIso_tensor_tensor _ _ _).trans (.tensor (whiskerRightIso
        (eqToIso (Functor.congr_obj hp K)) _ ≪≫ Functor.Monoidal.μIso (pull t'') _ L)
          (.refl _))) (.refl _)

include hE

/-- **Direct images through another scheme**: the direct image of the product with a direct image
from a scheme `S` is one along the product with any scheme to which `S` maps properly. -/
theorem exists_isPushed_isPushed [IsSeparated Γ.hom] [LocallyOfFiniteType Γ.hom]
    [QuasiCompact Γ.hom] [IsProper g.left] {f' : E''.toBasedCategory ⥤ᵇ E.toBasedCategory}
    (hg : f'.comp s = s'') (hg' : f'.comp t = t''.comp (schemeMap g)) {P : Crystals E}
    {π : A →ₐ[k] End P} {K : Crystals (schemePoints Γ)} (hK : IsDirectImage (schemeMap g) L K)
    {W : Crystals Z} {γ : A →ₐ[k] End W} (hW : IsPushed s (tensorAction ((pull t).obj K) π) γ) :
    ∃ (G : Crystals E') (δ : A →ₐ[k] End G),
      IsPushed f (tensorAction ((pull t'').obj L) (mapAction (pull f') π)) δ ∧ IsPushed s' δ γ := by
  have h := (hK.baseChange_tensor (hasDirectImages_schemeMap g)
    (IsPullback.flip (hE.isCartesian hE'' hg hg')) π).comp hW
  rw [hg, ← hf] at h
  obtain ⟨G, δ, hG⟩ := ((hasDirectImages_schemeMap i).of_isCartesian
    (IsPullback.flip (hE'.isCartesian hE'' hf hf'))).exists_isPushed
      (tensorAction ((pull t'').obj L) (mapAction (pull f') π))
  exact ⟨G, δ, hG, hG.of_comp h⟩

end Products

/-- The support of points of a part with modifications. -/
theorem LocalModification.support_inclusion {Γ : Over (Spec (.of k))} {Z E B : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory} {A : Type u} [CommRing A]
    [Algebra k A] {N : Crystals B} {P : Crystals E} {ν : A →ₐ[k] End N} {π : A →ₐ[k] End P}
    {U : Γ.left.Opens} {K : Crystals (schemePoints (openPart U))}
    (M : LocalModification s t ν π U K) (e : M.part.obj) :
    support (t.obj (M.inclusion.obj e)) = U.ι '' support (M.type.obj e) :=
  (congrArg support (Functor.congr_obj (congrArg BasedFunctor.toFunctor M.inclusion_comp) e)).trans
    (support_schemeMap _ _)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Γ : Over (Spec (.of k))} [IsProper Γ.hom] {ι : Type*} {U : ι → Γ.left.Opens}
  (hU : ∀ γ, ∃ i, γ ∈ U i) {K : ∀ i, Crystals (schemePoints (openPart (U i)))}

include hU

/-- **The upper bound**: a characteristic covector of the direct image comes from a compatible one,
at a point where the crystal on the proper scheme does not vanish. -/
theorem exists_isCompatible {Z E B : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory} (hE : IsProduct s t)
    {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {N : Crystals B}
    {ν : A →ₐ[k] End N} {P : Crystals E} {π : A →ₐ[k] End P}
    (M : ∀ i, LocalModification s t ν π (U i) (K i)) (hB : B.HasFibreProducts) (hB' : HasCharts B)
    (hZ : Z.HasFibreProducts) {V : Crystals Z} {β : A →ₐ[k] End V} (hV : IsPushed s π β)
    {x : Z.obj} (hx : IsField (Z.p.obj x)) [IsDomain (Z.p.obj x)] {χ : A →ₐ[k] Z.p.obj x}
    {ξ : Covector x} (hξ : Crystals.IsCharacteristic β χ ξ) :
    ∃ (i : ι) (w : (M i).points.obj),
      IsCompatiblePoint (M i).base (M i).kind (M i).result ν χ ξ w ∧
        ∀ O : (openPart (U i)).left.Opens, IsZero ((openPull O).obj (K i)) →
          ¬ support ((M i).kind.obj w) ⊆ O := by
  -- direct images from closed subschemes of products of lines suffice
  obtain ⟨S, T, g, i, L, K', W, γ, hg, hi, ⟨hT, hT', hT''⟩, hK', hW, hγ⟩ :=
    hV.exists_isCharacteristic_of_chow hξ (hE.hasDirectImages hasDirectImages_toFinal) t
      (fun Q q => Smooth q ∧ IsProper q ∧ HasUpperBound k (Over.mk q))
      ⟨SmoothOfRelativeDimension.smooth 1 _, inferInstance, hasUpperBound_projectiveLine⟩
      fun Q R q r ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩ => ⟨inferInstance, inferInstance,
        have : IsProper (Over.mk q).hom := h₂
        have : IsProper (Over.mk r).hom := h₂'
        h₃.prod hasDirectImages_toFinal h₃'⟩
  let s'' := fiberProductFst Z.toFinal (schemePoints S).toFinal
  let t'' := fiberProductSnd Z.toFinal (schemePoints S).toFinal
  have hE' := isProduct_prod Z (schemePoints T)
  have hE'' : IsProduct s'' t'' := isProduct_prod Z (schemePoints S)
  obtain ⟨f, hf, hf'⟩ := hE'.exists_lift s'' (t''.comp (schemeMap i))
  obtain ⟨f', hg', hg''⟩ := hE.exists_lift s'' (t''.comp (schemeMap g))
  obtain ⟨G, δ, hG, hδ⟩ := exists_isPushed_isPushed hE hE' hE'' g i hf hf' hg' hg'' hK' hW
  obtain ⟨K₁, e, he⟩ := hT'' _ _ hE' hZ hδ hx hγ
  obtain ⟨σ, -, h⟩ := exists_forall_isCompatiblePoint hE hB hB' hZ i g hE' hE'' hf hf' hg' hg''
    (hG.tensor_schemeMap hE' hE'' i hf hf' K₁) hξ.hasChartAt he
  obtain ⟨j, hj⟩ := hU (g.left σ)
  obtain ⟨⟨w, hw, hw'⟩, h⟩ := h (M j) hj
  refine ⟨j, w, hw, fun O hO hO' => ?_⟩
  obtain ⟨u, hu, hu'⟩ := (((M j).support_inclusion _).symm.trans hw').ge rfl
  exact h O hO u (hO' hu) hu'

end SatakeTheory.Transforms

end
