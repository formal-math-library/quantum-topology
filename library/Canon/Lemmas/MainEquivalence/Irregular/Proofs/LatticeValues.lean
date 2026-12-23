import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ActionMultiples
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.FramedLattices
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.TranslatedLoops

/-!
# Values of crystals on lattices with parameters

A crystal on lattices with parameters that comes from a multiple of a translated crystal on the
affine Grassmannian has the values of this multiple at the points of loops.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_latticeOver`: the values at the points of loops.
* `SatakeTheory.MainEquivalence.isMultipleBy_framedLoop`: the values of a multiple.
* `SatakeTheory.MainEquivalence.isMultipleBy_latticeOver`: both together.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry LanglandsTheory
  MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.ClassicalPrestack (ofFunctor restrictPointsι deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsSpectral (colourPullback toSheafColours)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

/-- Isomorphisms of values of functors with operators. -/
theorem exists_iso_of_squares {𝒜 ℳ 𝒢 ℬ ι : Type*} [Category* 𝒜] [Category* ℳ] [Category* 𝒢]
    [Category* ℬ] {P : 𝒜 ⥤ 𝒢} {P' : ℳ ⥤ 𝒢} {U : 𝒢 ⥤ ℬ} {T : 𝒜 ⥤ ℬ} {T' : ℳ ⥤ ℬ} (i : P ⋙ U ≅ T)
    (i' : P' ⋙ U ≅ T') {E : 𝒜} {M : ℳ} (j : P.obj E ≅ P'.obj M) {γ : ι → (E ⟶ E)}
    {α : ι → (M ⟶ M)} (hj : ∀ r, P.map (γ r) ≫ j.hom = j.hom ≫ P'.map (α r)) :
    ∃ e : T.obj E ≅ T'.obj M, ∀ r, T.map (γ r) ≫ e.hom = e.hom ≫ T'.map (α r) := by
  refine ⟨(i.app E).symm ≪≫ U.mapIso j ≪≫ i'.app M, fun r => ?_⟩
  have h := U.congr_map (hj r)
  rw [U.map_comp, U.map_comp] at h
  have h₁ := i.inv.naturality (γ r)
  have h₂ := i'.hom.naturality (α r)
  dsimp at h₁ h₂ ⊢
  rw [reassoc_of% h₁, reassoc_of% h, h₂]
  simp

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Over (Spec (CommRingCat.of k))} {ρ : MatrixRealisation k H} {N : ℕ}

/-- **The values of a crystal on lattices with parameters** at the points of loops. -/
theorem exists_iso_latticeOver {A : Type*} [Semiring A] [Algebra k A]
    {M : StableHomotopy (isStableCategory_qcoh (framedOver k H Z).deRham)} {α : A →ₐ[k] End M}
    {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ Z)} {γ : A →ₐ[k] End E}
    (j : (hoPull (deRhamMap (latticeOver Z ρ N))).obj E ≅
        (hoPull (deRhamMap (restrictPointsι _ _ levelOver_of_hom))).obj M)
    (hj : ∀ r, (hoPull _).map (γ r : E ⟶ E) ≫ j.hom = j.hom ≫ (hoPull _).map (α r : M ⟶ M))
    {C : CommAlgCat.{u} k} {g : LoopGroup k H C} (hg : HasLevel ρ N g) (z : testScheme C ⟶ Z) :
    ∃ e : (schemeInverse (lift (loopPointOver hg) z)).obj E ≅
        (chartRestriction (pointOver g z)).obj M,
      ∀ r, (schemeInverse (lift (loopPointOver hg) z)).map (γ r : E ⟶ E) ≫ e.hom =
        e.hom ≫ (chartRestriction (pointOver g z)).map (α r : M ⟶ M) := by
  let c : (latticesOver Z ρ N).obj := ⟨pointOver g z, hg⟩
  have h₁ : (ofFunctor ((Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k ⊗ Z))).p.IsHomLift
      (𝟙 C) (𝟙 ((latticeOver Z ρ N).obj c)) := IsHomLift.id rfl
  have h₂ : (framedOver k H Z).p.IsHomLift (𝟙 C) (𝟙 (pointOver g z)) := IsHomLift.id rfl
  have h₃ : chartRestriction ((latticeOver Z ρ N).obj c) =
      schemeInverse (lift (loopPointOver hg) z) := by
    rw [← latticeAt_pointOver hg z]
    exact congrArg (StableHomotopy.map _ _) (Frame.pointRestriction_schemePoint _)
  obtain ⟨i₁⟩ := nonempty_hoPull_chartRestriction_iso (latticeOver Z ρ N) (x := c) (𝟙 _)
    (φ := 𝟙 C) (hφ := h₁)
  obtain ⟨i₂⟩ := nonempty_hoPull_chartRestriction_iso
    (restrictPointsι (framedOver k H Z) (levelOver Z ρ N) levelOver_of_hom) (x := c)
      (𝟙 (pointOver g z)) (φ := 𝟙 C) (hφ := h₂)
  obtain ⟨i₃⟩ := nonempty_comp_hoPull_iso (C := C) (chartRestriction ((latticeOver Z ρ N).obj c))
  obtain ⟨i₄⟩ := nonempty_comp_hoPull_iso (C := C) (chartRestriction (pointOver g z))
  exact exists_iso_of_squares (i₁ ≪≫ i₃ ≪≫ eqToIso h₃) (i₂ ≪≫ i₄) j (γ := fun r => γ r)
    (α := fun r => α r) hj

variable {R S : CommAlgCat.{u} k} {u : LoopGroup k H S} {φ : R ⟶ S}
  {G : StableHomotopy (isStableCategory_qcoh (framedLoops H R).deRham)} {A : Type*} [CommRing A]
  [Algebra k A] {γ : A →ₐ[k] End G} {K : StableHomotopy (isStableCategory_qcoh
    (framedChains k H 1).deRham)}
  {M : StableHomotopy (isStableCategory_qcoh (framedLoops H S).deRham)} {α : A →ₐ[k] End M}
  (hM : IsMultiple ((hoPull (deRhamMap (prodFst (framedChains k H 1) _))).obj K)
    (((hoPull (deRhamMap (translateLoops u φ))).mapEndAlgHom G).comp γ) α)

include hM in
/-- **The values of a multiple** at the points of loops. -/
theorem isMultipleBy_framedLoop {B C : CommAlgCat.{u} k} (g : LoopGroup k H B) (r : B ⟶ C)
    (s : S ⟶ C) :
    IsMultipleBy (colourPullback ((Prestack.schemeDeRham k).map (testHom r)))
      (fun a => (toSheafColours _).map ((chartRestriction (framedLoop s
        (pointsMap k H (mapCoeffAlgHom r.hom) g))).map (α a)))
      (fun a => (toSheafColours _).map ((chartRestriction (framedLoop (φ ≫ s)
        (pointsMap k H (mapCoeffAlgHom s.hom) u *
          pointsMap k H (mapCoeffAlgHom r.hom) g))).map (γ a))) := by
  let g' := pointsMap k H (mapCoeffAlgHom r.hom) g
  let c : (framedLoops H S).obj := framedLoop s g'
  have h := hM.pullback (deRhamMap (ClassicalPrestack.pointFunctor _
    (𝟙 (ClassicalPrestack.pointSpec c))))
  let b : (framedChains k H 1).obj := (⟨B, fun _ => g⟩ : FramedChain k H 1)
  let m : b ⟶ (prodFst (framedChains k H 1) _).obj c := (⟨r, fun i => by
    have h : (DiscChange.ofUnit r 1).loops H g = g' := DiscChange.loops_ofUnit_one r g
    refine (congrArg (g'⁻¹ * ·) h).trans (inv_mul_cancel _) ▸ one_mem _⟩ : FramedChain.Hom _ _)
  have hm : (framedChains k H 1).p.IsHomLift r m := IsHomLift.map (framedChains k H 1).p m
  obtain ⟨i⟩ := nonempty_hoPull_chartRestriction_iso (prodFst (framedChains k H 1) _) (x := c) m
    (φ := r) (hφ := hm)
  obtain ⟨i'⟩ := nonempty_chartRestriction_translateLoops u φ s g'
  have h₁ := (h.of_iso_left (i.app K)).isMultipleBy (f := schemeDeRhamMap (testHom r))
    (K := (chartRestriction b).obj K)
  refine h₁.of_iso_right ((toSheafColours _).mapIso (i'.app G)) fun a => ?_
  exact ((toSheafColours _).map_comp _ _).symm.trans ((congrArg
    (toSheafColours _).map (i'.hom.naturality (γ a))).trans
      ((toSheafColours _).map_comp _ _))

include hM in
/-- **The values of a multiple on lattices with parameters** at the points of loops. -/
theorem isMultipleBy_latticeOver {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme S)}
    {ε : A →ₐ[k] End E}
    (j : (hoPull (deRhamMap (latticeOver (testScheme S) ρ N))).obj E ≅
        (hoPull (deRhamMap (restrictPointsι _ _ levelOver_of_hom))).obj M)
    (hj : ∀ a, (hoPull _).map (ε a : E ⟶ E) ≫ j.hom = j.hom ≫ (hoPull _).map (α a : M ⟶ M))
    {B C : CommAlgCat.{u} k} {g : LoopGroup k H B} (hg : HasLevel ρ N g) (r : B ⟶ C) (s : S ⟶ C) :
    IsMultipleBy (colourPullback ((Prestack.schemeDeRham k).map (testHom r)))
      (fun a => (toSheafColours _).map
        ((schemeInverse (lift (testHom r ≫ loopPointOver hg) (testHom s))).map (ε a)))
      (fun a => (toSheafColours _).map ((chartRestriction (framedLoop (φ ≫ s)
        (pointsMap k H (mapCoeffAlgHom s.hom) u *
          pointsMap k H (mapCoeffAlgHom r.hom) g))).map (γ a))) := by
  have e : testHom r ≫ loopPointOver hg = loopPointOver (hg.push r) := map_loopPointOver hg r
  have h := exists_iso_latticeOver j hj (hg.push r) (testHom s)
  obtain ⟨i, hi⟩ := h
  have h := isMultipleBy_framedLoop hM g r s
  rw [← DiscChange.loops_ofUnit_one r g] at h
  rw [e, ← DiscChange.loops_ofUnit_one r g]
  exact h.of_map_iso i hi

end SatakeTheory.MainEquivalence

end
