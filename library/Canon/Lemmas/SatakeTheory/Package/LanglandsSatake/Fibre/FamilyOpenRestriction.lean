import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLowest
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.FibreDescentDirectImage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# The restriction of a family to a part where it is a product

Let `M` be a complex on pairs, `L` its lowest truncation and `π` the projection to the second
lattice.  If over the inverse image of an open the complex `M` is `ι_* q^! p_* p^! X`, with `ι` a
closed immersion, `q` smooth, `p` the projection from a product with a connected smooth affine
variety and `X` a module in one degree, then there `L` is `ι_* q^! X` up to a shift and `π_* L` is
`(ι π)_* q^! X` up to the same shift.

## Main results

* `LanglandsSatake.exists_lowest_push_pull`: the lowest part of `p_* p^! X`.
* `LanglandsSatake.nonempty_pull_lowest_iso_of_openChart`: the lowest truncation over the open.
* `LanglandsSatake.nonempty_pull_push_lowest_iso_of_openChart`: its direct image over the open.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

section Lowest

variable {S V : SmoothVariety k} (p : S ⟶ V) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom p)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (f : S.obj.left ⟶ Spec (CommRingCat.of K))
  (hf : IsPullback (toSchemeHom p) f V.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hN : IsHolonomicDModule N)
  {X : Hol.{w} V} {m : ℤ} (eX : X.obj ≅ ((singleFunctor _ 0).obj N)⟦-m⟧)

include ε f hf hN eX in
/-- **The lowest part of `p_* p^! X`** for the projection from a product with a connected smooth
affine variety of dimension `d`: it is `X` shifted by `2 d`. -/
theorem exists_lowest_push_pull :
    ∃ (L G : Hol.{w} V) (a : L ⟶ (P.holPush p).obj ((P.holPull p).obj X))
      (b : (P.holPush p).obj ((P.holPull p).obj X) ⟶ G) (c : G ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk a b c ∈ distTriang _ ∧ L.obj.IsLE (m - 2 * d) ∧
        G.obj.IsGE (m - 2 * d + 1) ∧ Nonempty (L ≅ X⟦(2 * d : ℤ)⟧) := zeta% reduceProj% clean% by
  have := S.property.1
  have := V.property.1
  have : SmoothOfRelativeDimension d p.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom p)›
  let N' := (transferBimodule p.hom).sheafTensorOnSheaves.obj N
  let K₁ := (P.holPush p).obj ((P.holPull p).obj X)
  let D := (directImage p.hom).obj ((singleFunctor _ 0).obj N')
  obtain ⟨e⟩ := nonempty_shriekPullback_single_shift_iso p d N
  let E : K₁.obj ≅ D⟦-m + d⟧ :=
    (directImage p.hom).mapIso ((shriekPullback p.hom).mapIso eX ≪≫
      ((shriekPullback p.hom).commShiftIso (-m)).app _ ≪≫ (shiftFunctor _ (-m)).mapIso e) ≪≫
    ((directImage p.hom).commShiftIso (-m)).app _ ≪≫
      (shiftFunctor _ (-m)).mapIso (((directImage p.hom).commShiftIso (d : ℤ)).app _) ≪≫
        ((shiftFunctorAdd' _ (d : ℤ) (-m) (-m + d) (by omega)).app D).symm
  have hD : D.IsGE (-(d : ℤ)) := isGE_directImage_single p.hom d N'
  have hK₁ : K₁.obj.IsGE (m - 2 * d) :=
    haveI : TStructure.t.IsGE D (-(d : ℤ)) := hD
    haveI := TStructure.t.isGE_shift D (-(d : ℤ)) (-m + d) (m - 2 * d) (by omega)
    TStructure.t.isGE_of_iso E.symm _
  obtain ⟨hL, G, b, c, hT, hG⟩ := exists_lowestTruncation_triangle K₁ (m - 2 * d) hK₁
  let L : Hol.{w} V := ⟨_, hL⟩
  let a : L ⟶ K₁ := ObjectProperty.homMk ((TStructure.t.truncLEι (m - 2 * (d : ℤ))).app K₁.obj)
  have hLle : L.obj.IsLE (m - 2 * d) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE (m - 2 * (d : ℤ))).obj K₁.obj) _)
  have hLge : L.obj.IsGE (m - 2 * d) :=
    haveI : TStructure.t.IsGE K₁.obj (m - 2 * (d : ℤ)) := hK₁
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE (m - 2 * (d : ℤ))).obj K₁.obj) _)
  let Δ := (holonomicComplexes V.obj).ι.mapTriangle.obj (Triangle.mk a b c)
  have hΔ : Δ ∈ distTriang _ := (holonomicComplexes V.obj).ι.map_distinguished _ hT
  have h₃ : Δ.obj₃.IsGE (m - 2 * d + 1) := hG
  have : IsIso ((homologyFunctor _ (m - 2 * d)).map Δ.mor₁) :=
    have := (HomologySequence.mono_homologyMap_mor₁_iff Δ hΔ (m - 2 * d - 1) (m - 2 * d)
      (by omega)).2 ((isZero_of_isGE Δ.obj₃ (m - 2 * d + 1) _ (by omega)).eq_of_src _ _)
    have := (HomologySequence.epi_homologyMap_mor₁_iff Δ hΔ (m - 2 * d)).2
      ((isZero_of_isGE Δ.obj₃ (m - 2 * d + 1) _ (by omega)).eq_of_tgt _ _)
    isIso_of_mono_of_epi _
  obtain ⟨s⟩ := nonempty_lowest_directImage_transferPullback_iso p.hom d ε f hf
  let h : (homologyFunctor _ (m - 2 * d)).obj L.obj ≅ N :=
    @asIso _ _ _ _ ((homologyFunctor _ (m - 2 * d)).map Δ.mor₁) this ≪≫
      (homologyFunctor _ (m - 2 * d)).mapIso E ≪≫
      ((homologyFunctor _ 0).shiftIso (-m + d) (m - 2 * d) (-(d : ℤ)) (by omega)).app D ≪≫
      s.app ⟨N, hN.isQuasicoherent⟩
  obtain ⟨Y, ⟨eY⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE L.obj (m - 2 * d)
  let y : Y ≅ N := ((singleFunctorCompHomologyFunctorIso _ (m - 2 * d)).app Y).symm ≪≫
    (homologyFunctor _ (m - 2 * d)).mapIso eY.symm ≪≫ h
  refine ⟨L, G, a, b, c, hT, hLle, hG, ⟨(holonomicComplexes V.obj).ι.preimageIso (eY ≪≫
    (singleFunctor _ _).mapIso y ≪≫
    ((((singleFunctors _).shiftIso (2 * d - m) (m - 2 * d) 0 (by omega)).app N).symm ≪≫
      (shiftFunctorAdd' _ (-m) (2 * d : ℤ) (2 * d - m) (by omega)).app _ ≪≫
      (shiftFunctor _ (2 * d : ℤ)).mapIso eX.symm ≪≫
      (((holonomicComplexes V.obj).ι.commShiftIso (2 * d : ℤ)).app X).symm))⟩⟩

end Lowest

section Restriction

variable {U' T' U T T₁ V : SmoothVariety k} (j' : U' ⟶ T')
  [SmoothOfRelativeDimension 0 (toSchemeHom j')] (ι : T₁ ⟶ U')
  [IsClosedImmersion (toSchemeHom ι)] (q : T₁ ⟶ V) (c : ℕ)
  [SmoothOfRelativeDimension c (toSchemeHom q)]
  {L M G : Hol.{w} T'} {a : L ⟶ M} {b : M ⟶ G} {t : G ⟶ L⟦(1 : ℤ)⟧}
  (hd : Triangle.mk a b t ∈ distTriang _) {n : ℤ} (hL : L.obj.IsLE n) (hG : G.obj.IsGE (n + 1))

include hd hL hG in
omit [IsAlgClosed k] in
/-- **The lowest truncation over an open where the complex is a product.** -/
theorem nonempty_pull_lowest_iso_of_openChart {L₁ K₁ G₁ : Hol.{w} V} {a₁ : L₁ ⟶ K₁}
    {b₁ : K₁ ⟶ G₁} {t₁ : G₁ ⟶ L₁⟦(1 : ℤ)⟧} (hd₁ : Triangle.mk a₁ b₁ t₁ ∈ distTriang _)
    (hL₁ : L₁.obj.IsLE (n + c)) (hG₁ : G₁.obj.IsGE (n + c + 1))
    (e : (P.holPull j').obj M ≅ (P.holPush ι).obj ((P.holPull q).obj K₁)) :
    Nonempty ((P.holPull j').obj L ≅ (P.holPush ι).obj ((P.holPull q).obj L₁)) := by
  have : SmoothOfRelativeDimension 0 j'.hom.left :=
    ‹SmoothOfRelativeDimension 0 (toSchemeHom j')›
  have : SmoothOfRelativeDimension c q.hom.left := ‹SmoothOfRelativeDimension c (toSchemeHom q)›
  let ι₀ := (holonomicComplexes U'.obj).ι
  have hΔ := ι₀.map_distinguished _ ((P.holPull j').map_distinguished _ hd)
  have h₁ := isLE_holPull_of_smooth P j' 0 L n hL
  have h₃ := isGE_holPull_of_smooth P j' 0 G (n + 1) hG
  simp only [Nat.cast_zero, neg_zero, add_zero] at h₁ h₃
  let F := P.holPull q ⋙ P.holPush ι
  have hΔ' := ι₀.map_distinguished _ (F.map_distinguished _ hd₁)
  have k₁ : (F.obj L₁).obj.IsLE (n + c + -(c : ℤ) + 0) := isLE_holPush_of_closedImmersion P ι _ _
    (isLE_holPull_of_smooth P q c L₁ _ hL₁)
  have k₃ : (F.obj G₁).obj.IsGE (n + c + 1 + -(c : ℤ) + 0) :=
    isGE_holPush_of_closedImmersion P ι _ _ (isGE_holPull_of_smooth P q c G₁ _ hG₁)
  rw [show n + c + -(c : ℤ) + 0 = n by omega] at k₁
  rw [show n + c + 1 + -(c : ℤ) + 0 = n + 1 by omega] at k₃
  obtain ⟨φ, -⟩ := Triangulated.TStructure.triangle_iso_exists TStructure.t hΔ hΔ'
    (ι₀.mapIso e) n (n + 1) h₁ h₃ k₁ k₃
  exact ⟨ι₀.preimageIso (Triangle.π₁.mapIso φ)⟩

variable (π : T' ⟶ T) (j : U ⟶ T) (πU : U' ⟶ U)
  (hsq : IsPullback (toSchemeHom j') (toSchemeHom πU) (toSchemeHom π) (toSchemeHom j))
  {S : SmoothVariety k} (p : S ⟶ V) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom p)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (f : S.obj.left ⟶ Spec (CommRingCat.of K))
  (hf : IsPullback (toSchemeHom p) f V.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hN : IsHolonomicDModule N)
  {X : Hol.{w} V} {m : ℤ} (eX : X.obj ≅ ((singleFunctor _ 0).obj N)⟦-m⟧)
  (hn : n + c = m - 2 * d)
  (e : (P.holPull j').obj M ≅
    (P.holPush ι).obj ((P.holPull q).obj ((P.holPush p).obj ((P.holPull p).obj X))))

include hd hL hG hsq ε f hf hN eX hn e in
/-- **The direct image of the lowest truncation over an open where the complex is a product.** -/
theorem nonempty_pull_push_lowest_iso_of_openChart :
    Nonempty ((P.holPull j).obj ((P.holPush π).obj L) ≅
      (P.holPush (ι ≫ πU)).obj ((P.holPull q).obj (X⟦(2 * d : ℤ)⟧))) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨L₁, G₁, a₁, b₁, t₁, hd₁, hL₁, hG₁, ⟨eL⟩⟩ :=
    exists_lowest_push_pull P p d ε f hf hN eX
  obtain ⟨e₁⟩ := nonempty_pull_lowest_iso_of_openChart P j' ι q c hd hL hG hd₁
    (hn.symm ▸ hL₁) (hn.symm ▸ hG₁) e
  obtain ⟨bc⟩ := I.operations.baseChange j' πU π j hsq
  obtain ⟨cp⟩ := I.nonempty_pushComp ι πU
  exact ⟨bc.app L ≪≫ (P.holPush πU).mapIso (e₁ ≪≫
    (P.holPush ι).mapIso ((P.holPull q).mapIso eL)) ≪≫ cp.app _⟩

end Restriction

end SatakePackage.LanglandsSatake

end
