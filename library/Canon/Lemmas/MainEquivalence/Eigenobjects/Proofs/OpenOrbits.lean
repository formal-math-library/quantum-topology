import Canon.Lemmas.MainEquivalence.Action.OpenExtension
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.FamilyOrbits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineInclusions

/-!
# Operators on the sections of families of bundles with connection, on an open

Operators have finite orbits on the values of a functor of exterior products at a family of bundles
on `T` over `S`, if there is an affine open of `T` with a chart such that the functor depends only
on the restriction of sheaves to this open.

## Main results

* `SatakeTheory.MainEquivalence.exists_finset_of_isAffineInclusion`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftLeftColours
  isTriangulatedLeftColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S T U Y : Prestack k}
  -- the parameters and the open
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) {j : U ⟶ T}
  (hj : IsAffineInclusion j)
  -- the chart
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) {d : Y ⟶ U}
  (hd : IsUniversallyLeftAdjointable d) (hd' : leftFibrations (Hom.points d))
  {M : ColoursQCoh hm U} {a : 𝟙_ _ ⟶ (pullbackColourMap hm d).obj M}
  (ha : (pullbackColourMap hm d).IsUniversalArrowTo a) {r : Set (M ⟶ M)}
  (hr : ∀ f : End (𝟙_ (ColoursQCoh hm Y)), ∃ g ∈ r, f ≫ a = a ≫ (pullbackColourMap hm d).map g)
  {e : M ⟶ 𝟙_ _} (he : IsIso (a ≫ (pullbackColourMap hm d).map e))
  -- the family of bundles
  {E E' : ColoursQCoh hm (prod S T)} [ExactPairing E E']
  (hE : toSkeleton E ∈ connectiveClasses _) (hE' : toSkeleton E' ∈ connectiveClasses _)
  -- the functor
  {P : Type*} [Category* P] [Preadditive P] [MonoidalCategory P] {D : Type*} [Ring D]
  {H : P ⥤ ModuleCat D} [H.Additive] {Θ : ColoursQCoh hm T ⥤ P} {Θ' : ColoursQCoh hm U ⥤ P}
  [Θ'.Monoidal] (t : pullbackColourMap hm j ⋙ Θ' ≅ Θ) {G : ColoursQCoh hm (prod S T) ⥤ P}
  [G.Additive] {A K : P} (α : pullbackColourMap hm (prod.snd S T) ⋙ G ≅ Θ ⋙ tensorLeft A)
  (β : pullbackColourMap hm (prod.snd S T) ⋙ tensorRight E ⋙ G ≅ Θ ⋙ tensorLeft K)

include hw hj hy hd hd' ha hr he hE hE' t α β in
/-- **Operators on the values of a functor of exterior products** have finite orbits on the value at
a family of bundles, if the functor is given on an affine open with a chart. -/
theorem exists_finset_of_isAffineInclusion
    {F : P} (hF : ∀ (L : P) (x : H.obj L), ∃ (f : F ⟶ L) (y : H.obj F), (H.map f).hom y = x)
    {F₀ : P} (i : F ≅ F₀ ⊗ Θ'.obj M) {N : Set (H.obj (A ⊗ Θ'.obj M))}
    (hN : ∀ n, n ∈ AddSubgroup.closure {z |
      ∃ g : M ⟶ M, ∃ n ∈ N, z = (H.map (A ◁ Θ'.map g)).hom n})
    {B Q : Set D} (hB : ∀ g ∈ r, ∃ b ∈ B, ∀ n ∈ N, (H.map (A ◁ Θ'.map g)).hom n = b • n)
    (hQ : ∀ q ∈ Q, ∃ g : M ⟶ M, ∀ n ∈ N, q • n = (H.map (A ◁ Θ'.map g)).hom n)
    (x : H.obj (G.obj E)) :
    ∃ s : Finset (H.obj (G.obj E)), ∀ q ∈ Q, q • x ∈ AddSubgroup.closure {z |
      ∃ c : End (𝟙_ (ColoursQCoh hm S)), ∃ b ∈ B, ∃ y ∈ s, z = (H.map (G.map (functionScalar
        (pulledFunction (pullbackColourMap hm (prod.fst S T)) c) E))).hom (b • y)} := by
  obtain ⟨jr, adj, _, _, -⟩ := hj.exists_pushforward hm
  let J := prod.map (𝟙 S) j
  have sq := (isPullback_prodMap_id S j).flip
  obtain ⟨Jr, adj', _, _, hJ⟩ := (hj.of_isPullback sq).exists_pushforward hm
  obtain ⟨ex, -, -, hex⟩ := exists_baseChangeSquare hm j hj.leftFibrations hj.isAffineMorphism
    (prod.snd S T) (prod.map_snd (𝟙 S) j).symm sq
  have := hex adj adj'
  obtain ⟨α'⟩ := nonempty_openExtension_iso adj adj' ex t α
  obtain ⟨β'⟩ := nonempty_openExtension_tensor_iso adj adj' ex t β
  have hu := isIso_map_unit adj adj' ex t β
  have : Jr.Additive := adj'.right_adjoint_additive
  let _ := Functor.Monoidal.mapExactPairing (pullbackColourMap hm J) E E'
  have hc {K : ColoursQCoh hm (prod S T)} (hK : toSkeleton K ∈ connectiveClasses _) :
      toSkeleton ((pullbackColourMap hm J).obj K) ∈ connectiveClasses _ :=
    toSkeleton_pullbackColourMap hm J K ▸ pullbackClass_mem_connectiveClasses J hK
  have h := exists_finset_of_product hw hy hd hd' ha (hc hE) (hc hE') (H := H) (G := Jr ⋙ G) α' β'
    hr he hF i hN hB hQ
  -- the values at the family and at its restriction to the open
  let φ := (H.mapIso (asIso (G.map (adj'.unit.app E)))).toLinearEquiv
  have hφ (c : End (𝟙_ (ColoursQCoh hm S))) (y : H.obj (G.obj (Jr.obj _))) :
      φ.symm ((H.map (G.map (Jr.map (functionScalar (pulledFunction
        (pullbackColourMap hm (prod.fst S U)) c) ((pullbackColourMap hm J).obj E))))).hom y) =
      (H.map (G.map (functionScalar (pulledFunction (pullbackColourMap hm (prod.fst S T)) c)
        E))).hom (φ.symm y) := by
    let f := functionScalar (pulledFunction (pullbackColourMap hm (prod.fst S T)) c) E
    have h₁ : pulledFunction (pullbackColourMap hm (prod.fst S U)) c =
        pulledFunction (pullbackColourMap hm J)
          (pulledFunction (pullbackColourMap hm (prod.fst S T)) c) := by
      have h₁ : J ≫ prod.fst S T = prod.fst S U := (prod.map_fst _ _).trans (Category.comp_id _)
      rw [← pulledFunction_comp, ← h₁]
      exact (pulledFunction_eq (pullbackColourMapComp hm _ _).hom c).symm
    have h₂ : G.map f ≫ G.map (adj'.unit.app E) = G.map (adj'.unit.app E) ≫
        G.map (Jr.map ((pullbackColourMap hm J).map f)) := by
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (adj'.unit.naturality f)
    rw [h₁, ← map_functionScalar, LinearEquiv.symm_apply_eq]
    have h₃ := congrArg (fun g => (H.map g).hom (φ.symm y)) h₂
    simp only [H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h₃
    exact ((congrArg _ (φ.apply_symm_apply y)).symm.trans h₃.symm)
  classical
  obtain ⟨s, hs⟩ := h (φ x)
  refine ⟨s.image φ.symm, fun q hq => ?_⟩
  have h₁ := AddSubgroup.mem_map_of_mem φ.symm.toAddEquiv.toAddMonoidHom (hs q hq)
  rw [AddMonoidHom.map_closure, show φ.symm.toAddEquiv.toAddMonoidHom (q • φ x) = q • x from
    (φ.symm.map_smul _ _).trans (congrArg (q • ·) (φ.symm_apply_apply x))] at h₁
  refine AddSubgroup.closure_mono ?_ h₁
  rintro _ ⟨_, ⟨c, b, hb, y, hy, rfl⟩, rfl⟩
  exact ⟨c, b, hb, _, Finset.mem_image_of_mem _ hy,
    (hφ c _).trans (congrArg _ (φ.symm.map_smul b y))⟩

end SatakeTheory.MainEquivalence

end
