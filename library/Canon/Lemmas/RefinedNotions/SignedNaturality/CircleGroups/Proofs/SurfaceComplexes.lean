/-
The signed complexes and morphisms over marked surfaces, on the generators of one diagram.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CircleComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.ReadComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.NeckTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.RegularTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.NearbyTriangleMaps

/-!
# Complexes over marked surfaces

The generators of a diagram are points on every marked surface.  So the signed complexes of the
paths over all marked surfaces have one basis, and triangles with a hat top in the second corner
make morphisms between those of two pairs of families of circles.

## Main definitions

* `RefinedNotions.SignedNaturality.surfaceComplex`: the complex of a path.
* `RefinedNotions.SignedNaturality.sideRule`: the signs for several families of circles.
* `RefinedNotions.SignedNaturality.IsSurfaceUpperHom`: the morphisms.

## Main results

* `RefinedNotions.SignedNaturality.isHatTop_surface`: hat tops over other marked surfaces.
* `RefinedNotions.SignedNaturality.isSurfaceUpperHom_hom`: the morphism of a family over the triangle.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The families of a multi-diagram are different. -/
theorem injective_curve {N : ℕ} (M : MultiDiagram N) : Injective M.curve := fun i j h => by
  by_contra hij
  have h0 := M.transverse i j hij ⟨0, M.d_pos⟩ ⟨0, M.d_pos⟩ 1 1 (congrFun (congrFun h _) _)
  rw [h, ← Complex.normSq_eq_conj_mul_self] at h0
  exact h0 (Complex.ofReal_im _)

/-- The *signed complex* of the path `P` over a marked surface, on the generators in `S`. -/
abbrev surfaceComplex (D : PointedDiagram) (W : C(D.Surface, Circle)) (m : Fin D.k)
    (S : Set D.Generator) {X : MarkedSurface D.Surface} (P : SurfacePath D X) : ClassComplex :=
  (markedRule W X {(markedDiagram D X).lower}).discComplex ((markedDiagram D X).w m) P
    fun x : S => markedGenerator D X x.1

/-- Joined points on marked surfaces. -/
theorem joinedPoints_markedGenerator {D : PointedDiagram} (X : MarkedSurface D.Surface)
    (x y : D.Generator) : joinedPoints (markedDiagram D X).lower (markedDiagram D X).upper
      (markedGenerator D X x) (markedGenerator D X y) ↔ joinedPoints D.lower D.upper x y :=
  (D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).nonempty_congr.symm

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N}

/-- The signs on the marked surface `X`, twisted by the map `W` to the circle: the edges on the
families in `T` count. -/
abbrev sideRule (W : C(M.Surface, Circle)) (T : Set (Fin N)) (X : MarkedSurface M.Surface) :
    SignRule X.Carrier M.d :=
  markedRule W X ((markedMulti M X).curve '' T)

variable (W : C(M.Surface, Circle)) (T : Set (Fin N)) (m : Fin M.k) {X Y : MarkedSurface M.Surface}

/-- The triangles over a marked surface with the chain `θ` in the second corner, on the generators
in `S₁` and `S₃`. -/
def surfaceUpper (K : (markedMulti M X).FamilyOn) (S₁ : Set (M.Generator i j))
    (S₃ : Set (M.Generator i l)) (θ : torsionGenerators M m j l →₀ ℤ) :
    (S₁ →₀ ℤ) →ₗ[ℤ] (S₃ →₀ ℤ) :=
  (productMap fun (x : S₁) (y : torsionGenerators M m j l) (v : S₃) =>
    SignRule.triangles (D := markedMulti M X) (sideRule W T X) m K (markedPoint M X i j x.1)
      (markedPoint M X j l y.1) (markedPoint M X i l v.1)).flip θ

variable {m} in
/-- The torsion generators on a marked surface. -/
def torsionEquiv (hij : i ≠ j) (X : MarkedSurface M.Surface) :
    torsionGenerators M m i j ≃ torsionGenerators (markedMulti M X) m i j :=
  (markedPoint M X i j).subtypeEquiv fun _ =>
    (isTorsionGenerator_marked_iff (D := M.pair i j hij) m X).symm

variable {W T m}

/-- The paths over two marked surfaces with the same numbers of discs have one complex. -/
theorem surfaceComplex_eq (hij : i ≠ j) {S : Set (M.Generator i j)} {P : MarkedPath (M := M) X}
    {P' : MarkedPath (M := M) Y} (h : ∀ x ∈ S, ∀ y ∈ S,
      SignRule.discs (D := markedMulti M X) (sideRule W {i} X) m P (markedPoint M X i j x)
          (markedPoint M X i j y) =
        SignRule.discs (D := markedMulti M Y) (sideRule W {i} Y) m P' (markedPoint M Y i j x)
          (markedPoint M Y i j y)) :
    surfaceComplex (M.pair i j hij) W m S P = surfaceComplex (M.pair i j hij) W m S P' := by
  have e : ∀ X, sideRule W {i} X = markedRule W X {(markedDiagram (M.pair i j hij) X).lower} :=
    fun X => congrArg (markedRule W X) image_singleton
  refine SignRule.discComplex_congr (fun x y => ?_) fun x y => ?_
  · exact (joinedPoints_markedGenerator (D := M.pair i j hij) X x.1 y.1).trans
      (joinedPoints_markedGenerator (D := M.pair i j hij) Y x.1 y.1).symm
  · rw [← e, ← e]
    exact h x.1 x.2 y.1 y.2

/-- **Hat tops over other marked surfaces**, for a path with as many discs between torsion
generators. -/
theorem isHatTop_surface (hk : M.k = 1) (hij : i ≠ j) {P : MarkedPath (M := M) X}
    {P' : MarkedPath (M := M) Y} (h : ∀ x ∈ torsionGenerators M m i j,
      ∀ y ∈ torsionGenerators M m i j,
        SignRule.discs (D := markedMulti M Y) (sideRule W T Y) m P' (markedPoint M Y i j x)
            (markedPoint M Y i j y) =
          SignRule.discs (D := markedMulti M X) (sideRule W T X) m P (markedPoint M X i j x)
            (markedPoint M X i j y))
    {θ : torsionGenerators M m i j →₀ ℤ}
    (hθ : SignRule.IsHatTop (D := markedMulti M X) (sideRule W T X) m P
      (θ.equivMapDomain (torsionEquiv hij X))) :
    SignRule.IsHatTop (D := markedMulti M Y) (sideRule W T Y) m P'
      (θ.equivMapDomain (torsionEquiv hij Y)) := by
  have hX := (M.pair i j hij).hasDegreeDifference_pushforward_iff X.map X.isOrientationPreservingOn
  have hY := (M.pair i j hij).hasDegreeDifference_pushforward_iff Y.map Y.isOrientationPreservingOn
  have key := SignRule.IsHatTop.signedChains (D := markedMulti M X) (D' := markedMulti M Y) (m := m)
    (m' := m) hk hk hij hij
    (ι := (markedPoint M X i j).symm.trans (markedPoint M Y i j)) (fun x y d => by
      obtain ⟨x, rfl⟩ := (markedPoint M X i j).surjective x
      obtain ⟨y, rfl⟩ := (markedPoint M X i j).surjective y
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (hY x y d).trans (hX x y d).symm) (Equiv.bijective _) (ε := 1) (P' := P')
    (σ' := sideRule W T Y) ⟨1, fun x y => by
      obtain ⟨x, rfl⟩ := (torsionEquiv hij X).surjective x
      obtain ⟨y, rfl⟩ := (torsionEquiv hij X).surjective y
      have e : ∀ z, (markedPoint M X i j).symm.trans (markedPoint M Y i j)
          (torsionEquiv (m := m) hij X z).1 = markedPoint M Y i j z.1 := fun z =>
        congrArg (markedPoint M Y i j) ((markedPoint M X i j).symm_apply_apply z.1)
      rw [e, e, h x.1 x.2 y.1 y.2]
      simp
      rfl⟩ hθ
  refine Eq.subst (motive := SignRule.IsHatTop (D := markedMulti M Y) (sideRule W T Y) m P')
    (Finsupp.ext fun y => ?_) key
  obtain ⟨y, rfl⟩ := (torsionEquiv hij Y).surjective y
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  have h1 := fun (ι : torsionGenerators (markedMulti M X) m i j →
      torsionGenerators (markedMulti M Y) m i j) (hι : Injective ι)
      (e : ι (torsionEquiv hij X y) = torsionEquiv hij Y y) =>
    e ▸ signedChains_apply hι 1 (θ.equivMapDomain (torsionEquiv hij X)) (torsionEquiv hij X y)
  refine (h1 _ (fun x x' h => Subtype.ext ((Equiv.injective _) (Subtype.mk_eq_mk.1 h)))
    (Subtype.ext (congrArg (markedPoint M Y i j)
      ((markedPoint M X i j).symm_apply_apply y.1)))).trans ?_
  simp [Finsupp.equivMapDomain_apply]

/-- **The complex of a pair** of families of which only the first one counts. -/
theorem isCarriedBy_surfaceComplex (hij : i ≠ j) (hi : i ∈ T) (hj : j ∉ T)
    (P : MarkedPath (M := M) X) (S : Set (M.Generator i j)) :
    (surfaceComplex (M.pair i j hij) W m S P).IsCarriedBy
      (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m P (markedPoint M X i j '' S))
      ((markedPoint M X i j).image S) 1 := by
  have : Finite (M.Generator i j) := (M.pair i j hij).finite_generator
  have hc := injective_curve (markedMulti M X)
  refine SignRule.isCarriedBy_discComplex (Equiv.bijective _) (fun _ => rfl) fun x y =>
    finsum_congr fun t => congrArg (fun ε : ℤˣ => (ε * _ : ℤ)) (disc_classTwist_congr ?_ ?_ _)
  · exact iff_of_true (mem_image_of_mem _ hi) rfl
  · exact iff_of_false (fun h => hj (hc.mem_set_image.1 h)) fun h => hij (hc h).symm

section Upper

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {K : (markedMulti M X).FamilyOn}
  {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)} {θ : torsionGenerators M m j l →₀ ℤ}

include hij hil in
/-- The entries of the triangles with a chain in the second corner. -/
theorem upperMap_image_apply (x : S₁) (v : S₃) :
    SignRule.upperMap (D := markedMulti M X) (sideRule W T X) m K (markedPoint M X i j '' S₁)
        (markedPoint M X i l '' S₃) (θ.equivMapDomain (torsionEquiv hjl X))
        (.single ((markedPoint M X i j).image S₁ x) 1) ((markedPoint M X i l).image S₃ v) =
      surfaceUpper W T m K S₁ S₃ θ (.single x 1) v := by
  have : Finite (M.Generator i j) := (M.pair i j hij).finite_generator
  have : Finite (M.Generator j l) := (M.pair j l hjl).finite_generator
  have : Finite (M.Generator i l) := (M.pair i l hil).finite_generator
  have : Finite ((markedMulti M X).Generator j l) :=
    ((markedMulti M X).pair j l hjl).finite_generator
  have : Finite ((markedMulti M X).Generator i l) :=
    ((markedMulti M X).pair i l hil).finite_generator
  rw [SignRule.upperMap, SignRule.product, surfaceUpper, LinearMap.flip_apply, LinearMap.flip_apply,
    productMap_single, productMap_single, one_smul, one_smul, matrixMap_apply, matrixMap_apply,
    ← finsum_comp_equiv (torsionEquiv hjl X)]
  refine finsum_congr fun y => ?_
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  rfl

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData M}

variable (W T Δ m S₁ S₃) in
/-- Over a marked surface the morphism `φ` between the complexes of two pairs of families is the
class of the signed triangles with a hat top in the second corner, the paths `P` and `R` being at
the two others. -/
def IsSurfaceUpperHom (P R : MarkedPath (M := M) X)
    (φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group) : Prop :=
  ∃ (ψ : (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m P
      (markedPoint M X i j '' S₁)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
        (sideRule W T X) m R (markedPoint M X i l '' S₃)).group)
    (h : (surfaceComplex (M.pair i j hij) W m S₁ P).IsCarriedBy (SignRule.pathComplex
      (D := markedMulti M X) (sideRule W T X) m P (markedPoint M X i j '' S₁))
      ((markedPoint M X i j).image S₁) 1)
    (h' : (surfaceComplex (M.pair i l hil) W m S₃ R).IsCarriedBy (SignRule.pathComplex
      (D := markedMulti M X) (sideRule W T X) m R (markedPoint M X i l '' S₃))
      ((markedPoint M X i l).image S₃) 1),
    SignRule.IsUpperHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m hjl P R ψ ∧
      φ ≫ ClassComplex.hom _ h'.isMap = ClassComplex.hom _ h.isMap ≫ ψ

/-- **The morphism of a regular family** over the triangle. -/
theorem isSurfaceUpperHom_hom (hi : i ∈ T) (hj : j ∉ T) (hl : l ∉ T)
    (H : IsUpperCorner (markedMulti M X) m (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
    {L : Fin N → Fin N → MarkedPath (M := M) X}
    (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij (L i j))
    (hQ : (markedMultiData X Δ).IsRegularPath 3 j l hjl (L j l))
    (hR : (markedMultiData X Δ).IsRegularPath 3 i l hil (L i l))
    (hK : (markedMultiData X Δ).IsRegularFamily 3 L i j l K)
    (hθ : SignRule.IsHatTop (D := markedMulti M X) (sideRule W T X) m (L j l)
      (θ.equivMapDomain (torsionEquiv hjl X))) :
    ∃ h : (surfaceComplex (M.pair i j hij) W m S₁ (L i j)).IsMap
      (surfaceComplex (M.pair i l hil) W m S₃ (L i l)) (surfaceUpper W T m K S₁ S₃ θ),
      IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ (L i j) (L i l) (ClassComplex.hom _ h) := by
  have e := upperMap_image_apply (W := W) (T := T) (m := m) hij hjl hil (K := K) (S₁ := S₁)
    (S₃ := S₃) (θ := θ)
  have h₁ := isCarriedBy_surfaceComplex (W := W) (m := m) hij hi hj (L i j) S₁
  have h₃ := isCarriedBy_surfaceComplex (W := W) (m := m) hil hi hl (L i l) S₃
  have hf := (isLawful_twist_absoluteRule (D := markedMulti M X) _ m).isMap_upperMap H hP hQ hR hK
    hθ.hasOneTorsionClass hθ.map_eq_zero
  have hff : ∀ x v, SignRule.upperMap (D := markedMulti M X) (sideRule W T X) m K _ _
      (θ.equivMapDomain (torsionEquiv hjl X)) (.single ((markedPoint M X i j).image S₁ x) 1)
        ((markedPoint M X i l).image S₃ v) =
          ((1 : S₁ → ℤˣ) x : ℤ) * ((1 : S₃ → ℤˣ) v : ℤ) *
            surfaceUpper W T m K S₁ S₃ θ (.single x 1) v := fun x v => by
    rw [e]
    simp
  have hs := ((markedPoint M X i l).image S₃).surjective
  have hm := h₁.isMap_of h₃ hff (fun _ v _ => hs v) hf
  exact ⟨hm, _, h₁, h₃, ⟨L j l, K, _, hf, hQ, SignRule.isRegularFamily_congr
    (trianglePaths_fst (D := markedMulti M X) _ _ _ hjl).symm
    (trianglePaths_snd (D := markedMulti M X) _ _ _ hij).symm
    (trianglePaths_top (D := markedMulti M X) _ _ _).symm hK, hθ, rfl⟩,
    h₁.hom_comp_hom_of h₃ hff (fun _ v _ => hs v) hm hf⟩

end Upper

end RefinedNotions.SignedNaturality
