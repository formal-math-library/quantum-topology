/-
Morphisms of hat tops over nearby marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.DiscCharacters
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.MarkedTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.NearbyDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.RegularMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps

/-!
# Morphisms of hat tops are locally constant

Along a smooth curve of marked surfaces the signed numbers of discs and triangles at nearby times
are those at the time zero, for all regular paths near given ones.  So the complexes of the paths do
not change, and neither do the morphisms of hat tops in a corner of triangles.

## Main definitions

* `RefinedNotions.SignedNaturality.HaveSameDiscs`: paths over two marked surfaces with equal numbers.

## Main results

* `RefinedNotions.SignedNaturality.exists_nhds_isSurfaceUpperHom`,
  `RefinedNotions.SignedNaturality.exists_nhds_isSurfaceLowerHom`: the morphisms.
-/

open CategoryTheory Set Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Equal maps between equal complexes. -/
theorem isMap_of_eq {A A' B B' : ClassComplex} {f : (A.basis →₀ ℤ) →ₗ[ℤ] (B.basis →₀ ℤ)}
    {f' : (A'.basis →₀ ℤ) →ₗ[ℤ] (B'.basis →₀ ℤ)} (hA : A = A') (hB : B = B') (hf : HEq f f')
    (h : A.IsMap B f) : A'.IsMap B' f' := by
  subst hA hB
  exact eq_of_heq hf ▸ h

/-- Equal maps between equal complexes are equal morphisms. -/
theorem sigmaHom_hom_eq {A A' B B' : ClassComplex} {f : (A.basis →₀ ℤ) →ₗ[ℤ] (B.basis →₀ ℤ)}
    {f' : (A'.basis →₀ ℤ) →ₗ[ℤ] (B'.basis →₀ ℤ)} {h : A.IsMap B f} {h' : A'.IsMap B' f'}
    (hA : A = A') (hB : B = B') (hf : HEq f f') :
    sigmaHom (ClassComplex.hom f h) = sigmaHom (ClassComplex.hom f' h') := by
  subst hA hB
  obtain rfl := eq_of_heq hf
  rfl

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N}

/-- The paths `P` and `P'` over two marked surfaces have the same signed numbers of discs between
the generators in `S`. -/
def HaveSameDiscs (S : Set (M.Generator i j)) {X Y : MarkedSurface M.Surface}
    (P : MarkedPath (M := M) X) (P' : MarkedPath (M := M) Y) : Prop :=
  ∀ (W : C(M.Surface, Circle)) (B : Set (Fin N)) (m : Fin M.k), ∀ x ∈ S, ∀ y ∈ S,
    (sideRule W B Y).discs (D := markedMulti M Y) m P' (markedPoint M Y i j x)
        (markedPoint M Y i j y) =
      (sideRule W B X).discs (D := markedMulti M X) m P (markedPoint M X i j x)
        (markedPoint M X i j y)

/-- The complexes of such paths. -/
theorem HaveSameDiscs.surfaceComplex_eq {S : Set (M.Generator i j)} {X Y : MarkedSurface M.Surface}
    {P : MarkedPath (M := M) X} {P' : MarkedPath (M := M) Y} (h : HaveSameDiscs S P P')
    (hij : i ≠ j) (W : C(M.Surface, Circle)) (m : Fin M.k) :
    surfaceComplex (M.pair i j hij) W m S P' = surfaceComplex (M.pair i j hij) W m S P :=
  SignedNaturality.surfaceComplex_eq hij (h W {i} m)

variable {c : ℝ → MarkedSurface M.Surface}

section Nearby

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData M} (T : NearbyMulti Δ c)

/-- **Signed discs over nearby surfaces**. -/
theorem exists_nhds_haveSameDiscs (hij : i ≠ j) {f : Flavour} (hk : M.k = 1)
    {S : Set (M.Generator i j)} (hS : IsDiscSetting (M.pair i j hij) f S) {P₀ : MarkedPath (c 0)}
    (hP₀ : IsLowPath (markedMultiData (c 0) Δ) 3 hij (markedPoint M (c 0) i j '' S) P₀) :
    ∃ O ∈ 𝓝 P₀, ∀ᶠ a in 𝓝 0, ∀ P : MarkedPath (c (T.time a)),
      (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i j hij P → pullbackPath (T.map a) P ∈ O →
      HaveSameDiscs S P₀ P := by
  obtain ⟨O, hO, h⟩ := T.exists_nhds_signed_discs hij hk (by norm_num) ENNReal.ofNat_ne_top hP₀.path
    (fun x hx y h => (hS.closed x y h).1 hx) hS.antichain hP₀.low
  refine ⟨O, hO, ?_⟩
  filter_upwards [h] with a h P hP hPO W B m x hx y hy
  exact h P hP.path hPO _ _ x hx y hy (disc_classTwist_imageClass T a W
    ((injective_curve _).mem_set_image.trans (injective_curve _).mem_set_image.symm)
    ((injective_curve _).mem_set_image.trans (injective_curve _).mem_set_image.symm)) m

/-- **Signed triangles over nearby surfaces** are those of a regular family. -/
theorem exists_nhds_haveSameTriangles {m : Fin M.k} {f₁ f₂ f₃ : Flavour}
    {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)}
    (G : IsProductSetting M m f₁ f₂ f₃ S₁ S₂ S₃)
    (GX : IsProductSetting (markedMulti M (c 0)) m f₁ f₂ f₃ (markedPoint M (c 0) i j '' S₁)
      (markedPoint M (c 0) j l '' S₂) (markedPoint M (c 0) i l '' S₃))
    {L₀ : Fin N → Fin N → MarkedPath (c 0)} {K₀ : (markedMulti M (c 0)).FamilyOn}
    (hP₀ : IsLowPath (markedMultiData (c 0) Δ) 3 G.ne.1 (markedPoint M (c 0) i j '' S₁) (L₀ i j))
    (hQ₀ : IsLowPath (markedMultiData (c 0) Δ) 3 G.ne.2.1 (markedPoint M (c 0) j l '' S₂) (L₀ j l))
    (hR₀ : IsLowPath (markedMultiData (c 0) Δ) 3 G.ne.2.2 (markedPoint M (c 0) i l '' S₃) (L₀ i l))
    (hK₀ : (markedMultiData (c 0) Δ).IsRegularFamily 3 L₀ i j l K₀) :
    ∃ O₁ ∈ 𝓝 (L₀ i j), ∃ O₂ ∈ 𝓝 (L₀ j l), ∃ O₃ ∈ 𝓝 (L₀ i l),
      ∀ᶠ a in 𝓝 0, ∀ L : Fin N → Fin N → MarkedPath (c (T.time a)),
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i j G.ne.1 (L i j) →
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 j l G.ne.2.1 (L j l) →
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i l G.ne.2.2 (L i l) →
        pullbackPath (T.map a) (L i j) ∈ O₁ → pullbackPath (T.map a) (L j l) ∈ O₂ →
        pullbackPath (T.map a) (L i l) ∈ O₃ →
        HaveSameDiscs S₁ (L₀ i j) (L i j) ∧ HaveSameDiscs S₂ (L₀ j l) (L j l) ∧
          HaveSameDiscs S₃ (L₀ i l) (L i l) ∧
          ∃ K, (markedMultiData (c (T.time a)) Δ).IsRegularFamily 3 L i j l K ∧
            ∀ (W : C(M.Surface, Circle)) (B : Set (Fin N)), ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ v ∈ S₃,
              (sideRule W B _).triangles (D := markedMulti M (c (T.time a))) m K
                  (markedPoint M _ i j x) (markedPoint M _ j l y) (markedPoint M _ i l v) =
                (sideRule W B _).triangles (D := markedMulti M (c 0)) m K₀
                  (markedPoint M _ i j x) (markedPoint M _ j l y) (markedPoint M _ i l v) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨hij, hjl, hil⟩ := G.ne
  obtain ⟨O₁, hO₁, O₂, hO₂, O₃, hO₃, htri⟩ := exists_nhds_triangles_eq T hij hjl hil hp hp' G.one
    hP₀.path hQ₀.path hR₀.path (hP₀.hasPositiveIndexOn hp hp' GX.fst.closed)
    (hQ₀.hasPositiveIndexOn hp hp' GX.snd.closed) (hR₀.hasPositiveIndexOn hp hp' GX.top.closed)
    GX.triangles hK₀
  obtain ⟨D₁, hD₁, h₁⟩ := exists_nhds_haveSameDiscs T hij G.one G.fst hP₀
  obtain ⟨D₂, hD₂, h₂⟩ := exists_nhds_haveSameDiscs T hjl G.one G.snd hQ₀
  obtain ⟨D₃, hD₃, h₃⟩ := exists_nhds_haveSameDiscs T hil G.one G.top hR₀
  refine ⟨_, inter_mem hO₁ hD₁, _, inter_mem hO₂ hD₂, _, inter_mem hO₃ hD₃, ?_⟩
  filter_upwards [htri, h₁, h₂, h₃] with a htri h₁ h₂ h₃ L' hP hQ hR hPO hQO hRO
  obtain ⟨K, hK, hKc⟩ := htri L' hP.path hQ.path hR.path hPO.1 hQO.1 hRO.1
  exact ⟨h₁ _ hP hPO.2, h₂ _ hQ hQO.2, h₃ _ hR hRO.2, K, hK, fun W B x hx y hy v hv =>
    hKc W _ _ (fun k _ => (injective_curve _).mem_set_image.trans
      (injective_curve _).mem_set_image.symm) m x hx y hy v hv⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A hat top over a marked surface comes from a chain of generators of the diagram. -/
theorem exists_isHatTop_surface {X : MarkedSurface M.Surface} {P : MarkedPath X} {m : Fin M.k}
    (hij : i ≠ j) {W : C(M.Surface, Circle)} {B : Set (Fin N)}
    (h : (sideRule W B X).HasHatTop (D := markedMulti M X) m i j P) :
    ∃ θ : torsionGenerators M m i j →₀ ℤ,
      SignRule.IsHatTop (D := markedMulti M X) (sideRule W B X) m P
        (θ.equivMapDomain (torsionEquiv hij X)) := by
  obtain ⟨θ₀, hθ₀⟩ := h
  obtain ⟨θ, rfl⟩ := (Finsupp.equivCongrLeft (torsionEquiv hij X)).surjective θ₀
  exact ⟨θ, hθ₀⟩

variable {m : Fin M.k} {W : C(M.Surface, Circle)} (hc : IsSurfaceFamily univ fun t => (c t).map)
  {P₀ Q₀ R₀ : MarkedPath (c 0)}

include hc in
/-- **Changes of the upper circles** near three paths are the morphism of a regular family over
them. -/
theorem exists_nhds_sigmaHom_surfaceUpper {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}
    (H : IsUpperCorner M m S₁ S₃) (HX : ∀ X, IsUpperCorner (markedMulti M X) m
      (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
    {L₀ : Fin N → Fin N → MarkedPath (c 0)} {K₀ : (markedMulti M (c 0)).FamilyOn}
    (hQ₀ : (markedMultiData (c 0) Δ).IsRegularPath 3 j l H.product.ne.2.1 (L₀ j l))
    {θ : torsionGenerators M m j l →₀ ℤ} (hθ : SignRule.IsHatTop (D := markedMulti M (c 0))
      (sideRule W {i} (c 0)) m (L₀ j l) (θ.equivMapDomain (torsionEquiv H.product.ne.2.1 (c 0))))
    (hP₀ : IsLowPath (markedMultiData (c 0) Δ) 3 H.product.ne.1 (markedPoint M _ i j '' S₁)
      (L₀ i j))
    (hR₀ : IsLowPath (markedMultiData (c 0) Δ) 3 H.product.ne.2.2 (markedPoint M _ i l '' S₃)
      (L₀ i l))
    (hK₀ : (markedMultiData (c 0) Δ).IsRegularFamily 3 L₀ i j l K₀) :
    ∃ h₀ : (surfaceComplex (M.pair i j H.product.ne.1) W m S₁ (L₀ i j)).IsMap
        (surfaceComplex (M.pair i l H.product.ne.2.2) W m S₃ (L₀ i l))
        (surfaceUpper W {i} m K₀ S₁ S₃ θ),
      ∃ O₁ ∈ 𝓝 (L₀ i j), ∃ O₂ ∈ 𝓝 (L₀ i l), ∀ᶠ a in 𝓝 0, ∀ P R : MarkedPath (c (T.time a)),
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i j H.product.ne.1 P →
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i l H.product.ne.2.2 R →
        pullbackPath (T.map a) P ∈ O₁ → pullbackPath (T.map a) R ∈ O₂ →
        ∃ φ, IsSurfaceUpperHom W {i} m H.product.ne.1 H.product.ne.2.1 H.product.ne.2.2 S₁ S₃ Δ P R
          φ ∧ sigmaHom φ = sigmaHom (ClassComplex.hom _ h₀) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨hij, hjl, hil⟩ := H.product.ne
  have e := image_markedPoint_torsionGenerators m hjl (c 0)
  have hQ₀' := e ▸ isLowPath_of_isRegularPath hQ₀ (torsionGenerators (markedMulti M (c 0)) m j l)
  obtain ⟨O₁, hO₁, O₂, hO₂, O₃, hO₃, h⟩ :=
    exists_nhds_haveSameTriangles T H.product (e ▸ (HX (c 0)).product) hP₀ hQ₀' hR₀ hK₀
  have key : ∀ᶠ a in 𝓝 0, ∀ P R : MarkedPath (c (T.time a)),
      (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i j hij P →
      (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i l hil R →
      pullbackPath (T.map a) P ∈ O₁ → pullbackPath (T.map a) R ∈ O₃ →
      surfaceComplex (M.pair i j hij) W m S₁ P = surfaceComplex (M.pair i j hij) W m S₁ (L₀ i j) ∧
        surfaceComplex (M.pair i l hil) W m S₃ R =
          surfaceComplex (M.pair i l hil) W m S₃ (L₀ i l) ∧
        ∃ h : (surfaceComplex (M.pair i j hij) W m S₁ P).IsMap
            (surfaceComplex (M.pair i l hil) W m S₃ R) (surfaceUpper W {i} m K₀ S₁ S₃ θ),
          IsSurfaceUpperHom W {i} m hij hjl hil S₁ S₃ Δ P R (ClassComplex.hom _ h) := by
    filter_upwards [h, T.eventually_exists_isRegularPath hc hjl hp hp' hQ₀.path hO₂]
      with a h ⟨Q, hQ, hQO⟩ P R hP hR hPO hRO
    obtain ⟨L, rfl, rfl, rfl⟩ :=
      exists_trianglePaths_eq (D := markedMulti M (c (T.time a))) hij hjl P Q R
    obtain ⟨h₁, h₂, h₃, K, hK, hKc⟩ := h L hP hQ hR hPO hQO hRO
    refine ⟨h₁.surfaceComplex_eq hij W m, h₃.surfaceComplex_eq hil W m, ?_⟩
    have hu : surfaceUpper W {i} m K S₁ S₃ θ = surfaceUpper W {i} m K₀ S₁ S₃ θ :=
      congrArg (fun b => (productMap b).flip θ) (funext fun x => funext fun y => funext fun v =>
        hKc W _ x.1 x.2 y.1 y.2 v.1 v.2)
    rw [← hu]
    exact isSurfaceUpperHom_hom hij hjl hil (mem_singleton i) hij.symm hil.symm (HX _) hP hQ hR hK
      (isHatTop_surface H.product.one hjl (h₂ W {i} m) hθ)
  obtain ⟨a, ha, ⟨P, hP, hPO⟩, R, hR, hRO⟩ := (key.and
    ((T.eventually_exists_isRegularPath hc hij hp hp' hP₀.path hO₁).and
      (T.eventually_exists_isRegularPath hc hil hp hp' hR₀.path hO₃))).exists
  obtain ⟨e₁, e₂, h, -⟩ := ha P R hP hR hPO hRO
  refine ⟨isMap_of_eq e₁ e₂ HEq.rfl h, O₁, hO₁, O₃, hO₃, ?_⟩
  filter_upwards [key] with a ha P R hP hR hPO hRO
  obtain ⟨e₁, e₂, h, hφ⟩ := ha P R hP hR hPO hRO
  exact ⟨_, hφ, sigmaHom_hom_eq e₁ e₂ HEq.rfl⟩

include hc in
/-- **Changes of the upper circles** are locally constant. -/
theorem exists_nhds_isSurfaceUpperHom {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}
    (H : IsUpperCorner M m S₁ S₃) (HX : ∀ X, IsUpperCorner (markedMulti M X) m
      (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
    (hQ₀ : (markedMultiData (c 0) Δ).IsRegularPath 3 j l H.product.ne.2.1 Q₀)
    (htop : (sideRule W {i} (c 0)).HasHatTop (D := markedMulti M (c 0)) m j l Q₀)
    (hP₀ : IsLowPath (markedMultiData (c 0) Δ) 3 H.product.ne.1 (markedPoint M _ i j '' S₁) P₀)
    (hR₀ : IsLowPath (markedMultiData (c 0) Δ) 3 H.product.ne.2.2 (markedPoint M _ i l '' S₃) R₀) :
    ∃ e : (surfaceComplex (M.pair i j H.product.ne.1) W m S₁ P₀).group ⟶
        (surfaceComplex (M.pair i l H.product.ne.2.2) W m S₃ R₀).group,
      ∃ O₁ ∈ 𝓝 P₀, ∃ O₂ ∈ 𝓝 R₀, ∀ᶠ a in 𝓝 0, ∀ P R : MarkedPath (c (T.time a)),
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i j H.product.ne.1 P →
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i l H.product.ne.2.2 R →
        pullbackPath (T.map a) P ∈ O₁ → pullbackPath (T.map a) R ∈ O₂ →
        ∃ φ, IsSurfaceUpperHom W {i} m H.product.ne.1 H.product.ne.2.1 H.product.ne.2.2 S₁ S₃ Δ P R
          φ ∧ sigmaHom φ = sigmaHom e := by
  obtain ⟨hij, hjl, hil⟩ := H.product.ne
  obtain ⟨θ, hθ⟩ := exists_isHatTop_surface hjl htop
  obtain ⟨L, K₀, rfl, rfl, rfl, hK₀⟩ :=
    exists_isRegularFamily_of_isPath hij hjl hil hP₀.path hQ₀.path hR₀.path
  obtain ⟨h₀, h⟩ := exists_nhds_sigmaHom_surfaceUpper T hc H HX hQ₀ hθ hP₀ hR₀ hK₀
  exact ⟨_, h⟩

include hc in
/-- **Changes of the lower circles** are locally constant. -/
theorem exists_nhds_isSurfaceLowerHom {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)}
    (H : IsLowerCorner M m S₂ S₃) (HX : ∀ X, IsLowerCorner (markedMulti M X) m
      (markedPoint M X j l '' S₂) (markedPoint M X i l '' S₃))
    (hP₀ : (markedMultiData (c 0) Δ).IsRegularPath 3 i j H.product.ne.1 P₀)
    (htop : (sideRule W {i, j} (c 0)).HasHatTop (D := markedMulti M (c 0)) m i j P₀)
    (hQ₀ : IsLowPath (markedMultiData (c 0) Δ) 3 H.product.ne.2.1 (markedPoint M _ j l '' S₂) Q₀)
    (hR₀ : IsLowPath (markedMultiData (c 0) Δ) 3 H.product.ne.2.2 (markedPoint M _ i l '' S₃) R₀) :
    ∃ e : (surfaceComplex (M.pair j l H.product.ne.2.1) W m S₂ Q₀).group ⟶
        (surfaceComplex (M.pair i l H.product.ne.2.2) W m S₃ R₀).group,
      ∃ O₁ ∈ 𝓝 Q₀, ∃ O₂ ∈ 𝓝 R₀, ∀ᶠ a in 𝓝 0, ∀ Q R : MarkedPath (c (T.time a)),
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 j l H.product.ne.2.1 Q →
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i l H.product.ne.2.2 R →
        pullbackPath (T.map a) Q ∈ O₁ → pullbackPath (T.map a) R ∈ O₂ →
        ∃ φ, IsSurfaceLowerHom W {i, j} m H.product.ne.1 H.product.ne.2.1 H.product.ne.2.2 S₂ S₃ Δ Q
          R φ ∧ sigmaHom φ = sigmaHom e := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨hij, hjl, hil⟩ := H.product.ne
  obtain ⟨θ, hθ⟩ := exists_isHatTop_surface hij htop
  obtain ⟨n, hn⟩ := SignRule.IsHatTop.exists_hasParity (D := markedMulti M (c 0))
    (J := fun _ _ => P₀) (isLawful_twist_absoluteRule (D := markedMulti M (c 0)) _ m) hP₀ hθ
  have e := image_markedPoint_torsionGenerators m hij (c 0)
  have hP₀' := e ▸ isLowPath_of_isRegularPath hP₀ (torsionGenerators (markedMulti M (c 0)) m i j)
  obtain ⟨L, K₀, rfl, rfl, rfl, hK₀⟩ :=
    exists_isRegularFamily_of_isPath hij hjl hil hP₀.path hQ₀.path hR₀.path
  obtain ⟨O₁, hO₁, O₂, hO₂, O₃, hO₃, h⟩ :=
    exists_nhds_haveSameTriangles T H.product (e ▸ (HX (c 0)).product) hP₀' hQ₀ hR₀ hK₀
  have key : ∀ᶠ a in 𝓝 0, ∀ Q R : MarkedPath (c (T.time a)),
      (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 j l hjl Q →
      (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i l hil R →
      pullbackPath (T.map a) Q ∈ O₂ → pullbackPath (T.map a) R ∈ O₃ →
      surfaceComplex (M.pair j l hjl) W m S₂ Q = surfaceComplex (M.pair j l hjl) W m S₂ (L j l) ∧
        surfaceComplex (M.pair i l hil) W m S₃ R =
          surfaceComplex (M.pair i l hil) W m S₃ (L i l) ∧
        ∃ h : (surfaceComplex (M.pair j l hjl) W m S₂ Q).IsMap
            (surfaceComplex (M.pair i l hil) W m S₃ R) (surfaceLower W {i, j} m K₀ S₂ S₃ n θ),
          IsSurfaceLowerHom W {i, j} m hij hjl hil S₂ S₃ Δ Q R (ClassComplex.hom _ h) := by
    filter_upwards [h, T.eventually_exists_isRegularPath hc hij hp hp' hP₀.path hO₁]
      with a h ⟨P, hP, hPO⟩ Q R hQ hR hQO hRO
    obtain ⟨L, rfl, rfl, rfl⟩ :=
      exists_trianglePaths_eq (D := markedMulti M (c (T.time a))) hij hjl P Q R
    obtain ⟨h₁, h₂, h₃, K, hK, hKc⟩ := h L hP hQ hR hPO hQO hRO
    refine ⟨h₂.surfaceComplex_eq hjl W m, h₃.surfaceComplex_eq hil W m, ?_⟩
    have hu : surfaceLower W {i, j} m K S₂ S₃ n θ = surfaceLower W {i, j} m K₀ S₂ S₃ n θ :=
      congrArg (fun b => productMap b θ ∘ₗ (absoluteRule M.Surface M.d).involution S₂ ^ n)
        (funext fun x => funext fun y => funext fun v => hKc W _ x.1 x.2 y.1 y.2 v.1 v.2)
    have hl : l ∉ ({i, j} : Set (Fin N)) := by simp [hil.symm, hjl.symm]
    rw [← hu]
    exact isSurfaceLowerHom_hom hij hjl hil (mem_insert i {j}) (mem_insert_of_mem i rfl) hl (HX _)
      hP hQ hR hK (isHatTop_surface H.product.one hij (h₁ W {i, j} m) hθ)
      (hasParity_surface hij (h₁ W {i, j} m) hn)
  obtain ⟨a, ha, ⟨Q, hQ, hQO⟩, R, hR, hRO⟩ := (key.and
    ((T.eventually_exists_isRegularPath hc hjl hp hp' hQ₀.path hO₂).and
      (T.eventually_exists_isRegularPath hc hil hp hp' hR₀.path hO₃))).exists
  obtain ⟨e₁, e₂, h, -⟩ := ha Q R hQ hR hQO hRO
  refine ⟨ClassComplex.hom _ (isMap_of_eq e₁ e₂ HEq.rfl h), O₂, hO₂, O₃, hO₃, ?_⟩
  filter_upwards [key] with a ha Q R hQ hR hQO hRO
  obtain ⟨e₁, e₂, h, hφ⟩ := ha Q R hQ hR hQO hRO
  exact ⟨_, hφ, sigmaHom_hom_eq e₁ e₂ HEq.rfl⟩

end Nearby

end RefinedNotions.SignedNaturality
