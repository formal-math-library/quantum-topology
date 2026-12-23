/-
Morphisms of hat tops commute with the identifications of paths.
-/
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CornerHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SignedPaths

/-!
# Morphisms of hat tops and identifications

Let hat tops of the second of three pairs of families of circles make unique morphisms of regular
paths over all marked surfaces.  Then there is a morphism of the signed groups of any two paths over
one marked surface: for regular paths it is the class of the signed triangles with a hat top.  These
morphisms commute with the isomorphisms of paths and with the identifications over different marked
surfaces.

## Main definitions

* `RefinedNotions.SignedNaturality.upperPathHom`: the morphisms.

## Main results

* `RefinedNotions.SignedNaturality.upperPathHom_eq`: the morphisms of regular paths.
* `RefinedNotions.SignedNaturality.signedTransport_comp_upperPathHom`: other marked surfaces.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The morphism of two regular paths does not depend on the data. -/
theorem RegularMap.dataHom_congr {N : ℕ} {M : MultiDiagram N} {i j i' j' : Fin N} {hij : i ≠ j}
    {hij' : i' ≠ j'} {S : Set (M.Generator i j)} {S' : Set (M.Generator i' j')} {C : Type*}
    [Category C] {F : RegularTheory (D := M.pair i j hij) S C}
    {G : RegularTheory (D := M.pair i' j' hij') S' C} (φ : RegularMap F G)
    {X : MarkedSurface M.Surface} {P : SurfacePath (M.pair i j hij) X}
    {Q : SurfacePath (M.pair i' j' hij') X} {A B : AnalyticData (M.pair i j hij)}
    {A' B' : AnalyticData (M.pair i' j' hij')} (h : F.IsRegular A P) (g : F.IsRegular B P)
    (h' : G.IsRegular A' Q) (g' : G.IsRegular B' Q) : φ.dataHom h h' = φ.dataHom g g' := by
  rw [← φ.iso_comp_dataHom h g h', F.iso_self, Iso.refl_hom, Category.id_comp,
    ← φ.dataHom_comp_iso g h' g', G.iso_self, Iso.refl_hom, Category.comp_id]

variable {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {W : C(M.Surface, Circle)} {i j l : Fin N}
  {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {S₁ : Set (M.Generator i j)}
  {S₃ : Set (M.Generator i l)}
  (HX : ∀ X : MarkedSurface M.Surface, HasChangedHoms (D := markedMulti M X) (sideTwist W {i} X) m
    hij hjl hil (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
  (HM : IsUpperCorner M m S₁ S₃)

/-- The morphisms of hat tops for regular paths. -/
def upperPathMap : RegularMap
    (signedTheory (D := M.pair i j hij) (hasTranslateIsos (D := M.pair i j hij) W HM.product.one
      m HM.product.fst) HM.product.one HM.product.fst)
    (signedTheory (D := M.pair i l hil) (hasTranslateIsos (D := M.pair i l hil) W HM.product.one
      m HM.product.top) HM.product.one HM.product.top) :=
  upperMap HX _ _ HM (nonempty_multiAnalyticData (D := M)).some

variable {X Y : MarkedSurface M.Surface}

/-- **The morphism of hat tops** for two paths. -/
def upperPathHom (r : PathDatum (D := M.pair i j hij) S₁ X)
    (q : PathDatum (D := M.pair i l hil) S₃ X) :
    (surfaceComplex (M.pair i j hij) W m S₁ r.2.1).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ q.2.1).group :=
  (upperPathMap HX HM).pathHom r q

/-- Morphisms of hat tops after changes of the path. -/
theorem signedPathIso_comp_upperPathHom (hk : M.k = 1)
    (hS : IsDiscSetting (M.pair i j hij) .hat S₁) (r r' : PathDatum (D := M.pair i j hij) S₁ X)
    (q : PathDatum (D := M.pair i l hil) S₃ X) :
    (signedPathIso (D := M.pair i j hij) W m hk hS r r').hom ≫ upperPathHom HX HM r' q =
      upperPathHom HX HM r q :=
  (upperPathMap HX HM).pathIso_comp_pathHom r r' q

/-- Morphisms of hat tops before changes of the path. -/
theorem upperPathHom_comp_signedPathIso (hk : M.k = 1)
    (hS : IsDiscSetting (M.pair i l hil) .hat S₃) (r : PathDatum (D := M.pair i j hij) S₁ X)
    (q q' : PathDatum (D := M.pair i l hil) S₃ X) :
    upperPathHom HX HM r q ≫ (signedPathIso (D := M.pair i l hil) W m hk hS q q').hom =
      upperPathHom HX HM r q' :=
  (upperPathMap HX HM).pathHom_comp_pathIso r q q'

/-- **Morphisms of hat tops** commute with the identifications. -/
theorem signedTransport_comp_upperPathHom (hk : M.k = 1) {hS hS'}
    (hord : HasDomainOrder (M.pair i j hij) S₁) (hord' : HasDomainOrder (M.pair i l hil) S₃)
    (r : PathDatum (D := M.pair i j hij) S₁ X) (r' : PathDatum (D := M.pair i j hij) S₁ Y)
    (q : PathDatum (D := M.pair i l hil) S₃ X) (q' : PathDatum (D := M.pair i l hil) S₃ Y) :
    (signedTransport (D := M.pair i j hij) W m hk hS hord r r').hom ≫
        upperPathHom HX HM r' q' =
      upperPathHom HX HM r q ≫
        (signedTransport (D := M.pair i l hil) W m hk hS' hord' q q').hom :=
  PathTheory.transport_comp hk hS hord hS' hord'
    (RegularMap.isCoherentMap (isContinuous_signedTheory _ _ _ hord)
      (isContinuous_signedTheory _ _ _ hord')
      (isContinuous_upperMap _ _ _ _ _ : (upperPathMap HX HM).IsContinuous)) r r' q q'

variable {Δ : MultiAnalyticData M} {r : PathDatum (D := M.pair i j hij) S₁ X}
  {q : PathDatum (D := M.pair i l hil) S₃ X}

/-- **The morphism of hat tops** for two regular paths. -/
theorem upperPathHom_eq (hr : (markedMultiData X Δ).IsRegularPath 3 i j hij r.2.1)
    (hq : (markedMultiData X Δ).IsRegularPath 3 i l hil q.2.1)
    {φ : (surfaceComplex (M.pair i j hij) W m S₁ r.2.1).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ q.2.1).group}
    (hφ : IsSurfaceUpperHom (M := M) W {i} m hij hjl hil S₁ S₃ Δ r.2.1 q.2.1 φ) :
    upperPathHom HX HM r q = φ := by
  have h := isSurfaceRegular_pairData hr
  have h' := isSurfaceRegular_pairData hq
  let r' : PathDatum (D := M.pair i j hij) S₁ X := ⟨_, lowPathOf S₁ hr⟩
  let q' : PathDatum (D := M.pair i l hil) S₃ X := ⟨_, lowPathOf S₃ hq⟩
  let f := upperPathMap HX HM
  have e : f.pathHom r' q' = φ := pathHom_upperMap_eq _ _ _ _ _ hr hq hφ
  exact (f.pathHom_eq_dataHom r q (isSurfaceRegular_of_isPath h r.2.2.1)
    (isSurfaceRegular_of_isPath h' q.2.2.1)).trans ((f.dataHom_congr _ h _ h').trans
      ((f.pathHom_eq_dataHom r' q' h h').symm.trans e))

end RefinedNotions.SignedNaturality
