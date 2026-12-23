/-
Changes of the upper circles for lower and upper families.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.UpperPathHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SideHoms

/-!
# Changes of the upper circles

For a lower and two related upper families of circles with sets of generators there is a morphism of
the signed groups of any two paths over one marked surface: for regular paths it is the class of the
signed triangles with a hat top.  These morphisms are isomorphisms, and they commute with the
isomorphisms of paths.

## Main definitions

* `RefinedNotions.SignedNaturality.sideUpperHom`: the morphisms.

## Main results

* `RefinedNotions.SignedNaturality.sideUpperHom_eq`: the morphisms of regular paths.
* `RefinedNotions.SignedNaturality.isIso_sideUpperHom`: they are isomorphisms.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {T T' : Set (Fin N)}
  {S : ∀ a b : Fin N, Set (M.Generator a b)} (H : IsSideSetting M m .hat T T' S)
  (W : C(M.Surface, Circle)) {i j l : Fin N} (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T')
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include H hi hj hl in
/-- Changes of the upper circles are unique and commute with changes of paths. -/
theorem hasChangedHoms_of_isSideSetting : HasChangedHoms (classTwist W (M.curve '' {i})) m hij hjl
    hil (S i j) (S i l) := by
  have hA := mem_image_singleton_congr M i
  have H' := H.halfUpper hi
  have h₁ := H.matches_upper hi hj hl hjl
  have h₂ := H.matches_upper hi hl hj hjl.symm
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := M)
  exact {
    corner := isUpperCorner H' Δ hj hl hjl
    hasHatTop Δ Q hQ := (hasTops_of_isHalfSetting Δ H' W hA).hasHatTop hj hl hQ
    eq Δ P R hP hR φ φ' hφ hφ' := eq_upper hA H' hj hl h₁ h₂ hP hR hφ hφ'
    change_comp hP hP' hR ψ φ φ' hψ hφ hφ' :=
      change_comp_upper hA H' hj hl h₁ h₂ hP' hR hφ' hP hψ hφ }

/-- The theory of the regular paths of a lower and an upper family. -/
abbrev sideTheory {i j : Fin N} (hi : i ∈ T) (hj : j ∈ T') (hij : i ≠ j) :
    RegularTheory (D := M.pair i j hij) (S i j) SignedGroup :=
  signedTheory (D := M.pair i j hij) (hasTranslateIsos (D := M.pair i j hij) W H.one m
    (H.isDiscSetting hi hj hij)) H.one (H.isDiscSetting hi hj hij)

variable {X Y : MarkedSurface M.Surface}

/-- **A change of the upper circles.** -/
def sideUpperHom (r : PathDatum (D := M.pair i j hij) (S i j) X)
    (q : PathDatum (D := M.pair i l hil) (S i l) X) :
    (surfaceComplex (M.pair i j hij) W m (S i j) r.2.1).group ⟶
      (surfaceComplex (M.pair i l hil) W m (S i l) q.2.1).group :=
  upperPathHom
    (fun X => hasChangedHoms_of_isSideSetting (H.marked X) _ hi hj hl hij hjl hil)
    (hasChangedHoms_of_isSideSetting H W hi hj hl hij hjl hil).corner r q

/-- Changes of the upper circles after changes of the path. -/
theorem signedPathIso_comp_sideUpperHom
    (hS : IsDiscSetting (M.pair i j hij) .hat (S i j))
    (r r' : PathDatum (D := M.pair i j hij) (S i j) X)
    (q : PathDatum (D := M.pair i l hil) (S i l) X) :
    (signedPathIso (D := M.pair i j hij) W m H.one hS r r').hom ≫
      sideUpperHom H W hi hj hl hij hjl hil r' q =
        sideUpperHom H W hi hj hl hij hjl hil r q :=
  signedPathIso_comp_upperPathHom _ _ H.one hS r r' q

/-- Changes of the upper circles before changes of the path. -/
theorem sideUpperHom_comp_signedPathIso
    (hS : IsDiscSetting (M.pair i l hil) .hat (S i l))
    (r : PathDatum (D := M.pair i j hij) (S i j) X)
    (q q' : PathDatum (D := M.pair i l hil) (S i l) X) :
    sideUpperHom H W hi hj hl hij hjl hil r q ≫
      (signedPathIso (D := M.pair i l hil) W m H.one hS q q').hom =
        sideUpperHom H W hi hj hl hij hjl hil r q' :=
  upperPathHom_comp_signedPathIso _ _ H.one hS r q q'

variable {Δ : MultiAnalyticData M} {r : PathDatum (D := M.pair i j hij) (S i j) X}
  {q : PathDatum (D := M.pair i l hil) (S i l) X}

/-- **The change of the upper circles** for two regular paths. -/
theorem sideUpperHom_eq (hr : (markedMultiData X Δ).IsRegularPath 3 i j hij r.2.1)
    (hq : (markedMultiData X Δ).IsRegularPath 3 i l hil q.2.1)
    {φ : (surfaceComplex (M.pair i j hij) W m (S i j) r.2.1).group ⟶
      (surfaceComplex (M.pair i l hil) W m (S i l) q.2.1).group}
    (hφ : IsSurfaceUpperHom (M := M) W {i} m hij hjl hil (S i j) (S i l) Δ r.2.1 q.2.1 φ) :
    sideUpperHom H W hi hj hl hij hjl hil r q = φ :=
  upperPathHom_eq _ _ hr hq hφ

/-- **Changes of the upper circles** are isomorphisms. -/
theorem isIso_sideUpperHom : IsIso (sideUpperHom H W hi hj hl hij hjl hil r q) := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := M)
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData X Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData X Δ) hil
  have HX := H.marked X
  obtain ⟨φ, hφ⟩ := (hasChangedHoms_of_isSideSetting HX (W.comp (X.map.symm.toHomeomorph :
    C(X.Carrier, M.Surface))) hi hj hl hij hjl hil).exists_isSurfaceUpperHom hP hR (mem_singleton i)
      hij.symm hil.symm
  have hφ' : IsIso φ := hφ.isIso fun ψ hψ => isIso_upper (mem_image_singleton_congr _ i)
    (HX.halfUpper hi) hj hl (HX.matches_upper hi hj hl hjl) (HX.matches_upper hi hl hj hjl.symm) hP
    hR hψ
  let r' : PathDatum (D := M.pair i j hij) (S i j) X := ⟨_, lowPathOf (S i j) hP⟩
  let q' : PathDatum (D := M.pair i l hil) (S i l) X := ⟨_, lowPathOf (S i l) hR⟩
  have e : sideUpperHom H W hi hj hl hij hjl hil r' q' = φ :=
    sideUpperHom_eq H W hi hj hl hij hjl hil hP hR hφ
  rw [← signedPathIso_comp_sideUpperHom H W hi hj hl hij hjl hil (H.isDiscSetting hi hj hij) r r'
    q, ← sideUpperHom_comp_signedPathIso H W hi hj hl hij hjl hil (H.isDiscSetting hi hl hil) r'
    q' q, e]
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' hφ' (Iso.isIso_hom _))

end RefinedNotions.SignedNaturality
