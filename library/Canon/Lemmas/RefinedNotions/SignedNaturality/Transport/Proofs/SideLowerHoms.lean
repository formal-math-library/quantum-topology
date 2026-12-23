/-
Changes of the lower circles for lower and upper families.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideUniqueness
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SideTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.LowerCornerHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SideHoms

/-!
# Changes of the lower circles

For two related lower families of circles and an upper one with sets of generators there is a
morphism of the signed groups of any two paths over one marked surface: for regular paths it is the
class of the signed triangles with a hat top.  These morphisms are isomorphisms, and they commute
with the isomorphisms of paths and with the identifications over different marked surfaces.

## Main definitions

* `RefinedNotions.SignedNaturality.sideLowerHom`: the morphisms.

## Main results

* `RefinedNotions.SignedNaturality.sideLowerHom_eq`: the morphisms of regular paths.
* `RefinedNotions.SignedNaturality.isIso_sideLowerHom`: they are isomorphisms.
* `RefinedNotions.SignedNaturality.signedTransport_comp_sideLowerHom`: other marked surfaces.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Paths

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {i j l : Fin N}
  {W : C(D.Surface, Circle)} {A B : Set (Fin D.d → Circle → D.Surface)}

/-- Changes of paths when other families count that are not those of the strips. -/
theorem IsPathChange.exists_classTwist {hij : i ≠ j} {P Q : D.PathOn} {S : Set (D.Generator i j)}
    (hi : D.curve i ∈ A ↔ D.curve i ∈ B) (hj : D.curve j ∈ A ↔ D.curve j ∈ B)
    (hd : ∀ P, ((absoluteRule _ _).twist (classTwist W A)).differential m P S =
      ((absoluteRule _ _).twist (classTwist W B)).differential m P S)
    {κ : (((absoluteRule _ _).twist (classTwist W B)).pathComplex m P S).group ⟶
      (((absoluteRule _ _).twist (classTwist W B)).pathComplex m Q S).group}
    (h : IsPathChange (classTwist W B) Δ m hij P Q κ) :
    ∃ ψ, IsPathChange (classTwist W A) Δ m hij P Q ψ ∧
      ψ ≫ ClassComplex.hom _ (SignRule.isCarriedBy_pathComplex (hd Q)).isMap =
        ClassComplex.hom _ (SignRule.isCarriedBy_pathComplex (hd P)).isMap ≫ κ := by
  obtain ⟨K, hK, f, rfl⟩ := h
  have e : stripMap (classTwist W A) m K S = stripMap (classTwist W B) m K S :=
    congrArg matrixMap (funext₂ fun _ _ => strips_classTwist_congr hi hj _ _ _ _)
  have k := SignRule.isCarriedBy_pathComplex (hd P)
  have k' := SignRule.isCarriedBy_pathComplex (hd Q)
  have hff : ∀ x v : S, stripMap (classTwist W B) m K S (.single (id x) 1) (id v) =
      ((1 : S → ℤˣ) x : ℤ) * ((1 : S → ℤˣ) v : ℤ) *
        stripMap (classTwist W A) m K S (.single x 1) v := fun x v => by
    rw [e]
    simp
  have hm := k.isMap_of k' hff (fun _ v _ => ⟨v, rfl⟩) f
  exact ⟨_, ⟨K, hK, hm, rfl⟩, k.hom_comp_hom_of k' hff (fun _ v _ => ⟨v, rfl⟩) hm f⟩

variable {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)}
  (H : IsSideSetting D m .hat T T' S) {Q Q' R : D.PathOn}
include H

/-- **Changes of the lower circles** after changes of paths. -/
theorem change_comp_lower_of_isSideSetting (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T')
    (hiA : D.curve i ∈ A) (hjA : D.curve j ∈ A) (hlA : D.curve l ∉ A) {hij : i ≠ j} {hjl : j ≠ l}
    {hil : i ≠ l} (hQ : Δ.IsRegularPath 3 j l hjl Q) (hQ' : Δ.IsRegularPath 3 j l hjl Q')
    (hR : Δ.IsRegularPath 3 i l hil R)
    {κ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S j l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q' (S j l)).group}
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S j l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q' (S j l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    (hκ : IsPathChange (classTwist W A) Δ m hjl Q Q' κ)
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hij Q R φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hij Q' R φ') :
    κ ≫ φ' = φ := by
  have e : D.curve j ∈ ({D.curve l}ᶜ : Set _) ↔ D.curve j ∈ A :=
    iff_of_true (curve_ne D hjl.symm) hjA
  have e' : D.curve l ∈ ({D.curve l}ᶜ : Set _) ↔ D.curve l ∈ A := iff_of_false (fun h => h rfl) hlA
  have h := haveSameCounts_classTwist (W := W) (m := m) (A := {D.curve l}ᶜ) (B := A)
    (iff_of_true (curve_ne D hil.symm) hiA) e e' (absoluteRule _ _)
  obtain ⟨κ₀, hκ₀, e₀⟩ := hκ.exists_classTwist e e' (h.second · (S j l))
  obtain ⟨ψ, hψ, e₁⟩ := h.exists_isLowerHom hφ
  obtain ⟨ψ', hψ', e₂⟩ := h.exists_isLowerHom hφ'
  have hc : κ₀ ≫ ψ' = ψ := change_comp_lower (fun a ha b hb => iff_of_true ha hb)
    (H.halfLower hl) hj hi (H.matches_lower hj hi hl hij.symm) (H.matches_lower hi hj hl hij) hQ' hR
    hψ' hQ hκ₀ hψ
  have := (SignRule.isCarriedBy_pathComplex (h.second Q (S j l))).isIso_hom fun x => ⟨x, rfl⟩
  refine (cancel_epi (ClassComplex.hom _ (SignRule.isCarriedBy_pathComplex
    (h.second Q (S j l))).isMap)).1 ?_
  rw [← e₁, ← hc, Category.assoc, e₂, ← Category.assoc, ← e₀, Category.assoc]

end Paths

variable {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {T T' : Set (Fin N)}
  {S : ∀ a b : Fin N, Set (M.Generator a b)} (H : IsSideSetting M m .hat T T' S)
  (W : C(M.Surface, Circle)) {i j l : Fin N} (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T')
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include H hi hj hl in
/-- Changes of the lower circles are unique and commute with changes of paths. -/
theorem hasChangedLowerHoms_of_isSideSetting : HasChangedLowerHoms
    (classTwist W (M.curve '' {i, j})) m hij hjl hil (S j l) (S i l) := by
  have hc := injective_curve M
  have hiA : M.curve i ∈ M.curve '' {i, j} := mem_image_of_mem _ (mem_insert i {j})
  have hjA : M.curve j ∈ M.curve '' {i, j} := mem_image_of_mem _ (mem_insert_of_mem i rfl)
  have hlA : M.curve l ∉ M.curve '' {i, j} := fun h =>
    absurd (hc.mem_set_image.1 h) (by simp [hil.symm, hjl.symm])
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := M)
  exact {
    corner := isLowerCorner (H.halfLower hl) Δ hi hj hij
    hasHatTop Δ P hP := ((hasTops_of_isSide M Δ m T H.one H.lower).hasHatTop hi hj hP).imp fun _ =>
      (isHatTop_twist_iff (iff_of_true hiA hjA)).2
    eq Δ Q R hQ hR φ φ' hφ hφ' :=
      eq_lower_of_isSideSetting H hi hj hl hiA hjA hlA hQ hR hφ hφ'
    change_comp hQ hQ' hR ψ φ φ' hψ hφ hφ' :=
      change_comp_lower_of_isSideSetting H hi hj hl hiA hjA hlA hQ hQ' hR hψ hφ hφ' }

/-- The changes of the lower circles for regular paths. -/
def sideLowerMap : RegularMap (sideTheory H W hj hl hjl) (sideTheory H W hi hl hil) :=
  lowerMap (fun X => hasChangedLowerHoms_of_isSideSetting (H.marked X) _ hi hj hl hij hjl hil)
    (hasTranslateIsos (D := M.pair j l hjl) W H.one m (H.isDiscSetting hj hl hjl))
    (hasTranslateIsos (D := M.pair i l hil) W H.one m (H.isDiscSetting hi hl hil))
    (hasChangedLowerHoms_of_isSideSetting H W hi hj hl hij hjl hil).corner
    (nonempty_multiAnalyticData (D := M)).some

variable {X Y : MarkedSurface M.Surface}

/-- **A change of the lower circles.** -/
def sideLowerHom (r : PathDatum (D := M.pair j l hjl) (S j l) X)
    (q : PathDatum (D := M.pair i l hil) (S i l) X) :
    (surfaceComplex (M.pair j l hjl) W m (S j l) r.2.1).group ⟶
      (surfaceComplex (M.pair i l hil) W m (S i l) q.2.1).group :=
  (sideLowerMap H W hi hj hl hij hjl hil).pathHom r q

/-- Changes of the lower circles after changes of the path. -/
theorem signedPathIso_comp_sideLowerHom
    (hS : IsDiscSetting (M.pair j l hjl) .hat (S j l))
    (r r' : PathDatum (D := M.pair j l hjl) (S j l) X)
    (q : PathDatum (D := M.pair i l hil) (S i l) X) :
    (signedPathIso (D := M.pair j l hjl) W m H.one hS r r').hom ≫
      sideLowerHom H W hi hj hl hij hjl hil r' q =
        sideLowerHom H W hi hj hl hij hjl hil r q :=
  (sideLowerMap H W hi hj hl hij hjl hil).pathIso_comp_pathHom r r' q

/-- Changes of the lower circles before changes of the path. -/
theorem sideLowerHom_comp_signedPathIso
    (hS : IsDiscSetting (M.pair i l hil) .hat (S i l))
    (r : PathDatum (D := M.pair j l hjl) (S j l) X)
    (q q' : PathDatum (D := M.pair i l hil) (S i l) X) :
    sideLowerHom H W hi hj hl hij hjl hil r q ≫
      (signedPathIso (D := M.pair i l hil) W m H.one hS q q').hom =
        sideLowerHom H W hi hj hl hij hjl hil r q' :=
  (sideLowerMap H W hi hj hl hij hjl hil).pathHom_comp_pathIso r q q'

/-- **Changes of the lower circles** commute with the identifications. -/
theorem signedTransport_comp_sideLowerHom
    (hord : HasDomainOrder (M.pair j l hjl) (S j l))
    (hord' : HasDomainOrder (M.pair i l hil) (S i l))
    (r : PathDatum (D := M.pair j l hjl) (S j l) X)
    (r' : PathDatum (D := M.pair j l hjl) (S j l) Y)
    (q : PathDatum (D := M.pair i l hil) (S i l) X)
    (q' : PathDatum (D := M.pair i l hil) (S i l) Y) :
    (signedTransport (D := M.pair j l hjl) W m H.one (H.closed j hj l hl hjl) hord r r').hom ≫
        sideLowerHom H W hi hj hl hij hjl hil r' q' =
      sideLowerHom H W hi hj hl hij hjl hil r q ≫
        (signedTransport (D := M.pair i l hil) W m H.one (H.closed i hi l hl hil) hord' q
          q').hom :=
  PathTheory.transport_comp H.one (H.closed j hj l hl hjl) hord (H.closed i hi l hl hil) hord'
    (RegularMap.isCoherentMap (isContinuous_signedTheory _ _ _ hord)
      (isContinuous_signedTheory _ _ _ hord') (isContinuous_lowerMap _ _ _ _ _ :
        (sideLowerMap H W hi hj hl hij hjl hil).IsContinuous)) r r' q q'

variable {Δ : MultiAnalyticData M} {r : PathDatum (D := M.pair j l hjl) (S j l) X}
  {q : PathDatum (D := M.pair i l hil) (S i l) X}

/-- **The change of the lower circles** for two regular paths. -/
theorem sideLowerHom_eq (hr : (markedMultiData X Δ).IsRegularPath 3 j l hjl r.2.1)
    (hq : (markedMultiData X Δ).IsRegularPath 3 i l hil q.2.1)
    {φ : (surfaceComplex (M.pair j l hjl) W m (S j l) r.2.1).group ⟶
      (surfaceComplex (M.pair i l hil) W m (S i l) q.2.1).group}
    (hφ : IsSurfaceLowerHom (M := M) W {i, j} m hij hjl hil (S j l) (S i l) Δ r.2.1 q.2.1 φ) :
    sideLowerHom H W hi hj hl hij hjl hil r q = φ := by
  have h := isSurfaceRegular_pairData hr
  have h' := isSurfaceRegular_pairData hq
  let r' : PathDatum (D := M.pair j l hjl) (S j l) X := ⟨_, lowPathOf (S j l) hr⟩
  let q' : PathDatum (D := M.pair i l hil) (S i l) X := ⟨_, lowPathOf (S i l) hq⟩
  let f := sideLowerMap H W hi hj hl hij hjl hil
  have e : f.pathHom r' q' = φ := pathHom_lowerMap_eq _ _ _ _ _ hr hq hφ
  exact (f.pathHom_eq_dataHom r q (isSurfaceRegular_of_isPath h r.2.2.1)
    (isSurfaceRegular_of_isPath h' q.2.2.1)).trans ((f.dataHom_congr _ h _ h').trans
      ((f.pathHom_eq_dataHom r' q' h h').symm.trans e))

/-- **Changes of the lower circles** are isomorphisms. -/
theorem isIso_sideLowerHom : IsIso (sideLowerHom H W hi hj hl hij hjl hil r q) := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := M)
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData X Δ) hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData X Δ) hil
  have HX := H.marked X
  have hc := injective_curve (markedMulti M X)
  obtain ⟨φ, hφ⟩ := (hasChangedLowerHoms_of_isSideSetting HX
    (W.comp (X.map.symm.toHomeomorph : C(X.Carrier, M.Surface))) hi hj hl hij hjl
      hil).exists_isSurfaceLowerHom hQ hR (mem_insert i {j}) (mem_insert_of_mem i rfl)
        (by simp [hil.symm, hjl.symm])
  have hφ' : IsIso φ := hφ.isIso fun ψ hψ => isIso_lower_of_isSideSetting HX hi hj hl
    (mem_image_of_mem _ (mem_insert i {j})) (mem_image_of_mem _ (mem_insert_of_mem i rfl))
    (fun h => absurd (hc.mem_set_image.1 h) (by simp [hil.symm, hjl.symm])) hQ hR hψ
  let r' : PathDatum (D := M.pair j l hjl) (S j l) X := ⟨_, lowPathOf (S j l) hQ⟩
  let q' : PathDatum (D := M.pair i l hil) (S i l) X := ⟨_, lowPathOf (S i l) hR⟩
  have e : sideLowerHom H W hi hj hl hij hjl hil r' q' = φ :=
    sideLowerHom_eq H W hi hj hl hij hjl hil hQ hR hφ
  rw [← signedPathIso_comp_sideLowerHom H W hi hj hl hij hjl hil (H.isDiscSetting hj hl hjl) r r'
    q, ← sideLowerHom_comp_signedPathIso H W hi hj hl hij hjl hil (H.isDiscSetting hi hl hil) r'
    q' q, e]
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' hφ' (Iso.isIso_hom _))

end RefinedNotions.SignedNaturality
