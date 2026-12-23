/-
Composites of changes of the lower and of the upper circles for all paths.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceComposites
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceFaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SideLowerHoms

/-!
# Composites of changes of circles for all paths

For lower and upper families of circles and any paths over one marked surface, two changes of the
upper circles are one change, two changes of the lower circles are one change, and changes of the
lower circles commute with changes of the upper ones.  The paths may be moved to regular ones, for
which the changes are classes of signed triangles.

## Main results

* `RefinedNotions.SignedNaturality.sideUpperHom_comp`: two changes of the upper circles.
* `RefinedNotions.SignedNaturality.sideLowerHom_comp`: two changes of the lower circles.
* `RefinedNotions.SignedNaturality.sideLowerHom_comp_sideUpperHom`: a change of the lower and one of
  the upper circles.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Composites are equal if they are so after changes of the three objects. -/
theorem comp_eq_of_changed {C : Type*} [Category* C] {A A' B B' V V' : C} {a : A ⟶ A'} {b : B ⟶ B'}
    {v : V' ⟶ V} {f : A ⟶ B} {f₁ : A' ⟶ B} {f₂ : A' ⟶ B'} {g : B ⟶ V} {g₁ : B' ⟶ V} {g₂ : B' ⟶ V'}
    {h : A ⟶ V} {h₁ : A' ⟶ V} {h₂ : A' ⟶ V'} (e : f₂ ≫ g₂ = h₂) (e₁ : a ≫ f₁ = f)
    (e₂ : f₁ ≫ b = f₂) (e₃ : b ≫ g₁ = g) (e₄ : g₂ ≫ v = g₁) (e₅ : h₂ ≫ v = h₁) (e₆ : a ≫ h₁ = h) :
    f ≫ g = h := by
  rw [← e₁, ← e₃, ← e₄, Category.assoc, reassoc_of% e₂, reassoc_of% e, e₅, e₆]

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- There are regular paths. -/
theorem exists_pathDatum {N : ℕ} {M : MultiDiagram N} {i j : Fin N} (Δ : MultiAnalyticData M)
    (hij : i ≠ j) (S : Set (M.Generator i j)) (X : MarkedSurface M.Surface) :
    ∃ r : PathDatum (D := M.pair i j hij) S X,
      (markedMultiData X Δ).IsRegularPath 3 i j hij r.2.1 :=
  have ⟨_, hP⟩ := exists_regularPath (markedMultiData X Δ) hij
  ⟨⟨_, lowPathOf S hP⟩, hP⟩

variable {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {T T' : Set (Fin N)}
  {S : ∀ a b : Fin N, Set (M.Generator a b)} (H : IsSideSetting M m .hat T T' S)
  (W : C(M.Surface, Circle)) {i j l o : Fin N} {X : MarkedSurface M.Surface}

section Upper

variable (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') (ho : o ∈ T') (hij : i ≠ j) (hjl : j ≠ l)
  (hil : i ≠ l) (hlo : l ≠ o) (hjo : j ≠ o) (hio : i ≠ o)

/-- **The change of the upper circles** of two regular paths. -/
theorem isSurfaceUpperHom_sideUpperHom {Δ : MultiAnalyticData M}
    {r : PathDatum (D := M.pair i j hij) (S i j) X} {q : PathDatum (D := M.pair i l hil) (S i l) X}
    (hr : (markedMultiData X Δ).IsRegularPath 3 i j hij r.2.1)
    (hq : (markedMultiData X Δ).IsRegularPath 3 i l hil q.2.1) :
    IsSurfaceUpperHom (M := M) W {i} m hij hjl hil (S i j) (S i l) Δ r.2.1 q.2.1
      (sideUpperHom H W hi hj hl hij hjl hil r q) := by
  obtain ⟨φ, hφ⟩ := (hasChangedHoms_of_isSideSetting (H.marked X)
    (W.comp (X.map.symm.toHomeomorph : C(X.Carrier, M.Surface))) hi hj hl hij hjl
      hil).exists_isSurfaceUpperHom hr hq (mem_singleton i) hij.symm hil.symm
  exact (sideUpperHom_eq H W hi hj hl hij hjl hil hr hq hφ) ▸ hφ

/-- **Two changes of the upper circles** are one change. -/
theorem sideUpperHom_comp (r : PathDatum (D := M.pair i j hij) (S i j) X)
    (q : PathDatum (D := M.pair i l hil) (S i l) X)
    (t : PathDatum (D := M.pair i o hio) (S i o) X) :
    sideUpperHom H W hi hj hl hij hjl hil r q ≫ sideUpperHom H W hi hl ho hil hlo hio q t =
      sideUpperHom H W hi hj ho hij hjo hio r t := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := M)
  obtain ⟨r', hr⟩ := exists_pathDatum Δ hij (S i j) X
  obtain ⟨q', hq⟩ := exists_pathDatum Δ hil (S i l) X
  obtain ⟨t', ht⟩ := exists_pathDatum Δ hio (S i o) X
  exact comp_eq_of_changed ((isSurfaceUpperHom_sideUpperHom H W hi hj hl hij hjl hil hr
      hq).comp_eq H hi hj hl ho hij.symm hil.symm hio.symm hr hq ht
      (isSurfaceUpperHom_sideUpperHom H W hi hl ho hil hlo hio hq ht)
      (isSurfaceUpperHom_sideUpperHom H W hi hj ho hij hjo hio hr ht))
    (signedPathIso_comp_sideUpperHom _ _ _ _ _ _ _ _ (H.isDiscSetting hi hj hij) r r' q)
    (sideUpperHom_comp_signedPathIso _ _ _ _ _ _ _ _ (H.isDiscSetting hi hl hil) r' q q')
    (signedPathIso_comp_sideUpperHom _ _ _ _ _ _ _ _ _ q q' t)
    (sideUpperHom_comp_signedPathIso _ _ _ _ _ _ _ _ (H.isDiscSetting hi ho hio) q' t' t)
    (sideUpperHom_comp_signedPathIso _ _ _ _ _ _ _ _ _ r' t' t)
    (signedPathIso_comp_sideUpperHom _ _ _ _ _ _ _ _ _ r r' t)

end Upper

section Lower

variable (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T') (hij : i ≠ j) (hjl : j ≠ l)
  (hil : i ≠ l) (hlo : l ≠ o) (hjo : j ≠ o) (hio : i ≠ o)

/-- **The change of the lower circles** of two regular paths. -/
theorem isSurfaceLowerHom_sideLowerHom {Δ : MultiAnalyticData M} {U : Set (Fin N)} (hiU : i ∈ U)
    (hjU : j ∈ U) (hoU : o ∉ U) {r : PathDatum (D := M.pair j o hjo) (S j o) X}
    {q : PathDatum (D := M.pair i o hio) (S i o) X}
    (hr : (markedMultiData X Δ).IsRegularPath 3 j o hjo r.2.1)
    (hq : (markedMultiData X Δ).IsRegularPath 3 i o hio q.2.1) :
    IsSurfaceLowerHom (M := M) W U m hij hjo hio (S j o) (S i o) Δ r.2.1 q.2.1
      (sideLowerHom H W hi hj ho hij hjo hio r q) := by
  have ho' : o ∉ ({i, j} : Set (Fin N)) := by simp [hio.symm, hjo.symm]
  obtain ⟨φ, hφ⟩ := (hasChangedLowerHoms_of_isSideSetting (H.marked X)
    (W.comp (X.map.symm.toHomeomorph : C(X.Carrier, M.Surface))) hi hj ho hij hjo
      hio).exists_isSurfaceLowerHom hr hq (mem_insert i {j}) (mem_insert_of_mem i rfl) ho'
  exact (sideLowerHom_eq H W hi hj ho hij hjo hio hr hq hφ) ▸
    hφ.congr (mem_insert i {j}) (mem_insert_of_mem i rfl) ho' hiU hjU hoU

/-- **Two changes of the lower circles** are one change. -/
theorem sideLowerHom_comp (r : PathDatum (D := M.pair l o hlo) (S l o) X)
    (q : PathDatum (D := M.pair j o hjo) (S j o) X)
    (t : PathDatum (D := M.pair i o hio) (S i o) X) :
    sideLowerHom H W hj hl ho hjl hlo hjo r q ≫ sideLowerHom H W hi hj ho hij hjo hio q t =
      sideLowerHom H W hi hl ho hil hlo hio r t := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := M)
  obtain ⟨r', hr⟩ := exists_pathDatum Δ hlo (S l o) X
  obtain ⟨q', hq⟩ := exists_pathDatum Δ hjo (S j o) X
  obtain ⟨t', ht⟩ := exists_pathDatum Δ hio (S i o) X
  have hiU : i ∈ ({i, j, l} : Set (Fin N)) := by simp
  have hjU : j ∈ ({i, j, l} : Set (Fin N)) := by simp
  have hlU : l ∈ ({i, j, l} : Set (Fin N)) := by simp
  have hoU : o ∉ ({i, j, l} : Set (Fin N)) := by simp [hio.symm, hjo.symm, hlo.symm]
  exact comp_eq_of_changed ((isSurfaceLowerHom_sideLowerHom H W hj hl ho hjl hlo hjo hjU hlU hoU
      hr hq).comp_eq H hi hj hl ho hiU hjU hlU hr hq ht
      (isSurfaceLowerHom_sideLowerHom H W hi hj ho hij hjo hio hiU hjU hoU hq ht)
      (isSurfaceLowerHom_sideLowerHom H W hi hl ho hil hlo hio hiU hlU hoU hr ht))
    (signedPathIso_comp_sideLowerHom _ _ _ _ _ _ _ _ (H.isDiscSetting hl ho hlo) r r' q)
    (sideLowerHom_comp_signedPathIso _ _ _ _ _ _ _ _ (H.isDiscSetting hj ho hjo) r' q q')
    (signedPathIso_comp_sideLowerHom _ _ _ _ _ _ _ _ _ q q' t)
    (sideLowerHom_comp_signedPathIso _ _ _ _ _ _ _ _ (H.isDiscSetting hi ho hio) q' t' t)
    (sideLowerHom_comp_signedPathIso _ _ _ _ _ _ _ _ _ r' t' t)
    (signedPathIso_comp_sideLowerHom _ _ _ _ _ _ _ _ _ r r' t)

end Lower

section Both

variable (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (ho : o ∈ T') (hij : i ≠ j) (hjl : j ≠ l)
  (hil : i ≠ l) (hlo : l ≠ o) (hjo : j ≠ o) (hio : i ≠ o)

/-- **Changes of the lower circles commute with changes of the upper ones.** -/
theorem sideLowerHom_comp_sideUpperHom (r : PathDatum (D := M.pair j l hjl) (S j l) X)
    (q : PathDatum (D := M.pair i l hil) (S i l) X) (q' : PathDatum (D := M.pair j o hjo) (S j o) X)
    (t : PathDatum (D := M.pair i o hio) (S i o) X) :
    sideLowerHom H W hi hj hl hij hjl hil r q ≫ sideUpperHom H W hi hl ho hil hlo hio q t =
      sideUpperHom H W hj hl ho hjl hlo hjo r q' ≫
        sideLowerHom H W hi hj ho hij hjo hio q' t := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := M)
  obtain ⟨r₀, hr⟩ := exists_pathDatum Δ hjl (S j l) X
  obtain ⟨q₀, hq⟩ := exists_pathDatum Δ hil (S i l) X
  obtain ⟨p₀, hp⟩ := exists_pathDatum Δ hjo (S j o) X
  obtain ⟨t₀, ht⟩ := exists_pathDatum Δ hio (S i o) X
  have hiU : i ∈ ({i, j} : Set (Fin N)) := by simp
  have hjU : j ∈ ({i, j} : Set (Fin N)) := by simp
  have hlU : l ∉ ({i, j} : Set (Fin N)) := by simp [hil.symm, hjl.symm]
  have hoU : o ∉ ({i, j} : Set (Fin N)) := by simp [hio.symm, hjo.symm]
  have e := (isSurfaceLowerHom_sideLowerHom H W hi hj hl hij hjl hil hiU hjU hlU hr hq).comm H
    hi hj hl ho hiU hjU hlU hoU hr hq hp ht
    (isSurfaceLowerHom_sideLowerHom H W hi hj ho hij hjo hio hiU hjU hoU hp ht)
    ((isSurfaceUpperHom_sideUpperHom H W hj hl ho hjl hlo hjo hr hp).congr (mem_singleton j)
      hjl.symm hjo.symm hjU hlU hoU)
    ((isSurfaceUpperHom_sideUpperHom H W hi hl ho hil hlo hio hq ht).congr (mem_singleton i)
      hil.symm hio.symm hiU hlU hoU)
  have hjl' := H.isDiscSetting hj hl hjl
  have hio' := H.isDiscSetting hi ho hio
  exact (comp_eq_of_changed e
    (signedPathIso_comp_sideLowerHom _ _ _ _ _ _ _ _ hjl' r r₀ q)
    (sideLowerHom_comp_signedPathIso _ _ _ _ _ _ _ _ (H.isDiscSetting hi hl hil) r₀ q q₀)
    (signedPathIso_comp_sideUpperHom _ _ _ _ _ _ _ _ _ q q₀ t)
    (sideUpperHom_comp_signedPathIso _ _ _ _ _ _ _ _ hio' q₀ t₀ t) rfl rfl).trans
      (comp_eq_of_changed rfl
        (signedPathIso_comp_sideUpperHom _ _ _ _ _ _ _ _ hjl' r r₀ q')
        (sideUpperHom_comp_signedPathIso _ _ _ _ _ _ _ _ (H.isDiscSetting hj ho hjo) r₀ q' p₀)
        (signedPathIso_comp_sideLowerHom _ _ _ _ _ _ _ _ _ q' p₀ t)
        (sideLowerHom_comp_signedPathIso _ _ _ _ _ _ _ _ hio' p₀ t₀ t) rfl rfl).symm

end Both

end RefinedNotions.SignedNaturality
