/-
Morphisms of hat tops in the first corner for all paths over all marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CornerHoms

/-!
# Morphisms of hat tops in the first corner for all paths

If over every marked surface hat tops of the first of three pairs of families of circles make unique
morphisms of the regular paths, which commute with the changes of these paths, then there are such
morphisms for all paths of all data, and they are constant near continuous paths.

## Main definitions

* `RefinedNotions.SignedNaturality.HasChangedLowerHoms`: morphisms that commute with changes of paths.
* `RefinedNotions.SignedNaturality.lowerMap`: the morphisms over all marked surfaces.

## Main results

* `RefinedNotions.SignedNaturality.isContinuous_lowerMap`: they are locally constant.
* `RefinedNotions.SignedNaturality.pathHom_lowerMap_eq`: those of regular paths.
-/

open CategoryTheory Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- For all data hat tops of the families `i` and `j` make unique morphisms, which commute with the
changes of the second path. -/
structure HasChangedLowerHoms {N : ℕ} {D : MultiDiagram N} (χ : ClassCharacter D.Surface D.d)
    (m : Fin D.k) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (S₂ : Set (D.Generator j l)) (S₃ : Set (D.Generator i l)) : Prop extends
    ((absoluteRule _ _).twist χ).HasLowerHoms m hij hjl hil S₂ S₃ where
  /-- Changes of the second path. -/
  change_comp {Δ : MultiAnalyticData D} {Q Q' R : D.PathOn} : Δ.IsRegularPath 3 j l hjl Q →
    Δ.IsRegularPath 3 j l hjl Q' → Δ.IsRegularPath 3 i l hil R →
      ∀ {ψ : (((absoluteRule _ _).twist χ).pathComplex m Q S₂).group ⟶
          (((absoluteRule _ _).twist χ).pathComplex m Q' S₂).group}
        {φ : (((absoluteRule _ _).twist χ).pathComplex m Q S₂).group ⟶
          (((absoluteRule _ _).twist χ).pathComplex m R S₃).group}
        {φ' : (((absoluteRule _ _).twist χ).pathComplex m Q' S₂).group ⟶
          (((absoluteRule _ _).twist χ).pathComplex m R S₃).group},
        IsPathChange χ Δ m hjl Q Q' ψ → ((absoluteRule _ _).twist χ).IsLowerHom Δ m hij Q R φ →
          ((absoluteRule _ _).twist χ).IsLowerHom Δ m hij Q' R φ' → ψ ≫ φ' = φ

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {W : C(M.Surface, Circle)} {m : Fin M.k} {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)}

/-- **Changes of the second path** over a marked surface. -/
theorem HasChangedLowerHoms.change_comp_surface {X : MarkedSurface M.Surface} {T : Set (Fin N)}
    {Δ : MultiAnalyticData M} {A : AnalyticData (M.pair j l hjl)} {Q Q' R : MarkedPath (M := M) X}
    (H : HasChangedLowerHoms (D := markedMulti M X) (sideTwist W T X) m hij hjl hil
      (markedPoint M X j l '' S₂) (markedPoint M X i l '' S₃))
    (hj : j ∈ T) (hl : l ∉ T) (hg : Δ.metric = A.metric) (hV : Δ.nearDiagonal ⊆ A.nearDiagonal)
    (hR : (markedMultiData X Δ).IsRegularPath 3 i l hil R)
    {ψ : (surfaceComplex (M.pair j l hjl) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair j l hjl) W m S₂ Q').group}
    (hψ : IsSurfaceChange (D := M.pair j l hjl) W m S₂ A Q Q' ψ)
    {φ : (surfaceComplex (M.pair j l hjl) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ Q R φ)
    {φ' : (surfaceComplex (M.pair j l hjl) W m S₂ Q').group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ' : IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ Q' R φ') : ψ ≫ φ' = φ := by
  obtain ⟨ψ₀, hψ₀, e⟩ := IsSurfaceChange.exists_isPathChange (M := M) (Δ := Δ) H.corner.product.one
    H.corner.product.snd hg hV hj hl hψ
  obtain ⟨K, hK, -⟩ := id hψ₀
  obtain ⟨φ₀, h, h', hφ₀, e₁⟩ := hφ
  obtain ⟨φ₁, h₁, h₁', hφ₁, e₂⟩ := hφ'
  have := h'.mono_hom
  rw [← cancel_mono (ClassComplex.hom _ h'.isMap), Category.assoc, e₂, reassoc_of% e]
  exact (congrArg (ClassComplex.hom _ h.isMap ≫ ·)
    (H.change_comp hK.bot hK.top hR hψ₀ hφ₀ hφ₁)).trans e₁.symm

variable (HX : ∀ X : MarkedSurface M.Surface, HasChangedLowerHoms (D := markedMulti M X)
    (sideTwist W {i, j} X) m hij hjl hil (markedPoint M X j l '' S₂) (markedPoint M X i l '' S₃))
  {X : MarkedSurface M.Surface} {Q : SurfacePath (M.pair j l hjl) X}
  {R : SurfacePath (M.pair i l hil) X}

section Regular

variable {Δ : MultiAnalyticData M} (h : IsSurfaceRegular (D := M.pair j l hjl)
    (Δ.pairData j l hjl) Q) (h' : IsSurfaceRegular (D := M.pair i l hil) (Δ.pairData i l hil) R)
include HX h h'

/-- The morphism of two regular paths exists. -/
theorem exists_isSurfaceLowerHom :
    ∃ φ, IsSurfaceLowerHom (M := M) W {i, j} m hij hjl hil S₂ S₃ Δ Q R φ :=
  (HX X).exists_isSurfaceLowerHom (IsSurfaceRegular.of_pair (M := M) rfl subset_rfl h)
    (IsSurfaceRegular.of_pair (M := M) rfl subset_rfl h') (mem_insert i {j})
    (mem_insert_of_mem i rfl) (by simp [hil.symm, hjl.symm])

end Regular

variable (H₂ : HasTranslateIsos (D := M.pair j l hjl) W m S₂)
  (H₃ : HasTranslateIsos (D := M.pair i l hil) W m S₃) (HM : IsLowerCorner M m S₂ S₃)
  (Δ : MultiAnalyticData M)

/-- **The morphisms of hat tops in the first corner** over all marked surfaces. -/
def lowerMap : RegularMap (signedTheory H₂ HM.product.one HM.product.snd)
    (signedTheory H₃ HM.product.one HM.product.top) where
  fst := Δ.pairData j l hjl
  snd := Δ.pairData i l hil
  hom h h' := (exists_isSurfaceLowerHom HX h h').choose
  change_comp h g h' := (HX _).change_comp_surface (mem_insert_of_mem i rfl)
    (by simp [hil.symm, hjl.symm]) rfl subset_rfl
    (IsSurfaceRegular.of_pair (M := M) rfl subset_rfl h')
    (isSurfaceChange_changeIso HM.product.one HM.product.snd h g)
    (exists_isSurfaceLowerHom HX h h').choose_spec (exists_isSurfaceLowerHom HX g h').choose_spec
  comp_change h h' g' :=
    have e := IsSurfaceRegular.of_pair (M := M) rfl subset_rfl h
    have e' := IsSurfaceRegular.of_pair (M := M) rfl subset_rfl g'
    (HX _).eq_surface e e' e e' (IsSurfaceLowerHom.comp_change (M := M) rfl subset_rfl
      (mem_insert i {j}) (by simp [hil.symm, hjl.symm])
      (isSurfaceChange_changeIso HM.product.one HM.product.top h' g')
      (HX _).corner e (exists_isSurfaceLowerHom HX h h').choose_spec)
      (exists_isSurfaceLowerHom HX h g').choose_spec

/-- **They are locally constant** along curves of marked surfaces. -/
theorem isContinuous_lowerMap : (lowerMap HX H₂ H₃ HM Δ).IsContinuous := by
  intro c hc r q hr hq
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := Δ) hc
  obtain ⟨P₀, hP₀⟩ := exists_regularPath (markedMultiData (c 0) Δ) hij
  obtain ⟨e, O, hO, O', hO', h⟩ := exists_nhds_isSurfaceLowerHom T (W := W) hc HM
    (fun X => (HX X).corner) hP₀ ((HX (c 0)).hasHatTop _ hP₀) (Q₀ := (r 0).1) (R₀ := (q 0).1)
    ⟨(isNearlySymmetricPathFor_markedMultiData (c 0) Δ hjl).2 (r 0).2.1, (r 0).2.2⟩
    ⟨(isNearlySymmetricPathFor_markedMultiData (c 0) Δ hil).2 (q 0).2.1, (q 0).2.2⟩
  refine ⟨e, T.eventually_of ?_⟩
  filter_upwards [h, eventually_nhds_pullbackPath_mem T subset_rfl hr (fun t => (r t).2.1.1) hO,
    eventually_nhds_pullbackPath_mem T subset_rfl hq (fun t => (q t).2.1.1) hO'] with a h hn hn'
  filter_upwards [hn.prod_mk hn'] with p hp h₁ h₃
  have e₁ := IsSurfaceRegular.of_pair (M := M) (Δ := Δ) rfl subset_rfl h₁
  have e₃ := IsSurfaceRegular.of_pair (M := M) (Δ := Δ) rfl subset_rfl h₃
  obtain ⟨φ, hφ, hφe⟩ := h p.1 p.2 e₁ e₃ (hp.1 e₁.path.1) (hp.2 e₃.path.1)
  obtain rfl := (HX _).eq_surface e₁ e₃ e₁ e₃ hφ (exists_isSurfaceLowerHom HX h₁ h₃).choose_spec
  exact hφe

/-- **The morphisms of regular paths** of any data. -/
theorem pathHom_lowerMap_eq {Δ' : MultiAnalyticData M} {Q R : MarkedPath (M := M) X}
    (hQ : (markedMultiData X Δ').IsRegularPath 3 j l hjl Q)
    (hR : (markedMultiData X Δ').IsRegularPath 3 i l hil R)
    {φ : (surfaceComplex (M.pair j l hjl) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceLowerHom (M := M) W {i, j} m hij hjl hil S₂ S₃ Δ' Q R φ) :
    (lowerMap HX H₂ H₃ HM Δ).pathHom ⟨_, lowPathOf S₂ hQ⟩ ⟨_, lowPathOf S₃ hR⟩ = φ := by
  have reg := fun {X : MarkedSurface M.Surface} {Q : SurfacePath (M.pair j l hjl) X}
    {Δ : MultiAnalyticData M} (h : IsSurfaceRegular (D := M.pair j l hjl) (Δ.pairData j l hjl) Q) =>
      IsSurfaceRegular.of_pair (M := M) (Δ := Δ) rfl subset_rfl h
  have reg' := fun {X : MarkedSurface M.Surface} {R : SurfacePath (M.pair i l hil) X}
    {Δ : MultiAnalyticData M} (h : IsSurfaceRegular (D := M.pair i l hil) (Δ.pairData i l hil) R) =>
      IsSurfaceRegular.of_pair (M := M) (Δ := Δ) rfl subset_rfl h
  have h := isSurfaceRegular_pairData hQ
  have h' := isSurfaceRegular_pairData hR
  exact (RegularMap.pathHom_eq_hom (lowerMap HX H₂ H₃ HM Δ) (lowerMap HX H₂ H₃ HM Δ')
    (fun a b a' b' => (HX _).eq_surface (reg a) (reg' a') (reg b) (reg' b')
      (exists_isSurfaceLowerHom HX a a').choose_spec (exists_isSurfaceLowerHom HX b b').choose_spec)
    (lowPathOf S₂ hQ) (lowPathOf S₃ hR) h h').trans ((HX X).eq_surface hQ hR hQ hR
      (exists_isSurfaceLowerHom HX h h').choose_spec hφ)

end RefinedNotions.SignedNaturality
