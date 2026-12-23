/-
Morphisms of hat tops for all paths over all marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SignedTheory

/-!
# Morphisms of hat tops for all paths

If over every marked surface hat tops of the second of three pairs of families of circles make
unique morphisms of the regular paths, which commute with the changes of these paths, then there are
such morphisms for all paths of all data, and they are constant near continuous paths.

## Main definitions

* `RefinedNotions.SignedNaturality.HasChangedHoms`: morphisms that commute with changes of paths.
* `RefinedNotions.SignedNaturality.upperMap`: the morphisms over all marked surfaces.

## Main results

* `RefinedNotions.SignedNaturality.isContinuous_upperMap`: they are locally constant.
* `RefinedNotions.SignedNaturality.pathHom_upperMap_eq`: those of regular paths.
-/

open CategoryTheory Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- For all data hat tops of the families `j` and `l` make unique morphisms, which commute with the
changes of the first path. -/
structure HasChangedHoms {N : ℕ} {D : MultiDiagram N} (χ : ClassCharacter D.Surface D.d)
    (m : Fin D.k) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (S₁ : Set (D.Generator i j)) (S₃ : Set (D.Generator i l)) : Prop extends
    ((absoluteRule _ _).twist χ).HasUpperHoms m hij hjl hil S₁ S₃ where
  /-- Changes of the first path. -/
  change_comp {Δ : MultiAnalyticData D} {P P' R : D.PathOn} : Δ.IsRegularPath 3 i j hij P →
    Δ.IsRegularPath 3 i j hij P' → Δ.IsRegularPath 3 i l hil R →
      ∀ {ψ : (((absoluteRule _ _).twist χ).pathComplex m P S₁).group ⟶
          (((absoluteRule _ _).twist χ).pathComplex m P' S₁).group}
        {φ : (((absoluteRule _ _).twist χ).pathComplex m P S₁).group ⟶
          (((absoluteRule _ _).twist χ).pathComplex m R S₃).group}
        {φ' : (((absoluteRule _ _).twist χ).pathComplex m P' S₁).group ⟶
          (((absoluteRule _ _).twist χ).pathComplex m R S₃).group},
        IsPathChange χ Δ m hij P P' ψ → ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P R φ →
          ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P' R φ' → ψ ≫ φ' = φ

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {W : C(M.Surface, Circle)} {m : Fin M.k} {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}

section Surface

variable {X : MarkedSurface M.Surface} {T : Set (Fin N)} {Δ : MultiAnalyticData M}
  {A : AnalyticData (M.pair i j hij)} {P P' R : MarkedPath (M := M) X}

/-- **Regular paths of a multi-diagram** are regular for the data of the pairs. -/
theorem isSurfaceRegular_pairData (h : (markedMultiData X Δ).IsRegularPath 3 i j hij P) :
    IsSurfaceRegular (D := M.pair i j hij) (Δ.pairData i j hij) P :=
  ⟨isPath_surfaceData_iff.2 ((isNearlySymmetricPathFor_markedMultiData X Δ hij).1 h.path),
    fun _ x y u hu hne => h.regular h.path x y u hu hne,
    fun _ x y u hu hne => h.regular_reverse (isNearlySymmetricPathFor_reverse _ h.path) x y u hu
      hne⟩

/-- **Changes of the first path** over a marked surface. -/
theorem HasChangedHoms.change_comp_surface (H : HasChangedHoms (D := markedMulti M X)
      (sideTwist W T X) m hij hjl hil (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
    (hi : i ∈ T) (hj : j ∉ T) (hg : Δ.metric = A.metric) (hV : Δ.nearDiagonal ⊆ A.nearDiagonal)
    (hR : (markedMultiData X Δ).IsRegularPath 3 i l hil R)
    {ψ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i j hij) W m S₁ P').group}
    (hψ : IsSurfaceChange (D := M.pair i j hij) W m S₁ A P P' ψ)
    {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ)
    {φ' : (surfaceComplex (M.pair i j hij) W m S₁ P').group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ' : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P' R φ') : ψ ≫ φ' = φ := by
  obtain ⟨ψ₀, hψ₀, e⟩ := IsSurfaceChange.exists_isPathChange (M := M) (Δ := Δ) H.corner.product.one
    H.corner.product.fst hg hV hi hj hψ
  obtain ⟨K, hK, -⟩ := id hψ₀
  obtain ⟨φ₀, h, h', hφ₀, e₁⟩ := hφ
  obtain ⟨φ₁, h₁, h₁', hφ₁, e₂⟩ := hφ'
  have := h'.mono_hom
  rw [← cancel_mono (ClassComplex.hom _ h'.isMap), Category.assoc, e₂, reassoc_of% e]
  exact (congrArg (ClassComplex.hom _ h.isMap ≫ ·)
    (H.change_comp hK.bot hK.top hR hψ₀ hφ₀ hφ₁)).trans e₁.symm

end Surface

namespace RegularMap

variable {i' j' : Fin N} {hij' : i' ≠ j'} {S' : Set (M.Generator i' j')} {C : Type*} [Category C]
  {F : RegularTheory (D := M.pair i j hij) S₁ C} {G : RegularTheory (D := M.pair i' j' hij') S' C}
  (f f' : RegularMap F G)
  (H : ∀ {X : MarkedSurface M.Surface} {P : SurfacePath (M.pair i j hij) X}
    {R : SurfacePath (M.pair i' j' hij') X} (a : F.IsRegular f.fst P) (b : F.IsRegular f'.fst P)
    (a' : G.IsRegular f.snd R) (b' : G.IsRegular f'.snd R), f.hom a a' = f'.hom b b')
  {X : MarkedSurface M.Surface}
include H

/-- Two families of morphisms that agree for common regular paths. -/
theorem pathHom_eq_hom (r : LowPath (D := M.pair i j hij) f'.fst 3 S₁ X)
    (q : LowPath (D := M.pair i' j' hij') f'.snd 3 S' X) (h : F.IsRegular f'.fst r.1)
    (h' : G.IsRegular f'.snd q.1) : f.pathHom ⟨_, r⟩ ⟨_, q⟩ = f'.hom h h' := by
  obtain ⟨P, a, b, -⟩ := F.exists_common X f.fst f'.fst f'.fst
  obtain ⟨R, a', b', -⟩ := G.exists_common X f.snd f'.snd f'.snd
  rw [f.pathHom_eq_dataHom _ _ h h', ← f.iso_comp_dataHom h a h', ← f.dataHom_comp_iso a a' h',
    f.dataHom_eq_hom a a', H a b a' b', F.iso_eq h a b a, F.change_self, Iso.trans_refl,
    G.iso_eq a' h' a' b', G.change_self, Iso.refl_trans, f'.comp_change, f'.change_comp]

end RegularMap

variable (HX : ∀ X : MarkedSurface M.Surface, HasChangedHoms (D := markedMulti M X)
    (sideTwist W {i} X) m hij hjl hil (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
  {X : MarkedSurface M.Surface} {P : SurfacePath (M.pair i j hij) X}
  {R : SurfacePath (M.pair i l hil) X}

section Regular

variable {Δ : MultiAnalyticData M} (h : IsSurfaceRegular (D := M.pair i j hij)
    (Δ.pairData i j hij) P) (h' : IsSurfaceRegular (D := M.pair i l hil) (Δ.pairData i l hil) R)
include HX h h'

/-- The morphism of two regular paths exists. -/
theorem exists_isSurfaceUpperHom :
    ∃ φ, IsSurfaceUpperHom (M := M) W {i} m hij hjl hil S₁ S₃ Δ P R φ :=
  (HX X).exists_isSurfaceUpperHom (IsSurfaceRegular.of_pair (M := M) rfl subset_rfl h)
    (IsSurfaceRegular.of_pair (M := M) rfl subset_rfl h') (mem_singleton i) hij.symm hil.symm

end Regular

variable (H₁ : HasTranslateIsos (D := M.pair i j hij) W m S₁)
  (H₃ : HasTranslateIsos (D := M.pair i l hil) W m S₃) (HM : IsUpperCorner M m S₁ S₃)
  (Δ : MultiAnalyticData M)

/-- **The morphisms of hat tops** over all marked surfaces. -/
def upperMap : RegularMap (signedTheory H₁ HM.product.one HM.product.fst)
    (signedTheory H₃ HM.product.one HM.product.top) where
  fst := Δ.pairData i j hij
  snd := Δ.pairData i l hil
  hom h h' := (exists_isSurfaceUpperHom HX h h').choose
  change_comp h g h' := (HX _).change_comp_surface (mem_singleton i) hij.symm rfl subset_rfl
    (IsSurfaceRegular.of_pair (M := M) rfl subset_rfl h')
    (isSurfaceChange_changeIso HM.product.one HM.product.fst h g)
    (exists_isSurfaceUpperHom HX h h').choose_spec (exists_isSurfaceUpperHom HX g h').choose_spec
  comp_change h h' g' :=
    have e := IsSurfaceRegular.of_pair (M := M) rfl subset_rfl h
    have e' := IsSurfaceRegular.of_pair (M := M) rfl subset_rfl g'
    (HX _).eq_surface e e' e e' (IsSurfaceUpperHom.comp_change (M := M) rfl subset_rfl
      (mem_singleton i) hil.symm (isSurfaceChange_changeIso HM.product.one HM.product.top h' g')
      (HX _).corner e (exists_isSurfaceUpperHom HX h h').choose_spec)
      (exists_isSurfaceUpperHom HX h g').choose_spec

/-- **They are locally constant** along curves of marked surfaces. -/
theorem isContinuous_upperMap : (upperMap HX H₁ H₃ HM Δ).IsContinuous := by
  intro c hc r q hr hq
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := Δ) hc
  obtain ⟨Q₀, hQ₀⟩ := exists_regularPath (markedMultiData (c 0) Δ) hjl
  obtain ⟨e, O, hO, O', hO', h⟩ := exists_nhds_isSurfaceUpperHom T (W := W) hc HM
    (fun X => (HX X).corner) hQ₀ ((HX (c 0)).hasHatTop _ hQ₀) (P₀ := (r 0).1) (R₀ := (q 0).1)
    ⟨(isNearlySymmetricPathFor_markedMultiData (c 0) Δ hij).2 (r 0).2.1, (r 0).2.2⟩
    ⟨(isNearlySymmetricPathFor_markedMultiData (c 0) Δ hil).2 (q 0).2.1, (q 0).2.2⟩
  refine ⟨e, T.eventually_of ?_⟩
  filter_upwards [h, eventually_nhds_pullbackPath_mem T subset_rfl hr (fun t => (r t).2.1.1) hO,
    eventually_nhds_pullbackPath_mem T subset_rfl hq (fun t => (q t).2.1.1) hO'] with a h hn hn'
  filter_upwards [hn.prod_mk hn'] with p hp h₁ h₃
  have e₁ := IsSurfaceRegular.of_pair (M := M) (Δ := Δ) rfl subset_rfl h₁
  have e₃ := IsSurfaceRegular.of_pair (M := M) (Δ := Δ) rfl subset_rfl h₃
  obtain ⟨φ, hφ, hφe⟩ := h p.1 p.2 e₁ e₃ (hp.1 e₁.path.1) (hp.2 e₃.path.1)
  obtain rfl := (HX _).eq_surface e₁ e₃ e₁ e₃ hφ (exists_isSurfaceUpperHom HX h₁ h₃).choose_spec
  exact hφe

/-- **The morphisms of regular paths** of any data. -/
theorem pathHom_upperMap_eq {Δ' : MultiAnalyticData M} {P R : MarkedPath (M := M) X}
    (hP : (markedMultiData X Δ').IsRegularPath 3 i j hij P)
    (hR : (markedMultiData X Δ').IsRegularPath 3 i l hil R)
    {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceUpperHom (M := M) W {i} m hij hjl hil S₁ S₃ Δ' P R φ) :
    (upperMap HX H₁ H₃ HM Δ).pathHom ⟨_, lowPathOf S₁ hP⟩ ⟨_, lowPathOf S₃ hR⟩ = φ := by
  have reg := fun {X : MarkedSurface M.Surface} {P : SurfacePath (M.pair i j hij) X}
    {Δ : MultiAnalyticData M} (h : IsSurfaceRegular (D := M.pair i j hij) (Δ.pairData i j hij) P) =>
      IsSurfaceRegular.of_pair (M := M) (Δ := Δ) rfl subset_rfl h
  have reg' := fun {X : MarkedSurface M.Surface} {P : SurfacePath (M.pair i l hil) X}
    {Δ : MultiAnalyticData M} (h : IsSurfaceRegular (D := M.pair i l hil) (Δ.pairData i l hil) P) =>
      IsSurfaceRegular.of_pair (M := M) (Δ := Δ) rfl subset_rfl h
  have h := isSurfaceRegular_pairData hP
  have h' := isSurfaceRegular_pairData hR
  exact (RegularMap.pathHom_eq_hom (upperMap HX H₁ H₃ HM Δ) (upperMap HX H₁ H₃ HM Δ')
    (fun a b a' b' => (HX _).eq_surface (reg a) (reg' a') (reg b) (reg' b')
      (exists_isSurfaceUpperHom HX a a').choose_spec (exists_isSurfaceUpperHom HX b b').choose_spec)
    (lowPathOf S₁ hP) (lowPathOf S₃ hR) h h').trans ((HX X).eq_surface hP hR hP hR
      (exists_isSurfaceUpperHom HX h h').choose_spec hφ)

end RefinedNotions.SignedNaturality
