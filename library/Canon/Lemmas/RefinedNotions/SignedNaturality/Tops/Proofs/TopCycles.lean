/-
Products of hat tops that are hat tops up to boundaries.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.HatGroups
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.NeckProducts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SurfaceTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CornerHoms

/-!
# Cycles in the class of a hat top

Three families of circles have unique morphisms of hat tops between the torsion generators, which
commute with changes of paths.  If for some regular paths the product of two hat tops is a hat top,
up to a boundary, then this is so for all regular paths and all data.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.KeepsTops`: morphisms that take hat tops to hat tops.

## Main results

* `RefinedNotions.SignedNaturality.HasChangedHoms.hasTopCycles`: one product decides.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Equal morphisms** of complexes, the first of which has one class, agree on cycles up to a sign
and boundaries. -/
theorem ClassComplex.exists_unit_of_hom_eq {C C' : ClassComplex} (hC : ∀ x y, C.classes x y)
    {f g : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)} {hf : C.IsMap C' f} {hg : C.IsMap C' g}
    (h : hom f hf = hom g hg) {s : C.basis →₀ ℤ} (hs : C.differential s = 0) :
    ∃ μ : ℤˣ, g s - μ • f s ∈ LinearMap.range C'.differential := by
  obtain ⟨δ, hδ, h⟩ := SignedGroup.homMk_eq_iff.1 h
  have hs' : C.differential (-s) = 0 := by rw [map_neg, hs, neg_zero]
  have key (t : C.basis →₀ ℤ) (ht : C.differential t = 0)
      (e : δ (cycleClass s hs) = cycleClass t ht) : g s - f t ∈ LinearMap.range C'.differential :=
    cycleClass_eq_iff (hs := hg.map_eq_zero trivial hs) (ht := hf.map_eq_zero trivial ht) |>.1
      ((h (cycleClass s hs)).trans (congrArg hf.map e))
  rcases (mem_signs_iff hC).1 hδ with e | e
  · exact ⟨1, (one_smul ℤˣ (f s)).symm ▸ key s hs (e _)⟩
  · exact ⟨-1, by simpa using key (-s) hs' (e _)⟩

/-- Cycles that agree up to a sign and a boundary have such images. -/
theorem ClassComplex.IsMap.sub_mem_range {C C' : ClassComplex}
    {f : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)} (hf : C.IsMap C' f) {s t : C.basis →₀ ℤ}
    (hs : C.differential s = 0) (ht : C.differential t = 0) {μ : ℤˣ}
    (h : s - μ • t ∈ LinearMap.range C.differential) :
    f s - μ • f t ∈ LinearMap.range C'.differential := by
  have := hf.mem_range trivial (by rw [Units.smul_def, map_sub, map_smul, hs, ht]; simp) h
  rwa [map_sub, Units.smul_def, map_smul] at this

namespace SignRule

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k}
  {i j a b a' b' : Fin N} {P Q R : D.PathOn}

/-- Signs and boundaries do not matter. -/
theorem IsTopCycle.of_sub_mem_range {s t : torsionGenerators D m i j →₀ ℤ}
    (h : σ.IsTopCycle m P s) (ht : σ.differential m P _ t = 0) {μ : ℤˣ}
    (e : t - μ • s ∈ LinearMap.range (σ.differential m P (torsionGenerators D m i j))) :
    σ.IsTopCycle m P t := by
  obtain ⟨-, θ, hθ, h⟩ := h
  refine ⟨ht, _, hθ.units_smul μ, ?_⟩
  have := add_mem e (Submodule.smul_mem _ (μ : ℤ) h)
  rwa [smul_sub, ← Units.smul_def, ← Units.smul_def, sub_add_sub_cancel] at this

/-- The morphism `φ` takes hat tops to hat tops, up to boundaries. -/
def KeepsTops (σ : SignRule D.Surface D.d) (m : Fin D.k) (P R : D.PathOn)
    (φ : (σ.pathComplex m P (torsionGenerators D m i j)).group ⟶
      (σ.pathComplex m R (torsionGenerators D m a b)).group) : Prop :=
  ∃ f hf, φ = ClassComplex.hom f hf ∧ ∀ s, σ.IsHatTop m P s → σ.IsTopCycle m R (f s)

/-- The homomorphisms of such a morphism. -/
theorem KeepsTops.isTopCycle
    {g : (torsionGenerators D m i j →₀ ℤ) →ₗ[ℤ] (torsionGenerators D m a b →₀ ℤ)}
    {hg : (σ.pathComplex m P (torsionGenerators D m i j)).IsMap
      (σ.pathComplex m R (torsionGenerators D m a b)) g}
    (h : σ.KeepsTops m P R (ClassComplex.hom g hg)) {s : torsionGenerators D m i j →₀ ℤ}
    (hs : σ.IsHatTop m P s) : σ.IsTopCycle m R (g s) := by
  obtain ⟨f, hf, e, h⟩ := h
  obtain ⟨μ, hμ⟩ := ClassComplex.exists_unit_of_hom_eq
    (joinedPoints_of_hasOneTorsionClass hs.hasOneTorsionClass) e.symm hs.map_eq_zero
  exact (h s hs).of_sub_mem_range (hg.map_eq_zero trivial hs.map_eq_zero) hμ

/-- **One hat top decides.** -/
theorem keepsTops_hom
    {f : (torsionGenerators D m i j →₀ ℤ) →ₗ[ℤ] (torsionGenerators D m a b →₀ ℤ)}
    {hf : (σ.pathComplex m P (torsionGenerators D m i j)).IsMap
      (σ.pathComplex m R (torsionGenerators D m a b)) f} {s : torsionGenerators D m i j →₀ ℤ}
    (hs : σ.IsHatTop m P s) (h : σ.IsTopCycle m R (f s)) :
    σ.KeepsTops m P R (ClassComplex.hom f hf) := by
  refine ⟨f, hf, rfl, fun t ht => ?_⟩
  obtain ⟨μ, hμ⟩ := ht.exists_unit hs
  exact h.of_sub_mem_range (hf.map_eq_zero trivial ht.map_eq_zero)
    (hf.sub_mem_range ht.map_eq_zero hs.map_eq_zero hμ)

/-- Composites. -/
theorem KeepsTops.comp {φ : (σ.pathComplex m P (torsionGenerators D m i j)).group ⟶
      (σ.pathComplex m Q (torsionGenerators D m a b)).group}
    {ψ : (σ.pathComplex m Q (torsionGenerators D m a b)).group ⟶
      (σ.pathComplex m R (torsionGenerators D m a' b')).group}
    (hφ : σ.KeepsTops m P Q φ) (hψ : σ.KeepsTops m Q R ψ) : σ.KeepsTops m P R (φ ≫ ψ) := by
  obtain ⟨f, hf, rfl, h⟩ := hφ
  obtain ⟨g, hg, rfl, h'⟩ := hψ
  refine ⟨_, hg.comp hf, ClassComplex.hom_comp hf hg, fun s hs => ?_⟩
  obtain ⟨h0, w, hw, e⟩ := h s hs
  exact (h' w hw).of_sub_mem_range (hg.map_eq_zero trivial h0) (μ := 1)
    (hg.sub_mem_range h0 hw.map_eq_zero ((one_smul ℤˣ w).symm ▸ e))

end SignRule

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N}
  {χ : ClassCharacter D.Surface D.d} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {f f' : Flavour}
  (hk : D.k = 1) (h₁ : IsDiscSetting (D.pair i j hij) f (torsionGenerators D m i j))
  (h₃ : IsDiscSetting (D.pair i l hil) f' (torsionGenerators D m i l))
  (H : HasChangedHoms χ m hij hjl hil (torsionGenerators D m i j) (torsionGenerators D m i l))
include hk h₁ h₃ H

/-- **Other paths.**  The morphism of one pair of regular paths decides. -/
theorem HasChangedHoms.keepsTops {Δ : MultiAnalyticData D} {P P' R R' : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hP' : Δ.IsRegularPath 3 i j hij P')
    (hR : Δ.IsRegularPath 3 i l hil R) (hR' : Δ.IsRegularPath 3 i l hil R')
    {φ : (((absoluteRule _ _).twist χ).pathComplex m P (torsionGenerators D m i j)).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R (torsionGenerators D m i l)).group}
    (hφ : ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P R φ)
    {φ' : (((absoluteRule _ _).twist χ).pathComplex m P' (torsionGenerators D m i j)).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R' (torsionGenerators D m i l)).group}
    (hφ' : ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P' R' φ')
    (h : ((absoluteRule _ _).twist χ).KeepsTops m P R φ) :
    ((absoluteRule _ _).twist χ).KeepsTops m P' R' φ' := by
  obtain ⟨K, hK⟩ := exists_isRegularJoining hP' hP
  obtain ⟨L, hL⟩ := exists_isRegularJoining hR hR'
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨φ'', hφ''⟩ := SignRule.exists_isUpperHom (isLawful_twist_absoluteRule χ m) H.corner hP' hR
    hQ (H.hasHatTop Δ hQ)
  have e := H.change_comp hP' hP hR ⟨K, hK, hK.isMap_stripMap hk h₁, rfl⟩ hφ'' hφ
  have e' := H.eq Δ hP' hR' _ _ (hφ''.comp_change H.corner.product hP'
    ⟨L, hL, hL.isMap_stripMap hk h₃, rfl⟩) hφ'
  rw [← e', ← e]
  refine .comp (.comp ⟨_, _, rfl, fun s hs => ?_⟩ h) ⟨_, _, rfl, fun s hs => ?_⟩
  · exact (hs.stripMap hk h₁ hK).isTopCycle
  · exact (hs.stripMap hk h₃ hL).isTopCycle

/-- **One product decides**: if for some regular paths and a regular family the product of two hat
tops is a hat top, up to a boundary, then all such products are. -/
theorem HasChangedHoms.hasTopCycles {Δ Δ' : MultiAnalyticData D} {J : Fin N → Fin N → D.PathOn}
    {K : D.FamilyOn} (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (hQ : Δ.IsRegularPath 3 j l hjl (J j l)) (hR : Δ.IsRegularPath 3 i l hil (J i l))
    (hK : Δ.IsRegularFamily 3 J i j l K) {t : torsionGenerators D m i j →₀ ℤ}
    {u : torsionGenerators D m j l →₀ ℤ} (ht : ((absoluteRule _ _).twist χ).IsHatTop m (J i j) t)
    (hu : ((absoluteRule _ _).twist χ).IsHatTop m (J j l) u)
    (h : ((absoluteRule _ _).twist χ).IsTopCycle m (J i l)
      (((absoluteRule _ _).twist χ).product m K _ _ (torsionGenerators D m i l) t u)) :
    ((absoluteRule _ _).twist χ).HasTopCycles Δ' m i j l := by
  have hσ := isLawful_twist_absoluteRule χ m
  have hom {Δ : MultiAnalyticData D} {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
      (hP : Δ.IsRegularPath 3 i j hij (J i j)) (hQ : Δ.IsRegularPath 3 j l hjl (J j l))
      (hR : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
      {u : torsionGenerators D m j l →₀ ℤ}
      (hu : ((absoluteRule _ _).twist χ).IsHatTop m (J j l) u) :=
    hσ.exists_isUpperHom_hom H.corner hP hQ hR (SignRule.isRegularFamily_congr
      (trianglePaths_fst _ _ _ hjl).symm (trianglePaths_snd _ _ _ hij).symm
        (trianglePaths_top _ _ _).symm hK) hu
  intro J' K' _ _ _ hP' hQ' hR' hK' t' u' ht' hu'
  obtain ⟨g, hφ⟩ := hom hP hQ hR hK hu
  obtain ⟨g', hφ'⟩ := hom hP' hQ' hR' hK' hu'
  obtain ⟨P, p, p'⟩ := exists_isRegularPath_common Δ Δ' hij
  obtain ⟨R, r, r'⟩ := exists_isRegularPath_common Δ Δ' hil
  obtain ⟨ψ, hψ⟩ := SignRule.exists_isUpperHom hσ H.corner p r hQ (H.hasHatTop Δ hQ)
  obtain ⟨ψ', hψ'⟩ := SignRule.exists_isUpperHom hσ H.corner p' r' hQ' (H.hasHatTop Δ' hQ')
  obtain rfl := hψ.eq_of_common hσ H.corner (fun Q => H.hasHatTop _) (fun B => H.eq B) p r p' r' hψ'
  exact (H.keepsTops hk h₁ h₃ p' hP' r' hR' hψ' hφ'
    (H.keepsTops hk h₁ h₃ hP p hR r hφ hψ (SignRule.keepsTops_hom ht h))).isTopCycle ht'

end RefinedNotions.SignedNaturality
