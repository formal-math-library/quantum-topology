/-
Isomorphisms of shaded planar algebras and their calculi.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphEmbedding
import Canon.Lemmas.PlanarAlgebra.Isomorphism.StarHom

/-!
# Isomorphisms of shaded planar algebras

Isomorphisms of shaded planar star-algebras compose and have inverses, and a subfactor planar
algebra is isomorphic to the one of its calculus of cups, caps and insertions. So two subfactor
planar algebras are isomorphic exactly when the presentations of their calculi are.

## Main results

* `FurtherTheorems.PlanarIso.exists_isStarHom_operations`: a subfactor planar algebra and its calculus.
* `FurtherTheorems.PlanarIso.exists_isStarHom_iff`: isomorphisms in terms of presentations.
-/

namespace FurtherTheorems.PlanarIso

open PlanarAlgebraB PlanarEmbedding ShadedPlanar

universe u v w

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {Q : Colour → Type v} [∀ c, AddCommGroup (Q c)] [∀ c, Module ℂ (Q c)]
  {R : Colour → Type w} [∀ c, AddCommGroup (R c)] [∀ c, Module ℂ (R c)]
  {O : Operations P} {O' : Operations Q} {O'' : Operations R} {δ δ' : ℝ}

/-- Isomorphisms of shaded planar star-algebras compose. -/
theorem exists_isStarHom_trans (h : ∃ F, IsStarHom O O' F ∧ ∀ c, Function.Bijective (F c))
    (h' : ∃ F, IsStarHom O' O'' F ∧ ∀ c, Function.Bijective (F c)) :
    ∃ F, IsStarHom O O'' F ∧ ∀ c, Function.Bijective (F c) := by
  obtain ⟨F, hF, hb⟩ := h
  obtain ⟨G, hG, hb'⟩ := h'
  exact ⟨fun c => G c ∘ₗ F c, ⟨fun {ι X Y} T x => (congrArg (G Y) (hF.1 T x)).trans (hG.1 T _),
    fun {c} x => (congrArg (G c) (hF.2 x)).trans (hG.2 _)⟩, fun c => (hb' c).comp (hb c)⟩

/-- Isomorphisms of shaded planar star-algebras have inverses. -/
theorem exists_isStarHom_symm (h : ∃ F, IsStarHom O O' F ∧ ∀ c, Function.Bijective (F c)) :
    ∃ F, IsStarHom O' O F ∧ ∀ c, Function.Bijective (F c) := by
  obtain ⟨F, hF, hb⟩ := h
  let e c := LinearEquiv.ofBijective (F c) (hb c)
  refine ⟨fun c => (e c).symm.toLinearMap, ⟨fun {ι X Y} T x => ?_, fun {c} x => ?_⟩,
    fun c => (e c).symm.bijective⟩
  · refine (e Y).symm_apply_eq.2 (((hF.1 T _).trans ?_).symm)
    exact congrArg (O'.act T) (funext fun i => (e (X i)).apply_symm_apply (x i))
  · exact (e c).symm_apply_eq.2
      (((hF.2 _).trans (congrArg O'.star ((e c).apply_symm_apply x))).symm)

/-- **A subfactor planar algebra is isomorphic to the one of its calculus.** -/
theorem exists_isStarHom_operations (h : IsSubfactor O δ) :
    ∃ F, IsStarHom O (SharedLemmas.PresentedBoxes.operations (subfactorCalculus h)) F ∧
      ∀ c, Function.Bijective (F c) := by
  refine ⟨fun c => towerSingle.codRestrict _ towerSingle_mem,
    ⟨fun T z => Subtype.ext ?_, fun z => Subtype.ext (towerSingle_star h z)⟩, fun c => ⟨?_, ?_⟩⟩
  · exact (single_act_eq_towerWord h.toIsPlanarAlgebra T z).trans
      (foldl_towerStep_eq_eval h z T.word _)
  · exact (LinearMap.injective_codRestrict_iff towerSingle_mem).2
      (Pi.single_injective (M := fun k => P (c.1, k)) c.2)
  · rintro ⟨y, hy⟩
    rcases tower_cases hy with rfl | ⟨k, a, hk, rfl⟩
    · exact ⟨0, Subtype.ext (map_zero _)⟩
    · obtain ⟨s, n⟩ := c
      obtain rfl : n = k := by simpa using hk
      exact ⟨a, rfl⟩

/-- **Subfactor planar algebras are isomorphic exactly when their presentations are.** -/
theorem exists_isStarHom_iff (h : IsSubfactor O δ) (h' : IsSubfactor O' δ') :
    (∃ F, IsStarHom O O' F ∧ ∀ c, Function.Bijective (F c)) ↔
      ∃ Γ : ∀ k, (subfactorCalculus h).EndBox k ≃⋆ₐ[ℂ] (subfactorCalculus h').EndBox k,
        (subfactorCalculus h).presentation.IsPlanarHom (subfactorCalculus h').presentation fun k =>
          (Γ k).toAlgEquiv.toLinearMap := by
  constructor
  · intro H
    obtain ⟨F, hF, hb⟩ := exists_isStarHom_trans (exists_isStarHom_trans
      (exists_isStarHom_symm (exists_isStarHom_operations h)) H) (exists_isStarHom_operations h')
    exact exists_isPlanarHom_presentation hF hb
  · rintro ⟨Γ, hΓ⟩
    exact exists_isStarHom_trans (exists_isStarHom_trans (exists_isStarHom_operations h)
      (exists_isStarHom_of_isPlanarHom Γ hΓ))
      (exists_isStarHom_symm (exists_isStarHom_operations h'))

end FurtherTheorems.PlanarIso
