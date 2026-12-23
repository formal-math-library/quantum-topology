/-
Supermanifolds over the complex numbers and supermanifolds with complex functions.
-/
import Canon.FurtherTheory.StolzTeichner.CSManifold

/-!
# Supermanifolds over the complex numbers

The supermanifolds over `ℂ` are the supermanifolds with complex functions
`FurtherTheory.CSManifold`, with the same morphisms.

## Main definitions

* `Published5.ComplexSupermanifold.forget`: a supermanifold with complex functions as one over `ℂ`.
* `Published5.ComplexSupermanifold.homEquiv`: their morphisms are the same.

## Main results

* `Published5.ComplexSupermanifold.parity_constants`: constants are even.
* `Published5.ComplexSupermanifold.exists_forget_eq`: every supermanifold over `ℂ` arises.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Published5.ComplexSupermanifold

open FurtherTheory

section Constants

variable {𝕜 : Type} [RCLike 𝕜] (M : Supermanifold.{u} 𝕜)

/-- A global function is determined by its restrictions near the points. -/
theorem eq_of_locally {a b : M.functions ⊤}
    (h : ∀ x : M.space, ∃ V : Opens M.space, x ∈ V ∧
      M.restrict (le_top : V ≤ ⊤) a = M.restrict (le_top : V ≤ ⊤) b) : a = b := by
  choose V hxV hV using h
  have hi : (⊤ : Opens M.space) ≤ iSup V := fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩
  obtain ⟨c, -, hc⟩ := M.glue V (fun x => M.restrict le_top a)
    fun x y => by rw [M.restrict_restrict, M.restrict_restrict]
  have ha : M.restrict (le_top : iSup V ≤ ⊤) a = c := hc _ fun x => by rw [M.restrict_restrict]
  have hb : M.restrict (le_top : iSup V ≤ ⊤) b = c := hc _ fun x => by
    rw [M.restrict_restrict]
    exact (hV x).symm
  have key := congrArg (M.restrict hi) (ha.trans hb.symm)
  rwa [M.restrict_restrict, M.restrict_restrict, M.restrict_refl, M.restrict_refl] at key

/-- Constants are even. -/
theorem parity_constants (c : 𝕜) : (M.functions ⊤).parity (M.constants c) = M.constants c := by
  refine eq_of_locally M fun x => ?_
  obtain ⟨U, W, e, hx, φ, hc, hp, -⟩ := M.locallyTrivial x
  refine ⟨Supermanifold.chartPreimage e W, ⟨⟨x, hx⟩, (e ⟨x, hx⟩).2, rfl⟩,
    (φ W le_rfl).injective (Subtype.ext ?_)⟩
  rw [(M.restrict _).map_parity, hp, hc]
  exact funext fun _ => AlgHom.commutes CliffordAlgebra.involute c

end Constants

/-- A supermanifold with complex functions as a supermanifold over `ℂ`. -/
def forget (M : CSManifold.{u}) : Supermanifold.{u} ℂ where
  space := M.space
  evenDim := M.evenDim
  oddDim := M.oddDim
  functions U := (M.functions U).toSuperCommAlgebra
  constants := (Algebra.ofId ℂ (M.functions ⊤)).restrictScalars ℝ
  restrict h :=
    { toAlgHom := (M.restrict h).toAlgHom.restrictScalars ℝ
      map_parity := (M.restrict h).map_parity }
  restrict_refl := M.restrict_refl
  restrict_restrict := M.restrict_restrict
  glue := M.glue
  locallyTrivial x := by
    obtain ⟨t, ht⟩ := M.locallyTrivial x
    refine ⟨t.domain, t.image, t.chart, ht, fun V h => (t.triv V h).toRingEquiv, fun V h c => ?_,
      fun V h a => funext (t.triv_parity V h a), t.triv_restrict⟩
    exact (congrArg (t.triv V h) ((M.restrict le_top).commutes c)).trans ((t.triv V h).commutes c)

/-- The functions on an open set of a supermanifold over `ℂ` as a complex superalgebra. -/
def functions (N : Supermanifold.{u} ℂ) (U : Opens N.space) : ComplexSuperalgebra.{u} :=
  let κ : ℂ →ₐ[ℝ] N.functions U := (N.restrict (le_top : U ≤ ⊤)).toAlgHom.comp N.constants
  have hκ : ∀ c, (N.functions U).parity (κ c) = κ c := fun c =>
    ((N.restrict _).map_parity _).symm.trans (congrArg _ (parity_constants N c))
  { toSuperCommAlgebra := N.functions U
    complexAlgebra := κ.toRingHom.toAlgebra' fun c _ => (N.functions U).even_comm _ _ (hκ c)
    coe_smul := fun r a => (congrArg (· * a) (κ.commutes r)).trans (Algebra.smul_def r a).symm
    parity_smul := fun c a => (map_mul (N.functions U).parity (κ c) a).trans
      (congrArg (· * (N.functions U).parity a) (hκ c)) }

/-- Every supermanifold over `ℂ` is one with complex functions. -/
theorem exists_forget_eq (N : Supermanifold.{u} ℂ) : ∃ M : CSManifold.{u}, forget M = N :=
  ⟨{space := N.space
    functions := functions N
    restrict := fun h =>
      { toRingHom := (N.restrict h).toAlgHom.toRingHom
        commutes' := fun c => N.restrict_restrict _ _ _
        map_parity := (N.restrict h).map_parity }
    restrict_refl := N.restrict_refl
    restrict_restrict := N.restrict_restrict
    glue := N.glue
    evenDim := N.evenDim
    oddDim := N.oddDim
    locallyTrivial := fun x => by
      obtain ⟨U, W, e, hx, φ, hc, hp, hr⟩ := N.locallyTrivial x
      exact ⟨⟨U, W, e, fun V hV => AlgEquiv.ofRingEquiv (f := φ V hV) (hc V hV),
        fun V hV a => congrFun (hp V hV a), hr⟩, hx⟩ }, by
    have key : ∀ κ (_ : κ = N.constants) h,
        ({ N with constants := κ, locallyTrivial := h } : Supermanifold.{u} ℂ) = N := by
      rintro _ rfl _
      rfl
    exact key _ (AlgHom.ext fun c => N.restrict_refl _ _) _⟩

/-- Morphisms of supermanifolds with complex functions are morphisms over `ℂ`. -/
def homEquiv (M N : CSManifold.{u}) :
    CSManifold.Hom M N ≃ Supermanifold.Hom (forget M) (forget N) where
  toFun f :=
    { toContinuousMap := f.toContinuousMap
      pullback := fun V =>
        { toAlgHom := (f.pullback V).toAlgHom.restrictScalars ℝ
          map_parity := (f.pullback V).map_parity }
      pullback_restrict := f.pullback_restrict
      pullback_constants := fun c =>
        ((f.pullback ⊤).commutes c).trans ((M.restrict le_top).commutes c).symm }
  invFun f :=
    { toContinuousMap := f.toContinuousMap
      pullback := fun V =>
        { toRingHom := (f.pullback V).toAlgHom.toRingHom
          commutes' := fun c => by
            refine (congrArg (f.pullback V) ((N.restrict le_top).commutes c).symm).trans ?_
            refine (f.pullback_restrict le_top _).trans ?_
            refine (congrArg _ (f.pullback_constants c)).trans ?_
            exact (M.restrict_restrict _ _ _).trans ((M.restrict _).commutes c)
          map_parity := (f.pullback V).map_parity }
      pullback_restrict := f.pullback_restrict }
  left_inv _ := rfl
  right_inv _ := rfl

theorem homEquiv_id (M : CSManifold.{u}) : homEquiv M M (CSManifold.Hom.id M) = .id (forget M) :=
  rfl

theorem homEquiv_comp {L M N : CSManifold.{u}} (g : CSManifold.Hom M N) (f : CSManifold.Hom L M) :
    homEquiv L N (g.comp f) = (homEquiv M N g).comp (homEquiv L M f) :=
  rfl

end Published5.ComplexSupermanifold
