/-
Isotopies of surfaces do not change orientations.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Finiteness
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Theory
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Isotopies
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.SmoothTheory

/-!
# Isotopies of surfaces do not change orientations

Homotopic maps of pairs act in the same way on the orientations of pairs of spaces.  So orientations
of families of surfaces are carried along smooth isomorphisms and do not change along isotopies.

## Main statements

* `StatementNotions.OpenModuli.Orientation.map_eq_of_homotopy`
* `StatementNotions.OpenModuli.SurfaceFamily.isSmooth_orientationTheory`
-/

open ChainFactorization Set Topology Function DetCohomology
open scoped Manifold unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Homotopy

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {A : Set S} {B : Set T}

/-- Homotopic maps of pairs act in the same way on orientations. -/
theorem Orientation.map_eq_of_homotopy {f g : C(S, T)} (H : f.Homotopy g)
    (hH : ∀ t, ∀ x ∈ A, H (t, x) ∈ B) {hf : MapsTo f A B} {hg : MapsTo g A B}
    (qf : (relRestrict f hf).IsQuis) (qg : (relRestrict g hg).IsQuis)
    (o : Orientation (relCoboundary B)) : o.map qf = o.map qg := by
  let k : relCocycles B →ₗ[ℤ] relFunctions A :=
    { toFun := fun c => ⟨fun x => c.1 _ _ (H.evalAt x),
        fun x hx => c.2.eq_zero _ fun t => hH t x hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (Orientation.map_eq_iff qf).2 (((Orientation.map_eq_iff qg).1 rfl).trans ?_)
  refine (LinearMap.congr_fun (detLineMap_eq_of_homotopy qf qg k (fun m => ?_) fun c => ?_) _).symm
  · exact Subtype.ext (funext fun x => (add_sub_cancel _ _).symm)
  · refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
    have h := c.2.homotopic (Path.Homotopic.map_trans_evalAt H p)
    rw [c.2.trans, c.2.trans] at h
    change c.1 _ _ (p.map g.continuous) =
      c.1 _ _ (p.map f.continuous) + (c.1 _ _ (H.evalAt y) - c.1 _ _ (H.evalAt x))
    linarith

end Homotopy

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- Isotopies relative to the collars do not change orientations. -/
theorem carries_isotopy {Y : SurfaceFamily α β 0} (J : Y.Structures n)
    {φ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) Y.collars}
    (hφ : (smoothIsotopyGroup (𝓡∂ 2) Y.collars).IsSimplex φ) (a : (family J).Orientation) :
    Carries (fun b x => (φ b).1 x) a a := by
  have h := (isSmoothIso_of_isSimplex hφ J J).isPairIso
  rw [h.carries_iff]
  let b : ExtendedSimplex n := Classical.arbitrary _
  refine Orientation.map_injective ((family J).isQuis_fibreMap b) ?_
  rw [Orientation.map_map]
  obtain ⟨F, h0, h1, hK⟩ := (φ b).2
  let H : (fibreMap b).Homotopy ((totalMap h.isEmbeddingFamily).comp (fibreMap b)) :=
    { toFun := fun q => (b, F.toFun (q.1, q.2))
      continuous_toFun := by
        have := F.contMDiff_toFun.continuous
        fun_prop
      map_zero_left := fun x => Prod.ext rfl (h0 x)
      map_one_left := fun x => Prod.ext rfl (h1 x) }
  refine (Orientation.map_eq_of_homotopy H (fun t x hx => ?_) (hg := h.mapsTo.comp fun _ hx => hx)
    ((family J).isQuis_fibreMap b) _ a).symm
  obtain ⟨k, z, hz⟩ := hx
  exact ⟨k, z, hz.trans (hK t x (.inr (mem_iUnion.2 ⟨k, z, hz⟩))).symm⟩

/-- Orientations are carried along smooth isomorphisms and do not change along isotopies. -/
theorem isSmooth_orientationTheory (L : Type u) : (orientationTheory L).IsSmooth where
  exists_carries h := h.isPairIso.exists_carries
  carries_trans _ _ := carries_trans
  carries_symm _ h := h.isPairIso.carries_symm
  carries_comap θ _ _ _ _ _ h := h.isPairIso.carries_comap θ
  carries_isotopy J _ h := carries_isotopy J h
  eq_or_eq_neg a b := OpenModuli.Orientation.eq_or_eq_neg a b
  neg_ne a := OpenModuli.Orientation.neg_ne a
  nonempty X := X.nonempty_res.elim OpenModuli.Orientation.nonempty_of_res

end SurfaceFamily

end StatementNotions.OpenModuli
