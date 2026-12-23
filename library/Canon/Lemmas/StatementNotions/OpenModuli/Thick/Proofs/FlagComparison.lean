/-
Thick surfaces with filling systems and chains of filling systems have the same homology.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.FillingCover
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.FillingStabilizer

/-!
# Complex structures on thick surfaces

In characteristic zero the moduli of thick surfaces with chains of filling systems do not change in
homology when the complex structures are forgotten.

## Main results

* `StatementNotions.OpenModuli.isHomologyIso_thickToFlags`
-/

open CategoryTheory Simplicial ChainFactorization Opposite MonoidalCategory
open CartesianMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily OrientedSimplicialSet

variable {L : Type u} {T : OrientationTheory L} {α β : OpenBoundary L} {n : ℕ}

theorem flaggedSurfacesToFlags_cls (x : FlaggedFamily T α.1 β.1 n (Fin (n + 1))) :
    ((flaggedSurfacesToFlags T).map α β).toFun n
      ((flaggedSystem T).cls (α := α) (β := β) (n := n) x) =
        flagClass (x.pull (fun _ => 0) .id) := by
  unfold flaggedSurfacesToFlags
  exact GluingSystem.FamilyMap.classMap_cls _ _

variable (T α β) in
/-- The complex structures on thick surfaces are forgotten. -/
def thickToFlags : (thickFlags T α β).Hom ((fillingFlags T).hom α β) where
  toFun n σ := ((flaggedSurfacesToFlags T).map α β).toFun n σ.1
  map_toFun θ σ := ((flaggedSurfacesToFlags T).map α β).map_toFun θ σ.1
  reverse_toFun n σ := ((flaggedSurfacesToFlags T).map α β).reverse_toFun n σ.1
  degree_toFun n σ := ((flaggedSurfacesToFlags T).map α β).degree_toFun n σ.1

/-- The members of a family of complex structures on an oriented surface. -/
theorem OrientationTheory.IsSmooth.carries_orient_zero {α β : OpenClosedBoundary L}
    {Y : SurfaceFamily α β 0} (hT : T.IsSmooth) (o : T.Or Y) (J : Y.Structures 0) :
    T.Carries (X := family J) (Y := Y) (fun _ x => x) (hT.orient o J) o := by
  have key : ∀ θ : Fin (0 + 1) → Fin (0 + 1), IsSmoothIso (Y.comap θ) Y (fun _ x => x) ∧
      T.Carries (X := Y.comap θ) (Y := Y) (fun _ x => x) (T.comap θ o) o := fun θ => by
    obtain rfl : θ = id := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(isIso_comap_id Y).isSmoothIso, T.comap_id o⟩
  have h := (isSmoothIso_comap J).symm (ψ := fun _ x => x) fun _ _ => rfl
  exact hT.carries_trans h (key _).1 (hT.carries_symm (isSmoothIso_comap J) h (fun _ _ => rfl)
    (hT.carries_comap_orient o J)) (key _).2

variable (K : Type u) [Field K]

/-- **Complex structures on thick surfaces** with filling systems do not change the homology. -/
theorem isHomologyIso_thickToFlags [CharZero K] (d : ℤ) :
    IsHomologyIso (boundary K d (thickFlags (orientationTheory L) α β))
      (boundary K d ((fillingFlags (orientationTheory L)).hom α β))
        ((thickToFlags (orientationTheory L) α β).mapChains K d) := by
  have hT := isSmooth_orientationTheory L
  let o : ∀ i : ThickType α.1 β.1, (orientationTheory L).Or i.surface :=
    fun i => (hT.nonempty i.surface).some
  have hst {i : ThickType α.1 β.1} {n : ℕ} (x : i.surface.teichmullerLift.V _⦋n⦌) :
      {g | (i.surface.teichmullerLift.ρ g).app (op ⦋n⦌) x = x}.Finite :=
    (finite_setOf_app_eq x.down).subset fun g hg => congrArg ULift.down hg
  refine (coverThickFlags hT o).isHomologyIso (coverFillingFlags o)
    (fun i => { hom := snd _ _, comm := fun g => tensorHom_snd _ _ }) (thickToFlags _ α β)
    (fun i n x => ?_) (fun i n x => (hst x.1).subset fun g hg => congrArg Prod.fst hg)
    (fun i n A => ?_) fun i =>
      isHomologyIso_snd K i.isThick_surface.trivialFibrations_teichmullerLift _
  · obtain ⟨⟨x⟩, A⟩ := x
    induction x using Quotient.inductionOn with
    | h J =>
      refine (flaggedSurfacesToFlags_cls (hT.flagged (o i) J A)).trans (flagClass_eq.2 ?_)
      have h := hT.carries_orient_zero (o i) (J.comap fun _ => 0)
      rw [← hT.comap_orient] at h
      exact joined_of_isSmoothIso hT (φ := fun _ x => x)
        ((isSmoothIso_family (J.comap fun _ => 0) default).trans (isSmoothIso_family_default _))
          h fun k => (IsEmbeddingFamily.image_arcs_eq_self _ (fun _ _ => rfl) _).symm
  · have := i.isThick_surface.finite_stabilizer (A.obj 0).down
    exact (Set.toFinite (MulAction.stabilizer i.surface.MappingClassGroup (A.obj 0).down :
      Set i.surface.MappingClassGroup)).subset fun g hg =>
        congrArg (fun A : ComposableArrows (ULift.{u} i.surface.Fillings) n => (A.obj 0).down) hg

end StatementNotions.OpenModuli

end
