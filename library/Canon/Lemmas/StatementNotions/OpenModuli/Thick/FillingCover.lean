/-
The chains of filling systems as quotients by mapping class groups.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.FlagCover
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Joined
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.JoinedIso

/-!
# Chains of filling systems

The chains of filling systems of oriented surfaces are, up to isomorphism, the disjoint union of the
quotients of the nerves of the posets of filling systems of thick surfaces by the mapping class
groups.

## Main definitions

* `StatementNotions.OpenModuli.flagClass`: the class of a surface with a chain of filling systems.
* `StatementNotions.OpenModuli.coverFillingFlags`: the cover of the chains of filling systems.
-/

open CategoryTheory Simplicial ChainFactorization Opposite

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

variable {L : Type u} {α β : OpenBoundary L} {n : ℕ} {T : OrientationTheory L}

/-- The class of a surface with a chain of filling systems. -/
def flagClass (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))) :
    ((fillingFlags T).hom α β).simplices _⦋n⦌ :=
  ((flagSystem T).components.restrict simplexPreord).cls (α := α) (β := β) (n := n) x

theorem flagClass_eq {x y : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))} :
    flagClass x = flagClass y ↔ (flagSystem T).joined α β (.of (Fin (n + 1))) x y :=
  ((flagSystem T).components.restrict simplexPreord).cls_eq_cls

theorem turn_flagClass (k : ℤ) (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))) :
    ((fillingFlags T).hom α β).turn k (flagClass x) = flagClass (if Even k then x else x.reverse) :=
  ((flagSystem T).components.restrict simplexPreord).turn_cls (α := α) (β := β) (n := n) k x

theorem map_flagClass {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))) :
    ((fillingFlags T).hom α β).simplices.map θ.op (flagClass x) =
      flagClass (x.pull id θ.toOrderHom) :=
  ((flagSystem T).components.restrict simplexPreord).map_cls (α := α) (β := β) (n := n) θ x

theorem flagClass_surjective :
    Function.Surjective (flagClass (T := T) (α := α) (β := β) (n := n)) :=
  ((flagSystem T).components.restrict simplexPreord).cls_surjective

/-- The oriented surface of a type with a chain of filling systems. -/
def flaggedType (o : ∀ i : ThickType α.1 β.1, T.Or i.surface) (i : ThickType α.1 β.1)
    (A : ComposableArrows (ULift.{u} i.surface.Fillings) n) :
    FlaggedFamily T α.1 β.1 0 (Fin (n + 1)) where
  surface := i.surface
  orientation := o i
  flag k := (A.obj k).down.1
  isFilling_flag k := (A.obj k).down.2
  monotone_flag _ _ h := A.monotone h

variable (o : ∀ i : ThickType α.1 β.1, (orientationTheory L).Or i.surface)

/-- Surfaces of types with chains of filling systems of one component are smoothly isomorphic. -/
theorem exists_isSmoothIso_of_flagClass {i j : ThickType α.1 β.1}
    {A : ComposableArrows (ULift.{u} i.surface.Fillings) n}
    {B : ComposableArrows (ULift.{u} j.surface.Fillings) n} {k : ℤ}
    (h : flagClass (flaggedType o j B) =
      ((fillingFlags (orientationTheory L)).hom α β).turn k (flagClass (flaggedType o i A))) :
    ∃ φ, ∃ h : IsSmoothIso i.surface j.surface φ, (orientationTheory L).Carries φ
      (if Even k then o i else (orientationTheory L).neg (o i)) (o j) ∧
        ∀ l, (B.obj l).down.1 = h.isEmbeddingFamily.arcs '' (A.obj l).down.1 := by
  rw [turn_flagClass] at h
  have h' := flagClass_eq.1 h.symm
  split_ifs at h' ⊢
  all_goals exact exists_isSmoothIso_of_joined h' i.isThick_surface j.isThick_surface

/-- **The chains of filling systems** are covered by the nerves of the posets of filling systems of
thick surfaces. -/
def coverFillingFlags : ((fillingFlags (orientationTheory L)).hom α β).Cover
    (fun (i : ThickType α.1 β.1) (g : i.surface.MappingClassGroup) =>
      (orientationTheory L).parity g) fun i => i.surface.fillingsAction :=
  have hT := isSmooth_orientationTheory L
  .ofProj (fun i n A => flagClass (flaggedType o i A))
    (fun {i m n} θ A => by
      rw [map_flagClass]
      exact flagClass_eq.2 (GluingSystem.joined_of_iso
        (flaggedType o i ((nerve _).map θ.op A)).exists_isIso_pull_id))
    (fun {n} σ => by
      obtain ⟨x, rfl⟩ := flagClass_surjective σ
      obtain ⟨z, hz, h⟩ := exists_joined_isThick hT x
      obtain ⟨φ, hφ⟩ := ThickType.exists_isSmoothIso hz
      obtain ⟨ψ, hψ, -⟩ := hφ.exists_symm
      obtain ⟨b, hb⟩ := hT.exists_carries hψ z.orientation
      have hA : Monotone fun k : Fin (n + 1) =>
          ULift.up.{u} (⟨_, hψ.isFilling (z.isFilling_flag k)⟩ : Fillings _) :=
        fun _ _ h => Set.image_mono (z.monotone_flag h)
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = if Even k then o _ else (orientationTheory L).neg (o _) := by
        rcases hT.eq_or_eq_neg b (o _) with h | h
        exacts [⟨0, by simpa using h⟩, ⟨1, by simpa using h⟩]
      refine ⟨_, hA.functor, k, (turn_flagClass k _).trans
        (flagClass_eq.2 (((flagSystem (orientationTheory L)).joined _ _ _).trans h ?_)).symm⟩
      split_ifs at hb ⊢
      all_goals exact joined_of_isSmoothIso hT hψ hb fun _ => rfl)
    (fun {i n} g A => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
      refine OrientedSimplicialSet.eq_turn_of_turn_eq
        ((turn_flagClass _ _).trans (flagClass_eq.2 ?_).symm)
      have h := hT.carries_parity γ (o i)
      split_ifs at h ⊢
      all_goals exact joined_of_isSmoothIso hT γ.2 h fun _ => rfl)
    (fun {i j n} A B k h => by
      obtain ⟨φ, h, -⟩ := exists_isSmoothIso_of_flagClass o h
      exact ThickType.eq_of_isSmoothIso h)
    fun {i n} A B k h => by
      obtain ⟨φ, h, ho, hf⟩ := exists_isSmoothIso_of_flagClass o h
      obtain ⟨γ, rfl⟩ : ∃ γ : Equiv.Perm i.surface.carrier, φ = fun _ => ⇑γ :=
        ⟨.ofBijective (φ default) ⟨h.injective _, h.surjective _⟩, funext fun b => by
          rw [Subsingleton.elim b default]
          rfl⟩
      refine ⟨(⟨γ, h⟩ : i.surface.diffeomorphisms), nerve.ext_of_isThin
        (funext fun l => congrArg ULift.up (Subtype.ext (hf l).symm)), Int.even_add.2 ?_⟩
      split_ifs at ho with hk
      · exact iff_of_true ((hT.even_parity_iff ⟨γ, h⟩ _).2 ho) hk
      · exact iff_of_false (fun h' => hT.neg_ne _ (hT.eq_of_carries h
          ((hT.even_parity_iff ⟨γ, h⟩ ((orientationTheory L).neg (o i))).1 h') ho)) hk

end StatementNotions.OpenModuli
