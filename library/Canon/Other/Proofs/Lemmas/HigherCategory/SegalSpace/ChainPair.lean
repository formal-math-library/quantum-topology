import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SimplexGlue

/-!
# Chains of two morphisms are pairs of morphisms

In an injectively fibrant multi-simplicial space which is a Segal space in the first direction the
space of chains through three objects maps to the product of the two spaces of morphisms by a map
with the lifting property against monomorphisms, hence by a levelwise weak equivalence.

## Main results

* `Canon.MultiSimplicialSpace.hasLiftingProperty_pairEdges`,
  `Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_pairEdges`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (lift fst snd lift_fst lift_snd)

namespace Canon.MultiSimplicialSpace

/-- A map of diagrams with the lifting property against monomorphisms is a levelwise weak
equivalence. -/
theorem isLevelwiseWeakEquivalence_of_hasLiftingProperty {m : ℕ}
    {S T : MultiSimplicialSpace.{0} m} {p : S ⟶ T}
    (hp : ∀ ⦃A B : MultiSimplicialSpace.{0} m⦄ (i : A ⟶ B) [Mono i], HasLiftingProperty i p) :
    IsLevelwiseWeakEquivalence p := by
  rintro ⟨k⟩
  refine IsWeakEquivalence.of_rlp fun K L c hc ↦ ⟨fun {u v} sq ↦ ?_⟩
  have : Mono c := hc
  let R : MultiSimplicialSpace.{0} m := yoneda.obj k ⋙ Functor.const SimplexCategoryᵒᵖ
  let ext : ∀ {W : MultiSimplicialSpace.{0} m} {M : SSet.{0}} (_ : M ⟶ W.obj (op k)),
      R ⊗ (Functor.const _).obj M ⟶ W := fun {W M} w ↦
    { app := fun j ↦
        { app := fun l ↦ ↾fun z ↦ (W.map (Quiver.Hom.op z.1)).app l (w.app l z.2)
          naturality := fun l l' g ↦ by
            ext z
            exact (congrArg _ (NatTrans.naturality_apply w g z.2)).trans
              (NatTrans.naturality_apply (W.map (Quiver.Hom.op z.1)) g _) }
      naturality := fun j j' g ↦ by
        ext l z
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (W.map_comp (Quiver.Hom.op z.1) g) l) _ }
  let i : R ⊗ (Functor.const _).obj K ⟶ R ⊗ (Functor.const _).obj L :=
    R ◁ (Functor.const _).map c
  have : Mono i := by
    have : ∀ j, Mono (i.app j) := fun j ↦ by
      have : ∀ l, Mono ((i.app j).app l) := fun l ↦ (mono_iff_injective _).2 fun x y h ↦
        Prod.ext (Prod.ext_iff.1 h).1
          ((mono_iff_injective (c.app l)).1 inferInstance (Prod.ext_iff.1 h).2)
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have sq' : CommSq (ext u) i p (ext v) := ⟨by
    ext j l z
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (p.naturality (Quiver.Hom.op z.1)) l) _).trans
        (congrArg ((T.map (Quiver.Hom.op z.1)).app l)
          (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w l) z.2))⟩
  have := hp i
  let w : L ⟶ S.obj (op k) :=
    { app := fun l ↦ ↾fun t ↦ (sq'.lift.app (op k)).app l (𝟙 k, t)
      naturality := fun l l' g ↦ by
        ext t
        exact NatTrans.naturality_apply (sq'.lift.app (op k)) g ((𝟙 k, t) : (_ × _)) }
  refine CommSq.HasLift.mk' ⟨w, ?_, ?_⟩
  · ext l t
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq'.fac_left
      (op k)) l) ((𝟙 k, t) : (_ × _))).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_id (op k)) l) _
  · ext l t
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq'.fac_right
      (op k)) l) ((𝟙 k, t) : (_ × _))).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_id (op k)) l) _

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)}

/-- A morphism as a chain of length one. -/
def homToChain (x : Fin 2 → X.Object) : Hom (x 0) (x 1) ⟶ chainSpace (a := ⦋1⦌) x where
  app k := SSet.Subcomplex.lift ((homι (x 0) (x 1)).app k) (by
    rintro l _ ⟨σ, rfl⟩ i
    have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
    have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
    fin_cases i
    · exact Set.mem_of_eq_of_mem (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
        ((X.slice.map θ.op).app k).app l σ.1) e₀) σ.2.1
    · exact Set.mem_of_eq_of_mem (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
        ((X.slice.map θ.op).app k).app l σ.1) e₁) σ.2.2)
  naturality k k' g := by
    ext m σ; apply Subtype.ext
    rfl

/-- The two edges of a chain of two morphisms. -/
def pairEdges (x : Fin 3 → X.Object) :
    chainSpace (a := ⦋2⦌) x ⟶ Hom (x 0) (x 1) ⊗ Hom (x 1) (x 2) :=
  lift (chainArrow (a := ⦋2⦌) (SimplexCategory.δ (2 : Fin 3)) x :
      chainSpace (a := ⦋2⦌) x ⟶ Hom (x 0) (x 1))
    (chainArrow (a := ⦋2⦌) (SimplexCategory.δ (0 : Fin 3)) x :
      chainSpace (a := ⦋2⦌) x ⟶ Hom (x 1) (x 2))

/-- Chains of two morphisms lift against monomorphisms over the pairs of morphisms. -/
theorem hasLiftingProperty_pairEdges (hX : IsInjectivelyFibrant X)
    (hS : ∀ l, (X.direction 0 l).IsSegalSpace) (x : Fin 3 → X.Object)
    ⦃A B : MultiSimplicialSpace.{0} n⦄ (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i (pairEdges x) := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  let v₁ : B ⟶ chainSpace (a := ⦋1⦌) (x ∘ (frontPart 1 0 1).toOrderHom) :=
    (v ≫ fst _ _) ≫ homToChain (x ∘ (frontPart 1 0 1).toOrderHom)
  let v₂ : B ⟶ chainSpace (a := ⦋1⦌) (x ∘ (backPart 1 0 1).toOrderHom) :=
    (v ≫ snd _ _) ≫ homToChain (x ∘ (backPart 1 0 1).toOrderHom)
  have hf : frontPart 1 0 1 = SimplexCategory.δ (2 : Fin 3) := by decide
  have hb : backPart 1 0 1 = SimplexCategory.δ (0 : Fin 3) := by decide
  have hov : v₁ ≫ chainι _ ≫ X.slice.map (frontOverlap 1 0).op =
      v₂ ≫ chainι _ ≫ X.slice.map (backOverlap 0 1).op := by
    have e₁ : frontOverlap 1 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
    have e₀ : backOverlap 0 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by decide
    rw [e₁, e₀]
    ext k l z
    exact ((mem_chainSubcomplex_iff _ _ _).1 ((v₁.app k).app l z).2 1).trans
      ((mem_chainSubcomplex_iff _ _ _).1 ((v₂.app k).app l z).2 0).symm
  have h₁ : i ≫ v₁ = u ≫ chainRestrict (a := ⦋2⦌) (frontPart 1 0 1) x := by
    ext k l z; apply Subtype.ext
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.w k) l) z
    refine (congrArg (fun q ↦ Subtype.val (Prod.fst q)) e.symm).trans ?_
    exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ ↦
      ((X.slice.map θ.op).app k).app l ((u.app k).app l z).1) hf.symm
  have h₂ : i ≫ v₂ = u ≫ chainRestrict (a := ⦋2⦌) (backPart 1 0 1) x := by
    ext k l z; apply Subtype.ext
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.w k) l) z
    refine (congrArg (fun q ↦ Subtype.val (Prod.snd q)) e.symm).trans ?_
    exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ ↦
      ((X.slice.map θ.op).app k).app l ((u.app k).app l z).1) hb.symm
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_chain_extension hX hS 1 0 1 x i u v₁ v₂ hov h₁ h₂
  refine CommSq.HasLift.mk' ⟨w, hw, ?_⟩
  ext k l z
  all_goals apply Subtype.ext
  · refine Eq.trans ?_ (congrArg (fun q ↦ ((q.app k).app l z).1) hw₁)
    exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ ↦
      ((X.slice.map θ.op).app k).app l ((w.app k).app l z).1) hf.symm
  · refine Eq.trans ?_ (congrArg (fun q ↦ ((q.app k).app l z).1) hw₂)
    exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ ↦
      ((X.slice.map θ.op).app k).app l ((w.app k).app l z).1) hb.symm

/-- The space of chains of two morphisms is injectively fibrant. -/
theorem isInjectivelyFibrant_chainSpace (hX : IsInjectivelyFibrant X)
    (hS : ∀ l, (X.direction 0 l).IsSegalSpace) (x : Fin 3 → X.Object) :
    IsInjectivelyFibrant (chainSpace (a := ⦋2⦌) x) := fun A B i hi hw u ↦ by
  obtain ⟨v, hv⟩ := isInjectivelyFibrant_tensor (isInjectivelyFibrant_hom (x 0) (x 1) hX)
    (isInjectivelyFibrant_hom (x 1) (x 2) hX) i hi hw (u ≫ pairEdges x)
  have := hasLiftingProperty_pairEdges hX hS x i
  have sq : CommSq u i (pairEdges x) v := ⟨hv.symm⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- Chains of two morphisms are levelwise weakly equivalent to pairs of morphisms. -/
theorem isLevelwiseWeakEquivalence_pairEdges (hX : IsInjectivelyFibrant X)
    (hS : ∀ l, (X.direction 0 l).IsSegalSpace) (x : Fin 3 → X.Object) :
    IsLevelwiseWeakEquivalence (pairEdges x) :=
  isLevelwiseWeakEquivalence_of_hasLiftingProperty (hasLiftingProperty_pairEdges hX hS x)

end Canon.MultiSimplicialSpace
