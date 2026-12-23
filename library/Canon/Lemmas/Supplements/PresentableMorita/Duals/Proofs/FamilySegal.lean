import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cells
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.SegalShapes
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalent
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Segal
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainRows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RestrictionIsofibrations
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SegalOfChains

/-!
# The Segal condition for composite algebras

The composite algebras of the shapes `([1], …, [1], [k])` form a simplicial infinity-category with
the Segal condition.

## Main results

* `Supplements.isSegalFamily_algebraFamily`: the same for algebras with a stable property.
* `Supplements.PointedMorita.isSegalFamily`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Supplements

variable {n : ℕ} {a b c d : SimplexCategory}

/-- Each place of the shapes `([1], …, [1], [k])` is `k` or constant. -/
theorem lastShape_comp_eval (i : Fin n) :
    lastShape n ⋙ Pi.eval (fun _ => SimplexCategory) i = 𝟭 _ ∨
      lastShape n ⋙ Pi.eval (fun _ => SimplexCategory) i = (Functor.const _).obj ⦋1⦌ := by
  rw [lastShape, Functor.pi'_eval]
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- The shapes `([1], …, [1], [k])` keep monomorphisms. -/
theorem mono_lastShape_map (f : a ⟶ b) [Mono f] (i : Fin n) : Mono ((lastShape n).map f i) := by
  have key (G : SimplexCategory ⥤ SimplexCategory)
      (hG : G = 𝟭 _ ∨ G = (Functor.const _).obj ⦋1⦌) : Mono (G.map f) := by
    obtain rfl | rfl := hG
    · exact inferInstanceAs (Mono f)
    · exact inferInstanceAs (Mono (𝟙 ⦋1⦌))
  exact key _ (lastShape_comp_eval i)

/-- The shapes `([1], …, [1], [k])` keep intersections. -/
theorem isPullback_lastShape_map {g₁ : a ⟶ b} {g₂ : a ⟶ c} {f₁ : b ⟶ d} {f₂ : c ⟶ d}
    (sq : IsPullback g₁ g₂ f₁ f₂) (i : Fin n) : IsPullback ((lastShape n).map g₁ i)
      ((lastShape n).map g₂ i) ((lastShape n).map f₁ i) ((lastShape n).map f₂ i) := by
  have key (G : SimplexCategory ⥤ SimplexCategory)
      (hG : G = 𝟭 _ ∨ G = (Functor.const _).obj ⦋1⦌) :
      IsPullback (G.map g₁) (G.map g₂) (G.map f₁) (G.map f₂) := by
    obtain rfl | rfl := hG
    · exact sq
    · exact IsPullback.id_vert (𝟙 ⦋1⦌)
  exact key _ (lastShape_comp_eval i)

/-- The two parts of a simplex on both sides of a vertex meet in this vertex. -/
theorem isPullback_subinterval (i j : ℕ) :
    IsPullback (SimplexCategory.const ⦋0⦌ ⦋i⦌ (Fin.last i)) (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0)
      (SimplexCategory.subinterval (n := i + j) 0 i (by omega))
      (SimplexCategory.subinterval (n := i + j) i j le_rfl) :=
  .mk' (const_last_subinterval_eq i j _ _) (fun {T} φ ψ _ _ => by
    ext x : 3
    exact Subsingleton.elim (α := Fin 1) _ _)
      fun T a b e => HigherFusion.subinterval_meet i j T a b e

section Family

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} [SSet.InnerFibration p]
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop} (hP : PredStable p P)
  (hE : ∀ (J : Fin n → SimplexCategory) (M M' : NDelta.over.{u} J ⟶ C),
    AreNaturallyEquivalentOver p M M' → P J M → P J M')
include hE

/-- Restriction of algebras to a part of a shape is an isofibration. -/
theorem isIsofibration_restrAlg {I J : Fin n → SimplexCategory} {f : I ⟶ J}
    (hf : ∀ i, Mono (f i)) : IsIsofibration (restrAlg hP f) := by
  have : Mono (restrAlg hP (𝟙 I)) := by
    rw [FurtherTheory.restrAlg_id]
    infer_instance
  exact isIsofibration_of_isPullback_restrAlg hP (hE J) (g₁ := 𝟙 I) (g₂ := 𝟙 I) hf hf
    (fun i => have := hf i; IsKernelPair.id_of_mono (f i))
    (IsKernelPair.id_of_mono (restrAlg hP (𝟙 I))) (Category.comp_id _) (Category.comp_id _)

/-- **The Segal condition for algebras** of the shapes `([1], …, [1], [k])` holds if it holds for
their spaces of chains. -/
theorem isSegalFamily_algebraFamily (hn : 1 ≤ n) (h : ∀ l, IsSegalSpace
      (chains ((lastShape n).op ⋙ restrAlgFunctor hP) ⋙ (evaluation _ _).obj l)) :
    IsSegalFamily ((lastShape n).op ⋙ restrAlgFunctor hP) := by
  refine isSegalFamily_of_isSegalSpace_chains (fun k => ?_) ?_
    (fun i => isIsofibration_restrAlg hP hE (mono_lastShape_map _)) (fun i j =>
      isIsofibration_of_isPullback_restrAlg hP (hE _) (mono_lastShape_map _) (mono_lastShape_map _)
        (isPullback_lastShape_map (isPullback_subinterval i j)) (IsPullback.of_hasPullback _ _)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)) h
  · have : SSet.Quasicategory (NDelta.{u} n) := inferInstanceAs (SSet.Quasicategory (nerve _))
    exact quasicategory_inf_fullSubcomplex _ _
  · have h₀ : lastShape n ⋙ Pi.eval (fun _ => SimplexCategory) ⟨n - 1, by omega⟩ = 𝟭 _ := by
      rw [lastShape, Functor.pi'_eval]
      exact if_neg (by simp; omega)
    have key (G : SimplexCategory ⥤ SimplexCategory) (hG : G = 𝟭 _) (x y) :
        G.map (SimplexCategory.δ (1 : Fin 2)) x ≠ G.map (SimplexCategory.δ (0 : Fin 2)) y := by
      subst hG
      have h (x y : Fin 1) : SimplexCategory.δ (1 : Fin 2) x ≠ SimplexCategory.δ (0 : Fin 2) y := by
        rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
        decide
      exact h x y
    exact isIsofibration_lift_restrAlg hP (hE _) (mono_lastShape_map _) (mono_lastShape_map _)
      (key _ h₀)

end Family

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}

/-- A map naturally equivalent to a lifted algebra is one. -/
theorem IsMonoidalFibration.isLifted_of_areNaturallyEquivalent (h : IsMonoidalFibration q w)
    (k : SegalGamma) (J : Fin n → SimplexCategory)
    {M M' : NDelta.over.{u} J ⟶ (deltaPower (w ≫ q) n k : SSet.{u})}
    (hM : AreNaturallyEquivalent M M') (hl : h.IsLifted k J M) : h.IsLifted k J M' := by
  have := innerFibration_deltaPower_proj (n := n) h.base k
  have : SSet.Quasicategory V := h.quasicategory_base
  have := h.fibration.1
  have : SSet.Quasicategory W := SSet.quasicategory_of_innerFibration w
  exact ⟨(DeltaAlg.isComposite_iff_of_areNaturallyEquivalent _ J (hM.comp_right _)).1 hl.1,
    fun e => (hM.comp_right _).uncurry.isCoCartesianEdge_app h.fibration.1 (hl.2 e)⟩

namespace PointedMorita

variable (P : PointedMorita q w n) (h : IsPointing q w) (hn : 1 ≤ n)
include h hn

/-- Composite algebras form an uple Segal space. -/
theorem isNUpleSegal_plain (k : SegalGamma) : IsNUpleSegal (P.plain.obj k) := by
  obtain ⟨-, e, -⟩ := P.exists_iso_liftedAlgebras h hn
  exact ((h.isMonoidalFibration.isSymmetricMonoidalUple_algebras hn).1 k).of_iso (e.app k).symm

/-- **The Segal condition** for composite algebras. -/
theorem isSegalFamily : IsSegalFamily (lastFamily (P.plain.obj (1 : ℕ))) := by
  obtain ⟨-, β, -⟩ := P.exists_family_iso h hn (1 : ℕ)
  obtain ⟨-, e, -⟩ := P.exists_chains_iso h hn (1 : ℕ)
  have := innerFibration_deltaPower_proj (n := n) h.isSymmetricMonoidal (1 : ℕ)
  exact (isSegalFamily_algebraFamily _ (fun J M M' hM =>
    (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent _ J hM.areNaturallyEquivalent).1) hn
      fun l => (IsNUpleSegal.isSegalSpace_cells_column (P.isNUpleSegal_plain h hn (1 : ℕ)) hn
        (Nat.lt_succ_self n) l).of_iso (Functor.isoWhiskerRight (e.symm ≪≫
          Functor.isoWhiskerRight β AdditionalLemmas.SegalCompletion.classifyingFunctor) _)).of_iso
            β.symm

/-- **The Segal condition** for composite algebras with points. -/
theorem isSegalFamily_pointed : IsSegalFamily (lastFamily (P.pointed.obj (1 : ℕ))) := by
  obtain ⟨α, -, -⟩ := P.exists_family_iso h hn (1 : ℕ)
  obtain ⟨e, -, -⟩ := P.exists_chains_iso h hn (1 : ℕ)
  obtain ⟨a, -, -⟩ := P.exists_iso_liftedAlgebras h hn
  have hY : IsNUpleSegal (P.pointed.obj (1 : ℕ)) :=
    (h.isMonoidalFibration.isNUpleSegal_liftedAlgebras hn (1 : ℕ)).of_iso (a.app (1 : ℕ)).symm
  have := innerFibration_deltaPower_proj (n := n) h.isSymmetricMonoidal_comp (1 : ℕ)
  exact (isSegalFamily_algebraFamily _ (fun J M M' hM =>
    h.isMonoidalFibration.isLifted_of_areNaturallyEquivalent _ J hM.areNaturallyEquivalent) hn
      fun l => (IsNUpleSegal.isSegalSpace_cells_column hY hn
        (Nat.lt_succ_self n) l).of_iso (Functor.isoWhiskerRight (e.symm ≪≫
          Functor.isoWhiskerRight α AdditionalLemmas.SegalCompletion.classifyingFunctor) _)).of_iso
            α.symm

end PointedMorita

end Supplements

end
