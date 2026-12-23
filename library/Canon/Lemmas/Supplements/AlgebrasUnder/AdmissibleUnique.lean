import Canon.Lemmas.InfinityCat.CommutativeModules.PureExtension
import Canon.Lemmas.InfinityCat.KanExtension.RightUnique
import Canon.Lemmas.Supplements.AlgebrasUnder.RelativeEquivalence

/-!
# Admissible maps are determined by their semi-inert parts

An admissible map on the labelled semi-inert maps is a right Kan extension of its values at the
constant labels.  So two of them are equivalent if these values are, relative to any set of them.

## Main results

* `InfinityCat.LabelledSemiInert.IsAdmissible.areEquivalentRel`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.LabelledSemiInert.IsAdmissible

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q] {n : ℕ}
  {σ : ComposableArrows FinPtd.{u} n} {F F' : nerve (LabelledSemiInert σ) ⟶ C}

/-- Two right Kan extensions with the same values on `P` are joined by an invertible homotopy that
is constant on `P`.  This is `KanExtension.exists_invertible_homotopy` with the last clause added. -/
theorem exists_invertible_homotopy_within {Q : Type u} [Category.{0} Q] {P : Q → Prop}
    {X S : SSet.{u}} {q : X ⟶ S} {v : nerve Q ⟶ S} [InnerFibration q] {F F' : nerve Q ⟶ X}
    (hFv : F ≫ q = v) (hF'v : F' ≫ q = v) (hF : KanExtension.IsRightKanExtension q P F)
    (hF' : KanExtension.IsRightKanExtension q P F')
    (heq : ∀ (d : SimplexCategoryᵒᵖ) (x : (nerve Q).obj d),
      (∀ i : Fin (d.unop.len + 1), P (x.obj i)) → F.app d x = F'.app d x) :
    ∃ H : Δ[1] ⊗ nerve Q ⟶ X, atEnd 0 H = F ∧ atEnd 1 H = F' ∧
      H ≫ q = snd Δ[1] (nerve Q) ≫ v ∧
      (∀ a : (nerve Q) _⦋0⦌, Nonempty (Edge.mk' (component H a)).InvStruct) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj d) (x : (nerve Q).obj d),
        (∀ i : Fin (d.unop.len + 1), P (x.obj i)) → H.app d (s, x) = F.app d x := by
  obtain ⟨Φ, hΦv, hΦP, hΦ₀, hΦ₁⟩ := KanExtension.exists_homotopy_times hFv hF'v hF' heq
  obtain ⟨Φ', hΦ'v, hΦ'P, hΦ'₀, hΦ'₁⟩ :=
    KanExtension.exists_homotopy_times hF'v hFv hF fun d x h ↦ (heq d x h).symm
  let J : Δ[1] ⊗ nerve Q ⟶ nerve (Q × Fin (1 + 1)) :=
    lift (snd Δ[1] (nerve Q)) (fst Δ[1] (nerve Q)) ≫ KanExtension.timesJoin Q 1
  have hJ (ε : Fin 2) (d : SimplexCategoryᵒᵖ) (y : (nerve Q).obj d) :
      (atEnd ε J).app d y = (KanExtension.slice Q ε).app d y :=
    KanExtension.chain_ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl
  refine ⟨J ≫ Φ, ?_, ?_, ?_, fun v₀ ↦ ?_, fun d s x hx ↦ hΦP d (J.app d (s, x)) hx⟩
  · ext d y
    exact (congrArg (fun t ↦ Φ.app d t) (hJ 0 d y)).trans (hΦ₀ d y)
  · ext d y
    exact (congrArg (fun t ↦ Φ.app d t) (hJ 1 d y)).trans (hΦ₁ d y)
  · rw [Category.assoc, hΦv]
    ext d ⟨s, y⟩
    rfl
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v₀
    have e : component (J ≫ Φ) (nerveEquiv.symm a) =
        Φ.app (op ⦋1⦌) (KanExtension.timeEdge a (Fin.zero_le (1 : Fin (1 + 1)))) := by
      change SSet.yonedaEquiv ((lift (𝟙 Δ[1]) (const (nerveEquiv.symm a)) ≫ J) ≫ Φ) = _
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (fun t ↦ Φ.app (op ⦋1⦌) t) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    rw [e]
    obtain ⟨z, hz₂, hz₀, hz₁⟩ := KanExtension.exists_triangle hFv hF Φ Φ' hΦv hΦ'v hΦP
      (fun d x h ↦ (hΦ'P d x h).trans (heq d
        ((nerveMap (CategoryTheory.Prod.fst Q (Fin (1 + 1)))).app d x) fun i ↦ h i).symm)
      hΦ₀ hΦ₁ hΦ'₀ hΦ'₁ a
    obtain ⟨z', hz'₂, hz'₀, hz'₁⟩ := KanExtension.exists_triangle hF'v hF' Φ' Φ hΦ'v hΦv hΦ'P
      (fun d x h ↦ (hΦP d x h).trans (heq d
        ((nerveMap (CategoryTheory.Prod.fst Q (Fin (1 + 1)))).app d x) fun i ↦ h i))
      hΦ'₀ hΦ'₁ hΦ₀ hΦ₁ a
    have hsrc (Θ : nerve (Q × Fin (1 + 1)) ⟶ X) (ε : Fin 2) (G : nerve Q ⟶ X)
        (h : ∀ (d : SimplexCategoryᵒᵖ) (y : (nerve Q).obj d),
          Θ.app d ((KanExtension.slice Q ε).app d y) = G.app d y) :
        X.δ ε.rev (Θ.app (op ⦋1⦌)
          (KanExtension.timeEdge a (Fin.zero_le (1 : Fin (1 + 1))))) =
          G.app (op ⦋0⦌) (nerveEquiv.symm a) := by
      have hε : (nerve (Q × Fin (1 + 1))).δ ε.rev
          (KanExtension.timeEdge a (Fin.zero_le (1 : Fin (1 + 1)))) =
          (KanExtension.slice Q ε).app (op ⦋0⦌) (nerveEquiv.symm a) := by
        clear h
        fin_cases ε <;> exact ComposableArrows.ext₀ rfl
      rw [← δ_naturality_apply]
      exact (congrArg (fun t ↦ Θ.app (op ⦋0⦌) t) hε).trans (h (op ⦋0⦌) (nerveEquiv.symm a))
    exact ⟨⟨Edge.mk
        (Φ'.app (op ⦋1⦌) (KanExtension.timeEdge a (Fin.zero_le (1 : Fin (1 + 1)))))
        ((hsrc Φ' 0 F' hΦ'₀).trans (hsrc Φ 1 F' hΦ₁).symm)
        ((hsrc Φ' 1 F hΦ'₁).trans (hsrc Φ 0 F hΦ₀).symm),
      Edge.CompStruct.mk z hz₂ hz₀
        (hz₁.trans (congrArg (fun y ↦ X.σ 0 y) (hsrc Φ 0 F hΦ₀).symm)),
      Edge.CompStruct.mk z' hz'₂ hz'₀
        (hz'₁.trans (congrArg (fun y ↦ X.σ 0 y) (hsrc Φ 1 F' hΦ₁).symm))⟩⟩

/-- Admissible maps with the same semi-inert part are equivalent relative to it. -/
theorem areEquivalentRel_range (hF : IsAdmissible q F) (hF' : IsAdmissible q F')
    (h : nerveMap (ofSemiInert σ) ≫ F = nerveMap (ofSemiInert σ) ≫ F') :
    AreEquivalentRel q (Subcomplex.range (nerveMap (ofSemiInert σ))) F F' := by
  have hq : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨H, h₀, h₁, hv, hi, hH⟩ := exists_invertible_homotopy_within
    (Q := LabelledSemiInert σ) (P := IsPure)
    hF.1 hF'.1 (isRightKanExtension_isPure hF) (isRightKanExtension_isPure hF') fun d x hx ↦ by
      rw [← comp_forget_ofSemiInert (x : ComposableArrows (LabelledSemiInert σ) d.unop.len) hx]
      exact congrArg (fun φ ↦ φ.app d
        ((x : ComposableArrows (LabelledSemiInert σ) d.unop.len) ⋙ forget σ)) h
  refine ⟨lift (snd _ _) (fst _ _) ≫ H, ⟨?_, fun z ↦ ?_⟩, h₀, h₁, ?_⟩
  · rw [Category.assoc, hv, lift_snd_assoc, hF.1]
  · rw [comp_lift_assoc, lift_fst, lift_snd]
    exact isCoCartesianEdge_of_invStruct q (hi z)
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨_, y, rfl⟩, t⟩ ↦ ?_
    exact hH d t _ fun _ _ ↦ rfl

/-- **Admissible maps with equivalent semi-inert parts are equivalent.** -/
theorem areEquivalentRel (hF : IsAdmissible q F) (hF' : IsAdmissible q F')
    {B : (nerve (SemiInertOver σ)).Subcomplex}
    (h : AreEquivalentRel q B (nerveMap (ofSemiInert σ) ≫ F) (nerveMap (ofSemiInert σ) ≫ F')) :
    AreEquivalentRel q (B.image (nerveMap (ofSemiInert σ))) F F' := by
  have hq : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have : Mono (nerveMap (ofSemiInert σ)) := mono_of_mono_fac (h := 𝟙 _)
    (show nerveMap (ofSemiInert σ) ≫ nerveMap (forget σ) = 𝟙 _ from rfl)
  obtain ⟨K, hK, hK₀, hK₁, hKB⟩ := h
  obtain ⟨G, hG, hGK, hG₀⟩ := Straightening.IsVerticalHomotopy.extend_zero hq
    (nerveMap (ofSemiInert σ)) F K hK hK₀
  have hG₁ : IsAdmissible q (ι₁ ≫ G) := by
    refine ⟨hG.ι₁_comp.trans hF.1, fun a b g hg ↦ ?_⟩
    refine (Straightening.isCoCartesianEdge_iff_of_verticalHomotopy hq G _ hG.comp_eq hG.component
      _).1 ?_
    rw [hG₀]
    exact hF.2 a b g hg
  have h₁ : AreEquivalentRel q (B.image (nerveMap (ofSemiInert σ))) F (ι₁ ≫ G) := by
    refine ⟨G, hG, hG₀, rfl, ?_⟩
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨_, y, hy, rfl⟩, t⟩ ↦ ?_
    exact (congrArg (fun φ : nerve (SemiInertOver σ) ⊗ Δ[1] ⟶ C ↦ φ.app d (y, t)) hGK).trans
      (congrArg (fun φ ↦ φ.app d ((⟨y, hy⟩, t) : ((B : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d)) hKB)
  refine h₁.trans hq ((hG₁.areEquivalentRel_range hF' ?_).mono (Subcomplex.image_le_range _ _))
  rw [← ι₁_comp_assoc, hGK, hK₁]

end InfinityCat.LabelledSemiInert.IsAdmissible
