import Canon.CobordismSingularities.Proofs.Assembly.Sums
import Canon.Lemmas.CobordismProgram.Excision.HomotopyPullbackGap
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting

/-!
# Joint homotopy pullbacks

Let a space `E` lie over a space `B`, and let `B` map to the bases of a family of maps.  The space
`E` is the joint pullback of the family if a point of `E` is one of `B` with a lift of its image
along each of the maps.

## Main definitions

* `Supplements.IsJointPullback e x b q`: the notion.

## Main results

* `Supplements.isJointPullback_comp_iff`: families with the same fibres.
* `Supplements.isJointPullback_iff_of_lifts`: unique lifts over the image of `B`.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismSingularities

noncomputable section

namespace Supplements

variable {K : Type}

/-- A product of fibrations is a fibration. -/
theorem fibration_piMap {X Y : K → SSet.{0}} (f : ∀ k, X k ⟶ Y k) [h : ∀ k, Fibration (f k)] :
    Fibration (Limits.Pi.map f) := by
  simp only [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  exact MorphismProperty.limMap _ fun k => h k.as

variable {E B : SSet.{0}} {X O X' O' : K → SSet.{0}}

/-- A point of `E` is one of `B` with a lift of its image along each map of the family. -/
def IsJointPullback (e : E ⟶ B) (x : ∀ k, E ⟶ X k) (b : ∀ k, B ⟶ O k) (q : ∀ k, X k ⟶ O k) :
    Prop :=
  IsHomotopyPullback (Pi.lift x) e (Limits.Pi.map q) (Pi.lift b)

variable {e : E ⟶ B} {x : ∀ k, E ⟶ X k} {b : ∀ k, B ⟶ O k} {q : ∀ k, X k ⟶ O k}

/-- **Families with the same fibres** have the same joint pullbacks. -/
theorem isJointPullback_comp_iff [∀ k, SSet.KanComplex (X k)] [∀ k, SSet.KanComplex (O k)]
    [∀ k, SSet.KanComplex (X' k)] [∀ k, SSet.KanComplex (O' k)] {t : ∀ k, X k ⟶ X' k}
    {q' : ∀ k, X' k ⟶ O' k} {u : ∀ k, O k ⟶ O' k}
    (h : ∀ k, IsHomotopyPullback (t k) (q k) (q' k) (u k)) (w : ∀ k, x k ≫ q k = e ≫ b k) :
    IsJointPullback e x b q ↔ IsJointPullback e (fun k => x k ≫ t k) (fun k => b k ≫ u k) q' := by
  have := kanComplex_pi X'
  have := kanComplex_pi O
  have := kanComplex_pi O'
  have hP := (isHomotopyPullback_iff (piMap_square fun k => (h k).1)).2
    (isWeakEquivalence_lift_piMap _ fun k => (isHomotopyPullback_iff (h k).1).1 (h k))
  have w' : Pi.lift x ≫ Limits.Pi.map q = e ≫ Pi.lift b :=
    Pi.hom_ext _ _ fun k => by simp [w]
  have hx : Pi.lift x ≫ Limits.Pi.map t = Pi.lift fun k => x k ≫ t k :=
    Pi.hom_ext _ _ fun k => by simp
  have hb : Pi.lift b ≫ Limits.Pi.map u = Pi.lift fun k => b k ≫ u k :=
    Pi.hom_ext _ _ fun k => by simp
  unfold IsJointPullback
  rw [← hx, ← hb]
  exact Pullback.isHomotopyPullback_paste_iff hP w'

/-- **Unique lifts.**  Let maps `α k` lift uniquely over the image of `B`.  Then `E` is the joint
pullback of the targets if and only if it is that of the sources. -/
theorem isJointPullback_iff_of_lifts [SSet.KanComplex B] [∀ k, SSet.KanComplex (X k)]
    [∀ k, SSet.KanComplex (O k)] [∀ k, SSet.KanComplex (X' k)] {x' : ∀ k, E ⟶ X' k}
    {α : ∀ k, X' k ⟶ X k} [∀ k, Fibration (q k)] [∀ k, Fibration (α k)]
    (h : ∀ k {A C : SSet.{0}} (m : A ⟶ C) [Mono m] (u : A ⟶ X' k) (v : C ⟶ X k),
      u ≫ α k = m ≫ v → (∀ c : C _⦋0⦌, (v ≫ q k).app _ c ∈ Set.range ((b k).app (op ⦋0⦌))) →
        ∃ t, m ≫ t = u ∧ t ≫ α k = v)
    (w : ∀ k, x' k ≫ α k ≫ q k = e ≫ b k) :
    IsJointPullback e (fun k => x' k ≫ α k) b q ↔ IsJointPullback e x' b fun k => α k ≫ q k := by
  have := kanComplex_pi X
  have := kanComplex_pi O
  have := kanComplex_pi X'
  have := fibration_piMap q
  have := fibration_piMap fun k => α k ≫ q k
  let Q := Limits.Pi.map q
  let Q' := Limits.Pi.map fun k => α k ≫ q k
  let β := Pi.lift b
  have hQ : Q' = Limits.Pi.map α ≫ Q := by simp only [Q, Q', Limits.Pi.map_comp_map]
  let g : pullback Q' β ⟶ pullback Q β :=
    pullback.lift (pullback.fst _ _ ≫ Limits.Pi.map α) (pullback.snd _ _) (by
      rw [Category.assoc, ← hQ, pullback.condition])
  have hf : g ≫ pullback.fst Q β = pullback.fst Q' β ≫ Limits.Pi.map α := pullback.lift_fst _ _ _
  have hs : g ≫ pullback.snd Q β = pullback.snd Q' β := pullback.lift_snd _ _ _
  have hg : Canon.IsWeakEquivalence g := by
    refine Canon.IsWeakEquivalence.of_rlp fun A C m hm => ⟨fun {u v} sq => ?_⟩
    have : Mono m := hm
    have hv : ∀ k, v ≫ pullback.fst Q β ≫ Pi.π X k ≫ q k = v ≫ pullback.snd Q β ≫ b k :=
      fun k => by
        simpa [Q, β] using congrArg (v ≫ · ≫ Pi.π O k) (pullback.condition (f := Q) (g := β))
    choose t ht ht' using fun k => h k m (u ≫ pullback.fst Q' β ≫ Pi.π X' k)
      (v ≫ pullback.fst Q β ≫ Pi.π X k) (by
        rw [← reassoc_of% sq.w, reassoc_of% hf, Limits.Pi.map_π, Category.assoc, Category.assoc])
      fun c => ⟨(v ≫ pullback.snd Q β).app _ c, by
        rw [← NatTrans.comp_app_apply, Category.assoc, Category.assoc, Category.assoc, hv]⟩
    refine CommSq.HasLift.mk' ⟨pullback.lift (Pi.lift t) (v ≫ pullback.snd _ _) ?_, ?_, ?_⟩
    · refine Pi.hom_ext _ _ fun k => ?_
      simp [Q', β, reassoc_of% ht', hv]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst]
        exact Pi.hom_ext _ _ fun k => by rw [Category.assoc, Pi.lift_π, ht, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, ← reassoc_of% sq.w, hs]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hf, pullback.lift_fst_assoc]
        exact Pi.hom_ext _ _ fun k => by
          rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, ht', Category.assoc]
      · rw [Category.assoc, hs, pullback.lift_snd]
  have w₁ : Pi.lift x' ≫ Q' = e ≫ β := Pi.hom_ext _ _ fun k => by simp [Q', β, w]
  have w₂ : (Pi.lift fun k => x' k ≫ α k) ≫ Q = e ≫ β :=
    Pi.hom_ext _ _ fun k => by simp [Q, β, w]
  have e₁ : pullback.lift (Pi.lift x') e w₁ ≫ g = pullback.lift _ e w₂ :=
    pullback.hom_ext (by
      rw [Category.assoc, hf, pullback.lift_fst_assoc, pullback.lift_fst]
      exact Pi.hom_ext _ _ fun k => by simp) (by
      rw [Category.assoc, hs, pullback.lift_snd, pullback.lift_snd])
  have hg' : IsWeakEquivalence g := (Bridge.isWeakEquivalence_iff _).1 hg
  unfold IsJointPullback
  rw [CobordismProgram.isHomotopyPullback_iff_pullbackLift w₁,
    CobordismProgram.isHomotopyPullback_iff_pullbackLift w₂, ← e₁]
  exact ⟨hg'.of_comp_right, fun h => h.comp hg'⟩

end Supplements
