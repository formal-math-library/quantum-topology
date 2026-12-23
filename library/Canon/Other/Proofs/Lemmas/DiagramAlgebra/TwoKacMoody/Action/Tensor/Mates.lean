import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.EvalPairUnit
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Mates
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tensor.Basic

/-!
# Mixed comparisons on linear presheaves

Let the dots of the action on the values be nilpotent and those of the action on the arguments
invertible. Then the differences of the dots of the two actions on linear presheaves are
invertible, and so are the mates of their mixed crossings.

## Main statements

* `Canon.TwoKacMoody.Action.isIso_dotSub`
* `Canon.TwoKacMoody.Action.isIso_mate`, `Canon.TwoKacMoody.Action.isIso_symm_mate`
-/

noncomputable section

open CategoryTheory Opposite MvPolynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex MixedCrossings

universe u v₁ v₂ w₁ w₂ z

variable {k : Type z} [CommRing k] {C₁ : Type v₁} [Category.{w₁} C₁] [Preadditive C₁]
  [Linear k C₁] {C₂ : Type v₂} [Category.{w₂} C₂] [Preadditive C₂] [Linear k C₂] {I : Type u}

omit [Linear k C₁] in
/-- A nilpotent endomorphism minus an invertible one commuting with it is invertible. -/
lemma isIso_sub_of_isNilpotent {W : C₁} {a b : W ⟶ W} (ha : IsNilpotent (End.of a)) [IsIso b]
    (h : a ≫ b = b ≫ a) : IsIso (a - b) := by
  rw [← isUnit_iff_isIso (End.of (a - b)), show End.of (a - b) = End.of a + -End.of b from
    sub_eq_add_neg _ _]
  exact ha.isUnit_add_right_of_commute ((isUnit_iff_isIso (End.of b)).2 ‹_›).neg
    (Commute.neg_right h.symm)

variable {A₁ : Action k C₁ I} {A₂ : Action k C₂ I}
  (hn : ∀ i N, IsNilpotent (End.of ((A₁.dot i).app N)))
  (hu : ∀ i N, IsIso ((A₂.dot i).app N))

include hn hu in
/-- The differences of the dots of the two actions are invertible. -/
theorem isIso_dotSub (i : I) (M : LinearPresheaf k C₂ C₁) :
    IsIso (dotSub (postAction C₂ A₁) (preAction C₁ A₂) i M) := by
  refine LinearPresheaf.isIso_of_app _ fun X => ?_
  rw [dotSub, Functor.map_sub]
  have := hu i X
  show IsIso ((A₁.dot i).app (M.obj.obj (op ((A₂.G (pos i)).obj X))) -
    (A₁.G (pos i)).map (M.obj.map ((A₂.dot i).app X).op))
  exact isIso_sub_of_isNilpotent (hn i _) ((A₁.dot i).naturality _).symm

variable {Q : I → I → MvPolynomial (Fin 2) k}
  (hiso : ∀ i M, IsIso (dotSub (postAction C₂ A₁) (preAction C₁ A₂) i M)) (i j : I)
  (M : LinearPresheaf k C₂ C₁)

/-- The mates of the crossings without factor are invertible. -/
theorem isIso_mate
    (hz₂ : ∀ N, A₂.unitApp j ((A₂.G (neg j)).obj N) ≫ (A₂.G (neg j)).map (A₂.counitApp j N) =
      𝟙 _) :
    IsIso (((interchange A₁ A₂).crossings Q hiso).mate i j M) :=
  (interchange A₁ A₂).isIso_mate_crossings hiso i j M (preAction_zigzag_neg C₁ j hz₂ M)

include hn hu in
/-- The mates of the crossings with the factor are invertible. -/
theorem isIso_symm_mate
    (hQ : j ≠ i → ∃ n, IsUnit (coeff (Finsupp.single 1 n) (Q j i)) ∧
      ∀ m ∈ (Q j i).support, m 0 = 0 → m = Finsupp.single 1 n)
    (hp₁ : ∀ N, (A₁.G (pos j)).map (A₁.unitApp j N) ≫ A₁.counitApp j ((A₁.G (pos j)).obj N) =
      𝟙 _)
    (hz₁ : ∀ N, A₁.unitApp j ((A₁.G (neg j)).obj N) ≫ (A₁.G (neg j)).map (A₁.counitApp j N) =
      𝟙 _) :
    IsIso (((interchange A₁ A₂).crossings Q hiso).symm.mate i j M) := by
  have hd : ∀ X,
      IsNilpotent (End.of (A₁.mateDot j (M.obj.obj (op ((A₂.G (pos i)).obj X))))) := fun X =>
    isNilpotent_mateDot (hn j _) (hp₁ _) (hz₁ _)
  have hw : ∀ X, IsIso ((A₁.G (neg j)).map (M.obj.map ((A₂.dot i).app X).op)) := fun X => by
    have := hu i X
    infer_instance
  have hc : ∀ X, A₁.mateDot j (M.obj.obj (op ((A₂.G (pos i)).obj X))) ≫
      (A₁.G (neg j)).map (M.obj.map ((A₂.dot i).app X).op) =
        (A₁.G (neg j)).map (M.obj.map ((A₂.dot i).app X).op) ≫
          A₁.mateDot j (M.obj.obj (op ((A₂.G (pos i)).obj X))) :=
    fun X => (mateDot_naturality A₁ j _).symm
  refine (interchange A₁ A₂).isIso_symm_mate_crossings hiso i j M (postAction_zigzag_pos C₂ j hp₁)
    (postAction_zigzag_neg C₂ j hz₁ M) (fun hji => LinearPresheaf.isIso_of_app _ fun X => ?_)
    (fun _ => LinearPresheaf.isIso_of_app _ fun X => ?_)
  · obtain ⟨n, hn₁, hn₂⟩ := hQ hji
    rw [map_evalPair_end]
    refine (isUnit_iff_isIso _).1 (KLR.isUnit_evalPair_of_isNilpotent ?_ (hd X)
      ((isUnit_iff_isIso _).2 (hw X)) hn₁ hn₂)
    exact (hc X).symm
  · rw [Functor.map_sub]
    have := hw X
    show IsIso (A₁.mateDot j (M.obj.obj (op ((A₂.G (pos i)).obj X))) -
      (A₁.G (neg j)).map (M.obj.map ((A₂.dot i).app X).op))
    exact isIso_sub_of_isNilpotent (hd X) (hc X)

end Canon.TwoKacMoody.Action

end
