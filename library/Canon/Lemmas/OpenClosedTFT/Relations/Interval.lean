/-
The interval is a symmetric Frobenius object in the category of words.
-/
import Canon.Lemmas.OpenClosedTFT.Relations.Generators
import Canon.CategoryTheory.Monoidal.Frobenius

/-!
# The Frobenius relations of the interval

Both sides of every relation are planar with the same successor, hence equal.

## Main results

* `OpenClosedWord.PlanarGenerators.one_mulA` and the other laws of a Frobenius object.
* `OpenClosedWord.PlanarGenerators.braiding_mul_counitA`: the pairing is symmetric.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT OpenClosedTFT.SurfaceDatum Equiv

attribute [local instance] Circles.listFintype Intervals.listFintype Intervals.decEq

noncomputable section

namespace OpenClosedWord

/-- The third place of a word which begins with three intervals. -/
abbrev thirdInterval {a : List (Fin 2)} : Intervals (1 :: 1 :: 1 :: a) := Sum.inr secondInterval

/-- The successor of the open surface with three incoming intervals and one outgoing. -/
def mulMulSucc : Perm (HomIntervals ((interval ⊗ interval) ⊗ interval) interval) :=
  cycle₄ (Sum.inl firstInterval) (Sum.inl secondInterval) (Sum.inl thirdInterval)
    (Sum.inr firstInterval)

/-- The successor of the open surface with one incoming interval and three outgoing. -/
def comulComulSucc : Perm (HomIntervals interval (interval ⊗ interval ⊗ interval)) :=
  cycle₄ (Sum.inl firstInterval) (Sum.inr thirdInterval) (Sum.inr secondInterval)
    (Sum.inr firstInterval)

/-- The successor of the open surface with two incoming intervals and two outgoing. -/
def mulComulSucc : Perm (HomIntervals (interval ⊗ interval) (interval ⊗ interval)) :=
  cycle₄ (Sum.inl firstInterval) (Sum.inl secondInterval) (Sum.inr secondInterval)
    (Sum.inr firstInterval)

/-- The successor of the opposite multiplication of intervals. -/
def mulOpSucc : Perm (HomIntervals (interval ⊗ interval) interval) :=
  cycle₃ (Sum.inl secondInterval) (Sum.inl firstInterval) (Sum.inr firstInterval)

/-- The successor of the pairing of intervals. -/
def pairingSucc : Perm (HomIntervals (interval ⊗ interval) (𝟙_ OpenClosedWord)) :=
  swap (Sum.inl firstInterval) (Sum.inl secondInterval)

/-- The word of one interval has an interval. -/
theorem nonempty_interval : Nonempty (Circles interval.seq ⊕ Intervals interval.seq) :=
  ⟨Sum.inr firstInterval⟩

/-- The word of two intervals has an interval. -/
theorem nonempty_interval_tensor :
    Nonempty (Circles (interval ⊗ interval).seq ⊕ Intervals (interval ⊗ interval).seq) :=
  ⟨Sum.inr firstInterval⟩

/-- The components in the two sides of a Frobenius equation are linked. -/
theorem linkedFrobenius (x : ((planarPair comulSucc stripSucc).disjointUnion
    (planarPair stripSucc mulSucc)).Comp) :
    Relation.EqvGen (((planarPair comulSucc stripSucc).disjointUnion
      (planarPair stripSucc mulSucc)).glueRel
        (middleSwap _ (Circles (interval ⊗ interval ⊗ interval).seq) _)
        (middleSwap _ (Intervals (interval ⊗ interval ⊗ interval).seq) _)) x
      (Sum.inl (Sum.inl ())) := by
  rcases x with (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)
  · exact .refl _
  · exact .trans _ _ _ (eqvGen_interval thirdInterval)
      (.symm _ _ (eqvGen_interval
          (secondInterval : Intervals (interval ⊗ interval ⊗ interval).seq)))
  · exact .symm _ _ (eqvGen_interval
      (firstInterval : Intervals (interval ⊗ interval ⊗ interval).seq))
  · exact .symm _ _ (eqvGen_interval
      (secondInterval : Intervals (interval ⊗ interval ⊗ interval).seq))

/-- The components in the two sides of the second Frobenius equation are linked. -/
theorem linkedFrobenius' (x : ((planarPair stripSucc comulSucc).disjointUnion
    (planarPair mulSucc stripSucc)).Comp) :
    Relation.EqvGen (((planarPair stripSucc comulSucc).disjointUnion
      (planarPair mulSucc stripSucc)).glueRel
        (middleSwap _ (Circles (interval ⊗ interval ⊗ interval).seq) _)
        (middleSwap _ (Intervals (interval ⊗ interval ⊗ interval).seq) _)) x
      (Sum.inr (Sum.inl ())) := by
  rcases x with (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)
  · exact eqvGen_interval (firstInterval : Intervals (interval ⊗ interval ⊗ interval).seq)
  · exact eqvGen_interval (secondInterval : Intervals (interval ⊗ interval ⊗ interval).seq)
  · exact .refl _
  · exact .trans _ _ _
      (.symm _ _ (eqvGen_interval (thirdInterval : Intervals (interval ⊗ interval ⊗ interval).seq)))
      (eqvGen_interval (secondInterval : Intervals (interval ⊗ interval ⊗ interval).seq))

namespace PlanarGenerators

variable (G : PlanarGenerators)

/-- The multiplication of intervals is associative. -/
theorem mul_assocA :
    G.mulA ▷ interval ≫ G.mulA = (α_ _ _ _).hom ≫ interval ◁ G.mulA ≫ G.mulA := by
  have hl : IsPlanar ((G.mulA ⊗ₘ 𝟙 interval) ≫ G.mulA) mulMulSucc :=
    G.isPlanar_mulA.tensor_comp isPlanar_id_interval G.isPlanar_mulA nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  have hr : IsPlanar ((𝟙 interval ⊗ₘ G.mulA) ≫ G.mulA) mulMulSucc :=
    isPlanar_id_interval.tensor_comp G.isPlanar_mulA G.isPlanar_mulA nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  rw [← tensorHom_id, ← id_tensorHom]
  exact (hl.eq hr).trans (Category.id_comp _).symm

/-- The unit of the interval is neutral on the left. -/
theorem one_mulA : G.oneA ▷ interval ≫ G.mulA = (λ_ interval).hom := by
  have h : IsPlanar ((G.oneA ⊗ₘ 𝟙 interval) ≫ G.mulA) stripSucc :=
    G.isPlanar_oneA.tensor_comp isPlanar_id_interval G.isPlanar_mulA nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  rw [← tensorHom_id]
  exact IsPlanar.eq h isPlanar_id_interval

/-- The unit of the interval is neutral on the right. -/
theorem mul_oneA : interval ◁ G.oneA ≫ G.mulA = (ρ_ interval).hom := by
  have h : IsPlanar ((𝟙 interval ⊗ₘ G.oneA) ≫ G.mulA) stripSucc :=
    isPlanar_id_interval.tensor_comp G.isPlanar_oneA G.isPlanar_mulA nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  rw [← id_tensorHom]
  exact IsPlanar.eq h isPlanar_id_interval

/-- The comultiplication of intervals is coassociative. -/
theorem comul_assocA :
    G.comulA ≫ interval ◁ G.comulA = G.comulA ≫ G.comulA ▷ interval ≫ (α_ _ _ _).hom := by
  have hl : IsPlanar (G.comulA ≫ (𝟙 interval ⊗ₘ G.comulA)) comulComulSucc :=
    G.isPlanar_comulA.comp_tensor isPlanar_id_interval G.isPlanar_comulA nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  have hr : IsPlanar (G.comulA ≫ (G.comulA ⊗ₘ 𝟙 interval)) comulComulSucc :=
    G.isPlanar_comulA.comp_tensor G.isPlanar_comulA isPlanar_id_interval nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  rw [← tensorHom_id, ← id_tensorHom]
  exact (hl.eq hr).trans (congrArg (G.comulA ≫ ·) (Category.comp_id _).symm)

/-- The counit of the interval is neutral on the left. -/
theorem counit_comulA : G.comulA ≫ G.counitA ▷ interval = (λ_ interval).inv := by
  have h : IsPlanar (G.comulA ≫ (G.counitA ⊗ₘ 𝟙 interval)) stripSucc :=
    G.isPlanar_comulA.comp_tensor G.isPlanar_counitA isPlanar_id_interval nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  rw [← tensorHom_id]
  exact IsPlanar.eq h isPlanar_id_interval

/-- The counit of the interval is neutral on the right. -/
theorem comul_counitA : G.comulA ≫ interval ◁ G.counitA = (ρ_ interval).inv := by
  have h : IsPlanar (G.comulA ≫ (𝟙 interval ⊗ₘ G.counitA)) stripSucc :=
    G.isPlanar_comulA.comp_tensor isPlanar_id_interval G.isPlanar_counitA nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  rw [← id_tensorHom]
  exact IsPlanar.eq h isPlanar_id_interval

/-- The first Frobenius equation of the interval. -/
theorem mul_comulA : G.mulA ≫ G.comulA =
    G.comulA ▷ interval ≫ (α_ _ _ _).hom ≫ interval ◁ G.mulA := by
  have hl : IsPlanar (G.mulA ≫ G.comulA) mulComulSucc :=
    G.isPlanar_mulA.comp G.isPlanar_comulA nonempty_interval 6 (by decide) (by decide)
  let f₀ := G.comulA ⊗ₘ 𝟙 interval
  let f : interval ⊗ interval ⟶ interval ⊗ interval ⊗ interval := f₀
  have hr : IsPlanar (f ≫ (𝟙 interval ⊗ₘ G.mulA)) mulComulSucc :=
    isPlanar_comp_of_isLinked (l := interval ⊗ interval) (m := interval ⊗ interval ⊗ interval)
      (n := interval ⊗ interval) (G.isPlanar_comulA.tensor isPlanar_id_interval)
      (isPlanar_id_interval.tensor G.isPlanar_mulA)
      (fun x y => .trans _ _ _ (linkedFrobenius x) (.symm _ _ (linkedFrobenius y))) ⟨Sum.inl ()⟩
      (windows_planarPair _ _) (windows_planarPair _ _) 6 (by decide)
      (eq_totalChar_add comulSucc stripSucc stripSucc mulSucc (by decide))
  rw [← tensorHom_id, ← id_tensorHom]
  exact (hl.eq hr).trans (congrArg (f ≫ ·) (Category.id_comp _).symm)

/-- The second Frobenius equation of the interval. -/
theorem mul_comulA' : G.mulA ≫ G.comulA =
    interval ◁ G.comulA ≫ (α_ _ _ _).inv ≫ G.mulA ▷ interval := by
  have hl : IsPlanar (G.mulA ≫ G.comulA) mulComulSucc :=
    G.isPlanar_mulA.comp G.isPlanar_comulA nonempty_interval 6 (by decide) (by decide)
  let f₀ := 𝟙 interval ⊗ₘ G.comulA
  let f : interval ⊗ interval ⟶ (interval ⊗ interval) ⊗ interval := f₀
  have hr : IsPlanar (f ≫ (G.mulA ⊗ₘ 𝟙 interval)) mulComulSucc :=
    isPlanar_comp_of_isLinked (l := interval ⊗ interval) (m := interval ⊗ interval ⊗ interval)
      (n := interval ⊗ interval) (isPlanar_id_interval.tensor G.isPlanar_comulA)
      (G.isPlanar_mulA.tensor isPlanar_id_interval)
      (fun x y => .trans _ _ _ (linkedFrobenius' x) (.symm _ _ (linkedFrobenius' y))) ⟨Sum.inl ()⟩
      (windows_planarPair _ _) (windows_planarPair _ _) 6 (by decide)
      (eq_totalChar_add stripSucc comulSucc mulSucc stripSucc (by decide))
  rw [← tensorHom_id, ← id_tensorHom]
  exact (hl.eq hr).trans (congrArg (f ≫ ·) (Category.id_comp _).symm)

/-- The pairing of intervals is symmetric. -/
theorem braiding_mul_counitA :
    (β_ interval interval).hom ≫ G.mulA ≫ G.counitA = G.mulA ≫ G.counitA := by
  have h : IsPlanar (G.mulA ≫ G.counitA) pairingSucc :=
    G.isPlanar_mulA.comp G.isPlanar_counitA nonempty_interval 6 (by decide) (by decide)
  exact IsPlanar.eq (h.braiding_comp nonempty_interval_tensor 6 (by decide) (by decide)) h

end PlanarGenerators

end OpenClosedWord
