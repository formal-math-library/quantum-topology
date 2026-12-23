import Canon.Lemmas.StableHomotopy.LoopShift

/-!
# Weak equivalences checked level by level

A map of spectra is a weak equivalence when, level by level, each class that it kills is killed by
the suspension and each suspended class of the target is in its image. A cube in a space and a
map of the cylinder on it that is constant on the collapsed part give a cube of one dimension
more, the height being the first coordinate.

## Main definitions

* `GenLoop.graphLoop`: the cube of one more dimension over a map of the cylinder.

## Main statements

* `SequentialSpectrum.weakEquivalences_of_levelwise`: the criterion on homotopy classes.
-/

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace GenLoop

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B} {m : ℕ}

/-- The part of the cylinder on a pointed space that a suspension collapses: both ends and the
segment over the base point. -/
def collar (a₀ : A) : Set (I × A) :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = a₀}

/-- The cube of one more dimension given by a cube and a map of the cylinder: the first coordinate
is the height in the cylinder. -/
def graphLoop (Φ : C(I × A, B)) (hΦ : ∀ p ∈ collar a₀, Φ p = b₀)
    (γ : GenLoop (Fin m) A a₀) : GenLoop (Fin (m + 1)) B b₀ :=
  ⟨Φ.comp ⟨fun y => (y 0, γ fun i => y i.succ), (continuous_apply 0).prodMk
      (γ.1.continuous.comp (continuous_pi fun i => continuous_apply i.succ))⟩,
    fun y ⟨i, hi⟩ => by
    refine hΦ _ ?_
    induction i using Fin.cases with
    | zero => exact hi.imp id Or.inl
    | succ j => exact Or.inr (Or.inr (γ.2 _ ⟨j, hi⟩))⟩

/-- The cube over a map of the cylinder of the constant cube is constant. -/
theorem graphLoop_const (Φ : C(I × A, B)) (hΦ : ∀ p ∈ collar a₀, Φ p = b₀) :
    graphLoop Φ hΦ (GenLoop.const : GenLoop (Fin m) A a₀) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => hΦ _ (Or.inr (Or.inr rfl))

/-- Homotopic cubes give homotopic cubes over a map of the cylinder. -/
theorem graphLoop_homotopic (Φ : C(I × A, B)) (hΦ : ∀ p ∈ collar a₀, Φ p = b₀)
    {γ γ' : GenLoop (Fin m) A a₀} (h : Homotopic γ γ') :
    Homotopic (graphLoop Φ hΦ γ) (graphLoop Φ hΦ γ') := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun ty => Φ (ty.2 0, H (ty.1, fun i => ty.2 i.succ))
    continuous_toFun := Φ.continuous.comp (((continuous_apply 0).comp continuous_snd).prodMk
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))))
    map_zero_left := fun y => congrArg (fun z => Φ (y 0, z))
      (ContinuousMap.HomotopyWith.apply_zero H _)
    map_one_left := fun y => congrArg (fun z => Φ (y 0, z))
      (ContinuousMap.HomotopyWith.apply_one H _)
    prop' := fun t y hy => ((graphLoop Φ hΦ ⟨⟨fun x => H (t, x), H.continuous.comp
      (continuous_const.prodMk continuous_id)⟩,
        fun x hx => (H.eq_fst t hx).trans (γ.2 x hx)⟩).2
        y hy).trans ((graphLoop Φ hΦ γ).2 y hy).symm }⟩

/-- Maps of the cylinder homotopic relative to the collapsed part give homotopic cubes. -/
theorem graphLoop_homotopicRel {Φ Ψ : C(I × A, B)} (hΦ : ∀ p ∈ collar a₀, Φ p = b₀)
    (hΨ : ∀ p ∈ collar a₀, Ψ p = b₀) (h : Φ.HomotopicRel Ψ (collar a₀))
    (γ : GenLoop (Fin m) A a₀) : Homotopic (graphLoop Φ hΦ γ) (graphLoop Ψ hΨ γ) := by
  obtain ⟨K⟩ := h
  exact ⟨{
    toFun := fun ty => K (ty.1, (ty.2 0, γ fun i => ty.2 i.succ))
    continuous_toFun := K.continuous.comp (continuous_fst.prodMk
      (((continuous_apply 0).comp continuous_snd).prodMk (γ.1.continuous.comp
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))))
    map_zero_left := fun y => ContinuousMap.HomotopyWith.apply_zero K _
    map_one_left := fun y => ContinuousMap.HomotopyWith.apply_one K _
    prop' := fun t y hy => K.eq_fst t (by
      obtain ⟨i, hi⟩ := hy
      induction i using Fin.cases with
      | zero => exact hi.imp id Or.inl
      | succ j => exact Or.inr (Or.inr (γ.2 _ ⟨j, hi⟩))) }⟩

end GenLoop

namespace SequentialSpectrum

open GenLoop
variable {X Y : SequentialSpectrum.{0}} {f : X ⟶ Y}

/-- The structure map takes the collapsed part of the cylinder to the base point. -/
theorem structMap_collar (X : SequentialSpectrum.{0}) (k : ℕ) :
    ∀ p ∈ collar (X.base k), X.structMap k p = X.base (k + 1) := by
  rintro ⟨t, x⟩ (rfl | rfl | rfl)
  exacts [X.structMap_zero k x, X.structMap_one k x, X.structMap_base k t]

/-- A map is a weak equivalence when each class that it kills is killed by the suspension and
each suspended class of the target is in its image. -/
theorem weakEquivalences_of_levelwise
    (hker : ∀ (k m : ℕ) [Nonempty (Fin m)] (x : HomotopyGroup (Fin m) (X.space k) (X.base k)),
      f.mapHomotopyGroup k m x = 1 → X.suspensionHom k m x = 1)
    (himg : ∀ (k m : ℕ) [Nonempty (Fin m)] (y : HomotopyGroup (Fin m) (Y.space k) (Y.base k)),
      ∃ x, f.mapHomotopyGroup (k + 1) (m + 1) x = Y.suspensionHom k m y) :
    weakEquivalences f := by
  intro n
  refine ⟨(injective_iff_map_eq_one (f.homotopyGroupMap n)).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n z
    rw [f.homotopyGroupMap_of] at hz
    obtain ⟨l, hl, e⟩ := (Y.homotopyGroupOf_eq_one_iff n j _).1 hz
    rw [← f.mapHomotopyGroup_bonding] at e
    rw [← X.homotopyGroupOf_bonding n (hl.trans (Nat.le_succ l)) x, X.bonding_succ _ _ hl]
    have h := hker ((-n).toNat + 2 + l) (n.toNat + 2 + l) _ e
    exact (congrArg (X.homotopyGroupOf n (l + 1)) h).trans (map_one _)
  · obtain ⟨j, y, rfl⟩ := Y.homotopyGroupOf_surjective n w
    obtain ⟨x, hx⟩ := himg ((-n).toNat + 2 + j) (n.toNat + 2 + j) y
    refine ⟨X.homotopyGroupOf n (j + 1) x, ?_⟩
    rw [f.homotopyGroupMap_of]
    refine (congrArg (Y.homotopyGroupOf n (j + 1)) hx).trans ?_
    rw [← Y.homotopyGroupOf_bonding n (Nat.le_succ j) y]
    exact congrArg (Y.homotopyGroupOf n (j + 1))
      ((Y.bonding_succ _ _ le_rfl y).trans (congrArg _ (Y.bonding_self _ _ _ y))).symm

end SequentialSpectrum
