import Canon.Lemmas.StableHomotopy.LevelwiseEquivalence

/-!
# Weak equivalences checked after many suspensions

Let every space `Y_k` of a spectrum be the union of growing parts such that a compact family of
points lies in one of them and the suspension preserves the parts. A map of spectra `X → Y` is a
weak equivalence when the cubes in the `k`-th part of `Y_k` can be deformed into `X_k`, and a cube
in `X_k` is trivial as soon as its image can be contracted in this part.

## Main statements

* `SequentialSpectrum.weakEquivalences_of_exhaustion`
-/

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{0}} {f : X ⟶ Y}

/-- A contraction of the image of a cube. -/
structure ImageContraction (f : X ⟶ Y) {k m : ℕ} (β : GenLoop (Fin m) (X.space k) (X.base k)) where
  /-- The family of cubes. -/
  toMap : C(I × (Fin m → I), Y.space k)
  zero_left : ∀ y, toMap (0, y) = Hom.app f k (β y)
  one_left : ∀ y, toMap (1, y) = Y.base k
  boundary : ∀ t, ∀ y ∈ Cube.boundary (Fin m), toMap (t, y) = Y.base k

namespace ImageContraction

variable {k m : ℕ} {β : GenLoop (Fin m) (X.space k) (X.base k)}

/-- The contraction given by a homotopy to the constant cube. -/
theorem nonempty (h : GenLoop.Homotopic (f.mapLoop k β) GenLoop.const) :
    Nonempty (ImageContraction f β) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨H.toContinuousMap, fun y => H.apply_zero y, fun y => H.apply_one y,
    fun t y hy => (H.eq_fst t hy).trans ((f.mapLoop k β).2 y hy)⟩⟩

/-- The suspension of a contraction. -/
def suspend (H : ImageContraction f β) : ImageContraction f (X.suspendLoop k m β) where
  toMap := (Y.structMap k).comp ⟨fun p => (p.2 0, H.toMap (p.1, fun i => p.2 i.succ)), by fun_prop⟩
  zero_left y := (congrArg (fun z => Y.structMap k (y 0, z)) (H.zero_left _)).trans
    (f.app_structMap k _ _).symm
  one_left y := (congrArg (fun z => Y.structMap k (y 0, z)) (H.one_left _)).trans
    (Y.structMap_base k _)
  boundary := fun t y ⟨i, hi⟩ => by
    change Y.structMap k (y 0, H.toMap (t, fun i => y i.succ)) = Y.base (k + 1)
    induction i using Fin.cases with
    | zero =>
      rcases hi with h | h <;> rw [h]
      exacts [Y.structMap_zero k _, Y.structMap_one k _]
    | succ j =>
      rw [H.boundary t (fun i => y i.succ) ⟨j, hi⟩]
      exact Y.structMap_base k _

end ImageContraction

/-- A map of spectra is a weak equivalence when the target is exhausted by parts `R N k` of the
spaces `Y_k` in which cubes can be deformed into the source and contractions of cubes of the source
can be deformed so too, as soon as `N ≤ k`. -/
theorem weakEquivalences_of_exhaustion (R : ∀ _ k : ℕ, Set (Y.space k))
    (hmono : ∀ {N N' : ℕ} (k : ℕ), N ≤ N' → R N k ⊆ R N' k)
    (hsusp : ∀ {N k : ℕ} (t : I), ∀ y ∈ R N k, Y.structMap k (t, y) ∈ R N (k + 1))
    (hcompact : ∀ {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] (k : ℕ)
      (γ : C(Q, Y.space k)), ∃ N, ∀ q, γ q ∈ R N k)
    (himg : ∀ {k m : ℕ} (γ : GenLoop (Fin m) (Y.space k) (Y.base k)), (∀ q, γ q ∈ R k k) →
      ∃ β, GenLoop.Homotopic (f.mapLoop k β) γ)
    (hker : ∀ {k m : ℕ} (β : GenLoop (Fin m) (X.space k) (X.base k)) (H : ImageContraction f β),
      (∀ p, H.toMap p ∈ R k k) → GenLoop.Homotopic β GenLoop.const) :
    weakEquivalences f := by
  intro n
  refine ⟨(injective_iff_map_eq_one (f.homotopyGroupMap n)).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n z
    rw [f.homotopyGroupMap_of] at hz
    obtain ⟨l, hl, e⟩ := (Y.homotopyGroupOf_eq_one_iff n j _).1 hz
    rw [← f.mapHomotopyGroup_bonding] at e
    rw [← X.homotopyGroupOf_bonding n hl x]
    generalize X.bonding n.toNat ((-n).toNat + 2) j l hl x = x at e ⊢
    obtain ⟨β, hβ⟩ : ∃ β, (Quotient.mk _ β : X.Stage n.toNat ((-n).toNat + 2) l) = x :=
      Quotient.exists_rep x
    obtain ⟨H⟩ := ImageContraction.nonempty (f := f) (β := β)
      (Quotient.exact ((congrArg (f.mapHomotopyGroup _ _) hβ).trans e))
    obtain ⟨N, hN⟩ := hcompact _ H.toMap
    have key : ∀ l' (h : l ≤ l'), ∃ (β' : GenLoop (Fin (n.toNat + 2 + l'))
        (X.space ((-n).toNat + 2 + l')) (X.base _)) (H' : ImageContraction f β'),
        (Quotient.mk _ β' : X.Stage n.toNat ((-n).toNat + 2) l') = X.bonding _ _ l l' h x ∧
          ∀ p, H'.toMap p ∈ R N ((-n).toNat + 2 + l') := by
      intro l' h
      induction l', h using Nat.le_induction with
      | base => exact ⟨β, H, hβ.trans (X.bonding_self _ _ _ _).symm, hN⟩
      | succ l' h ih =>
        obtain ⟨β', H', e, hH⟩ := ih
        exact ⟨_, H'.suspend, (congrArg (X.suspensionHom _ _) e).trans
          (X.bonding_succ _ _ h x).symm, fun p => hsusp _ _ (hH _)⟩
    obtain ⟨β', H', e', hH⟩ := key (max l N) (le_max_left _ _)
    have h := hker β' H' fun p => hmono _ ((le_max_right l N).trans (Nat.le_add_left _ _)) (hH p)
    rw [← X.homotopyGroupOf_bonding n (le_max_left l N), ← e']
    exact (congrArg (X.homotopyGroupOf n (max l N)) (Quotient.sound h)).trans (map_one _)
  · obtain ⟨j, y, rfl⟩ := Y.homotopyGroupOf_surjective n w
    obtain ⟨γ, hγ⟩ : ∃ γ, (Quotient.mk _ γ : Y.Stage n.toNat ((-n).toNat + 2) j) = y :=
      Quotient.exists_rep y
    obtain ⟨N, hN⟩ := hcompact _ γ.1
    have key : ∀ l (h : j ≤ l), ∃ γ' : GenLoop (Fin (n.toNat + 2 + l))
        (Y.space ((-n).toNat + 2 + l)) (Y.base _),
        (Quotient.mk _ γ' : Y.Stage n.toNat ((-n).toNat + 2) l) = Y.bonding _ _ j l h y ∧
          ∀ q, γ' q ∈ R N ((-n).toNat + 2 + l) := by
      intro l h
      induction l, h using Nat.le_induction with
      | base => exact ⟨γ, hγ.trans (Y.bonding_self _ _ _ _).symm, hN⟩
      | succ l h ih =>
        obtain ⟨γ', e, hγ⟩ := ih
        exact ⟨Y.suspendLoop _ _ γ', (congrArg (Y.suspensionHom _ _) e).trans
          (Y.bonding_succ _ _ h y).symm, fun q => hsusp _ _ (hγ _)⟩
    obtain ⟨γ', e', hγ⟩ := key (max j N) (le_max_left _ _)
    obtain ⟨β, hβ⟩ := himg γ' fun q =>
      hmono _ ((le_max_right j N).trans (Nat.le_add_left _ _)) (hγ q)
    refine ⟨X.homotopyGroupOf n (max j N) (Quotient.mk _ β), (f.homotopyGroupMap_of n _ _).trans ?_⟩
    rw [← Y.homotopyGroupOf_bonding n (le_max_left j N), ← e']
    exact congrArg (Y.homotopyGroupOf n (max j N)) (Quotient.sound hβ)

end SequentialSpectrum
