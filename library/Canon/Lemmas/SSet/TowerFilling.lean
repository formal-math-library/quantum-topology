import Canon.Lemmas.SSet.BoundaryLifting
import Canon.Lemmas.SSet.ClassesLifting

/-!
# Lifting boundaries to the limit of a tower

Let `B` be the limit of a tower and `r : E ⟶ B` a Kan fibration.  If for each `n` the map from `E`
to the stage `n` lifts the boundaries of the simplices of dimension at most `n`, then `r` lifts all
boundaries: the lifts at the stages are homotopic, each over the stage before, so together these
homotopies move the first lift to one over `B`.

## Main results

* `SSet.hasLiftingProperty_boundary_of_tower`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace SSet

variable {E B : SSet.{u}}

/-- **Lifting boundaries to the limit of a tower.** -/
theorem hasLiftingProperty_boundary_of_tower {F : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone F} (hc : IsLimit c)
    (r : E ⟶ c.pt) [Fibration r]
    (h : ∀ n, ∀ i ≤ n, HasLiftingProperty (∂Δ[i] : (Δ[i] : SSet.{u}).Subcomplex).ι
      (r ≫ c.π.app (op n))) (m : ℕ) :
    HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι r := by
  refine ⟨fun {u v} sq => ?_⟩
  let D : (Δ[m] : SSet.{u}).Subcomplex := ∂Δ[m]
  let π : ∀ n, c.pt ⟶ F.obj (op n) := fun n => c.π.app (op n)
  have hπ : ∀ n, π (n + 1) ≫ F.map (homOfLE n.le_succ).op = π n := fun n => c.w _
  -- lifts at the stages from `m + 1` on
  have lifts : ∀ n, ∃ w : Δ[m] ⟶ E, D.ι ≫ w = u ∧ w ≫ r ≫ π (m + 1 + n) = v ≫ π (m + 1 + n) := by
    intro n
    have := h (m + 1 + n) m (by omega)
    have sq' : CommSq u D.ι (r ≫ π (m + 1 + n)) (v ≫ π (m + 1 + n)) :=
      ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  obtain ⟨w₀, hw₀, hw₀v⟩ := lifts 0
  -- homotopies from the first lift to the others, each over the previous one
  let T : ℕ → Type u := fun n => {H : Δ[m] ⊗ Δ[1] ⟶ E // ι₀ ≫ H = w₀ ∧
    (ι₁ ≫ H) ≫ r ≫ π (m + 1 + n) = v ≫ π (m + 1 + n) ∧ D.ι ▷ Δ[1] ≫ H = fst _ _ ≫ u}
  have step : ∀ (n : ℕ) (H : T n), ∃ H' : T (n + 1),
      H'.1 ≫ r ≫ π (m + 1 + n) = H.1 ≫ r ≫ π (m + 1 + n) := by
    rintro n ⟨H, hH₀, hH₁, hHu⟩
    obtain ⟨w, hw, hwv⟩ := lifts (n + 1)
    have hw' : D.ι ≫ w₀ = D.ι ≫ w := hw₀.trans hw.symm
    have hwv' : w ≫ r ≫ π (m + 1 + n) = v ≫ π (m + 1 + n) := by
      have e := congrArg (· ≫ F.map (homOfLE (m + 1 + n).le_succ).op) hwv
      simp only [Category.assoc] at e
      rw [← hπ (m + 1 + n)]
      exact e
    have hdim : (Δ[m] ⊗ Δ[1] : SSet.{u}).HasDimensionLE (m + 1) := inferInstance
    obtain ⟨H', hH', hH'v⟩ := exists_lift_of_nonDegenerate (r ≫ π (m + 1 + n))
      (D.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) (relEnds D w₀ w hw')
      (H ≫ r ≫ π (m + 1 + n))
      (by
        rw [relEnds_comp]
        refine (ι_comp_eq_relEnds _ (by rw [← Category.assoc, hH₀]) ?_ ?_).symm
        · rw [← Category.assoc, hH₁, hwv']
        · rw [← Category.assoc, hHu, ← hw₀]
          simp only [Category.assoc]
          rfl)
      fun d b hb _ a ha => by
        have := h (m + 1 + n) d ((dim_le_of_nonDegenerate _ ⟨b, hb⟩ (m + 1)).trans (by omega))
        have sq' : CommSq a (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι (r ≫ π (m + 1 + n))
          (yonedaEquiv.symm b ≫ H ≫ r ≫ π (m + 1 + n)) := ⟨ha⟩
        exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
    obtain ⟨hH'₀, hH'₁, hH'u⟩ := ends_of_relEnds hw' hH'
    exact ⟨⟨H', hH'₀, by rw [hH'₁, hwv], by rw [hH'u, hw₀]⟩, hH'v⟩
  choose next hnext using step
  let H : ∀ n, T n := Nat.rec
    ⟨fst _ _ ≫ w₀, ι₀_fst_assoc _ _, by rw [ι₁_fst_assoc, hw₀v], by
      rw [whiskerRight_fst_assoc, hw₀]⟩ next
  have hH : ∀ n, (H (n + 1)).1 ≫ r ≫ π (m + 1 + n) = (H n).1 ≫ r ≫ π (m + 1 + n) :=
    fun n => hnext n (H n)
  have hlow : ∀ {i j : ℕ} (hij : i ≤ j) {X : SSet.{u}} {f g : X ⟶ c.pt}, f ≫ π j = g ≫ π j →
      f ≫ π i = g ≫ π i := fun {i j} hij {X f g} hfg => by
    have e : π j ≫ F.map (homOfLE hij).op = π i := c.w _
    rw [← e, reassoc_of% hfg]
  -- together they are a homotopy to `v`, which lifts
  let s : Cone F := ⟨Δ[m] ⊗ Δ[1], NatTrans.ofOpSequence (fun n => (H n).1 ≫ r ≫ π n) fun n => by
    refine (Category.id_comp _).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg _ (Category.assoc _ _ _)).trans ?_)
    refine (congrArg (fun φ => (H (n + 1)).1 ≫ r ≫ φ) (hπ n)).trans ?_
    simpa only [Category.assoc] using hlow (i := n) (j := m + 1 + n) (by omega)
      (f := (H (n + 1)).1 ≫ r) (g := (H n).1 ≫ r) (by simpa only [Category.assoc] using hH n)⟩
  have hs : ∀ n, hc.lift s ≫ π n = (H n).1 ≫ r ≫ π n := fun n => hc.fac s (op n)
  have h₀ : ι₀ ≫ hc.lift s = w₀ ≫ r := hc.hom_ext fun ⟨n⟩ => by
    rw [Category.assoc, Category.assoc]
    exact (congrArg (ι₀ ≫ ·) (hs n)).trans (congrArg (· ≫ r ≫ π n) (H n).2.1)
  have h₁ : ι₁ ≫ hc.lift s = v := hc.hom_ext fun ⟨n⟩ => by
    rw [Category.assoc]
    refine (congrArg (ι₁ ≫ ·) (hs n)).trans ?_
    simpa only [Category.assoc] using hlow (i := n) (j := m + 1 + n) (by omega)
      (f := (ι₁ ≫ (H n).1) ≫ r) (g := v) (by simpa only [Category.assoc] using (H n).2.2.1)
  have hu : (fst _ _ ≫ u) ≫ r = D.ι ▷ Δ[1] ≫ hc.lift s := hc.hom_ext fun ⟨n⟩ => by
    rw [Category.assoc, Category.assoc, Category.assoc]
    exact (congrArg (· ≫ r ≫ π n) (H n).2.2.2).symm.trans
      (congrArg (D.ι ▷ Δ[1] ≫ ·) (hs n)).symm
  obtain ⟨L, hLr, hLu, -⟩ := (HigherCat.leftFibrations_of_fibration r).exists_homotopy_lift D.ι
    (hc.lift s) (fst _ _ ≫ u) w₀ hu h₀.symm (by rw [hw₀, ι₀_fst_assoc])
  refine ⟨⟨{ l := ι₁ ≫ L, fac_left := ?_, fac_right := by rw [Category.assoc, hLr, h₁] }⟩⟩
  rw [← Category.assoc, ← ι₁_comp, Category.assoc, hLu, ι₁_fst_assoc]

end SSet
