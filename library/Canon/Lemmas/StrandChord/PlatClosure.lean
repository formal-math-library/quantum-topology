/-
The closing map of a plat: the strands of a braid on `2 * n` strands, joined by caps and cups,
are closed to circles.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.ClosuresRational
import Canon.Lemmas.StrandChord.PlatRules

/-!
# The closing map of a plat

Let `2 * n` strands be labelled by their top places, the strand from the bottom place `b` having
the label `τ b`, and let caps join the tops of the strands `even j`, `odd j` and cups the
bottoms of the strands `τ (even j)`, `τ (odd j)`.  When `τ` keeps the parity of the places and
`f` lists one base pair on each closed curve (`Plat.IsBase τ f`), the closing map
`Plat.kappa R τ f` sends a chord diagram on the strands to the chord diagram on the closed
curves, in the space of unframed chord diagrams on `k` circles: the strands with even labels run
upwards along the closed curves and are turned upside down, and the closed curve number `i`
runs through the strands of the list `Plat.order τ f i`.  `Plat.kappaC` is the same map on
formal sums, term by term, and `Plat.comb` is its value at the image of a braid word under the
braid group representation of an associator.

## Main statements

* `Plat.kappa_cap`, `Plat.kappa_cup`: an upper (lower) factor that is cabled along the two
  strands of a cap (cup) may lose these two strands.
* `Plat.kappa_chord_top`, `Plat.kappa_chord_bot`: the closing map kills the products with the
  chord of a cap as upper factor, or the chord of a cup as lower factor.
* `Plat.hasCap_kappa`, `Plat.hasCup_kappa`: the closing map has a cap on the strands `odd j`,
  `even j` and a cup on the strands `τ (odd j)`, `τ (even j)`; `Plat.hasCap_kappaC`,
  `Plat.hasCup_kappaC` say the same of the closing map of formal sums.
-/

noncomputable section

namespace StrandChord

open ChordDiagram

namespace Plat

variable (R : Type*) [CommRing R] {n k : ℕ}

open Classical in
/-- The closing map of a plat, from the chord diagrams on its `2 * n` strands to the unframed
chord diagrams on `k` circles.  The strands are labelled by their top places, `τ` sending the
bottom place of a strand to its top place; caps join the tops of the strands `even j`, `odd j`
and cups the bottoms of the strands `τ (even j)`, `τ (odd j)`; `f` lists one base pair on each
closed curve.  The strands with even labels, which run upwards, are turned upside down, and the
strands of the closed curve number `i` are joined in the order `Plat.order τ f i`.  When `f` is
not a family of base pairs of `τ` (`Plat.IsBase`) the map is zero. -/
def kappa (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n) :
    ChordAlgebra R (Fin (2 * n)) →ₗ[R] ReducedSpace R k :=
  if hf : IsBase τ f then
    Space.toReduced R k ∘ₗ ChordAlgebra.closures R hf.comp (order τ f) ∘ₗ
      ChordAlgebra.glue R (fun a : Fin (2 * n) => (a, 0)) isUp
  else 0

variable {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n}

/-- The closing map for a family of base pairs, as a composite. -/
theorem kappa_eq (hf : IsBase τ f) :
    kappa R τ f = Space.toReduced R k ∘ₗ ChordAlgebra.closures R hf.comp (order τ f) ∘ₗ
      ChordAlgebra.glue R (fun a : Fin (2 * n) => (a, 0)) isUp :=
  dif_pos hf

/-- The closing map for a family of base pairs. -/
theorem kappa_of_isBase (hf : IsBase τ f) (x : ChordAlgebra R (Fin (2 * n))) :
    kappa R τ f x = Space.toReduced R k (ChordAlgebra.closures R hf.comp (order τ f)
      (ChordAlgebra.glue R (fun a : Fin (2 * n) => (a, 0)) isUp x)) := by
  rw [kappa_eq R hf]
  rfl

/-- The closing map is zero when `f` is not a family of base pairs. -/
theorem kappa_of_not_isBase (hf : ¬ IsBase τ f) : kappa R τ f = 0 :=
  dif_neg hf

variable (τ f)

/-- The closing map keeps the degree. -/
theorem kappa_mem_degree {d : ℕ} {x : ChordAlgebra R (Fin (2 * n))}
    (hx : x ∈ ChordAlgebra.degreePart R (Fin (2 * n)) d) :
    kappa R τ f x ∈ ReducedSpace.degree R k d := by
  by_cases hf : IsBase τ f
  · rw [kappa_of_isBase R hf]
    exact ChordAlgebra.toReduced_closures_glue_mem_degree R _ _ _ _ hx
  · rw [kappa_of_not_isBase R hf]
    exact Submodule.zero_mem _

/-- The closing map of a plat on formal sums of chord diagrams, with values in the completed
space of unframed chord diagrams on `k` circles: `Plat.kappa` term by term. -/
def kappaC (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n) :
    CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] ChordDiagram.Completed R k where
  toFun X d := ⟨kappa R τ f
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (2 * n))) d X),
    kappa_mem_degree R τ f (GradedCompletion.component_mem d X)⟩
  map_add' X Y := by
    funext d
    exact Subtype.ext (by simp only [map_add]; rfl)
  map_smul' c X := by
    funext d
    exact Subtype.ext (by simp only [map_smul]; rfl)

/-- The terms of the closing map of a formal sum are the closing maps of its terms. -/
theorem kappaC_apply (X : CompletedChordAlgebra R (Fin (2 * n))) (d : ℕ) :
    (kappaC R τ f X d : ReducedSpace R k) =
      kappa R τ f (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (2 * n))) d X) :=
  rfl

variable {τ f} in
/-- The closing map of formal sums is zero when `f` is not a family of base pairs. -/
theorem kappaC_of_not_isBase (hf : ¬ IsBase τ f) : kappaC R τ f = 0 := by
  refine LinearMap.ext fun X => ?_
  funext d
  exact Subtype.ext (by rw [kappaC_apply, kappa_of_not_isBase R hf]; rfl)

variable {R} in
/-- The plat closure of a braid word `W` on `2 * n` strands for an associator `Φ`: the value of
the closing map of the plat at the image of the braid of `W` under the braid group
representation of `Φ`. -/
def comb [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ)
    (W : List (Fin (2 * n - 1) × Bool)) (f : Fin k → Fin n) : ChordDiagram.Completed R k :=
  kappaC R (Braid.BraidGroup.toPerm (2 * n) (Braid.BraidGroup.mk (2 * n) (FreeGroup.mk W))) f
    (braidRep hΦ (2 * n) (Braid.BraidGroup.mk (2 * n) (FreeGroup.mk W))).left.val

/-- **The rule for caps.**  Under the closing map of a plat, an upper factor that is cabled
along the two strands of a cap may be replaced by the same factor with these two strands
deleted. -/
theorem kappa_cap (k₀ : Fin n) {ι₀ : Type*} [DecidableEq ι₀] {g : Fin (2 * n) → Option ι₀}
    (hg : g (even k₀) = g (odd k₀)) (C : ChordAlgebra R ι₀) (X : ChordAlgebra R (Fin (2 * n))) :
    kappa R τ f (ChordAlgebra.pull R g C * X) =
      kappa R τ f (ChordAlgebra.pull R
        (fun a => if a = even k₀ ∨ a = odd k₀ then none else g a) C * X) := by
  by_cases hf : IsBase τ f
  · obtain ⟨l, hl⟩ := hf.isRotated_order_cap k₀
    rw [kappa_of_isBase R hf, kappa_of_isBase R hf,
      ChordAlgebra.closures_glue_pull_mul_of_cap R hf.mem_order_iff hf.nodup_order isUp
        (isUp_even k₀) (isUp_odd k₀) hl hg C X]
  · rw [kappa_of_not_isBase R hf]
    rfl

/-- **The rule for cups.**  Under the closing map of a plat, a lower factor that is cabled along
the two strands of a cup may be replaced by the same factor with these two strands deleted. -/
theorem kappa_cup (k₀ : Fin n) {ι₀ : Type*} [DecidableEq ι₀] {g : Fin (2 * n) → Option ι₀}
    (hg : g (τ (even k₀)) = g (τ (odd k₀))) (X : ChordAlgebra R (Fin (2 * n)))
    (C : ChordAlgebra R ι₀) :
    kappa R τ f (X * ChordAlgebra.pull R g C) =
      kappa R τ f (X * ChordAlgebra.pull R
        (fun a => if a = τ (even k₀) ∨ a = τ (odd k₀) then none else g a) C) := by
  by_cases hf : IsBase τ f
  · obtain ⟨l, hl⟩ := hf.isRotated_order_cup k₀
    have e : (fun a => if a = τ (odd k₀) ∨ a = τ (even k₀) then none else g a) =
        fun a => if a = τ (even k₀) ∨ a = τ (odd k₀) then none else g a :=
      funext fun a => if_congr or_comm rfl rfl
    have hu : isUp (τ (odd k₀)) = false := by rw [isUp_apply hf.parity, isUp_odd]
    have hy : isUp (τ (even k₀)) = true := by rw [isUp_apply hf.parity, isUp_even]
    rw [kappa_of_isBase R hf, kappa_of_isBase R hf,
      ChordAlgebra.closures_glue_mul_pull_of_cup R hf.mem_order_iff hf.nodup_order isUp hu hy hl
        hg.symm X C, e]
  · rw [kappa_of_not_isBase R hf]
    rfl

/-- The closing map of a plat kills the products whose upper factor is the chord of a cap: it
becomes an isolated chord of the closed curve. -/
theorem kappa_chord_top (k₀ : Fin n) (X : ChordAlgebra R (Fin (2 * n))) :
    kappa R τ f (ChordAlgebra.of R (Fin (2 * n)) (Diagram.chord (even k₀) (odd k₀)) * X) = 0 := by
  by_cases hf : IsBase τ f
  · rw [kappa_of_isBase R hf]
    exact hf.toReduced_closures_chord_mul R isUp isUp_even isUp_odd k₀ X
  · rw [kappa_of_not_isBase R hf]
    rfl

/-- The closing map of a plat kills the products whose lower factor is the chord of a cup: it
becomes an isolated chord of the closed curve. -/
theorem kappa_chord_bot (k₀ : Fin n) (X : ChordAlgebra R (Fin (2 * n))) :
    kappa R τ f
      (X * ChordAlgebra.of R (Fin (2 * n)) (Diagram.chord (τ (even k₀)) (τ (odd k₀)))) = 0 := by
  by_cases hf : IsBase τ f
  · rw [kappa_of_isBase R hf]
    exact hf.toReduced_closures_mul_chord R isUp isUp_even isUp_odd k₀ X
  · rw [kappa_of_not_isBase R hf]
    rfl

/-- The closing map of a plat has a cap on the strands `odd k₀` and `even k₀`: the strand that
is not turned comes first. -/
theorem hasCap_kappa (k₀ : Fin n) :
    ChordAlgebra.HasCap R (kappa R τ f) (odd k₀) (even k₀) := by
  by_cases hf : IsBase τ f
  · rw [kappa_eq R hf]
    exact hf.hasCap_comp_closures R isUp isUp_even isUp_odd (Space.toReduced R k) k₀
  · rw [kappa_of_not_isBase R hf]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- The closing map of a plat has a cup on the strands `τ (odd k₀)` and `τ (even k₀)`: the
strand that is not turned comes first. -/
theorem hasCup_kappa (k₀ : Fin n) :
    ChordAlgebra.HasCup R (kappa R τ f) (τ (odd k₀)) (τ (even k₀)) := by
  by_cases hf : IsBase τ f
  · rw [kappa_eq R hf]
    exact hf.hasCup_comp_closures R isUp isUp_even isUp_odd (Space.toReduced R k) k₀
  · rw [kappa_of_not_isBase R hf]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- The closing map of formal sums has a cap on the strands `odd k₀` and `even k₀`. -/
theorem hasCap_kappaC (k₀ : Fin n) :
    CompletedChordAlgebra.HasCap R (kappaC R τ f) (odd k₀) (even k₀) where
  pull_mul g hg C X := by
    funext d
    exact Subtype.ext ((CompletedChordAlgebra.hasCap_comp_component
      (hasCap_kappa R τ f k₀) d).pull_mul g hg C X)
  pairOn_mul G X := by
    funext d
    exact Subtype.ext ((CompletedChordAlgebra.hasCap_comp_component
      (hasCap_kappa R τ f k₀) d).pairOn_mul G X)

/-- The closing map of formal sums has a cup on the strands `τ (odd k₀)` and `τ (even k₀)`. -/
theorem hasCup_kappaC (k₀ : Fin n) :
    CompletedChordAlgebra.HasCup R (kappaC R τ f) (τ (odd k₀)) (τ (even k₀)) where
  mul_pull g hg X C := by
    funext d
    exact Subtype.ext ((CompletedChordAlgebra.hasCup_comp_component
      (hasCup_kappa R τ f k₀) d).mul_pull g hg X C)
  mul_pairOn X G := by
    funext d
    exact Subtype.ext ((CompletedChordAlgebra.hasCup_comp_component
      (hasCup_kappa R τ f k₀) d).mul_pairOn X G)

end Plat

end StrandChord
