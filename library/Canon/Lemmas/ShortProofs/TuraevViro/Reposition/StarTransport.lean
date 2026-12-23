/-
Stars of paths carried between two discs with holes on the axis.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.StarSpine

/-!
# Stars of paths along a map keeping the lower half

A homeomorphism between two spaces with planar models carries the circles to the circles and the
inner points of the closed lower half into it.  Then it carries lowered arcs to lowered arcs, so
the image of a star of paths in the first space and a star with the same ends and labels in the
second differ by an isotopy fixed on the circles.

## Main results

* `IsLowerArc.map`: lowered arcs are carried to lowered arcs.
* `IsHoledDisc.exists_isotopy_transported_spine`: the isotopy.
-/

open Set Function AbstractSimplicialComplex
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
  {cen rad cen' rad' : Fin k → ℝ} {κ : X → ℂ} {κ' : Y → ℂ}

/-- **Lowered arcs are carried to lowered arcs.** -/
theorem IsLowerArc.map {o x : X} {α : ℝ → X} (hα : IsLowerArc κ cen rad o x α) (e : X ≃ₜ Y)
    (hrim : e '' rimPoints κ cen rad = rimPoints κ' cen' rad')
    (hlow : ∀ z, z ∉ rimPoints κ cen rad → (κ z).im ≤ 0 → (κ' (e z)).im ≤ 0) :
    IsLowerArc κ' cen' rad' (e o) (e x) (e ∘ α) where
  continuousOn := e.continuous.comp_continuousOn hα.continuousOn
  injOn := e.injective.comp_injOn hα.injOn
  left := congrArg e hα.left
  right := congrArg e hα.right
  inner t ht := by
    refine ⟨fun hmem => ?_, hlow _ (hα.inner t ht).1 (hα.inner t ht).2⟩
    rw [← hrim] at hmem
    obtain ⟨z, hz, hze⟩ := hmem
    exact (hα.inner t ht).1 (e.injective hze ▸ hz)

variable [CompactSpace Y] {V : Type*} [DecidableEq V] {n n₂ N : ℕ} {m : Fin N → ℕ}
  {L : AbstractSimplicialComplex (Fin n)} {L₂ : AbstractSimplicialComplex (Fin n₂)} {o : X}
  {x : Fin N → X} {a : Fin N → ℝ}

/-- **A transported star and a star with the same labels.**  An isotopy of the second space fixed
on the circles carries the image of the first star onto the second, edge by edge. -/
theorem IsHoledDisc.exists_isotopy_transported_spine (h' : IsHoledDisc κ' cen' rad') (e : X ≃ₜ Y)
    (hrim : e '' rimPoints κ cen rad = rimPoints κ' cen' rad')
    (hlow : ∀ z, z ∉ rimPoints κ cen rad → (κ z).im ≤ 0 → (κ' (e z)).im ≤ 0)
    (hL : L.stdRealization ≃ₜ X)
    (hL₂ : L₂.stdRealization ≃ₜ Y) {ρ : Fin n → V} {ρ₂ : Fin n₂ → V} (hρ : Injective ρ)
    (hρ₂ : Injective ρ₂) (ho : κ' (e o) = 1) (ha : ∀ i, κ' (e (x i)) = a i)
    (hax : ∀ i, x i ∈ rimPoints κ cen rad) (hxo : ∀ i, x i ≠ o) (hxi : Injective x)
    {v : ∀ i, Fin (m i + 1) → Fin n} {v₂ : ∀ i, Fin (m i + 1) → Fin n₂} {α : Fin N → ℝ → X}
    {β : Fin N → ℝ → Y} (hαv : ∀ i, IsPathCurve hL (v i) (α i))
    (hβv : ∀ i, IsPathCurve hL₂ (v₂ i) (β i)) (hlab : ∀ i l, ρ (v i l) = ρ₂ (v₂ i l))
    {P : I → X → X} {Q : I → Y → Y} (hP : IsIsotopyFixing (rimPoints κ cen rad) P)
    (hQ : IsIsotopyFixing (rimPoints κ' cen' rad') Q)
    (hα : ∀ i, IsLowerArc κ cen rad o (x i) (P 1 ∘ α i))
    (hβ : ∀ i, IsLowerArc κ' cen' rad' (e o) (e (x i)) (Q 1 ∘ β i))
    (hα' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    (hβ' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t)
    {E : Set (Finset V)}
    (hE : ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' → ({ρ i, ρ j} : Finset V) ∈ E →
      (∃ l, ∃ s : Fin (m l), ρ i = ρ (v l s.castSucc) ∧ ρ j = ρ (v l s.succ) ∨
        ρ i = ρ (v l s.succ) ∧ ρ j = ρ (v l s.castSucc)) ∨
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![i, j] z : Fin n → ℝ) ∈ L.stdRealization)
        (hz' : (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) ∈ L₂.stdRealization),
        e (hL ⟨_, hz⟩) = hL₂ ⟨_, hz'⟩ ∧ hL₂ ⟨_, hz'⟩ ∈ rimPoints κ' cen' rad') :
    ∃ G, IsIsotopyFixing (rimPoints κ' cen' rad') G ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, G 1 (e (α i s)) = β i s) ∧
      ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' → ({ρ i, ρ j} : Finset V) ∈ E →
        ∀ (z : stdSimplex ℝ (Fin 2))
          (hz : (stdSimplex.map ![i, j] z : Fin n → ℝ) ∈ L.stdRealization)
          (hz' : (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) ∈ L₂.stdRealization),
          G 1 (e (hL ⟨_, hz⟩)) = hL₂ ⟨_, hz'⟩ := by
  have hP' : IsIsotopyFixing (rimPoints κ' cen' rad') fun t y => e (P t (e.symm y)) := by
    rw [← hrim]
    exact hP.conj e
  refine h'.exists_isotopy_spine (hL.trans e) hL₂ hρ hρ₂ ho ha
    (fun i => hrim ▸ mem_image_of_mem e (hax i)) (fun i => e.injective.ne (hxo i))
    (e.injective.comp hxi) (v := v) (v₂ := v₂) (α := fun i => e ∘ α i) (β := β)
    (fun i t ht => ?_) hβv hlab hP' hQ (fun i => ?_) hβ
    (fun i j hij s hs t ht e' => hα' i j hij s hs t ht (e.injective e')) hβ'
    fun i j i' j' hi hj he => (hE i j i' j' hi hj he).imp_right fun hfix z hz hz' => ?_
  · obtain ⟨hy, hyt⟩ := hαv i t ht
    exact ⟨hy, congrArg e hyt⟩
  · have hm := (hα i).map e hrim hlow
    convert hm using 1
    funext t
    simp
  · obtain ⟨h1, h2⟩ := hfix z hz hz'
    exact ⟨h1, (show (hL.trans e) ⟨_, hz⟩ = hL₂ ⟨_, hz'⟩ from h1) ▸ h2⟩

end ShortProofs.TuraevViroExtended
