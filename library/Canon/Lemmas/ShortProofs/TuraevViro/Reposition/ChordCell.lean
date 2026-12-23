/-
An arc beside a path of the spine of a cell, and a chord of a second cell moved onto it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.CellMap
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.HoledDisc
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SideRun

/-!
# A chord along a path of the spine

A space is triangulated by an immersed disc, so it is a cell glued along the rim.  An arc off the
spine beside a path of the spine, with a region between the two, is a crosscut of the cell from
one end of a run of sides over the path to the other.  When a second triangulation with the same
spine has a path of inner edges with these ends, an isotopy fixed on the spine carries that path
onto the arc.

## Main definitions

* `DiscMoves.IsPathCurve h v α`: `α` is the broken line through the vertices `v`.

## Main results

* `DiscMoves.exists_run_crosscut`: the crosscut and the run.
* `DiscMoves.exists_isotopy_chord`: the isotopy.
-/

open Set Function Metric AbstractSimplicialComplex
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U U₂ V : Type*} [Fintype U] [DecidableEq U] [Fintype U₂] [DecidableEq U₂]
  [DecidableEq V] {X : Type*} [TopologicalSpace X] {n n₂ m : ℕ}
  {L : AbstractSimplicialComplex (Fin n)} {L₂ : AbstractSimplicialComplex (Fin n₂)}

/-- The curve `α` is the broken line through the vertices `v` of the complex. -/
def IsPathCurve (h : L.stdRealization ≃ₜ X) (v : Fin (m + 1) → Fin n) (α : ℝ → X) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∃ hy : pathPoint v t ∈ L.stdRealization, α t = h ⟨_, hy⟩

variable {h : L.stdRealization ≃ₜ X} {w : List U} {D : Finset (Finset U)} {π : U → Fin n}
  {q : (U → ℝ) → ℂ} {χ : ℂ → X} {v : Fin (m + 1) → Fin n}

omit [DecidableEq V] [Fintype U₂] [DecidableEq U₂] in
/-- A broken line along sides of the rim lies in the image of the circle. -/
theorem IsPathCurve.mem_image_sphere {α : ℝ → X} (hα : IsPathCurve h v α)
    (hq : IsCoordinates q w D) (hd : Disc w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩)
    (hm : 0 < m) (hv : Injective v)
    (hedge : ∀ a : Fin m, ∃ p ∈ sides w,
      ({π p.1, π p.2} : Finset (Fin n)) = {v a.castSucc, v a.succ})
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : α t ∈ χ '' sphere 0 1 := by
  obtain ⟨hy, e⟩ := hα t ht
  obtain ⟨a, ha⟩ := mem_iUnion.1 ((pathPoint_image hm hv).subset (mem_image_of_mem _ ht))
  obtain ⟨p, hp, hpa⟩ := hedge a
  obtain ⟨y, hyf, hyv⟩ := exists_affineImage_eq π (s := {p.1, p.2})
    (by rw [Finset.image_insert, Finset.image_singleton, hpa]; exact ha)
  have hyr : y ∈ rimBody w := mem_iUnion₂.2 ⟨p, hp, hyf⟩
  obtain ⟨_, e'⟩ := hχ y (hd.rimBody_subset hyr)
  exact ⟨q y, (hq.mem_sphere y (hd.rimBody_subset hyr)).2 hyr,
    e'.trans ((congrArg h (Subtype.ext hyv)).trans e.symm)⟩

omit [DecidableEq V] [Fintype U₂] [DecidableEq U₂] in
/-- **The crosscut beside a path and its run of sides.**  The arc `γ` has the ends of the path `α`
and is off the spine, and the open connected set `R` is off the arc and the spine, with closure
adding only points of the two.  Then `γ` is the image of a crosscut of the cell whose ends are the
two ends of a run of sides over the path, one way round or the other. -/
theorem exists_run_crosscut [T2Space X] (hd : Disc w D) (hπ : IsImmersed π w D)
    (hcell : IsCell χ) (hq : IsCoordinates q w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) (hm : 0 < m)
    (hv : Injective v)
    (hedge : ∀ a : Fin m, ∃ p ∈ sides w,
      ({π p.1, π p.2} : Finset (Fin n)) = {v a.castSucc, v a.succ})
    {α : ℝ → X} (hα : IsPathCurve h v α) {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1)) (h0 : γ 0 = α 0) (h1 : γ 1 = α 1)
    (hoff : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ χ '' sphere 0 1) {R : Set X} (hR : IsOpen R)
    (hRc : IsConnected R) (hRspine : Disjoint R (χ '' sphere 0 1))
    (hRγ : Disjoint R (γ '' Icc 0 1)) (hcl : closure R ⊆ R ∪ γ '' Icc 0 1 ∪ α '' Icc 0 1) :
    ∃ (c : ℝ → ℂ) (i j : U) (u u' : List U), IsCrosscut c ∧
      (∀ t ∈ Icc (0 : ℝ) 1, χ (c t) = γ t) ∧ w ~r i :: u ++ j :: u' ∧
      (((i :: u ++ [j]).map π = List.ofFn v ∧ c 0 = q (Pi.single i 1) ∧
          c 1 = q (Pi.single j 1)) ∨
        ((i :: u ++ [j]).map π = (List.ofFn v).reverse ∧ c 0 = q (Pi.single j 1) ∧
          c 1 = q (Pi.single i 1))) := by
  have hP : α '' Icc 0 1 ⊆ χ '' sphere 0 1 := image_subset_iff.2 fun t ht =>
    hα.mem_image_sphere hq hd hχ hm hv hedge ht
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨c, hc, hcγ⟩ := hcell.exists_lift hγ hγi (h0 ▸ hP (mem_image_of_mem α hI0))
    (h1 ▸ hP (mem_image_of_mem α hI1)) hoff
  obtain ⟨A, hA, hAs, hAP⟩ := hcell.exists_side hc (P := α '' Icc 0 1) hR hRc.isPreconnected
    hRc.nonempty hRspine
    (fun t ht hin => Set.disjoint_left.1 hRγ hin ⟨t, ht, (hcγ t ht).symm⟩)
    (by rwa [image_image, image_congr hcγ]) hP
    ⟨0, hI0, by rw [hcγ 0 hI0, h0]⟩ ⟨1, hI1, by rw [hcγ 1 hI1, h1]⟩
  obtain ⟨hy0, e0⟩ := hα 0 hI0
  obtain ⟨hy1, e1⟩ := hα 1 hI1
  obtain ⟨i, j, u, u', hrot, hcase⟩ := hq.exists_run hd hπ hχ hturn hm hv hA hAs
    ⟨pathPoint_zero v ▸ hy0, by
      rw [hcγ 0 hI0, h0, e0]
      exact congrArg h (Subtype.ext (pathPoint_zero v))⟩
    ⟨pathPoint_one v ▸ hy1, by
      rw [hcγ 1 hI1, h1, e1]
      exact congrArg h (Subtype.ext (pathPoint_one v))⟩
    fun z hz => by
      obtain ⟨t, ht, e⟩ := hAP hz
      obtain ⟨hy, e'⟩ := hα t ht
      exact ⟨t, ht, hy, e.symm.trans e'⟩
  exact ⟨c, i, j, u, u', hc, hcγ, hrot, hcase⟩

/-- **A chord moved onto a crosscut.**  A second triangulation is the image of a disc with the
same word of labels and the same points on the spine and has a path of inner edges between the
vertices of the rim at the ends of the crosscut.  An isotopy fixed on the spine carries the path
onto the image of the crosscut. -/
theorem exists_isotopy_chord [T2Space X] (h₂ : L₂.stdRealization ≃ₜ X)
    {ρ : Fin n → V} {ρ₂ : Fin n₂ → V} (hd : Disc w D)
    (hcell : IsCell χ) (hq : IsCoordinates q w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩)
    {w₂ : List U₂} {D₂ : Finset (Finset U₂)} (hd₂ : Disc w₂ D₂) {π₂ : U₂ → Fin n₂}
    (hπ₂ : IsImmersed π₂ w₂ D₂)
    (hD₂ : ∀ s, s ∈ L₂.faces ↔ s.Nonempty ∧ ∃ t ∈ D₂, s ⊆ t.image π₂)
    (hword : w.map (ρ ∘ π) = w₂.map (ρ₂ ∘ π₂))
    (hturn : ∀ a b c, (a, b) ∈ sides w₂ → (b, c) ∈ sides w₂ → π₂ a ≠ π₂ c)
    (hone : ∃ r ∈ sides w₂, ∀ r' ∈ sides w₂,
      ({π₂ r'.1, π₂ r'.2} : Finset (Fin n₂)) = {π₂ r.1, π₂ r.2} → r' = r)
    (hspine : ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' →
      ({ρ i, ρ j} : Finset V) ∈
        {e : Finset V | ∃ r ∈ sides (w₂.map (ρ₂ ∘ π₂)), e = {r.1, r.2}} →
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![i, j] z : Fin n → ℝ) ∈ L.stdRealization)
        (hz' : (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) ∈ L₂.stdRealization),
        h ⟨_, hz⟩ = h₂ ⟨_, hz'⟩)
    {c : ℝ → ℂ} (hc : IsCrosscut c) {i j : U} (hc0 : c 0 = q (Pi.single i 1))
    (hc1 : c 1 = q (Pi.single j 1)) {k : ℕ} (hk : 2 ≤ k) {v₂ : Fin (k + 1) → U₂}
    (hv₂ : Injective v₂) (hfirst : v₂ 0 ∈ w₂) (hlast : v₂ (Fin.last k) ∈ w₂)
    (hin : ∀ a, a ≠ 0 → a ≠ Fin.last k → v₂ a ∉ w₂)
    (hedge : ∀ a : Fin k, ∃ t ∈ D₂, v₂ a.castSucc ∈ t ∧ v₂ a.succ ∈ t)
    (hends : ∀ f : U₂ → U, w₂.map f = w → f (v₂ 0) = i ∧ f (v₂ (Fin.last k)) = j) :
    ∃ (G : I → X → X) (β : ℝ → X), IsIsotopyFixing (χ '' sphere 0 1) G ∧
      IsPathCurve h₂ (π₂ ∘ v₂) β ∧ ∀ s ∈ Icc (0 : ℝ) 1, G 1 (β s) = χ (c s) := by
  obtain ⟨χ₂, q₂, f, hcell₂, heq, huniq, hq₂, hχ₂, hf, hqq⟩ :=
    exists_isCell_pair h h₂ hd hd₂ hπ₂ hD₂ hword hturn hone hspine hq hχ
  have hc' : IsCrosscut fun t => q₂ (pathPoint v₂ t) :=
    hq₂.isCrosscut hk hv₂ hfirst hlast hin hedge
  have hsingle : ∀ {a : U₂}, a ∈ w₂ → q₂ (Pi.single a 1) = q (Pi.single (f a) 1) := fun {a} ha => by
    obtain ⟨⟨b, hb⟩, -⟩ := exists_mem_sides ha
    rw [hqq _ (mem_iUnion₂.2 ⟨(a, b), hb, single_mem_closedFace (by simp)⟩), affineImage_single]
  obtain ⟨hfi, hfj⟩ := hends f hf
  obtain ⟨G, hG, hGb, hG0, hGfix, hG1⟩ := hcell.exists_isotopy_crosscuts hcell₂ heq huniq hc hc'
    (by rw [pathPoint_zero, hsingle hfirst, hfi, hc0])
    (by rw [pathPoint_one, hsingle hlast, hfj, hc1])
  refine ⟨G, fun t => χ₂ (q₂ (pathPoint v₂ t)), ⟨hG, hGb, hG0, fun t => forall_mem_image.2
    fun b hb => hGfix t b hb⟩, fun t ht => ?_, hG1⟩
  have hbody : pathPoint v₂ t ∈ discBody D₂ := by
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((pathPoint_image (by omega) hv₂).subset (mem_image_of_mem _ ht))
    obtain ⟨t', ht', h1, h2⟩ := hedge a
    exact mem_iUnion₂.2 ⟨t', ht',
      closedFace_subset (by simp [Finset.insert_subset_iff, h1, h2]) ha⟩
  obtain ⟨hy, e⟩ := hχ₂ _ hbody
  exact ⟨affineImage_pathPoint π₂ v₂ t ▸ hy,
    e.trans (congrArg h₂ (Subtype.ext (affineImage_pathPoint π₂ v₂ t)))⟩

end ShortProofs.TuraevViroExtended.DiscMoves
