/-
The colours of the points near a point under immersed sheets, at nearby times.
-/
import Canon.Lemmas.SurfaceKnot.ColumnColour

/-!
# Colours near a point

The colour of a point near a point under immersed sheets, for the colouring moved to a nearby
time, is that of the point flipped by the sheets above it on whose positive side the nearby point
lies.

## Main results

* `SurfaceKnot.Family.Ambient.eventually_hasColour`: the colour of a nearby point.
* `SurfaceKnot.Family.Colouring.hasColour_colour`: a point under immersed sheets has a colour.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology Quandles

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}
  {e : Family A} {t R : ℝ} {X : Type*} [Quandle X] [Nonempty X]

/-- **The colour of a nearby point at a nearby time.** -/
theorem Ambient.eventually_hasColour (H : e.Ambient) {J : Set ℝ} (hJ : Convex ℝ J)
    (hbelow : e.IsBelow J R) (ht : t ∈ J) {a₀ : M} (ha₀ : e.IsImmersedAt t a₀) (l : List M)
    (hl : l.Pairwise fun d d' => e.level t d < e.level t d')
    (hmem : ∀ d, d ∈ l ↔ d ∈ e.above t a₀) (himm : ∀ d ∈ l, e.IsImmersedAt t d) :
    ∀ᶠ p in 𝓝 (t, a₀), ∀ hp : p.1 ∈ J, ∀ σ : M → Bool,
      (∀ d (hd : d ∈ l),
        σ d = decide (0 < (e.sheetData t (himm d hd)).side (p.1, e.shadow p.1 p.2))) →
      ∀ K : e.Colouring t R X, (H.moveColouring hJ hbelow ht hp K).HasColour p.2
        (Quandle.flipProduct l σ K.colour (K.colour a₀)) := by
  have hfin : (e.above t a₀).Finite := (List.finite_toSet l).subset fun d hd => (hmem d).2 hd
  obtain ⟨C, htop, hbase, hpt, hside, hbt, hstart⟩ := exists_column ha₀ hfin
    (fun d hd => himm d ((hmem d).2 hd)) (hbelow t ht)
  have := hfin.fintype
  obtain ⟨δ, hδ⟩ := C.eventually_isSeparated.exists
  obtain ⟨ρ, hS⟩ := C.exists_isSmall hδ
  have hβev : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ i, β * ‖C.dir i‖ < ρ := eventually_all.2 fun i =>
    nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simpa using hS.pos))
  obtain ⟨β, hβρ, hβ⟩ := (hβev.and eventually_mem_nhdsWithin).exists
  set l' : List (e.above t a₀) := l.attach.map fun d => ⟨d.1, (hmem d.1).1 d.2⟩ with hl'
  have hmap : l'.map Subtype.val = l := by
    rw [hl', List.map_map]
    exact List.attach_map_subtype_val l
  have hord : l'.Pairwise fun i k => C.height₀ i < C.height₀ k := by
    have h := (List.pairwise_map (f := Subtype.val) (l := l')).1 (hmap.symm ▸ hl)
    exact h.imp fun {i k} hik => by simpa [Column.height₀, hpt] using hik
  have hall : ∀ i, i ∈ l' := fun i => by
    simp only [hl', List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨i.1, (hmem i.1).2 i.2, rfl⟩
  filter_upwards [C.eventually_hasColour_flipProduct (X := X) H hJ hbelow hS ht hbt htop hβ hβρ hbase.symm
    hstart l' hord hall] with p hp hpJ σ hσ K
  convert hp hpJ K using 1
  conv_lhs => rw [← hmap, Quandle.flipProduct_map]
  refine congrFun (congrArg _ (Quandle.flipProduct_congr fun i _ =>
    ⟨?_, fun _ => congrArg K.colour (hpt i).symm⟩)) _
  rw [Function.comp_apply, hσ i.1 ((hmem i.1).2 i.2), Column.sideOf, hside]

/-- A point under finitely many immersed sheets, itself immersed, has a colour. -/
theorem Colouring.hasColour_colour {J : Set ℝ} (hbelow : e.IsBelow J R) (ht : t ∈ J) {a : M} (ha : e.IsImmersedAt t a)
    (hfin : (e.above t a).Finite) (himm : ∀ d ∈ e.above t a, e.IsImmersedAt t d)
    (K : e.Colouring t R X) : K.HasColour a (K.colour a) := by
  classical
  obtain ⟨C, htop, hbase, hpt, -, hbt, hstart⟩ := exists_column ha hfin himm (hbelow t ht)
  have := hfin.fintype
  obtain ⟨δ, hδ⟩ := C.eventually_isSeparated.exists
  obtain ⟨ρ, hS⟩ := C.exists_isSmall hδ
  have hβev : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ i, β * ‖C.dir i‖ < ρ := eventually_all.2 fun i =>
    nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simpa using hS.pos))
  obtain ⟨β, hβρ, hβ⟩ := (hβev.and eventually_mem_nhdsWithin).exists
  have h := hS.hasColour_foot (R := R) (β := β) htop (hbelow t ht) hβ hβρ K
    (a := a) ⟨hbase.symm, Or.inl hstart.self_of_nhds⟩
  exact (Colouring.colour_eq h).symm ▸ h

end Family

end SurfaceKnot
