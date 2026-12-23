/-
Two decompositions with one spine have bands of one shape.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandFunctional
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutRim

/-!
# Bands of equal spines

A map of the spine darts of one decomposition onto those of another matches the spines when it
commutes with the flip, keeps the darts of the kept cells and carries the first spine dart after
each spine dart, turning round its vertex, to the first one after its image.  Then the rim of the
second decomposition is the image of the rim of the first with the same successor, the walks of
the outside cells are carried onto each other, and a band of a shape becomes a band of that shape.

## Main definitions

* `IsSpineMap M A Γ M' A' Γ' g`: the conditions.

## Main results

* `IsCutRim.map_spine`: the rim.
* `IsSpineMap.map_walk`: the walks of the outside cells.
* `IsBandIn.map_spine`: the band.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CategoryTheory
open StringNet

variable {D V E F Rm : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}
  {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {A' : Set F'}
  {Γ' : Set E'} {g : D → D'}

/-- `g` maps the spine darts of `M` onto those of `M'` with their reverses, their cells and their
order round the vertices. -/
structure IsSpineMap (M : CombinatorialMapB D V E F) (A : Set F) (Γ : Set E)
    (M' : CombinatorialMapB D' V' E' F') (A' : Set F') (Γ' : Set E') (g : D → D') : Prop where
  edge_mem : ∀ d, M.edge d ∈ Γ → M'.edge (g d) ∈ Γ'
  injOn : ∀ d d', M.edge d ∈ Γ → M.edge d' ∈ Γ → g d = g d' → d = d'
  surj : ∀ d', M'.edge d' ∈ Γ' → ∃ d, M.edge d ∈ Γ ∧ g d = d'
  flip_eq : ∀ d, M.edge d ∈ Γ → g (M.flip d) = M'.flip (g d)
  face_mem_iff : ∀ d, M.edge d ∈ Γ → (M'.face (g d) ∈ A' ↔ M.face d ∈ A)
  turn : ∀ d n, M.edge d ∈ Γ → M.edge (M.rot^[n + 1] d) ∈ Γ →
    (∀ m < n, M.edge (M.rot^[m + 1] d) ∉ Γ) →
      ∃ n', M'.rot^[n' + 1] (g d) = g (M.rot^[n + 1] d) ∧
        ∀ m < n', M'.edge (M'.rot^[m + 1] (g d)) ∉ Γ'

/-- **The rim of an equal spine.** -/
theorem IsCutRim.map_spine {j : Rm → D} {ν : Perm Rm} (h : IsCutRim M A Γ j ν)
    (hg : IsSpineMap M A Γ M' A' Γ' g) (hA' : ∀ d, M'.edge d ∉ Γ' → M'.face d ∈ A') :
    IsCutRim M' A' Γ' (g ∘ j) ν where
  injective b b' e := h.injective (hg.injOn _ _ (h.edge_rim b) (h.edge_rim b') e)
  range_eq := by
    ext d'
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(hg.face_mem_iff _ (h.edge_rim b)).2 (h.face_rim b), hg.edge_mem _ (h.edge_rim b)⟩
    · rintro ⟨hf, he⟩
      obtain ⟨d, hd, rfl⟩ := hg.surj d' he
      obtain ⟨b, rfl⟩ := h.mem_range.2 ⟨(hg.face_mem_iff d hd).1 hf, hd⟩
      exact ⟨b, rfl⟩
  face_mem := hA'
  next b := by
    obtain ⟨n, hn, hmin⟩ := h.next b
    have he : M.edge (M.rot^[n + 1] (j b)) ∈ Γ := by
      rw [← hn, M.edge_flip_eq]
      exact h.edge_rim (ν b)
    obtain ⟨n', hn', hmin'⟩ := hg.turn _ n (h.edge_rim b) he hmin
    exact ⟨n', by rw [Function.comp_apply, Function.comp_apply, hn', ← hn,
      hg.flip_eq _ (h.edge_rim _)], hmin'⟩

namespace IsSpineMap

variable (hg : IsSpineMap M A Γ M' A' Γ' g)
  (hA : ∀ d, M.edge d ∉ Γ → M.face d ∈ A) (hA' : ∀ d, M'.edge d ∉ Γ' → M'.face d ∈ A')

include hg hA hA'

/-- The next side of an outside cell is carried to the next side. -/
theorem map_next {d : D} (hd : M.face d ∉ A) :
    g ((M.rot⁻¹ * M.flip) d) = (M'.rot⁻¹ * M'.flip) (g d) := by
  have hΓ : ∀ x, M.face x ∉ A → M.edge x ∈ Γ := fun x hx => by_contra fun e => hx (hA x e)
  have hx : M.edge ((M.rot⁻¹ * M.flip) d) ∈ Γ := hΓ _ (by rwa [face_next])
  have hrot : M.rot^[0 + 1] ((M.rot⁻¹ * M.flip) d) = M.flip d := by
    simp [Perm.mul_apply]
  obtain ⟨n', hn', hmin'⟩ := hg.turn _ 0 hx
    (by rw [hrot, M.edge_flip_eq]; exact hΓ d hd) (fun m hm => absurd hm (Nat.not_lt_zero m))
  rw [hrot, hg.flip_eq _ (hΓ d hd)] at hn'
  cases n' with
  | zero =>
    rw [Perm.mul_apply M'.rot⁻¹, ← hn']
    simp
  | succ n' =>
    have hprev : M'.rot^[n' + 1] (g ((M.rot⁻¹ * M.flip) d)) = (M'.rot⁻¹ * M'.flip) (g d) := by
      rw [Perm.mul_apply M'.rot⁻¹, ← hn', Function.iterate_succ_apply' _ (n' + 1)]
      exact (Equiv.symm_apply_apply M'.rot _).symm
    have hout : M'.face ((M'.rot⁻¹ * M'.flip) (g d)) ∉ A' := by
      rw [face_next]
      exact fun e => hd ((hg.face_mem_iff d (hΓ d hd)).1 e)
    exact absurd (by_contra fun e => hout (hA' _ e))
      (hprev ▸ hmin' n' (Nat.lt_succ_self n'))

/-- **The walk of an outside cell is carried to the walk of its image.** -/
theorem map_walk {d : D} (hd : M.face d ∉ A) : walk M' (g d) = (walk M d).map g := by
  have hit : ∀ i, (M'.rot⁻¹ * M'.flip)^[i] (g d) = g ((M.rot⁻¹ * M.flip)^[i] d) ∧
      M.face ((M.rot⁻¹ * M.flip)^[i] d) ∉ A := by
    intro i
    induction i with
    | zero => exact ⟨rfl, hd⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      exact ⟨(hg.map_next hA hA' ih.2).symm, by rw [face_next]; exact ih.2⟩
  have hp : Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (g d) =
      Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt,
      (hit n).1]
    exact ⟨hg.injOn _ _ (by_contra fun e => (hit n).2 (hA _ e))
      (by_contra fun e => hd (hA _ e)), fun e => by rw [e]⟩
  refine List.ext_getElem (by simp only [walk, List.length_iterate, List.length_map, hp])
    fun i h₁ h₂ => ?_
  simp only [walk, List.getElem_map, List.getElem_iterate, (hit i).1]

end IsSpineMap

/-- **A band of a shape on an equal spine is a band of that shape.** -/
theorem IsBandIn.map_spine {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type*}
    {S : BandShape C Rm ι} {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Y : F → Option (Center C)} {j : Rm → D} {disc : ι → F}
    (h : IsBandIn S M o base Y Γ j disc) {o' : Orientation M'}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Y' : F' → Option (Center C)}
    {disc' : ι → F'}
    (hg : IsSpineMap M {f | Y f = none} Γ M' {f | Y' f = none} Γ' g)
    (hA' : ∀ d, M'.edge d ∉ Γ' → Y' (M'.face d) = none)
    (ho : ∀ d, M.edge d ∈ Γ → o'.1 (g d) = o.1 d)
    (hinj : Function.Injective disc') (hcol : ∀ i, Y' (disc' i) = some (S.colour i))
    (hex : ∀ f, Y' f ≠ none → ∃ i, disc' i = f)
    (hbase : ∀ i, base'.1 (disc' i) = g (base.1 (disc i))) :
    IsBandIn S M' o' base' Y' Γ' (g ∘ j) disc' where
  cutRim := h.cutRim.map_spine hg hA'
  sign_eq b := by
    rw [Function.comp_apply, ← hg.flip_eq _ (h.cutRim.edge_rim b),
      ho _ (by rw [M.edge_flip_eq]; exact h.cutRim.edge_rim b), h.sign_eq]
  disc_injective := hinj
  colour_eq := hcol
  exists_disc := hex
  side_eq i := by
    have hd : M.face (base.1 (disc i)) ∉ {f | Y f = none} := by
      simp [base.2, h.colour_eq i]
    rw [hbase, hg.map_walk h.cutRim.face_mem hA' hd, ← h.side_eq, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    exact (hg.flip_eq _ (h.cutRim.edge_rim b)).symm

end ShortProofs.TuraevViroExtended
