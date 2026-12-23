/-
The crossings of a side in the order in which a layout of normal arcs meets it.
-/
import Canon.Lemmas.NormalSurface.Skeleton.FaceFamily
import Canon.ThreeDIndex.NormalMulticurve

/-!
# Lists of crossings

A layout of arcs in a truncation triangle with directions at the corners meets each side in as many
points as its list of crossings has entries, and the entry at the position of a point says whether
the arc that ends there runs to this side.

## Main results

* `TuraevViro.GluedTetrahedra.getElem?_sideCrossings`
-/

noncomputable section

open Set Equiv NormalSurface

namespace TuraevViro.GluedTetrahedra

/-! ### Positions in finite sets -/

section Position

variable {α : Type*} {X : Set α} {f : α → ℝ}

/-- The elements before a point, those behind it and the point itself are all. -/
theorem ncard_lt_add_ncard_gt (hX : X.Finite) (hf : InjOn f X) {x : α} (hx : x ∈ X) :
    {y ∈ X | f y < f x}.ncard + {y ∈ X | f x < f y}.ncard + 1 = X.ncard := by
  have h : X = insert x ({y ∈ X | f y < f x} ∪ {y ∈ X | f x < f y}) := by
    ext y
    constructor
    · intro hy
      rcases lt_trichotomy (f y) (f x) with h | h | h
      exacts [Or.inr (Or.inl ⟨hy, h⟩), Or.inl (hf hy hx h), Or.inr (Or.inr ⟨hy, h⟩)]
    · rintro (rfl | h | h)
      exacts [hx, h.1, h.1]
  have h1 : x ∉ {y ∈ X | f y < f x} ∪ {y ∈ X | f x < f y} := by
    rintro (h | h) <;> exact lt_irrefl _ h.2
  conv_rhs => rw [h]
  rw [ncard_insert_of_notMem h1 ((hX.subset fun y h => h.1).union (hX.subset fun y h => h.1)),
    ncard_union_eq (disjoint_left.2 fun y h h' => lt_asymm h.2 h'.2) (hX.subset fun y h => h.1)
      (hX.subset fun y h => h.1)]

/-- Every position is taken. -/
theorem exists_ncard_lt_eq (hX : X.Finite) (hf : InjOn f X) {k : ℕ} (hk : k < X.ncard) :
    ∃ x ∈ X, {y ∈ X | f y < f x}.ncard = k := by
  have := hX.fintype
  have hlt (x : X) : {y ∈ X | f y < f x}.ncard < X.ncard := by
    have := ncard_lt_add_ncard_gt hX hf x.2
    omega
  have hinj : Function.Injective fun x : X => (⟨_, hlt x⟩ : Fin X.ncard) := by
    have key {x y : X} (h : f x < f y) :
        {z ∈ X | f z < f x}.ncard < {z ∈ X | f z < f y}.ncard :=
      ncard_lt_ncard ⟨fun z hz => ⟨hz.1, hz.2.trans h⟩, fun hs => lt_irrefl _ (hs ⟨x.2, h⟩).2⟩
        (hX.subset fun z hz => hz.1)
    intro x y h
    have h' := congrArg Fin.val h
    rcases lt_trichotomy (f x) (f y) with hxy | hxy | hxy
    exacts [((key hxy).ne h').elim, Subtype.ext (hf x.2 y.2 hxy), ((key hxy).ne' h').elim]
  have hb := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]⟩
  obtain ⟨x, hx⟩ := hb.2 ⟨k, hk⟩
  exact ⟨x, x.2, congrArg Fin.val hx⟩

/-- Increasing bijections keep the positions. -/
theorem ncard_lt_eq_of_bijOn {β : Type*} {Y : Set β} {f' : β → ℝ} {ψ : α → β} (hψ : BijOn ψ X Y)
    (hf : InjOn f X) (hlt : ∀ x ∈ X, ∀ y ∈ X, f x < f y → f' (ψ x) < f' (ψ y)) {x : α}
    (hx : x ∈ X) :
    {z ∈ Y | f' z < f' (ψ x)}.ncard = {y ∈ X | f y < f x}.ncard := by
  have h : {z ∈ Y | f' z < f' (ψ x)} = ψ '' {y ∈ X | f y < f x} := by
    ext z
    constructor
    · rintro ⟨hz, hzx⟩
      obtain ⟨y, hy, rfl⟩ := hψ.surjOn hz
      refine ⟨y, ⟨hy, lt_of_not_ge fun h => ?_⟩, rfl⟩
      rcases h.lt_or_eq with h | h
      · exact lt_asymm hzx (hlt x hx y hy h)
      · rw [hf hx hy h] at hzx
        exact lt_irrefl _ hzx
    · rintro ⟨y, ⟨hy, hyx⟩, rfl⟩
      exact ⟨hψ.mapsTo hy, hlt y hy x hx hyx⟩
  rw [h, (hψ.injOn.mono fun y hy => hy.1).ncard_image]

end Position

/-- On an edge the coordinates at its two ends have opposite orders. -/
theorem setOf_lt_eq {b d : Fin 4} (hbd : b ≠ d) {S : Set (stdSimplex ℝ (Fin 4))}
    (hS : S ⊆ edgeOf b d) {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ S) :
    {y ∈ S | (y : Fin 4 → ℝ) b < (x : Fin 4 → ℝ) b} =
      {y ∈ S | (x : Fin 4 → ℝ) d < (y : Fin 4 → ℝ) d} := by
  refine Set.ext fun y => and_congr_right fun hy => ?_
  have h1 := add_eq_one_of_mem_edgeOf hbd (hS hx)
  have h2 := add_eq_one_of_mem_edgeOf hbd (hS hy)
  constructor <;> intro _ <;> linarith

/-- Relabelled points of an edge, counted from the other end. -/
theorem ncard_lt_permPoint (g : Perm (Fin 4)) {b d : Fin 4} (hbd : b ≠ d)
    {S : Set (stdSimplex ℝ (Fin 4))} (hfin : S.Finite) (hS : S ⊆ edgeOf b d)
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ S) :
    {y ∈ permPoint g '' S | (y : Fin 4 → ℝ) (g b) < (permPoint g x : Fin 4 → ℝ) (g b)}.ncard +
      {y ∈ S | (y : Fin 4 → ℝ) d < (x : Fin 4 → ℝ) d}.ncard + 1 = S.ncard := by
  rw [ncard_lt_eq_of_bijOn (f := fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) b)
    (f' := fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) (g b))
    (permPoint g).injective.injOn.bijOn_image
    ((injOn_edge hbd.symm).mono fun y hy => edgeOf_comm b d ▸ hS hy)
    (fun y _ z _ h => by simpa only [permPoint_apply] using h) hx, setOf_lt_eq hbd hS hx, add_comm
      (ncard _)]
  exact ncard_lt_add_ncard_gt hfin ((injOn_edge hbd).mono hS) hx

/-- A list of directions, counted from the other end and read from the other side. -/
theorem getElem?_reverse_map_not {l : List Bool} {k k' : ℕ} (h : k' + k + 1 = l.length) :
    (l.reverse.map not)[k']? = l[k]?.map not := by
  rw [List.getElem?_map, List.getElem?_reverse (by omega), show l.length - 1 - k' = k by omega]

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
  {arcs : T.Tet → Fin 4 → Fin 4 → List Bool}

open Classical in
/-- **The crossings of a side** are listed in their order from the corner `π 2`, and a crossing
leads out of the triangle when its arc runs to this side. -/
theorem getElem?_sideCrossings (t : T.Tet) {π : Perm (Fin 4)} (hπ : Perm.sign π = 1)
    {L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))} {S : Set (stdSimplex ℝ (Fin 4))}
    (hL : IsArcLayout (π 0) (fun b => (arcs t (π 0) b).length) L)
    (hS : layoutUnion (fun b => (arcs t (π 0) b).length) L ∩ edgeOf (π 2) (π 3) = S)
    {out : stdSimplex ℝ (Fin 4) → Prop} (hout : ∀ σ : Perm (Fin 4), Perm.sign σ = 1 → σ 0 = π 0 →
      ∀ k (hk : k < (arcs t (π 0) (σ 2)).length), ∀ x ∈ L (σ 2) k,
        ((x : Fin 4 → ℝ) (σ 1) = 0 → (out x ↔ (arcs t (π 0) (σ 2))[k] = true)) ∧
          ((x : Fin 4 → ℝ) (σ 3) = 0 → (out x ↔ (arcs t (π 0) (σ 2))[k] = false))) :
    S.Finite ∧ S.ncard = (sideCrossings arcs t π).length ∧
      ∀ x ∈ S, (sideCrossings arcs t π)[{y ∈ S |
        (y : Fin 4 → ℝ) (π 3) < (x : Fin 4 → ℝ) (π 3)}.ncard]? = some (decide (out x)) := by
  have hne {i j : Fin 4} (h : i ≠ j) : π i ≠ π j := π.injective.ne h
  have h20 := hne (show (2 : Fin 4) ≠ 0 by decide)
  have h30 := hne (show (3 : Fin 4) ≠ 0 by decide)
  have h32 := hne (show (3 : Fin 4) ≠ 2 by decide)
  have hcard := hL.encard_inter_edgeOf h20 h30 h32
  rw [hS] at hcard
  have hfin : S.Finite := finite_of_encard_eq_coe hcard
  have hn : S.ncard = (arcs t (π 0) (π 2)).length + (arcs t (π 0) (π 3)).length := by
    rw [ncard_def, hcard]
    rfl
  have hSe : S ⊆ edgeOf (π 2) (π 3) := hS ▸ inter_subset_right
  refine ⟨hfin, by simp [hn, sideCrossings], fun x hx => ?_⟩
  have hx1 : (x : Fin 4 → ℝ) (π 1) = 0 := hSe hx _ (hne (by decide)) (hne (by decide))
  obtain ⟨b, k, hk, hxk⟩ := mem_layoutUnion.1 (hS.superset hx).1
  rcases hL.corner_of_mem_edgeOf hk hxk (hSe hx) with rfl | rfl
  · have hr := hL.ncard_nearer h32 h30 hk ⟨hxk, hSe hx⟩
    rw [hS] at hr
    rw [hr, sideCrossings, List.getElem?_append_left hk, List.getElem?_eq_getElem hk,
      Option.some.injEq, Bool.eq_iff_iff, decide_eq_true_eq]
    exact ((hout π hπ rfl k hk x hxk).1 hx1).symm
  · have hr := hL.ncard_nearer h32.symm h20 hk ⟨hxk, edgeOf_comm (π 2) (π 3) ▸ hSe hx⟩
    rw [edgeOf_comm, hS, setOf_lt_eq h32.symm hSe hx] at hr
    have hs := ncard_lt_add_ncard_gt hfin ((injOn_edge h32.symm).mono hSe) hx
    obtain ⟨σ, hσ, h0, h2, h3⟩ : ∃ σ : Perm (Fin 4), Perm.sign σ = 1 ∧ σ 0 = π 0 ∧ σ 2 = π 3 ∧
        σ 3 = π 1 :=
      ⟨π * (swap 1 2 * swap 2 3), by simp [Perm.sign_mul, hπ], rfl, rfl, rfl⟩
    have hdk := (hout σ hσ h0 k (by rwa [h2]) x (by rwa [h2])).2 (by rwa [h3])
    simp only [h2] at hdk
    rw [show {y ∈ S | _}.ncard = (arcs t (π 0) (π 2)).length +
      ((arcs t (π 0) (π 3)).length - 1 - k) by omega, sideCrossings,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_reverse (by omega), show (arcs t (π 0) (π 3)).length - 1 -
        ((arcs t (π 0) (π 3)).length - 1 - k) = k by omega, List.getElem?_eq_getElem hk,
      Option.map_some, Option.some.injEq, Bool.eq_iff_iff, decide_eq_true_eq,
      Bool.not_eq_true', hdk]

end TuraevViro.GluedTetrahedra

end
