/-
Stratified bordisms from their interior and their collars.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Gluing
import Canon.Lemmas.OrientedStratified.ClosedBord

/-!
# Stratified bordisms from the interior and the collars

A compact space that consists of an open stratified manifold and the ends of two collars, along
which the strata are products, is a stratified bordism.

## Main definitions

* `OrientedStratified.IsCollared`: a stratified manifold with collars of its two ends.
* `OrientedStratified.IsCollared.toBord`: the bordism.

## Main result

* `OrientedStratified.IsCollared.isOrientedIsoAt`: the interior of the bordism is the given one.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified

variable {n : ℕ} {M N : Closed.{u} n} {X U : Type u} [TopologicalSpace X] [TopologicalSpace U]

/-- The map `f` embeds the stratified manifold `T` into `X` as the complement of the ends of two
disjoint collars `c` and `d`, and along the collars the strata of `T` are products. -/
structure IsCollared (T : Stratification fullSpace (n + 1) U) (f : U → X)
    (c : M.carrier × (Ici 0 : Set ℝ) → X) (d : N.carrier × (Ici 0 : Set ℝ) → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding f
  isOpenEmbedding_in : IsOpenEmbedding c
  isOpenEmbedding_out : IsOpenEmbedding d
  disjoint_range : Disjoint (range c) (range d)
  compl_range : (range f)ᶜ =
    range (fun y => c (y, halfLineZero)) ∪ range fun y => d (y, halfLineZero)
  exists_in : ∀ p, 0 < (p.2 : ℝ) →
    ∃ φ, M.strat.prodHalf.IsOrientedIsoAt T.toHalf φ p ∧ f ∘ φ =ᶠ[𝓝 p] c
  exists_out : ∀ p, 0 < (p.2 : ℝ) →
    ∃ φ, N.strat.prodHalf.rev.IsOrientedIsoAt T.toHalf φ p ∧ f ∘ φ =ᶠ[𝓝 p] d

namespace IsCollared

/-- A local isomorphism between two embedded pieces, read backwards. -/
theorem exists_iso_symm {A B : Type u} {Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {S : Stratification halfSpace (n + 1) A} {S' : Stratification halfSpace (n + 1) B} {a : A → Z}
    {b : B → Z} (hb : Function.Injective b) {y : B} {z : A} (hz : a z = b y)
    (h : ∃ φ, S.IsOrientedIsoAt S' φ z ∧ b ∘ φ =ᶠ[𝓝 z] a) :
    ∃ φ, S'.IsOrientedIsoAt S φ y ∧ a ∘ φ =ᶠ[𝓝 y] b := by
  obtain ⟨φ, hφ, heq⟩ := h
  obtain ⟨ψ, hψ, hψz, hright, -⟩ := hφ.exists_inverse
  obtain rfl : φ z = y := hb (heq.self_of_nhds.trans hz)
  have ht : Tendsto ψ (𝓝 (φ z)) (𝓝 z) := by simpa only [ContinuousAt, hψz] using hψ.1.continuousAt
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hright, ht.eventually heq] with w hw hw'
  exact hw'.symm.trans (congrArg b hw)

/-- The strata of the interior and of the two collars. -/
def pieces (T : Stratification fullSpace (n + 1) U) (M N : Closed.{u} n) :
    ∀ i, Stratification halfSpace (n + 1)
      (threeSpaces U (M.carrier × (Ici 0 : Set ℝ)) (N.carrier × (Ici 0 : Set ℝ)) i)
  | 0 => T.toHalf
  | 1 => M.strat.prodHalf
  | 2 => N.strat.prodHalf.rev

/-- The interior and the two collars inside the space. -/
def incl (f : U → X) (c : M.carrier × (Ici 0 : Set ℝ) → X) (d : N.carrier × (Ici 0 : Set ℝ) → X) :
    ∀ i, threeSpaces U (M.carrier × (Ici 0 : Set ℝ)) (N.carrier × (Ici 0 : Set ℝ)) i → X
  | 0 => f
  | 1 => c
  | 2 => d

variable {T : Stratification fullSpace (n + 1) U} {f : U → X}
  {c : M.carrier × (Ici 0 : Set ℝ) → X} {d : N.carrier × (Ici 0 : Set ℝ) → X}
  (h : IsCollared T f c d)

include h

theorem pos_of_mem_range_in {p : M.carrier × (Ici 0 : Set ℝ)} (hp : c p ∈ range f) :
    0 < (p.2 : ℝ) :=
  (mem_Ici.1 p.2.2).lt_of_ne fun h0 => h.compl_range.ge
    (Or.inl ⟨p.1, congrArg c (Prod.ext (y := p) rfl (Subtype.ext h0))⟩) hp

theorem pos_of_mem_range_out {p : N.carrier × (Ici 0 : Set ℝ)} (hp : d p ∈ range f) :
    0 < (p.2 : ℝ) :=
  (mem_Ici.1 p.2.2).lt_of_ne fun h0 => h.compl_range.ge
    (Or.inr ⟨p.1, congrArg d (Prod.ext (y := p) rfl (Subtype.ext h0))⟩) hp

theorem isOpenEmbedding_incl : ∀ i, IsOpenEmbedding (incl f c d i)
  | 0 => h.isOpenEmbedding
  | 1 => h.isOpenEmbedding_in
  | 2 => h.isOpenEmbedding_out

theorem exists_mem_range_incl (x : X) : ∃ i, x ∈ range (incl f c d i) := by
  by_cases hx : x ∈ range f
  · exact ⟨0, hx⟩
  · rcases h.compl_range.le hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨1, _, rfl⟩, ⟨2, _, rfl⟩]

theorem compatible_incl : ∀ i k y, incl f c d i y ∈ range (incl f c d k) →
    ∃ φ, (pieces T M N i).IsOrientedIsoAt (pieces T M N k) φ y ∧
      incl f c d k ∘ φ =ᶠ[𝓝 y] incl f c d i := by
  intro i k
  fin_cases i <;> fin_cases k <;> intro y hy
  · exact ⟨id, Stratification.isOrientedIsoAt_id _ y, EventuallyEq.rfl⟩
  · obtain ⟨p, hp⟩ := hy
    exact exists_iso_symm h.isOpenEmbedding.injective hp
      (h.exists_in p (h.pos_of_mem_range_in ⟨y, hp.symm⟩))
  · obtain ⟨p, hp⟩ := hy
    exact exists_iso_symm h.isOpenEmbedding.injective hp
      (h.exists_out p (h.pos_of_mem_range_out ⟨y, hp.symm⟩))
  · exact h.exists_in y (h.pos_of_mem_range_in hy)
  · exact ⟨id, Stratification.isOrientedIsoAt_id _ y, EventuallyEq.rfl⟩
  · exact (disjoint_left.1 h.disjoint_range ⟨y, rfl⟩ hy).elim
  · exact h.exists_out y (h.pos_of_mem_range_out hy)
  · exact (disjoint_left.1 h.disjoint_range hy ⟨y, rfl⟩).elim
  · exact ⟨id, Stratification.isOrientedIsoAt_id _ y, EventuallyEq.rfl⟩

variable [T2Space X] [SecondCountableTopology X]

/-- The strata of the whole space. -/
def strat : Stratification halfSpace (n + 1) X :=
  .glue (pieces T M N) (incl f c d) h.isOpenEmbedding_incl h.exists_mem_range_incl
    h.compatible_incl (Or.inr rfl)

theorem isOrientedIsoAt_incl (i : Fin 3)
    (p : threeSpaces U (M.carrier × (Ici 0 : Set ℝ)) (N.carrier × (Ici 0 : Set ℝ)) i) :
    (pieces T M N i).IsOrientedIsoAt h.strat (incl f c d i) p :=
  Stratification.isOrientedIsoAt_glue _ _ h.isOpenEmbedding_incl h.exists_mem_range_incl
    h.compatible_incl (Or.inr rfl) i p

/-- In the interior the strata are those of `T`. -/
theorem isOrientedIsoAt (x : U) : T.toHalf.IsOrientedIsoAt h.strat f x :=
  h.isOrientedIsoAt_incl 0 x

theorem interior_strat : h.strat.interior = range f := by
  ext x
  refine ⟨fun hx => by_contra fun hx' => ?_, ?_⟩
  · rcases h.compl_range.le hx' with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact lt_irrefl (0 : ℝ) ((Stratification.mem_interior_prodHalf_iff _ _).1
        ((Stratification.mem_interior_iff_of_isOrientedIsoAt
          (h.isOrientedIsoAt_incl 1 (y, halfLineZero))).1 hx))
    · exact lt_irrefl (0 : ℝ) ((Stratification.mem_interior_prodHalf_iff _ _).1
        ((Stratification.interior_rev N.strat.prodHalf).le
          ((Stratification.mem_interior_iff_of_isOrientedIsoAt
            (h.isOrientedIsoAt_incl 2 (y, halfLineZero))).1 hx)))
  · rintro ⟨y, rfl⟩
    exact (Stratification.mem_interior_iff_of_isOrientedIsoAt (h.isOrientedIsoAt y)).2
      (Stratification.mem_interior_toHalf T y)

theorem neatAt (x : X) : h.strat.NeatAt x := by
  obtain ⟨i, p, rfl⟩ := h.exists_mem_range_incl x
  refine (Stratification.neatAt_iff_of_isOrientedIsoAt (h.isOrientedIsoAt_incl i p)).2 ?_
  match i, p with
  | 0, p => exact Stratification.neatAt_toHalf T p
  | 1, p => exact Stratification.neatAt_prodHalf _ p
  | 2, p => exact (Stratification.neatAt_rev_iff _ p).2 (Stratification.neatAt_prodHalf _ p)

/-- The incoming collar. -/
def inCollar : StratifiedEmbedding M.strat.prodHalf h.strat :=
  ⟨c, h.isOrientedIsoAt_incl 1, h.isOpenEmbedding_in.injective⟩

/-- The outgoing collar. -/
def outCollar : StratifiedEmbedding N.strat.prodHalf.rev h.strat :=
  ⟨d, h.isOrientedIsoAt_incl 2, h.isOpenEmbedding_out.injective⟩

theorem boundary_eq : h.strat.interiorᶜ = range (fun y => h.inCollar.toFun (y, halfLineZero)) ∪
    range fun y => h.outCollar.toFun (y, halfLineZero) := by
  rw [h.interior_strat]
  exact h.compl_range

/-- A compact space with a stratified interior and collars of its ends, as a stratified bordism. -/
def toBord [CompactSpace X] (hT : T.IsFrontierFinite univ) : Bord M N where
  carrier := X
  strat := h.strat
  interior_isFrontierFinite := by
    refine Stratification.isFrontierFinite_of_cover (fun _ : Unit => T.toHalf) (fun _ => f)
      (fun _ => h.isOpenEmbedding) (fun x hx => ⟨(), h.interior_strat.le hx⟩) (fun _ j y =>
        Stratification.mem_stratum_iff (h.isOrientedIsoAt y).2.1.self_of_nhds j) fun _ => ?_
    rw [h.interior_strat, preimage_range]
    exact hT
  neat j x := h.neatAt x.1 j x.2
  meets_interior _ hT := meets_interior_of_collars h.inCollar h.outCollar h.boundary_eq hT
  boundary_isFrontierFinite :=
    boundary_isFrontierFinite_of_collars h.inCollar h.outCollar h.boundary_eq
  inCollar := h.inCollar
  outCollar := h.outCollar
  disjoint_range := h.disjoint_range
  boundary_eq := h.boundary_eq

end IsCollared

end OrientedStratified

end
