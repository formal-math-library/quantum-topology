import Canon.Other.Proofs.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.Union

/-!
# The union of series of diagrams on disjoint sets of circles

The union of two series is formed degree by degree. It commutes with series acting at the
components and with the deframing.
-/

noncomputable section

namespace Canon.FiniteType

variable {a b c : ℕ} {R : Type*} [CommRing R]

/-- The union of two series of diagrams modulo the four-term and one-term relations. -/
def ChordSpace.unionSeries (e : Fin a ⊕ Fin b ≃ Fin c)
    (X : ∀ m, ChordSpace R (Skeleton.circles a) m) (Y : ∀ m, ChordSpace R (Skeleton.circles b) m)
    (m : ℕ) : ChordSpace R (Skeleton.circles c) m :=
  ∑ p ∈ (Finset.antidiagonal m).attach,
    ChordSpace.union e (Finset.mem_antidiagonal.1 p.2) (X p.1.1) (Y p.1.2)

/-- The union of two series of diagrams modulo the four-term relations. -/
def FramedChordSpace.unionSeries (e : Fin a ⊕ Fin b ≃ Fin c)
    (X : ∀ m, FramedChordSpace R (Skeleton.circles a) m)
    (Y : ∀ m, FramedChordSpace R (Skeleton.circles b) m) (m : ℕ) :
    FramedChordSpace R (Skeleton.circles c) m :=
  ∑ p ∈ (Finset.antidiagonal m).attach,
    FramedChordSpace.union e (Finset.mem_antidiagonal.1 p.2) (X p.1.1) (Y p.1.2)

/-- The union of series does not depend on the order of its parts. -/
theorem ChordSpace.unionSeries_comm (e : Fin a ⊕ Fin b ≃ Fin c)
    (X : ∀ m, ChordSpace R (Skeleton.circles a) m) (Y : ∀ m, ChordSpace R (Skeleton.circles b) m) :
    unionSeries e X Y = unionSeries ((Equiv.sumComm (Fin b) (Fin a)).trans e) Y X := by
  funext m
  refine Finset.sum_nbij'
    (fun p => ⟨p.1.swap, by simpa [add_comm] using Finset.mem_antidiagonal.1 p.2⟩)
    (fun p => ⟨p.1.swap, by simpa [add_comm] using Finset.mem_antidiagonal.1 p.2⟩)
    (by simp) (by simp) (by simp) (by simp) fun p _ => ?_
  exact union_comm e _ _ _ _

/-- The union of series does not depend on the order of its parts. -/
theorem FramedChordSpace.unionSeries_comm (e : Fin a ⊕ Fin b ≃ Fin c)
    (X : ∀ m, FramedChordSpace R (Skeleton.circles a) m)
    (Y : ∀ m, FramedChordSpace R (Skeleton.circles b) m) :
    unionSeries e X Y = unionSeries ((Equiv.sumComm (Fin b) (Fin a)).trans e) Y X := by
  funext m
  refine Finset.sum_nbij'
    (fun p => ⟨p.1.swap, by simpa [add_comm] using Finset.mem_antidiagonal.1 p.2⟩)
    (fun p => ⟨p.1.swap, by simpa [add_comm] using Finset.mem_antidiagonal.1 p.2⟩)
    (by simp) (by simp) (by simp) (by simp) fun p _ => ?_
  exact union_comm e _ _ _ _

/-- Deframing commutes with the union of series. -/
theorem ChordSpace.deframeOnComponents_unionSeries (e : Fin a ⊕ Fin b ≃ Fin c)
    (X : ∀ m, ChordSpace R (Skeleton.circles a) m) (Y : ∀ m, ChordSpace R (Skeleton.circles b) m) :
    (fun m => deframeOnComponents (unionSeries e X Y m)) =
      FramedChordSpace.unionSeries e (fun m => deframeOnComponents (X m))
        fun m => deframeOnComponents (Y m) := by
  funext m
  simp only [unionSeries, FramedChordSpace.unionSeries, map_sum, deframeOnComponents_union]

/-- A series acting at a circle of the first part acts on that part. -/
theorem UnframedCircleSeries.connectSumAt_unionSeries_left (e : Fin a ⊕ Fin b ≃ Fin c) (s : Fin a)
    (z : UnframedCircleSeries R) (X : ∀ m, ChordSpace R (Skeleton.circles a) m)
    (Y : ∀ m, ChordSpace R (Skeleton.circles b) m) :
    connectSumAt (.inl (e (.inl s))) z (ChordSpace.unionSeries e X Y) =
      ChordSpace.unionSeries e (connectSumAt (.inl s) z X) Y := by
  funext m
  simp only [connectSumAt, ChordSpace.unionSeries, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨⟨(x.2.1.1 + x.1.1.2, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.1, x.1.1.2), by simp⟩⟩)
    (fun x => ⟨⟨(x.2.1.1 + x.1.1.2, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.1, x.1.1.2), by simp⟩⟩)
    (by simp) (by simp) ?_ ?_ fun x _ => ?_
  · rintro ⟨⟨⟨p, q⟩, h⟩, ⟨⟨i, j⟩, h'⟩⟩ -
    obtain rfl : i + j = p := Finset.mem_antidiagonal.1 h'
    rfl
  · rintro ⟨⟨⟨p, q⟩, h⟩, ⟨⟨i, j⟩, h'⟩⟩ -
    obtain rfl : i + j = p := Finset.mem_antidiagonal.1 h'
    rfl
  · exact (ChordSpace.union_connectSumAt_left e s _ _ _ _ _ _ _).symm

/-- A series acting at a circle of the first part acts on that part. -/
theorem CircleChordSeries.connectSumAt_unionSeries_left (e : Fin a ⊕ Fin b ≃ Fin c) (s : Fin a)
    (z : CircleChordSeries R) (X : ∀ m, FramedChordSpace R (Skeleton.circles a) m)
    (Y : ∀ m, FramedChordSpace R (Skeleton.circles b) m) :
    connectSumAt (.inl (e (.inl s))) z (FramedChordSpace.unionSeries e X Y) =
      FramedChordSpace.unionSeries e (connectSumAt (.inl s) z X) Y := by
  funext m
  simp only [connectSumAt, FramedChordSpace.unionSeries, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨⟨(x.2.1.1 + x.1.1.2, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.1, x.1.1.2), by simp⟩⟩)
    (fun x => ⟨⟨(x.2.1.1 + x.1.1.2, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.1, x.1.1.2), by simp⟩⟩)
    (by simp) (by simp) ?_ ?_ fun x _ => ?_
  · rintro ⟨⟨⟨p, q⟩, h⟩, ⟨⟨i, j⟩, h'⟩⟩ -
    obtain rfl : i + j = p := Finset.mem_antidiagonal.1 h'
    rfl
  · rintro ⟨⟨⟨p, q⟩, h⟩, ⟨⟨i, j⟩, h'⟩⟩ -
    obtain rfl : i + j = p := Finset.mem_antidiagonal.1 h'
    rfl
  · exact (FramedChordSpace.union_connectSumAt_left e s _ _ _ _ _ _ _).symm

/-- Series acting at all circles of a union act on the parts, for any action that does so at a
circle of the first part and does not see the order of the parts. -/
theorem foldr_union {A B C : Type*} (e : Fin a ⊕ Fin b ≃ Fin c) (u : A → B → C)
    (f : Fin c → C → C) (fl : Fin a → A → A) (fr : Fin b → B → B)
    (hl : ∀ s X Y, f (e (.inl s)) (u X Y) = u (fl s X) Y)
    (hr : ∀ s X Y, f (e (.inr s)) (u X Y) = u X (fr s Y))
    (hcomm : ∀ i j, i ≠ j → ∀ W, f j (f i W) = f i (f j W)) (X : A) (Y : B) :
    (List.finRange c).foldr f (u X Y) =
      u ((List.finRange a).foldr fl X) ((List.finRange b).foldr fr Y) := by
  have hperm : List.Perm ((List.finRange a).map (fun s => e (.inl s)) ++
      (List.finRange b).map fun s => e (.inr s)) (List.finRange c) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.2
      ⟨(List.nodup_finRange a).map (e.injective.comp Sum.inl_injective),
        (List.nodup_finRange b).map (e.injective.comp Sum.inr_injective),
        fun x hx y hy hxy => ?_⟩) (List.nodup_finRange c)).2 fun x => ?_
    · simp at hx hy
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := hy
      simp at hxy
    · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, iff_true]
      obtain ⟨s | s, rfl⟩ := e.surjective x
      exacts [.inl ⟨s, rfl⟩, .inr ⟨s, rfl⟩]
  rw [← hperm.foldr_eq' (fun i _ j _ W => by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · exact hcomm i j h W), List.foldr_append, List.foldr_map, List.foldr_map]
  have h₂ : ∀ l : List (Fin b), l.foldr (fun s W => f (e (.inr s)) W) (u X Y) =
      u X (l.foldr fr Y) := fun l => by
    induction l with
    | nil => rfl
    | cons s l ih => rw [List.foldr_cons, List.foldr_cons, ih, hr]
  rw [h₂]
  generalize (List.finRange b).foldr fr Y = Y'
  induction List.finRange a with
  | nil => rfl
  | cons s l ih => rw [List.foldr_cons, List.foldr_cons, ih, hl]

end Canon.FiniteType
