import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Rows
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.SortedTraced
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Word

/-!
# The chain-mail word traced

A link that runs along the strands of the picture and has no other points in their three bands of
height is a link of which the chain-mail word is a diagram, once the row of blocks below is
traced.

## Main results

* `Canon.ChainMail.traced_caps`: the meridians and caps of all triangles;
* `Canon.ChainMail.isProjectionOf_word`.
-/

noncomputable section

namespace Canon.ChainMail

open Set SlicedTangle

attribute [local instance high] instBEqOfDecidableEq

universe v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V) {κ : Type v}
  (ec : T.Simplex 1 → κ) (dc : T.Simplex 2 → κ)

/-- The end of the strand `m` of the bundle at a side. -/
def sideEnd (a : (T.Simplex 2 × Bool) × Fin 3) : TangleEnd κ :=
  if a.1.2 then ![(ec (a.1.1.edge 1 2 (by decide)), true), (ec (a.1.1.edge 0 1 (by decide)), true),
    (ec (a.1.1.edge 0 2 (by decide)), false)] a.2
  else ![(ec (a.1.1.edge 0 2 (by decide)), true), (ec (a.1.1.edge 0 1 (by decide)), false),
    (ec (a.1.1.edge 1 2 (by decide)), false)] a.2

theorem sideEnds_eq (x : T.Simplex 2 × Bool) :
    sideEnds T ec x = List.ofFn fun m => sideEnd T ec (x, m) := by
  obtain ⟨s, b⟩ := x
  cases b <;> rfl

theorem sideEnd_snd (a : (T.Simplex 2 × Bool) × Fin 3) :
    (sideEnd T ec a).2 = strandForward a.1.2 a.2 := by
  obtain ⟨⟨s, b⟩, m⟩ := a
  cases b <;> fin_cases m <;> rfl

variable {T} {K : Link}

variable
  (hleg : ∀ (x : T.Simplex 2 × Bool) m, K.Follows (strandForward x.2 m)
    (legStrand strandDisc (blockRow T) (capRow T) x m) (legInterval (blockRow T) (capRow T) x m))
  (harch : ∀ (s : T.Simplex 2) m, K.Follows (strandForward true m)
    (archStrand strandDisc (capRow T) (s, true) m) (Ioo (-3 / 2) (3 / 2)))
  (hmer : ∀ s : T.Simplex 2,
    K.Follows false (pairMeridian (capRow T) ((capRow T).idxOf (s, true))) univ)
  (hmid : ∀ q ∈ K.image, 25 ≤ (groundPoint q).2 → (groundPoint q).2 ≤ stepStart (capRow T).length →
    ∃ a : (T.Simplex 2 × Bool) × Fin 3,
      q = legStrand strandDisc (blockRow T) (capRow T) a.1 a.2 (groundPoint q).2)
  (hhigh : ∀ q ∈ K.image, stepStart (capRow T).length ≤ (groundPoint q).2 →
    (∃ s m t, q = archStrand strandDisc (capRow T) (s, true) m t) ∨
      ∃ s θ, q = pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ)

include hmid in
theorem exists_eq_legStrand_row (q : E) (hq : q ∈ K.image) (h₀ : 25 ≤ (groundPoint q).2)
    (h₁ : (groundPoint q).2 ≤ stepStart (capRow T).length) :
    ∃ a : (T.Simplex 2 × Bool) × Fin 3, a.1 ∈ blockRow T ∧
      q = legStrand strandDisc (blockRow T) (capRow T) a.1 a.2 (groundPoint q).2 := by
  obtain ⟨a, ha⟩ := hmid q hq h₀ h₁
  exact ⟨a, mem_blockRow _, ha⟩

include hleg in
theorem follows_legStrand_span (x : T.Simplex 2 × Bool) (m : Fin 3) :
    K.Follows (strandForward x.2 m) (legStrand strandDisc (blockRow T) (capRow T) x m)
      (Ico 25 (archHeight (capRow T) - archRadius ((capRow T).idxOf x) (strandDisc m).1)) :=
  (hleg x m).mono fun h hh =>
    ⟨by linarith [(legHeight_one_mem (holeOf (blockRow T) x) (abs_strandDisc_fst_le m)).2, hh.1],
      hh.2⟩

include hhigh in
theorem exists_pair_of_high (q : E) (hq : q ∈ K.image)
    (hh : stepStart (capRow T).length ≤ (groundPoint q).2) :
    ∃ x ∈ blockRow T, (capRow T).idxOf x % 2 = 0 ∧
      ((∃ m t, q = archStrand strandDisc (capRow T) x m t) ∨
        ∃ θ, q = pairMeridian (capRow T) ((capRow T).idxOf x) θ) := by
  rcases hhigh q hq hh with ⟨s, m, t, h⟩ | ⟨s, θ, h⟩
  · exact ⟨(s, true), mem_blockRow _, (idxOf_capRow s).1, .inl ⟨m, t, h⟩⟩
  · exact ⟨(s, true), mem_blockRow _, (idxOf_capRow s).1, .inr ⟨θ, h⟩⟩

include hleg harch hmer hmid hhigh

/-- **The meridians and caps of a list of triangles are traced.** -/
theorem traced_caps : ∀ ts : List (T.Simplex 2),
    Traced K (caps (Coupon := NoCoupon κ) T ec dc ts).slices
      ((rowStrands (ts.flatMap (triangleSides T))).map
        (linePoint strandDisc (blockRow T) (capRow T) (capRow T).length)) []
      (ts.flatMap fun s => pairCrossings strandDisc (blockRow T) (capRow T) (s, true))
  | [] => .nil _
  | s :: ts => by
    have hp := blockRow_perm_capRow T
    have hn := capRow_nodup (T := T)
    have hfib := exists_eq_legStrand_of_mid (exists_eq_legStrand_row hmid)
    have hpair := traced_pair isStrandPlacement_strandDisc hp hn (exists_pair_of_high hhigh)
      hfib (x := (s, true)) (y := (s, false)) (mem_capRow _) (mem_capRow _)
      (idxOf_capRow s).1 (idxOf_capRow s).2 (follows_legStrand_span hleg (s, true))
      (follows_legStrand_span hleg (s, false))
      (fun m => show strandForward false m.rev = !strandForward true m by revert m; decide)
      (harch s) ((hmer s).comp_neg.mono fun _ _ => trivial)
      (e := fun m => sideEnd T ec ((s, true), m)) (fun m => sideEnd_snd T ec _) (dc s)
    change Traced K ((meridian (Coupon := NoCoupon κ) (bundle (ec (s.edge 1 2 (by decide)))
        (ec (s.edge 0 2 (by decide))) (ec (s.edge 0 1 (by decide)))) (dc s)).slices.map
          (Slice.whisker · [] (dualBundle (ec (s.edge 1 2 (by decide)))
            (ec (s.edge 0 2 (by decide))) (ec (s.edge 0 1 (by decide))))) ++
        (bundleCaps (ec (s.edge 1 2 (by decide))) (ec (s.edge 0 2 (by decide)))
          (ec (s.edge 0 1 (by decide)))).slices) _ _ _ at hpair
    have hw := hpair.whisker (l := []) (Pl := [])
      (r := (ts.flatMap (triangleSides T)).flatMap (sideEnds T ec))
      (Pr := (rowStrands (ts.flatMap (triangleSides T))).map
        (linePoint strandDisc (blockRow T) (capRow T) (capRow T).length)) rfl
      (by rw [← map_rowStrands (sideEnds_eq T ec), List.length_map, List.length_map]) (by simp)
      fun p hp' => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp'
        exact isSimplePoint_linePoint isStrandPlacement_strandDisc hp hn hfib le_rfl
          (mem_blockRow _)
    have := hw.append (R := []) (by simpa using traced_caps ts)
    simpa [caps, SlicedTangle.tensor, triangleCaps, triangleSides, sideEnds, rowStrands,
      SlicedTangle.copy, SlicedTangle.comp, whiskerRight, whiskerLeft] using this

/-- **The chain-mail word is a diagram of the picture link.** -/
theorem isProjectionOf_word (himm : ∀ i t, deriv (K.shadow i) t ≠ 0)
    (hex : ∀ i, ∃ u, K.IsDoublePoint (i, u)) {Xb : List (E × E)}
    (hblocks : Traced K (blocks (Coupon := NoCoupon κ) T ec Finset.univ.toList).slices []
      ((rowStrands (blockRow T)).map (linePoint strandDisc (blockRow T) (capRow T) 0)) Xb)
    (hlow : ∀ q ∈ K.image, (groundPoint q).2 < 25 → ¬K.IsSimplePoint q →
      ∃ z ∈ Xb, q = z.1 ∨ q = z.2)
    (hXb : (Xb.map fun z => groundPoint z.1).Nodup ∧ ∀ z ∈ Xb, (groundPoint z.1).2 < 25) :
    (word (Coupon := NoCoupon κ) T ec dc).linkDiagram.IsProjectionOf K := by
  refine isProjectionOf_of_sorted isStrandPlacement_strandDisc (blockRow_perm_capRow T)
    (capRow_nodup (T := T)) (e := sideEnd T ec) (sideEnds_eq T ec)
    (fun a _ => sideEnd_snd T ec a ▸ follows_legStrand_span hleg a.1 a.2)
    (exists_eq_legStrand_row hmid) (exists_pair_of_high hhigh) (word T ec dc) rfl hblocks
    (xs := (Finset.univ : Finset (T.Simplex 2)).toList.map fun s => (s, true)) ?_
    ((Finset.nodup_toList _).map fun a b e => congrArg Prod.fst e) (fun x _ => mem_capRow x)
    ?_ hlow hXb himm hex
  · rw [List.flatMap_map]
    exact traced_caps ec dc hleg harch hmer hmid hhigh Finset.univ.toList
  · rintro ⟨s, _ | _⟩ - hx
    · obtain ⟨h₀, h₁⟩ := idxOf_capRow (T := T) s
      omega
    · exact List.mem_map.2 ⟨s, by simp, rfl⟩

end Canon.ChainMail
