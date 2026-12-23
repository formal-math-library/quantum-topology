import Canon.Lemmas.WFoam.Numbering.Steady
import Canon.Lemmas.WFoam.ArrowCapWen

/-!
# Replacing a cap by a vertex with two caps

`WFoamB.Diagram.capSplit t c` replaces the cap `c` by a vertex of type `t`, numbered after all
others: the edge of the cap runs to its stem, and two edges leave it, the inner one for the cap
`c` and the outer one for a new cap, numbered after all others. It is the disjoint union with
the blank diagram `WFoamB.Diagram.splitPiece [] t` with the cap `c` and the stem of the new
vertex exchanged, so it commutes with the gluing of tangle ends, the reversal of edges, the
deletions and the unzips of edges between two vertices. The disc unzip of a capped edge is the
unzip, as an edge between two vertices, of the same edge after the cap is split.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- A vertex of type `t` whose inner edge, with word `u`, runs from it to its stem and whose
outer edge, with word `u`, runs from it to a cap. -/
def splitPiece (u : List Mark) (t : Bool) : Diagram σ :=
  mk 0 [t] 1 [(End.leg 0 1, u, End.leg 0 0), (End.leg 0 2, u, End.cap 0)] [] []

/-- The exchange of the cap `c` and the stem of the vertex `n`. -/
def capStemSwap (n c : ℕ) : Equiv.Perm End :=
  Equiv.swap (End.cap c) (End.leg n 0)

/-- The diagram in which the edge at the cap `c` runs to the stem of a new vertex of type `t`,
from which two edges with word `u` leave for the cap `c` and for a new cap. -/
def capSplitWith (u : List Mark) (t : Bool) (c : ℕ) (d : Diagram σ) : Diagram σ :=
  (juxt d (splitPiece u t)).mapEnds (capStemSwap d.vertices.length c)

/-- The diagram in which the cap `c` is split by a new vertex of type `t`. -/
def capSplit (t : Bool) (c : ℕ) (d : Diagram σ) : Diagram σ :=
  capSplitWith [] t c d

/-- The piece with bare edges is blank. -/
theorem isBlank_splitPiece (t : Bool) : (splitPiece [] t : Diagram Bool).IsBlank := by
  refine ⟨by cases t <;> decide, rfl, fun w hw => ?_⟩
  simp [splitPiece, words] at hw
  exact hw

/-- Exchanging two ends of the skeleton keeps a diagram valid. -/
theorem Valid.mapEnds_swap {d : Diagram σ} (hd : d.Valid) {x y : End}
    (hx : x ∈ d.skeletonEnds) (hy : y ∈ d.skeletonEnds) :
    (d.mapEnds (Equiv.swap x y)).Valid := by
  refine hd.mapEnds ((List.perm_ext_iff_of_nodup
    ((nodup_skeletonEnds d).map (Equiv.swap x y).injective) (nodup_skeletonEnds d)).2 fun e => ?_)
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  · intro he
    refine ⟨Equiv.swap x y e, ?_, Equiv.swap_apply_self x y e⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption

section Fixing

variable (n c : ℕ)

/-- The exchange of a cap and a stem keeps the tangle ends. -/
theorem capStemSwap_tangle (k : ℕ) : capStemSwap n c (End.tangle k) = End.tangle k :=
  Equiv.swap_apply_of_ne_of_ne (fun h => Sum.inl_ne_inr h) (fun h => Sum.inl_ne_inr h)

/-- The exchange of the cap `c` and a stem keeps the other caps. -/
theorem capStemSwap_cap {k : ℕ} (h : k ≠ c) : capStemSwap n c (End.cap k) = End.cap k :=
  Equiv.swap_apply_of_ne_of_ne (fun e => h (Sum.inr.inj (Sum.inr.inj e)))
    (fun e => leg_ne_cap _ _ _ e.symm)

/-- The exchange of a cap and the stem of the vertex `n` keeps the other legs. -/
theorem capStemSwap_leg {v : ℕ} {l : Leg} (h : ¬(v = n ∧ l = 0)) :
    capStemSwap n c (End.leg v l) = End.leg v l :=
  Equiv.swap_apply_of_ne_of_ne (leg_ne_cap _ _ _) fun e => h (leg_inj.1 e)

/-- The exchange of the cap `c` and the stem of `n`, at the cap. -/
theorem capStemSwap_left : capStemSwap n c (End.cap c) = End.leg n 0 := Equiv.swap_apply_left _ _

/-- The exchange of the cap `c` and the stem of `n`, at the stem. -/
theorem capStemSwap_right : capStemSwap n c (End.leg n 0) = End.cap c :=
  Equiv.swap_apply_right _ _

/-- An end other than a tangle end is exchanged with one of the same kind. -/
theorem capStemSwap_inr (r : (ℕ × Leg) ⊕ ℕ) : ∃ r', capStemSwap n c (Sum.inr r) = Sum.inr r' := by
  rcases r with ⟨v, l⟩ | k
  · by_cases h : v = n ∧ l = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, capStemSwap_right v c⟩
    · exact ⟨_, capStemSwap_leg n c h⟩
  · by_cases h : k = c
    · subst h
      exact ⟨_, capStemSwap_left n k⟩
    · exact ⟨_, capStemSwap_cap n c h⟩

/-- A renaming of tangle ends commutes with the exchange of a cap and a stem. -/
theorem map_comp_capStemSwap (t : ℕ → ℕ) :
    End.map t id id ∘ capStemSwap n c = capStemSwap n c ∘ End.map t id id := by
  funext ε
  have key : ∀ r : (ℕ × Leg) ⊕ ℕ, End.map t id id (Sum.inr r) = Sum.inr r := by
    rintro (⟨v, l⟩ | k) <;> rfl
  rcases ε with k | r
  · exact (congrArg (End.map t id id) (capStemSwap_tangle n c k)).trans
      (capStemSwap_tangle n c (t k)).symm
  · obtain ⟨r', hr⟩ := capStemSwap_inr n c r
    exact ((congrArg (End.map t id id) hr).trans (key r')).trans
      (hr.symm.trans (congrArg (capStemSwap n c) (key r).symm))

/-- The exchange of a cap and a stem keeps the directions of the tangle ends. -/
theorem isOut_tangle_capStemSwap (k : ℕ) (d : Diagram σ) :
    (d.mapEnds (capStemSwap n c)).isOut (End.tangle k) = d.isOut (End.tangle k) := by
  have := isOut_mapEnds (capStemSwap n c).injective (End.tangle k) d
  rwa [capStemSwap_tangle] at this

/-- The exchange of a cap and a stem commutes with the gluing of tangle ends. -/
theorem contract_capStemSwap (i j : ℕ) (d : Diagram σ) :
    contract i j (d.mapEnds (capStemSwap n c)) = (contract i j d).mapEnds (capStemSwap n c) := by
  have e : ∀ (t : ℕ → ℕ) (x : Diagram σ), (x.mapEnds (capStemSwap n c)).mapEnds (End.map t id id) =
      (x.mapEnds (End.map t id id)).mapEnds (capStemSwap n c) := fun t x => by
    rw [mapEnds_mapEnds, mapEnds_mapEnds, map_comp_capStemSwap]
  have hf : ∀ x : Diagram σ, fuse (End.tangle i) (x.mapEnds (capStemSwap n c)) =
      (fuse (End.tangle i) x).mapEnds (capStemSwap n c) := fun x => by
    conv_lhs => rw [← capStemSwap_tangle n c i, fuse_mapEnds (Equiv.injective _)]
  unfold contract
  rw [isOut_tangle_capStemSwap, isOut_tangle_capStemSwap]
  change (if i < d.ends ∧ j < d.ends ∧ i ≠ j ∧ d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
    then _ else _) = _
  split_ifs with hcond
  · dsimp only
    rw [e, hf, e]
    rfl
  · rfl

/-- The exchange of a cap and a stem commutes with the gluing of a list of pairs of tangle
ends. -/
theorem contractLast_capStemSwap (l : ℕ) : ∀ (m : ℕ) (d : Diagram σ),
    contractLast l m (d.mapEnds (capStemSwap n c)) =
      (contractLast l m d).mapEnds (capStemSwap n c)
  | 0, _ => rfl
  | m + 1, d => by
    change contractLast l m (contract _ _ _) = (contractLast l m (contract _ _ _)).mapEnds _
    rw [contract_capStemSwap, contractLast_capStemSwap l m]

/-- The exchange of a cap and a stem commutes with the deletion of a long strand. -/
theorem delete_capStemSwap (ε : End) (d : Diagram σ) :
    Diagram.delete (capStemSwap n c ε) (d.mapEnds (capStemSwap n c)) =
      (Diagram.delete ε d).mapEnds (capStemSwap n c) := by
  have hinj := (capStemSwap n c).injective
  unfold Diagram.delete
  rw [strandAt_mapEnds hinj]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    rcases s with ⟨a, w, b⟩
    rcases a with i | a
    · rcases b with j | b
      · have ea : capStemSwap n c (Sum.inl i) = End.tangle i := capStemSwap_tangle n c i
        have eb : capStemSwap n c (Sum.inl j) = End.tangle j := capStemSwap_tangle n c j
        simp only [Option.map_some]
        rw [ea, eb]
        change (if i < d.ends ∧ j < d.ends ∧ i ≠ j then _ else _) =
          mapEnds _ (if i < d.ends ∧ j < d.ends ∧ i ≠ j then _ else _)
        split_ifs with hcond
        · have h1 := List.map_erase (strandMap_injective hinj)
            (a := (End.tangle i, w, End.tangle j)) d.strands
          rw [capStemSwap_tangle, capStemSwap_tangle] at h1
          have e : (d.mapEnds (capStemSwap n c)).setStrands
              ((d.mapEnds (capStemSwap n c)).strands.erase (End.tangle i, w, End.tangle j)) =
              (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j))).mapEnds
                (capStemSwap n c) :=
            congrArg (fun S => Diagram.mk d.ends d.vertices d.caps S d.loops d.chords) h1.symm
          rw [e, removeChords_mapEnds, mapEnds_mapEnds, map_comp_capStemSwap, ← mapEnds_mapEnds]
          rfl
        · rfl
      · obtain ⟨b', hb'⟩ := capStemSwap_inr n c b
        have ea : capStemSwap n c (Sum.inl i) = End.tangle i := capStemSwap_tangle n c i
        simp only [Option.map_some]
        rw [ea, hb']
    · obtain ⟨a', ha'⟩ := capStemSwap_inr n c a
      simp only [Option.map_some]
      rw [ha']

end Fixing

end Diagram

/-- The unzip of the edge between the stems of `v` and `v'` commutes with a renaming `F` of the
ends that keeps the legs of these vertices, when `F'` does the same on the vertices that
remain. -/
theorem edgeUnzipFrom_mapEnds {d : Diagram Bool} (hd : d.HasSkeleton) {F F' : End → End}
    (hF : Function.Injective F) {v v' : ℕ} (hv : ∀ l, F (End.leg v l) = End.leg v l)
    (hv' : ∀ l, F (End.leg v' l) = End.leg v' l) (hu : EdgeUnzippable v v' d)
    (hE : ∀ ε : End, (∀ l, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) →
      End.map id (shiftDown [v, v']) id (F ε) = F' (End.map id (shiftDown [v, v']) id ε)) :
    edgeUnzipFrom v (d.mapEnds F) = (edgeUnzipFrom v d).mapEnds F' := by
  obtain ⟨hvv, ho1, ho2, hf1, hf2, w, hs, hpar⟩ := id hu
  have hfrom : ∀ (x : Diagram Bool) (u : ℕ), (∀ l, F (End.leg u l) = End.leg u l) → ∀ l,
      (x.mapEnds F).strandFrom (End.leg u l) =
        (x.strandFrom (End.leg u l)).map fun s => (F s.1, s.2.1, F s.2.2) := fun x u hu l => by
    conv_lhs => rw [← hu l, strandFrom_mapEnds hF]
  have hout : ∀ l, (d.mapEnds F).isOut (End.leg v l) = d.isOut (End.leg v l) := fun l => by
    conv_lhs => rw [← hv l, isOut_mapEnds hF]
  have hs' : (d.mapEnds F).strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) := by
    rw [hfrom d v hv, hs, Option.map_some, hv, hv']
  have hu' : EdgeUnzippable v v' (d.mapEnds F) := by
    refine ⟨hvv, (hout 1).trans ho1, (hout 2).trans ho2, ?_, ?_, w, hs', hpar⟩
    · rw [hfrom d v' hv', Option.isSome_map]; exact hf1
    · rw [hfrom d v' hv', Option.isSome_map]; exact hf2
  obtain ⟨X, hX⟩ : ∃ X, X = (doubled v w d).1 := ⟨_, rfl⟩
  have hdbl : doubled v w (d.mapEnds F) =
      (X.mapEnds F, (doubled v w d).2.1, (doubled v w d).2.2) := by
    rw [hX]
    unfold doubled
    dsimp only
    rw [chords_mapEnds, show (d.mapEnds F).vertices = d.vertices from rfl, bindMarks_mapEnds]
    rfl
  rw [edgeUnzipFrom_of hs' hu', edgeUnzipFrom_of hs hu, hdbl, ← compact_mapEnds]
  refine congrArg compact ?_
  dsimp only
  rw [← hX]
  have hXd : X.HasSkeleton := hX ▸ (hasSkeleton_doubled v w d).2 hd
  have x1 : X.isOut (End.leg v 1) = true := by rw [hX, isOut_doubled, ho1]
  have x2 : X.isOut (End.leg v 2) = true := by rw [hX, isOut_doubled, ho2]
  have x3 : (X.strandFrom (End.leg v' 1)).isSome := by
    rw [hX, strandFrom_doubled, Option.isSome_map]; exact hf1
  have x4 : (X.strandFrom (End.leg v' 2)).isSome := by
    rw [hX, strandFrom_doubled, Option.isSome_map]; exact hf2
  obtain ⟨w', hs₁⟩ : ∃ w', X.strandFrom (End.leg v 0) = some (End.leg v 0, w', End.leg v' 0) := by
    rw [hX, strandFrom_doubled, hs]
    exact ⟨_, rfl⟩
  have hs₁' : (X.mapEnds F).strandFrom (End.leg v 0) =
      some (End.leg v 0, w', End.leg v' 0) := by
    rw [hfrom X v hv, hs₁, Option.map_some, hv, hv']
  generalize (doubled v w d).2.1 = wi
  generalize (doubled v w d).2.2 = wo
  rw [edgeUnzipWith_of hs₁', edgeUnzipWith_of hs₁]
  have e1 : (X.mapEnds F).setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        (X.mapEnds F).strands.erase (End.leg v 0, w', End.leg v' 0)) =
      (X.setStrands ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) ::
        X.strands.erase (End.leg v 0, w', End.leg v' 0))).mapEnds F := by
    have := List.map_erase (strandMap_injective hF) (a := (End.leg v 0, w', End.leg v' 0))
      X.strands
    rw [hv, hv'] at this
    change Diagram.mk X.ends X.vertices X.caps (_ :: _ :: (X.strands.map _).erase _) X.loops
      X.chords = Diagram.mk X.ends X.vertices X.caps (List.map _ (_ :: _ :: _)) X.loops X.chords
    rw [List.map_cons, List.map_cons, this, hv, hv, hv', hv']
  rw [e1]
  obtain ⟨D, hD⟩ : ∃ D, D = X.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) :: X.strands.erase (End.leg v 0, w', End.leg v' 0)) :=
    ⟨_, rfl⟩
  have hfuse : ∀ (l : Leg) (Z : Diagram Bool),
      fuse (End.leg v l) (Z.mapEnds F) = (fuse (End.leg v l) Z).mapEnds F := fun l Z => by
    conv_lhs => rw [← hv l, fuse_mapEnds hF]
  have hfuse' : ∀ (l : Leg) (Z : Diagram Bool),
      fuse (End.leg v' l) (Z.mapEnds F) = (fuse (End.leg v' l) Z).mapEnds F := fun l Z => by
    conv_lhs => rw [← hv' l, fuse_mapEnds hF]
  rw [← hD]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [hfuse, hfuse', hfuse, hfuse', mapEnds_mapEnds]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = fuse (End.leg v' 2) (fuse (End.leg v 2)
      (fuse (End.leg v' 1) (fuse (End.leg v 1) D))) := ⟨_, rfl⟩
  rw [← hZ]
  have hne : ∀ e, (e ∈ Z.starts ∨ e ∈ Z.stops) → ∀ l : Leg, e ≠ End.leg v l ∧ e ≠ End.leg v' l :=
    fun e he l => edgeFused_ends_ne hXd hvv x1 x2 x3 x4 hs₁ wi wo
      (by
        rw [← hD]
        simp only [List.foldr_cons, List.foldr_nil]
        rw [← hZ]
        exact he) l
  refine eq_of_parts rfl rfl rfl ?_ rfl rfl
  change List.map _ Z.strands = List.map _ (List.map _ Z.strands)
  rw [List.map_map]
  refine List.map_congr_left fun s hsX => ?_
  have key : ∀ e, (∀ l : Leg, e ≠ End.leg v l ∧ e ≠ End.leg v' l) →
      (End.map id (shiftDown [v, v']) id ∘ F) e =
        F' (End.map id (shiftDown [v, v']) id e) := hE
  exact Prod.ext (key s.1 (hne _ (Or.inl (List.mem_map.2 ⟨s, hsX, rfl⟩))))
    (Prod.ext rfl (key s.2.2 (hne _ (Or.inr (List.mem_map.2 ⟨s, hsX, rfl⟩)))))

namespace Diagram

variable {d : Diagram Bool}

/-- The edges of a split diagram. -/
theorem strands_capSplitWith {u : List Mark} (hu : ∀ f, u.map (Mark.map f) = u) (t : Bool)
    {c : ℕ} (hc : c < d.caps) :
    (capSplitWith u t c d).strands =
      (d.strands.map fun s => (capStemSwap d.vertices.length c s.1, s.2.1,
        capStemSwap d.vertices.length c s.2.2)) ++
      [(End.leg d.vertices.length 1, u, End.cap c), (End.leg d.vertices.length 2, u,
        End.cap d.caps)] := by
  have e1 : capStemSwap d.vertices.length c (End.leg d.vertices.length 1) =
      End.leg d.vertices.length 1 :=
    Equiv.swap_apply_of_ne_of_ne (fun h => (leg_ne_cap _ _ _) h)
      (fun h => absurd (leg_inj.1 h).2 (by decide))
  have e2 : capStemSwap d.vertices.length c (End.leg d.vertices.length 2) =
      End.leg d.vertices.length 2 :=
    Equiv.swap_apply_of_ne_of_ne (fun h => (leg_ne_cap _ _ _) h)
      (fun h => absurd (leg_inj.1 h).2 (by decide))
  have e0 : capStemSwap d.vertices.length c (End.leg d.vertices.length 0) = End.cap c :=
    Equiv.swap_apply_right _ _
  have e3 : capStemSwap d.vertices.length c (End.cap d.caps) = End.cap d.caps :=
    Equiv.swap_apply_of_ne_of_ne (fun h => by cases h; omega) (fun h => leg_ne_cap _ _ _ h.symm)
  change List.map _ (d.strands ++ [(End.leg (0 + d.vertices.length) 1, u.map _,
      End.leg (0 + d.vertices.length) 0),
    (End.leg (0 + d.vertices.length) 2, u.map _, End.cap (0 + d.caps))]) = _
  rw [List.map_append, hu, Nat.zero_add, Nat.zero_add]
  simp only [List.map_cons, List.map_nil, e0, e1, e2, e3]

/-- The ends of a diagram other than the cap `c` keep their names when this cap is split. -/
theorem capStemSwap_of_mem {c : ℕ} {ε : End} (hε : ε ∈ d.skeletonEnds) (hne : ε ≠ End.cap c) :
    capStemSwap d.vertices.length c ε = ε :=
  Equiv.swap_apply_of_ne_of_ne hne fun h =>
    Nat.lt_irrefl _ (lt_of_leg_mem_skeletonEnds (h ▸ hε))

/-- Splitting a cap of a valid diagram gives a valid diagram. -/
theorem Valid.capSplit (hd : d.Valid) (t : Bool) {c : ℕ} (hc : c < d.caps) :
    (d.capSplit t c).Valid := by
  refine (hd.juxt (isBlank_splitPiece t).1).mapEnds_swap ?_ ?_
  · exact cap_mem_skeletonEnds.2 (Nat.lt_add_right _ hc)
  · refine leg_mem_skeletonEnds ?_ 0
    change d.vertices.length < (d.vertices ++ [t]).length
    rw [List.length_append]
    exact Nat.lt_add_of_pos_right Nat.one_pos

/-- Wenjugation of a split diagram. -/
theorem wenjugate_capSplit (t : Bool) (c : ℕ) (d : Diagram Bool) :
    wenjugate (d.capSplit t c) = (wenjugate d).capSplit (!t) c := by
  have e : wenjugate (splitPiece [] t : Diagram Bool) = splitPiece [] (!t) := by
    cases t <;> rfl
  have hl : (wenjugate d).vertices.length = d.vertices.length := List.length_map ..
  unfold capSplit capSplitWith
  rw [hl, ← e, ← wenjugate_juxt]
  rfl

/-- A cap of the right diagram of a disjoint union is split in the right diagram. -/
theorem capSplit_juxt_right {a : Diagram Bool} (ha : a.Valid) (b : Diagram Bool) (t : Bool)
    (k : ℕ) : (juxt a b).capSplit t (a.caps + k) = juxt a (b.capSplit t k) := by
  obtain ⟨R, hR⟩ : ∃ R : End → End,
      R = End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) := ⟨_, rfl⟩
  have hRi : Function.Injective R := by
    rw [hR]
    exact End.map_injective (add_left_injective _) (add_left_injective _) (add_left_injective _)
  have hcap : R (End.cap k) = End.cap (a.caps + k) := by
    rw [hR, Nat.add_comm a.caps k]; rfl
  have hleg : R (End.leg b.vertices.length 0) = End.leg (juxt a b).vertices.length 0 := by
    rw [hR]
    change End.leg (b.vertices.length + a.vertices.length) 0 =
      End.leg (a.vertices ++ b.vertices).length 0
    rw [List.length_append, Nat.add_comm]
  unfold capSplit capSplitWith
  rw [juxt_assoc]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = juxt b (splitPiece [] t) := ⟨_, rfl⟩
  rw [← hZ]
  refine eq_of_parts rfl rfl rfl ?_ rfl rfl
  change List.map _ (a.strands ++ Z.strands.map _) = a.strands ++ (Z.strands.map _).map _
  rw [List.map_append, List.map_map, List.map_map]
  refine congrArg₂ (· ++ ·) ?_ (List.map_congr_left fun s _ => ?_)
  · conv_rhs => rw [← List.map_id a.strands]
    refine List.map_congr_left fun s hs => ?_
    have key : ∀ ε ∈ a.skeletonEnds,
        capStemSwap (juxt a b).vertices.length (a.caps + k) ε = ε := fun ε hε => by
      unfold capStemSwap
      rw [← hcap, ← hleg]
      refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => ?_) <;>
        exact rightEnd_ne hε _ (hR ▸ h.symm)
    rw [key _ (ha.ends_mem hs).1, key _ (ha.ends_mem hs).2]
    rfl
  · have key : ∀ ε, capStemSwap (juxt a b).vertices.length (a.caps + k) (R ε) =
        R (capStemSwap b.vertices.length k ε) := fun ε => by
      unfold capStemSwap
      rw [← hcap, ← hleg, hRi.swap_apply]
    rw [hR] at key
    dsimp only [Function.comp_def]
    rw [key, key]

/-- The splitting of a cap commutes with the action of a wiring diagram. -/
theorem capSplit_rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    (t : Bool) (c : ℕ) :
    (rewire D d).capSplit t c = rewire D (d.capSplit t c) := by
  have hb : (d.capSplit t c).boundary = d.boundary := by
    refine List.map_congr_left fun i hi => ?_
    refine (isOut_tangle_capStemSwap _ c i _).trans ?_
    have hi : i < d.ends := List.mem_range.1 hi
    unfold isOut
    rw [strandInto_juxt_blank (isBlank_splitPiece t) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_range.2 hi))))]
  unfold rewire
  rw [hb]
  split_ifs with h
  · have e : juxt (ofWiring D) (d.capSplit t c) = (juxt (ofWiring D) d).capSplit t c := by
      rw [← capSplit_juxt_right (valid_ofWiring D) d t c]
      exact congrArg (fun k => (juxt (ofWiring D) d).capSplit t k) (Nat.zero_add c)
    rw [e]
    unfold capSplit capSplitWith
    have hv : (contractLast out.length ins.flatten.length (juxt (ofWiring D) d)).vertices =
        (juxt (ofWiring D) d).vertices :=
      (congrArg vertices (contractLast_setVertices out.length (juxt (ofWiring D) d).vertices
        ins.flatten.length (juxt (ofWiring D) d))).trans rfl
    refine Eq.trans ?_ (contractLast_capStemSwap (juxt (ofWiring D) d).vertices.length c _ _ _).symm
    rw [hv, contractLast_juxt_right _ _ (juxt (ofWiring D) d)]
    change out.length + 2 * ins.flatten.length ≤ (wireStops ins out).length + d.ends
    rw [← length_boundary d, h, length_wireStops]
    omega
  · rfl

/-- The splitting of a cap commutes with the reversal of an edge. -/
theorem capSplit_switchEdge (hd : d.Valid) {ε : End} (hε : ε ∈ d.skeletonEnds) (t : Bool)
    (c : ℕ) : (switchEdge ε d).capSplit t c =
      switchEdge (capStemSwap d.vertices.length c ε) (d.capSplit t c) := by
  unfold capSplit capSplitWith switchEdge
  rw [juxt_switch_blank (isBlank_splitPiece t) not hd hε,
    switch_mapEnds (Equiv.injective _)]
  have hv : (switch not ε d).vertices = d.vertices := (counts_switch not ε d).2.1
  rw [hv]

/-- The splitting of a cap commutes with the deletion of a long strand. -/
theorem capSplit_delete (hd : d.Valid) {ε : End} (hε : ε ∈ d.skeletonEnds) (t : Bool)
    (c : ℕ) : (Diagram.delete ε d).capSplit t c =
      Diagram.delete (capStemSwap d.vertices.length c ε) (d.capSplit t c) := by
  unfold capSplit capSplitWith
  rw [juxt_delete_blank (isBlank_splitPiece t) hd hε, vertices_delete]
  exact (delete_capStemSwap _ c _ _).symm

/-- The splitting of a cap commutes with the unzip of an edge between two vertices. -/
theorem capSplit_edgeUnzipFrom (hd : d.Valid) {v v' : ℕ} (hu : EdgeUnzippable v v' d)
    (t : Bool) (c : ℕ) :
    (edgeUnzipFrom v d).capSplit t c = edgeUnzipFrom v (d.capSplit t c) := by
  obtain ⟨hvv, -, -, -, -, w, hs, -⟩ := id hu
  have hsm := hd.ends_mem (List.mem_of_find?_eq_some hs)
  have hv := lt_of_leg_mem_skeletonEnds hsm.1
  have hv' := lt_of_leg_mem_skeletonEnds hsm.2
  have hb := isBlank_splitPiece (t := t)
  obtain ⟨-, -, -, -, a5⟩ := edgeUnzipFrom_spec hd.1 hu
  have hlen : (edgeUnzipFrom v d).vertices.length = d.vertices.length - 2 := by
    rw [a5, eraseIdx_max_min _ hvv, List.length_eraseIdx, List.length_eraseIdx, if_pos hv,
      if_pos (shiftDown_single_lt hv' hv hvv), Nat.sub_sub]
  unfold capSplit capSplitWith
  rw [juxt_edgeUnzipFrom_blank hb hd hv, hlen]
  have hne : ∀ u, u < d.vertices.length → ∀ l,
      capStemSwap d.vertices.length c (End.leg u l) = End.leg u l := fun u hu l =>
    capStemSwap_of_mem (leg_mem_skeletonEnds hu l) (leg_ne_cap _ _ _)
  refine (edgeUnzipFrom_mapEnds (hd.juxt hb.1).1 (Equiv.injective _) (hne v hv) (hne v' hv')
    ((edgeUnzippable_juxt_blank hb hv hv').2 hu) fun ε hεne => ?_).symm
  have hn : shiftDown [v, v'] d.vertices.length = d.vertices.length - 2 := by
    rw [shiftDown_pair, if_pos hv, if_pos hv']
  rcases ε with i | ⟨u, l⟩ | k
  · exact (congrArg (End.map id (shiftDown [v, v']) id) (capStemSwap_tangle _ c i)).trans
      (capStemSwap_tangle _ c i).symm
  · change End.map id (shiftDown [v, v']) id
        (capStemSwap d.vertices.length c (End.leg u l)) =
      capStemSwap (d.vertices.length - 2) c (End.leg (shiftDown [v, v'] u) l)
    by_cases h : u = d.vertices.length ∧ l = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [hn, capStemSwap_right, capStemSwap_right]
      rfl
    · rw [capStemSwap_leg _ _ h, capStemSwap_leg]
      · rfl
      · rintro ⟨e1, e2⟩
        have n1 : u ≠ v := fun hh => (hεne l).1 (by rw [hh]; rfl)
        have n2 : u ≠ v' := fun hh => (hεne l).2 (by rw [hh]; rfl)
        rw [shiftDown_pair] at e1
        exact h ⟨by split_ifs at e1 <;> omega, e2⟩
  · change End.map id (shiftDown [v, v']) id (capStemSwap d.vertices.length c (End.cap k)) =
      capStemSwap (d.vertices.length - 2) c (End.cap k)
    by_cases h : k = c
    · rw [h, capStemSwap_left, capStemSwap_left]
      exact congrArg (fun n => End.leg n 0) hn
    · rw [capStemSwap_cap _ _ h, capStemSwap_cap _ _ h]
      rfl

end Diagram

end WFoamB
