import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixCycles
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixReduction
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Counting the matchings that close two states with the most cycles

A matching of each row gives the most cycles with two states, with the same matching at both ends
of each edge, exactly when it splits into reductions of both states to a common smaller state. The
matrix of these counts is therefore `C * Cᵀ` with `C` unitriangular in the total colour, and has
determinant one.
-/

noncomputable section

namespace Canon

open Function PlanarMatching Sum

/-- A family of monotone maps of blocks gives a monotone map of the concatenated rows. -/
theorem strictMono_finSigmaFinEquiv_map {d : ℕ} {a b : Fin d → ℕ} {f : ∀ i, Fin (a i) → Fin (b i)}
    (hf : ∀ i, StrictMono (f i)) :
    StrictMono fun x : Fin (∑ i, a i) =>
      finSigmaFinEquiv (Sigma.map id f (finSigmaFinEquiv.symm x)) := by
  classical
  let F : (Fin d → ℕ) → Fin d → ℕ := fun n i => ∑ j ∈ Finset.univ.filter (· < i), n j
  have hval : ∀ (n : Fin d → ℕ) (i : Fin d) (l : Fin (n i)),
      (finSigmaFinEquiv ⟨i, l⟩ : ℕ) = F n i + l := fun n i l => by
    rw [finSigmaFinEquiv_apply, Nat.add_right_cancel_iff]
    refine Finset.sum_nbij (Fin.castLE i.isLt.le)
      (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩)
      (fun j _ j' _ h => Fin.castLE_injective _ h) ?_ fun j _ => rfl
    intro j hj
    exact ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hlt : ∀ (n : Fin d → ℕ) {i i' : Fin d} (l : Fin (n i)) (l' : Fin (n i')), i < i' →
      (finSigmaFinEquiv ⟨i, l⟩ : ℕ) < finSigmaFinEquiv (n := n) ⟨i', l'⟩ := fun n i i' l l' h => by
    rw [hval, hval]
    have : F n i + n i ≤ F n i' := by
      simp only [F]
      rw [add_comm, ← Finset.sum_insert (s := Finset.univ.filter (· < i)) (a := i) (by simp)]
      refine Finset.sum_le_sum_of_subset fun j hj => ?_
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj
      exacts [h, hj.trans h]
    omega
  intro x y hxy
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨i', l'⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  simp only [Equiv.symm_apply_apply]
  rcases lt_trichotomy i i' with h | rfl | h
  · exact hlt b _ _ h
  · have := hf i (a := l) (b := l') (by
      rw [Fin.lt_def, hval, hval] at hxy
      exact Fin.lt_def.2 (by omega))
    rw [Fin.lt_def] at this ⊢
    rw [Sigma.map_mk, Sigma.map_mk, hval, hval]
    simp only [id]
    omega
  · exact absurd hxy (not_lt.2 (le_of_lt (hlt a l' l h)))

namespace TL

variable {V E : Type*} {endPoint : E × Bool → V} {deg : V → ℕ}
  {ports : ∀ v, Fin (deg v) ≃ {x : E × Bool // endPoint x = v}} {N : ℕ}
  {s t : GraphState endPoint ports N}

/-- A strand end given by its vertex, port and place. -/
theorem strandEndEquiv_finSigmaFinEquiv (s : GraphState endPoint ports N) (v : V) (i : Fin (deg v))
    (l : Fin (s.1 (ports v i).1.1 : ℕ)) :
    strandEndEquiv s ⟨v, finSigmaFinEquiv ⟨i, l⟩⟩ = ⟨(ports v i).1, l⟩ :=
  congrArg (fun z : Σ i : Fin (deg v), Fin (s.1 (ports v i).1.1 : ℕ) =>
      (⟨(ports v z.1).1, z.2⟩ : StrandEnd s))
    ((finSigmaFinEquiv (n := fun i => (s.1 (ports v i).1.1 : ℕ))).symm_apply_apply ⟨i, l⟩)

/-- Passing between the order round the vertices and the order along the edges. -/
def flipEnd {f : E × Bool → ℕ} (z : Σ x, Fin (f x)) : Σ x, Fin (f x) :=
  ⟨z.1, flipPerm z.1.2 _ z.2⟩

/-- Flipping twice changes nothing. -/
theorem flipEnd_flipEnd {f : E × Bool → ℕ} (z : Σ x, Fin (f x)) :
    flipEnd (flipEnd z) = z :=
  congrArg (Sigma.mk z.1) (flipPerm_flipPerm z.1.2 z.2)

/-- The arcs of a state, the strands at both ends of an edge counted alike. -/
def slabArc (s : GraphState endPoint ports N) : StrandEnd s → StrandEnd s :=
  flipEnd ∘ stateArc s ∘ flipEnd

/-- The arcs in the order along the edges form an involution. -/
theorem slabArc_involutive (s : GraphState endPoint ports N) : Involutive (slabArc s) := fun z => by
  simp [slabArc, flipEnd_flipEnd, stateArc_involutive s _]

/-- States of one colouring with the same arcs are equal. -/
theorem graphState_ext {c : E → Fin (N + 1)}
    {D D' : ∀ v, NoReturnMatching fun i => (c (ports v i).1.1 : ℕ)}
    (h : slabArc (endPoint := endPoint) (ports := ports) ⟨c, D⟩ = slabArc ⟨c, D'⟩) : D = D' := by
  refine funext fun v => Subtype.ext (rowMap_injective (funext fun i => ?_))
  have h' := congrArg flipEnd (congrFun h (flipEnd
    (strandEndEquiv (endPoint := endPoint) (ports := ports) ⟨c, D⟩ ⟨v, i⟩)))
  simp only [slabArc, comp_apply, flipEnd_flipEnd, stateArc_strandEndEquiv] at h'
  exact eq_of_heq (Sigma.mk.inj ((strandEndEquiv ⟨c, D⟩).injective
    (h'.trans (stateArc_strandEndEquiv ⟨c, D'⟩ v i)))).2

/-- The strand ends of both states in the rows, in the order along the edges. -/
def slabRow (s t : GraphState endPoint ports N) (z : StrandEnd t ⊕ StrandEnd s) : RowPoint s t :=
  rowPointEquiv s t (z.map flipEnd flipEnd)

/-- A strand end of the lower state in the order along the edge. -/
theorem slabRow_inl (z : StrandEnd t) :
    slabRow s t (inl z) = ⟨z.1, blockRow _ _ (inl z.2)⟩ := by
  obtain ⟨⟨e, η⟩, i⟩ := z
  cases η <;>
    simp [slabRow, rowPointEquiv_inl, flipEnd, rowPlace, blockRow, flipPerm]

/-- A strand end of the upper state in the order along the edge. -/
theorem slabRow_inr (z : StrandEnd s) :
    slabRow s t (inr z) = ⟨z.1, blockRow _ _ (inr z.2)⟩ := by
  obtain ⟨⟨e, η⟩, i⟩ := z
  cases η <;>
    simp [slabRow, rowPointEquiv_inr, flipEnd, rowPlace, blockRow, flipPerm]

/-- Every point of a row is a strand end of one of the states. -/
theorem slabRow_surjective (s t : GraphState endPoint ports N) : Surjective (slabRow s t) :=
  fun p => by
    obtain ⟨z, rfl⟩ := (rowPointEquiv s t).surjective p
    rcases z with z | z
    exacts [⟨inl (flipEnd z), by simp [slabRow, flipEnd_flipEnd]⟩,
      ⟨inr (flipEnd z), by simp [slabRow, flipEnd_flipEnd]⟩]

/-- The strand ends of both states are different points. -/
theorem slabRow_injective (s t : GraphState endPoint ports N) : Injective (slabRow s t) :=
  (rowPointEquiv s t).injective.comp
    ((Injective.sumMap (f := flipEnd) (g := flipEnd)) (Involutive.injective flipEnd_flipEnd)
      (Involutive.injective flipEnd_flipEnd))

/-- The arcs at the vertices in the order along the edges. -/
theorem vertexArc_slabRow (z : StrandEnd t ⊕ StrandEnd s) :
    vertexArc s t (slabRow s t z) = slabRow s t (z.map (slabArc t) (slabArc s)) := by
  rw [slabRow, slabRow, vertexArc_rowPointEquiv]
  rcases z with z | z <;> simp [slabArc, flipEnd_flipEnd]

/-- The kept strand ends of a family of reductions. -/
def keptEnd {c k : E → ℕ} (R : ∀ e, BlockReduction (c e) (k e))
    (z : Σ x : E × Bool, Fin (k x.1)) : Σ x : E × Bool, Fin (c x.1) :=
  ⟨z.1, (R z.1.1).kept z.2⟩

/-- The partners of strand ends in a family of reductions. -/
def pairEnd {c k : E → ℕ} (R : ∀ e, BlockReduction (c e) (k e))
    (z : Σ x : E × Bool, Fin (c x.1)) : Σ x : E × Bool, Fin (c x.1) :=
  ⟨z.1, (R z.1.1).pair z.2⟩

/-- The kept strand ends are different. -/
theorem keptEnd_injective {c k : E → ℕ} (R : ∀ e, BlockReduction (c e) (k e)) :
    Injective (keptEnd R) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  obtain rfl : x = y := congrArg Sigma.fst h
  exact congrArg (Sigma.mk x) ((R x.1).kept_strictMono.injective (eq_of_heq (Sigma.mk.inj h).2))

/-- A strand end is its own partner if and only if it is kept. -/
theorem pairEnd_eq_self_iff {c k : E → ℕ} (R : ∀ e, BlockReduction (c e) (k e))
    (z : Σ x : E × Bool, Fin (c x.1)) : pairEnd R z = z ↔ ∃ u, keptEnd R u = z := by
  obtain ⟨x, i⟩ := z
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := ((R x.1).pair_eq_self_iff i).1 (eq_of_heq (Sigma.mk.inj h).2)
    exact ⟨⟨x, j⟩, by rw [keptEnd, hj]⟩
  · rintro ⟨⟨y, j⟩, h⟩
    obtain rfl : y = x := congrArg Sigma.fst h
    simp only [keptEnd, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    rw [pairEnd, ← h, BlockReduction.pair_kept]

/-- A reduction of the state `t` to the state `x`: reductions of the strands on every edge under
which the arcs of `t` restrict to those of `x` and commute with the pairings. -/
structure StateReduction (t x : GraphState endPoint ports N) where
  /-- The reduction on an edge. -/
  band : ∀ e, BlockReduction (t.1 e : ℕ) (x.1 e : ℕ)
  slabArc_kept : ∀ z, slabArc t (keptEnd band z) = keptEnd band (slabArc x z)
  slabArc_pair : ∀ z, slabArc t (pairEnd band z) = pairEnd band (slabArc t z)

/-- A state reduction is determined by its reductions on the edges. -/
theorem stateReduction_ext {x : GraphState endPoint ports N} {R R' : StateReduction t x}
    (h : R.band = R'.band) : R = R' := by
  cases R; cases R'; cases h; rfl

instance [Finite E] {x : GraphState endPoint ports N} : Finite (StateReduction t x) :=
  Finite.of_injective (fun R => R.band) fun _ _ h => stateReduction_ext h

/-- A reduction does not raise a colour. -/
theorem StateReduction.colour_le {x : GraphState endPoint ports N} (R : StateReduction t x)
    (e : E) : (x.1 e : ℕ) ≤ t.1 e :=
  (R.band e).le

/-- A reduction that keeps all colours is trivial. -/
theorem StateReduction.eq_of_colour_eq {x : GraphState endPoint ports N} (R : StateReduction t x)
    (h : x.1 = t.1) :
    x = t ∧ ∀ R' : StateReduction t x, R' = R := by
  obtain ⟨c, D⟩ := x
  obtain ⟨c', D'⟩ := t
  subst h
  refine ⟨congrArg _ (graphState_ext ?_), fun R' => stateReduction_ext (funext fun e =>
    BlockReduction.ext
      ((R'.band e).kept_eq_id.2.trans (R.band e).kept_eq_id.2.symm)
      ((R'.band e).kept_eq_id.1.trans (R.band e).kept_eq_id.1.symm))⟩
  have hid : ∀ z, keptEnd R.band z = z := fun z => by
    rw [keptEnd]
    exact congrArg (Sigma.mk z.1) (congrFun (R.band z.1.1).kept_eq_id.1 z.2)
  refine funext fun z => ?_
  have := R.slabArc_kept z
  rw [hid, hid] at this
  exact this.symm

/-- A state reduces to itself by keeping every strand. -/
def StateReduction.refl (t : GraphState endPoint ports N) : StateReduction t t where
  band _ := BlockReduction.refl _
  slabArc_kept _ := rfl
  slabArc_pair _ := rfl

section Split

variable {k : E → ℕ} {R : ∀ e, BlockReduction (t.1 e : ℕ) (k e)}
  {S : ∀ e, BlockReduction (s.1 e : ℕ) (k e)} {m : ∀ e, PlanarMatching 0 (rowSize s t e)}

/-- The matchings of the rows at the kept strands of the lower state. -/
theorem bandArc_keptEnd_inl (h : ∀ e, Glues (R e) (S e) (m e))
    (u : Σ x : E × Bool, Fin (k x.1)) :
    bandArc s t m m (slabRow s t (inl (keptEnd R u))) = slabRow s t (inr (keptEnd S u)) := by
  rw [slabRow_inl, slabRow_inr, bandArc, Bool.cond_self]
  exact congrArg (Sigma.mk u.1) ((h u.1.1).rowMap_kept u.2)

/-- The matchings of the rows at the kept strands of the upper state. -/
theorem bandArc_keptEnd_inr (h : ∀ e, Glues (R e) (S e) (m e))
    (u : Σ x : E × Bool, Fin (k x.1)) :
    bandArc s t m m (slabRow s t (inr (keptEnd S u))) = slabRow s t (inl (keptEnd R u)) := by
  rw [slabRow_inl, slabRow_inr, bandArc, Bool.cond_self]
  exact congrArg (Sigma.mk u.1) ((h u.1.1).rowMap_kept' u.2)

/-- The matchings of the rows at the other strands of the lower state. -/
theorem bandArc_pairEnd_inl (h : ∀ e, Glues (R e) (S e) (m e)) (z : StrandEnd t)
    (hz : pairEnd R z ≠ z) :
    bandArc s t m m (slabRow s t (inl z)) = slabRow s t (inl (pairEnd R z)) := by
  rw [slabRow_inl, slabRow_inl, bandArc, Bool.cond_self]
  exact congrArg (Sigma.mk z.1)
    ((h z.1.1).rowMap_left z.2 fun e => hz (congrArg (Sigma.mk z.1) e))

/-- The matchings of the rows at the other strands of the upper state. -/
theorem bandArc_pairEnd_inr (h : ∀ e, Glues (R e) (S e) (m e)) (z : StrandEnd s)
    (hz : pairEnd S z ≠ z) :
    bandArc s t m m (slabRow s t (inr z)) = slabRow s t (inr (pairEnd S z)) := by
  rw [slabRow_inr, slabRow_inr, bandArc, Bool.cond_self]
  exact congrArg (Sigma.mk z.1)
    ((h z.1.1).rowMap_right z.2 fun e => hz (congrArg (Sigma.mk z.1) e))

end Split

/-- Matchings glued from two reductions to one state commute with the arcs at the vertices. -/
theorem commute_of_glues {x : GraphState endPoint ports N} (R : StateReduction t x)
    (S : StateReduction s x) {m : ∀ e, PlanarMatching 0 (rowSize s t e)}
    (h : ∀ e, Glues (R.band e) (S.band e) (m e)) (p : RowPoint s t) :
    vertexArc s t (bandArc s t m m p) = bandArc s t m m (vertexArc s t p) := by
  obtain ⟨z, rfl⟩ := slabRow_surjective s t p
  rcases z with z | z
  · by_cases hz : pairEnd R.band z = z
    · obtain ⟨u, rfl⟩ := (pairEnd_eq_self_iff R.band z).1 hz
      rw [bandArc_keptEnd_inl h, vertexArc_slabRow, vertexArc_slabRow, Sum.map_inr, Sum.map_inl,
        S.slabArc_kept, R.slabArc_kept, bandArc_keptEnd_inl h]
    · rw [bandArc_pairEnd_inl h z hz, vertexArc_slabRow, vertexArc_slabRow, Sum.map_inl,
        Sum.map_inl, R.slabArc_pair, bandArc_pairEnd_inl h]
      exact fun e => hz ((slabArc_involutive t).injective ((R.slabArc_pair z).trans e))
  · by_cases hz : pairEnd S.band z = z
    · obtain ⟨u, rfl⟩ := (pairEnd_eq_self_iff S.band z).1 hz
      rw [bandArc_keptEnd_inr h, vertexArc_slabRow, vertexArc_slabRow, Sum.map_inr, Sum.map_inl,
        S.slabArc_kept, R.slabArc_kept, bandArc_keptEnd_inr h]
    · rw [bandArc_pairEnd_inr h z hz, vertexArc_slabRow, vertexArc_slabRow, Sum.map_inr,
        Sum.map_inr, S.slabArc_pair, bandArc_pairEnd_inr h]
      exact fun e => hz ((slabArc_involutive s).injective ((S.slabArc_pair z).trans e))

/-- Strands kept invariantly by the arcs of a state make up a state. -/
theorem exists_restricted_state (t : GraphState endPoint ports N) (c : E → Fin (N + 1))
    (R : ∀ e, BlockReduction (t.1 e : ℕ) (c e : ℕ))
    (h : ∀ u, ∃ u', slabArc t (keptEnd R u) = keptEnd R u') :
    ∃ D : ∀ v, NoReturnMatching fun i => (c (ports v i).1.1 : ℕ),
      ∀ z, slabArc t (keptEnd R z) =
        keptEnd R (slabArc (endPoint := endPoint) (ports := ports) ⟨c, D⟩ z) := by
  let κ : ∀ x : E × Bool, Fin (c x.1 : ℕ) → Fin (t.1 x.1 : ℕ) := fun x l =>
    flipPerm x.2 _ ((R x.1).kept (flipPerm x.2 _ l))
  have hκ : ∀ x, StrictMono (κ x) := by
    rintro ⟨e, η⟩ l l' hl
    cases η
    · exact (R e).kept_strictMono hl
    · exact Fin.rev_lt_rev.2 ((R e).kept_strictMono (Fin.rev_lt_rev.2 hl))
  let inPort : (Σ x : E × Bool, Fin (c x.1 : ℕ)) → StrandEnd t := fun u => ⟨u.1, κ u.1 u.2⟩
  have hnat : ∀ u, flipEnd (inPort u) = keptEnd R (flipEnd u) := fun u => by
    simp [inPort, κ, flipEnd, keptEnd, flipPerm_flipPerm]
  have hinv : ∀ u, ∃ u', stateArc t (inPort u) = inPort u' := fun u => by
    obtain ⟨u', hu'⟩ := h (flipEnd u)
    refine ⟨flipEnd u', ?_⟩
    have h₁ := congrArg flipEnd hu'
    rw [← hnat] at h₁
    simp only [slabArc, comp_apply, flipEnd_flipEnd] at h₁
    rw [h₁, ← flipEnd_flipEnd (inPort (flipEnd u')), hnat, flipEnd_flipEnd]
  let ι : ∀ v, Fin (∑ i, (c (ports v i).1.1 : ℕ)) → Fin (∑ i, (t.1 (ports v i).1.1 : ℕ)) :=
    fun v l => finSigmaFinEquiv (Sigma.map id (fun i => κ (ports v i).1) (finSigmaFinEquiv.symm l))
  have hι : ∀ v, StrictMono (ι v) := fun v =>
    strictMono_finSigmaFinEquiv_map fun i => hκ (ports v i).1
  have hιse : ∀ v i (l : Fin (c (ports v i).1.1 : ℕ)),
      strandEndEquiv t ⟨v, ι v (finSigmaFinEquiv ⟨i, l⟩)⟩ = inPort ⟨(ports v i).1, l⟩ :=
    fun v i l => by
      simp only [ι, Equiv.symm_apply_apply]
      exact strandEndEquiv_finSigmaFinEquiv t v i _
  have hD : ∀ v, ∃ D : NoReturnMatching fun i => (c (ports v i).1.1 : ℕ),
      ∀ l, rowMap (t.2 v).1 (ι v l) = ι v (rowMap D.1 l) := by
    intro v
    obtain ⟨D, hD⟩ := exists_rowMap_comp (t.2 v).1 (hι v) fun l => by
      obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective l
      obtain ⟨⟨y, j⟩, hu⟩ := hinv ⟨(ports v i).1, l⟩
      rw [← hιse, stateArc_strandEndEquiv] at hu
      have hy : endPoint y = v := by
        have := congrArg (fun z => endPoint z.1) hu
        simpa [inPort, strandEndEquiv_apply_fst, (ports v _).2] using this.symm
      obtain ⟨i', hi'⟩ := (ports v).surjective ⟨y, hy⟩
      obtain rfl : (ports v i').1 = y := congrArg Subtype.val hi'
      refine ⟨finSigmaFinEquiv ⟨i', j⟩, eq_of_heq (Sigma.mk.inj
          ((strandEndEquiv t).injective ?_)).2⟩
      rw [hu, hιse]
    refine ⟨⟨D, fun l l' hll' hb => ?_⟩, hD⟩
    have h₁ := hD l
    rw [show rowMap D l = l' from inr_injective ((partner_inr_eq D l).symm.trans hll')] at h₁
    refine (t.2 v).2 (ι v l) (ι v l') (by rw [partner_inr_eq, h₁]) ?_
    simp [ι, Sigma.map, hb]
  choose D hD using hD
  refine ⟨D, fun z => ?_⟩
  rw [← flipEnd_flipEnd z]
  generalize flipEnd z = u
  obtain ⟨⟨v, p⟩, rfl⟩ :=
    (strandEndEquiv (endPoint := endPoint) (ports := ports) ⟨c, D⟩).surjective u
  have key : ∀ q, inPort (strandEndEquiv (endPoint := endPoint) (ports := ports) ⟨c, D⟩ ⟨v, q⟩) =
      strandEndEquiv t ⟨v, ι v q⟩ := fun q => by
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    rw [hιse]
    exact congrArg inPort (strandEndEquiv_finSigmaFinEquiv _ v i l)
  simp only [slabArc, comp_apply, flipEnd_flipEnd, ← hnat, key, stateArc_strandEndEquiv, hD]

/-- A matching commuting with the arcs at the vertices is glued from reductions to one state. -/
theorem exists_stateReductions {m : ∀ e, PlanarMatching 0 (rowSize s t e)}
    (hm : ∀ p, vertexArc s t (bandArc s t m m p) = bandArc s t m m (vertexArc s t p)) :
    ∃ (x : GraphState endPoint ports N) (R : StateReduction t x) (S : StateReduction s x),
      ∀ e, Glues (R.band e) (S.band e) (m e) := by
  choose k R S h using fun e => exists_reductions (m e)
  have hk : ∀ e, k e < N + 1 := fun e => lt_of_le_of_lt (R e).le (t.1 e).isLt
  let c : E → Fin (N + 1) := fun e => ⟨k e, hk e⟩
  have hkept : ∀ u, ∃ u', slabArc t (keptEnd R u) = keptEnd R u' ∧
      slabArc s (keptEnd S u) = keptEnd S u' := fun u => by
    have hu := hm (slabRow s t (inl (keptEnd R u)))
    rw [bandArc_keptEnd_inl h, vertexArc_slabRow, vertexArc_slabRow, Sum.map_inr, Sum.map_inl] at hu
    by_cases hw : pairEnd R (slabArc t (keptEnd R u)) = slabArc t (keptEnd R u)
    · obtain ⟨u', hu'⟩ := (pairEnd_eq_self_iff R _).1 hw
      rw [← hu', bandArc_keptEnd_inl h] at hu
      exact ⟨u', hu'.symm, inr_injective (slabRow_injective s t hu)⟩
    · rw [bandArc_pairEnd_inl h _ hw] at hu
      simpa using slabRow_injective s t hu
  obtain ⟨D, hD⟩ := exists_restricted_state t c R fun u => (hkept u).imp fun _ h => h.1
  refine ⟨⟨c, D⟩, ⟨R, hD, fun z => ?_⟩, ⟨S, fun u => ?_, fun z => ?_⟩, h⟩
  · have hpres : ∀ z, pairEnd R z = z → pairEnd R (slabArc t z) = slabArc t z := fun z hz => by
      obtain ⟨u, rfl⟩ := (pairEnd_eq_self_iff R z).1 hz
      obtain ⟨u', hu', -⟩ := hkept u
      exact (pairEnd_eq_self_iff R _).2 ⟨u', hu'.symm⟩
    by_cases hz : pairEnd R z = z
    · rw [hz, hpres z hz]
    · have hz' : pairEnd R (slabArc t z) ≠ slabArc t z := fun e => hz <| by
        have := hpres _ e
        rwa [slabArc_involutive t z] at this
      have := hm (slabRow s t (inl z))
      rw [bandArc_pairEnd_inl h z hz, vertexArc_slabRow, vertexArc_slabRow, Sum.map_inl,
        Sum.map_inl, bandArc_pairEnd_inl h _ hz'] at this
      exact inl_injective (slabRow_injective s t this)
  · obtain ⟨u', hu', hu''⟩ := hkept u
    rw [hD u] at hu'
    rw [hu'', keptEnd_injective R hu']
  · have hpres : ∀ z, pairEnd S z = z → pairEnd S (slabArc s z) = slabArc s z := fun z hz => by
      obtain ⟨u, rfl⟩ := (pairEnd_eq_self_iff S z).1 hz
      obtain ⟨u', -, hu'⟩ := hkept u
      exact (pairEnd_eq_self_iff S _).2 ⟨u', hu'.symm⟩
    by_cases hz : pairEnd S z = z
    · rw [hz, hpres z hz]
    · have hz' : pairEnd S (slabArc s z) ≠ slabArc s z := fun e => hz <| by
        have := hpres _ e
        rwa [slabArc_involutive s z] at this
      have := hm (slabRow s t (inr z))
      rw [bandArc_pairEnd_inr h z hz, vertexArc_slabRow, vertexArc_slabRow, Sum.map_inr,
        Sum.map_inr, bandArc_pairEnd_inr h _ hz'] at this
      exact inr_injective (slabRow_injective s t this)

/-- The reductions from which matchings are glued are unique. -/
theorem stateReductions_unique {m : ∀ e, PlanarMatching 0 (rowSize s t e)}
    {x x' : GraphState endPoint ports N} {R : StateReduction t x} {S : StateReduction s x}
    {R' : StateReduction t x'} {S' : StateReduction s x'}
    (h : ∀ e, Glues (R.band e) (S.band e) (m e)) (h' : ∀ e, Glues (R'.band e) (S'.band e) (m e)) :
    (⟨x, R, S⟩ : Σ x, StateReduction t x × StateReduction s x) = ⟨x', R', S'⟩ := by
  obtain ⟨c, D⟩ := x
  obtain ⟨c', D'⟩ := x'
  obtain rfl : c = c' := funext fun e => Fin.ext ((h e).reduction_unique (h' e)).1
  have hR : R.band = R'.band := funext fun e => eq_of_heq ((h e).reduction_unique (h' e)).2.1
  have hS : S.band = S'.band := funext fun e => eq_of_heq ((h e).reduction_unique (h' e)).2.2
  obtain rfl : D = D' := graphState_ext <| funext fun z => keptEnd_injective R.band <| by
    rw [← R.slabArc_kept z, hR]
    exact R'.slabArc_kept z
  rw [stateReduction_ext hR, stateReduction_ext hS]

section Count

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (endPoint ports N) in
/-- The number of reductions of each state to each state. -/
def reductionMatrix : Matrix (GraphState endPoint ports N) (GraphState endPoint ports N) ℤ :=
  Matrix.of fun s x => (Nat.card (StateReduction s x) : ℤ)

variable (endPoint ports N) in
/-- The number of matchings of the rows that close two states, with the same matching at both ends
of each edge, into as many cycles as possible. -/
def leadingCount : Matrix (GraphState endPoint ports N) (GraphState endPoint ports N) ℤ :=
  Matrix.of fun s t => (Nat.card {m : ∀ e, PlanarMatching 0 (rowSize s t e) //
    2 * probeCycles s t m m = ∑ e, rowSize s t e} : ℤ)

/-- The leading count is a Gram matrix of the reduction counts. -/
theorem leadingCount_eq_mul :
    leadingCount endPoint ports N =
      reductionMatrix endPoint ports N * (reductionMatrix endPoint ports N).transpose := by
  ext s t
  simp only [leadingCount, reductionMatrix, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hglue : ∀ z : Σ x, StateReduction t x × StateReduction s x,
      ∃ m : ∀ e, PlanarMatching 0 (rowSize s t e),
        ∀ e, Glues (z.2.1.band e) (z.2.2.band e) (m e) :=
    fun z => Classical.axiom_of_choice fun e => exists_glues (z.2.1.band e) (z.2.2.band e)
  choose g hg using hglue
  have hbij : Bijective fun z => (⟨g z, (two_mul_probeCycles_le_and_eq_iff s t _ _).2.2
      (commute_of_glues z.2.1 z.2.2 (hg z))⟩ : {m : ∀ e, PlanarMatching 0 (rowSize s t e) //
        2 * probeCycles s t m m = ∑ e, rowSize s t e}) := by
    refine ⟨fun z z' hzz => stateReductions_unique (hg z) ?_, fun m => ?_⟩
    · rw [show g z = g z' from congrArg Subtype.val hzz]
      exact hg z'
    · obtain ⟨x, R, S, h⟩ :=
        exists_stateReductions ((two_mul_probeCycles_le_and_eq_iff s t _ _).2.1 m.2)
      exact ⟨⟨x, R, S⟩, Subtype.ext (funext fun e => (hg _ e).matching_unique (h e))⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_sigma, Nat.cast_sum]
  simp only [Nat.card_prod, Nat.cast_mul, mul_comm]

/-- The reduction counts are unitriangular in the total colour. -/
theorem det_reductionMatrix : (reductionMatrix endPoint ports N).det = 1 := by
  classical
  let w : GraphState endPoint ports N → ℕ := fun s => ∑ e, (s.1 e : ℕ)
  have heq : ∀ s x, w s ≤ w x → Nonempty (StateReduction s x) → x = s := fun s x hle ⟨R⟩ => by
    refine (R.eq_of_colour_eq (funext fun e => Fin.ext ?_)).1
    refine (Finset.sum_eq_sum_iff_of_le fun e _ => R.colour_le e).1 ?_ e (Finset.mem_univ e)
    exact le_antisymm (Finset.sum_le_sum fun e _ => R.colour_le e) hle
  have htri : Matrix.BlockTriangular (reductionMatrix endPoint ports N)
      (OrderDual.toDual ∘ w) := fun s x hlt => by
    have hlt' : w s < w x := hlt
    have : IsEmpty (StateReduction s x) :=
      ⟨fun R => by rw [heq s x hlt'.le ⟨R⟩] at hlt'; exact lt_irrefl _ hlt'⟩
    simp [reductionMatrix]
  rw [htri.det]
  refine Finset.prod_eq_one fun k _ => ?_
  convert Matrix.det_one (n := {s // (OrderDual.toDual ∘ w) s = k}) (R := ℤ)
  ext ⟨s, hs⟩ ⟨x, hx⟩
  simp only [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.one_apply,
    Subtype.mk.injEq, reductionMatrix]
  have hw : w s = w x := OrderDual.toDual.injective (hs.trans hx.symm)
  by_cases hsx : s = x
  · subst hsx
    have : Unique (StateReduction s s) :=
      { default := StateReduction.refl s
        uniq := fun R => ((StateReduction.refl s).eq_of_colour_eq rfl).2 R }
    simp
  · have : IsEmpty (StateReduction s x) := ⟨fun R => hsx (heq s x hw.le ⟨R⟩).symm⟩
    simp [if_neg hsx]

/-- The leading count has determinant one. -/
theorem det_leadingCount : (leadingCount endPoint ports N).det = 1 := by
  rw [leadingCount_eq_mul, Matrix.det_mul, Matrix.det_transpose, det_reductionMatrix, mul_one]

end Count

end TL

end Canon
