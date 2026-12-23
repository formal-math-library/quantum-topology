/-
Two arcs all of whose regions have parabolic monodromy.
-/
import Canon.Lemmas.Surface.CurveGraph.ChainCount

/-!
# Regions around punctures

When no boundary chain of at most two arcs has a monodromy without fixed cusp, and a
triangulation containing the arcs has at least twelve oriented edges, the count of triangles
forces four oriented arcs and only regions around one puncture.

* `FareySet.IsPuncturedChain`, `IsPuncturedChain.exists_shift`: the puncture determines the region.
* `FareySet.exists_isPuncturedChain`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] {A : Set (ArcOrbit C G)}

/-- The chain lies round the puncture `c`. -/
structure IsPuncturedChain (A : Set (ArcOrbit C G)) (z : ℤ → C) (c : C) : Prop where
  chain : IsBoundaryChain A z
  centre : IsCentre z c
  ne : ∀ i, z i ≠ c
  mono : ∀ {i j : ℤ}, i < j → SBtw.sbtw c (z j) (z i)

namespace IsPuncturedChain

variable {z z' : ℤ → C} {c : C}

/-- A translate of a chain round a puncture is such a chain. -/
theorem smul [IsFareyAction G C] (h : IsPuncturedChain A z c) (g : G) :
    IsPuncturedChain A (fun i => g • z i) (g • c) where
  chain :=
    { isLift := fun i => by simpa using (h.chain.isLift i).smul g
      sbtw := fun i => (sbtw_smul_iff g).2 (h.chain.sbtw i)
      consecutive := fun i u hu hb => h.chain.consecutive i (g⁻¹ • u)
        (by simpa using hu.smul g⁻¹)
        (by rw [← sbtw_smul_iff g, smul_inv_smul]; exact hb) }
  centre :=
    { not_gap := fun j => (sbtw_smul_iff g).not.2 (h.centre.not_gap j)
      cover := fun u => by
        rcases h.centre.cover (g⁻¹ • u) with e | ⟨j, e⟩ | ⟨j, e⟩
        · exact Or.inl (inv_smul_eq_iff.1 e)
        · exact Or.inr (Or.inl ⟨j, inv_smul_eq_iff.1 e⟩)
        · refine Or.inr (Or.inr ⟨j, ?_⟩)
          rw [← sbtw_smul_iff g⁻¹, inv_smul_smul, inv_smul_smul]
          exact e }
  ne i := fun e => h.ne i (MulAction.injective g e)
  mono hij := (sbtw_smul_iff g).2 (h.mono hij)

/-- The puncture is in the sector at each vertex. -/
theorem sbtw_centre (h : IsPuncturedChain A z c) (i : ℤ) : SBtw.sbtw (z i) c (z (i + 2)) :=
  sbtw_cyclic_right (h.mono (show i < i + 2 by omega))

variable [IsFareyAction G C] (hA : A.Pairwise ArcOrbit.Compatible) (h : IsPuncturedChain A z c)
include hA h

/-- No arc of the family ends at the puncture. -/
theorem not_isFamilyLift (u : C) : ¬ IsFamilyLift A (c, u) := by
  intro hl
  have hne : u ≠ c := fun e => by
    obtain ⟨q, -, hq⟩ := hl
    exact hq.isSimplePair.1 (by simp [e])
  rcases h.centre.cover u with e | ⟨j, rfl⟩ | ⟨j, hj⟩
  · exact hne e
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact h.chain.consecutive j c hl.swap (h.sbtw_centre j)
  · have hx := (h.chain.isLift j).not_crosses hA hl
    have := h.centre.not_gap j
    have := h.ne j
    have := h.ne (j + 1)
    rw [crosses_iff] at hx
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw c
    simp only [hL] at *
    grind

/-- Two regions with the same puncture are one. -/
theorem exists_shift (h' : IsPuncturedChain A z' c) :
    ∃ i j, z i = z' j ∧ z (i + 1) = z' (j + 1) := by
  obtain ⟨i, j, e⟩ : ∃ i j, z i = z' j := by
    by_contra! hc
    have hin : ∀ l, ∃ j, SBtw.sbtw (z (j + 1)) (z' l) (z j) := fun l =>
      ((h.centre.cover (z' l)).resolve_left (h'.ne l)).resolve_left
        fun ⟨j, e⟩ => hc j l e.symm
    obtain ⟨j₀, h0⟩ := hin 0
    have hstep : ∀ l, (SBtw.sbtw (z (j₀ + 1)) (z' l) (z j₀) ↔
        SBtw.sbtw (z (j₀ + 1)) (z' (l + 1)) (z j₀)) := fun l => by
      have hx := (h.chain.isLift j₀).not_crosses hA (h'.chain.isLift l)
      rw [crosses_iff] at hx
      have := hc j₀ l
      have := hc j₀ (l + 1)
      have := hc (j₀ + 1) l
      have := hc (j₀ + 1) (l + 1)
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (z j₀)
      simp only [hL] at *
      grind
    have hall : ∀ l, SBtw.sbtw (z (j₀ + 1)) (z' l) (z j₀) := fun l => by
      induction l using Int.induction_on with
      | zero => exact h0
      | succ n ih => exact (hstep _).1 ih
      | pred n ih => exact (hstep _).2 (by rwa [sub_add_cancel])
    obtain ⟨m, hm⟩ := ((h'.centre.cover (z j₀)).resolve_left (h.ne j₀)).resolve_left
      fun ⟨m, e⟩ => hc j₀ m e
    have := hall m
    have := hall (m + 1)
    have := h.centre.not_gap j₀
    have := h'.centre.not_gap m
    have := h.ne j₀
    have := h'.ne m
    have := h'.ne (m + 1)
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw c
    simp only [hL] at *
    grind
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  refine ⟨i, j, ?_, e⟩
  have k1 := h.chain.consecutive i (z' j) (by rw [e]; exact (h'.chain.isLift j).swap)
  have k2 := h'.chain.consecutive j (z i) (by rw [← e]; exact (h.chain.isLift i).swap)
  have := h.sbtw_centre i
  have := h'.sbtw_centre j
  have := h.chain.sbtw i
  have := h'.chain.sbtw j
  rw [← e] at this
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (z (i + 1))
  simp only [hL] at *
  grind

/-- A chord from the puncture to a vertex of the chain crosses no arc of the family. -/
theorem not_crosses_spoke (i : ℤ) {s : C × C} (hs : IsFamilyLift A s) :
    ¬ Crosses s(c, z i) s(s.1, s.2) := by
  obtain ⟨p, q⟩ := s
  intro hcr
  -- an arc from a gap stays in it
  have gap : ∀ p q, IsFamilyLift A (p, q) → Crosses s(c, z i) s(p, q) →
      ¬ ∃ j, SBtw.sbtw (z (j + 1)) p (z j) := fun p q hs hcr ⟨j, hj⟩ => by
    have hx := (h.chain.isLift j).not_crosses hA hs
    have := h.centre.not_gap j
    have := h.chain.not_gap hA i j
    have := h.ne i
    have := h.ne j
    have := h.ne (j + 1)
    rw [crosses_iff] at hx hcr
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw c
    have := hbot p
    have := hbot q
    have := hbot (z i)
    have := hbot (z j)
    have := hbot (z (j + 1))
    simp only [hL] at *
    grind
  have hp : p ≠ c := fun e => h.not_isFamilyLift hA q (e ▸ hs)
  have hq : q ≠ c := fun e => h.not_isFamilyLift hA p (e ▸ hs.swap)
  obtain ⟨l, rfl⟩ := ((h.centre.cover p).resolve_left hp).resolve_right (gap p q hs hcr)
  obtain ⟨m, rfl⟩ := ((h.centre.cover q).resolve_left hq).resolve_right
    (gap q _ hs.swap (Sym2.eq_swap (a := q) ▸ hcr))
  -- two vertices on either side are not joined
  have far : ∀ l m, IsFamilyLift A (z l, z m) → l < i → i < m → False := fun l m hl h1 h2 => by
    obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    refine h.chain.consecutive l (z m) hl ?_
    have h3 : SBtw.sbtw c (z m) (z (l + 2)) := h.mono (by omega)
    have h4 : SBtw.sbtw c (z (l + 2)) (z l) := h.mono (by omega)
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw c
    have := hbot (z l)
    have := hbot (z (l + 2))
    have := hbot (z m)
    simp only [hL] at h3 h4 ⊢
    grind
  rcases lt_trichotomy l i with h1 | rfl | h1
  · rcases lt_trichotomy m i with h2 | rfl | h2
    · have := h.mono h1
      have := h.mono h2
      rw [crosses_iff] at hcr
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw c
      simp only [hL] at *
      grind
    · exact not_crosses_of_mem (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) hcr
    · exact far l m hs h1 h2
  · exact not_crosses_of_mem (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hcr
  · rcases lt_trichotomy m i with h2 | rfl | h2
    · exact far m l hs.swap h2 h1
    · exact not_crosses_of_mem (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) hcr
    · have := h.mono h1
      have := h.mono h2
      rw [crosses_iff] at hcr
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw c
      simp only [hL] at *
      grind

/-- Translates of chords from the puncture to the vertices do not cross each other. -/
theorem not_crosses_spokes (g : G) (i l : ℤ) :
    ¬ Crosses s(c, z i) s(g • c, g • z l) := by
  intro hcr
  rcases h.centre.cover (g • c) with e | ⟨j, e⟩ | ⟨j, hj⟩
  · rw [e] at hcr
    exact not_crosses_of_mem (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) hcr
  · have := (h.chain.isLift j).smul g⁻¹
    rw [Prod.smul_mk, ← e, inv_smul_smul] at this
    exact h.not_isFamilyLift hA _ this
  · have hx := (h.smul g).not_crosses_spoke hA l (h.chain.isLift j)
    have := h.centre.not_gap j
    have := h.chain.not_gap hA i j
    have := h.ne i
    rw [crosses_iff] at hx hcr
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw c
    simp only [hL] at *
    grind

end IsPuncturedChain

open IdealTriangulation

variable {S Ec ι : Type*} [TopologicalSpace S] [TopologicalSpace Ec] [MulAction G Ec]
  [SimplyConnectedSpace Ec] {p : Ec → S} {cusp : C → Filter Ec} [IsFareyAction G C]

/-- **All regions are punctured.** If no chain of at most two arcs, edges of a triangulation with
twelve or more oriented edges, has a monodromy without fixed cusp, there are four oriented arcs,
twelve oriented edges, and every chain lies round a puncture. -/
theorem exists_isPuncturedChain (T : IdealTriangulation G p cusp ι)
    (hA : A.Pairwise ArcOrbit.Compatible) (hfin : A.Finite) (hcard : A.ncard ≤ 2)
    (hne : ∃ s, IsFamilyLift A s) (hAT : ∀ s, IsFamilyLift A s → T.IsEdge s(s.1, s.2))
    (hinner : ∀ a b : C, a ≠ b → ∃ c, SBtw.sbtw a c b) (htr : HasTranslations G C)
    (hbig : 12 ≤ Nat.card T.OrientedEdges)
    (hfix : ∀ (z : ℤ → C) (k : ℤ) (g : G), IsBoundaryChain A z → 0 < k →
      (∀ i, z (i + k) = g • z i) → ∃ c : C, g • c = c)
    (E : Equiv.Perm (familyLifts A))
    (hE : ∀ s : familyLifts A, IsNext A (s : C × C) (E s : C × C))
    (hsmul : ∀ (g : G) (s : familyLifts A), E (g • s) = g • E s) :
    Nat.card (OrientedArcs A) = 4 ∧ Nat.card T.OrientedEdges = 12 ∧
      ∀ s, ∃ c, IsPuncturedChain A (chainOf E s) c := by
  classical
  have : Finite (OrientedArcs A) := finite_orientedArcs hfin
  set σ := orbitPerm E hsmul with hσ
  choose k g hk hg hiff using exists_monodromy E hsmul hfin
  have hz := isBoundaryChain_chainOf E hE
  have hex : ∀ s, ∃ c, g s • c = c ∧ (g s = 1 → c = chainOf E s 0) ∧
      IsCentre (chainOf E s) c := fun s => by
    by_cases h1 : g s = 1
    · exact ⟨chainOf E s 0, by rw [h1, one_smul], fun _ => rfl,
        (hz s).isCentre_of_periodic hA (hk s) (fun i => by rw [hg, h1, one_smul]) 0⟩
    · obtain ⟨c, hc⟩ := hfix _ _ _ (hz s) (hk s) (hg s)
      exact ⟨c, hc, fun e => absurd e h1,
        (hz s).isCentre_of_smul_eq hA (hg s) h1 hc (hk s) htr⟩
  choose c hc hc1 hcc using hex
  have key : ∀ s₀ : familyLifts A,
      g s₀ ≠ 1 ∧ Nat.card (OrientedArcs A) = 4 ∧ Nat.card T.OrientedEdges = 12 := by
    intro s₀
    let out : OrientedArcs A → familyLifts A := fun o =>
      (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) o).out.out
    let rep : OrientedArcs A → familyLifts A := fun o =>
      if σ.SameCycle (Quotient.mk _ s₀) o then s₀ else out o
    have hrep : ∀ o (i : ℤ), rep ((σ ^ i) o) = rep o := fun o i => by
      have : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) ((σ ^ i) o) = Quotient.mk _ o :=
        Quotient.sound (Equiv.Perm.sameCycle_zpow_left.2 (Equiv.Perm.SameCycle.refl σ o))
      simp only [rep, out, this, Equiv.Perm.sameCycle_zpow_right]
    have hcyc : ∀ o, σ.SameCycle (Quotient.mk _ (rep o)) o := fun o => by
      simp only [rep]
      split
      · assumption
      · simp only [out, Quotient.out_eq]
        exact Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) o
    have hper : ∀ o (i : ℤ), (σ ^ i) (Quotient.mk _ (rep o)) = Quotient.mk _ (rep o) →
        ∃ h : G, h • c (rep o) = c (rep o) ∧
          ∀ l, chainOf E (rep o) (l + i) = h • chainOf E (rep o) l := fun o i hi => by
      obtain ⟨m, rfl⟩ := (hiff (rep o) i).1 hi
      refine ⟨g (rep o) ^ m, MulAction.mem_stabilizer_iff.1
        (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 (hc _)) m), fun l => ?_⟩
      rw [mul_comm]
      exact smul_zpow_chain (hg _) l m
    have h3 := T.card_orientedEdges_le hA hAT hinner E hE hsmul rep c hrep hcyc
      (fun o => hcc _) hper hfin hne
    have h4 : Nat.card (OrientedArcs A) ≤ 4 := (card_orientedArcs_le hfin).trans (by omega)
    have h5 := h3.trans (Nat.mul_le_mul_left 3
      (Finite.card_subtype_le (α := OrientedArcs A) _))
    refine ⟨fun h1 => ?_, by omega, by omega⟩
    have hlt : Nat.card {o : OrientedArcs A //
        o = Quotient.mk _ (rep o) → c (rep o) ≠ chainOf E (rep o) 0} <
        Nat.card (OrientedArcs A) := by
      refine Finite.card_subtype_lt (x := Quotient.mk _ s₀) fun hgood => ?_
      have hr : rep (Quotient.mk _ s₀) = s₀ := if_pos (Equiv.Perm.SameCycle.refl σ _)
      rw [hr] at hgood
      exact hgood rfl (hc1 _ h1)
    omega
  obtain ⟨s, hs⟩ := hne
  obtain ⟨-, h4, h12⟩ := key ⟨s, hs⟩
  exact ⟨h4, h12, fun s => ⟨c s, hz s, hcc s, (hz s).ne_fixed hA (hg s) (key s).1 (hc s),
    (hz s).sbtw_fixed hA (hg s) (key s).1 (hc s)⟩⟩

end FareySet
