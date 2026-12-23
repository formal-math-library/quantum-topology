/-
Representations of the group of a grid with holes, read from the upright crossings.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair
import Mathlib.Data.ZMod.Basic

/-!
# Representations from a grid with holes

In grid position let the vertices have classes in `ℤ/N`, the periods being the vertices of class
zero, and give to the crossing of the strip above a vertex the value `γ` of its class.  If `γ`
changes only past the marked squares and has a potential along the upright lines, the crossings
give a representation of the group that kills both curves and has all values of `γ` in its range.

## Main results

* `Manifold3.SeifertIsotopy.GridPosition.exists_hom`
-/

open Set Function Topology Filter VanKampen
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A function on the plane unchanged by the periods. -/
def GridData.IsInvariant (g : GridData) {α : Type*} (f : ℝ × ℝ → α) : Prop :=
  ∀ v ∈ g.lattice, ∀ z, f (z + ((v.1 : ℝ), (v.2 : ℝ))) = f z

theorem GridData.add_mem_holes_iff {g : GridData} {v : ℤ × ℤ} (hv : v ∈ g.lattice) {z : ℝ × ℝ} :
    z + ((v.1 : ℝ), (v.2 : ℝ)) ∈ g.holes ↔ z ∈ g.holes := by
  have key : ∀ v ∈ g.lattice, ∀ z ∈ g.holes, z + ((v.1 : ℝ), (v.2 : ℝ)) ∈ g.holes := by
    rintro v hv z ⟨w, hw, h⟩
    refine ⟨w + v, g.lattice.add_mem hw hv, h.imp ?_ ?_⟩ <;> rintro rfl <;>
      ext <;> simp [squareCentre] <;> ring
  refine ⟨fun h => ?_, key v hv z⟩
  have := key (-v) (g.lattice.neg_mem hv) _ h
  simpa [add_assoc, Prod.mk_zero_zero] using this

theorem squareCentre_inj {a b : ℤ × ℤ} (h : squareCentre a = squareCentre b) : a = b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [squareCentre, add_left_inj, Int.cast_inj] at h1 h2
  exact Prod.ext h1 h2

/-- A point with an integer coordinate is no hole. -/
theorem notMem_holes_of_integer (g : GridData) {z : ℝ × ℝ}
    (hz : (∃ k : ℤ, z.1 = k) ∨ ∃ k : ℤ, z.2 = k) : z ∉ g.holes := by
  rintro ⟨w, -, h | h⟩ <;> rcases hz with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst h <;>
    simp [squareCentre] at hk
  all_goals
    field_simp at hk
    norm_cast at hk
    omega

theorem GridData.squareCentre_mem_holes {g : GridData} {a : ℤ × ℤ}
    (h : a - g.fst ∈ g.lattice ∨ a - g.snd ∈ g.lattice) : squareCentre a ∈ g.holes := by
  rcases h with h | h
  exacts [⟨_, h, Or.inl (by rw [add_sub_cancel])⟩, ⟨_, h, Or.inr (by rw [add_sub_cancel])⟩]

/-- The plane less the holes off the middle heights of the strips. -/
def lineBand : Set (ℝ × ℝ) :=
  {z | ∀ n : ℤ, z.2 ≠ n + 1 / 2}

/-- The open strips less the segments that go up from the holes. -/
def gridStrip (g : GridData) : Set (ℝ × ℝ) :=
  {z | z.2 ≠ ⌊z.2⌋ ∧
    (z.2 < ⌊z.2⌋ + 1 / 2 ∨ ∀ m : ℤ, z.1 = m + 1 / 2 → squareCentre (m, ⌊z.2⌋) ∉ g.holes)}

/-- The nearest vertex below a point of a strip. -/
def footVertex (z : ℝ × ℝ) : ℤ × ℤ :=
  (⌊z.1 + 1 / 2⌋, ⌊z.2⌋)

/-- The nearest vertex. -/
def nearVertex (z : ℝ × ℝ) : ℤ × ℤ :=
  (⌊z.1 + 1 / 2⌋, ⌊z.2 + 1 / 2⌋)

theorem isOpen_lineBand : IsOpen lineBand := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h1 : (⌊z.2 - 1 / 2⌋ : ℝ) + 1 / 2 < z.2 := by
    have := Int.floor_le (z.2 - 1 / 2)
    exact lt_of_le_of_ne (by linarith) fun e => hz _ e.symm
  have h2 : z.2 < ⌊z.2 - 1 / 2⌋ + 1 + 1 / 2 := by
    have := Int.lt_floor_add_one (z.2 - 1 / 2)
    linarith
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h1,
    (isOpen_lt continuous_snd continuous_const).mem_nhds h2] with w hw1 hw2 n hn
  rw [hn, add_lt_add_iff_right, Int.cast_lt] at hw1
  have : (n : ℝ) < (⌊z.2 - 1 / 2⌋ + 1 : ℤ) := by push_cast; linarith
  rw [Int.cast_lt] at this
  omega

/-- In a strip only one column of holes is near a point. -/
theorem eventually_column (z : ℝ × ℝ) : ∀ᶠ w : ℝ × ℝ in 𝓝 z,
    (∀ m : ℤ, w.1 = m + 1 / 2 → z.1 = m + 1 / 2) ∧
      (⌊w.1 + 1 / 2⌋ = ⌊z.1 + 1 / 2⌋ ∨
        ∃ m : ℤ, z.1 = m + 1 / 2 ∧ ⌊z.1 + 1 / 2⌋ = m + 1 ∧ ⌊w.1 + 1 / 2⌋ = m) := by
  set m := ⌊z.1 + 1 / 2⌋
  have h1 : (m : ℝ) ≤ z.1 + 1 / 2 := Int.floor_le _
  have h2 : z.1 + 1 / 2 < m + 1 := Int.lt_floor_add_one _
  rcases h1.eq_or_lt with h1 | h1
  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show z.1 - 1 / 2 < z.1 by linarith), (isOpen_lt continuous_fst continuous_const).mem_nhds
      (show z.1 < z.1 + 1 / 2 by linarith)] with w hw1 hw2
    refine ⟨fun k hk => ?_, ?_⟩
    · have a1 : ((m - 2 : ℤ) : ℝ) < k := by push_cast; linarith
      have a2 : (k : ℝ) < (m : ℤ) := by linarith
      rw [Int.cast_lt] at a1 a2
      obtain rfl : k = m - 1 := by omega
      push_cast
      linarith
    · by_cases hw : w.1 + 1 / 2 < m
      · refine Or.inr ⟨m - 1, by push_cast; linarith, by ring, Int.floor_eq_iff.2 ?_⟩
        push_cast
        constructor <;> linarith
      · exact Or.inl (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩)
  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (m : ℝ) - 1 / 2 < z.1 by linarith),
      (isOpen_lt continuous_fst continuous_const).mem_nhds
      (show z.1 < (m : ℝ) + 1 / 2 by linarith)] with w hw1 hw2
    refine ⟨fun k hk => ?_, Or.inl (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩)⟩
    have a1 : ((m - 1 : ℤ) : ℝ) < k := by push_cast; linarith
    have a2 : (k : ℝ) < (m : ℤ) := by linarith
    rw [Int.cast_lt] at a1 a2
    omega

/-- Near a point of a strip the strip is the same. -/
theorem eventually_floor_snd {z : ℝ × ℝ} (h : z.2 ≠ ⌊z.2⌋) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 z, ⌊w.2⌋ = ⌊z.2⌋ ∧ w.2 ≠ ⌊z.2⌋ := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
    (lt_of_le_of_ne (Int.floor_le z.2) h.symm : (⌊z.2⌋ : ℝ) < z.2),
    (isOpen_lt continuous_snd continuous_const).mem_nhds (Int.lt_floor_add_one z.2)] with w hw1 hw2
  exact ⟨Int.floor_eq_iff.2 ⟨le_of_lt hw1, hw2⟩, ne_of_gt hw1⟩

theorem isOpen_gridStrip (g : GridData) : IsOpen (gridStrip g) := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hz'⟩ => ?_
  rcases hz' with hlow | hhole
  · filter_upwards [eventually_floor_snd hz,
      (isOpen_lt continuous_snd continuous_const).mem_nhds hlow] with w ⟨hf, hne⟩ hlt
    exact ⟨by rw [hf]; exact hne, Or.inl (by rw [hf]; exact hlt)⟩
  · filter_upwards [eventually_floor_snd hz, eventually_column z] with w ⟨hf, hne⟩ ⟨hcol, _⟩
    exact ⟨by rw [hf]; exact hne, Or.inr fun m hm => by rw [hf]; exact hhole m (hcol m hm)⟩

theorem lineBand_subset (g : GridData) : lineBand ⊆ g.holesᶜ := by
  rintro z hz ⟨v, -, h | h⟩
  all_goals exact hz _ (congrArg Prod.snd h)

theorem gridStrip_subset (g : GridData) : gridStrip g ⊆ g.holesᶜ := by
  rintro z ⟨-, hz⟩ hzh
  obtain ⟨v, -, h⟩ := id hzh
  obtain ⟨a, rfl⟩ : ∃ a, z = squareCentre a := by rcases h with h | h <;> exact ⟨_, h⟩
  have hfl : ⌊(squareCentre a).2⌋ = a.2 :=
    Int.floor_eq_iff.2 ⟨by simp [squareCentre], by simp [squareCentre]; linarith⟩
  rw [hfl] at hz
  rcases hz with hz | hz
  · simp [squareCentre] at hz
  · exact hz a.1 rfl hzh

variable {M : Type*} [TopologicalSpace M] {L F c₁ c₂ : Set M} {g : GridData} {Ψ : ℝ × ℝ → M}

/-- **A representation from the crossings of the strips.** -/
theorem GridPosition.exists_hom (hΨ : GridPosition L F c₁ c₂ g Ψ) (hFL : F ⊆ L) {N : ℕ}
    (φ : ℤ × ℤ →+ ZMod N) (hφ : φ (1, 0) = 1) (hker : ∀ v, v ∈ g.lattice ↔ φ v = 0)
    (hlevel : ∃ v ∈ g.lattice, v.2 = 1) {G : Type} [Group G] (γ : ZMod N → G)
    (hγ : ∀ r, r ≠ φ g.fst → r ≠ φ g.snd → γ r = γ (r + 1))
    (P : ZMod N → G) (hP : ∀ r, P (r + φ (0, 1)) = P r * γ r) :
    ∃ (x : F) (ρ : FundamentalGroup F x →* G), KillsCurve ρ c₁ ∧ KillsCurve ρ c₂ ∧
      ∀ r, (γ r)⁻¹ ∈ ρ.range := by
  classical
  have hφadd : ∀ m n : ℤ, φ (m + 1, n) = φ (m, n) + 1 := fun m n => by
    rw [← hφ, ← map_add, Prod.mk_add_mk, add_zero]
  have hφinv : ∀ (a : ℤ × ℤ), ∀ v ∈ g.lattice, φ (a + v) = φ a := fun a v hv => by
    rw [map_add, (hker v).1 hv, add_zero]
  -- lifts of the points of `F`
  have hlift : ∀ x : F, ∃ z, z ∉ g.holes ∧ Ψ z = x := fun x => by
    obtain ⟨z, hz, e⟩ := hΨ.image_eq.symm.subset x.2
    exact ⟨z, hz, e⟩
  choose ζ hζh hζ using hlift
  let π : ∀ z, z ∉ g.holes → F := fun z hz => ⟨Ψ z, hΨ.image_eq.subset (mem_image_of_mem Ψ hz)⟩
  have hdesc : ∀ {α : Type} (f : ℝ × ℝ → α), g.IsInvariant f → ∀ (x : F) (z : ℝ × ℝ),
      z ∉ g.holes → Ψ z = x → f (ζ x) = f z := fun f hf x z hz e => by
    obtain ⟨v, hv, h⟩ := (hΨ.apply_eq_iff z (ζ x) hz (hζh x)).1 (e.trans (hζ x).symm)
    rw [h, hf v hv]
  -- images of open sets
  have hopen : ∀ V ⊆ g.holesᶜ, IsOpen V → IsOpen {x : F | (x : M) ∈ Ψ '' V} := fun V hV hVo => by
    obtain ⟨O, hO, e⟩ := hΨ.isOpen_image V hV hVo
    have : {x : F | (x : M) ∈ Ψ '' V} = Subtype.val ⁻¹' O := by
      ext x
      simp [e, hFL x.2]
    rw [this]
    exact hO.preimage continuous_subtype_val
  -- the two sets and their functions
  let cross : ℝ × ℝ → G := fun z => if z.2 < ⌊z.2⌋ + 1 / 2 then 1 else γ (φ (footVertex z))
  have hcross : g.IsInvariant cross := fun v hv z => by
    have e : footVertex (z + ((v.1 : ℝ), (v.2 : ℝ))) = footVertex z + v := by
      simp only [footVertex, Prod.fst_add, Prod.snd_add, Int.floor_add_intCast]
      rw [show z.1 + (v.1 : ℝ) + 1 / 2 = z.1 + 1 / 2 + v.1 by ring, Int.floor_add_intCast]
      rfl
    simp only [cross, e, hφinv _ v hv, Prod.snd_add, Int.floor_add_intCast, Int.cast_add]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> linarith
  have hband : g.IsInvariant (· ∈ lineBand) := fun v hv z => by
    simp only [eq_iff_iff, lineBand, mem_ofPred_eq, Prod.snd_add]
    constructor <;> intro h n e
    · exact h (n + v.2) (by rw [e]; push_cast; ring)
    · exact h (n - v.2) (by push_cast; linarith)
  have hstrip : g.IsInvariant (· ∈ gridStrip g) := fun v hv z => by
    have hc : ∀ m : ℤ, squareCentre (m + v.1, ⌊z.2⌋ + v.2) ∈ g.holes ↔
        squareCentre (m, ⌊z.2⌋) ∈ g.holes := fun m => by
      rw [← GridData.add_mem_holes_iff (z := squareCentre (m, ⌊z.2⌋)) hv]
      congr! 1
      ext <;> simp [squareCentre] <;> ring
    simp only [eq_iff_iff, gridStrip, mem_ofPred_eq, Prod.snd_add, Prod.fst_add,
      Int.floor_add_intCast, Int.cast_add, ne_eq, add_left_inj]
    refine and_congr Iff.rfl (or_congr (by constructor <;> intro <;> linarith) ⟨fun h m hm => ?_,
      fun h m hm => ?_⟩)
    · rw [← hc]
      exact h (m + v.1) (by push_cast; linarith)
    · have := h (m - v.1) (by push_cast; linarith)
      rw [← hc, sub_add_cancel] at this
      exact this
  let U : Bool → Set F := fun i => if i then {x | ζ x ∈ gridStrip g} else {x | ζ x ∈ lineBand}
  let Φ : Bool → F → G := fun i x => if i then cross (ζ x) else 1
  have hUband : U false = {x : F | (x : M) ∈ Ψ '' lineBand} := by
    ext x
    refine ⟨fun h => ⟨ζ x, h, hζ x⟩, fun ⟨z, hz, e⟩ => ?_⟩
    exact (hdesc _ hband x z (lineBand_subset g hz) e).mpr hz
  have hUstrip : U true = {x : F | (x : M) ∈ Ψ '' gridStrip g} := by
    ext x
    refine ⟨fun h => ⟨ζ x, h, hζ x⟩, fun ⟨z, hz, e⟩ => ?_⟩
    exact (hdesc _ hstrip x z (gridStrip_subset g hz) e).mpr hz
  have hU : ∀ i, IsOpen (U i) := fun i => by
    cases i
    · exact hUband ▸ hopen _ (lineBand_subset g) isOpen_lineBand
    · exact hUstrip ▸ hopen _ (gridStrip_subset g) (isOpen_gridStrip g)
  -- near a point of both sets the crossing is constant
  have hloc : ∀ z ∈ lineBand ∩ gridStrip g, ∀ᶠ w in 𝓝 z, cross w = cross z := by
    rintro z ⟨hz1, hz2, hz3⟩
    rcases lt_or_gt_of_ne (hz1 ⌊z.2⌋) with hlt | hgt
    · filter_upwards [eventually_floor_snd hz2,
        (isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with w ⟨hf, _⟩ hw
      simp only [cross, hf]
      rw [if_pos hw, if_pos hlt]
    · filter_upwards [eventually_floor_snd hz2, eventually_column z,
        (isOpen_lt continuous_const continuous_snd).mem_nhds hgt] with w ⟨hf, _⟩ ⟨_, hcol⟩ hw
      simp only [cross, footVertex, hf]
      rw [if_neg (not_lt.2 (le_of_lt hw)), if_neg (not_lt.2 hgt.le)]
      rcases hcol with e | ⟨m, hm, e1, e2⟩
      · rw [e]
      · have hh := hz3.resolve_left (not_lt.2 hgt.le) m hm
        rw [e1, e2, hφadd]
        refine hγ _ (fun e => hh (GridData.squareCentre_mem_holes (Or.inl ?_)))
          fun e => hh (GridData.squareCentre_mem_holes (Or.inr ?_))
        all_goals rw [hker, map_sub, e, sub_self]
  have hpatch : ∀ i j, ∀ x ∈ U i ∩ U j,
      ∀ᶠ y in 𝓝 x, Φ j y * (Φ i y)⁻¹ = Φ j x * (Φ i x)⁻¹ := by
    have key : ∀ x ∈ U false ∩ U true, ∀ᶠ y in 𝓝 x, cross (ζ y) = cross (ζ x) := by
      intro x hx
      obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem (hloc _ ⟨hx.1, hx.2⟩)
        ((isOpen_lineBand.inter (isOpen_gridStrip g)).mem_nhds ⟨hx.1, hx.2⟩))
      have hVh : V ⊆ g.holesᶜ := fun z hz => lineBand_subset g (hV hz).2.1
      filter_upwards [(hopen V hVh hVo).mem_nhds ⟨ζ x, hxV, hζ x⟩] with y ⟨w, hw, e⟩
      rw [hdesc cross hcross y w (hVh hw) e]
      exact (hV hw).1
    intro i j x hx
    cases i <;> cases j
    · simp [Φ]
    · filter_upwards [key x hx] with y hy
      simp [Φ, hy]
    · filter_upwards [key x ⟨hx.2, hx.1⟩] with y hy
      simp [Φ, hy]
    · simp [Φ]
  obtain ⟨Θ, hΘ, hΘi⟩ := exists_isCocycleOn_iUnion hU Φ hpatch
  have hmem : ∀ x : F, x ∈ ⋃ i, U i := fun x => by
    by_cases h : ζ x ∈ lineBand
    · exact mem_iUnion.2 ⟨false, h⟩
    · refine mem_iUnion.2 ⟨true, ?_⟩
      simp only [lineBand, mem_ofPred_eq, not_forall, not_not] at h
      obtain ⟨n, hn⟩ := h
      have hfl : ⌊(ζ x).2⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      refine ⟨by rw [hfl, hn]; simp, Or.inr fun m hm => ?_⟩
      have : ζ x = squareCentre (m, n) := Prod.ext hm hn
      rw [hfl, ← this]
      exact hζh x
  -- level lines
  have hsnd : ∀ {a b : F} (p : Path a b), (∀ t, (p t : M) ∈ c₂) → Θ _ _ p = 1 := by
    intro a b p hp
    rw [hΘi false p fun t => ?_]
    · simp [Φ]
    · obtain ⟨n, hn⟩ := (hΨ.preimage_level _ (hζh (p t))).1 (by rw [hζ]; exact hp t)
      intro k hk
      rw [hn] at hk
      have : ((2 * n : ℤ) : ℝ) = (2 * k + 1 : ℤ) := by push_cast; linarith
      rw [Int.cast_inj] at this
      omega
  -- the potential on the upright lines
  let pot : ℝ × ℝ → G := fun z => P (φ (nearVertex z))
  have hpot : g.IsInvariant pot := fun v hv z => by
    have e : nearVertex (z + ((v.1 : ℝ), (v.2 : ℝ))) = nearVertex z + v := by
      simp only [nearVertex, Prod.fst_add, Prod.snd_add, add_right_comm _ _ (1 / 2 : ℝ),
        Int.floor_add_intCast]
      rfl
    simp only [pot, e, hφinv _ v hv]
  have hfst : ∀ {a b : F} (p : Path a b), (∀ t, (p t : M) ∈ c₁) →
      Θ _ _ p = (pot (ζ a))⁻¹ * pot (ζ b) := by
    intro a b p hp
    have hc : Continuous p.extend := p.continuous_extend
    have hin : ∀ t, (p.extend t : M) ∈ c₁ := fun t => by
      obtain ⟨s, hs⟩ : p.extend t ∈ range p := p.extend_range ▸ mem_range_self t
      exact hs ▸ hp s
    have key := hΘ.segOn_eq_of_locally hc (fun t => hmem _) (fun t => pot (ζ (p.extend t)))
      (fun t => ?_) 0 1
    · rw [segOn_zero_one_eq Θ p fun t => (p.extend_apply t.2).symm] at key
      simpa using key
    set z := ζ (p.extend t)
    obtain ⟨m, hm⟩ := (hΨ.preimage_upright z (hζh _)).1 (by rw [hζ]; exact hin t)
    -- a set of the cover and a neighbourhood where the potential has its increments
    obtain ⟨i, V, hVo, hzV, hVU, hVh, hinc⟩ : ∃ (i : Bool) (V : Set (ℝ × ℝ)), IsOpen V ∧ z ∈ V ∧
        (∀ x : F, (x : M) ∈ Ψ '' V → x ∈ U i) ∧ V ⊆ g.holesᶜ ∧
          ∀ w ∈ V, (∃ k : ℤ, w.1 = k) →
            pot w = pot z * ((if i then cross z else 1)⁻¹ * (if i then cross w else 1)) := by
      have hcol : ∀ w : ℝ × ℝ, |w.1 - z.1| < 1 / 4 → (∃ k : ℤ, w.1 = k) →
          ⌊w.1 + 1 / 2⌋ = m := by
        rintro w hw ⟨k, hk⟩
        rw [hm, hk, abs_lt] at hw
        refine Int.floor_eq_iff.2 ⟨?_, ?_⟩ <;> linarith
      have hm' : ⌊z.1 + 1 / 2⌋ = m := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      have hcolo : IsOpen {w : ℝ × ℝ | |w.1 - z.1| < 1 / 4} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      by_cases hb : z ∈ lineBand
      · set n := ⌊z.2 + 1 / 2⌋
        have hn1 : (n : ℝ) < z.2 + 1 / 2 := lt_of_le_of_ne (Int.floor_le _) fun e =>
          hb (n - 1) (by push_cast; linarith)
        have hn2 : z.2 + 1 / 2 < n + 1 := Int.lt_floor_add_one _
        refine ⟨false, {w | |w.1 - z.1| < 1 / 4} ∩ {w | (n : ℝ) - 1 / 2 < w.2} ∩
          {w | w.2 < n + 1 / 2} ∩ lineBand, ((hcolo.inter (isOpen_lt continuous_const
            continuous_snd)).inter (isOpen_lt continuous_snd continuous_const)).inter
            isOpen_lineBand, ⟨⟨⟨by simp, ?_⟩, ?_⟩, hb⟩,
          fun x hx => hUband ▸ image_mono inter_subset_right hx,
          inter_subset_right.trans (lineBand_subset g), ?_⟩
        · show (n : ℝ) - 1 / 2 < z.2
          linarith
        · show z.2 < n + 1 / 2
          linarith
        rintro w ⟨⟨⟨hw0, hw1⟩, hw2⟩, -⟩ hwk
        simp only [mem_ofPred_eq] at hw0 hw1 hw2
        have : ⌊w.2 + 1 / 2⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
        simp only [pot, nearVertex, hcol w hw0 hwk, hm', this]
        simp [n]
      · simp only [lineBand, mem_ofPred_eq, not_forall, not_not] at hb
        obtain ⟨n, hn⟩ := hb
        have hfl : ⌊z.2⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
        have hzs : z ∈ gridStrip g := by
          refine ⟨by rw [hfl, hn]; simp, Or.inr fun k hk => ?_⟩
          rw [hfl, show squareCentre (k, n) = z from (Prod.ext hk hn).symm]
          exact hζh _
        refine ⟨true, {w | |w.1 - z.1| < 1 / 4} ∩ {w | (n : ℝ) < w.2} ∩
          {w | w.2 < n + 1} ∩ gridStrip g, ((hcolo.inter (isOpen_lt continuous_const
            continuous_snd)).inter (isOpen_lt continuous_snd continuous_const)).inter
            (isOpen_gridStrip g), ⟨⟨⟨by simp, ?_⟩, ?_⟩, hzs⟩,
          fun x hx => hUstrip ▸ image_mono inter_subset_right hx,
          inter_subset_right.trans (gridStrip_subset g), ?_⟩
        · show (n : ℝ) < z.2
          linarith
        · show z.2 < n + 1
          linarith
        rintro w ⟨⟨⟨hw0, hw1⟩, hw2⟩, -⟩ hwk
        simp only [mem_ofPred_eq] at hw0 hw1 hw2
        have hwf : ⌊w.2⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
        have hz' : ⌊z.2 + 1 / 2⌋ = n + 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hnext : P (φ (m, n + 1)) = P (φ (m, n)) * γ (φ (m, n)) := by
          rw [← hP, ← map_add, Prod.mk_add_mk, add_zero]
        simp only [pot, cross, nearVertex, footVertex, hcol w hw0 hwk, hm', hz', hwf, hfl,
          if_true]
        rw [if_neg (show ¬z.2 < n + 1 / 2 by linarith)]
        split_ifs with h
        · rw [show ⌊w.2 + 1 / 2⌋ = n from Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩, hnext]
          group
        · rw [show ⌊w.2 + 1 / 2⌋ = n + 1 from
            Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
          group
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (((hopen V hVh hVo).preimage hc).mem_nhds
      (⟨z, hzV, hζ _⟩ : p.extend t ∈ {x : F | (x : M) ∈ Ψ '' V}))
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    rw [segOn_eq_increment (hΘi i) hc.continuousOn (fun s hs => hVU _ (hball
      ((convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hu hs)))]
    obtain ⟨w, hw, e⟩ := hball hu
    have hwk := (hΨ.preimage_upright w (hVh hw)).1 (by rw [e]; exact hin u)
    simp only [Φ]
    rw [hdesc cross hcross _ w (hVh hw) e, hdesc pot hpot _ w (hVh hw) e, hinc w hw hwk,
      inv_mul_cancel_left]
  -- the homomorphism
  have hwhole : ∀ {a b : F} (p : Path a b) (t), p t ∈ ⋃ i, U i := fun p t => hmem _
  have hhom : ∀ {a b : F} (p q : Path a b), p.Homotopic q → Θ _ _ p = Θ _ _ q := fun p q h =>
    hΘ.2 p q (hwhole p) (hwhole q) (Path.Homotopic.of_forall_eq
      (p' := p.map (f := fun x : F => (⟨x, hmem x⟩ : ↥(⋃ i, U i))) (by fun_prop))
      (q' := q.map (f := fun x : F => (⟨x, hmem x⟩ : ↥(⋃ i, U i))) (by fun_prop))
      (fun t => rfl) (fun t => rfl) (h.map ⟨_, by fun_prop⟩))
  have h0 : ((0 : ℝ), (0 : ℝ)) ∉ g.holes := fun h =>
    lineBand_subset g (fun n e => by
      have : ((0 : ℤ) : ℝ) = (2 * n + 1 : ℤ) := by push_cast; linarith
      rw [Int.cast_inj] at this
      omega) h
  set x₀ : F := π _ h0
  let val : FundamentalGroup F x₀ → G := fun g' =>
    Quotient.liftOn g' (fun l : Path x₀ x₀ => (Θ _ _ l)⁻¹)
      fun l l' hl => congrArg Inv.inv (hhom l l' hl)
  have hmul : ∀ a b, val (a * b) = val a * val b := by
    intro a b
    induction a using Quotient.inductionOn with | _ l =>
    induction b using Quotient.inductionOn with | _ l' =>
    change (Θ _ _ (l'.trans l))⁻¹ = (Θ _ _ l)⁻¹ * (Θ _ _ l')⁻¹
    rw [hΘ.1 _ _ (hwhole _) (hwhole _), mul_inv_rev]
  have hkill : ∀ c : Set M, (∀ {y : F} (q : Path y y), (∀ t, (q t : M) ∈ c) → Θ _ _ q = 1) →
      KillsCurve (MonoidHom.mk' val hmul) c := by
    intro c hc y w q hq
    change (Θ _ _ ((w.trans q).trans w.symm))⁻¹ = 1
    rw [hΘ.1 _ _ (hwhole _) (hwhole _), hΘ.1 _ _ (hwhole _) (hwhole _), hc q hq, mul_one,
      ← hΘ.1 _ _ (hwhole _) (hwhole _),
      hhom _ (Path.refl _) ⟨(Path.Homotopy.reflTransSymm w).symm⟩,
      hΘ.of_forall_eq_const (hmem x₀) _ fun t => rfl, inv_one]
  refine ⟨x₀, MonoidHom.mk' val hmul, hkill c₁ fun q hq => ?_, hkill c₂ fun q hq => hsnd q hq,
    fun r => ?_⟩
  · rw [hfst q hq, inv_mul_cancel]
  -- a loop with one upright stretch
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨v, hv, hv2⟩ := hlevel
  have hline : ∀ z : ℝ × ℝ, (∃ k : ℤ, z.1 = k) ∨ (∃ k : ℤ, z.2 = k) → z ∉ g.holes := fun _ =>
    notMem_holes_of_integer g
  have hpath : ∀ a b : ℝ × ℝ, (∀ t : I, ((∃ k : ℤ, ((1 - (t : ℝ)) • a + (t : ℝ) • b).1 = k) ∨
      ∃ k : ℤ, ((1 - (t : ℝ)) • a + (t : ℝ) • b).2 = k)) → ∀ {x y : F},
      (x : M) = Ψ a → (y : M) = Ψ b →
      ∃ p : Path x y, ∀ t : I, (p t : M) = Ψ ((1 - (t : ℝ)) • a + (t : ℝ) • b) := by
    intro a b h x y hx hy
    refine ⟨⟨⟨fun t => π _ (hline _ (h t)), Continuous.subtype_mk ?_ _⟩, ?_, ?_⟩, fun t => rfl⟩
    · exact hΨ.continuousOn.comp_continuous (by fun_prop) fun t => hline _ (h t)
    · exact Subtype.ext (by simp [π, hx])
    · exact Subtype.ext (by simp [π, hy])
  have hA : ((m : ℝ), (0 : ℝ)) ∉ g.holes := hline _ (Or.inl ⟨m, rfl⟩)
  have hB : ((m : ℝ), (1 : ℝ)) ∉ g.holes := hline _ (Or.inl ⟨m, rfl⟩)
  obtain ⟨p₁, hp₁⟩ := hpath ((0 : ℝ), (0 : ℝ)) ((m : ℝ), (0 : ℝ))
    (fun t => Or.inr ⟨0, by simp⟩) (x := x₀) (y := π _ hA) rfl rfl
  obtain ⟨p₂, hp₂⟩ := hpath ((m : ℝ), (0 : ℝ)) ((m : ℝ), (1 : ℝ))
    (fun t => Or.inl ⟨m, by simp; ring⟩) (x := π _ hA) (y := π _ hB) rfl rfl
  have hend : Ψ ((v.1 : ℝ), (1 : ℝ)) = Ψ ((0 : ℝ), (0 : ℝ)) :=
    ((hΨ.apply_eq_iff _ _ h0 (hline _ (Or.inl ⟨v.1, rfl⟩))).2 ⟨v, hv, by simp [hv2]⟩).symm
  obtain ⟨p₃, hp₃⟩ := hpath ((m : ℝ), (1 : ℝ)) ((v.1 : ℝ), (1 : ℝ))
    (fun t => Or.inr ⟨1, by simp⟩) (x := π _ hB) (y := x₀) rfl hend.symm
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p₁.trans p₂).trans p₃)), ?_⟩
  change (Θ _ _ ((p₁.trans p₂).trans p₃))⁻¹ = _
  have hlev : ∀ a b : ℝ × ℝ, a.2 = b.2 → (∃ k : ℤ, a.2 = k) → ∀ t : ℝ,
      (1 - t) • a + t • b ∉ g.holes → Ψ ((1 - t) • a + t • b) ∈ c₂ :=
    fun a b e ⟨k, hk⟩ t ht =>
      (hΨ.preimage_level _ ht).2 ⟨k, by simp [← e, hk]; ring⟩
  rw [hΘ.1 _ _ (hwhole _) (hwhole _), hΘ.1 _ _ (hwhole _) (hwhole _),
    hsnd p₁ (fun t => by
      rw [hp₁]
      exact hlev ((0 : ℝ), (0 : ℝ)) ((m : ℝ), (0 : ℝ)) rfl ⟨0, by simp⟩ t
        (hline _ (Or.inr ⟨0, by simp⟩))),
    hsnd p₃ (fun t => by
      rw [hp₃]
      exact hlev ((m : ℝ), (1 : ℝ)) ((v.1 : ℝ), (1 : ℝ)) rfl ⟨1, by simp⟩ t
        (hline _ (Or.inr ⟨1, by simp⟩))),
    hfst p₂ (fun t => by
      rw [hp₂]
      exact (hΨ.preimage_upright _ (hline _ (Or.inl ⟨m, by simp; ring⟩))).2 ⟨m, by simp; ring⟩)]
  have hm : φ (m, 0) = (m : ZMod N) := by
    rw [show (m, (0 : ℤ)) = m • ((1, 0) : ℤ × ℤ) by simp, map_zsmul, hφ, zsmul_one]
  rw [hdesc pot hpot _ _ hA rfl, hdesc pot hpot _ _ hB rfl]
  have ea : nearVertex ((m : ℝ), (0 : ℝ)) = (m, 0) := by
    simp only [nearVertex, Prod.mk.injEq]
    constructor <;> rw [Int.floor_eq_iff] <;> constructor <;> push_cast <;> linarith
  have eb : nearVertex ((m : ℝ), (1 : ℝ)) = (m, 0) + (0, 1) := by
    simp only [nearVertex, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> rw [Int.floor_eq_iff] <;> constructor <;> push_cast <;> linarith
  simp only [pot, ea, eb, map_add, hP, hm]
  group

end Manifold3.SeifertIsotopy

end
