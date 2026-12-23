/-
The skein relation of two bands crossing twice on the checkerboard, from its pieces.
-/
import Canon.Lemmas.Skein.CheckerCross
import Canon.Lemmas.Skein.CheckerStairs
import Canon.Lemmas.Skein.LoopBand
import Canon.Lemmas.Skein.GridMixed

/-!
# Two bands crossing twice on the checkerboard

Let `π` be an orientation-preserving covering of an oriented 3-manifold by `ℝ³` with deck group
the checkerboard lattice.  The vertical bands over the two coordinate axes, the first above the
second, project to a framed link whose two components cross twice: at the image of the even
grid points and at the image of the odd ones.  Resolving both crossings gives four states.  Two
of them are the double staircases of `Canon.Lemmas.Skein.CheckerStairs`, which are two parallel
bands over a diagonal; the other two consist of a rounded square, a trivial component.  This
file assembles the resulting relation in the skein module,
`[L] = A² [L₀₀] + A⁻² [L∞∞] - 2 (A² + A⁻²) [∅]`.

## Main definitions and results

* `Skein.mixedState τ`: the state with the tile `τ` at the even grid points and a crossing at
  the odd ones.
* `Skein.IsLatticeCover.mk_doubleCrossBands`: the relation, given bands sweeping out the grid
  links of the two mixed states and the value of the rounded squares.
* `Skein.IsLatticeCover.mk_doubleCross`: the relation itself.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The state of the grid with the tile `τ` at the grid points `(a, b)` with `a + b` even and a
crossing at the others. -/
def mixedState (τ : Tile) (g : ℤ × ℤ) : Tile :=
  if 2 ∣ g.1 + g.2 then τ else Tile.cross

/-- The mixed state at a grid point with even coordinate sum. -/
theorem mixedState_of_dvd (τ : Tile) {g : ℤ × ℤ} (h : 2 ∣ g.1 + g.2) : mixedState τ g = τ :=
  if_pos h

/-- The mixed state at a grid point with odd coordinate sum. -/
theorem mixedState_of_not_dvd (τ : Tile) {g : ℤ × ℤ} (h : ¬ 2 ∣ g.1 + g.2) :
    mixedState τ g = Tile.cross :=
  if_neg h

/-- A mixed state is invariant under the checkerboard lattice. -/
theorem mixedState_add (τ : Tile) {m n : ℤ} (h : 2 ∣ m - n) (a b : ℤ) :
    mixedState τ (a + m, b + n) = mixedState τ (a, b) := by
  unfold mixedState
  have h1 : (2 : ℤ) ∣ a + m + (b + n) ↔ 2 ∣ a + b := by
    constructor <;> intro h' <;> omega
  simp only [h1]

/-- The state of rounded squares at a grid point where it carries a `0`-smoothing. -/
theorem loopState_of_dvd {e : ℤ} {g : ℤ × ℤ} (h : 2 ∣ g.1 + g.2 + e) :
    loopState e g = Tile.zero :=
  if_pos h

/-- The state of rounded squares at a grid point where it carries an `∞`-smoothing. -/
theorem loopState_of_not_dvd {e : ℤ} {g : ℤ × ℤ} (h : ¬ 2 ∣ g.1 + g.2 + e) :
    loopState e g = Tile.infty :=
  if_neg h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The skein triple at the odd grid points.**  Through an orientation-preserving covering of
a 3-manifold by `ℝ³` with deck group the checkerboard lattice, let a band sweep out the grid link
of the mixed state with the tile `τ` at the even grid points, the two strips of the crossing at
`(1, 0)` being lengthwise pieces of it up to the lattice.  Then this grid link and the grid
links of two states which carry `τ` at the even grid points and, at the odd ones, a
`0`-smoothing and an `∞`-smoothing form a skein triple. -/
theorem IsLatticeCover.isSkeinTriple_mixedState {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 6) (τ : Tile) {σ0 σi : ℤ × ℤ → Tile}
    (hper0 : ∀ m n : ℤ, 2 ∣ m - n → ∀ a b, σ0 (a + m, b + n) = σ0 (a, b))
    (hperi : ∀ m n : ℤ, 2 ∣ m - n → ∀ a b, σi (a + m, b + n) = σi (a, b))
    (h0 : ∀ a b : ℤ, σ0 (a, b) = if 2 ∣ a + b then τ else Tile.zero)
    (hi : ∀ a b : ℤ, σi (a, b) = if 2 ∣ a + b then τ else Tile.infty)
    {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hβ : IsBandFamilyMod checkerLattice ![β])
    (hsat : saturation checkerLattice (bandSet ![β]) = gridSet l (mixedState τ))
    (hover : ∃ t₀ v e : ℝ, v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      β (t₀ + v * t, e * s) - (!₂[(1 : ℝ), 0, 0] + l • overStrip (t, s)) ∈ checkerLattice)
    (hunder : ∃ t₀ v e : ℝ, v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      β (t₀ + v * t, e * s) - (!₂[(1 : ℝ), 0, 0] + l • underStrip (t, s)) ∈ checkerLattice)
    {Lp L0 Li : FramedLink I M} (hLp : (Lp : Set M) = π '' bandSet ![β])
    (hL0 : (L0 : Set M) = π '' gridSet l σ0) (hLi : (Li : Set M) = π '' gridSet l σi) :
    IsSkeinTriple o Lp L0 Li := by
  have hΓ : ∀ γ ∈ checkerLattice, ∃ m n : ℤ, γ = !₂[(m : ℝ), (n : ℝ), 0] :=
    fun γ hγ => exists_eq_vec_of_mem_checkerLattice hγ
  have hodd : ∀ a b : ℤ, !₂[((a - 1 : ℤ) : ℝ), ((b - 0 : ℤ) : ℝ), 0] ∉ checkerLattice →
      (2 : ℤ) ∣ a + b := by
    intro a b h
    rw [vec_mem_checkerLattice_iff] at h
    omega
  obtain ⟨t₀, v, e, hv, he, hov⟩ := hover
  obtain ⟨t₁, v₁, e₁, hv₁, he₁, hun⟩ := hunder
  refine hπ.isSkeinTriple_of_gridSet ho hl hl' hΓ (σp := mixedState τ) (σ0 := σ0) (σi := σi)
    (fun m n h => hper0 m n (vec_mem_checkerLattice_iff.1 h))
    (fun m n h => hperi m n (vec_mem_checkerLattice_iff.1 h)) 1 0
    (mixedState_of_not_dvd τ (by norm_num)) ?_ ?_ ?_ ?_ hβ hsat
    ⟨0, t₀, v, e, hv, he, fun t ht s hs => ?_⟩ ⟨0, t₁, v₁, e₁, hv₁, he₁, fun t ht s hs => ?_⟩
    hLp hL0 hLi
  · rw [h0, if_neg (by norm_num)]
  · rw [hi, if_neg (by norm_num)]
  · intro a b h
    rw [mixedState_of_dvd τ (hodd a b h), h0, if_pos (hodd a b h)]
  · intro a b h
    rw [mixedState_of_dvd τ (hodd a b h), hi, if_pos (hodd a b h)]
  · simpa using hov t ht s hs
  · simpa using hun t ht s hs

/-- Resolving two crossings: in a module, if `α β = 1` then
`α (α x + β (-(δ e))) + β (α (-(δ e)) + β y) = α² x + β² y - (2 δ) e`. -/
theorem smul_resolve_twice {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    {α β : R} (h : α * β = 1) (δ : R) (x y e : N) :
    α • (α • x + β • -(δ • e)) + β • (α • -(δ • e) + β • y) =
      α ^ 2 • x + β ^ 2 • y - (2 * δ) • e := by
  have h' : β * α = 1 := by rw [mul_comm, h]
  simp only [smul_add, smul_neg, smul_smul]
  rw [← mul_assoc, ← mul_assoc, h, h', one_mul, pow_two, pow_two, two_mul, add_smul]
  abel

/-- **The skein relation of two vertical bands crossing twice.**  Let `π` be an
orientation-preserving covering of an oriented 3-manifold by `ℝ³` with deck group the
checkerboard lattice.  Let `L` be the framed link which is the image of the vertical band over
the first axis between the heights `a` and `b` and of the vertical band over the second axis
between the lower heights `c` and `d`; let `L₀₀` be the image of two vertical bands over the
diagonal `q 0 = q 1`, one above the other, and `L∞∞` the image of two vertical bands over the
antidiagonal `q 0 = -q 1`.  Suppose that, at some scale `l`, the grid links of the two mixed
states are swept out by bands through the crossing at `(1, 0)`, and that the image of the grid
link of each state of rounded squares is a framed link of class `-(A² + A⁻²) [∅]`.  Then
`[L] = A² [L₀₀] + A⁻² [L∞∞] - 2 (A² + A⁻²) [∅]` in the skein module. -/
theorem IsLatticeCover.mk_doubleCrossBands [T2Space M] [IsManifold I ∞ M]
    {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) (R : Type*) [CommRing R] (A : Rˣ)
    {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6)
    (hmix : ∀ σ : ℤ × ℤ → Tile, (∀ a b : ℤ, Odd (a + b) → σ (a, b) = Tile.cross) →
      ((∀ a b : ℤ, Even (a + b) → σ (a, b) = Tile.zero) ∨
        (∀ a b : ℤ, Even (a + b) → σ (a, b) = Tile.infty)) →
      ∃ β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsBandFamilyMod checkerLattice ![β] ∧
        saturation checkerLattice (bandSet ![β]) = gridSet l σ ∧
        (∃ t₀ v e : ℝ, v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          β (t₀ + v * t, e * s) - (!₂[(1 : ℝ), 0, 0] + l • overStrip (t, s)) ∈ checkerLattice) ∧
        ∃ t₀ v e : ℝ, v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          β (t₀ + v * t, e * s) - (!₂[(1 : ℝ), 0, 0] + l • underStrip (t, s)) ∈ checkerLattice)
    (hloop : ∀ e : ℤ, ∃ Lo : FramedLink I M, (Lo : Set M) = π '' gridSet l (loopState e) ∧
      SkeinModule.mk o R A Lo =
        -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.mk o R A ∅)
    {a b c d a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a)
    (hab₀ : a₀ < b₀) (hcd₀ : c₀ < d₀) (hda₀ : d₀ < a₀) (hab₁ : a₁ < b₁) (hcd₁ : c₁ < d₁)
    (hda₁ : d₁ < a₁) {L L00 Lii : FramedLink I M}
    (hL : (L : Set M) = π '' ({q | q 1 = 0 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = 0 ∧ q 2 ∈ Icc c d}))
    (hL00 : (L00 : Set M) =
      π '' ({q | q 0 = q 1 ∧ q 2 ∈ Icc a₀ b₀} ∪ {q | q 0 = q 1 ∧ q 2 ∈ Icc c₀ d₀}))
    (hLii : (Lii : Set M) =
      π '' ({q | q 0 = -q 1 ∧ q 2 ∈ Icc a₁ b₁} ∪ {q | q 0 = -q 1 ∧ q 2 ∈ Icc c₁ d₁})) :
    SkeinModule.mk o R A L =
      (A : R) ^ 2 • SkeinModule.mk o R A L00 + ((A⁻¹ : Rˣ) : R) ^ 2 • SkeinModule.mk o R A Lii -
        (2 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) • SkeinModule.mk o R A ∅ := by
  have hΓ : ∀ γ ∈ checkerLattice, ∃ m n : ℤ, γ = !₂[(m : ℝ), (n : ℝ), 0] :=
    fun γ hγ => exists_eq_vec_of_mem_checkerLattice hγ
  have hodd : ∀ (τ : Tile) (a b : ℤ), Odd (a + b) → mixedState τ (a, b) = Tile.cross := by
    intro τ a b h
    refine mixedState_of_not_dvd τ ?_
    rw [← even_iff_two_dvd, Int.not_even_iff_odd]
    exact h
  have heven : ∀ (τ : Tile) (a b : ℤ), Even (a + b) → mixedState τ (a, b) = τ :=
    fun τ a b h => mixedState_of_dvd τ (even_iff_two_dvd.1 h)
  have hperm : ∀ (τ : Tile) (m n : ℤ), !₂[(m : ℝ), (n : ℝ), 0] ∈ checkerLattice →
      ∀ a b, mixedState τ (a + m, b + n) = mixedState τ (a, b) :=
    fun τ m n h => mixedState_add τ (vec_mem_checkerLattice_iff.1 h)
  -- the two mixed states
  obtain ⟨β0, hβ0, hsat0, hov0, hun0⟩ := hmix (mixedState Tile.zero) (hodd Tile.zero)
    (Or.inl (heven Tile.zero))
  obtain ⟨βi, hβi, hsati, hovi, huni⟩ := hmix (mixedState Tile.infty) (hodd Tile.infty)
    (Or.inr (heven Tile.infty))
  have hL0X : (hπ.link hβ0 : Set M) = π '' gridSet l (mixedState Tile.zero) := by
    rw [IsLatticeCover.coe_link]
    refine hπ.image_eq_of_saturation_eq ?_
    rw [hsat0, saturation_gridSet hΓ l (hperm Tile.zero)]
  have hLiX : (hπ.link hβi : Set M) = π '' gridSet l (mixedState Tile.infty) := by
    rw [IsLatticeCover.coe_link]
    refine hπ.image_eq_of_saturation_eq ?_
    rw [hsati, saturation_gridSet hΓ l (hperm Tile.infty)]
  -- the constant smoothed states and the rounded squares
  obtain ⟨L00', hL00'⟩ := hπ.exists_framedLink_gridSet_zero (I := I) hl hl'.le
  obtain ⟨Lii', hLii'⟩ := hπ.exists_framedLink_gridSet_infty (I := I) hl hl'.le
  obtain ⟨Lo0, hLo0, hval0⟩ := hloop 0
  obtain ⟨Lo1, hLo1, hval1⟩ := hloop 1
  -- the triple at the even grid points
  have hbX := isBandFamilyMod_checkerCrossBands hl (by linarith : l < 1 / 2)
  have T1 : IsSkeinTriple o (hπ.link hbX) (hπ.link hβ0) (hπ.link hβi) := by
    refine hπ.isSkeinTriple_of_gridSet ho hl hl' hΓ (σp := fun _ => Tile.cross)
      (σ0 := mixedState Tile.zero) (σi := mixedState Tile.infty) (hperm Tile.zero)
      (hperm Tile.infty) 0 0 rfl (mixedState_of_dvd _ (by norm_num))
      (mixedState_of_dvd _ (by norm_num)) ?_ ?_ hbX
      (saturation_checkerCrossBands hl (by linarith))
      (checkerCrossBands_sub_overStrip_mem hl hl') (checkerCrossBands_sub_underStrip_mem hl hl')
      rfl hL0X hLiX
    · intro a b h
      rw [vec_mem_checkerLattice_iff] at h
      exact (mixedState_of_not_dvd _ (by show ¬ (2 : ℤ) ∣ a + b; omega)).symm
    · intro a b h
      rw [vec_mem_checkerLattice_iff] at h
      exact (mixedState_of_not_dvd _ (by show ¬ (2 : ℤ) ∣ a + b; omega)).symm
  -- the two triples at the odd grid points
  have T2 : IsSkeinTriple o (hπ.link hβ0) L00' Lo0 := by
    refine hπ.isSkeinTriple_mixedState ho hl hl' Tile.zero (σ0 := fun _ => Tile.zero)
      (σi := loopState 0) (fun _ _ _ _ _ => rfl) (fun m n h => loopState_add 0 h) ?_ ?_ hβ0 hsat0
      hov0 hun0 rfl hL00' hLo0
    · intro a b
      split_ifs <;> rfl
    · intro a b
      unfold loopState
      simp only [add_zero]
  have T3 : IsSkeinTriple o (hπ.link hβi) Lo1 Lii' := by
    refine hπ.isSkeinTriple_mixedState ho hl hl' Tile.infty (σ0 := loopState 1)
      (σi := fun _ => Tile.infty) (fun m n h => loopState_add 1 h) (fun _ _ _ _ _ => rfl) ?_ ?_
      hβi hsati hovi huni rfl hLo1 hLii'
    · intro a b
      by_cases h : (2 : ℤ) ∣ a + b
      · rw [if_pos h]
        exact loopState_of_not_dvd (by show ¬ (2 : ℤ) ∣ a + b + 1; omega)
      · rw [if_neg h]
        exact loopState_of_dvd (by show (2 : ℤ) ∣ a + b + 1; omega)
    · intro a b
      split_ifs <;> rfl
  -- the isotopies
  have h1 : L.BandIsotopic (hπ.link hbX) :=
    hπ.bandIsotopic_checkerCrossBands hl (by linarith) hab hcd hda hL rfl
  have h2 : L00'.BandIsotopic L00 :=
    hπ.bandIsotopic_gridSet_zero hl hl'.le hab₀ hcd₀ hda₀ hL00' hL00
  have h3 : Lii'.BandIsotopic Lii :=
    hπ.bandIsotopic_gridSet_infty hl hl'.le hab₁ hcd₁ hda₁ hLii' hLii
  rw [SkeinModule.mk_eq_of_isotopic o R A h1.isotopic, SkeinModule.mk_skeinTriple o R A T1,
    SkeinModule.mk_skeinTriple o R A T2, SkeinModule.mk_skeinTriple o R A T3, hval0, hval1,
    SkeinModule.mk_eq_of_isotopic o R A h2.isotopic,
    SkeinModule.mk_eq_of_isotopic o R A h3.isotopic, neg_smul]
  exact smul_resolve_twice (Units.mul_inv A) _ _ _ _

/-- **Two bands crossing twice on the checkerboard.**  Through an orientation-preserving covering
of a 3-manifold by `ℝ³` whose deck group is the checkerboard lattice, the vertical bands over
the two coordinate axes, the first above the second, project to a framed link `L` with
`[L] = A² [L₀₀] + A⁻² [L∞∞] - 2 (A² + A⁻²) [∅]`, where `L₀₀` and `L∞∞` are the images of two
vertical bands at different heights over the diagonal and over the antidiagonal. -/
theorem IsLatticeCover.mk_doubleCross [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) (R : Type*) [CommRing R] (A : Rˣ)
    {a b c d a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a)
    (hab₀ : a₀ < b₀) (hcd₀ : c₀ < d₀) (hda₀ : d₀ < a₀) (hab₁ : a₁ < b₁) (hcd₁ : c₁ < d₁)
    (hda₁ : d₁ < a₁) {L L00 Lii : FramedLink I M}
    (hL : (L : Set M) = π '' ({q | q 1 = 0 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = 0 ∧ q 2 ∈ Icc c d}))
    (hL00 : (L00 : Set M) =
      π '' ({q | q 0 = q 1 ∧ q 2 ∈ Icc a₀ b₀} ∪ {q | q 0 = q 1 ∧ q 2 ∈ Icc c₀ d₀}))
    (hLii : (Lii : Set M) =
      π '' ({q | q 0 = -q 1 ∧ q 2 ∈ Icc a₁ b₁} ∪ {q | q 0 = -q 1 ∧ q 2 ∈ Icc c₁ d₁})) :
    SkeinModule.mk o R A L =
      (A : R) ^ 2 • SkeinModule.mk o R A L00 + ((A⁻¹ : Rˣ) : R) ^ 2 • SkeinModule.mk o R A Lii -
        (2 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) • SkeinModule.mk o R A ∅ := by
  obtain ⟨l, hl, hl', hmix⟩ := exists_mixedBand
  have hl6 : l < 1 / 6 := by linarith
  have e1 : (!₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) =
      !₂[(1 : ℝ), 0, 0] := by
    rw [Int.cast_one, Int.cast_zero]
  refine hπ.mk_doubleCrossBands ho R A hl hl6 (fun σ h1 h2 => ?_) (fun e => ?_) hab hcd hda hab₀
    hcd₀ hda₀ hab₁ hcd₁ hda₁ hL hL00 hLii
  · obtain ⟨β, hβ, hsat, ⟨i, t₀, v, e, hv, he, hov⟩, ⟨j, t₁, v', e', hv', he', hun⟩⟩ :=
      hmix l hl le_rfl σ h1 h2
    refine ⟨β, hβ, hsat, ⟨t₀, v, e, hv, he, fun t ht s hs => ?_⟩,
      ⟨t₁, v', e', hv', he', fun t ht s hs => ?_⟩⟩
    · have h := hov t ht s hs
      rw [Subsingleton.elim i 0, e1] at h
      exact h
    · have h := hun t ht s hs
      rw [Subsingleton.elim j 0, e1] at h
      exact h
  · obtain ⟨Lo, hLo, hval⟩ := hπ.exists_mk_gridSet_loopState ho R A hl hl6 e
    refine ⟨Lo, hLo, ?_⟩
    rw [hval, neg_smul, sq, sq]

end Skein
