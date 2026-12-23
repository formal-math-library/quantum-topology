/-
The push-off sign of the double of a family of bands.
-/
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.LinkingSign.Defs
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.SubBand

/-!
# The push-off sign of a double

The *double* of a family of bands `b` consists of the two lengthwise sub-bands of quarter width
of every band about its curves at the levels `-1/2` and `1/2`.  Its centre lines are these
curves, and its upper edges are the curves of the bands of `b` at the levels `-1/4` and `3/4`.

In an oriented three-manifold all the level curves `s ↦ b i (s, t)` of one band at levels other
than `-1/2` and `1/2` are freely homotopic in the complement of the centre lines of the double:
a level is moved inside the band as long as it does not meet a centre line, and it is carried
across a centre line by a half turn around it in a tube along that line.  A path transport with
values in a commutative group takes the same value on freely homotopic loops.  Hence the two
upper edges of the double which belong to one band of `b` have the same value under every path
transport on the complement of the centre lines of the double, and for the group of signs the
product of the values over all upper edges is `1`.

## Main definitions and results

* `PathTransport.toFun_eq_of_freeHomotopy`: a path transport with values in a commutative group
  is constant on freely homotopic loops.
* `Skein.doubleBand`: the double of a family of bands; `Skein.IsBandFamily.doubleBand`,
  `Skein.bandSet_doubleBand`, `Skein.bandSet_doubleBand_widthAffine`: it is a family of bands,
  sweeping out the union of the two families of quarter sub-bands.
* `Skein.IsBandFamily.exists_freeHomotopy_level_slide`,
  `Skein.IsBandFamily.exists_freeHomotopy_level_turn`: the two free homotopies of level curves in
  the complement of the centre lines of the double.
* `Skein.IsBandFamily.toFun_eq_of_level`: a path transport with values in a commutative group on
  the complement of the centre lines of the double takes the same value on any two level curves
  of one band.
* `Skein.IsBandFamily.pushOffSign_doubleBand`: the push-off sign of the double is `1`, for every
  path transport with values in the signs on the complement of its centre lines.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace PathTransport

open unitInterval

variable {X : Type*} [TopologicalSpace X] {G : Type*} [CommGroup G]

/-- **Free homotopy invariance.**  A path transport with values in a commutative group takes
the same value on two loops which are joined by a family of loops: a continuous map `K` of the
square whose restrictions `s ↦ K (r, s)` are closed curves, the first of them the loop `g₀` and
the last the loop `g₁`. -/
theorem toFun_eq_of_freeHomotopy (τ : PathTransport X G) (K : C(I × I, X))
    (hK : ∀ r, K (r, 0) = K (r, 1)) {y₀ y₁ : X} (g₀ : Path y₀ y₀) (g₁ : Path y₁ y₁)
    (h₀ : ∀ s, g₀ s = K (0, s)) (h₁ : ∀ s, g₁ s = K (1, s)) : τ.toFun g₀ = τ.toFun g₁ := by
  let f : C(I, X) := ⟨fun s => K (0, s), by fun_prop⟩
  let g : C(I, X) := ⟨fun s => K (1, s), by fun_prop⟩
  let F : f.Homotopy g :=
    { toContinuousMap := K
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  have h := τ.map_homotopic (Path.Homotopic.map_trans_evalAt F Path.id)
  rw [τ.map_trans, τ.map_trans] at h
  have e₀ : τ.toFun (Path.id.map (map_continuous f)) = τ.toFun g₀ :=
    τ.toFun_congr _ _ fun s => (h₀ s).symm
  have e₁ : τ.toFun (Path.id.map (map_continuous g)) = τ.toFun g₁ :=
    τ.toFun_congr _ _ fun s => (h₁ s).symm
  have e₂ : τ.toFun (F.evalAt 1) = τ.toFun (F.evalAt 0) :=
    τ.toFun_congr _ _ fun r => (hK r).symm
  rw [e₀, e₁, e₂, mul_comm] at h
  exact mul_left_cancel h

/-- Free homotopy invariance for a path transport on the complement of a set: the family of
loops is a continuous map of the square into the space which avoids the set. -/
theorem toFun_eq_of_freeHomotopy_compl {C : Set X} (τ : PathTransport ↥Cᶜ G) (K : C(I × I, X))
    (hK : ∀ r, K (r, 0) = K (r, 1)) (hC : ∀ p, K p ∉ C) {y₀ y₁ : ↥Cᶜ} (g₀ : Path y₀ y₀)
    (g₁ : Path y₁ y₁) (h₀ : ∀ s, (g₀ s : X) = K (0, s)) (h₁ : ∀ s, (g₁ s : X) = K (1, s)) :
    τ.toFun g₀ = τ.toFun g₁ :=
  τ.toFun_eq_of_freeHomotopy ⟨fun p => ⟨K p, hC p⟩, K.continuous.subtype_mk _⟩
    (fun r => Subtype.ext (hK r)) g₀ g₁ (fun s => Subtype.ext (h₀ s)) fun s => Subtype.ext (h₁ s)

end PathTransport

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The **double** of a family of bands: the two lengthwise sub-bands of quarter width of every
band about its curves at the levels `-1/2` and `1/2`; first the sub-bands about the level
`-1/2`, then those about the level `1/2`. -/
def doubleBand (b : Fin n → ℝ × ℝ → M) : Fin (n + n) → ℝ × ℝ → M :=
  Fin.append (fun i p => b i (p.1, -1/2 + p.2/4)) fun i p => b i (p.1, 1/2 + p.2/4)

omit [TopologicalSpace M] in
/-- The first half of the double: the sub-bands about the level `-1/2`. -/
theorem doubleBand_castAdd (b : Fin n → ℝ × ℝ → M) (i : Fin n) (p : ℝ × ℝ) :
    doubleBand b (Fin.castAdd n i) p = b i (p.1, -1/2 + p.2/4) := by
  rw [doubleBand, Fin.append_left]

omit [TopologicalSpace M] in
/-- The second half of the double: the sub-bands about the level `1/2`. -/
theorem doubleBand_natAdd (b : Fin n → ℝ × ℝ → M) (i : Fin n) (p : ℝ × ℝ) :
    doubleBand b (Fin.natAdd n i) p = b i (p.1, 1/2 + p.2/4) := by
  rw [doubleBand, Fin.append_right]

omit [TopologicalSpace M] in
/-- The double of a family of bands sweeps out the union of the sets of the two families of
quarter sub-bands. -/
theorem bandSet_doubleBand (b : Fin n → ℝ × ℝ → M) :
    bandSet (doubleBand b) = bandSet (fun i p => b i (p.1, -1/2 + p.2/4)) ∪
      bandSet (fun i p => b i (p.1, 1/2 + p.2/4)) :=
  bandSet_append _ _

omit [TopologicalSpace M] in
/-- The set of the double, with the quarter sub-bands written through `Skein.widthAffine`. -/
theorem bandSet_doubleBand_widthAffine (b : Fin n → ℝ × ℝ → M) :
    bandSet (doubleBand b) = bandSet (fun i p => b i (widthAffine (-1/2) (1/4) p)) ∪
      bandSet (fun i p => b i (widthAffine (1/2) (1/4) p)) := by
  have h : ∀ c : ℝ, (fun (i : Fin n) (p : ℝ × ℝ) => b i (widthAffine c (1/4) p)) =
      fun i p => b i (p.1, c + p.2/4) := fun c => by
    funext i p
    rw [widthAffine, show c + 1/4 * p.2 = c + p.2/4 by ring]
  rw [bandSet_doubleBand, h, h]

omit [TopologicalSpace M] in
/-- The centre lines of the double are the curves of the bands at the levels `-1/2` and `1/2`. -/
theorem mem_coreSet_doubleBand {b : Fin n → ℝ × ℝ → M} {x : M} :
    x ∈ coreSet (doubleBand b) ↔ ∃ i s, b i (s, -1/2) = x ∨ b i (s, 1/2) = x := by
  constructor
  · rintro ⟨k, s, rfl⟩
    induction k using Fin.addCases with
    | left i => exact ⟨i, s, Or.inl (by rw [doubleBand_castAdd]; norm_num)⟩
    | right i => exact ⟨i, s, Or.inr (by rw [doubleBand_natAdd]; norm_num)⟩
  · rintro ⟨i, s, h | h⟩
    · exact ⟨Fin.castAdd n i, s, by rw [doubleBand_castAdd, ← h]; norm_num⟩
    · exact ⟨Fin.natAdd n i, s, by rw [doubleBand_natAdd, ← h]; norm_num⟩

namespace IsBandFamily

variable {b : Fin n → ℝ × ℝ → M}

/-- The lengthwise sub-bands of quarter width about the curves at a level `c` with `|c| ≤ 1/2`
form a family of bands. -/
theorem quarterBand (hb : IsBandFamily I b) {c : ℝ} (hc : |c| ≤ 1/2) :
    IsBandFamily I fun (i : Fin n) (p : ℝ × ℝ) => b i (p.1, c + p.2/4) := by
  have h := bandConditions_comp_widthAffine (W := {t : ℝ | |t| ≤ 1}) (W' := {t : ℝ | |t| ≤ 1}) hb
    id (fun _ => c) (fun _ => 1/4) (fun _ => by norm_num)
    (fun _ t (ht : |t| ≤ 1) => by
      change |c + 1/4 * t| ≤ 1
      rw [abs_le] at hc ht ⊢
      constructor <;> linarith [ht.1, ht.2, hc.1, hc.2])
    (fun j j' hjj' _ _ _ _ _ => hjj')
  have e : (fun (i : Fin n) (p : ℝ × ℝ) => b i (p.1, c + p.2/4)) =
      fun j p => b (id j) (widthAffine c (1/4) p) := by
    funext i p
    rw [widthAffine, id, show c + 1/4 * p.2 = c + p.2/4 by ring]
  rw [e]
  exact h

/-- The double of a family of bands is a family of bands. -/
theorem doubleBand (hb : IsBandFamily I b) : IsBandFamily I (doubleBand b) := by
  refine (hb.quarterBand (c := -1/2) (by norm_num [abs_le])).append
    (hb.quarterBand (c := 1/2) (by norm_num [abs_le])) (Set.disjoint_left.2 ?_)
  rintro x ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', h⟩
  rw [abs_le] at ht ht'
  have h' := (hb.2.2.2.1 j i s' (1/2 + t'/4) s (-1/2 + t/4)
    (by rw [abs_le]; constructor <;> linarith [ht'.1, ht'.2])
    (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) h).2.1
  linarith [ht.1, ht.2, ht'.1, ht'.2]

/-- A point of a band at a level other than `-1/2` and `1/2` is on no centre line of the
double. -/
theorem notMem_coreSet_doubleBand (hb : IsBandFamily I b) (i : Fin n) (s : ℝ) {t : ℝ}
    (ht : |t| ≤ 1) (h₁ : t ≠ -1/2) (h₂ : t ≠ 1/2) : b i (s, t) ∉ coreSet (Skein.doubleBand b) := by
  rw [mem_coreSet_doubleBand]
  rintro ⟨j, s', h | h⟩
  · exact h₁ (hb.2.2.2.1 j i s' (-1/2) s t (by norm_num [abs_le]) ht h).2.1.symm
  · exact h₂ (hb.2.2.2.1 j i s' (1/2) s t (by norm_num [abs_le]) ht h).2.1.symm

/-- The closed curve of the `i`-th band at a level other than `-1/2` and `1/2`, as a loop in
the complement of the centre lines of the double. -/
def doubleLevelLoop (hb : IsBandFamily I b) (i : Fin n) (t : ℝ) (ht : |t| ≤ 1) (h₁ : t ≠ -1/2)
    (h₂ : t ≠ 1/2) :
    Path (⟨b i (0, t), hb.notMem_coreSet_doubleBand i 0 ht h₁ h₂⟩ :
      ↥(coreSet (Skein.doubleBand b))ᶜ) ⟨b i (0, t), hb.notMem_coreSet_doubleBand i 0 ht h₁ h₂⟩ :=
  (hb.levelLoop i t).subtypeMk fun s => hb.notMem_coreSet_doubleBand i s ht h₁ h₂

/-- **Sliding a level inside a band.**  Two level curves of one band such that no level between
them is `-1/2` or `1/2` are joined by a family of closed curves in the complement of the centre
lines of the double: the level curves between them. -/
theorem exists_freeHomotopy_level_slide (hb : IsBandFamily I b) (i : Fin n) {t₁ t₂ : ℝ}
    (h : ∀ t ∈ uIcc t₁ t₂, |t| ≤ 1 ∧ t ≠ -1/2 ∧ t ≠ 1/2) :
    ∃ K : C(unitInterval × unitInterval, M), (∀ r, K (r, 0) = K (r, 1)) ∧
      (∀ s : unitInterval, K (0, s) = b i (s, t₁)) ∧
      (∀ s : unitInterval, K (1, s) = b i (s, t₂)) ∧ ∀ p, K p ∉ coreSet (Skein.doubleBand b) := by
  refine ⟨⟨fun p : unitInterval × unitInterval =>
      b i ((p.2 : ℝ), (1 - (p.1 : ℝ)) * t₁ + (p.1 : ℝ) * t₂),
    (hb.1 i).continuous.comp (by fun_prop)⟩, fun r => ?_, fun s => ?_, fun s => ?_, fun p => ?_⟩
  · have h1 := hb.2.1 i 0 ((1 - (r : ℝ)) * t₁ + (r : ℝ) * t₂)
    rw [zero_add] at h1
    simpa using h1.symm
  · simp
  · simp
  · have hm : (1 - (p.1 : ℝ)) * t₁ + (p.1 : ℝ) * t₂ ∈ uIcc t₁ t₂ := by
      have h0 := p.1.2.1
      have h1 := p.1.2.2
      rcases le_total t₁ t₂ with h12 | h12
      · rw [uIcc_of_le h12]
        constructor <;> nlinarith
      · rw [uIcc_of_ge h12]
        constructor <;> nlinarith
    obtain ⟨ha, hb1, hb2⟩ := h _ hm
    exact hb.notMem_coreSet_doubleBand i _ ha hb1 hb2

/-- The closed curve of a band at a fixed level is a compact set. -/
theorem isCompact_range_level (hb : IsBandFamily I b) (i : Fin n) (t : ℝ) :
    IsCompact (range fun s : ℝ => b i (s, t)) := by
  have hper : Function.Periodic (fun s : ℝ => b i (s, t)) 1 := fun s => hb.2.1 i s t
  rw [← hper.image_Icc one_pos 0]
  exact isCompact_Icc.image ((hb.1 i).continuous.comp (by fun_prop))

variable [T2Space M] [IsManifold I ∞ M]

/-- **A half turn around a centre line of the double.**  In an oriented three-manifold, for a
level `c` which is `-1/2` or `1/2` there is `ε > 0` such that the curves of a band at the levels
`c - ε` and `c + ε` are joined by a family of closed curves in the complement of the centre
lines of the double: the curves at distance `ε` from the centre line at the level `c`, in a
tube along it, on a half circle around it. -/
theorem exists_freeHomotopy_level_turn (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (i : Fin n) {c : ℝ}
    (hc : c = -1/2 ∨ c = 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∃ K : C(unitInterval × unitInterval, M), (∀ r, K (r, 0) = K (r, 1)) ∧
      (∀ s : unitInterval, K (0, s) = b i (s, c - ε)) ∧
      (∀ s : unitInterval, K (1, s) = b i (s, c + ε)) ∧
      ∀ p, K p ∉ coreSet (Skein.doubleBand b) := by
  have hc1 : |c| ≤ 1 := by rcases hc with rfl | rfl <;> norm_num [abs_le]
  have hc0 : c ≠ -c := by rcases hc with rfl | rfl <;> norm_num
  have hcc : -c = -1/2 ∨ -c = 1/2 := by rcases hc with rfl | rfl <;> norm_num
  -- the band about the centre line at the level `c`
  set b' : ℝ × ℝ → M := fun p => b i (widthAffine c 1 p) with hb'
  have hb's : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b' := (hb.1 i).comp (contDiff_widthAffine c 1).contMDiff
  have hb'0 : ∀ s, b' (s, 0) = b i (s, c) := fun s => by
    simp only [hb', widthAffine_apply, mul_zero, add_zero]
  have hper : ∀ s t, b' (s + 1, t) = b' (s, t) := fun s t => hb.2.1 i s _
  have hinj : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b' (s, 0)) := fun s =>
    injective_mfderiv_comp_widthAffine (hb.1 i) c one_ne_zero (s, 0)
      (by
        rw [widthAffine_apply, mul_zero, add_zero]
        exact hb.2.2.1 i s c hc1)
  have hint : ∀ s, I.IsInteriorPoint (b' (s, 0)) := fun s => by
    rw [hb'0]
    exact hb.2.2.2.2 i s c hc1
  have hcore : ∀ s s', b' (s, 0) = b' (s', 0) → ∃ k : ℤ, s' = s + k := fun s s' h => by
    rw [hb'0, hb'0] at h
    exact (hb.2.2.2.1 i i s c s' c hc1 hc1 h).2.2
  obtain ⟨Ψ, hΨ, hΨper, hΨb, hpres⟩ := CoreTube.exists_preservesAt_axis o hE hb's hper hinj hint
  have hax : ∀ s : ℝ, Ψ !₂[s, 0, 0] = b' (s, 0) := fun s => by
    rw [hΨb _ (by simp)]
    simp
  -- the other centre lines of the double
  set D : Set M := (⋃ j, range fun s : ℝ => b j (s, -c)) ∪
    ⋃ j ∈ {j : Fin n | j ≠ i}, range fun s : ℝ => b j (s, c) with hD
  have hDc : IsClosed D :=
    ((isCompact_iUnion fun j => hb.isCompact_range_level j (-c)).union
      ((Set.toFinite {j : Fin n | j ≠ i}).isCompact_biUnion fun j _ =>
        hb.isCompact_range_level j c)).isClosed
  have hbD : ∀ s, b' (s, 0) ∈ Dᶜ := by
    intro s hs
    rw [hb'0] at hs
    rcases hs with hs | hs
    · obtain ⟨j, s', h⟩ := mem_iUnion.1 hs
      exact hc0 (hb.2.2.2.1 j i s' (-c) s c (by rwa [abs_neg]) hc1 h).2.1.symm
    · obtain ⟨j, hj, s', h⟩ := mem_iUnion₂.1 hs
      exact hj (hb.2.2.2.1 j i s' c s c hc1 hc1 h).1
  have hDcore : ∀ x ∈ coreSet (Skein.doubleBand b), x ∈ D ∨ ∃ s, x = b' (s, 0) := by
    intro x hx
    obtain ⟨j, s, h⟩ := mem_coreSet_doubleBand.1 hx
    have key : ∀ c' : ℝ, c' = c ∨ c' = -c → b j (s, c') = x → x ∈ D ∨ ∃ s, x = b' (s, 0) := by
      rintro c' (rfl | rfl) h
      · by_cases hj : j = i
        · subst hj
          exact Or.inr ⟨s, by rw [hb'0, h]⟩
        · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, s, h⟩))
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨j, s, h⟩))
    rcases h with h | h
    · exact key _ (by rcases hc with rfl | rfl <;> norm_num) h
    · exact key _ (by rcases hc with rfl | rfl <;> norm_num) h
  obtain ⟨r₀, hr₀, hbox, hinjbox⟩ := CoreTube.exists_pos_forall_preservesAt_box hΨ hΨper hax
    hpres hcore hDc.isOpen_compl hbD
  set ε : ℝ := min r₀ (1/4) with hε
  have hε0 : 0 < ε := lt_min hr₀ (by norm_num)
  have hεr : ε ≤ r₀ := min_le_left _ _
  -- the family of curves
  have hq : Continuous fun p : unitInterval × unitInterval =>
      (!₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
        ε * Real.sin (Real.pi * (p.1 : ℝ))] : EuclideanSpace ℝ (Fin 3)) := by
    have h : (fun p : unitInterval × unitInterval =>
        (!₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
          ε * Real.sin (Real.pi * (p.1 : ℝ))] : EuclideanSpace ℝ (Fin 3))) = fun p =>
        (p.2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
          (-ε * Real.cos (Real.pi * (p.1 : ℝ))) •
            (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) +
          (ε * Real.sin (Real.pi * (p.1 : ℝ))) •
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by
      funext p
      ext j
      fin_cases j <;> simp
    rw [h]
    fun_prop
  have hy : ∀ r : ℝ, |-ε * Real.cos (Real.pi * r)| ≤ r₀ := fun r => by
    rw [abs_mul, abs_neg, abs_of_pos hε0]
    nlinarith [Real.abs_cos_le_one (Real.pi * r), abs_nonneg (Real.cos (Real.pi * r))]
  have hz : ∀ r : ℝ, |ε * Real.sin (Real.pi * r)| ≤ r₀ := fun r => by
    rw [abs_mul, abs_of_pos hε0]
    nlinarith [Real.abs_sin_le_one (Real.pi * r), abs_nonneg (Real.sin (Real.pi * r))]
  refine ⟨ε, hε0, min_le_right _ _, ⟨fun p => Ψ !₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
    ε * Real.sin (Real.pi * (p.1 : ℝ))], hΨ.continuous.comp hq⟩, fun r => ?_, fun s => ?_,
    fun s => ?_, fun p hp => ?_⟩
  · change Ψ !₂[((0 : unitInterval) : ℝ), _, _] = Ψ !₂[((1 : unitInterval) : ℝ), _, _]
    rw [← hΨper]
    congr 1
    ext j
    fin_cases j <;> simp
  · change Ψ !₂[(s : ℝ), -ε * Real.cos (Real.pi * ((0 : unitInterval) : ℝ)),
      ε * Real.sin (Real.pi * ((0 : unitInterval) : ℝ))] = _
    rw [hΨb _ (by simp)]
    simp only [hb', widthAffine_apply]
    congr 2
    simp
    ring
  · change Ψ !₂[(s : ℝ), -ε * Real.cos (Real.pi * ((1 : unitInterval) : ℝ)),
      ε * Real.sin (Real.pi * ((1 : unitInterval) : ℝ))] = _
    rw [hΨb _ (by simp)]
    simp only [hb', widthAffine_apply]
    congr 2
    simp
  · change Ψ !₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
      ε * Real.sin (Real.pi * (p.1 : ℝ))] ∈ coreSet (Skein.doubleBand b) at hp
    set q : EuclideanSpace ℝ (Fin 3) := !₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
      ε * Real.sin (Real.pi * (p.1 : ℝ))] with hqdef
    have hq1 : |q 1| ≤ r₀ := by
      simpa [hqdef] using hy (p.1 : ℝ)
    have hq2 : |q 2| ≤ r₀ := by
      simpa [hqdef] using hz (p.1 : ℝ)
    rcases hDcore _ hp with hD' | ⟨s', hs'⟩
    · exact (hbox q hq1 hq2).2 hD'
    · rw [← hax s'] at hs'
      obtain ⟨k, hk⟩ := hinjbox q !₂[s', 0, 0] hq1 hq2 (by simp [hr₀.le]) (by simp [hr₀.le]) hs'
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
      simp [hqdef] at h1 h2
      have hcs := Real.sin_sq_add_cos_sq (Real.pi * (p.1 : ℝ))
      rcases h1 with h1 | h1
      · exact hε0.ne' h1
      · rcases h2 with h2 | h2
        · exact hε0.ne' h2
        · rw [h1, h2] at hcs
          norm_num at hcs

/-- **Level curves of a band have the same transport off the centre lines of the double.**  In
an oriented three-manifold, a path transport with values in a commutative group on the
complement of the centre lines of the double of a family of bands takes the same value on any
two loops which run once along curves of one band at levels other than `-1/2` and `1/2`. -/
theorem toFun_eq_of_level {G : Type*} [CommGroup G] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b)
    (τ : PathTransport ↥(coreSet (Skein.doubleBand b))ᶜ G) (i : Fin n) {t₁ t₂ : ℝ}
    (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1) (h₁ : |t₁| ≠ 1/2) (h₂ : |t₂| ≠ 1/2)
    {y₁ y₂ : ↥(coreSet (Skein.doubleBand b))ᶜ} (g₁ : Path y₁ y₁) (g₂ : Path y₂ y₂)
    (hg₁ : ∀ s : unitInterval, (g₁ s : M) = b i (s, t₁))
    (hg₂ : ∀ s : unitInterval, (g₂ s : M) = b i (s, t₂)) :
    τ.toFun g₁ = τ.toFun g₂ := by
  -- the value on the level `t` as a function of `t`
  have hne : ∀ {t : ℝ}, |t| ≠ 1/2 → t ≠ -1/2 ∧ t ≠ 1/2 := fun {t} h =>
    ⟨fun h' => h (by rw [h']; norm_num [abs_of_neg]),
      fun h' => h (by rw [h']; norm_num [abs_of_pos])⟩
  have loopval : ∀ {t : ℝ} (ht : |t| ≤ 1) (h : |t| ≠ 1/2) {y : ↥(coreSet (Skein.doubleBand b))ᶜ}
      (g : Path y y), (∀ s : unitInterval, (g s : M) = b i (s, t)) →
      τ.toFun g = τ.toFun (hb.doubleLevelLoop i t ht (hne h).1 (hne h).2) := by
    intro t ht h y g hg
    exact τ.toFun_congr _ _ fun s => Subtype.ext (hg s)
  have step : ∀ {t t' : ℝ} (ht : |t| ≤ 1) (h : |t| ≠ 1/2) (ht' : |t'| ≤ 1) (h' : |t'| ≠ 1/2),
      (∃ K : C(unitInterval × unitInterval, M), (∀ r, K (r, 0) = K (r, 1)) ∧
        (∀ s : unitInterval, K (0, s) = b i (s, t)) ∧
        (∀ s : unitInterval, K (1, s) = b i (s, t')) ∧ ∀ p, K p ∉ coreSet (Skein.doubleBand b)) →
      τ.toFun (hb.doubleLevelLoop i t ht (hne h).1 (hne h).2) =
        τ.toFun (hb.doubleLevelLoop i t' ht' (hne h').1 (hne h').2) := by
    rintro t t' ht h ht' h' ⟨K, hK, hK0, hK1, hKC⟩
    exact τ.toFun_eq_of_freeHomotopy_compl K hK hKC _ _ (fun s => (hK0 s).symm)
      fun s => (hK1 s).symm
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have h0' : |(0 : ℝ)| ≠ 1/2 := by norm_num
  -- every level has the value of the level `0`
  have zero : ∀ {t : ℝ} (ht : |t| ≤ 1) (h : |t| ≠ 1/2),
      τ.toFun (hb.doubleLevelLoop i t ht (hne h).1 (hne h).2) =
        τ.toFun (hb.doubleLevelLoop i 0 h0 (hne h0').1 (hne h0').2) := by
    intro t ht h
    have slide : ∀ {u v : ℝ} (hu : |u| ≤ 1) (hu' : |u| ≠ 1/2) (hv : |v| ≤ 1) (hv' : |v| ≠ 1/2),
        (∀ x ∈ uIcc u v, |x| ≤ 1 ∧ x ≠ -1/2 ∧ x ≠ 1/2) →
        τ.toFun (hb.doubleLevelLoop i u hu (hne hu').1 (hne hu').2) =
          τ.toFun (hb.doubleLevelLoop i v hv (hne hv').1 (hne hv').2) :=
      fun hu hu' hv hv' huv => step hu hu' hv hv' (hb.exists_freeHomotopy_level_slide i huv)
    rw [abs_le] at ht
    rcases lt_trichotomy t (-1/2) with hlt | heq | hgt
    · -- below the level `-1/2`
      obtain ⟨ε, hε0, hε, hK⟩ := hb.exists_freeHomotopy_level_turn o hE i (c := -1/2) (Or.inl rfl)
      have ha : |(-1/2 - ε : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have ha' : |(-1/2 - ε : ℝ)| ≠ 1/2 := by
        rw [abs_of_neg (by linarith)]
        intro h; linarith
      have hc : |(-1/2 + ε : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hc' : |(-1/2 + ε : ℝ)| ≠ 1/2 := by
        rw [abs_of_neg (by linarith)]
        intro h; linarith
      have e1 := slide (abs_le.2 ht) h ha ha' (fun x hx => by
        rcases le_total t (-1/2 - ε) with hle | hle
        · rw [uIcc_of_le hle] at hx
          exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.2],
            by linarith [hx.2]⟩
        · rw [uIcc_of_ge hle] at hx
          exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.2],
            by linarith [hx.2]⟩)
      have e2 := step ha ha' hc hc' hK
      have e3 := slide hc hc' h0 h0' (fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx
        exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1],
          by linarith [hx.2]⟩)
      exact e1.trans (e2.trans e3)
    · exact absurd (by rw [heq]; norm_num [abs_of_neg]) h
    · rcases lt_trichotomy t (1/2) with hlt' | heq' | hgt'
      · -- between the two levels
        exact slide (abs_le.2 ht) h h0 h0' (fun x hx => by
          rcases le_total t 0 with hle | hle
          · rw [uIcc_of_le hle] at hx
            exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1],
              by linarith [hx.2]⟩
          · rw [uIcc_of_ge hle] at hx
            exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1],
              by linarith [hx.2]⟩)
      · exact absurd (by rw [heq']; norm_num [abs_of_pos]) h
      · -- above the level `1/2`
        obtain ⟨ε, hε0, hε, hK⟩ := hb.exists_freeHomotopy_level_turn o hE i (c := 1/2)
          (Or.inr rfl)
        have ha : |(1/2 - ε : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have ha' : |(1/2 - ε : ℝ)| ≠ 1/2 := by
          rw [abs_of_pos (by linarith)]
          intro h; linarith
        have hc : |(1/2 + ε : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have hc' : |(1/2 + ε : ℝ)| ≠ 1/2 := by
          rw [abs_of_pos (by linarith)]
          intro h; linarith
        have e1 := slide (abs_le.2 ht) h hc hc' (fun x hx => by
          rcases le_total t (1/2 + ε) with hle | hle
          · rw [uIcc_of_le hle] at hx
            exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1],
              by linarith [hx.1]⟩
          · rw [uIcc_of_ge hle] at hx
            exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1],
              by linarith [hx.1]⟩)
        have e2 := step ha ha' hc hc' hK
        have e3 := slide ha ha' h0 h0' (fun x hx => by
          rw [uIcc_of_ge (by linarith)] at hx
          exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1],
            by linarith [hx.2]⟩)
        exact e1.trans (e2.symm.trans e3)
  rw [loopval ht₁ h₁ g₁ hg₁, loopval ht₂ h₂ g₂ hg₂, zero ht₁ h₁, zero ht₂ h₂]

/-- **The push-off sign of a double is `1`.**  In an oriented three-manifold, for every path
transport with values in the signs on the complement of the centre lines of the double of a
family of bands, the product of its values on the upper edges of the double is `1`: the two
upper edges which belong to one band of the family are level curves of that band, at the levels
`-1/4` and `3/4`, and have the same value. -/
theorem pushOffSign_doubleBand (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (hb : IsBandFamily I b) (hd : IsBandFamily I (Skein.doubleBand b))
    (τ : PathTransport ↥(coreSet (Skein.doubleBand b))ᶜ ℤˣ) : hd.pushOffSign τ = 1 := by
  unfold IsBandFamily.pushOffSign
  rw [Fin.prod_univ_add, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have h : τ.toFun (hd.edgeLoop (Fin.castAdd n i)) = τ.toFun (hd.edgeLoop (Fin.natAdd n i)) :=
    hb.toFun_eq_of_level o hE τ i (t₁ := -1/4) (t₂ := 3/4) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [abs_of_neg]) (by norm_num [abs_of_pos]) _ _
      (fun s => by
        rw [coe_edgeLoop_apply, doubleBand_castAdd]
        norm_num)
      (fun s => by
        rw [coe_edgeLoop_apply, doubleBand_natAdd]
        norm_num)
  rw [h]
  exact Int.units_mul_self _

end IsBandFamily

end Skein
