import Canon.Other.Proofs.Lemmas.Analysis.PeriodicExtension
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicWindow
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Arcs
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Descending arcs are moved to prescribed shapes

Descending arcs over a disc are moved, all other points resting, to arcs with any prescribed
shadows that agree with theirs next to the ends of a core: first the heights are moved linearly to
ones that grow along the numbering, then the shadow of each arc, which is a graph over its height,
is moved linearly to the prescribed one.

## Main definitions

* `Link.DescendingArcs.IsShapeMotion`: the properties of such a motion.

## Main results

* `Link.DescendingArcs.exists_isShapeMotion`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- A weight on an interval: none within `η` of the ends, all beyond `2η`. -/
def endsWeight (a b η s : ℝ) : ℝ :=
  Real.smoothTransition ((s - a) / η - 1) * Real.smoothTransition ((b - s) / η - 1)

theorem endsWeight_mem (a b η s : ℝ) : endsWeight a b η s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem endsWeight_eq_zero {a b η s : ℝ} (hη : 0 < η) (h : s ≤ a + η ∨ b - η ≤ s) :
    endsWeight a b η s = 0 := by
  rcases h with h | h
  · rw [endsWeight, Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_one hη]; linarith
  · rw [endsWeight, mul_comm, Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_one hη]; linarith

theorem endsWeight_eq_one {a b η s : ℝ} (hη : 0 < η) (h : a + 2 * η ≤ s) (h' : s ≤ b - 2 * η) :
    endsWeight a b η s = 1 := by
  rw [endsWeight, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
    one_mul] <;>
  · rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith

theorem contDiff_endsWeight (a b η : ℝ) : ContDiff ℝ ∞ (endsWeight a b η) := by
  unfold endsWeight
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

namespace Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- The moving link `F` brings the arcs to the shapes `q` between `a` and `b`: it starts at the
link, rests outside the disc of radius `r₁ < r` and moves nothing out of it, and at the end the
shadow is `q` there and the old one on the rest of each arc, of two points over one place the
later is the higher, and where the shadow stops the height grows. -/
structure IsShapeMotion (A : L.DescendingArcs c r m) (r₁ : ℝ) (a b : Fin m → ℝ)
    (q : Fin m → ℝ → ℝ × ℝ) (F : CurveFamily)
    (e : Fin L.numComponents ≃ Fin F.numComponents) : Prop where
  pos : 0 < r₁
  lt : r₁ < r
  start : ∀ i s, F.plane (e i) (0, s) = L.shadow i s ∧ F.height (e i) (0, s) = L.curve i s 2
  outside : ∀ τ i s, L.shadow i s ∉ openRoundDisc c r₁ →
    F.plane (e i) (τ, s) = L.shadow i s ∧ F.height (e i) (τ, s) = L.curve i s 2
  inside : ∀ τ i s, L.shadow i s ∈ openRoundDisc c r₁ →
    F.plane (e i) (τ, s) ∈ openRoundDisc c r₁
  final_core : ∀ j, ∀ s ∈ Icc (a j) (b j), F.plane (e (A.comp j)) (1, s) = q j s
  final_rest : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), s ∉ Ioo (a j) (b j) →
    F.plane (e (A.comp j)) (1, s) = L.shadow (A.comp j) s
  final_higher : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
    (j < j' ∨ j = j' ∧ A.dir j * s < A.dir j * u) →
    F.plane (e (A.comp j)) (1, s) = F.plane (e (A.comp j')) (1, u) →
      F.height (e (A.comp j)) (1, s) < F.height (e (A.comp j')) (1, u)
  final_steady : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
    partialParam (F.plane (e (A.comp j))) (1, s) ≠ 0 ∨
      0 < A.dir j * partialParam (F.height (e (A.comp j))) (1, s)

variable (A : L.DescendingArcs c r m)

/-- A function on each arc that vanishes outside an inner window continues to the components. -/
theorem exists_displacement {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {lo' hi' : Fin m → ℝ} (hlo : ∀ j, A.lo j < lo' j) (hhi : ∀ j, hi' j < A.hi j)
    {f : Fin m → ℝ × ℝ → F} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hsupp : ∀ j τ s, s ∉ Ioo (lo' j) (hi' j) → f j (τ, s) = 0) :
    ∃ W : Fin L.numComponents → ℝ × ℝ → F, (∀ i, ContDiff ℝ ∞ (W i)) ∧
      (∀ i τ s, W i (τ, s + 1) = W i (τ, s)) ∧
      (∀ j τ, ∀ s ∈ Icc (A.lo j) (A.hi j), W (A.comp j) (τ, s) = f j (τ, s)) ∧
      ∀ i τ (s : ℝ), (∀ j, A.comp j = i → ∀ k : ℤ, s + k ∉ Ioo (lo' j) (hi' j)) →
        W i (τ, s) = 0 := by
  classical
  choose w hw hwper hweq hw0 using fun j => exists_periodic_window (X := ℝ) (s := A.lo j)
    (f := A.hi j) (A.hi_lt j) (hf j) (fun τ s hs => hsupp j τ s fun h =>
      hs ⟨(hlo j).trans h.1, h.2.trans (hhi j)⟩)
  have hother : ∀ j τ (s : ℝ), (∀ k : ℤ, s + k ∉ Ioo (lo' j) (hi' j)) → w j (τ, s) = 0 := by
    intro j τ s h
    by_cases h' : ∀ k : ℤ, s + k ∉ Ioo (A.lo j) (A.hi j)
    · exact hw0 j τ s h'
    · obtain ⟨k, hk⟩ := not_forall_not.1 h'
      rw [← hwper j τ s k, hweq j τ _ (Ioo_subset_Icc_self hk)]
      exact hsupp j τ _ (h k)
  refine ⟨fun i z => ∑ j ∈ Finset.univ.filter (A.comp · = i), w j z,
    fun i => ContDiff.sum fun j _ => hw j, fun i τ s => Finset.sum_congr rfl fun j _ => by
      simpa using hwper j τ s 1, fun j τ s hs => ?_, fun i τ s h => Finset.sum_eq_zero fun j hj =>
      hother j τ s (h j (Finset.mem_filter.1 hj).2)⟩
  dsimp only
  rw [Finset.sum_eq_single_of_mem j (by simp) fun l hl hlj => ?_]
  · exact hweq j τ s hs
  · refine hother l τ s fun k hk => hlj ?_
    refine (A.inj l j (s + k) ⟨(hlo l).le.trans hk.1.le, hk.2.le.trans (hhi l).le⟩ s hs ?_).1
    rw [(Finset.mem_filter.1 hl).2, L.curve_add_int]

/-- The points of an arc lie over the closed disc. -/
theorem shadow_mem {j : Fin m} {s : ℝ} (hs : s ∈ Icc (A.lo j) (A.hi j)) :
    L.shadow (A.comp j) s ∈ roundDisc c r := by
  rcases hs.1.eq_or_lt with rfl | h1
  · exact (A.sqDist_lo j).le
  rcases hs.2.eq_or_lt with rfl | h2
  · exact (A.sqDist_hi j).le
  · exact (show L.sqDist c (A.comp j) s < r ^ 2 from A.mem_open j s ⟨h1, h2⟩).le

variable {A}

/-- A point over the open disc of a core lies in the core. -/
theorem IsCore.exists_mem {ρ : ℝ} {a b : Fin m → ℝ} (h : A.IsCore ρ a b)
    {i : Fin L.numComponents} {s : ℝ} (hs : L.shadow i s ∈ openRoundDisc c ρ) :
    ∃ j, A.comp j = i ∧ ∃ k : ℤ, s + k ∈ Ioo (a j) (b j) := by
  have hρ : ρ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h.pos.le h.lt.le 2
  obtain ⟨j, rfl, k, hk⟩ := A.cover i s (le_of_lt (lt_of_lt_of_le hs hρ))
  exact ⟨j, rfl, k, (h.mem_iff j _ hk).1 (by rwa [L.shadow_add_int])⟩

/-- A mixture of two points over an open disc lies over it. -/
private lemma openRoundDisc_mix {c x y : ℝ × ℝ} {ρ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ openRoundDisc c ρ) (hy : y ∈ openRoundDisc c ρ) :
    x + t • (y - x) ∈ openRoundDisc c ρ := by
  simp only [openRoundDisc, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hx hy ⊢
  have h0 : 0 ≤ t * (1 - t) * ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) := by
    have := mul_nonneg ht.1 (sub_nonneg.2 ht.2); positivity
  rcases ht.1.eq_or_lt with rfl | h1
  · simpa using hx
  · nlinarith [mul_le_mul_of_nonneg_left hx.le (sub_nonneg.2 ht.2), mul_lt_mul_of_pos_left hy h1]

/-- Near a parameter whose translates avoid closed windows they avoid them too. -/
private lemma eventually_forall_notMem {lo' hi' : Fin m → ℝ} {i : Fin L.numComponents} {s : ℝ}
    (h : ∀ j, A.comp j = i → ∀ k : ℤ, s + k ∉ Icc (lo' j) (hi' j)) :
    ∀ᶠ (t : ℝ) in 𝓝 s, ∀ j, A.comp j = i → ∀ k : ℤ, t + (k : ℝ) ∉ Ioo (lo' j) (hi' j) := by
  refine eventually_all.2 fun j => ?_
  by_cases hj : A.comp j = i
  · filter_upwards [(isClosed_setOf_exists_int_mem_Icc (lo' j) (hi' j)).isOpen_compl.mem_nhds
      fun ⟨k, hk⟩ => h j hj k hk] with t ht _ k hk
    exact ht ⟨k, Ioo_subset_Icc_self hk⟩
  · exact .of_forall fun t h' => absurd h' hj

variable (A)

/-- Descending arcs can be moved to any shapes that agree with theirs next to the ends of a core
and lie over its disc. -/
theorem exists_isShapeMotion {ρ : ℝ} {a b : Fin m → ℝ} (hC : A.IsCore ρ a b)
    {q : Fin m → ℝ → ℝ × ℝ} (hq : ∀ j, ContDiff ℝ ∞ (q j)) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hqp : ∀ j, ∀ s ∈ Icc (a j) (b j), s ≤ a j + η₀ ∨ b j - η₀ ≤ s →
      q j s = L.shadow (A.comp j) s)
    (hqin : ∀ j, ∀ s ∈ Ioo (a j) (b j), q j s ∈ openRoundDisc c ρ) :
    ∃ r₁ F e, A.IsShapeMotion r₁ a b q F e := by
  set η := η₀ / 2 with hηdef
  have hη : 0 < η := half_pos hη₀
  set p := fun j => L.shadow (A.comp j) with hpdef
  have hps : ∀ j, ContDiff ℝ ∞ (p j) := fun j => L.contDiff_shadow_infty _
  have hIcc : ∀ j, Icc (a j) (b j) ⊆ Icc (A.lo j) (A.hi j) := fun j =>
    Icc_subset_Icc (hC.lo_lt j).le (hC.b_lt j).le
  obtain ⟨η₁, hη₁, hη₁a, hη₁b⟩ : ∃ η₁ > (0 : ℝ), (∀ j, A.lo j + 2 * η₁ < a j) ∧
      ∀ j, b j < A.hi j - 2 * η₁ := by
    obtain ⟨η₁, h0, e1, e2⟩ := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (((eventually_all.2 fun j => Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (half_pos (sub_pos.2 (hC.lo_lt j))))) :
          ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, η < (a j - A.lo j) / 2).and
        ((eventually_all.2 fun j => Eventually.filter_mono nhdsWithin_le_nhds
          (eventually_lt_nhds (half_pos (sub_pos.2 (hC.b_lt j))))) :
            ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, η < (A.hi j - b j) / 2)) |>.exists
    exact ⟨η₁, h0, fun j => by linarith [e1 j], fun j => by linarith [e2 j]⟩
  -- the new heights
  set K := 2 * (∑ j, (|A.lo j| + |A.hi j|)) + 1 with hK
  set g := fun (j : Fin m) (s : ℝ) => K * (j : ℕ) + A.dir j * s with hgdef
  have hgd : ∀ j s, HasDerivAt (g j) (A.dir j) s := fun j s => by
    simpa [hgdef] using ((hasDerivAt_id s).const_mul (A.dir j)).const_add (K * ((j : ℕ) : ℝ))
  have hgabs : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), |A.dir j * s| ≤ ∑ l, (|A.lo l| + |A.hi l|) := by
    intro j s hs
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => |A.lo l| + |A.hi l|)
      (fun l _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j))
    rw [abs_mul, show |A.dir j| = 1 by rcases A.dir_eq j with h | h <;> simp [h], one_mul, abs_le]
    constructor <;> linarith [hs.1, hs.2, neg_abs_le (A.lo j), le_abs_self (A.hi j),
      abs_nonneg (A.lo j), abs_nonneg (A.hi j)]
  have hglt : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
      (j < j' ∨ j = j' ∧ A.dir j * s < A.dir j * u) → g j s < g j' u := by
    intro j j' s hs u hu h
    rcases h with h | ⟨rfl, h⟩
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast h
      have hK0 : 0 ≤ K := by
        have := (hgabs j s hs).trans' (abs_nonneg _); rw [hK]; linarith
      have := mul_le_mul_of_nonneg_left h1 hK0
      simp only [hgdef]
      linarith [(abs_le.1 (hgabs j s hs)).2, (abs_le.1 (hgabs j' u hu)).1]
    · simp only [hgdef]; linarith
  set z := fun i t => L.curve i t 2 with hzdef
  have hzs : ∀ i, ContDiff ℝ ∞ (z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (L.smooth i)
  -- the displacements
  obtain ⟨Wh, hWh, hWhper, hWheq, hWh0⟩ := A.exists_displacement
    (lo' := fun j => A.lo j + η₁ / 2) (hi' := fun j => A.hi j - η₁ / 2)
    (fun j => by linarith) (fun j => by linarith)
    (f := fun j w => endsWeight (A.lo j) (A.hi j) η₁ w.2 * (g j w.2 - z (A.comp j) w.2))
    (fun j => ((contDiff_endsWeight _ _ _).comp contDiff_snd).mul
      ((show ContDiff ℝ ∞ (g j) by rw [hgdef]; fun_prop).comp contDiff_snd |>.sub
        ((hzs _).comp contDiff_snd)))
    (fun j τ s hs => by
      rw [endsWeight_eq_zero hη₁, zero_mul]
      rcases not_and_or.1 hs with h | h <;> [left; right] <;> dsimp only at h ⊢ <;> linarith)
  obtain ⟨Wp, hWp, hWpper, hWpeq, hWp0⟩ := A.exists_displacement
    (lo' := fun j => a j + η / 2) (hi' := fun j => b j - η / 2)
    (fun j => by linarith [hC.lo_lt j]) (fun j => by linarith [hC.b_lt j])
    (f := fun j w => endsWeight (a j) (b j) η w.2 • (q j w.2 - p j w.2))
    (fun j => ((contDiff_endsWeight _ _ _).comp contDiff_snd).smul
      (((hq j).comp contDiff_snd).sub ((hps j).comp contDiff_snd)))
    (fun j τ s hs => by
      rw [endsWeight_eq_zero hη, zero_smul]
      rcases not_and_or.1 hs with h | h <;> [left; right] <;> dsimp only at h ⊢ <;> linarith)
  set σ₁ := fun τ : ℝ => Real.smoothTransition (2 * τ) with hσ₁
  set σ₂ := fun τ : ℝ => Real.smoothTransition (2 * τ - 1) with hσ₂
  set P := fun (i : Fin L.numComponents) (w : ℝ × ℝ) => L.shadow i w.2 + σ₂ w.1 • Wp i w with hP
  set Z := fun (i : Fin L.numComponents) (w : ℝ × ℝ) => z i w.2 + σ₁ w.1 * Wh i w with hZ
  have hPs : ∀ i, ContDiff ℝ ∞ (P i) := fun i =>
    ((L.contDiff_shadow_infty i).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub
        contDiff_const)).smul (hWp i))
  have hZs : ∀ i, ContDiff ℝ ∞ (Z i) := fun i =>
    ((hzs i).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).mul (hWh i))
  have hper1 : ∀ i τ t, P i (τ, t + 1) = P i (τ, t) := fun i τ t => by
    have := L.shadow_add_int i t 1
    rw [Int.cast_one] at this
    simp only [hP, hWpper, this]
  have hper2 : ∀ i τ t, Z i (τ, t + 1) = Z i (τ, t) := fun i τ t => by
    simp only [hZ, hzdef, hWhper, L.periodic i t]
  have hadd : ∀ {E : Type} (G : ℝ → E), (∀ t, G (t + 1) = G t) → ∀ t (k : ℤ), G (t + k) = G t :=
    fun G h t k => by simpa using Function.Periodic.int_mul (f := G) h k t
  have hPk : ∀ i τ t (k : ℤ), P i (τ, t + k) = P i (τ, t) := fun i τ t k =>
    hadd (fun t => P i (τ, t)) (hper1 i τ) t k
  have hZk : ∀ i τ t (k : ℤ), Z i (τ, t + k) = Z i (τ, t) := fun i τ t k =>
    hadd (fun t => Z i (τ, t)) (hper2 i τ) t k
  have hdP : ∀ i τ s, partialParam (P i) (τ, s) = deriv (fun t => P i (τ, t)) s := fun i τ s =>
    (hasDerivAt_param ((hPs i).differentiable (by simp) _)).deriv.symm
  have hdZ : ∀ i τ s, partialParam (Z i) (τ, s) = deriv (fun t => Z i (τ, t)) s := fun i τ s =>
    (hasDerivAt_param ((hZs i).differentiable (by simp) _)).deriv.symm
  have hdPk : ∀ i τ s (k : ℤ), partialParam (P i) (τ, s) = partialParam (P i) (τ, s + k) :=
    fun i τ s k => by
      rw [hdP, hdP, ← deriv_comp_add_const (f := fun t => P i (τ, t))]
      exact congrArg (fun f => deriv f s) (funext fun t => (hPk i τ t k).symm)
  have hdZk : ∀ i τ s (k : ℤ), partialParam (Z i) (τ, s) = partialParam (Z i) (τ, s + k) :=
    fun i τ s k => by
      rw [hdZ, hdZ, ← deriv_comp_add_const (f := fun t => Z i (τ, t))]
      exact congrArg (fun f => deriv f s) (funext fun t => (hZk i τ t k).symm)
  -- the values on the cores
  have hPcore : ∀ j τ, ∀ s ∈ Icc (A.lo j) (A.hi j), P (A.comp j) (τ, s) =
      p j s + (σ₂ τ * endsWeight (a j) (b j) η s) • (q j s - p j s) := fun j τ s hs => by
    simp only [hP, hWpeq j τ s hs, smul_smul]; rfl
  have hZcore : ∀ j τ, ∀ s ∈ Icc (a j) (b j), Z (A.comp j) (τ, s) =
      (1 - σ₁ τ) * z (A.comp j) s + σ₁ τ * g j s := fun j τ s hs => by
    simp only [hZ, hWheq j τ s (hIcc j hs)]
    rw [endsWeight_eq_one hη₁ (by linarith [hs.1, hη₁a j]) (by linarith [hs.2, hη₁b j])]
    ring
  have hmem : ∀ j τ, ∀ s ∈ Ioo (a j) (b j), P (A.comp j) (τ, s) ∈ openRoundDisc c ρ := by
    intro j τ s hs
    rw [hPcore j τ s (hIcc j (Ioo_subset_Icc_self hs))]
    refine openRoundDisc_mix ⟨mul_nonneg (Real.smoothTransition.nonneg _)
      (endsWeight_mem _ _ _ _).1, mul_le_one₀ (Real.smoothTransition.le_one _)
      (endsWeight_mem _ _ _ _).1 (endsWeight_mem _ _ _ _).2⟩
      ((hC.mem_iff j s (hIcc j (Ioo_subset_Icc_self hs))).2 hs) ?_
    exact hqin j s hs
  have hout : ∀ i τ s, L.shadow i s ∉ openRoundDisc c ρ →
      ∀ᶠ t in 𝓝 s, P i (τ, t) = L.shadow i t := by
    intro i τ s hs
    filter_upwards [eventually_forall_notMem (A := A) (lo' := fun j => a j + η / 2)
      (hi' := fun j => b j - η / 2) (i := i) (s := s) fun j hj k hk => hs (by
        rw [← L.shadow_add_int i s k, ← hj]
        exact (hC.mem_iff j _ (hIcc j ⟨by linarith [hk.1], by linarith [hk.2]⟩)).2
          ⟨by linarith [hk.1], by linarith [hk.2]⟩)] with t ht
    simp [hP, hWp0 i τ t ht]
  have hZout : ∀ i τ (s : ℝ),
      (∀ j, A.comp j = i → ∀ k : ℤ, s + k ∉ Icc (A.lo j + η₁ / 2) (A.hi j - η₁ / 2)) →
      ∀ᶠ t in 𝓝 s, Z i (τ, t) = z i t := by
    intro i τ s hs
    filter_upwards [eventually_forall_notMem (A := A) (lo' := fun j => A.lo j + η₁ / 2)
      (hi' := fun j => A.hi j - η₁ / 2) (i := i) (s := s) hs] with t ht
    simp [hZ, hWh0 i τ t ht]
  have hstage : ∀ τ, σ₂ τ ≠ 0 → σ₁ τ = 1 := fun τ h =>
    Real.smoothTransition.one_of_one_le (by
      by_contra hlt
      exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hlt])))
  -- the ordering on the cores
  have horder : ∀ j j' τ, ∀ s ∈ Icc (a j) (b j), ∀ u ∈ Icc (a j') (b j'),
      (j < j' ∨ j = j' ∧ A.dir j * s < A.dir j * u) →
      P (A.comp j) (τ, s) = P (A.comp j') (τ, u) →
      Z (A.comp j) (τ, s) < Z (A.comp j') (τ, u) := by
    intro j j' τ s hs u hu hord hPeq
    rw [hZcore j τ s hs, hZcore j' τ u hu]
    have hg' := hglt j j' s (hIcc j hs) u (hIcc j' hu) hord
    have h0 : 0 ≤ σ₁ τ := Real.smoothTransition.nonneg _
    by_cases h : σ₁ τ = 1
    · rw [h]; linarith
    · have h2 : σ₂ τ = 0 := by_contra fun hh => h (hstage τ hh)
      simp only [hP, h2, zero_smul, add_zero] at hPeq
      have hz := A.later_higher j j' s (hIcc j hs) u (hIcc j' hu) hord hPeq
      have h1 : 0 < 1 - σ₁ τ :=
        sub_pos.2 (lt_of_le_of_ne (Real.smoothTransition.le_one _) h)
      simp only [hzdef]
      nlinarith [mul_lt_mul_of_pos_left hz h1, mul_le_mul_of_nonneg_left hg'.le h0]
  let F : CurveFamily :=
    { numComponents := L.numComponents
      plane := P
      height := Z
      contDiff_plane := hPs
      contDiff_height := hZs
      periodic_plane := hper1
      periodic_height := hper2
      injective := fun τ hτ i i' s t hPeq hZeq => ?inj
      immersed := fun τ hτ i t => ?imm }
  case inj =>
    by_cases hsin : L.shadow i s ∈ openRoundDisc c ρ
    · obtain ⟨j, rfl, k, hk⟩ := hC.exists_mem hsin
      have hPs' := hmem j τ _ hk
      rw [hPk] at hPs'
      have htin : L.shadow i' t ∈ openRoundDisc c ρ := by
        by_contra hn
        exact hn (by rw [← (hout i' τ t hn).self_of_nhds, ← hPeq]; exact hPs')
      obtain ⟨j', rfl, k', hk'⟩ := hC.exists_mem htin
      rw [← hPk _ τ s k, ← hPk _ τ t k'] at hPeq
      rw [← hZk _ τ s k, ← hZk _ τ t k'] at hZeq
      have hboth : j = j' ∧ s + k = t + k' := by
        rcases lt_trichotomy j j' with h | h | h
        · exact absurd hZeq (horder j j' τ _ (Ioo_subset_Icc_self hk) _ (Ioo_subset_Icc_self hk')
            (.inl h) hPeq).ne
        · subst h
          refine ⟨rfl, ?_⟩
          rcases lt_trichotomy (A.dir j * (s + k)) (A.dir j * (t + k')) with h | h | h
          · exact absurd hZeq (horder j j τ _ (Ioo_subset_Icc_self hk) _
              (Ioo_subset_Icc_self hk') (.inr ⟨rfl, h⟩) hPeq).ne
          · exact mul_left_cancel₀ (by rcases A.dir_eq j with e | e <;> simp [e]) h
          · exact absurd hZeq.symm (horder j j τ _ (Ioo_subset_Icc_self hk') _
              (Ioo_subset_Icc_self hk) (.inr ⟨rfl, h⟩) hPeq.symm).ne
        · exact absurd hZeq.symm (horder j' j τ _ (Ioo_subset_Icc_self hk') _
            (Ioo_subset_Icc_self hk) (.inl h) hPeq.symm).ne
      obtain ⟨rfl, he⟩ := hboth
      exact ⟨rfl, k - k', by push_cast; linarith⟩
    · have hs0 := (hout i τ s hsin).self_of_nhds
      have htout : L.shadow i' t ∉ openRoundDisc c ρ := fun h => by
        obtain ⟨j', rfl, k', hk'⟩ := hC.exists_mem h
        have := hmem j' τ _ hk'
        rw [hPk, ← hPeq, hs0] at this
        exact hsin this
      rw [hs0, (hout i' τ t htout).self_of_nhds] at hPeq
      by_cases hsr : L.shadow i s ∈ roundDisc c r
      · obtain ⟨j, rfl, k, hk⟩ := A.cover i s hsr
        obtain ⟨j', rfl, k', hk'⟩ := A.cover i' t (hPeq ▸ hsr)
        obtain ⟨rfl, he⟩ := hC.simple j j' _ hk _ hk'
          (by rw [L.shadow_add_int, L.shadow_add_int, hPeq])
          (fun h => hsin (by
            rw [← L.shadow_add_int (A.comp j) s k]; exact (hC.mem_iff j _ hk).2 h))
        exact ⟨rfl, k - k', by push_cast; linarith⟩
      · have hZ0 : ∀ i s, L.shadow i s ∉ roundDisc c r → Z i (τ, s) = z i s := fun i s h => by
          refine (hZout i τ s fun j hj k hk => h ?_).self_of_nhds
          rw [← L.shadow_add_int i s k, ← hj]
          exact A.shadow_mem ⟨by linarith [hk.1], by linarith [hk.2]⟩
        rw [hZ0 i s hsr, hZ0 i' t (hPeq ▸ hsr)] at hZeq
        refine L.eq_imp i i' s t ?_
        ext l
        fin_cases l
        · exact congrArg Prod.fst hPeq
        · exact congrArg Prod.snd hPeq
        · exact hZeq
  case imm =>
    by_cases hsr : L.shadow i t ∈ roundDisc c r
    · obtain ⟨j, rfl, k, hk⟩ := A.cover i t hsr
      rw [hdPk _ τ t k, hdZk _ τ t k]
      set s := t + (k : ℝ)
      by_cases hin : s ∈ Ioo (a j) (b j)
      · by_cases h2 : σ₂ τ = 0
        · have hPd : partialParam (P (A.comp j)) (τ, s) = deriv (p j) s := by
            rw [hdP]; congr 1; funext u; simp [hP, h2, hpdef]
          refine (A.steady j s hk).imp (fun h => hPd ▸ h) fun h => ?_
          have hZd : HasDerivAt (fun u => Z (A.comp j) (τ, u))
              ((1 - σ₁ τ) * deriv (z (A.comp j)) s + σ₁ τ * A.dir j) s :=
            ((((hzs _).differentiable (by simp) s).hasDerivAt.const_mul _).add
              ((hgd j s).const_mul _)).congr_of_eventuallyEq
              (eventually_of_mem (Ioo_mem_nhds hin.1 hin.2) fun u hu =>
                hZcore j τ u (Ioo_subset_Icc_self hu))
          rw [hdZ, hZd.deriv]
          intro h0
          have hd2 : A.dir j * A.dir j = 1 := by rcases A.dir_eq j with e | e <;> simp [e]
          have e1 : (1 - σ₁ τ) * (A.dir j * deriv (z (A.comp j)) s) + σ₁ τ = 0 := by
            linear_combination A.dir j * h0 - σ₁ τ * hd2
          have h' : 0 < A.dir j * deriv (z (A.comp j)) s := h
          have h01 : 0 ≤ σ₁ τ := Real.smoothTransition.nonneg _
          have h11 : σ₁ τ ≤ 1 := Real.smoothTransition.le_one _
          rcases h01.eq_or_lt with e | e
          · rw [← e] at e1; linarith
          · nlinarith [mul_nonneg (sub_nonneg.2 h11) h'.le]
        · refine .inr ?_
          have hZd : HasDerivAt (fun u => Z (A.comp j) (τ, u)) (A.dir j) s :=
            (hgd j s).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hin.1 hin.2)
              fun u hu => by simp [hZcore j τ u (Ioo_subset_Icc_self hu), hstage τ h2])
          rw [hdZ, hZd.deriv]
          rcases A.dir_eq j with e | e <;> simp [e]
      · refine .inl ?_
        have hns : L.shadow (A.comp j) s ∉ openRoundDisc c ρ := fun h =>
          hin ((hC.mem_iff j s hk).1 h)
        rw [hdP, Filter.EventuallyEq.deriv_eq (hout _ τ s hns)]
        intro h0
        have : L.radialSpeed c (A.comp j) s = 0 := by simp [radialSpeed, h0]
        rcases not_and_or.1 hin with h | h
        · exact (hC.speed_neg j s ⟨hk.1, not_lt.1 h⟩).ne this
        · exact (hC.speed_pos j s ⟨not_lt.1 h, hk.2⟩).ne' this
    · have hρ : L.shadow i t ∉ openRoundDisc c ρ := fun h =>
        hsr (le_of_lt (lt_of_lt_of_le h (pow_le_pow_left₀ hC.pos.le hC.lt.le 2)))
      have hZ' := hZout i τ t fun j hj k hk => hsr (by
        rw [← L.shadow_add_int i t k, ← hj]
        exact A.shadow_mem ⟨by linarith [hk.1], by linarith [hk.2]⟩)
      rw [hdP, hdZ, Filter.EventuallyEq.deriv_eq (hout i τ t hρ), Filter.EventuallyEq.deriv_eq hZ']
      by_contra h
      simp only [not_or, ne_eq, not_not, hzdef] at h
      refine L.deriv_ne_zero i t ?_
      have hc := ((L.smooth i).differentiable (by simp) t).hasDerivAt
      have hl : ∀ l : Fin 3, deriv (fun u => L.curve i u l) t = deriv (L.curve i) t l := fun l =>
        ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hc).deriv
      have hsh : deriv (L.shadow i) t =
          (deriv (fun u => L.curve i u 0) t, deriv (fun u => L.curve i u 1) t) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hc
          |>.differentiableAt.hasDerivAt).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hc
            |>.differentiableAt.hasDerivAt)).deriv
      rw [hsh] at h
      ext l
      rw [← hl l]
      fin_cases l
      · exact congrArg Prod.fst h.1
      · exact congrArg Prod.snd h.1
      · exact h.2
  -- the radius outside which all rests
  obtain ⟨r₁, hr₁, hρr₁, hr₁r⟩ : ∃ r₁, (∀ j, ∀ s ∈ Icc (A.lo j + η₁ / 2) (A.hi j - η₁ / 2),
      L.sqDist c (A.comp j) s < r₁ ^ 2) ∧ ρ < r₁ ∧ r₁ < r := by
    have hmax : ∀ j, ∀ᶠ r₁ in 𝓝[<] r, ∀ s ∈ Icc (A.lo j + η₁ / 2) (A.hi j - η₁ / 2),
        L.sqDist c (A.comp j) s < r₁ ^ 2 := by
      intro j
      obtain ⟨s₀, hs₀, hle⟩ :=
        (isCompact_Icc (a := A.lo j + η₁ / 2) (b := A.hi j - η₁ / 2)).exists_isMaxOn
          (nonempty_Icc.2 (by linarith [hη₁a j, hη₁b j, hC.lt_b j]))
          (L.continuous_sqDist c _).continuousOn
      filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
        ((continuous_pow 2).continuousAt.eventually
          (lt_mem_nhds (A.mem_open j s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩)))]
          with x hx s hs
      exact (hle hs).trans_lt hx
    exact ((eventually_all.2 hmax).and
      ((Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds hC.lt)).and
        eventually_mem_nhdsWithin)).exists
  have hsq : ρ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hC.pos.le hρr₁.le 2
  have hZoutside : ∀ τ i s, L.shadow i s ∉ openRoundDisc c r₁ → Z i (τ, s) = z i s := by
    intro τ i s h
    refine (hZout i τ s fun j hj k hk => h ?_).self_of_nhds
    rw [← L.shadow_add_int i s k, ← hj]
    exact hr₁ j _ hk
  have hσ₂1 : σ₂ 1 = 1 := by simp [hσ₂]; norm_num
  have hσ₁1 : σ₁ 1 = 1 := hstage 1 (by rw [hσ₂1]; exact one_ne_zero)
  have hkeep : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), s ∉ Ioo (a j) (b j) →
      P (A.comp j) (1, s) = p j s := fun j s hs h => by
    rw [hPcore j 1 s hs, endsWeight_eq_zero hη, mul_zero, zero_smul, add_zero]
    rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith
  have hqcore : ∀ j, ∀ s ∈ Icc (a j) (b j), P (A.comp j) (1, s) = q j s := fun j s hs => by
    rw [hPcore j 1 s (hIcc j hs), hσ₂1, one_mul]
    by_cases h : s ≤ a j + η₀ ∨ b j - η₀ ≤ s
    · rw [hqp j s hs h, hpdef, sub_self, smul_zero, add_zero]
    · obtain ⟨h1, h2⟩ := not_or.1 h
      rw [endsWeight_eq_one hη (by linarith [hηdef, not_le.1 h1])
        (by linarith [hηdef, not_le.1 h2]), one_smul, add_sub_cancel]
  have hin : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
      (P (A.comp j) (1, s) ∈ openRoundDisc c ρ ↔ s ∈ Ioo (a j) (b j)) := fun j s hs =>
    ⟨fun h => by_contra fun h' => h' ((hC.mem_iff j s hs).1 (by
      rwa [hkeep j s hs h'] at h)), fun h => hmem j 1 s h⟩
  refine ⟨r₁, F, Equiv.refl _, hC.pos.trans hρr₁, hr₁r, fun i s => ?_, fun τ i s h => ?_,
    fun τ i s h => ?_, hqcore, hkeep, fun j j' s hs u hu hord h => ?_, fun j s hs => ?_⟩
  · simp [F, hP, hZ, hzdef, hσ₁, hσ₂, Real.smoothTransition.zero_of_nonpos]
  · exact ⟨(hout i τ s fun h' => h (lt_of_lt_of_le h' hsq)).self_of_nhds, hZoutside τ i s h⟩
  · show P i (τ, s) ∈ openRoundDisc c r₁
    by_cases h' : L.shadow i s ∈ openRoundDisc c ρ
    · obtain ⟨j, rfl, k, hk⟩ := hC.exists_mem h'
      rw [← hPk _ τ s k]
      exact lt_of_lt_of_le (hmem j τ _ hk) hsq
    · rwa [(hout i τ s h').self_of_nhds]
  · change P (A.comp j) (1, s) = P (A.comp j') (1, u) at h
    have hiff : s ∈ Ioo (a j) (b j) ↔ u ∈ Ioo (a j') (b j') := by
      rw [← hin j s hs, ← hin j' u hu, h]
    by_cases hs' : s ∈ Ioo (a j) (b j)
    · exact horder j j' 1 s (Ioo_subset_Icc_self hs') u (Ioo_subset_Icc_self (hiff.1 hs')) hord h
    · rw [hkeep j s hs hs', hkeep j' u hu fun h' => hs' (hiff.2 h')] at h
      obtain ⟨rfl, rfl⟩ := hC.simple j j' s hs u hu h hs'
      rcases hord with h' | ⟨-, h'⟩
      exacts [absurd h' (lt_irrefl _), absurd h' (lt_irrefl _)]
  · show partialParam (P (A.comp j)) (1, s) ≠ 0 ∨
      0 < A.dir j * partialParam (Z (A.comp j)) (1, s)
    by_cases hs' : s ∈ Ioo (a j) (b j)
    · have hZd : HasDerivAt (fun u => Z (A.comp j) (1, u)) (A.dir j) s :=
        (hgd j s).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hs'.1 hs'.2)
          fun u hu => by simp [hZcore j 1 u (Ioo_subset_Icc_self hu), hσ₁1])
      refine .inr ?_
      rw [hdZ, hZd.deriv]
      rcases A.dir_eq j with e | e <;> simp [e]
    · refine .inl ?_
      have hns : L.shadow (A.comp j) s ∉ openRoundDisc c ρ := fun h =>
        hs' ((hC.mem_iff j s hs).1 h)
      rw [hdP, Filter.EventuallyEq.deriv_eq (hout _ 1 s hns)]
      intro h0
      have : L.radialSpeed c (A.comp j) s = 0 := by simp [radialSpeed, h0]
      rcases not_and_or.1 hs' with h | h
      · exact (hC.speed_neg j s ⟨hs.1, not_lt.1 h⟩).ne this
      · exact (hC.speed_pos j s ⟨not_lt.1 h, hs.2⟩).ne' this

end Link.DescendingArcs

end Canon

end
