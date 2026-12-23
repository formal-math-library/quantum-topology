/-
A short vertical transversal and the first returns of horizontal rays to its translates.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Marked
import Canon.Lemmas.Surface.FlatCover.Crossing.LocallyCompact
import Canon.Lemmas.Surface.FlatCover.Entire
import Canon.Lemmas.Surface.FlatCover.Parity.Approximation
import Canon.Lemmas.Surface.FlatCover.Quadrilateral

/-!
# Returns to a transversal

A transversal is a vertical segment in the middle of a natural square which meets no translate of
itself, with both ends on complete horizontal leaves.  A horizontal segment from one side of the
transversal up to its first point in a translate is a return.  It is determined by either of its
ends, the returns from nearby points are parallel, and a prong first meets a translate at an
inner point.

* `StandardForms.CurveGraph.IsTransversal`, `exists_isTransversal`.
* `StandardForms.CurveGraph.IsReturn`, `IsReturn.symm`, `IsReturn.unique`,
  `IsReturn.eventually_shift`, `IsReturn.ne_self`.
* `StandardForms.CurveGraph.exists_return`, `exists_arrival`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}

/-- The open square of half side `r` around the origin. -/
def square (r : ℝ) : Set ℂ :=
  {z | |z.re| < r ∧ |z.im| < r}

/-- A square is open. -/
theorem isOpen_square (r : ℝ) : IsOpen (square r) :=
  (isOpen_lt continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_im.abs continuous_const)

/-- The point at horizontal coordinate `x` and height `y`, in the square. -/
theorem add_mul_I_mem_square {r x y : ℝ} (hx : |x| < r) (hy : |y| < r) :
    (x : ℂ) + y * I ∈ square r :=
  ⟨by simpa using hx, by simpa using hy⟩

/-- A vertical segment `t ↦ F (t i)`, `0 ≤ t ≤ ε`, in the middle of a natural square which meets
no translate of itself, with both ends on complete horizontal leaves. -/
structure IsTransversal (D : FlatCover G X) (F : ℂ → X) (ε : ℝ) : Prop where
  pos : 0 < ε
  natural : IsNatural D.charts F (square (2 * ε))
  free : ∀ (γ : G) (z w : ℂ), z ∈ square (2 * ε) → w ∈ square (2 * ε) → γ • F z = F w →
    γ = 1 ∧ z = w
  leaf_zero : ∃ l, D.IsHSeg l univ ∧ l 0 = F 0
  leaf_eps : ∃ l, D.IsHSeg l univ ∧ l 0 = F (ε * I)

variable (G) in
/-- The points of all translates of the transversal. -/
def transversal (F : ℂ → X) (ε : ℝ) : Set X :=
  {x | ∃ γ : G, ∃ t ∈ Icc 0 ε, γ • F (t * I) = x}

omit [TopologicalSpace X] in
/-- The translates of the transversal form an invariant set. -/
theorem smul_mem_transversal {F : ℂ → X} {ε : ℝ} {γ : G} {x : X} :
    γ • x ∈ transversal G F ε ↔ x ∈ transversal G F ε := by
  constructor
  · rintro ⟨δ, t, ht, e⟩
    exact ⟨γ⁻¹ * δ, t, ht, by rw [mul_smul, e, inv_smul_smul]⟩
  · rintro ⟨δ, t, ht, rfl⟩
    exact ⟨γ * δ, t, ht, mul_smul _ _ _⟩

omit [TopologicalSpace X] in
/-- A translate of a point of the transversal is in the translates. -/
theorem smul_apply_mem_transversal {F : ℂ → X} {ε : ℝ} {γ : G} {y : ℝ} (hy : y ∈ Icc 0 ε) :
    γ • F (y * I) ∈ transversal G F ε :=
  ⟨γ, y, hy, rfl⟩

/-- A return: the horizontal segment `h` of length `T` leaves the transversal at the height `t`
on the side `σ` and first meets a translate at the end, in the translate by `γ`, at the height
`w` on the side `τ`. -/
structure IsReturn (D : FlatCover G X) (F : ℂ → X) (ε : ℝ) (σ : ℤˣ) (t : ℝ) (h : ℝ → X) (T : ℝ)
    (γ : G) (τ : ℤˣ) (w : ℝ) : Prop where
  pos : 0 < T
  seg : D.IsHSeg h (Icc 0 T)
  start_mem : t ∈ Icc 0 ε
  end_mem : w ∈ Icc 0 ε
  start : ∀ᶠ u : ℝ in 𝓝[≥] 0, h u = F (((σ : ℤ) : ℂ) * u + t * I)
  finish : ∀ᶠ u : ℝ in 𝓝[≥] 0, h (T - u) = γ • F (((τ : ℤ) : ℂ) * u + w * I)
  free : ∀ u ∈ Ioo 0 T, h u ∉ transversal G F ε

variable {F : ℂ → X} {ε t w T : ℝ} {h : ℝ → X} {γ : G} {σ τ : ℤˣ}

namespace IsTransversal

variable (hF : IsTransversal D F ε)
include hF

/-- A point near the transversal lies in the square. -/
theorem mem_square {x y : ℝ} (hx : |x| ≤ ε) (hy : y ∈ Icc 0 ε) :
    (x : ℂ) + y * I ∈ square (2 * ε) := by
  have := hF.pos
  exact add_mul_I_mem_square (by linarith) (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)

/-- A point of the transversal lies in the square. -/
theorem mul_I_mem_square {y : ℝ} (hy : y ∈ Icc 0 ε) : (y : ℂ) * I ∈ square (2 * ε) := by
  simpa using hF.mem_square (x := 0) (by simpa using hF.pos.le) hy

/-- The point at a signed distance from the transversal lies in the square. -/
theorem sign_mem_square {u y : ℝ} (σ : ℤˣ) (hu : |u| ≤ ε) (hy : y ∈ Icc 0 ε) :
    ((σ : ℤ) : ℂ) * u + y * I ∈ square (2 * ε) := by
  have : |((σ : ℤ) : ℝ) * u| ≤ ε := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa
  simpa using hF.mem_square this hy

/-- The horizontal line at a height as a segment. -/
theorem isHSeg_sign (σ : ℤˣ) {y : ℝ} (hy : y ∈ Icc 0 ε) :
    D.IsHSeg (fun u => F (((σ : ℤ) : ℂ) * u + y * I)) (Icc (-ε) ε) :=
  isHSeg_comp hF.natural σ _ fun _ hu => hF.sign_mem_square σ (abs_le.2 hu) hy

/-- The transversal as a segment. -/
theorem isVSeg : D.IsVSeg (fun y => F (y * I)) (Icc 0 ε) := by
  simpa using isVSeg_comp hF.natural 1 0 fun y hy => show (((1 : ℤˣ) : ℤ) : ℂ) * (y * I) + 0 ∈ _ by
    simpa using hF.mul_I_mem_square hy

/-- The square meets the translates of the transversal only on the transversal. -/
theorem of_mem_transversal {z : ℂ} (hz : z ∈ square (2 * ε)) (h : F z ∈ transversal G F ε) :
    z.re = 0 ∧ z.im ∈ Icc 0 ε := by
  obtain ⟨δ, y, hy, e⟩ := h
  obtain ⟨-, rfl⟩ := hF.free δ _ z (hF.mul_I_mem_square hy) hz e
  simpa using hy

/-- Points of the transversal are equal only with equal translations and heights. -/
theorem smul_eq_smul {γ γ' : G} {z z' : ℂ} (hz : z ∈ square (2 * ε)) (hz' : z' ∈ square (2 * ε))
    (e : γ • F z = γ' • F z') : γ = γ' ∧ z = z' := by
  obtain ⟨h, rfl⟩ := hF.free (γ'⁻¹ * γ) z z' hz hz' (by rw [mul_smul, e, inv_smul_smul])
  exact ⟨(inv_mul_eq_one.1 h).symm, rfl⟩

/-- A prong meets no translate of an end of the transversal. -/
theorem hprong_ne_end [T2Space X] {p : ℝ → X} (hp : IsHProng D p) {u : ℝ} (hu : 0 < u) (γ : G)
    {y : ℝ} (hy : y = 0 ∨ y = ε) : p u ≠ γ • F (y * I) := by
  intro e
  obtain ⟨l, hl, hl0⟩ : ∃ l, D.IsHSeg l univ ∧ l 0 = F (y * I) := by
    rcases hy with rfl | rfl
    · simpa using hF.leaf_zero
    · exact hF.leaf_eps
  exact hprong_notMem_range hp (hl.smul γ) hu ⟨0, by simp only [hl0]; exact e.symm⟩

end IsTransversal

/-- The reverse of a segment on an interval ending at `T`. -/
theorem isHSeg_reverse {a : ℝ} (hh : D.IsHSeg h (Icc a T)) :
    D.IsHSeg (fun u => h (T - u)) (Icc 0 (T - a)) :=
  hh.comp_const_sub T fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩

variable [T2Space X]

/-- The translates of finitely many compact sets form a locally finite family. -/
theorem locallyFinite_smul (D : FlatCover G X) {κ : Type*} [Finite κ] {K : κ → Set X}
    (hK : ∀ i, IsCompact (K i)) : LocallyFinite fun p : G × κ => (p.1 • ·) '' K p.2 := fun x => by
  have := D.locallyCompactSpace
  obtain ⟨C, hC, hxC⟩ := exists_compact_mem_nhds x
  refine ⟨C, hxC, ((D.finite_smul_inter _ (hC.union (isCompact_iUnion hK))).prod
    (finite_univ (α := κ))).subset ?_⟩
  rintro ⟨γ, i⟩ ⟨_, ⟨y, hy, rfl⟩, hyC⟩
  exact ⟨⟨γ • y, ⟨y, Or.inr (mem_iUnion.2 ⟨i, hy⟩), rfl⟩, Or.inl hyC⟩, trivial⟩

/-- The translates of the transversal form a closed set. -/
theorem IsTransversal.isClosed_transversal [ContinuousConstSMul G X] (hF : IsTransversal D F ε) :
    IsClosed (transversal G F ε) := by
  have hK : IsCompact ((fun y : ℝ => F (y * I)) '' Icc 0 ε) :=
    isCompact_Icc.image_of_continuousOn hF.isVSeg.continuousOn
  have h : transversal G F ε =
      ⋃ p : G × Unit, (p.1 • ·) '' ((fun y : ℝ => F (y * I)) '' Icc 0 ε) :=
    Subset.antisymm
      (fun x ⟨γ, y, hy, e⟩ => mem_iUnion.2 ⟨(γ, ()), _, mem_image_of_mem _ hy, e⟩)
      (iUnion_subset fun p => by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact smul_apply_mem_transversal hy)
  rw [h]
  exact (locallyFinite_smul D fun _ => hK).isClosed_iUnion fun p =>
    (hK.image (continuous_const_smul p.1)).isClosed

/-- A segment which starts as a horizontal line of the square follows it. -/
theorem IsTransversal.eqOn_start (hF : IsTransversal D F ε) {b : ℝ} (hb : 0 ≤ b) (hbε : b ≤ ε)
    (hh : D.IsHSeg h (Icc 0 b)) (ht : t ∈ Icc 0 ε) (σ : ℤˣ)
    (hs : ∀ᶠ u : ℝ in 𝓝[≥] 0, h u = γ • F (((σ : ℤ) : ℂ) * u + t * I)) :
    EqOn h (fun u => γ • F (((σ : ℤ) : ℂ) * u + t * I)) (Icc 0 b) :=
  hh.eqOn_of_start (((hF.isHSeg_sign σ ht).mono fun u hu => ⟨by linarith [hu.1, hF.pos],
    hu.2.trans hbε⟩).smul γ) isPreconnected_Icc ⟨le_rfl, hb⟩ Icc_subset_Ici_self hs

namespace IsReturn

variable (hF : IsTransversal D F ε) (R : IsReturn D F ε σ t h T γ τ w)
include hF R

/-- A return starts as a horizontal line of the square. -/
theorem eqOn_start : EqOn h (fun u => F (((σ : ℤ) : ℂ) * u + t * I)) (Icc 0 (min ε T)) := by
  have := hF.eqOn_start (γ := 1) (le_min hF.pos.le R.pos.le) (min_le_left _ _)
    (R.seg.mono (Icc_subset_Icc_right (min_le_right _ _))) R.start_mem σ (by simpa using R.start)
  simpa using this

/-- A return ends as a horizontal line of the square. -/
theorem eqOn_finish :
    EqOn (fun u => h (T - u)) (fun u => γ • F (((τ : ℤ) : ℂ) * u + w * I)) (Icc 0 (min ε T)) :=
  hF.eqOn_start (le_min hF.pos.le R.pos.le) (min_le_left _ _)
    ((isHSeg_reverse R.seg).mono (Icc_subset_Icc_right (by simp))) R.end_mem τ R.finish

/-- The first point of a return. -/
theorem apply_zero : h 0 = F (t * I) := by
  simpa using R.eqOn_start hF ⟨le_rfl, le_min hF.pos.le R.pos.le⟩

/-- The last point of a return. -/
theorem apply_length : h T = γ • F (w * I) := by
  simpa using R.eqOn_finish hF ⟨le_rfl, le_min hF.pos.le R.pos.le⟩

/-- A return is longer than the transversal. -/
theorem le_length : ε ≤ T := by
  by_contra! hlt
  have h1 := R.eqOn_start hF ⟨R.pos.le, le_min hlt.le le_rfl⟩
  simp only [R.apply_length hF] at h1
  obtain ⟨-, e⟩ := hF.free γ _ _ (hF.mul_I_mem_square R.end_mem)
    (hF.sign_mem_square σ (by rw [abs_of_pos R.pos]; exact hlt.le) R.start_mem) h1
  have := congrArg Complex.re e
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [R.pos.ne, R.pos.ne'] at this

omit hF [T2Space X] in
/-- The reverse of a return is a return. -/
theorem symm : IsReturn D F ε τ w (fun u => γ⁻¹ • h (T - u)) T γ⁻¹ σ t where
  pos := R.pos
  seg := ((isHSeg_reverse R.seg).mono (by simp)).smul γ⁻¹
  start_mem := R.end_mem
  end_mem := R.start_mem
  start := R.finish.mono fun u hu => by simp only [hu, inv_smul_smul]
  finish := R.start.mono fun u hu => by simp only [sub_sub_cancel, hu]
  free u hu := fun hm => R.free (T - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    (smul_mem_transversal.1 hm)

/-- The last point of a return is in a translate. -/
theorem length_mem : h T ∈ transversal G F ε :=
  R.apply_length hF ▸ smul_apply_mem_transversal R.end_mem

/-- A return is determined by its start. -/
theorem unique {h' : ℝ → X} {T' w' : ℝ} {γ' : G} {τ' : ℤˣ}
    (R' : IsReturn D F ε σ t h' T' γ' τ' w') :
    T = T' ∧ γ = γ' ∧ τ = τ' ∧ w = w' ∧ EqOn h h' (Icc 0 T) := by
  have hp : 0 < min T T' := lt_min R.pos R'.pos
  have heq : EqOn h h' (Icc 0 (min T T')) := by
    refine (R.seg.mono (Icc_subset_Icc_right (min_le_left _ _))).eqOn_of_start
      (R'.seg.mono (Icc_subset_Icc_right (min_le_right _ _))) isPreconnected_Icc ⟨le_rfl, hp.le⟩
      Icc_subset_Ici_self ?_
    filter_upwards [R.start, R'.start] with u hu hu' using hu.trans hu'.symm
  obtain rfl : T = T' := by
    rcases lt_trichotomy T T' with hlt | e | hlt
    · exact absurd (heq ⟨R.pos.le, le_min le_rfl hlt.le⟩ ▸ R.length_mem hF)
        (R'.free T ⟨R.pos, hlt⟩)
    · exact e
    · exact absurd ((heq ⟨R'.pos.le, le_min hlt.le le_rfl⟩).symm ▸ R'.length_mem hF)
        (R.free T' ⟨R'.pos, hlt⟩)
  rw [min_self] at heq
  refine ⟨rfl, ?_⟩
  have hε := hF.pos
  have hm : ∀ u, u ∈ Icc (0 : ℝ) ε → γ = γ' ∧
      ((τ : ℤ) : ℂ) * u + w * I = ((τ' : ℤ) : ℂ) * u + w' * I := fun u hu => by
    have hu' : u ∈ Icc 0 (min ε T) := ⟨hu.1, le_min hu.2 (hu.2.trans (R.le_length hF))⟩
    have h1 := R.eqOn_finish hF hu'
    have h2 := R'.eqOn_finish hF hu'
    simp only at h1 h2
    rw [heq ⟨by linarith [hu'.2, min_le_right ε T], by linarith [hu.1]⟩] at h1
    exact hF.smul_eq_smul (hF.sign_mem_square τ (by rw [abs_of_nonneg hu.1]; exact hu.2) R.end_mem)
      (hF.sign_mem_square τ' (by rw [abs_of_nonneg hu.1]; exact hu.2) R'.end_mem) (h1.symm.trans h2)
  obtain ⟨hγ, e⟩ := hm ε ⟨hε.le, le_rfl⟩
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp at e1 e2
  refine ⟨hγ, ?_, e2, heq⟩
  rcases e1 with e1 | e1
  · exact Units.ext e1
  · exact absurd e1 hε.ne'

/-- **No return comes back to its start.** -/
theorem ne_self (hn : D.NoInvariantLeaf) (hτ : τ = σ) : w ≠ t := by
  rintro rfl
  subst hτ
  obtain ⟨-, hγ, -, -, heq⟩ := R.symm.unique hF R
  have hhalf : T / 2 ∈ Icc 0 T := ⟨by linarith [R.pos], by linarith [R.pos]⟩
  have h1 := heq hhalf
  simp only [show T - T / 2 = T / 2 by ring] at h1
  obtain rfl : γ = 1 := by simpa using eq_one_of_smul_eq D h1
  have e := (R.apply_length hF).trans (by simp [R.apply_zero hF] : (1 : G) • F (w * I) = h 0)
  exact R.pos.ne' (R.seg.injOn hn ordConnected_Icc ⟨R.pos.le, le_rfl⟩ ⟨le_rfl, R.pos.le⟩ e)

end IsReturn

/-- **A compact segment meets the translates of the transversal finitely often.** -/
theorem finite_inter_transversal [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : D.IsIrreducible) (hF : IsTransversal D F ε) {s : Set ℝ} (hh : D.IsHSeg h s) {c d : ℝ}
    (hcd : Icc c d ⊆ s) : {u ∈ Icc c d | h u ∈ transversal G F ε}.Finite := by
  have hK : IsCompact (h '' Icc c d ∪ (fun y : ℝ => F (y * I)) '' Icc 0 ε) :=
    (isCompact_Icc.image_of_continuousOn (hh.mono hcd).continuousOn).union
      (isCompact_Icc.image_of_continuousOn hF.isVSeg.continuousOn)
  have hsing : ∀ δ : G, {u ∈ Icc c d | ∃ y ∈ Icc 0 ε, δ • F (y * I) = h u}.Subsingleton := by
    rintro δ u ⟨hu, y, hy, e⟩ u' ⟨hu', y', hy', e'⟩
    exact (meet_unique P ordConnected_Icc ordConnected_Icc (hh.mono hcd) (hF.isVSeg.smul δ)
      hu hu' hy hy' e.symm e'.symm).1
  refine ((D.finite_smul_inter _ hK).biUnion fun δ _ => (hsing δ).finite).subset ?_
  rintro u ⟨hu, δ, y, hy, e⟩
  exact mem_biUnion (show δ ∈ _ from ⟨δ • F (y * I), ⟨F (y * I), Or.inr (mem_image_of_mem _ hy),
    rfl⟩, Or.inl ⟨u, hu, e.symm⟩⟩) ⟨hu, y, hy, e⟩

/-- **The first meeting with a translate.** -/
theorem exists_first [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (P : D.IsIrreducible)
    (hF : IsTransversal D F ε) {s : Set ℝ} (hh : D.IsHSeg h s) (hs : s.OrdConnected)
    (hclear : ∃ η ∈ s, 0 < η ∧ ∀ u ∈ Ioc 0 η, h u ∉ transversal G F ε) {u₀ : ℝ} (hu₀ : u₀ ∈ s)
    (hu₀0 : 0 < u₀) (hhit : h u₀ ∈ transversal G F ε) :
    ∃ T ∈ s, 0 < T ∧ T ≤ u₀ ∧ h T ∈ transversal G F ε ∧
      ∀ u ∈ Ioo 0 T, h u ∉ transversal G F ε := by
  obtain ⟨η, hη, hη0, hclr⟩ := hclear
  have hηu : η ≤ u₀ := le_of_not_ge fun hle => hclr u₀ ⟨hu₀0, hle⟩ hhit
  have hfin := finite_inter_transversal P hF hh (hs.out hη hu₀)
  obtain ⟨T, hT, hmin⟩ := exists_min_image _ (fun u => u) hfin ⟨u₀, ⟨hηu, le_rfl⟩, hhit⟩
  refine ⟨T, hs.out hη hu₀ hT.1, hη0.trans_le hT.1.1, hT.1.2, hT.2, fun u hu hm => ?_⟩
  rcases le_or_gt u η with hle | hlt
  · exact hclr u ⟨hu.1, hle⟩ hm
  · exact (hmin u ⟨⟨hlt.le, hu.2.le.trans hT.1.2⟩, hm⟩).not_gt hu.2

omit [T2Space X] in
/-- A segment arrives at a translate as a horizontal line of the square. -/
theorem exists_finish (hF : IsTransversal D F ε) (hT : 0 < T) (hh : D.IsHSeg h (Icc 0 T))
    (hw : w ∈ Icc 0 ε) (e : h T = γ • F (w * I)) :
    ∃ τ : ℤˣ, ∀ᶠ u : ℝ in 𝓝[≥] 0, h (T - u) = γ • F (((τ : ℤ) : ℂ) * u + w * I) := by
  obtain ⟨τ, hτ⟩ := IsHSeg.exists_line_eq (isHSeg_reverse hh) (t₀ := 0) ⟨le_rfl, by linarith⟩
    (D.natural_smul hF.natural γ) (z := (w : ℂ) * I) (hF.mul_I_mem_square hw)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hF.pos] with r hr
      rw [add_comm]
      exact hF.mem_square (by simpa using le_of_lt (Metric.mem_ball.1 hr)) hw)
    (by simpa using e)
  refine ⟨τ, ?_⟩
  have hle : 𝓝[≥] (0 : ℝ) = 𝓝[Icc 0 (T - 0)] 0 := by
    rw [sub_zero, nhdsWithin_Icc_eq_nhdsGE hT]
  rw [hle]
  filter_upwards [hτ] with u hu
  simpa using hu

omit [T2Space X] in
/-- The ends of small half squares avoid the translates. -/
theorem IsTransversal.notMem_of_pos (hF : IsTransversal D F ε) (σ : ℤˣ) {u : ℝ} (hu : u ∈ Ioc 0 ε)
    (ht : t ∈ Icc 0 ε) : F (((σ : ℤ) : ℂ) * u + t * I) ∉ transversal G F ε := fun hm => by
  have := (hF.of_mem_transversal (hF.sign_mem_square σ (by rw [abs_of_pos hu.1]; exact hu.2) ht)
    hm).1
  simp [hu.1.ne'] at this

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A long segment meets a translate. -/
theorem exists_hit (P : D.IsIrreducible) (hF : IsTransversal D F ε) {p : ℝ → X}
    (hp : D.IsHSeg p (Ici (0 : ℝ))) : ∃ u > 0, p u ∈ transversal G F ε := by
  obtain ⟨H, hH, hmeet⟩ := P.isMinimal ε hF.pos
  obtain ⟨δ, s, hs, y, hy, e⟩ := hmeet (fun u => p (u + 1)) _
    ((hp.comp_add_const 1 (s' := Icc 0 H) fun u hu => show (0 : ℝ) ≤ u + 1 by linarith [hu.1]))
    hF.isVSeg
  exact ⟨s + 1, by linarith [hs.1], δ, y, hy, e.symm⟩

/-- **Rays return.** A ray from a side of the transversal returns unless it runs into a special
point first. -/
theorem exists_return_or_germ (P : D.IsIrreducible) (hF : IsTransversal D F ε) (σ : ℤˣ)
    (ht : t ∈ Icc 0 ε) :
    (∃ h T γ τ w, IsReturn D F ε σ t h T γ τ w) ∨
      ∃ h L, 0 < L ∧ D.IsHSeg h (Ico 0 L) ∧
        (∀ᶠ u : ℝ in 𝓝[≥] 0, h u = F (((σ : ℤ) : ℂ) * u + t * I)) ∧
        (∃ q j, ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q (2 * j) u) ∧
        ∀ u ∈ Ioo 0 L, h u ∉ transversal G F ε := by
  have hnat : IsNatural D.charts (fun z => F (((σ : ℤ) : ℂ) * z)) (square (2 * ε)) := by
    simpa using hF.natural.comp_affine σ 0 (U := square (2 * ε)) fun z hz => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [square] using hz
  have hval : ∀ u : ℝ, ((σ : ℤ) : ℂ) * ((u : ℂ) + (((σ : ℤ) : ℝ) * t : ℝ) * I) =
      ((σ : ℤ) : ℂ) * u + t * I := fun u => by
    push_cast
    linear_combination (t : ℂ) * I * Surface.sign_mul_self σ
  have hc : ((((σ : ℤ) : ℝ) * t : ℝ) : ℂ) * I ∈ square (2 * ε) := by
    have := hF.mul_I_mem_square ht
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [square] using this
  -- a return is made from the first meeting
  have make : ∀ (h : ℝ → X) (s : Set ℝ), D.IsHSeg h s → s.OrdConnected → (0 : ℝ) ∈ s →
      (∃ b ∈ s, 0 < b) → (∀ᶠ u : ℝ in 𝓝[≥] 0, h u = F (((σ : ℤ) : ℂ) * u + t * I)) →
      (∃ u ∈ s, 0 < u ∧ h u ∈ transversal G F ε) → ∃ h T γ τ w, IsReturn D F ε σ t h T γ τ w := by
    intro h s hh hs h0 ⟨b, hb, hb0⟩ hst ⟨u₀, hu₀, hu₀0, hhit⟩
    have hsub : Icc 0 (min b ε) ⊆ s := (Icc_subset_Icc_right (min_le_left _ _)).trans (hs.out h0 hb)
    have heq := hF.eqOn_start (γ := 1) (le_min hb0.le hF.pos.le) (min_le_right _ _) (hh.mono hsub)
      ht σ (by simpa using hst)
    obtain ⟨T, hT, hT0, -, ⟨γ, w, hw, e⟩, hfree⟩ := exists_first P hF hh hs
      ⟨min b ε, hsub ⟨le_min hb0.le hF.pos.le, le_rfl⟩, lt_min hb0 hF.pos, fun u hu => by
        rw [heq ⟨hu.1.le, hu.2⟩]
        simpa using hF.notMem_of_pos σ ⟨hu.1, hu.2.trans (min_le_right _ _)⟩ ht⟩
      hu₀ hu₀0 hhit
    obtain ⟨τ, hτ⟩ := exists_finish hF hT0 (hh.mono (hs.out h0 hT)) hw e.symm
    exact ⟨h, T, γ, τ, w, hT0, hh.mono (hs.out h0 hT), ht, hw, hst, hτ, hfree⟩
  rcases exists_ray (isOpen_square _) hnat hc with ⟨h, hh, hst⟩ | ⟨L, hL, h, hh, hst, hgerm⟩
  · refine Or.inl (make h _ hh ordConnected_Ici self_mem_Ici ⟨1, mem_Ici.2 zero_le_one, one_pos⟩
      (hst.mono fun u hu => hu.trans (congrArg F (hval u))) ?_)
    obtain ⟨u, hu, hm⟩ := exists_hit P hF hh
    exact ⟨u, hu.le, hu, hm⟩
  · have hst' : ∀ᶠ u : ℝ in 𝓝[≥] 0, h u = F (((σ : ℤ) : ℂ) * u + t * I) :=
      hst.mono fun u hu => hu.trans (congrArg F (hval u))
    by_cases hhit : ∀ u ∈ Ioo 0 L, h u ∉ transversal G F ε
    · exact Or.inr ⟨h, L, hL, hh, hst', hgerm, hhit⟩
    · push Not at hhit
      obtain ⟨u, hu, hm⟩ := hhit
      exact Or.inl (make h _ hh ordConnected_Ico ⟨le_rfl, hL⟩
        ⟨L / 2, ⟨by linarith, by linarith⟩, half_pos hL⟩ hst' ⟨u, Ioo_subset_Ico_self hu, hu.1, hm⟩)

/-- **Prongs arrive.** A prong meets the translates first at an inner point of one of them. -/
theorem exists_arrival [ContinuousConstSMul G X] (P : D.IsIrreducible) (hF : IsTransversal D F ε)
    {p : ℝ → X} (hp : IsHProng D p) :
    ∃ T : ℝ, ∃ γ : G, ∃ τ : ℤˣ, ∃ w : ℝ, 0 < T ∧ w ∈ Ioo 0 ε ∧
      (∀ᶠ u : ℝ in 𝓝[≥] 0, p (T - u) = γ • F (((τ : ℤ) : ℂ) * u + w * I)) ∧
      ∀ u ∈ Ioo 0 T, p u ∉ transversal G F ε := by
  obtain ⟨s, hs, hout⟩ := exists_outsideStars_hseg (D := D.rotate)
    (isHSeg_rotate_iff_isVSeg.2 hF.isVSeg)
  obtain ⟨q, j, hq⟩ := hprong_eqOn_quarter P.noSaddle hp
  have hclear : ∀ u ∈ Ioo 0 s, p u ∉ transversal G F ε := by
    rintro u hu ⟨δ, y, hy, e⟩
    have h1 := (outsideStars_rotate.1 (hout y hy)).smul (s := s) hs.2 δ
    rw [e] at h1
    exact h1.2 q (2 * j) u (ofReal_mem_quarterDisc ⟨hu.1, hu.2⟩)
      (hq u ⟨hu.1, hu.2.trans_le hs.2⟩).symm
  obtain ⟨u₀, hu₀, hhit⟩ := exists_hit P hF (p := fun u => p (u + 1))
    (hp.1.comp_add_const 1 fun u (hu : 0 ≤ u) => show (0 : ℝ) < u + 1 by linarith)
  obtain ⟨T, hT, hT0, -, ⟨γ, w, hw, e⟩, hfree⟩ := exists_first P hF hp.1 ordConnected_Ioi
    ⟨s / 2, half_pos hs.1, half_pos hs.1, fun u hu => hclear u ⟨hu.1, by linarith [hu.2, hs.1]⟩⟩
    (show u₀ + 1 ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith) (by linarith) hhit
  have hw' : w ∈ Ioo 0 ε := by
    refine ⟨hw.1.lt_of_ne fun h => ?_, hw.2.lt_of_ne fun h => ?_⟩
    · exact hF.hprong_ne_end hp hT0 γ (Or.inl h.symm) e.symm
    · exact hF.hprong_ne_end hp hT0 γ (Or.inr h) e.symm
  have hsub : Icc (T / 2) T ⊆ Ioi 0 := fun u hu => show (0 : ℝ) < u by linarith [hu.1]
  obtain ⟨τ, hτ⟩ := exists_finish hF (half_pos hT0) (h := fun u => p (u + T / 2))
    (hp.1.comp_add_const _ fun u hu => show 0 < u + T / 2 by linarith [hu.1]) hw
    (by simpa using e.symm)
  refine ⟨T, γ, τ, w, hT0, hw', hτ.mono fun u hu => ?_, hfree⟩
  rw [show T - u = T / 2 - u + T / 2 by ring]
  exact hu

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Nearby returns are parallel.** -/
theorem IsReturn.eventually_shift [ContinuousConstSMul G X] (hF : IsTransversal D F ε)
    (R : IsReturn D F ε σ t h T γ τ w) (ht : t ∈ Ioo 0 ε) (hw : w ∈ Ioo 0 ε) :
    ∀ᶠ t' in 𝓝 t, ∃ h', IsReturn D F ε σ t' h' T γ τ
      (w - ((σ * τ : ℤˣ) : ℤ) * (t' - t)) := by
  have hε := hF.pos
  set s : ℝ := ((σ : ℤ) : ℝ)
  have hnat : IsNatural D.charts (fun z => F (((σ : ℤ) : ℂ) * z)) (square (2 * ε)) := by
    simpa using hF.natural.comp_affine σ 0 (U := square (2 * ε)) fun z hz => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [square] using hz
  have hval : ∀ (u t' : ℝ), ((σ : ℤ) : ℂ) * ((u : ℂ) + (s * t' : ℝ) * I) =
      ((σ : ℤ) : ℂ) * u + t' * I := fun u t' => by
    simp only [s]
    push_cast
    linear_combination (t' : ℂ) * I * Surface.sign_mul_self σ
  have hsc : ((s * t : ℝ) : ℂ) * I ∈ square (2 * ε) := by
    have := hF.mul_I_mem_square R.start_mem
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [square, s] using this
  obtain ⟨δ, hδ, Ψ, hΨ, hΨF, hΨh⟩ := exists_sweep (isOpen_square _) hnat hsc R.pos R.seg
    (R.start.mono fun u hu => by simp only [hu, hval])
  set dom : Set ℂ := {z | z.re ∈ Ioo (-δ) (T + δ) ∧ |z.im - s * t| < δ}
  have hdo : IsOpen dom := (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)
  -- the sweep near the end
  set lin : ℂ → ℂ := fun z =>
    (((-τ : ℤˣ) : ℤ) : ℂ) * (z - ((T : ℂ) + (s * t : ℝ) * I)) + w * I
  set zT : ℂ := (T : ℂ) + (s * t : ℝ) * I
  have hzT : zT ∈ dom := ⟨⟨by simp [zT]; linarith [R.pos], by simp [zT]; linarith⟩,
    by simpa [zT] using hδ⟩
  obtain ⟨ρ, hρ, hρdom⟩ := Metric.isOpen_iff.1 hdo zT hzT
  set r := min ρ ε
  have hr : 0 < r := lt_min hρ hε
  have hlinmaps : MapsTo lin (Metric.ball zT r) (square (2 * ε)) := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := ((abs_re_le_norm _).trans_lt hz).trans_le (min_le_right _ _)
    have h2 := ((abs_im_le_norm _).trans_lt hz).trans_le (min_le_right _ _)
    simp only [zT, sub_re, sub_im] at h1 h2
    rw [abs_lt] at h1 h2
    refine ⟨abs_lt.2 ?_, abs_lt.2 ?_⟩ <;>
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simp [lin] at h1 h2 ⊢ <;>
      constructor <;> linarith [hw.1, hw.2]
  have hΨend : EqOn Ψ (fun z => γ • F (lin z)) (Metric.ball zT r) := by
    refine eqOn_of_line (hΨ.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hρdom))
      (D.natural_smul ?_ γ) (convex_ball _ _).isPreconnected
      (z := zT - ((r / 2 : ℝ) : ℂ)) ?_ ?_
    · refine (hF.natural.comp_affine (-τ) (-((((-τ : ℤˣ) : ℤ) : ℂ) * zT) + w * I)
        (U := Metric.ball zT r) fun z hz => ?_).congr fun z _ => congrArg F ?_
      · have e : lin z = (((-τ : ℤˣ) : ℤ) : ℂ) * z + (-((((-τ : ℤˣ) : ℤ) : ℂ) * zT) + w * I) := by
          simp only [lin, zT]
          ring
        simp only
        rw [← e]
        exact hlinmaps hz
      · simp only [lin, zT]
        ring
    · simp only [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_real,
        Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]
      linarith
    · have hb : 0 < min ε T := lt_min hε R.pos
      filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hr) hb),
        Ioo_mem_nhdsGT (half_pos R.pos)] with x hx hx'
      have hxr : x < r / 2 := hx.2.trans_le (min_le_left _ _)
      refine ⟨?_, ?_⟩
      · simp only [Metric.mem_ball, dist_eq_norm,
          show zT - ((r / 2 : ℝ) : ℂ) + x - zT = ((x - r / 2 : ℝ) : ℂ) by push_cast; ring,
          norm_real, Real.norm_eq_abs]
        rw [abs_of_neg (by linarith)]
        linarith [hx.1]
      · have hu : r / 2 - x ∈ Icc 0 (min ε T) := by
          refine ⟨by linarith, le_min ?_ ?_⟩
          · linarith [min_le_right ρ ε, hx.1]
          · linarith [min_le_right ρ ε, hx.1, R.le_length hF]
        have hu' : T - (r / 2 - x) ∈ Icc 0 T :=
          ⟨by linarith [hu.2, min_le_right ε T], by linarith [hu.1]⟩
        have e1 := hΨh _ hu'
        have e2 := R.eqOn_finish hF hu
        simp only at e2
        rw [show zT - ((r / 2 : ℝ) : ℂ) + x = ((T - (r / 2 - x) : ℝ) : ℂ) + (s * t : ℝ) * I by
          simp only [zT]; push_cast; ring, e1, e2]
        congr 2
        simp [lin]
        ring
  -- the middle avoids the translates
  obtain ⟨U, hU, hUsub⟩ := Metric.mem_nhds_iff.1 hΨF
  set η := min (min U ε) r / 2 with hηdef
  have hη : 0 < η := half_pos (lt_min (lt_min hU hε) hr)
  have hηU : η < U := by
    linarith [min_le_left (min U ε) r, min_le_left U ε, hηdef]
  have hηε : η < ε := by
    linarith [min_le_left (min U ε) r, min_le_right U ε, hηdef]
  have hηr : η < r := by linarith [min_le_right (min U ε) r, hηdef]
  have hηT : η < T := hηε.trans_le (R.le_length hF)
  have hΨc : ContinuousOn Ψ dom := hΨ.continuousOn
  obtain ⟨C, hC, hCcl⟩ : ∃ C : Set X, IsClosed C ∧ C = transversal G F ε :=
    ⟨_, hF.isClosed_transversal, rfl⟩
  have hmid : ∀ᶠ y in 𝓝 (s * t), ∀ x ∈ Icc η (T - η), (x : ℂ) + (y : ℝ) * I ∈ dom ∧
      Ψ ((x : ℂ) + (y : ℝ) * I) ∉ C := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hxm : (x : ℂ) + ((s * t : ℝ) : ℂ) * I ∈ dom :=
      ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simpa using hδ⟩
    have hcont : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) (x, s * t) := by
      fun_prop
    have h1 : ∀ᶠ z in 𝓝 ((x : ℂ) + ((s * t : ℝ) : ℂ) * I), z ∈ dom ∧ Ψ z ∉ C := by
      refine (hdo.eventually_mem hxm).and
        ((hΨc.continuousAt (hdo.mem_nhds hxm)).eventually (hC.isOpen_compl.eventually_mem ?_))
      rw [mem_compl_iff, hCcl, hΨh x ⟨hη.le.trans hx.1, by linarith [hx.2]⟩]
      exact R.free x ⟨hη.trans_le hx.1, by linarith [hx.2]⟩
    have h2 := hcont.tendsto.eventually h1
    have hswap : Tendsto (fun p : ℝ × ℝ => (p.2, p.1)) (𝓝 (s * t, x)) (𝓝 (x, s * t)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    exact hswap.eventually h2
  have hlim : Tendsto (fun t' : ℝ => s * t') (𝓝 t) (𝓝 (s * t)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hsτ : ∀ t', ((σ * τ : ℤˣ) : ℤ) * (t' - t) = ((τ : ℤ) : ℝ) * (s * t' - s * t) := fun t' => by
    simp only [s]
    push_cast
    ring
  have hlim' : Tendsto (fun t' : ℝ => w - ((σ * τ : ℤˣ) : ℤ) * (t' - t)) (𝓝 t) (𝓝 w) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hlim.eventually hmid, Ioo_mem_nhds ht.1 ht.2,
    hlim'.eventually (Ioo_mem_nhds hw.1 hw.2),
    hlim.eventually (Metric.ball_mem_nhds _ (show 0 < min (min δ (U - η)) (r - η) from
      lt_min (lt_min hδ (by linarith)) (by linarith)))] with t' hmid' ht' hw' hball
  rw [Real.dist_eq] at hball
  have hbδ : |s * t' - s * t| < δ :=
    hball.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hbU : |s * t' - s * t| + η < U := by
    linarith [hball.trans_le ((min_le_left (min δ (U - η)) (r - η)).trans (min_le_right _ _))]
  have hbr : |s * t' - s * t| + η < r := by
    linarith [hball.trans_le (min_le_right (min δ (U - η)) (r - η))]
  set w' := w - ((σ * τ : ℤˣ) : ℤ) * (t' - t) with hw'def
  set h' : ℝ → X := fun x => Ψ ((x : ℂ) + (s * t' : ℝ) * I)
  -- the two ends
  have hstart : ∀ x : ℝ, |x| ≤ η → h' x = F (((σ : ℤ) : ℂ) * x + t' * I) := fun x hx => by
    rw [← hval x t']
    refine hUsub ?_
    rw [Metric.mem_ball, dist_eq_norm, show (x : ℂ) + (s * t' : ℝ) * I - ((s * t : ℝ) : ℂ) * I =
      (x : ℂ) + ((s * t' - s * t : ℝ) : ℂ) * I by push_cast; ring]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp
    linarith
  have hfin : ∀ x : ℝ, |x| ≤ η → h' (T - x) = γ • F (((τ : ℤ) : ℂ) * x + w' * I) := fun x hx => by
    have hmem : ((T - x : ℝ) : ℂ) + (s * t' : ℝ) * I ∈ Metric.ball zT r := by
      rw [Metric.mem_ball, dist_eq_norm, show ((T - x : ℝ) : ℂ) + (s * t' : ℝ) * I - zT =
        ((-x : ℝ) : ℂ) + ((s * t' - s * t : ℝ) : ℂ) * I by simp only [zT]; push_cast; ring]
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp
      linarith
    simp only [h', hΨend hmem]
    congr 2
    have hh := hsτ t'
    simp only [lin, w']
    push_cast at hh ⊢
    rw [Complex.ext_iff]
    constructor
    · simp
    · simp
      linarith
  refine ⟨h', R.pos, ?_, Ioo_subset_Icc_self ht', Ioo_subset_Icc_self hw', ?_, ?_, fun x hx => ?_⟩
  · refine isHSeg_line hΨ _ fun x hx => ⟨?_, by simpa using hbδ⟩
    simp
    constructor <;> linarith [hx.1, hx.2]
  · filter_upwards [Ico_mem_nhdsGE hη] with x hx
    exact hstart x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)
  · filter_upwards [Ico_mem_nhdsGE hη] with x hx
    exact hfin x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)
  · rcases le_or_gt x η with hxη | hxη
    · rw [hstart x (by rw [abs_of_pos hx.1]; exact hxη)]
      exact hF.notMem_of_pos σ ⟨hx.1, hxη.trans hηε.le⟩ (Ioo_subset_Icc_self ht')
    rcases le_or_gt x (T - η) with hxT | hxT
    · exact hCcl ▸ (hmid' x ⟨hxη.le, hxT⟩).2
    · rw [show x = T - (T - x) by ring, hfin _ (by rw [abs_of_pos (by linarith [hx.2])]; linarith),
        smul_mem_transversal]
      exact hF.notMem_of_pos τ ⟨by linarith [hx.2], by linarith⟩ (Ioo_subset_Icc_self hw')

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Transversals exist.** -/
theorem exists_isTransversal (D : FlatCover G X) [Nonempty X] :
    ∃ F ε, IsTransversal D F ε := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, -, e, he, hx⟩ := exists_regular_mem D (Filter.univ_mem (f := 𝓝 x₀))
  obtain ⟨V, hV, hfree⟩ := D.exists_nhds_disjoint x
  obtain ⟨r, hr, hsub⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds (e.map_source hx))
    ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (e.left_inv hx ▸ hV)))
  -- two heights on complete leaves
  have hseg : D.IsVSeg (fun y : ℝ => e.symm (e x + y * I)) (Ioo (-(r / 16)) (r / 16)) := by
    have := isVSeg_comp (s := Ioo (-(r / 16)) (r / 16)) (D.isNatural_symm he) 1 (e x)
      fun y hy => show (((1 : ℤˣ) : ℤ) : ℂ) * (y * I) + e x ∈ e.target from (hsub ?_).1
    · simpa [add_comm] using this
    · simp only [Units.val_one, Int.cast_one, one_mul, Metric.mem_ball, dist_eq_norm,
        add_sub_cancel_right, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
      exact abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcount := hseg.countable_not_complete
  have pick : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo (-(r / 16)) (r / 16) →
      ∃ y ∈ Ioo a b, ∃ l, D.IsHSeg l univ ∧ l 0 = e.symm (e x + y * I) := by
    intro a b hab hsub'
    by_contra! hno
    refine (Cardinal.Real.Ioo_countable_iff.not.2 hab.not_ge) (hcount.mono ?_)
    intro y hy
    exact ⟨hsub' hy, fun ⟨l, hl, hl0⟩ => hno y hy l hl hl0⟩
  obtain ⟨a, ha, la, hla, hla0⟩ := pick (-(r / 16)) 0 (by linarith)
    (Ioo_subset_Ioo le_rfl (by linarith))
  obtain ⟨b, hb, lb, hlb, hlb0⟩ := pick 0 (r / 16) (by linarith)
    (Ioo_subset_Ioo (by linarith) le_rfl)
  have hball : ∀ z ∈ square (2 * (b - a)), z + (e x + a * I) ∈ Metric.ball (e x) r := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm, show z + (e x + a * I) - e x = z + a * I by ring]
    refine (norm_add_le _ _).trans_lt ?_
    have h1 := norm_le_abs_re_add_abs_im z
    simp only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
    rw [abs_of_neg ha.2]
    linarith [hz.1, hz.2, ha.1, hb.2]
  refine ⟨fun z => e.symm (z + (e x + a * I)), b - a, by linarith [ha.2, hb.1], ?_, ?_,
    ⟨la, hla, by simpa using hla0⟩, ⟨lb, hlb, ?_⟩⟩
  · simpa using (D.isNatural_symm he).comp_affine 1 (e x + a * I) (U := square (2 * (b - a)))
      fun z hz => show (((1 : ℤˣ) : ℤ) : ℂ) * z + (e x + a * I) ∈ e.target by
        simpa using (hsub (hball z hz)).1
  · intro γ z w hz hw heq
    obtain rfl := hfree γ ⟨e.symm (w + (e x + a * I)), ⟨_, (hsub (hball z hz)).2, heq⟩,
      (hsub (hball w hw)).2⟩
    exact ⟨rfl, add_right_cancel
      (e.symm.injOn (hsub (hball z hz)).1 (hsub (hball w hw)).1 (by simpa using heq))⟩
  · rw [hlb0]
    congr 1
    push_cast
    ring

end StandardForms.CurveGraph
