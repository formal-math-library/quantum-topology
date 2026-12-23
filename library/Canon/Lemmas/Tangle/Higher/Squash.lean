import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.IntGap
import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The pieces of a family of tangles as families of bordisms

The first `m` coordinates of a tangle in `ℝ^m × ℝ^k` are directions in which it is not cut: their
gaps divide it into pieces.  A piece becomes a family of bordisms embedded in `ℝ^m × ℝ^k` and cut
in the last `k` directions once these coordinates are squashed by `u ↦ u / √(1 + u²)` into
`(-1, 1)`, so that it is bounded.

## Main definitions

* `HigherTangle.squash`, `HigherTangle.unsquash`, and `HigherTangle.squashTotal` on total spaces.
* `HigherTangle.TangSimplex.piece σ c`: the part of `σ` in the gaps `c`.
* `HigherTangle.TangSimplex.squashPiece σ c`: the piece as a simplex of embedded bordisms.
* `HigherTangle.TangSimplex.mem_verticalSpace_squashPiece`: its vertical tangent spaces.
-/

open scoped ContDiff Topology

namespace HigherTangle

open HigherBord

/-- The squashing `u ↦ u / √(1 + u²)` of the line onto `(-1, 1)`. -/
noncomputable def squash (u : ℝ) : ℝ := u / √(1 + u ^ 2)

/-- The inverse `w ↦ w / √(1 - w²)` of the squashing on `(-1, 1)`. -/
noncomputable def unsquash (w : ℝ) : ℝ := w / √(1 - w ^ 2)

/-- The squashing lands in `(-1, 1)`. -/
theorem squash_sq_lt_one (u : ℝ) : squash u ^ 2 < 1 := by
  rw [squash, div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
  linarith

/-- Unsquashing undoes squashing. -/
theorem unsquash_squash (u : ℝ) : unsquash (squash u) = u := by
  have h : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : √(1 - squash u ^ 2) = 1 / √(1 + u ^ 2) := by
    rw [squash, div_pow, Real.sq_sqrt (by positivity), ← Real.sqrt_one, ← Real.sqrt_div zero_le_one,
      Real.sqrt_one]
    congr 1
    field_simp
    ring
  rw [unsquash, h1, squash]
  field_simp

/-- Squashing undoes unsquashing on `(-1, 1)`. -/
theorem squash_unsquash {w : ℝ} (hw : w ^ 2 < 1) : squash (unsquash w) = w := by
  have h : 0 < √(1 - w ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h1 : √(1 + unsquash w ^ 2) = 1 / √(1 - w ^ 2) := by
    rw [unsquash, div_pow, Real.sq_sqrt (by linarith), ← Real.sqrt_one,
      ← Real.sqrt_div zero_le_one, Real.sqrt_one]
    congr 1
    have : 1 - w ^ 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [squash, h1, unsquash]
  field_simp

/-- The squashing is continuous. -/
theorem continuous_squash : Continuous squash :=
  continuous_id.div (by fun_prop) fun u => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The squashing is smooth. -/
theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun u => (by positivity : (0 : ℝ) <
    1 + u ^ 2).ne') fun u => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The unsquashing is smooth on `(-1, 1)`. -/
theorem contDiffOn_unsquash : ContDiffOn ℝ ∞ unsquash {w | w ^ 2 < 1} :=
  contDiff_id.contDiffOn.div
    ((contDiff_const.sub (contDiff_id.pow 2)).contDiffOn.sqrt fun w (hw : w ^ 2 < 1) => by
      simp only [id_eq]; linarith) fun w (hw : w ^ 2 < 1) => by
      exact (Real.sqrt_pos.2 (show (0 : ℝ) < 1 - id w ^ 2 by simp only [id_eq]; linarith)).ne'

/-- The derivative of the unsquashing vanishes nowhere on `(-1, 1)`. -/
theorem deriv_unsquash_ne_zero {w : ℝ} (hw : w ^ 2 < 1) : deriv unsquash w ≠ 0 := by
  intro h0
  have hU : {w : ℝ | w ^ 2 < 1} ∈ 𝓝 w :=
    (isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hw
  have hd : HasDerivAt unsquash 0 w := h0 ▸
    ((contDiffOn_unsquash.contDiffAt hU).differentiableAt (by simp)).hasDerivAt
  have h1 := ((contDiff_squash.differentiable (by simp) _).hasDerivAt.comp w hd).unique
    ((hasDerivAt_id w).congr_of_eventuallyEq
      (Filter.eventually_of_mem hU fun v hv => squash_unsquash hv))
  simp at h1

/-- Near a point of `(-1, 1)` the unsquashing extends to a smooth function on the line. -/
theorem exists_contDiff_eventuallyEq_unsquash {w : ℝ} (hw : w ^ 2 < 1) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 w] unsquash := by
  set ε := (1 - w ^ 2) / 2 with hε
  have hεpos : 0 < ε := by linarith
  let S : ℝ → ℝ := fun v => Real.smoothTransition ((2 * (1 - v ^ 2) - ε) / ε)
  let ρ : ℝ → ℝ := fun v => (1 - v ^ 2) * S v + ε * (1 - S v)
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))).sub contDiff_const).div_const _)
  have hρ : ∀ v, 0 < ρ v := fun v => by
    have h0 := Real.smoothTransition.nonneg ((2 * (1 - v ^ 2) - ε) / ε)
    have h1 := Real.smoothTransition.le_one ((2 * (1 - v ^ 2) - ε) / ε)
    by_cases h : 2 * (1 - v ^ 2) ≤ ε
    · have : S v = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hεpos.le)
      simp [ρ, this, hεpos]
    · change 0 < (1 - v ^ 2) * S v + ε * (1 - S v)
      nlinarith [show S v ≤ 1 from h1, show (0 : ℝ) ≤ S v from h0]
  refine ⟨fun v => v / √(ρ v), contDiff_id.div ((((contDiff_const.sub (contDiff_id.pow 2)).mul
    hS).add (contDiff_const.mul (contDiff_const.sub hS))).sqrt fun v => (hρ v).ne')
      fun v => (Real.sqrt_pos.2 (hρ v)).ne', ?_⟩
  filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds
    (show w ^ 2 < 1 - ε by linarith)] with v hv
  have : S v = 1 := Real.smoothTransition.one_of_one_le (by
    rw [one_le_div hεpos]
    linarith [show v ^ 2 < 1 - ε from hv])
  simp [ρ, this, unsquash]

variable {m k l : ℕ}

/-- A point of `ℝ^(m+k) × |Δ^l|_e` with the first `m` coordinates squashed, as a point of
`ℝ^m × ℝ^k × |Δ^l|_e`. -/
noncomputable def squashTotal (x : Total 0 (m + k) l) : Total m k l :=
  (fun i => squash (x.2.1 (Fin.castAdd k i)), fun j => x.2.1 (Fin.natAdd m j), x.2.2)

/-- A point of `ℝ^m × ℝ^k × |Δ^l|_e` with the first `m` coordinates unsquashed. -/
noncomputable def unsquashTotal (y : Total m k l) : Total 0 (m + k) l :=
  (0, Fin.addCases (fun i => unsquash (y.1 i)) y.2.1, y.2.2)

/-- Unsquashing undoes squashing on total spaces. -/
theorem unsquashTotal_squashTotal (x : Total 0 (m + k) l) : unsquashTotal (squashTotal x) = x := by
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_) rfl)
  induction i using Fin.addCases <;> simp [unsquashTotal, squashTotal, unsquash_squash]

/-- Squashing of total spaces is continuous. -/
theorem continuous_squashTotal : Continuous (squashTotal (m := m) (k := k) (l := l)) :=
  (continuous_pi fun _ => continuous_squash.comp ((continuous_apply _).comp
    (continuous_fst.comp continuous_snd))).prodMk ((continuous_pi fun j =>
      (continuous_apply (Fin.natAdd m j)).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))

/-- The derivative of unsquashing at a point, on the box and ambient coordinates. -/
noncomputable def unsquashVec (y : Fin m → ℝ) :
    ((Fin m → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin (m + k) → ℝ)) :=
  (0 : _ →ₗ[ℝ] _).prod (LinearMap.pi (Fin.addCases
    (fun i => deriv unsquash (y i) • (LinearMap.proj i).comp (LinearMap.fst ℝ _ _))
    fun j => (LinearMap.proj j).comp (LinearMap.snd ℝ _ _)))

/-- The first coordinates of the derivative of unsquashing. -/
@[simp]
theorem unsquashVec_castAdd (y : Fin m → ℝ) (u : (Fin m → ℝ) × (Fin k → ℝ)) (i : Fin m) :
    (unsquashVec y u).2 (Fin.castAdd k i) = deriv unsquash (y i) * u.1 i := by
  simp [unsquashVec]

/-- The last coordinates of the derivative of unsquashing. -/
@[simp]
theorem unsquashVec_natAdd (y : Fin m → ℝ) (u : (Fin m → ℝ) × (Fin k → ℝ)) (j : Fin k) :
    (unsquashVec y u).2 (Fin.natAdd m j) = u.2 j := by
  simp [unsquashVec]

variable {K : Fin (m + k) → ℕ} (σ : TangSimplex 0 m k K l) (c : ∀ i, Fin (K (Fin.castAdd k i)))

/-- The part of a family of tangles in the gaps `c` of the first `m` directions. -/
def TangSimplex.piece : Set (Total 0 (m + k) l) :=
  {x | x ∈ σ.M ∧ ∀ i, (σ.I (Fin.castAdd k i)).InGap (c i) x.2.2 (x.2.1 (Fin.castAdd k i))}

/-- The closed slab of the gaps `c`. -/
def TangSimplex.slab : Set ((Fin (m + k) → ℝ) × ExtSimplex l) :=
  {q | ∀ i, (σ.I (Fin.castAdd k i)).b (c i).castSucc q.2 ≤ q.1 (Fin.castAdd k i) ∧
    q.1 (Fin.castAdd k i) ≤ (σ.I (Fin.castAdd k i)).a (c i).succ q.2}

/-- Every point of a family of tangles lies in exactly one piece. -/
theorem TangSimplex.existsUnique_piece {x : Total 0 (m + k) l} (hx : x ∈ σ.M) :
    ∃! c, x ∈ σ.piece c := by
  have h : ∀ i : Fin m, ∃! c, (σ.I (Fin.castAdd k i)).InGap c x.2.2 (x.2.1 (Fin.castAdd k i)) :=
    fun i => IntSimplex.existsUnique_inGap _ (σ.subset_box x hx _).1 (σ.subset_box x hx _).2
      fun j => σ.not_mem_interval _ (by simp) j hx
  choose c hc hu using h
  exact ⟨c, ⟨hx, hc⟩, fun d hd => funext fun i => hu i _ (hd.2 i)⟩

/-- A piece is the part of the family over the closed slab. -/
theorem TangSimplex.piece_eq : σ.piece c = σ.M ∩ Prod.snd ⁻¹' σ.slab c := by
  ext x
  refine ⟨fun h => ⟨h.1, fun i => ⟨(h.2 i).1.le, (h.2 i).2.le⟩⟩, fun h => ⟨h.1, fun i => ?_⟩⟩
  refine ⟨(h.2 i).1.lt_of_ne fun e => ?_, (h.2 i).2.lt_of_ne fun e => ?_⟩
  · exact σ.not_mem_interval _ (by simp) (c i).castSucc h.1
      ⟨e ▸ (IntSimplex.lt _ _ _).le, e.ge⟩
  · exact σ.not_mem_interval _ (by simp) (c i).succ h.1
      ⟨e.ge, e.le.trans (IntSimplex.lt _ _ _).le⟩

/-- The part of the slab over a compact set of last coordinates and parameters is compact, and
lies in the box when that set lies in the box of the last directions. -/
theorem TangSimplex.isCompact_slab {Q : Set ((Fin k → ℝ) × ExtSimplex l)} (hQ : IsCompact Q) :
    IsCompact (σ.slab c ∩ (fun q => (fun j => q.1 (Fin.natAdd m j), q.2)) ⁻¹' Q) := by
  let φ : ((Fin k → ℝ) × ExtSimplex l) × (Fin m → ℝ) → (Fin (m + k) → ℝ) × ExtSimplex l :=
    fun p => (Fin.addCases (fun i => (σ.I (Fin.castAdd k i)).b (c i).castSucc p.1.2 + p.2 i *
      ((σ.I (Fin.castAdd k i)).a (c i).succ p.1.2 -
        (σ.I (Fin.castAdd k i)).b (c i).castSucc p.1.2)) p.1.1, p.1.2)
  have hφ : Continuous φ := by
    refine (continuous_pi fun i => ?_).prodMk (continuous_snd.comp continuous_fst)
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      have hs : Continuous fun p : ((Fin k → ℝ) × ExtSimplex l) × (Fin m → ℝ) => p.1.2 :=
        continuous_snd.comp continuous_fst
      exact (((σ.I _).continuous_b _).comp hs).add (((continuous_apply i).comp continuous_snd).mul
        ((((σ.I _).continuous_a _).comp hs).sub (((σ.I _).continuous_b _).comp hs)))
    | right j =>
      simp only [Fin.addCases_right]
      exact (continuous_apply j).comp (continuous_fst.comp continuous_fst)
  have hslab : IsClosed (σ.slab c) := by
    simp only [TangSimplex.slab, Set.ofPred_forall]
    refine isClosed_iInter fun i => (isClosed_le (((σ.I _).continuous_b _).comp continuous_snd)
      ((continuous_apply _).comp continuous_fst)).inter (isClosed_le
        ((continuous_apply _).comp continuous_fst) (((σ.I _).continuous_a _).comp continuous_snd))
  have htail : Continuous fun q : (Fin (m + k) → ℝ) × ExtSimplex l =>
      ((fun j => q.1 (Fin.natAdd m j), q.2) : (Fin k → ℝ) × ExtSimplex l) :=
    (continuous_pi fun j => (continuous_apply _).comp continuous_fst).prodMk continuous_snd
  refine ((hQ.prod (isCompact_univ_pi fun _ : Fin m => isCompact_Icc (a := (0 : ℝ))
    (b := 1))).image hφ).of_isClosed_subset (hslab.inter (hQ.isClosed.preimage htail)) ?_
  rintro q ⟨hq, hqQ⟩
  refine ⟨((fun j => q.1 (Fin.natAdd m j), q.2), fun i =>
    (q.1 (Fin.castAdd k i) - (σ.I (Fin.castAdd k i)).b (c i).castSucc q.2) /
      ((σ.I (Fin.castAdd k i)).a (c i).succ q.2 - (σ.I (Fin.castAdd k i)).b (c i).castSucc q.2)),
    ⟨hqQ, fun i _ => ?_⟩, Prod.ext (funext fun i => ?_) rfl⟩
  · obtain ⟨h1, h2⟩ := hq i
    exact ⟨div_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h1.trans h2)),
      div_le_one_of_le₀ (by linarith) (sub_nonneg.2 (h1.trans h2))⟩
  · induction i using Fin.addCases with
    | left i =>
      obtain ⟨h1, h2⟩ := hq i
      simp only [φ, Fin.addCases_left]
      rcases (h1.trans h2).eq_or_lt with he | he
      · rw [he, sub_self, mul_zero, add_zero]
        linarith
      · rw [div_mul_cancel₀ _ (sub_ne_zero.2 he.ne')]
        ring
    | right j => simp [φ]

/-- A piece, squashed, over a compact set of last coordinates and parameters in the box. -/
theorem TangSimplex.isCompact_squashPiece {Q : Set ((Fin k → ℝ) × ExtSimplex l)}
    (hQbox : Q ⊆ boxFamily fun j => σ.I (Fin.natAdd m j)) (hQ : IsCompact Q) :
    IsCompact (squashTotal '' σ.piece c ∩ Prod.snd ⁻¹' Q) := by
  have heq : squashTotal '' σ.piece c ∩ Prod.snd ⁻¹' Q = squashTotal '' (σ.M ∩ Prod.snd ⁻¹'
      (σ.slab c ∩ (fun q => (fun j => q.1 (Fin.natAdd m j), q.2)) ⁻¹' Q)) := by
    rw [← Set.image_inter_preimage, σ.piece_eq, Set.inter_assoc, Set.preimage_inter]
    rfl
  rw [heq]
  refine (σ.proper _ (fun q hq i => ?_) (σ.isCompact_slab c hQ)).image continuous_squashTotal
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨h1, h2⟩ := hq.1 i
    constructor
    · exact (((σ.I _).a_mono 0 _ (Fin.zero_le _) _).trans_lt ((σ.I _).lt _ _)).trans_le h1
    · exact h2.trans_lt (((σ.I _).lt _ _).trans_le ((σ.I _).b_mono _ _ (Fin.le_last _) _))
  | right j => exact hQbox hq.2 j

/-- The box of the last directions is open. -/
theorem TangSimplex.isOpen_tailBox :
    IsOpen (boxFamily fun j => σ.I (Fin.natAdd m j)) := by
  simp only [boxFamily, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt (((σ.I _).continuous_a 0).comp continuous_snd)
      ((continuous_apply j).comp continuous_fst)).inter
    (isOpen_lt ((continuous_apply j).comp continuous_fst)
      (((σ.I _).continuous_b _).comp continuous_snd))

/-- Near the image of a point of a piece, the squashed piece is the preimage of the family under a
smooth map of the ambient spaces whose derivative is the derivative of unsquashing. -/
theorem TangSimplex.exists_local_unsquash {x : Total 0 (m + k) l} (hx : x ∈ σ.piece c) :
    ∃ (Φ : Ambient m k l → Ambient 0 (m + k) l) (W : Set (Ambient m k l)),
      ContDiff ℝ ∞ Φ ∧ IsOpen W ∧ (squashTotal x).toAmbient ∈ W ∧
      Φ (squashTotal x).toAmbient = x.toAmbient ∧
      Φ ⁻¹' (Total.toAmbient '' σ.M) ∩ W = Total.toAmbient '' (squashTotal '' σ.piece c) ∩ W ∧
      ∀ e', fderiv ℝ Φ (squashTotal x).toAmbient e' =
        ((unsquashVec (squashTotal x).1 (e'.1, e'.2.1)).1,
          (unsquashVec (squashTotal x).1 (e'.1, e'.2.1)).2, e'.2.2) := by
  choose χ hχ heq using fun i => exists_contDiff_eventuallyEq_unsquash
    (w := (squashTotal x).1 i) (squash_sq_lt_one _)
  choose U hU hUopen hwU using fun i => eventually_nhds_iff.1 (heq i)
  choose A hA hAI using fun i => (σ.I (Fin.castAdd k i)).smooth_b (c i).castSucc
  choose B hB hBI using fun i => (σ.I (Fin.castAdd k i)).smooth_a (c i).succ
  have hxv : ∀ i, χ i ((squashTotal x).1 i) = x.2.1 (Fin.castAdd k i) := fun i => by
    rw [hU i _ (hwU i)]
    exact unsquash_squash _
  refine ⟨fun e => (0, Fin.addCases (fun i => χ i (e.1 i)) e.2.1, e.2.2),
    ⋂ i, {e | e.1 i ∈ U i} ∩ {e | e.1 i ^ 2 < 1} ∩ {e | A i e.2.2 < χ i (e.1 i)} ∩
      {e | χ i (e.1 i) < B i e.2.2},
    ?_, ?_, ?_, ?_, ?_, fun e' => ?_⟩
  · refine contDiff_const.prodMk ((contDiff_pi.2 fun i => ?_).prodMk
      (contDiff_snd.comp contDiff_snd))
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact (hχ i).comp ((contDiff_apply ℝ ℝ i).comp contDiff_fst)
    | right j =>
      simp only [Fin.addCases_right]
      exact (contDiff_apply ℝ ℝ j).comp (contDiff_fst.comp contDiff_snd)
  · refine isOpen_iInter_of_finite fun i => ((((hUopen i).preimage ?_).inter
      (isOpen_lt ?_ continuous_const)).inter (isOpen_lt ((hA i).continuous.comp ?_)
        ((hχ i).continuous.comp ?_))).inter (isOpen_lt ((hχ i).continuous.comp ?_)
          ((hB i).continuous.comp ?_))
    all_goals fun_prop
  · refine Set.mem_iInter.2 fun i => ⟨⟨⟨hwU i, squash_sq_lt_one _⟩, ?_⟩, ?_⟩
    · change A i x.2.2.1 < χ i ((squashTotal x).1 i)
      rw [hxv, hAI]
      exact (hx.2 i).1
    · change χ i ((squashTotal x).1 i) < B i x.2.2.1
      rw [hxv, hBI]
      exact (hx.2 i).2
  · refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_) rfl)
    induction i using Fin.addCases with
    | left i => simpa using! hxv i
    | right j => simp [squashTotal, Total.toAmbient]
  · ext e
    constructor
    · rintro ⟨⟨x', hx', he⟩, heW⟩
      have hs : (squashTotal x').toAmbient = e := by
        have h2 : x'.2.1 = Fin.addCases (fun i => χ i (e.1 i)) e.2.1 :=
          congrArg (fun z => z.2.1) he
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) ?_)
        · obtain ⟨⟨⟨hi, h1⟩, -⟩, -⟩ := Set.mem_iInter.1 heW i
          change squash (x'.2.1 (Fin.castAdd k i)) = _
          rw [congrFun h2 _, Fin.addCases_left, hU i _ hi, squash_unsquash h1]
        · change x'.2.1 (Fin.natAdd m j) = _
          rw [congrFun h2 _, Fin.addCases_right]
        · exact congrArg (fun z => z.2.2) he
      refine ⟨⟨squashTotal x', ⟨x', ⟨hx', fun i => ?_⟩, rfl⟩, hs⟩, heW⟩
      obtain ⟨⟨-, hA'⟩, hB'⟩ := Set.mem_iInter.1 heW i
      have h2 : x'.2.1 (Fin.castAdd k i) = χ i (e.1 i) :=
        (congrFun (congrArg (fun z => z.2.1) he) (Fin.castAdd k i)).trans (by simp)
      have h3 : x'.2.2.1 = e.2.2 := congrArg (fun z => z.2.2) he
      refine ⟨?_, ?_⟩
      · rw [h2, ← hAI i, h3]
        exact hA'
      · rw [h2, ← hBI i, h3]
        exact hB'
    · rintro ⟨⟨_, ⟨x', hx', rfl⟩, rfl⟩, heW⟩
      refine ⟨⟨x', hx'.1, ?_⟩, heW⟩
      refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_) rfl)
      induction i using Fin.addCases with
      | left i =>
        obtain ⟨⟨⟨hi, -⟩, -⟩, -⟩ := Set.mem_iInter.1 heW i
        change x'.2.1 _ = Fin.addCases (fun i => χ i ((squashTotal x').1 i)) _ _
        rw [Fin.addCases_left]
        exact ((hU i _ hi).trans (unsquash_squash _)).symm
      | right j =>
        change x'.2.1 _ = Fin.addCases (fun i => χ i ((squashTotal x').1 i)) _ _
        rw [Fin.addCases_right]
        rfl
  · let D : Ambient m k l →L[ℝ] Ambient 0 (m + k) l :=
      (0 : _ →L[ℝ] _).prod ((ContinuousLinearMap.pi (Fin.addCases
        (fun i => deriv (χ i) ((squashTotal x).1 i) •
          (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
        fun j => (ContinuousLinearMap.proj j).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    have hD : HasFDerivAt (fun e : Ambient m k l => ((0 : Fin 0 → ℝ),
        (Fin.addCases (fun i => χ i (e.1 i)) e.2.1 : Fin (m + k) → ℝ), e.2.2)) D
        (squashTotal x).toAmbient := by
      refine (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_pi.2 fun i => ?_).prodMk
        (hasFDerivAt_snd.comp _ hasFDerivAt_snd))
      induction i using Fin.addCases with
      | left i =>
        simp only [Fin.addCases_left]
        exact ((hχ i).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
          (squashTotal x).toAmbient
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin k → ℝ) × (Fin (l + 1) → ℝ)))).hasFDerivAt
      | right j =>
        simp only [Fin.addCases_right]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).comp
          ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin (l + 1) → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) _))).hasFDerivAt
    rw [hD.fderiv]
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_) rfl)
    induction i using Fin.addCases with
    | left i => simp [D, (heq i).deriv_eq]
    | right j => simp [D]

/-- The derivative of a local unsquashing is bijective. -/
theorem exists_unsquashVec_eq {y : Fin m → ℝ} (hy : ∀ i, y i ^ 2 < 1)
    (v : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)) :
    ∃ u : (Fin m → ℝ) × (Fin k → ℝ), unsquashVec y u = v ∧ u.2 = fun j => v.2 (Fin.natAdd m j) := by
  refine ⟨(fun i => v.2 (Fin.castAdd k i) / deriv unsquash (y i), fun j => v.2 (Fin.natAdd m j)),
    Prod.ext (Subsingleton.elim _ _) (funext fun i => ?_), rfl⟩
  induction i using Fin.addCases with
  | left i => simp [mul_div_cancel₀ _ (deriv_unsquash_ne_zero (hy i))]
  | right j => simp

/-- A piece of a family of tangles, with the first `m` coordinates squashed, as a simplex of the
space of `k`-dimensional bordisms embedded in `ℝ^m × ℝ^k`. -/
noncomputable def TangSimplex.squashPiece :
    PBordSimplex m k k (fun j => K (Fin.natAdd m j)) l where
  I j := σ.I (Fin.natAdd m j)
  M := squashTotal '' σ.piece c
  subset_box := by
    rintro _ ⟨x, hx, rfl⟩ j
    exact σ.subset_box x hx.1 _
  isBounded := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset ?_
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => abs_le_of_sq_le_sq (show squash (x.2.1 _) ^ 2 ≤ 1 ^ 2 by
      rw [one_pow]; exact (squash_sq_lt_one _).le) zero_le_one
  isClosed x hx hbox := by
    have : LocallyCompactSpace (ExtSimplex l) :=
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
        continuous_const).isClosedEmbedding_subtypeVal.locallyCompactSpace
    exact mem_of_mem_closure_of_isCompact_inter_preimage σ.isOpen_tailBox
      (fun Q hQ hQc => σ.isCompact_squashPiece c hQ hQc) hx hbox
  proper _ hQ hQc := σ.isCompact_squashPiece c hQ hQc
  submersion := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, W, hΦ, hW, hxW, hΦx, heq, hd⟩ := σ.exists_local_unsquash c hx
    refine IsSubmersiveOnAt.congr_inter ?_ hW hxW heq
    refine (hΦx.symm ▸ σ.submersion x hx.1).preimage_contDiff hΦ
      (by rw [finrank_ambient, finrank_ambient]; omega) (fun L _ y => ?_) (fun L hL w hw => ?_)
      fun e he => by rw [hd] at he; exact he
    · obtain ⟨u, hu, -⟩ := exists_unsquashVec_eq (fun i => squash_sq_lt_one _) (y.1, y.2.1)
        (y := (squashTotal x).1)
      exact ⟨(u.1, u.2, y.2.2), 0, L.zero_mem, by rw [hd, hu, add_zero]⟩
    · obtain ⟨e, heL, he⟩ := hL w hw
      obtain ⟨u, hu, -⟩ := exists_unsquashVec_eq (fun i => squash_sq_lt_one _) (e.1, e.2.1)
        (y := (squashTotal x).1)
      exact ⟨(u.1, u.2, e.2.2), by rwa [hd, hu], he⟩
  cut_submersive i j := by
    rintro _ ⟨x, hx, rfl⟩ h1 h2
    obtain ⟨Φ, W, hΦ, hW, hxW, hΦx, heq, hd⟩ := σ.exists_local_unsquash c hx
    refine IsSubmersiveOnAt.congr_inter ?_ hW hxW heq
    refine (hΦx.symm ▸ σ.cut_submersive (Fin.natAdd m i) j x hx.1 h1 h2).preimage_contDiff hΦ
      (by rw [finrank_ambient, finrank_ambient]; omega) (fun L _ y => ?_) (fun L hL w hw => ?_)
      fun e he => by rw [hd] at he; exact ⟨trivial, he.2⟩
    · obtain ⟨u, hu, -⟩ := exists_unsquashVec_eq (fun i => squash_sq_lt_one _) (y.1, y.2.1)
        (y := (squashTotal x).1)
      exact ⟨(u.1, u.2, y.2.2), 0, L.zero_mem, by rw [hd, hu, add_zero]⟩
    · obtain ⟨e, heL, he⟩ := hL
        (fun a => w.1 ⟨⟨a.1 - m, by have := Fin.le_def.1 a.2; simp at this; omega⟩, by
          have := Fin.le_def.1 a.2
          simp at this
          exact Fin.le_def.2 (by simp; omega)⟩, w.2) ⟨trivial, hw.2⟩
      obtain ⟨u, hu, hu2⟩ := exists_unsquashVec_eq (fun i => squash_sq_lt_one _) (e.1, e.2.1)
        (y := (squashTotal x).1)
      refine ⟨(u.1, u.2, e.2.2), by rwa [hd, hu], Prod.ext (funext fun b => ?_)
        (show e.2.2 = w.2 from congrArg Prod.snd he)⟩
      have hb := congrFun (congrArg Prod.fst he) ⟨Fin.natAdd m b.1, by
        exact Fin.le_def.2 (by simpa using Fin.le_def.1 b.2)⟩
      change u.2 b.1 = _
      rw [hu2]
      refine hb.trans (congrArg w.1 (Subtype.ext (Fin.ext ?_)))
      simp

/-- A vector is vertical at a point of a squashed piece exactly when the derivative of unsquashing
sends it to a vertical vector of the family. -/
theorem TangSimplex.mem_verticalSpace_squashPiece {x : Total 0 (m + k) l} (hx : x ∈ σ.piece c)
    (u : (Fin m → ℝ) × (Fin k → ℝ)) :
    u ∈ verticalSpace (σ.squashPiece c).M (squashTotal x) ↔
      unsquashVec (squashTotal x).1 u ∈ verticalSpace σ.M x := by
  obtain ⟨Φ, W, hΦ, hW, hxW, hΦx, heq, hd⟩ := σ.exists_local_unsquash c hx
  obtain ⟨-, c', F, -, hF, -⟩ := σ.submersion x hx.1
  have htan : tangentSpace (Φ ⁻¹' (Total.toAmbient '' σ.M)) (squashTotal x).toAmbient =
      (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient).comap
        (fderiv ℝ Φ (squashTotal x).toAmbient : _ →ₗ[ℝ] _) := by
    rw [← hΦx] at hF ⊢
    refine tangentSpace_preimage_of_transverse hΦ (hΦx ▸ ⟨x, hx.1, rfl⟩) hF ?_
    refine eq_top_iff.2 fun y _ => Submodule.mem_sup_left ?_
    obtain ⟨v, hv, -⟩ := exists_unsquashVec_eq (fun i => squash_sq_lt_one _) (y.1, y.2.1)
      (y := (squashTotal x).1)
    exact ⟨(v.1, v.2, y.2.2), show fderiv ℝ Φ _ _ = y by rw [hd, hv]⟩
  rw [verticalSpace, verticalSpace, Submodule.mem_comap, Submodule.mem_comap]
  change _ ∈ tangentSpace (Total.toAmbient '' (squashTotal '' σ.piece c)) _ ↔ _
  rw [← tangentSpace_inter_of_isOpen hW hxW, ← heq, tangentSpace_inter_of_isOpen hW hxW, htan,
    Submodule.mem_comap]
  change fderiv ℝ Φ _ _ ∈ _ ↔ _
  rw [hd]
  rfl

end HigherTangle
