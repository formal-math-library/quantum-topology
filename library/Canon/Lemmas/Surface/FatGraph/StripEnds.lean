/-
The ends of the thickening of a fat graph and the maps which homeomorphisms induce on them.
-/
import Canon.Lemmas.Surface.FatGraph.BoundaryCycle
import Canon.Lemmas.Surface.FatGraph.Space
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The ends of a thickened graph

Above the graph the strips of one boundary cycle form a half-cylinder.  A homeomorphism of
thickenings maps the high part of every half-cylinder into one half-cylinder, winding once around
it, in one of the two directions.

* `Surface.FatGraph.height`: the height of a point of the thickening.
* `Surface.FatGraph.stripPoint`: the line of strips over a boundary cycle.
* `Surface.FatGraph.endSet`, `Surface.FatGraph.endCoord`: a half-cylinder and its angle.
* `Surface.FatGraph.exists_endMap`: what a homeomorphism does to the ends.
-/

noncomputable section

open unitInterval NNReal Topology

namespace Surface

namespace FatGraph

variable {G H : FatGraph} {d e : G.Dart}

theorem symm_projIcc (x : ℝ) :
    σ (Set.projIcc 0 1 zero_le_one x) = Set.projIcc 0 1 zero_le_one (1 - x) := by
  apply Subtype.ext
  simp only [coe_symm_eq, Set.coe_projIcc]
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The height of a point of the thickening over the graph. -/
def height (G : FatGraph) : C(G.Thickening, ℝ≥0) where
  toFun := Quot.lift (fun p => p.2.2) <| by rintro _ _ (⟨d, t⟩ | ⟨d, y⟩) <;> rfl
  continuous_toFun := continuous_quot_lift _ (by fun_prop)

@[simp] theorem height_mk (d : G.Dart) (t : I) (y : ℝ≥0) :
    G.height (Thickening.mk d t y) = y := rfl

theorem isCompact_height_le (G : FatGraph) (r : ℝ≥0) : IsCompact {z | G.height z ≤ r} := by
  have h : IsCompact ((Quot.mk G.StripGlue) '' (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 r)) :=
    (isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)).image continuous_quot_mk
  have e : {z | G.height z ≤ r} =
      Quot.mk G.StripGlue '' (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 r) := by
    refine Set.ext fun z => ?_
    induction z using Quot.ind with
    | mk p => ?_
    refine ⟨fun hz => ⟨p, ⟨trivial, trivial, zero_le, hz⟩, rfl⟩, ?_⟩
    rintro ⟨q, hq, he⟩
    change G.height (Quot.mk _ p) ≤ r
    rw [← he]
    exact hq.2.2.2
  rw [e]
  exact h

/-- The strips of a boundary cycle, side by side over the line. -/
def stripPoint (G : FatGraph) (d : G.Dart) (x : ℝ) (y : ℝ≥0) : G.Thickening :=
  Thickening.mk (G.cycleDart d ⌊x⌋) (Set.projIcc 0 1 zero_le_one (Int.fract x)) y

@[simp] theorem height_stripPoint (d : G.Dart) (x : ℝ) (y : ℝ≥0) :
    G.height (G.stripPoint d x y) = y := rfl

/-- The line of strips read in one strip. -/
theorem stripPoint_int_add (d : G.Dart) (k : ℤ) (t : I) (y : ℝ≥0) :
    G.stripPoint d (k + t) y = Thickening.mk (G.cycleDart d k) t y := by
  rcases t.2.2.lt_or_eq with h | h
  · have hf : ⌊(k : ℝ) + t⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [t.2.1], by linarith⟩
    rw [stripPoint, hf, Int.fract, hf, add_sub_cancel_left, Set.projIcc_val]
  · obtain rfl : t = 1 := Subtype.ext h
    have hf : ⌊(k : ℝ) + ((1 : I) : ℝ)⌋ = k + 1 := by
      rw [Set.Icc.coe_one]
      exact_mod_cast Int.floor_intCast (R := ℝ) (k + 1)
    rw [stripPoint, hf, Int.fract, hf, ← next_cycleDart, Set.Icc.coe_one]
    simp only [Int.cast_add, Int.cast_one, sub_self, Set.projIcc_left]
    exact (Quot.sound (StripGlue.side _ _)).symm

theorem stripPoint_add_period (d : G.Dart) (x : ℝ) (m : ℤ) (y : ℝ≥0) :
    G.stripPoint d (x + m * G.cyclePeriod d) y = G.stripPoint d x y := by
  have h : x + (m : ℝ) * (G.cyclePeriod d : ℕ) = x + ((m * G.cyclePeriod d : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [stripPoint, stripPoint, h, Int.floor_add_intCast, Int.fract_add_intCast]
  rw [cycleDart_eq_iff.2 (by simp : (G.cyclePeriod d : ℤ) ∣ ⌊x⌋ + m * G.cyclePeriod d - ⌊x⌋)]

theorem locallyFinite_unit_slabs :
    LocallyFinite fun k : ℤ => Set.Icc (k : ℝ) (k + 1) := fun x => by
  refine ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (Set.finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset fun k hk => ?_⟩
  obtain ⟨z, hz, hz'⟩ := hk
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  constructor
  · rw [← Int.cast_le (R := ℝ)]
    push_cast
    linarith [hz.2, hz'.1]
  · rw [← Int.cast_le (R := ℝ)]
    push_cast
    linarith [hz.1, hz'.2]

theorem continuous_stripPoint (d : G.Dart) :
    Continuous fun p : ℝ × ℝ≥0 => G.stripPoint d p.1 p.2 := by
  refine (locallyFinite_unit_slabs.preimage_continuous continuous_fst).continuous ?_
    (fun k => isClosed_Icc.preimage continuous_fst) fun k => ?_
  · refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ⟨⌊p.1⌋, ?_⟩
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · have hc : Continuous fun p : ℝ × ℝ≥0 =>
        Thickening.mk (G.cycleDart d k) (Set.projIcc 0 1 zero_le_one (p.1 - k)) p.2 :=
      continuous_quot_mk.comp (continuous_const.prodMk
        ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd))
    refine hc.continuousOn.congr fun p hp => ?_
    obtain ⟨t, ht⟩ : ∃ t : I, p.1 = k + (t : ℝ) :=
      ⟨⟨p.1 - k, by linarith [hp.1], by linarith [hp.2]⟩, by simp⟩
    simp [ht, stripPoint_int_add]

/-! ### The half-cylinders -/

/-- The points over the boundary cycle of a dart, away from the graph. -/
def endSet (G : FatGraph) (d : G.Dart) : Set G.Thickening :=
  {z | Quot.lift (fun p => p.2.2 ≠ 0 ∧ G.OnCycle d p.1)
    (by rintro _ _ (⟨d', t⟩ | ⟨d', y⟩) <;> simp [onCycle_next_iff]) z}

theorem isOpen_endSet (d : G.Dart) : IsOpen (G.endSet d) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  exact ((isOpen_compl_singleton (x := (0 : ℝ≥0))).preimage
    (by fun_prop : Continuous fun p : G.Dart × I × ℝ≥0 => p.2.2)).inter
    ((isOpen_discrete {e | G.OnCycle d e}).preimage continuous_fst)

theorem exists_mem_endSet {z : G.Thickening} (h : G.height z ≠ 0) : ∃ d, z ∈ G.endSet d := by
  induction z using Quot.ind with
  | mk p => exact ⟨p.1, h, onCycle_refl _⟩

theorem onCycle_of_mem_endSet {z : G.Thickening} (h : z ∈ G.endSet d) (h' : z ∈ G.endSet e) :
    G.OnCycle d e := by
  induction z using Quot.ind with
  | mk p => exact h.2.trans h'.2.symm

theorem mem_endSet_of_onCycle {z : G.Thickening} (h : G.OnCycle d e) (hz : z ∈ G.endSet e) :
    z ∈ G.endSet d := by
  induction z using Quot.ind with
  | mk p => exact ⟨hz.1, h.trans hz.2⟩

theorem stripPoint_mem_endSet {x : ℝ} {y : ℝ≥0} (h : y ≠ 0) : G.stripPoint d x y ∈ G.endSet d :=
  ⟨h, ⟨_, rfl⟩⟩

open Classical in
/-- The place of a dart on a boundary cycle. -/
def cycleIndex (G : FatGraph) (d e : G.Dart) : ℤ :=
  if h : G.OnCycle d e then h.choose else 0

theorem cycleDart_cycleIndex (h : G.OnCycle d e) : G.cycleDart d (G.cycleIndex d e) = e := by
  rw [cycleIndex, dif_pos h]
  exact h.choose_spec

theorem coe_eq_coe_iff_exists {n x y : ℝ} :
    (x : AddCircle n) = y ↔ ∃ m : ℤ, x + m * n = y := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, eq_sub_iff_add_eq']

theorem coe_cast_eq_of_dvd {n : ℕ} {j k : ℤ} (h : (n : ℤ) ∣ k - j) (t : ℝ) :
    ((j + t : ℝ) : AddCircle (n : ℝ)) = ((k + t : ℝ) : AddCircle (n : ℝ)) := by
  obtain ⟨m, hm⟩ := h
  refine coe_eq_coe_iff_exists.2 ⟨m, ?_⟩
  rw [show k = j + n * m by omega]
  push_cast
  ring

open Classical in
/-- The angle of a point of a half-cylinder; elsewhere it is zero. -/
def endCoord (G : FatGraph) (d : G.Dart) :
    G.Thickening → AddCircle (G.cyclePeriod d : ℝ) :=
  Quot.lift (fun p => if p.2.2 = 0 ∨ ¬ G.OnCycle d p.1 then 0
    else ((G.cycleIndex d p.1 + (p.2.1 : ℝ) : ℝ) : AddCircle (G.cyclePeriod d : ℝ))) <| by
      rintro _ _ (⟨d', t⟩ | ⟨d', y⟩)
      · simp
      · by_cases h : y = 0 ∨ ¬ G.OnCycle d d'
        · rw [if_pos h, if_pos (by simpa [onCycle_next_iff] using h)]
        · have hd : G.OnCycle d d' := by tauto
          rw [if_neg h, if_neg (by simpa [onCycle_next_iff] using h), Set.Icc.coe_one,
            Set.Icc.coe_zero, add_zero]
          have hdvd : (G.cyclePeriod d : ℤ) ∣
              G.cycleIndex d (G.next d') - (G.cycleIndex d d' + 1) := by
            rw [← cycleDart_eq_iff, cycleDart_cycleIndex hd.next, ← next_cycleDart,
              cycleDart_cycleIndex hd]
          simpa using coe_cast_eq_of_dvd hdvd 0

theorem endCoord_stripPoint (d : G.Dart) (x : ℝ) {y : ℝ≥0} (hy : y ≠ 0) :
    G.endCoord d (G.stripPoint d x y) = (x : AddCircle (G.cyclePeriod d : ℝ)) := by
  have h : G.OnCycle d (G.cycleDart d ⌊x⌋) := ⟨_, rfl⟩
  refine (if_neg (show ¬ (y = 0 ∨ ¬ G.OnCycle d (G.cycleDart d ⌊x⌋)) by tauto)).trans ?_
  rw [Set.projIcc_of_mem zero_le_one ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩]
  conv_rhs => rw [← Int.floor_add_fract x]
  refine coe_cast_eq_of_dvd ?_ _
  rw [← cycleDart_eq_iff, cycleDart_cycleIndex h]

/-- A point of a half-cylinder is on the line of strips, over each value of its angle. -/
theorem eq_stripPoint {z : G.Thickening} (hz : z ∈ G.endSet d) {x : ℝ}
    (hx : (x : AddCircle (G.cyclePeriod d : ℝ)) = G.endCoord d z) :
    z = G.stripPoint d x (G.height z) := by
  induction z using Quot.ind with
  | mk p => ?_
  obtain ⟨f, t, y⟩ := p
  obtain ⟨j, hj⟩ := hz.2
  dsimp only at hj
  have hz' : (Quot.mk _ (f, t, y) : G.Thickening) = G.stripPoint d (j + t) y := by
    rw [stripPoint_int_add, hj]
    rfl
  rw [hz', endCoord_stripPoint _ _ hz.1, coe_eq_coe_iff_exists] at hx
  obtain ⟨m, hm⟩ := hx
  rw [hz', height_stripPoint, ← hm, stripPoint_add_period]

theorem continuousOn_endCoord (d : G.Dart) : ContinuousOn (G.endCoord d) (G.endSet d) := by
  rw [continuousOn_open_iff (isOpen_endSet d)]
  intro W hW
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  have hc : Continuous fun p : G.Dart × I × ℝ≥0 =>
      ((G.cycleIndex d p.1 + (p.2.1 : ℝ) : ℝ) : AddCircle (G.cyclePeriod d : ℝ)) :=
    (AddCircle.continuous_mk' _).comp
      (((continuous_of_discreteTopology (f := fun f : G.Dart => (G.cycleIndex d f : ℝ))).comp
        continuous_fst).add (by fun_prop))
  convert ((isOpen_endSet d).preimage continuous_quot_mk).inter (hW.preimage hc) using 1
  ext p
  refine and_congr_right fun hp => ?_
  change G.endCoord d (Quot.mk _ p) ∈ W ↔ _
  rw [show G.endCoord d (Quot.mk _ p) = _ from if_neg (fun h => h.elim hp.1 fun h => h hp.2)]
  rfl

/-! ### Homeomorphisms -/

variable (Φ : G.Thickening ≃ₜ H.Thickening)

theorem exists_height_lt (r : ℝ≥0) : ∃ Y : ℝ≥0, ∀ z, Y < G.height z → r < H.height (Φ z) := by
  obtain ⟨Y, hY⟩ := ((Φ.isCompact_preimage.2 (H.isCompact_height_le r)).image
    G.height.continuous).bddAbove
  exact ⟨Y, fun z hz => lt_of_not_ge fun h => hz.not_ge (hY ⟨z, h, rfl⟩)⟩

/-- The high part of a half-cylinder goes into one half-cylinder. -/
theorem exists_endSet_image (d : G.Dart) :
    ∃ (d' : H.Dart) (Y : ℝ≥0), ∀ z ∈ G.endSet d, Y < G.height z → Φ z ∈ H.endSet d' := by
  obtain ⟨Y, hY⟩ := exists_height_lt Φ 0
  let f : ℝ × ℝ → H.Thickening := fun q =>
    Φ (G.stripPoint d q.1 (Y + (Real.exp q.2).toNNReal))
  have hf : Continuous f := Φ.continuous.comp ((continuous_stripPoint d).comp
    (continuous_fst.prodMk (continuous_const.add (continuous_real_toNNReal.comp (by fun_prop)))))
  have hpos : ∀ q, H.height (f q) ≠ 0 := fun q => (hY _ (by
    rw [height_stripPoint]
    exact lt_add_of_pos_right Y (Real.toNNReal_pos.2 (Real.exp_pos _)))).ne'
  obtain ⟨d', hd'⟩ := exists_mem_endSet (hpos 0)
  have huniv : f ⁻¹' H.endSet d' = Set.univ := by
    refine IsClopen.eq_univ ⟨?_, (isOpen_endSet d').preimage hf⟩ ⟨0, hd'⟩
    rw [← isOpen_compl_iff]
    have : (f ⁻¹' H.endSet d')ᶜ = ⋃ e ∈ {e | ¬ H.OnCycle d' e}, f ⁻¹' H.endSet e := by
      ext q
      obtain ⟨e, he⟩ := exists_mem_endSet (hpos q)
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨e, fun h' => h (mem_endSet_of_onCycle h' he), he⟩,
        fun ⟨e', h₁, h₂⟩ h => h₁ (onCycle_of_mem_endSet h h₂)⟩
    rw [this]
    exact isOpen_biUnion fun e _ => (isOpen_endSet e).preimage hf
  refine ⟨d', Y, fun z hz hlt => ?_⟩
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (G.endCoord d z)
  have hy : 0 < (G.height z : ℝ) - Y := sub_pos.2 (NNReal.coe_lt_coe.2 hlt)
  have := huniv.symm.subset (Set.mem_univ (x, Real.log ((G.height z : ℝ) - Y)))
  have he : Y + (Real.exp (Real.log ((G.height z : ℝ) - Y))).toNNReal = G.height z := by
    apply NNReal.coe_injective
    rw [Real.exp_log hy, NNReal.coe_add, Real.coe_toNNReal _ hy.le, add_sub_cancel]
  simp only [Set.mem_preimage, f, he, ← eq_stripPoint hz hx] at this
  exact this

/-- A lift of the map between two half-cylinders, with its winding number. -/
theorem exists_endLift {d : G.Dart} {d' : H.Dart} {Y : ℝ≥0}
    (h : ∀ z ∈ G.endSet d, Y < G.height z → Φ z ∈ H.endSet d') :
    ∃ (F : C(ℝ × ℝ, ℝ)) (k : ℤ),
      (∀ q, (F q : AddCircle (H.cyclePeriod d' : ℝ)) =
        H.endCoord d' (Φ (G.stripPoint d q.1 (Y + (Real.exp q.2).toNNReal)))) ∧
      ∀ q, F (q.1 + G.cyclePeriod d, q.2) = F q + k * H.cyclePeriod d' := by
  have hh : ∀ s : ℝ, Y < Y + (Real.exp s).toNNReal := fun s =>
    lt_add_of_pos_right Y (Real.toNNReal_pos.2 (Real.exp_pos s))
  have hmem : ∀ q : ℝ × ℝ, Φ (G.stripPoint d q.1 (Y + (Real.exp q.2).toNNReal)) ∈ H.endSet d' :=
    fun q => h _ (stripPoint_mem_endSet (zero_le.trans_lt (hh _)).ne') (by simpa using hh q.2)
  let φ : C(ℝ × ℝ, AddCircle (H.cyclePeriod d' : ℝ)) :=
    ⟨fun q => H.endCoord d' (Φ (G.stripPoint d q.1 (Y + (Real.exp q.2).toNNReal))),
      (continuousOn_endCoord d').comp_continuous (Φ.continuous.comp ((continuous_stripPoint d).comp
        (continuous_fst.prodMk (continuous_const.add
          (continuous_real_toNNReal.comp (by fun_prop)))))) hmem⟩
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (φ 0)
  have cov := AddCircle.isCoveringMap_coe (H.cyclePeriod d' : ℝ)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts φ 0 x₀ hx₀
  have hF' : ∀ q, (F q : AddCircle (H.cyclePeriod d' : ℝ)) = φ q := congrFun hF
  have hper : ∀ q : ℝ × ℝ, φ (q.1 + G.cyclePeriod d, q.2) = φ q := fun q => by
    have := stripPoint_add_period d q.1 1 (Y + (Real.exp q.2).toNNReal)
    rw [Int.cast_one, one_mul] at this
    exact congrArg (fun z => H.endCoord d' (Φ z)) this
  obtain ⟨k, hk⟩ := coe_eq_coe_iff_exists.1
    (show (F (0 : ℝ × ℝ) : AddCircle (H.cyclePeriod d' : ℝ)) =
      F ((0 : ℝ × ℝ).1 + G.cyclePeriod d, (0 : ℝ × ℝ).2) by rw [hF', hF', hper])
  refine ⟨F, k, hF', fun q => ?_⟩
  refine congrFun (cov.eq_of_comp_eq (F.continuous.comp (by fun_prop :
      Continuous fun q : ℝ × ℝ => (q.1 + (G.cyclePeriod d : ℝ), q.2)))
    (F.continuous.add continuous_const) (funext fun q => ?_) 0 ?_) q
  · refine ((hF' _).trans ((hper q).trans (hF' q).symm)).trans ?_
    exact coe_eq_coe_iff_exists.2 ⟨k, rfl⟩
  · simpa using hk.symm

/-- Opposite maps between two half-cylinders wind once around. -/
theorem winding_eq_one_or_neg_one {d d₁ : G.Dart} {d' : H.Dart} {Y Y' : ℝ≥0}
    {F G' : C(ℝ × ℝ, ℝ)} {k k' : ℤ}
    (h : ∀ z ∈ G.endSet d, Y < G.height z → Φ z ∈ H.endSet d')
    (h' : ∀ z ∈ H.endSet d', Y' < H.height z → Φ.symm z ∈ G.endSet d₁)
    (hF : ∀ q, (F q : AddCircle (H.cyclePeriod d' : ℝ)) =
      H.endCoord d' (Φ (G.stripPoint d q.1 (Y + (Real.exp q.2).toNNReal))))
    (hk : ∀ q, F (q.1 + G.cyclePeriod d, q.2) = F q + k * H.cyclePeriod d')
    (hG : ∀ q, (G' q : AddCircle (G.cyclePeriod d₁ : ℝ)) =
      G.endCoord d₁ (Φ.symm (H.stripPoint d' q.1 (Y' + (Real.exp q.2).toNNReal))))
    (hk' : ∀ q, G' (q.1 + H.cyclePeriod d', q.2) = G' q + k' * G.cyclePeriod d₁) :
    k = 1 ∨ k = -1 := by
  obtain ⟨Y₁, hY₁⟩ := exists_height_lt Φ Y'
  set h₀ : ℝ≥0 := Y + (Real.exp (Y₁ : ℝ)).toNNReal with hh₀
  have hY₀ : Y < h₀ := lt_add_of_pos_right Y (Real.toNNReal_pos.2 (Real.exp_pos _))
  have hY₁' : Y₁ < h₀ := by
    rw [← NNReal.coe_lt_coe, hh₀, NNReal.coe_add, Real.coe_toNNReal _ (Real.exp_pos _).le]
    linarith [Real.add_one_le_exp (Y₁ : ℝ), Y.coe_nonneg]
  let P : ℝ → G.Thickening := fun x => G.stripPoint d x h₀
  have hPd : ∀ x, P x ∈ G.endSet d := fun x => stripPoint_mem_endSet (zero_le.trans_lt hY₀).ne'
  have hP : ∀ x, Φ (P x) ∈ H.endSet d' := fun x => h _ (hPd x) (by simpa [P] using hY₀)
  have hgt : ∀ x, Y' < H.height (Φ (P x)) := fun x => hY₁ _ (by simpa [P] using hY₁')
  let l : ℝ → ℝ := fun x => Real.log ((H.height (Φ (P x)) : ℝ) - Y')
  have hPc : Continuous fun x => Φ (P x) := Φ.continuous.comp
    ((continuous_stripPoint d).comp (continuous_id.prodMk continuous_const))
  have hl : Continuous l :=
    ((continuous_subtype_val.comp (H.height.continuous.comp hPc)).sub continuous_const).log
      fun x => (sub_pos.2 (NNReal.coe_lt_coe.2 (hgt x))).ne'
  have hyl : ∀ x, Y' + (Real.exp (l x)).toNNReal = H.height (Φ (P x)) := fun x => by
    apply NNReal.coe_injective
    have hpos : (0 : ℝ) < (H.height (Φ (P x)) : ℝ) - Y' := sub_pos.2 (NNReal.coe_lt_coe.2 (hgt x))
    rw [NNReal.coe_add, Real.exp_log hpos, Real.coe_toNNReal _ hpos.le, add_sub_cancel]
  have hback : ∀ x, Φ.symm (H.stripPoint d' (F (x, (Y₁ : ℝ))) (Y' + (Real.exp (l x)).toNNReal)) =
      P x := fun x => by
    rw [hyl, ← eq_stripPoint (hP x) (hF (x, (Y₁ : ℝ))), Φ.symm_apply_apply]
  obtain ⟨j, hj⟩ : G.OnCycle d₁ d := by
    refine (onCycle_of_mem_endSet (hPd 0) ?_).symm
    have := h' _ (hP 0) (hgt 0)
    rwa [Φ.symm_apply_apply] at this
  have hn : G.cyclePeriod d = G.cyclePeriod d₁ := OnCycle.cyclePeriod_eq ⟨j, hj⟩
  have hcoord : ∀ x, G.endCoord d₁ (P x) = ((j + x : ℝ) : AddCircle (G.cyclePeriod d₁ : ℝ)) := by
    intro x
    rw [← endCoord_stripPoint d₁ _ (zero_le.trans_lt hY₀).ne']
    congr 1
    simp only [P, stripPoint, Int.floor_intCast_add, Int.fract_intCast_add,
      OnCycle.cycleDart_eq hj]
  let u : ℝ → ℝ := fun x => G' (F (x, (Y₁ : ℝ)), l x)
  have hu : ∀ x, (u x : AddCircle (G.cyclePeriod d₁ : ℝ)) =
      ((j + x : ℝ) : AddCircle (G.cyclePeriod d₁ : ℝ)) := fun x => by
    rw [hG, ← hcoord, hback]
  have huc : Continuous u := G'.continuous.comp
    ((F.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, (Y₁ : ℝ)))).prodMk hl)
  obtain ⟨m, hm⟩ := coe_eq_coe_iff_exists.1 (hu 0).symm
  have huniq : u = fun x => (j : ℝ) + x + m * (G.cyclePeriod d₁ : ℝ) := by
    refine (AddCircle.isCoveringMap_coe (G.cyclePeriod d₁ : ℝ)).eq_of_comp_eq huc (by fun_prop)
      (funext fun x => ?_) 0 (by simpa [add_comm] using hm.symm)
    exact (hu x).trans (coe_eq_coe_iff_exists.2 ⟨m, rfl⟩)
  have hiter : ∀ (i : ℤ) (q : ℝ × ℝ),
      G' (q.1 + i * H.cyclePeriod d', q.2) = G' q + i * (k' * G.cyclePeriod d₁) := by
    intro i q
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
        hk' (q.1 + _, q.2), ih]
      ring
    | pred i ih =>
      have := hk' (q.1 + ((-(i : ℤ) - 1 : ℤ) : ℝ) * H.cyclePeriod d', q.2)
      rw [show q.1 + ((-(i : ℤ) - 1 : ℤ) : ℝ) * H.cyclePeriod d' + H.cyclePeriod d' =
        q.1 + ((-(i : ℤ) : ℤ) : ℝ) * H.cyclePeriod d' by push_cast; ring, ih] at this
      push_cast at this ⊢
      linarith
  have hlper : l (0 + G.cyclePeriod d) = l 0 := by
    have := stripPoint_add_period d (0 : ℝ) 1 h₀
    rw [Int.cast_one, one_mul] at this
    simp only [l, P, this]
  have hu1 : u (0 + G.cyclePeriod d) = u 0 + k * (k' * G.cyclePeriod d₁) := by
    simp only [u, hlper]
    rw [hk (0, (Y₁ : ℝ))]
    exact hiter k (F (0, (Y₁ : ℝ)), l 0)
  rw [huniq, hn] at hu1
  have hpos : (0 : ℝ) < G.cyclePeriod d₁ := Nat.cast_pos.2 (cyclePeriod_pos d₁)
  have hkk : ((k * k' : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ hpos.ne' (by linarith)
  exact Int.eq_one_or_neg_one_of_mul_eq_one (Int.cast_injective hkk)

/-- A homeomorphism of thickenings permutes the boundary cycles, and maps every high circle to a
loop winding once, in one of the two directions, over the image cycle. -/
theorem exists_endMap : ∃ π : G.Dart → H.Dart,
    (∀ d e, G.OnCycle d e ↔ H.OnCycle (π d) (π e)) ∧ (∀ d', ∃ d, H.OnCycle (π d) d') ∧
    ∀ d, ∃ (Y : ℝ≥0) (k : ℤ), (k = 1 ∨ k = -1) ∧
      (∀ z ∈ G.endSet d, Y < G.height z → Φ z ∈ H.endSet (π d)) ∧
      ∀ y, Y < y → ∃ F : C(ℝ, ℝ),
        (∀ x, Φ (G.stripPoint d x y) =
          H.stripPoint (π d) (F x) (H.height (Φ (G.stripPoint d x y)))) ∧
        ∀ x, F (x + G.cyclePeriod d) = F x + k * H.cyclePeriod (π d) := by
  choose π Y hπ using exists_endSet_image Φ
  choose π' Y' hπ' using exists_endSet_image Φ.symm
  -- a high point of one end, whose image is high
  have hhigh : ∀ (d : G.Dart) (R : ℝ≥0), ∃ z ∈ G.endSet d, Y d < G.height z ∧
      R < H.height (Φ z) := fun d R => by
    obtain ⟨Y₁, hY₁⟩ := exists_height_lt Φ R
    refine ⟨G.stripPoint d 0 (max (Y d) Y₁ + 1), stripPoint_mem_endSet (by simp), ?_, hY₁ _ ?_⟩
    · exact (le_max_left _ _).trans_lt (lt_add_one _)
    · exact (le_max_right _ _).trans_lt (lt_add_one _)
  have hinv : ∀ d e, H.OnCycle (π d) e → G.OnCycle d (π' e) := fun d e hde => by
    obtain ⟨z, hz, hy, hR⟩ := hhigh d (Y' e)
    have := hπ' e _ (mem_endSet_of_onCycle hde.symm (hπ d z hz hy)) hR
    rw [Φ.symm_apply_apply] at this
    exact onCycle_of_mem_endSet hz this
  refine ⟨π, fun d e => ⟨fun hde => ?_, fun hde => ?_⟩, fun d' => ⟨π' d', ?_⟩, fun d => ?_⟩
  · obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, Y d < Y₁ ∧ Y e < Y₁ :=
      ⟨max (Y d) (Y e) + 1, (le_max_left _ _).trans_lt (lt_add_one _),
        (le_max_right _ _).trans_lt (lt_add_one _)⟩
    have hz : G.stripPoint e 0 Y₁ ∈ G.endSet e :=
      stripPoint_mem_endSet (zero_le.trans_lt hY₁.1).ne'
    exact onCycle_of_mem_endSet (hπ d _ (mem_endSet_of_onCycle hde hz) hY₁.1) (hπ e _ hz hY₁.2)
  · exact (hinv d (π d) (onCycle_refl _)).trans (hinv e (π d) hde.symm).symm
  · obtain ⟨Y₁, hY₁⟩ := exists_height_lt Φ.symm (Y (π' d'))
    have hz : H.stripPoint d' 0 (max (Y' d') Y₁ + 1) ∈ H.endSet d' :=
      stripPoint_mem_endSet (by simp)
    have h1 := hπ' d' _ hz ((le_max_left _ _).trans_lt (lt_add_one _))
    have h2 := hπ _ _ h1 (hY₁ _ ((le_max_right _ _).trans_lt (lt_add_one _)))
    rw [Φ.apply_symm_apply] at h2
    exact onCycle_of_mem_endSet h2 hz
  · obtain ⟨F, k, hF, hk⟩ := exists_endLift Φ (hπ d)
    obtain ⟨G', k', hG, hk'⟩ := exists_endLift Φ.symm (hπ' (π d))
    refine ⟨Y d, k, winding_eq_one_or_neg_one Φ (hπ d) (hπ' (π d)) hF hk hG hk', hπ d,
      fun y hy => ?_⟩
    set s : ℝ := Real.log ((y : ℝ) - Y d)
    have hs : Y d + (Real.exp s).toNNReal = y := by
      apply NNReal.coe_injective
      have hpos : (0 : ℝ) < (y : ℝ) - Y d := sub_pos.2 (NNReal.coe_lt_coe.2 hy)
      rw [NNReal.coe_add, Real.exp_log hpos, Real.coe_toNNReal _ hpos.le, add_sub_cancel]
    refine ⟨⟨fun x => F (x, s), by fun_prop⟩, fun x => eq_stripPoint
      (hπ d _ (stripPoint_mem_endSet (zero_le.trans_lt hy).ne') (by simpa using hy)) ?_,
      fun x => hk (x, s)⟩
    rw [← hs]
    exact hF (x, s)

end FatGraph

end Surface

end
