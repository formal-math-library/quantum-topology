/-
The free group of the plane without punctures on the axis.
-/
import Canon.Lemmas.Surface.PlanarMatching.PuncturedLine
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# The free group of the plane without punctures on the axis
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace PlanarMatching.AxisPunctures

variable {n : ℕ} {ε : ℝ}

/-- The plane without the first `n` points of the axis. -/
def complement (n : ℕ) : Set ℂ := {z | ∀ k : Fin n, z ≠ ((k : ℕ) : ℂ)}

/-- A point off the axis is not a puncture. -/
theorem mem_complement_of_im_ne_zero {z : ℂ} (h : z.im ≠ 0) : z ∈ complement n := fun k hk => h
  (by rw [hk, Complex.natCast_im])

/-- The points off the vertical rays from the punctures on the side away from `ε`. -/
def slit (n : ℕ) (ε : ℝ) : Set (complement n) :=
  {z | ∀ k : Fin n, z.1.re = (k : ℕ) → 0 < ε * z.1.im}

/-- A slit plane is open. -/
theorem isOpen_slit : IsOpen (slit n ε) := by
  simp only [slit, ofPred_forall]
  refine isOpen_iInter_of_finite fun k => ?_
  rw [show {z : complement n | z.1.re = (k : ℕ) → 0 < ε * z.1.im} =
      {z : complement n | z.1.re ≠ ((k : ℕ) : ℝ)} ∪ {z : complement n | 0 < ε * z.1.im} by
    ext z; simp [imp_iff_not_or]]
  exact (isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const).union
    (isOpen_lt continuous_const
      (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)))

/-- A point of the closed half plane on a side lies in the slit plane of that side. -/
theorem mem_slit_of_im (hε : ε ≠ 0) {z : complement n} (h : 0 ≤ ε * z.1.im) : z ∈ slit n ε :=
  fun k hk => h.lt_of_ne fun h0 => z.2 k (Complex.ext (by rw [hk, Complex.natCast_re])
    (by rw [(mul_eq_zero.1 h0.symm).resolve_left hε, Complex.natCast_im]))

/-- A point on no vertical line through a puncture lies in both slit planes. -/
theorem mem_slit_of_re {z : complement n} (h : ∀ k : Fin n, z.1.re ≠ (k : ℕ)) : z ∈ slit n ε :=
  fun k hk => absurd hk (h k)

/-- The plane without the first points of the axis as the plane without the centres of the holes
of the standard surface, turned upside down. -/
def equivPuncturedPlane (n : ℕ) : complement n ≃ₜ Line.PuncturedPlane n where
  toFun z := ⟨(3 * (z.1.re + 1), -z.1.im), fun k h => z.2 k <| by
    have h' := Prod.ext_iff.1 h
    exact Complex.ext (by rw [Complex.natCast_re]; linarith [h'.1])
      (by rw [Complex.natCast_im]; linarith [h'.2])⟩
  invFun w := ⟨⟨w.1.1 / 3 - 1, -w.1.2⟩, fun k h => w.2 k <| by
    have h' := Complex.ext_iff.1 h
    rw [Complex.natCast_re, Complex.natCast_im] at h'
    exact Prod.ext (show w.1.1 = _ by linarith [h'.1]) (show w.1.2 = 0 by linarith [h'.2])⟩
  left_inv z := Subtype.ext (Complex.ext (by simp) (by simp))
  right_inv w := Subtype.ext (Prod.ext (by simp; ring) (by simp))
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).div_const 3).sub continuous_const |>.prodMk
        (continuous_snd.comp continuous_subtype_val).neg)

/-- The model with holes on a stretched axis sees the real part of a puncture. -/
theorem re_equivPuncturedPlane {z : complement n} {k : Fin n}
    (h : (equivPuncturedPlane n z).1.1 = 3 * (((k : ℕ) : ℝ) + 1)) : z.1.re = (k : ℕ) := by
  change 3 * (z.1.re + 1) = _ at h
  linarith

/-- Paths in one slit plane with the same ends are homotopic. -/
theorem mk_eq_mk (hε : ε = 1 ∨ ε = -1) {a b : complement n} (p q : Path a b)
    (hp : ∀ t, p t ∈ slit n ε) (hq : ∀ t, q t ∈ slit n ε) : mk p = mk q := by
  let e := equivPuncturedPlane n
  have hS : ∀ z ∈ slit n ε, ∀ i : Fin n, (e z).1.1 = 3 * (((i : ℕ) : ℝ) + 1) →
      0 < -ε * (e z).1.2 := fun z hz i hi => by
    show 0 < -ε * -z.1.im
    linarith [hz i (re_equivPuncturedPlane hi)]
  let c : Line.SlitPlane n (-ε) := ⟨e a, hS a (p.source ▸ hp 0)⟩
  let d : Line.SlitPlane n (-ε) := ⟨e b, hS b (p.target ▸ hp 1)⟩
  let lift : ∀ r : Path a b, (∀ t, r t ∈ slit n ε) → Path c d := fun r hr =>
    { toFun := fun t => ⟨e (r t), hS _ (hr t)⟩
      continuous_toFun := Continuous.subtype_mk (e.continuous.comp r.continuous) _
      source' := Subtype.ext (congrArg e r.source)
      target' := Subtype.ext (congrArg e r.target) }
  let back : C(Line.SlitPlane n (-ε), complement n) :=
    ⟨fun w => e.symm w.1, e.symm.continuous.comp continuous_subtype_val⟩
  have hback : ∀ (r : Path a b) (hr : ∀ t, r t ∈ slit n ε), (mk (lift r hr)).map back =
      (mk r).cast (e.symm_apply_apply a) (e.symm_apply_apply b) := fun r hr => by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg mk (Path.ext (funext fun t => e.symm_apply_apply (r t)))
  have h := Line.loop_homotopic_refl (-ε)
    (hε.elim (fun h => .inr (by rw [h])) fun h => .inl (by rw [h, neg_neg]))
    ((lift p hp).trans (lift q hq).symm)
  have h2 : mk (lift p hp) = mk (lift q hq) := by
    have h1 := Path.Homotopic.Quotient.eq.2 h
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h1
    calc mk (lift p hp) = ((mk (lift p hp)).trans (mk (lift q hq)).symm).trans
          (mk (lift q hq)) := by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
      _ = _ := by rw [h1, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  have h3 := congrArg (fun r : Quotient c d => r.map back) h2
  rw [hback p hp, hback q hq] at h3
  simpa using congrArg (fun r : Quotient _ _ =>
    r.cast (e.symm_apply_apply a).symm (e.symm_apply_apply b).symm) h3

/-- The straight path between two points of the slit plane is in it when its points are. -/
theorem joinedIn_segment {a b : complement n}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ hz : AffineMap.lineMap a.1 b.1 t ∈ complement n,
      (⟨_, hz⟩ : complement n) ∈ slit n ε) : JoinedIn (slit n ε) a b :=
  ⟨{ toFun := fun t => ⟨AffineMap.lineMap a.1 b.1 (t : ℝ), (h t t.2).1⟩
     continuous_toFun :=
      (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
     source' := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
     target' := Subtype.ext (AffineMap.lineMap_apply_one _ _) }, fun t => (h t t.2).2⟩

/-- A point on the side of a slit plane, vertically below or above a point of it. -/
theorem joinedIn_vertical {a b : complement n} (hre : a.1.re = b.1.re)
    (ha : a ∈ slit n ε) (hb : 0 < ε * b.1.im) : JoinedIn (slit n ε) a b := by
  refine joinedIn_segment fun t ht => ?_
  set z : ℂ := AffineMap.lineMap a.1 b.1 t with hz
  have hzre : z.re = a.1.re := by simp [hz, AffineMap.lineMap_apply_module, hre]; ring
  have him : z.im = (1 - t) * a.1.im + t * b.1.im := by
    simp [hz, AffineMap.lineMap_apply_module]
  have key : ∀ k : Fin n, z.re = (k : ℕ) → 0 < ε * z.im := fun k hk => by
    have h1 := ha k (hzre ▸ hk)
    rw [him, mul_add, mul_left_comm, mul_left_comm ε t]
    rcases ht.1.lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) h1.le) (mul_pos h0 hb)
    · subst h0; simpa using h1
  exact ⟨fun k hk => absurd (key k (by rw [hk, Complex.natCast_re])) (by
    rw [hk, Complex.natCast_im]; simp), key⟩

/-- Two points on the side of a slit plane are joined in it. -/
theorem joinedIn_of_im {a b : complement n} (ha : 0 < ε * a.1.im) (hb : 0 < ε * b.1.im) :
    JoinedIn (slit n ε) a b := by
  refine joinedIn_segment fun t ht => ?_
  have h : 0 < ε * (AffineMap.lineMap a.1 b.1 t : ℂ).im := by
    rw [show (AffineMap.lineMap a.1 b.1 t : ℂ).im = (1 - t) * a.1.im + t * b.1.im by
      simp [AffineMap.lineMap_apply_module], mul_add, mul_left_comm, mul_left_comm ε t]
    rcases ht.1.lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) ha.le) (mul_pos h0 hb)
    · subst h0; simpa using ha
  exact ⟨mem_complement_of_im_ne_zero (right_ne_zero_of_mul h.ne'), fun _ _ => h⟩

variable (n)

/-- The base point below the axis. -/
def base : complement n := ⟨-Complex.I, mem_complement_of_im_ne_zero (by simp)⟩

/-- The point of the axis in the gap to the left of the puncture `j`. -/
def gap (j : ℕ) : complement n := ⟨((j : ℝ) - 1 / 2 : ℝ), fun k hk => by
  have h := congrArg Complex.re hk
  rw [Complex.ofReal_re, Complex.natCast_re] at h
  have h2 : ((2 * j : ℕ) : ℝ) = ((2 * (k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
  have := Nat.cast_injective (R := ℝ) h2
  omega⟩

variable {n}

/-- The real part of a gap. -/
theorem gap_re (j : ℕ) : (gap n j).1.re = (j : ℝ) - 1 / 2 := Complex.ofReal_re _

/-- The gaps lie in both slit planes. -/
theorem gap_mem_slit (j : ℕ) : gap n j ∈ slit n ε := mem_slit_of_re fun k h => by
  rw [gap_re] at h
  have h2 : ((2 * j : ℕ) : ℝ) = ((2 * (k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
  have := Nat.cast_injective (R := ℝ) h2
  omega

/-- The base point is joined to every gap below the axis. -/
theorem joinedIn_base (j : ℕ) : JoinedIn (slit n (-1)) (base n) (gap n j) := by
  let v : complement n := ⟨⟨(j : ℝ) - 1 / 2, -1⟩, mem_complement_of_im_ne_zero (by simp)⟩
  exact (joinedIn_of_im (a := base n) (b := v) (by simp [base]) (by simp [v])).trans
    (joinedIn_vertical (b := v) (gap_re j) (gap_mem_slit j) (by simp [v])).symm

/-- Two gaps are joined above the axis. -/
theorem joinedIn_gaps (i j : ℕ) : JoinedIn (slit n 1) (gap n i) (gap n j) := by
  let v : ℕ → complement n := fun j =>
    ⟨⟨(j : ℝ) - 1 / 2, 1⟩, mem_complement_of_im_ne_zero (by simp)⟩
  exact ((joinedIn_vertical (b := v i) (gap_re i) (gap_mem_slit i) (by simp [v])).trans
    (joinedIn_of_im (by simp [v]) (by simp [v]))).trans
      (joinedIn_vertical (b := v j) (gap_re j) (gap_mem_slit j) (by simp [v])).symm

/-- The class of the paths from the base point to a gap below the axis. -/
def below (n j : ℕ) : Quotient (base n) (gap n j) := mk (joinedIn_base j).somePath

/-- The class of the paths between two gaps above the axis. -/
def above (n i j : ℕ) : Quotient (gap n i) (gap n j) := mk (joinedIn_gaps i j).somePath

/-- A path below from the base point to a gap represents the class below. -/
theorem mk_eq_below {j : ℕ} (p : Path (base n) (gap n j)) (hp : ∀ t, p t ∈ slit n (-1)) :
    mk p = below n j :=
  mk_eq_mk (.inr rfl) _ _ hp (joinedIn_base j).somePath_mem

/-- A path above between gaps represents the class above. -/
theorem mk_eq_above {i j : ℕ} (p : Path (gap n i) (gap n j)) (hp : ∀ t, p t ∈ slit n 1) :
    mk p = above n i j :=
  mk_eq_mk (.inl rfl) _ _ hp (joinedIn_gaps i j).somePath_mem

/-- A path below between gaps goes back to the base point and down again. -/
theorem mk_eq_symm_trans_below {i j : ℕ} (p : Path (gap n i) (gap n j))
    (hp : ∀ t, p t ∈ slit n (-1)) : mk p = (below n i).symm.trans (below n j) := by
  rw [below, below, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_mk (.inr rfl) _ _ hp fun t => ?_
  rw [Path.trans_apply]
  split_ifs
  · rw [Path.symm_apply]; exact (joinedIn_base i).somePath_mem _
  · exact (joinedIn_base j).somePath_mem _

/-- Classes above compose. -/
theorem above_trans (i j l : ℕ) : (above n i j).trans (above n j l) = above n i l := by
  conv_lhs => rw [above, above, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_above _ fun t => ?_
  rw [Path.trans_apply]
  split_ifs
  exacts [(joinedIn_gaps i j).somePath_mem _, (joinedIn_gaps j l).somePath_mem _]

/-- The class above from a gap to itself is trivial. -/
theorem above_self (i : ℕ) : above n i i = Quotient.refl (gap n i) := by
  rw [← Path.Homotopic.Quotient.mk_refl]
  exact (mk_eq_above _ fun _ => gap_mem_slit i).symm

/-- The loop that goes up below the gap `i` and comes down below the gap `j`. -/
def span (n i j : ℕ) : FundamentalGroup (complement n) (base n) :=
  FundamentalGroup.fromPath (((below n i).trans (above n i j)).trans (below n j).symm)

/-- Spans compose. -/
theorem span_trans (i j l : ℕ) : span n j l * span n i j = span n i l := by
  rw [FundamentalGroup.mul_def]
  simp only [span, FundamentalGroup.fromPath]
  rw [Path.Homotopic.Quotient.trans_assoc (below n i) (above n i l), ← above_trans i j l]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc ((below n j).symm) (below n j),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- An empty span is trivial. -/
theorem span_self (i : ℕ) : span n i i = 1 := by
  rw [span, above_self, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- The counterclockwise lasso round the puncture `k`. -/
def lasso (n : ℕ) (k : Fin n) : FundamentalGroup (complement n) (base n) :=
  span n (k + 1) k

/-- The lassos generate freely. -/
theorem bijective_lift_lasso (n : ℕ) :
    Function.Bijective (FreeGroup.lift (lasso n)) := by
  constructor
  · -- values in the free group
    let K : ℕ → FreeGroup (Fin n) := fun j => Nat.rec 1
      (fun j K => (if h : j < n then (FreeGroup.of (⟨j, h⟩ : Fin n))⁻¹ else 1) * K) j
    obtain ⟨Ψ, hΨ, hΨA, hΨB⟩ := Line.exists_planeValue (g := n) K
    let e : C(complement n, Line.PuncturedPlane n) := equivPuncturedPlane n
    let V : ∀ a b : complement n, Quotient a b → FreeGroup (Fin n) := fun a b q =>
      Ψ (e a) (e b) (q.map e)
    have hV : ∀ (a b c : complement n) (γ : Quotient a b) (δ : Quotient b c),
        V a c (γ.trans δ) = V b c δ * V a b γ := fun a b c γ δ => by
      induction γ, δ using Path.Homotopic.Quotient.ind₂ with | _ p q => ?_
      show Ψ _ _ ((mk p).trans (mk q) |>.map e) = _
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
        Path.Homotopic.Quotient.mk_trans]
      exact hΨ _ _ _ _ _
    have hVs : ∀ (a b : complement n) (γ : Quotient a b), V b a γ.symm = (V a b γ)⁻¹ :=
      fun a b γ => by
        have h1 := hV _ _ _ γ γ.symm
        have h2 := hV a a a (.refl a) (.refl a)
        rw [Path.Homotopic.Quotient.refl_trans] at h2
        rw [Path.Homotopic.Quotient.trans_symm, mul_eq_left.1 h2.symm] at h1
        exact eq_inv_of_mul_eq_one_left h1.symm
    have hbelow : ∀ j, V _ _ (below n j) = 1 := fun j => by
      refine hΨA _ _ _ fun t i hi => ?_
      have h := (joinedIn_base (n := n) j).somePath_mem t i (re_equivPuncturedPlane hi)
      show 0 < -((joinedIn_base (n := n) j).somePath t).1.im
      linarith
    have habove : ∀ i j, i ≤ n → j ≤ n → V _ _ (above n i j) = K j * (K i)⁻¹ := by
      intro i j hi hj
      refine (hΨB _ _ _ fun t l hl => ?_).trans ?_
      · have h := (joinedIn_gaps (n := n) i j).somePath_mem t l (re_equivPuncturedPlane hl)
        show -((joinedIn_gaps (n := n) i j).somePath t).1.im < 0
        linarith
      have hc : ∀ j ≤ n, Line.leftCount n (e (gap n j)).1.1 = j := fun j hj => by
        rw [Line.leftCount, show (Finset.univ.filter fun l : Fin n =>
            3 * (((l : ℕ) : ℝ) + 1) < (e (gap n j)).1.1) =
            Finset.univ.filter fun l : Fin n => (l : ℕ) < j from ?_]
        · simp [Fin.card_filter_val_lt, hj]
        refine Finset.filter_congr fun l _ => ?_
        show 3 * (((l : ℕ) : ℝ) + 1) < 3 * ((gap n j).1.re + 1) ↔ _
        rw [gap_re]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · by_contra hle
          have : (j : ℝ) ≤ (l : ℕ) := by exact_mod_cast not_lt.1 hle
          linarith
        · have : ((l : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
          linarith
      rw [hc i hi, hc j hj]
    let f : FundamentalGroup (complement n) (base n) →* FreeGroup (Fin n) :=
      MonoidHom.mk' (fun γ => V _ _ γ) fun γ δ => hV _ _ _ δ γ
    refine Function.LeftInverse.injective (g := f) fun w => ?_
    refine DFunLike.congr_fun (f := f.comp (FreeGroup.lift (lasso n))) (g := MonoidHom.id _)
      (FreeGroup.ext_hom _ _ fun k => ?_) w
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, lasso, span]
    show V _ _ (((below n (k + 1)).trans (above n (k + 1) k)).trans (below n k).symm) = _
    rw [hV, hV, hVs, hbelow, hbelow, habove _ _ k.2 k.2.le]
    simp [K, k.2]
  · -- the lassos generate
    set H := (FreeGroup.lift (lasso n)).range
    have hspan : ∀ i ≤ n, span n i 0 ∈ H := fun i hi => by
      induction i with
      | zero => rw [span_self]; exact one_mem H
      | succ i ih =>
        rw [← span_trans (i + 1) i 0]
        exact mul_mem (ih (by omega)) ⟨FreeGroup.of (⟨i, hi⟩ : Fin n), by simp [lasso]⟩
    intro γ
    suffices h : ∀ (g : Fin (n + 1)) (w : Quotient (gap n 0) (gap n g)),
        FundamentalGroup.fromPath (((below n 0).trans w).trans (below n g).symm) ∈ H by
      have h0 := h 0 (((below n 0).symm.trans γ.toPath).trans (below n 0))
      simp only [Fin.val_zero, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] at h0
      rw [← Path.Homotopic.Quotient.trans_assoc (below n 0) (below n 0).symm,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans] at h0
      exact h0
    let U : Bool → Set (complement n) := fun s => slit n (bif s then 1 else -1)
    let M : Fin (n + 1) → Set (complement n) := fun g =>
      {z | ∀ k : Fin n, ((k : ℕ) < g → ((k : ℕ) : ℝ) < z.1.re) ∧
        ((g : ℕ) ≤ k → z.1.re < (k : ℕ))}
    have hgapM : ∀ g, gap n g ∈ M g := fun g k => by
      rw [gap_re]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : ((k : ℕ) : ℝ) + 1 ≤ (g : ℕ) := by exact_mod_cast h
        linarith
      · have : ((g : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast h
        linarith
    intro g w
    refine induction_on_gates (X := complement n) (ι := Bool) (U := U)
      (m := fun g : Fin (n + 1) => gap n g) (M := M) (g₀ := 0) (P := fun g w =>
        FundamentalGroup.fromPath (((below n 0).trans w).trans (below n g).symm) ∈ H)
      (fun s => isOpen_slit) (fun z => ?_) hgapM (fun g => ?_) ?_ ?_ ?_ w
    · rcases le_total 0 z.1.im with h | h
      · exact ⟨true, mem_slit_of_im one_ne_zero (by simpa using h)⟩
      · exact ⟨false, mem_slit_of_im (ε := -1) (by simp) (by linarith)⟩
    · refine ⟨gap n g, hgapM g, fun {z} hz => ?_⟩
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ hc : AffineMap.lineMap (gap n g).1 z.1 t ∈ complement n,
          (⟨_, hc⟩ : complement n) ∈ M g := fun t ht => by
        have key : ∀ k : Fin n, ((k : ℕ) < g → ((k : ℕ) : ℝ) <
            (AffineMap.lineMap (gap n g).1 z.1 t : ℂ).re) ∧ ((g : ℕ) ≤ k →
            (AffineMap.lineMap (gap n g).1 z.1 t : ℂ).re < (k : ℕ)) := fun k => by
          have e : (AffineMap.lineMap (gap n g).1 z.1 t : ℂ).re =
              (1 - t) * (gap n g).1.re + t * z.1.re := by
            simp [AffineMap.lineMap_apply_module]
          rw [e]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · exact (convex_Ioi ((k : ℕ) : ℝ)) ((hgapM g k).1 h) ((hz k).1 h)
              (by linarith [ht.2]) ht.1 (by ring)
          · exact (convex_Iio ((k : ℕ) : ℝ)) ((hgapM g k).2 h) ((hz k).2 h)
              (by linarith [ht.2]) ht.1 (by ring)
        refine ⟨fun k hk => ?_, key⟩
        have h := congrArg Complex.re hk
        rw [Complex.natCast_re] at h
        rcases lt_or_ge (k : ℕ) g with hl | hl
        · exact ((key k).1 hl).ne' h
        · exact ((key k).2 hl).ne h
      exact ⟨{ toFun := fun t => ⟨AffineMap.lineMap (gap n g).1 z.1 (t : ℝ), (hseg t t.2).1⟩
               continuous_toFun :=
                (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
               source' := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
               target' := Subtype.ext (AffineMap.lineMap_apply_one _ _) },
        fun t => (hseg t t.2).2⟩
    · intro s s' z hs hz hz'
      have hre : ∀ k : Fin n, z.1.re ≠ (k : ℕ) := fun k hk => by
        have h1 := hz k hk
        have h2 := hz' k hk
        cases s <;> cases s' <;> simp_all <;> linarith
      refine ⟨⟨(Finset.univ.filter fun k : Fin n => ((k : ℕ) : ℝ) < z.1.re).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩, fun k => ?_,
        fun x hx => ?_⟩
      · -- the punctures left of a point are the first ones
        constructor
        · intro h
          by_contra hle
          refine absurd h (not_lt.2 ?_)
          dsimp only
          refine (Finset.card_le_card (t := Finset.Iio k) fun l hl => ?_).trans (Fin.card_Iio k).le
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          simp only [Finset.mem_Iio]
          by_contra hkl
          have : ((k : ℕ) : ℝ) ≤ (l : ℕ) := by exact_mod_cast not_lt.1 hkl
          exact hle (this.trans_lt hl)
        · intro h
          refine lt_of_le_of_ne ?_ (hre k)
          by_contra hlt
          rw [not_le] at hlt
          refine absurd h (not_le.2 ?_)
          dsimp only
          refine lt_of_lt_of_le ?_ (Finset.card_le_card (s := Finset.Iic k) fun l hl => ?_)
          · simp
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have : ((l : ℕ) : ℝ) ≤ (k : ℕ) := by
              exact_mod_cast Finset.mem_Iic.1 hl
            exact this.trans_lt hlt
      · have hne : ∀ k : Fin n, x.1.re ≠ (k : ℕ) := fun k hk => by
          rcases lt_or_ge (k : ℕ) (Finset.univ.filter fun k : Fin n =>
            ((k : ℕ) : ℝ) < z.1.re).card with hl | hl
          · exact ((hx k).1 hl).ne' hk
          · exact ((hx k).2 hl).ne hk
        exact ⟨mem_slit_of_re hne, mem_slit_of_re hne⟩
    · simp only [Fin.val_zero, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.trans_symm]
      exact one_mem H
    · intro s g g' p hp _ _ v hv
      have hstep : FundamentalGroup.fromPath
          (((below n g).trans (mk p)).trans (below n g').symm) ∈ H := by
        cases s
        · rw [mk_eq_symm_trans_below p fun t => hp (mem_range_self t)]
          simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.refl_trans]
          exact one_mem H
        · rw [mk_eq_above p fun t => hp (mem_range_self t)]
          show span n g g' ∈ H
          rw [← span_trans (g : ℕ) 0 g']
          refine mul_mem ?_ (hspan _ (Nat.le_of_lt_succ g.2))
          rw [show span n 0 g' = (span n g' 0)⁻¹ from eq_inv_of_mul_eq_one_left
            (by rw [span_trans, span_self])]
          exact inv_mem (hspan _ (Nat.le_of_lt_succ g'.2))
      convert mul_mem hstep hv using 1
      rw [FundamentalGroup.mul_def]
      simp only [FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc ((below n g).symm) (below n g),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      exact (congrArg (·.trans (below n g').symm)
        (Path.Homotopic.Quotient.trans_assoc (below n 0) v (mk p)).symm).trans
          (Path.Homotopic.Quotient.trans_assoc _ _ _)

end PlanarMatching.AxisPunctures

end

noncomputable section

namespace PlanarMatching

namespace AxisPunctures

/-- The point with polar coordinates `r` and `t` turns about a puncture, or about infinity. -/
def endPoint {n : ℕ} (l : Option (Fin n)) (r t : ℝ) : ℂ :=
  match l with
  | some j => (j : ℕ) + r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
  | none => (r⁻¹ : ℝ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

/-- Near a puncture and near infinity lie no punctures. -/
theorem endPoint_mem_complement {n : ℕ} (l : Option (Fin n)) {r : ℝ} (hr : 0 < r)
    (hrn : r * (n + 4) ≤ 1) (t : ℝ) : endPoint l r t ∈ complement n := by
  have hr1 : r < 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  intro k hk
  have hn : ‖Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  cases l with
  | some j =>
    have h : ((((k : ℕ) : ℤ) - (j : ℕ) : ℤ) : ℂ) =
        r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      have : ((j : ℕ) : ℂ) + r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = (k : ℕ) := hk
      push_cast at this ⊢
      linear_combination -this
    have h2 := congrArg (‖·‖) h
    rw [Complex.norm_intCast, norm_mul, hn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le] at h2
    have h0 : ((k : ℕ) : ℤ) - (j : ℕ) = 0 := by
      have h3 : |(((k : ℕ) : ℤ) - (j : ℕ) : ℤ)| < 1 := by
        exact_mod_cast h2.trans_lt hr1
      exact Int.abs_lt_one_iff.1 h3
    rw [h0] at h2
    simp at h2
    linarith
  | none =>
    have h2 := congrArg (‖·‖) hk
    have h3 : ‖endPoint (n := n) none r t‖ = r⁻¹ := by
      rw [endPoint, norm_mul, hn, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    rw [h3, Complex.norm_natCast] at h2
    have hk' : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.2
    have : r * ((k : ℕ) : ℝ) = 1 := by rw [← h2, mul_inv_cancel₀ hr.ne']
    nlinarith

end AxisPunctures

end PlanarMatching

end

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace PlanarMatching.AxisPunctures

variable {n : ℕ}

/-- A loop tied to a base point by a path to one of its points. -/
def tie {X : Type*} [TopologicalSpace X] {x a : X} (w : Quotient x a) (c : Quotient a a) :
    FundamentalGroup X x :=
  FundamentalGroup.fromPath ((w.trans c).trans w.symm)

/-- Ties by two paths are conjugate. -/
theorem exists_tie_eq_conj {X : Type*} [TopologicalSpace X] {x a b : X} (w : Quotient x a)
    (v : Quotient x b) (s : Quotient a b) {c : Quotient a a} {d : Quotient b b}
    (hs : c.trans s = s.trans d) : ∃ g, tie w c = g * tie v d * g⁻¹ := by
  refine ⟨FundamentalGroup.fromPath ((v.trans s.symm).trans w.symm), ?_⟩
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  simp only [tie, FundamentalGroup.fromPath]
  have hG : Path.Homotopic.Quotient.symm ((v.trans s.symm).trans w.symm) =
      w.trans (s.trans v.symm) := by
    induction w using Path.Homotopic.Quotient.ind with | mk w => ?_
    induction v using Path.Homotopic.Quotient.ind with | mk v => ?_
    induction s using Path.Homotopic.Quotient.ind with | mk s => ?_
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm, Path.symm_symm]
  have hc : c = (s.trans d).trans s.symm := by
    rw [← hs, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  have hvv : ∀ {y : X} (q : Quotient b y), v.symm.trans (v.trans q) = q := fun q => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  show _ = (Path.Homotopic.Quotient.symm ((v.trans s.symm).trans w.symm)).trans _
  rw [hG, hc]
  simp only [Path.Homotopic.Quotient.trans_assoc, hvv]

/-- The sides of a continuous image of the square compose to the same class. -/
theorem square_trans {X : Type*} [TopologicalSpace X] (F : C(ℝ × ℝ, X)) {a b c d : X}
    (ha : F (0, 0) = a) (hb : F (1, 0) = b) (hc : F (1, 1) = c) (hd : F (0, 1) = d)
    (p₀ : Path a b) (q₁ : Path b c) (q₀ : Path a d) (p₁ : Path d c)
    (hp₀ : ∀ t : I, p₀ t = F (t, 0)) (hq₁ : ∀ t : I, q₁ t = F (1, t))
    (hq₀ : ∀ t : I, q₀ t = F (0, t)) (hp₁ : ∀ t : I, p₁ t = F (t, 1)) :
    (mk p₀).trans (mk q₁) = (mk q₀).trans (mk p₁) := by
  let seg : ∀ (u v : ℝ × ℝ), Path u v := fun u v => Path.segment u v
  have hseg : ∀ (u v : ℝ × ℝ) (t : I), seg u v t = AffineMap.lineMap u v (t : ℝ) := fun _ _ _ => rfl
  have h : (((seg (0, 0) (1, 0)).trans (seg (1, 0) (1, 1))).map F.continuous).Homotopic
      (((seg (0, 0) (0, 1)).trans (seg (0, 1) (1, 1))).map F.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map F
  have e₀ : p₀ = ((seg (0, 0) (1, 0)).map F.continuous).cast ha.symm hb.symm :=
    Path.ext (funext fun t => (hp₀ t).trans (congrArg F (by
      rw [hseg]; simp [AffineMap.lineMap_apply_module])))
  have e₁ : q₁ = ((seg (1, 0) (1, 1)).map F.continuous).cast hb.symm hc.symm :=
    Path.ext (funext fun t => (hq₁ t).trans (congrArg F (by
      rw [hseg]; simp [AffineMap.lineMap_apply_module])))
  have e₂ : q₀ = ((seg (0, 0) (0, 1)).map F.continuous).cast ha.symm hd.symm :=
    Path.ext (funext fun t => (hq₀ t).trans (congrArg F (by
      rw [hseg]; simp [AffineMap.lineMap_apply_module])))
  have e₃ : p₁ = ((seg (0, 1) (1, 1)).map F.continuous).cast hd.symm hc.symm :=
    Path.ext (funext fun t => (hp₁ t).trans (congrArg F (by
      rw [hseg]; simp [AffineMap.lineMap_apply_module])))
  subst ha hb hc hd
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, e₀, e₁, e₂, e₃]
  refine Path.Homotopic.Quotient.eq.2 ?_
  simpa [Path.map_trans] using h

/-- The product of the lassos is the loop round all punctures. -/
theorem prod_lasso (n : ℕ) : (List.ofFn fun k => lasso n k).prod = span n n 0 := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ n),
      (List.ofFn fun k : Fin m => lasso n ⟨k, k.2.trans_le hm⟩).prod = span n m 0 from h n le_rfl
  intro m hm
  induction m with
  | zero => simp [span_self]
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    exact span_trans (m + 1) m 0

/-- The point of a circle at `t` turns. -/
def circlePoint (c : ℂ) (ρ t : ℝ) : ℂ :=
  c + ρ * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

/-- A point of a circle is at the radius from the centre. -/
theorem norm_circlePoint_sub (c : ℂ) (ρ t : ℝ) : ‖circlePoint c ρ t - c‖ = |ρ| := by
  rw [circlePoint, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- A circle is run through with period one. -/
theorem circlePoint_periodic (c : ℂ) (ρ t : ℝ) :
    circlePoint c ρ (t + 1) = circlePoint c ρ t := by
  rw [circlePoint, circlePoint]
  congr 2
  push_cast
  rw [mul_add, mul_one, add_mul, Complex.exp_add, show (2 : ℂ) * Real.pi * Complex.I =
    2 * Real.pi * Complex.I from rfl, Complex.exp_two_pi_mul_I, mul_one]

/-- A circle meeting no puncture lies in the complement. -/
theorem circlePoint_mem_complement {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ k : Fin n, ‖((k : ℕ) : ℂ) - c‖ ≠ ρ) (t : ℝ) : circlePoint c ρ t ∈ complement n :=
  fun k hk => h k (by rw [← hk, norm_circlePoint_sub, abs_of_nonneg hρ])

/-- A circle in the punctured plane as a loop. -/
def circleLoop {c : ℂ} {ρ : ℝ} (h : ∀ t, circlePoint c ρ t ∈ complement n) :
    Path (⟨_, h 0⟩ : complement n) ⟨_, h 0⟩ where
  toFun t := ⟨circlePoint c ρ t, h t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [circlePoint]
    fun_prop
  source' := by simp
  target' := Subtype.ext (by simpa using circlePoint_periodic c ρ 0)

/-- The point of an end at angle zero. -/
def endPt (l : Option (Fin n)) {r : ℝ} (hr : 0 < r) (hrn : r * (n + 4) ≤ 1) : complement n :=
  ⟨endPoint l r 0, endPoint_mem_complement l hr hrn 0⟩

/-- The circle at an end is run through with period one. -/
theorem endPoint_periodic (l : Option (Fin n)) (r t : ℝ) :
    endPoint l r (t + 1) = endPoint l r t := by
  cases l with
  | some j => exact circlePoint_periodic _ r t
  | none => simpa [circlePoint, endPoint] using circlePoint_periodic 0 r⁻¹ t

/-- The counterclockwise circle at an end. -/
def endCircle (l : Option (Fin n)) {r : ℝ} (hr : 0 < r) (hrn : r * (n + 4) ≤ 1) :
    Path (endPt l hr hrn) (endPt l hr hrn) where
  toFun t := ⟨endPoint l r t, endPoint_mem_complement l hr hrn t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    cases l <;> simp only [endPoint] <;> fun_prop
  source' := Subtype.ext (by simp [endPt])
  target' := Subtype.ext (by simpa [endPt] using endPoint_periodic l r 0)

/-- The element of an end: the lasso of a puncture, the product of all for infinity. -/
def endWord : Option (Fin n) → FundamentalGroup (complement n) (base n)
  | some j => lasso n j
  | none => span n n 0

/-- The circle through two gaps is the loop between them. -/
theorem exists_tie_circleLoop_eq_span {i j : ℕ} (hij : j ≤ i) {c : ℂ} {ρ : ℝ}
    (hc : c = (((i : ℝ) + j - 1) / 2 : ℝ)) (hρ : ρ = ((i : ℝ) - j) / 2)
    (h : ∀ t, circlePoint c ρ t ∈ complement n) :
    ∃ w : Quotient (base n) (⟨_, h 0⟩ : complement n), tie w (mk (circleLoop h)) = span n i j := by
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    have : (j : ℝ) ≤ i := by exact_mod_cast hij
    linarith
  have h0 : (⟨_, h 0⟩ : complement n) = gap n i := Subtype.ext (by
    simp [circlePoint, gap, hc, hρ]; ring)
  have h1 : (⟨_, h (1 / 2)⟩ : complement n) = gap n j := Subtype.ext (by
    simp [circlePoint, gap, hc, hρ, show 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi by ring,
      Complex.exp_pi_mul_I]
    ring)
  have him : ∀ t, (circlePoint c ρ t).im = ρ * Real.sin (2 * Real.pi * t) := fun t => by
    have h1 := Complex.exp_ofReal_mul_I_im (2 * Real.pi * t)
    simp [circlePoint, hc] at h1 ⊢
    exact Or.inl h1
  let F : C(ℝ, complement n) := ⟨fun t => ⟨circlePoint c ρ t, h t⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold circlePoint
    fun_prop⟩
  let u : Path (gap n i) (gap n j) :=
    ((Path.segment (0 : ℝ) (1 / 2)).map F.continuous).cast h0.symm h1.symm
  let v : Path (gap n j) (gap n i) := ((Path.segment (1 / 2 : ℝ) 1).map F.continuous).cast h1.symm
    (Subtype.ext (show circlePoint c ρ 1 = (gap n i).1 by
      rw [← h0, show (1 : ℝ) = 0 + 1 by norm_num, circlePoint_periodic])).symm
  have hu : mk u = above n i j := mk_eq_above u fun t => mem_slit_of_im one_ne_zero (by
    show 0 ≤ 1 * (circlePoint c ρ _).im
    rw [one_mul, him, Path.segment_apply]
    refine mul_nonneg hρ0 (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;>
      simp [AffineMap.lineMap_apply_module] <;> nlinarith [t.2.1, t.2.2, Real.pi_pos])
  have hv : mk v = (below n j).symm.trans (below n i) :=
    mk_eq_symm_trans_below v fun t => mem_slit_of_im (by norm_num) (by
      show 0 ≤ -1 * (circlePoint c ρ _).im
      have hs : Real.sin (2 * Real.pi * AffineMap.lineMap (1 / 2 : ℝ) 1 (t : ℝ)) ≤ 0 := by
        have : Real.sin (2 * Real.pi * AffineMap.lineMap (1 / 2 : ℝ) 1 (t : ℝ)) =
            -Real.sin (Real.pi * (t : ℝ)) := by
          rw [← Real.sin_add_pi]
          congr 1
          simp [AffineMap.lineMap_apply_module]
          ring
        rw [this, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [t.2.1, Real.pi_pos])
          (by nlinarith [t.2.2, Real.pi_pos])
      rw [him, Path.segment_apply]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hρ0 hs])
  have hloop : mk (circleLoop h) = ((mk u).trans (mk v)).cast h0 h0 := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_cast]
    refine Path.Homotopic.Quotient.eq.2 ?_
    have hh := (SimplyConnectedSpace.paths_homotopic (Path.segment (0 : ℝ) 1)
      ((Path.segment (0 : ℝ) (1 / 2)).trans (Path.segment (1 / 2 : ℝ) 1))).map F
    obtain ⟨H⟩ := hh
    refine ⟨(H.pathCast ?_ ?_).cast ?_ ?_⟩
    · rfl
    · exact Subtype.ext (show circlePoint c ρ 0 = circlePoint c ρ 1 by
        simpa using (circlePoint_periodic c ρ 0).symm)
    · exact Path.ext (funext fun t => Subtype.ext (by
        simp [circleLoop, F, AffineMap.lineMap_apply_module]))
    · refine Path.ext (funext fun t => ?_)
      simp only [u, v, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> rfl
  refine ⟨(below n i).cast rfl h0, ?_⟩
  rw [hloop, hu, hv, tie, span]
  congr 1
  have key : ∀ (z : complement n) (e : z = gap n i),
      (((below n i).cast rfl e).trans (((above n i j).trans
        ((below n j).symm.trans (below n i))).cast e e)).trans
          ((below n i).cast rfl e).symm =
        ((below n i).trans (above n i j)).trans (below n j).symm := by
    rintro z rfl
    simp [Path.Homotopic.Quotient.trans_assoc]
  exact key _ h0

/-- A circle at an end tied to the base point is conjugate to the element of the end. -/
theorem exists_tie_endCircle_eq_conj (l : Option (Fin n)) {r : ℝ} (hr : 0 < r)
    (hrn : r * (n + 4) ≤ 1) (w : Quotient (base n) (endPt l hr hrn)) :
    ∃ g, tie w (mk (endCircle l hr hrn)) = g * endWord l * g⁻¹ := by
  -- a family of circles from the given one to one through two gaps
  obtain ⟨i, j, hij, c₀, ρ₀, hend, hspan, hF⟩ : ∃ (i j : ℕ), j ≤ i ∧ ∃ (c₀ : ℂ) (ρ₀ : ℝ),
      (∀ t, endPoint l r t = circlePoint c₀ ρ₀ t) ∧ endWord l = span n i j ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, circlePoint ((1 - u) * c₀ + u * (((i : ℝ) + j - 1) / 2 : ℝ))
        ((1 - u) * ρ₀ + u * (((i : ℝ) - j) / 2)) t ∈ complement n := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    cases l with
    | some k =>
      refine ⟨k + 1, k, Nat.le_succ _, (k : ℕ), r, fun t => rfl, rfl, fun u hu t => ?_⟩
      have hr4 : r ≤ 1 / 4 := by nlinarith
      refine circlePoint_mem_complement ?_ (fun m hm => ?_) t
      · push_cast
        nlinarith [hu.1, hu.2]
      rw [show (1 - (u : ℂ)) * ((k : ℕ) : ℂ) + (u : ℂ) *
          ((((((k : ℕ) + 1 : ℕ) : ℝ) + (k : ℕ) - 1) / 2 : ℝ) : ℂ) = ((k : ℕ) : ℂ) by
          push_cast; ring,
        show ((m : ℕ) : ℂ) - ((k : ℕ) : ℂ) = ((((m : ℕ) : ℤ) - (k : ℕ) : ℤ) : ℂ) by push_cast; rfl,
        Complex.norm_intCast] at hm
      push_cast at hm
      rcases lt_trichotomy ((m : ℕ)) (k : ℕ) with hlt | heq | hlt
      · have : ((m : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)] at hm
        nlinarith [hu.1, hu.2]
      · rw [show ((m : ℕ) : ℝ) = (k : ℕ) by exact_mod_cast heq] at hm
        simp at hm
        nlinarith [hu.1, hu.2]
      · have : ((k : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)] at hm
        nlinarith [hu.1, hu.2]
    | none =>
      refine ⟨n, 0, Nat.zero_le _, 0, r⁻¹, fun t => by simp [endPoint, circlePoint], rfl,
        fun u hu t => ?_⟩
      have hR : (n : ℝ) + 4 ≤ r⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hr, ← one_div, le_div_iff₀ (by positivity)]
        exact hrn
      refine circlePoint_mem_complement (by push_cast; nlinarith [hu.1, hu.2]) (fun m hm => ?_) t
      have hm' : ((m : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast m.2
      rw [show ((m : ℕ) : ℂ) - ((1 - (u : ℂ)) * 0 + (u : ℂ) *
          ((((n : ℝ) + ((0 : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ)) =
          ((((m : ℕ) : ℝ) - u * (((n : ℝ) - 1) / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at hm
      push_cast at hm
      have hm0 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
      rcases le_total (((m : ℕ) : ℝ) - u * (((n : ℝ) - 1) / 2)) 0 with h | h
      · rw [abs_of_nonpos h] at hm
        nlinarith [hu.1, hu.2]
      · rw [abs_of_nonneg h] at hm
        nlinarith [hu.1, hu.2]
  set c₁ : ℂ := ((((i : ℝ) + j - 1) / 2 : ℝ) : ℂ) with hc₁
  set ρ₁ : ℝ := ((i : ℝ) - j) / 2 with hρ₁
  have h1 : ∀ t, circlePoint c₁ ρ₁ t ∈ complement n := fun t => by
    simpa using hF 1 ⟨zero_le_one, le_rfl⟩ t
  obtain ⟨v, hv⟩ := exists_tie_circleLoop_eq_span hij rfl rfl h1
  let P : ℝ × ℝ → ℂ := fun x =>
    let u : ℝ := projIcc (0 : ℝ) 1 zero_le_one x.2
    circlePoint ((1 - u) * c₀ + u * c₁) ((1 - u) * ρ₀ + u * ρ₁) x.1
  let F : C(ℝ × ℝ, complement n) := ⟨fun x => ⟨P x, hF _ (projIcc 0 1 zero_le_one x.2).2 x.1⟩, by
    refine Continuous.subtype_mk ?_ _
    simp only [P, circlePoint]
    fun_prop⟩
  have hP0 : ∀ t, P (t, 0) = endPoint l r t := fun t => by simp [P, hend]
  have hP1 : ∀ t, P (t, 1) = circlePoint c₁ ρ₁ t := fun t => by simp [P]
  let s : Path (endPt l hr hrn) (⟨_, h1 0⟩ : complement n) :=
    { toFun := fun u => F (0, u)
      continuous_toFun :=
        F.continuous.comp (Continuous.prodMk_right _ |>.comp continuous_subtype_val)
      source' := Subtype.ext (hP0 0)
      target' := Subtype.ext (hP1 0) }
  have hsq := square_trans F (a := endPt l hr hrn) (b := endPt l hr hrn) (c := ⟨_, h1 0⟩)
    (d := ⟨_, h1 0⟩) (Subtype.ext (hP0 0))
    (Subtype.ext ((hP0 1).trans (by simpa [endPt] using endPoint_periodic l r 0)))
    (Subtype.ext ((hP1 1).trans (by simpa using circlePoint_periodic c₁ ρ₁ 0)))
    (Subtype.ext (hP1 0)) (endCircle l hr hrn) s s (circleLoop h1)
    (fun t => Subtype.ext (hP0 t).symm)
    (fun u => Subtype.ext (by
      show P (0, u) = P (1, u)
      simpa [P] using (circlePoint_periodic _ _ 0).symm))
    (fun u => rfl) (fun t => Subtype.ext (hP1 t).symm)
  obtain ⟨g, hg⟩ := exists_tie_eq_conj w v (mk s) hsq
  exact ⟨g, by rw [hg, hv, hspan]⟩

end PlanarMatching.AxisPunctures

end
