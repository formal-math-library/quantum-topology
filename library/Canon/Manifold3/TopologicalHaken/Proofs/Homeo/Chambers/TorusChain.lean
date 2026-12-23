/-
Annuli that fill a torus, numbered along a loop across them.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.CyclicChain
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Analysis.Convex.Contractible

/-!
# Chains of annuli on a torus

Finitely many annuli of two kinds cover a connected space and meet along their rims only, each
rim being one of an annulus of the other kind.  Then they form one cycle, a curve runs across
them in turn, and an angle on the space turns once along the curve and is constant on the core
circles.

## Main definitions

* `LowDimensionalTopology.Chambers.AnnulusChain`: the numbering, the curve and the angle.
* `LowDimensionalTopology.Chambers.AnnulusChain.degree`: the turns of the angle along a loop.

## Main results

* `LowDimensionalTopology.Chambers.nonempty_annulusChain`: the chain.
* `LowDimensionalTopology.Chambers.AnnulusChain.curvePath_add`: a period of the curve is the loop.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- The height of a side. -/
def sideHeight (b : Bool) : I := if b then 1 else 0

variable {T : Type*} [TopologicalSpace T] {κ : Type*}

/-- **A chain of annuli**: a cyclic numbering, starting at the first kind, with a curve across
the annuli in turn and an angle that turns once along the curve and is constant on the cores. -/
structure AnnulusChain (kind : κ → Bool) (j : κ → C(Circle × I, T)) where
  /-- Half the number of annuli. -/
  len : ℕ
  /-- There are annuli. -/
  len_pos : 0 < len
  /-- The annulus at a place. -/
  index : ℤ → κ
  /-- The side towards the place before. -/
  side : ℤ → Bool
  /-- The places repeat. -/
  index_eq_iff : ∀ i i', index i = index i' ↔ ((2 * len : ℕ) : ℤ) ∣ i - i'
  /-- Every annulus has a place. -/
  surjective : Surjective index
  /-- The kinds alternate. -/
  kind_iff : ∀ i, kind (index i) = true ↔ Even i
  /-- Neighbours share a rim. -/
  rim_eq : ∀ i, (range fun z => j (index i) (z, sideHeight !side i)) =
    range fun z => j (index (i + 1)) (z, sideHeight (side (i + 1)))
  /-- The curve. -/
  curve : C(ℝ, T)
  /-- The curve repeats. -/
  curve_add_period : ∀ s, curve (s + (2 * len : ℕ)) = curve s
  /-- The curve crosses one annulus after another. -/
  curve_mem : ∀ (i : ℤ) (s : ℝ), (i : ℝ) ≤ s → s ≤ i + 1 → curve s ∈ range (j (index i))
  /-- At a whole number the curve is on the common rim. -/
  curve_intCast : ∀ i : ℤ, curve i ∈ range fun z => j (index i) (z, sideHeight (side i))
  /-- The angle. -/
  angle : C(T, Circle)
  /-- The angle turns evenly along the curve. -/
  angle_curve : ∀ s, angle (curve s) = Circle.exp (Real.pi / len * s)
  /-- The angle is constant on the cores. -/
  angle_core : ∀ k t z z', angle (j k (z, t)) = angle (j k (z', t))

/-- **Annuli that cover a connected space, meeting along rims only, form a chain.** -/
theorem nonempty_annulusChain [T2Space T] [PreconnectedSpace T] [Finite κ] [Nonempty κ]
    (kind : κ → Bool) (glue : κ × Bool → κ × Bool) (hinv : Involutive glue)
    (hkind : ∀ x, kind (glue x).1 = !kind x.1) (j : κ → C(Circle × I, T))
    (hcover : ∀ y, ∃ k p, j k p = y)
    (hrim : ∀ x : κ × Bool, (range fun z => j x.1 (z, sideHeight x.2)) =
      range fun z => j (glue x).1 (z, sideHeight (glue x).2))
    (hmeet : ∀ k k' p q, j k p = j k' q → k = k' ∧ p = q ∨
      ∃ b b', p.2 = sideHeight b ∧ q.2 = sideHeight b' ∧ glue (k, b) = (k', b')) :
    Nonempty (AnnulusChain kind j) := by
  classical
  have hclosed : ∀ k, IsClosed (range (j k)) := fun k =>
    (isCompact_range (j k).continuous).isClosed
  -- no proper part is closed under the gluing
  have hconn : ∀ s : Set κ, s.Nonempty → (∀ x, x.1 ∈ s → (glue x).1 ∈ s) → ∀ k, k ∈ s := by
    intro s ⟨k₀, hk₀⟩ hs k
    set A := ⋃ k ∈ s, range (j k) with hAdef
    set B := ⋃ k ∈ sᶜ, range (j k) with hBdef
    have hAc : IsClosed A := (Set.toFinite s).isClosed_biUnion fun k _ => hclosed k
    have hBc : IsClosed B := (Set.toFinite sᶜ).isClosed_biUnion fun k _ => hclosed k
    have hAB : A = Bᶜ := by
      ext y
      simp only [hAdef, hBdef, mem_compl_iff, mem_iUnion, mem_range, exists_prop, not_exists,
        not_and]
      constructor
      · rintro ⟨k, hk, p, rfl⟩ k' hk' q hq
        rcases hmeet k k' p q hq.symm with ⟨rfl, -⟩ | ⟨b, b', -, -, hg⟩
        · exact hk' hk
        · exact hk' (by simpa [hg] using hs (k, b) hk)
      · intro h
        obtain ⟨k, p, hp⟩ := hcover y
        exact ⟨k, by_contra fun hk => h k hk p hp, p, hp⟩
    have hA : A = univ := IsClopen.eq_univ ⟨hAc, hAB ▸ hBc.isOpen_compl⟩
      ⟨j k₀ (1, 0), mem_biUnion hk₀ (mem_range_self _)⟩
    have hmid := hA.superset (mem_univ (j k (1, (⟨1 / 2, by norm_num, by norm_num⟩ : I))))
    simp only [hAdef, mem_iUnion, mem_range, exists_prop] at hmid
    obtain ⟨k', hk', q, hq⟩ := hmid
    rcases hmeet k k' _ q hq.symm with ⟨rfl, -⟩ | ⟨b, b', hb, -, -⟩
    · exact hk'
    · cases b <;> simp [sideHeight, Subtype.ext_iff] at hb
  obtain ⟨L, e, o, hL, hper, he, hsurj, hk, hstep⟩ :=
    exists_cycle_of_glue kind glue hinv hkind hconn
  set P : ℕ := 2 * L with hP
  have hoe : ∀ i i', e i = e i' → o i = o i' := fun i i' h => by
    obtain ⟨c, hc⟩ := (he i i').1 h
    obtain rfl : i = i' + c * P := by linarith
    exact (show Periodic o (P : ℤ) from fun l => (hper l).2).int_mul c i'
  -- the segments of the curve
  have hz : ∀ x : κ × Bool, ∃ z, j x.1 (z, sideHeight !x.2) =
      j (glue (x.1, !x.2)).1 (1, sideHeight (glue (x.1, !x.2)).2) := fun x =>
    (hrim (x.1, !x.2)).superset ⟨1, rfl⟩
  choose z hz using hz
  let seg : κ × Bool → ℝ → T := fun x s => j x.1 (Circle.exp (s * Complex.arg (z x)),
    projIcc 0 1 zero_le_one (bif x.2 then 1 - s else s))
  have hseg : ∀ x, Continuous (seg x) := fun x => by
    refine (j x.1).continuous.comp ((Circle.exp.continuous.comp (by fun_prop)).prodMk
      (continuous_projIcc.comp ?_))
    cases x.2 <;> simp only [cond_false, cond_true] <;> fun_prop
  have hseg0 : ∀ x, seg x 0 = j x.1 (1, sideHeight x.2) := fun x => by
    obtain ⟨k, b⟩ := x
    cases b <;> simp [seg, sideHeight]
  have hseg1 : ∀ x, seg x 1 = j (glue (x.1, !x.2)).1 (1, sideHeight (glue (x.1, !x.2)).2) :=
    fun x => by
    rw [← hz x]
    obtain ⟨k, b⟩ := x
    cases b <;> simp [seg, sideHeight, Circle.exp_arg]
  let f : ℝ → T := fun s => seg (e ⌊s⌋, o ⌊s⌋) (Int.fract s)
  have hf : ∀ (i : ℤ) (s : ℝ), (i : ℝ) ≤ s → s ≤ i + 1 → f s = seg (e i, o i) (s - i) :=
    fun i s h0 h1 => by
    rcases h1.lt_or_eq with h1 | h1
    · simp only [f, Int.fract, Int.floor_eq_iff.2 ⟨h0, h1⟩]
    · obtain rfl : s = ((i + 1 : ℤ) : ℝ) := by rw [h1]; push_cast; ring
      simp only [f, Int.floor_intCast, Int.fract_intCast]
      rw [show ((i + 1 : ℤ) : ℝ) - i = 1 by push_cast; ring, hseg0, hseg1, hstep]
  have hfc : Continuous f := by
    have hlf : LocallyFinite fun i : ℤ => Icc (i : ℝ) (i + 1) := fun s =>
      ⟨Ioo (s - 1) (s + 1), Ioo_mem_nhds (by linarith) (by linarith),
        (Set.finite_Icc (⌊s⌋ - 2) (⌊s⌋ + 2)).subset fun i ⟨y, ⟨h1, h2⟩, h3, h4⟩ => by
          have h5 := Int.floor_le s
          have h6 := Int.lt_floor_add_one s
          have h7 : ((⌊s⌋ - 2 : ℤ) : ℝ) ≤ i := by push_cast; linarith
          have h8 : (i : ℝ) ≤ ((⌊s⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
          exact ⟨Int.cast_le.1 h7, Int.cast_le.1 h8⟩⟩
    refine hlf.continuous (Set.eq_univ_of_forall fun s => mem_iUnion.2
      ⟨⌊s⌋, Int.floor_le s, (Int.lt_floor_add_one s).le⟩) (fun i => isClosed_Icc) fun i => ?_
    exact ((hseg _).comp (by fun_prop)).continuousOn.congr fun s hs => hf i s hs.1 hs.2
  -- the angle
  let pos : κ × I → ℝ := fun p =>
    surjInv hsurj p.1 + if o (surjInv hsurj p.1) then 1 - (p.2 : ℝ) else p.2
  let q : (Σ _ : κ, Circle × I) → T := fun p => j p.1 p.2
  have hqc : Continuous q := continuous_sigma fun k => (j k).continuous
  have hqs : Surjective q := fun y => by
    obtain ⟨k, p, hp⟩ := hcover y
    exact ⟨⟨k, p⟩, hp⟩
  let F : (Σ _ : κ, Circle × I) → Circle := fun p =>
    Circle.exp (Real.pi / L * pos (p.1, p.2.2))
  have hFc : Continuous F := continuous_sigma fun k => Circle.exp.continuous.comp <| by
    simp only [pos]
    cases o (surjInv hsurj k) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hFi : ∀ (i : ℤ) (p : Circle × I), F ⟨e i, p⟩ =
      Circle.exp (Real.pi / L * (i + if o i then 1 - (p.2 : ℝ) else p.2)) := fun i p => by
    have h := surjInv_eq hsurj (e i)
    obtain ⟨c, hc⟩ := (he _ _).1 h
    simp only [F, pos, hoe _ _ h]
    have hc' : ((surjInv hsurj (e i) : ℤ) : ℝ) = i + (2 * L) * c := by
      have h' : surjInv hsurj (e i) = i + (P : ℤ) * c := by linarith
      rw [h', hP]
      push_cast
      ring
    refine Circle.exp_eq_exp.2 ⟨c, ?_⟩
    rw [hc']
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    ring
  have hends : ∀ (i : ℤ) (b : Bool), ((i : ℝ) + if o i then 1 - (sideHeight b : ℝ) else
      sideHeight b) = if b = o i then (i : ℝ) else i + 1 := fun i b => by
    cases b <;> cases o i <;> simp [sideHeight]
  have hFq : ∀ a b, q a = q b → F a = F b := by
    rintro ⟨k, p⟩ ⟨k', p'⟩ h
    rcases hmeet k k' p p' h with ⟨rfl, rfl⟩ | ⟨b, b', hb, hb', hg⟩
    · rfl
    obtain ⟨i, rfl⟩ := hsurj k
    by_cases hbo : b = o i
    · have hprev : glue (e i, o i) = (e (i - 1), !o (i - 1)) := by
        have h' := hstep (i - 1)
        rw [sub_add_cancel] at h'
        rw [← h', hinv]
      rw [hbo, hprev] at hg
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hg
      rw [hFi, hFi, hb, hb', hends, hends, if_pos hbo, if_neg (by simp)]
      push_cast
      ring_nf
    · obtain rfl : b = !o i := by cases b <;> cases h' : o i <;> simp_all
      rw [hstep] at hg
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hg
      rw [hFi, hFi, hb, hb', hends, hends, if_neg hbo, if_pos rfl]
      push_cast
      rfl
  have hw : ∀ p, F (surjInv hqs (q p)) = F p := fun p => hFq _ _ (surjInv_eq hqs _)
  have hwc : Continuous (F ∘ surjInv hqs) :=
    (hqc.isClosedMap.isQuotientMap hqc hqs).continuous_iff.2 (hFc.congr fun p => (hw p).symm)
  refine ⟨⟨L, hL, e, o, he, hsurj, hk, fun i => ?_, ⟨f, hfc⟩, fun s => ?_, fun i s h0 h1 => ?_,
    fun i => ⟨1, ?_⟩, ⟨_, hwc⟩, fun s => ?_, fun k t z z' => ?_⟩⟩
  · refine (hrim (e i, !o i)).trans ?_
    rw [hstep]
  · show seg (e ⌊s + (P : ℝ)⌋, o ⌊s + (P : ℝ)⌋) (Int.fract (s + (P : ℝ))) = _
    rw [Int.floor_add_natCast, Int.fract_add_natCast, (hper _).1, (hper _).2]
    rfl
  · show f s ∈ _
    rw [hf i s h0 h1]
    exact mem_range_self _
  · show j (e i) (1, sideHeight (o i)) = f i
    rw [hf i i le_rfl (by linarith), sub_self, hseg0]
  · have h0 := Int.floor_le s
    have h1 := Int.lt_floor_add_one s
    show F (surjInv hqs (f s)) = _
    rw [hf ⌊s⌋ s h0 h1.le]
    refine (hw ⟨_, _⟩).trans ?_
    rw [hFi]
    congr 2
    have hs : s - ⌊s⌋ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    cases o ⌊s⌋ <;>
      simp only [Bool.false_eq_true, cond_false, cond_true, if_false, if_true]
    · rw [projIcc_of_mem zero_le_one hs]; ring
    · rw [projIcc_of_mem zero_le_one ⟨by linarith [hs.2], by linarith [hs.1]⟩]; ring
  · exact (hw ⟨k, z, t⟩).trans (hw ⟨k, z', t⟩).symm

namespace AnnulusChain

variable {kind : κ → Bool} {j : κ → C(Circle × I, T)} (C : AnnulusChain kind j)

/-- The curve from nought to a number. -/
def curvePath (s : ℝ) : Path (C.curve 0) (C.curve s) where
  toFun t := C.curve (s * t)
  continuous_toFun := C.curve.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- One period of the curve. -/
def loop : Path (C.curve 0) (C.curve 0) :=
  (C.curvePath (2 * C.len : ℕ)).cast rfl (by simpa using (C.curve_add_period 0).symm)

/-- **Past a period the curve is the loop and then the curve.** -/
theorem curvePath_add (s : ℝ) :
    qmk ((C.curvePath (s + (2 * C.len : ℕ))).cast rfl (C.curve_add_period s).symm) =
      (qmk C.loop).trans (qmk (C.curvePath s)) := by
  set P : ℝ := ((2 * C.len : ℕ) : ℝ)
  let seg : ∀ a b : ℝ, Path a b := fun a b =>
    { toFun := fun t => a + (b - a) * t
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : ((seg 0 P).trans (seg P (s + P))).Homotopic (seg 0 (s + P)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have h' := h.map C.curve
  rw [Path.map_trans] at h'
  refine Eq.trans ?_ (Path.Homotopic.Quotient.mk_trans _ _)
  refine Quotient.sound ?_
  have e1 : (C.curvePath (s + P)).cast rfl (C.curve_add_period s).symm =
      ((seg 0 (s + P)).map C.curve.continuous).cast rfl (C.curve_add_period s).symm :=
    Path.ext (funext fun t => by simp [curvePath, seg])
  have e2 : C.loop.trans (C.curvePath s) = ((((seg 0 P).map C.curve.continuous).trans
      ((seg P (s + P)).map C.curve.continuous))).cast rfl (C.curve_add_period s).symm := by
    refine Path.ext (funext fun t => ?_)
    simp only [Path.cast_coe, Path.trans_apply]
    split_ifs with ht
    · simp [loop, curvePath, seg, P]
    · refine Eq.trans ?_ (congrArg C.curve (show s * (2 * (t : ℝ) - 1) + P =
        P + (s + P - P) * (2 * (t : ℝ) - 1) by ring))
      exact (C.curve_add_period _).symm
  rw [e1, e2]
  exact h'.symm.pathCast _ _

/-- The turns of the angle along a loop. -/
def degree : FundamentalGroup T (C.curve 0) →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (C.angle (C.curve 0))).toMonoidHom.comp
    (FundamentalGroup.map C.angle (C.curve 0))

/-- The loop turns once. -/
theorem degree_loop :
    C.degree (FundamentalGroup.fromPath (qmk C.loop)) = Multiplicative.ofAdd 1 := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (C.loop.map C.angle.continuous)
    ⟨fun t => Real.pi / C.len * ((2 * C.len : ℕ) * t), by fun_prop⟩ (fun t => ?_) 1).2 ?_
  · exact (C.angle_curve _).symm
  · have : (C.len : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.len_pos.ne'
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
    push_cast
    field_simp
    ring

/-- A loop along which the angle stands still turns not at all. -/
theorem degree_eq_one {γ : Path (C.curve 0) (C.curve 0)}
    (h : ∀ t, C.angle (γ t) = C.angle (C.curve 0)) :
    C.degree (FundamentalGroup.fromPath (qmk γ)) = 1 := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map C.angle.continuous)
    (ContinuousMap.const I 0) (fun t => ?_) 0).2 (by simp)
  rw [Path.map_coe, comp_apply, h, C.angle_curve, mul_zero]
  rfl

/-- A loop in a core through the start turns not at all. -/
theorem degree_core {γ : Path (C.curve 0) (C.curve 0)} {k : κ} {t : I}
    (h : ∀ u, γ u ∈ range fun z => j k (z, t)) :
    C.degree (FundamentalGroup.fromPath (qmk γ)) = 1 := by
  refine C.degree_eq_one fun u => ?_
  obtain ⟨z, hz⟩ := h u
  obtain ⟨z', hz'⟩ := h 0
  rw [γ.source] at hz'
  rw [← hz, ← hz']
  exact C.angle_core _ _ _ _

end AnnulusChain

end LowDimensionalTopology.Chambers

end
