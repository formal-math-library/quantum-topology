/-
Smooth motions in the homotopy classes of paths of configurations of the plane.
-/
import Canon.SymplecticKhovanov.Braid
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth loops of centred configurations

A path of configurations of `m` points of the plane has a smooth representative when for every
ordering of its first configuration a smooth motion starts there and traces a homotopic path.
Half twists, segments, reversals and concatenations have one: at a joint the motions are slowed
down to rest.  Moving the centre of mass to `0` does not change the class of a loop at a centred
configuration.

## Main results

* `SymplecticKhovanov.BraidLoops.HasSmoothRep.exists_centredLoop`: a loop with a smooth
  representative at a centred configuration is homotopic to the trace of a centred loop.
* `SymplecticKhovanov.BraidLoops.exists_isBraidLoop`: every braid has a loop.
-/

open Braid Set Function UnorderedConfigurationSpace
open scoped ContDiff unitInterval

noncomputable section

namespace SymplecticKhovanov.BraidLoops

variable {m : ℕ}

/-- The centre of mass of a tuple. -/
def mean (μ : Fin m → ℂ) : ℂ := (∑ k, μ k) / m

/-- The configurations moved by `-c` times their centre of mass. -/
def shift (c : ℝ) : UnorderedConfigurationSpace (Fin m) ℂ → UnorderedConfigurationSpace (Fin m) ℂ :=
  descend (fun w => mk ⟨fun k => w.1 k - (c : ℂ) * mean w.1, fun _ _ h => w.2 (sub_left_inj.1 h)⟩)
    fun ρ w => (mk_eq_mk_iff.2 ⟨ρ, by
      funext k
      simp [permute, mean, Equiv.sum_comp ρ w.1]⟩).symm

theorem shift_mk (c : ℝ) (μ : Fin m → ℂ) (h : Injective μ) :
    shift c (mk ⟨μ, h⟩) = mk ⟨fun k => μ k - (c : ℂ) * mean μ, fun _ _ e => h (sub_left_inj.1 e)⟩ :=
  rfl

theorem continuous_shift :
    Continuous fun q : I × UnorderedConfigurationSpace (Fin m) ℂ => shift (q.1 : ℝ) q.2 := by
  refine continuous_descend_prod (T := I) (ι := Fin m) (M := ℂ)
    (f := fun (r : I) w => mk ⟨fun k => w.1 k - ((r : ℝ) : ℂ) * mean w.1,
      fun _ _ h => w.2 (sub_left_inj.1 h)⟩) (fun r ρ w => (mk_eq_mk_iff.2 ⟨ρ, by
        funext k
        simp [permute, mean, Equiv.sum_comp ρ w.1]⟩).symm) ?_
  refine continuous_mk.comp (continuous_tuple fun k => ?_)
  have h : ∀ i, Continuous fun q : I × TopCat.configurationSpace (Fin m) ℂ => (q.2.1 i : ℂ) :=
    fun i => (continuous_entry i).comp continuous_snd
  exact (h k).sub ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_finsetSum _ fun i _ => h i).div_const _))

theorem shift_zero (a : UnorderedConfigurationSpace (Fin m) ℂ) : shift 0 a = a := by
  obtain ⟨⟨μ, h⟩, rfl⟩ := mk_surjective a
  simp [shift_mk]

theorem shift_of_sum_eq_zero (c : ℝ) {μ : Fin m → ℂ} {a : UnorderedConfigurationSpace (Fin m) ℂ}
    (h : IsConfigurationOf μ a) (h0 : ∑ k, μ k = 0) : shift c a = a := by
  obtain ⟨hi, rfl⟩ := h
  simp [shift_mk, mean, h0]

variable {a b c : UnorderedConfigurationSpace (Fin m) ℂ}

/-- For every ordering of the first configuration a smooth motion starting there traces a path
homotopic to `p`. -/
def HasSmoothRep (p : Path a b) : Prop :=
  ∀ μ, IsConfigurationOf μ a → ∃ γ q, ContDiff ℝ ∞ γ ∧ γ 0 = μ ∧ IsTraceOf γ q ∧
    (q : Path a b).Homotopic p

theorem HasSmoothRep.of_trace {γ : ℝ → Fin m → ℂ} {p : Path a b} (hγ : ContDiff ℝ ∞ γ)
    (hp : IsTraceOf γ p) : HasSmoothRep p := by
  intro μ ⟨hμ, hμa⟩
  obtain ⟨h0, h0a⟩ := hp.2 0
  rw [p.source] at h0a
  obtain ⟨ρ, hρ⟩ := mk_eq_mk_iff.1 (h0a.symm.trans hμa)
  have hγρ : ContDiff ℝ ∞ fun s k => γ s (ρ k) := contDiff_pi.2 fun k => contDiff_pi.1 hγ (ρ k)
  refine ⟨fun s k => γ s (ρ k), p, hγρ, hρ.symm, ⟨hγρ.continuous.continuousOn, fun s => ?_⟩,
    Path.Homotopic.refl p⟩
  obtain ⟨h, hs⟩ := hp.2 s
  exact ⟨h.comp ρ.injective, hs.trans (mk_eq_mk_iff.2 ⟨ρ, rfl⟩)⟩

theorem HasSmoothRep.congr {p p' : Path a b} (h : HasSmoothRep p) (hh : p.Homotopic p') :
    HasSmoothRep p' := fun μ hμ =>
  let ⟨γ, q, h1, h2, h3, h4⟩ := h μ hμ
  ⟨γ, q, h1, h2, h3, h4.trans hh⟩

theorem HasSmoothRep.symm {p : Path a b} (h : HasSmoothRep p) : HasSmoothRep p.symm := by
  obtain ⟨⟨μ, hμ⟩, hμa⟩ := mk_surjective a
  obtain ⟨γ, q, hγ, -, hq, hh⟩ := h μ ⟨hμ, hμa.symm⟩
  have hγ' : ContDiff ℝ ∞ fun s => γ (1 - s) := hγ.comp (contDiff_const.sub contDiff_id)
  refine HasSmoothRep.congr (p := q.symm)
    (.of_trace hγ' ⟨hγ'.continuous.continuousOn, fun s => ?_⟩) hh.symm₂
  simpa using hq.2 (unitInterval.symm s)

theorem HasSmoothRep.trans {p : Path a b} {p' : Path b c} (h : HasSmoothRep p)
    (h' : HasSmoothRep p') : HasSmoothRep (p.trans p') := by
  intro μ hμ
  obtain ⟨γ, q, hγ, h0, hq, hh⟩ := h μ hμ
  have hb : IsConfigurationOf (γ 1) b := by simpa using hq.2 1
  obtain ⟨γ', q', hγ', h0', hq', hh'⟩ := h' _ hb
  let f : I → I := fun u => ⟨Real.smoothTransition (3 * u / 2),
    Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let g : I → I := fun u => ⟨Real.smoothTransition ((3 * u - 1) / 2),
    Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hf : Continuous f := Continuous.subtype_mk
    (Real.smoothTransition.continuous.comp (by fun_prop)) _
  have hg : Continuous g := Continuous.subtype_mk
    (Real.smoothTransition.continuous.comp (by fun_prop)) _
  have hf0 : f 0 = 0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos (by simp))
  have hf1 : f 1 = 1 := Subtype.ext (Real.smoothTransition.one_of_one_le (by norm_num))
  have hg0 : g 0 = 0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos (by norm_num))
  have hg1 : g 1 = 1 := Subtype.ext (Real.smoothTransition.one_of_one_le (by norm_num))
  have hc : ContDiff ℝ ∞ fun s => γ (Real.smoothTransition (3 * s)) +
      (γ' (Real.smoothTransition (3 * s - 2)) - γ 1) :=
    (hγ.comp (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).add
      ((hγ'.comp (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const)
  refine ⟨_, (q.reparam f hf hf0 hf1).trans (q'.reparam g hg hg0 hg1), hc, ?_,
    ⟨hc.continuous.continuousOn, fun s => ?_⟩, ?_⟩
  · simp [Real.smoothTransition.zero_of_nonpos, h0, h0']
  · rw [Path.trans_apply]
    split_ifs with hs
    · have e : Real.smoothTransition (3 * (s : ℝ) - 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [e, h0', sub_self, add_zero, Path.reparam, Path.coe_mk_mk, comp_apply]
      convert hq.2 _ using 3
      simp [f]
      ring_nf
    · have e : Real.smoothTransition (3 * (s : ℝ)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      simp only [e, add_sub_cancel, Path.reparam, Path.coe_mk_mk, comp_apply]
      convert hq'.2 _ using 3
      simp [g]
      ring_nf
  · exact ((Path.Homotopy.reparam q f hf hf0 hf1).symm.hcomp
      (Path.Homotopy.reparam q' g hg hg0 hg1).symm |> fun F => ⟨F⟩ :
        Path.Homotopic _ _).trans (hh.hcomp hh')

/-- A loop with a smooth representative at a centred configuration is homotopic to the trace of
a smooth loop of centred configurations. -/
theorem HasSmoothRep.exists_centredLoop {μ : Fin m → ℂ} {p : Path a a} (h : HasSmoothRep p)
    (hμ : IsConfigurationOf μ a) (h0 : ∑ k, μ k = 0) :
    ∃ γ q, IsCentredLoop μ γ ∧ IsTraceOf γ q ∧ (q : Path a a).Homotopic p := by
  obtain ⟨γ, q, hγ, hγ0, hq, hh⟩ := h μ hμ
  have ha : ∀ r, shift r a = a := fun r => shift_of_sum_eq_zero r hμ h0
  let q' : Path a a :=
    { toFun := fun s => shift 1 (q s)
      continuous_toFun := continuous_shift.comp
        ((continuous_const (y := (1 : I))).prodMk q.continuous)
      source' := by simp [ha]
      target' := by simp [ha] }
  have hF : q.Homotopic q' := ⟨{
    toFun := fun x => shift (x.1 : ℝ) (q x.2)
    continuous_toFun := continuous_shift.comp (continuous_fst.prodMk
      (q.continuous.comp continuous_snd))
    map_zero_left := fun s => by simp [shift_zero]
    map_one_left := fun s => by simp [q']
    prop' := fun r s hs => by rcases hs with rfl | rfl <;> simp [ha] }⟩
  have hc : ContDiff ℝ ∞ fun s k => γ s k - mean (γ s) := contDiff_pi.2 fun k =>
    (contDiff_pi.1 hγ k).sub ((ContDiff.sum fun i _ => contDiff_pi.1 hγ i).div_const _)
  have hq' : IsTraceOf (fun s k => γ s k - mean (γ s)) q' :=
    ⟨hc.continuous.continuousOn, fun s => by
      obtain ⟨hs, hsq⟩ := hq.2 s
      refine ⟨fun _ _ e => hs (sub_left_inj.1 e), ?_⟩
      show shift 1 (q s) = _
      rw [hsq]
      simp [shift_mk]⟩
  refine ⟨_, q', ⟨hc, ?_, ?_, fun s hs => ?_⟩, hq', hF.symm.trans hh⟩
  · simp [hγ0, mean, h0]
  · obtain ⟨hi, rfl⟩ := hμ
    obtain ⟨_, e⟩ := hq'.2 1
    rw [q'.target] at e
    obtain ⟨ρ, hρ⟩ := mk_eq_mk_iff.1 e
    exact (congrArg range hρ).trans (ρ.surjective.range_comp μ)
  · obtain ⟨hi, -⟩ := hq'.2 ⟨s, hs⟩
    refine ⟨hi, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      simp [mean, Finset.sum_sub_distrib]
      field_simp
      ring

theorem contDiff_halfTwistPoints (j : Fin (m - 1)) :
    ContDiff ℝ ∞ fun s : ℝ => halfTwistPoints j s := by
  refine contDiff_pi.2 fun k => ?_
  have h : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (Real.pi * s * Complex.I) :=
    Complex.contDiff_exp.comp
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)
  unfold halfTwistPoints
  split_ifs
  · exact contDiff_const.sub (contDiff_const.mul h)
  · exact contDiff_const.add (contDiff_const.mul h)
  · exact contDiff_const

theorem hasSmoothRep_wordLoop (w : List (Fin (m - 1) × Bool)) : HasSmoothRep (wordLoop w) := by
  induction w with
  | nil =>
    exact .of_trace (γ := fun _ => (orderedBase m).1) contDiff_const
      ⟨continuousOn_const, fun _ => ⟨(orderedBase m).2, rfl⟩⟩
  | cons x w ih =>
    obtain ⟨j, b⟩ := x
    refine ih.trans ?_
    have h : HasSmoothRep (halfTwistLoop j) := .of_trace (contDiff_halfTwistPoints j)
      ⟨(contDiff_halfTwistPoints j).continuous.continuousOn,
        fun s => ⟨halfTwistPoints_injective j s, rfl⟩⟩
    split_ifs
    · exact h.symm
    · exact h

theorem segment_injective {t : Fin m → ℝ} (ht : StrictMono t) (s : I) :
    Injective fun k => (1 - (s.1 : ℂ)) * t k + (s.1 : ℂ) * (k.val + 1) := by
  have hm : StrictMono fun k : Fin m => (1 - s.1) * t k + s.1 * ((k.val : ℝ) + 1) := by
    intro k l hkl
    have h1 := ht hkl
    have h2 : (k.val : ℝ) < l.val := Nat.cast_lt.2 hkl
    rcases s.2.1.lt_or_eq with hs | hs
    · have h3 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 s.2.2)
      have h4 := mul_lt_mul_of_pos_left (add_lt_add_right h2 1) hs
      simp only
      linarith
    · simpa [← hs] using h1
  exact fun k l h => hm.injective (Complex.ofReal_injective (by push_cast; exact h))

/-- The segment from the configuration of `t` to the points `1, …, m`. -/
def segmentPath {t : Fin m → ℝ} (ht : StrictMono t) :
    Path (mk ⟨fun k => (t k : ℂ), Complex.ofReal_injective.comp ht.injective⟩) (planeBase m) where
  toFun s := mk ⟨_, segment_injective ht s⟩
  continuous_toFun := continuous_mk.comp
    (continuous_tuple fun k => by
      show Continuous fun x : I =>
        (1 - ((x : ℝ) : ℂ)) * t k + ((x : ℝ) : ℂ) * ((k.val : ℂ) + 1)
      fun_prop)
  source' := congrArg mk (Subtype.ext (funext fun k => by simp))
  target' := congrArg mk (Subtype.ext (funext fun k => by simp [orderedBase, slot]))

/-- At increasing real points with sum zero every braid has a loop. -/
theorem exists_isBraidLoop {t : Fin m → ℝ} (ht : StrictMono t) (h0 : ∑ k, t k = 0)
    (β : BraidGroup m) : ∃ γ, IsBraidLoop t β γ := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ β
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  have hc : ContDiff ℝ ∞ fun (s : ℝ) (k : Fin m) => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1) :=
    contDiff_pi.2 fun k => ((contDiff_const.sub Complex.ofRealCLM.contDiff).mul
      contDiff_const).add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hs : IsTraceOf (fun s k => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1)) (segmentPath ht) :=
    ⟨hc.continuous.continuousOn, fun s => ⟨segment_injective ht s, rfl⟩⟩
  have hseg : HasSmoothRep (segmentPath ht) := .of_trace hc hs
  obtain ⟨γ, q, hγ, hq, hh⟩ := ((hseg.trans (hasSmoothRep_wordLoop w)).trans
    hseg.symm).exists_centredLoop (μ := fun k => (t k : ℂ))
    ⟨Complex.ofReal_injective.comp ht.injective, rfl⟩ (by exact_mod_cast h0)
  exact ⟨γ, hγ, _, q, segmentPath ht, w, hq, hs, rfl, hh⟩

end SymplecticKhovanov.BraidLoops
