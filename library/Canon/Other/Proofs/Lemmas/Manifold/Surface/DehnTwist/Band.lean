import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Manifold.Surface.AnnularBand
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Twists along embedded bands

A band (`Canon.IsAnnularBand`) is an embedding of the open annulus in a surface, read on the strip
over it. The twist along a band shifts the first variable by an integer multiple of a step
function of the second one and fixes everything outside the band. The twist is smooth, also in
families of bands.

## Main results

* `Canon.Band.twist_add`: the twists along a band compose by adding the numbers of turns.
* `Canon.Band.contMDiff_twist_family`: the twists along a smooth family of bands form a smooth
  family.
* `Canon.Band.comp_twist`: a diffeomorphism carries the twist along a band to the twist along the
  image band.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

namespace Band

/-- The step from `0` below `-1/2` to `1` above `1/2`, by which a band is twisted. -/
def step (s : ℝ) : ℝ := Real.smoothTransition (s + 1 / 2)

/-- The step is smooth. -/
lemma contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

/-- Beyond `±1/2` the step is an integer. -/
lemma exists_step_eq {s : ℝ} (h : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) : ∃ m : ℤ, step s = m := by
  rcases lt_or_ge s (-(1 / 2)) with h' | h'
  · exact ⟨0, by rw [step, Real.smoothTransition.zero_of_nonpos (by linarith)]; simp⟩
  · refine ⟨1, ?_⟩
    have : 1 / 2 < s := not_le.1 fun hs => h ⟨h', hs⟩
    rw [step, Real.smoothTransition.one_of_one_le (by linarith)]; simp

/-- The step is odd about one half. -/
lemma step_neg (s : ℝ) : step (-s) = 1 - step s := by
  have h := (Real.smoothTransition.pos_denom (s + 1 / 2)).ne'
  have e : 1 - (-s + 1 / 2) = s + 1 / 2 := by ring
  have e' : 1 - (s + 1 / 2) = -s + 1 / 2 := by ring
  simp only [step, Real.smoothTransition, e, e'] at h ⊢
  rw [eq_sub_iff_add_eq, add_comm (expNegInvGlue (-s + 1 / 2)), ← add_div,
    add_comm (expNegInvGlue (-s + 1 / 2)), div_self h]

/-- The model twist by `n` turns of the strip over the annulus. -/
def shear (n : ℤ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + n * step q.2, q.2)

/-- The model twists compose by adding the numbers of turns. -/
lemma shear_add (m n : ℤ) (q : ℝ × ℝ) : shear (m + n) q = shear m (shear n q) := by
  simp [shear]; ring

/-- The model twist is smooth. -/
lemma contDiff_shear (n : ℤ) : ContDiff ℝ ∞ (shear n) :=
  (contDiff_fst.add (contDiff_const.mul (contDiff_step.comp contDiff_snd))).prodMk contDiff_snd

end Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace IsAnnularBand

variable {e : ℝ × ℝ → M}

/-- Shifting the first variable by an integer does not move the points of a band. -/
lemma apply_add_int (he : IsAnnularBand I e) (x s : ℝ) (m : ℤ) : e (x + m, s) = e (x, s) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, he.periodic, ih]
  | pred k ih =>
    rw [← ih, ← he.periodic (x + ((-(k : ℤ) - 1 : ℤ)))]
    congr 2
    push_cast
    ring

/-- A function on the strip that has the period of a band factors through it. -/
lemma factorsThrough (he : IsAnnularBand I e) {α : Type*} {g : ℝ × ℝ → α}
    (hg : ∀ x s, ∀ m : ℤ, g (x + m, s) = g (x, s)) : FactorsThrough g e := fun p q h => by
  obtain ⟨h₂, m, h₁⟩ := he.injective_mod p q h
  rw [show q = (p.1 + m, p.2) from Prod.ext h₁ h₂.symm, hg]

variable [I.Boundaryless]

/-- A band is a local diffeomorphism. -/
theorem isLocalDiffeomorph (he : IsAnnularBand I e) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ e := fun p => by
  refine isLocalDiffeomorphAt_of_injOn
    (isOpen_Ioo.preimage continuous_fst : IsOpen
      {q : ℝ × ℝ | q.1 ∈ Ioo (p.1 - 1 / 2) (p.1 + 1 / 2)})
    he.contMDiff.contMDiffOn (fun q hq q' hq' h => ?_) (fun q _ => he.bijective_mfderiv q)
    ⟨by linarith, by linarith⟩
  obtain ⟨h₂, m, hm⟩ := he.injective_mod q q' h
  have hm' : |(m : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hq.1, hq.2, hq'.1, hq'.2]
  have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm')
  refine Prod.ext ?_ h₂
  rw [hm, this, Int.cast_zero, add_zero]

end IsAnnularBand

namespace Band

variable {e : ℝ × ℝ → M} {n : ℤ}

/-- The twist by `n` turns along a band, the identity outside it. -/
def twist (e : ℝ × ℝ → M) (n : ℤ) : M → M := extend e (e ∘ shear n) id

/-- The twist read in the band is the model twist. -/
lemma twist_apply (he : IsAnnularBand I e) (n : ℤ) (q : ℝ × ℝ) : twist e n (e q) = e (shear n q) :=
  (he.factorsThrough (g := e ∘ shear n) fun x s m => by
    show e (x + m + n * step s, s) = e (x + n * step s, s)
    rw [add_right_comm, he.apply_add_int]).extend_apply _ q

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The twist fixes every point outside the band. -/
lemma twist_of_notMem {x : M} (hx : x ∉ range e) (n : ℤ) : twist e n x = x :=
  extend_apply' _ _ _ hx

/-- The twists along a band compose by adding the numbers of turns. -/
lemma twist_add (he : IsAnnularBand I e) (m n : ℤ) (x : M) :
    twist e (m + n) x = twist e m (twist e n x) := by
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    simp only [twist_apply he, shear_add]
  · simp only [twist_of_notMem hx]

/-- The twist by no turns is the identity. -/
lemma twist_zero (he : IsAnnularBand I e) (x : M) : twist e 0 x = x := by
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    simp [twist_apply he, shear]
  · exact twist_of_notMem hx 0

/-- Points of the band beyond height one half are fixed by the twist. -/
lemma twist_apply_of_notMem_Icc (he : IsAnnularBand I e) (n : ℤ) {q : ℝ × ℝ}
    (hq : q.2 ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) : twist e n (e q) = e q := by
  obtain ⟨m, hm⟩ := exists_step_eq hq
  rw [twist_apply he, shear, hm, ← Int.cast_mul, he.apply_add_int]

/-- A map injective on all of `M` carries the twist along a band to the twist along its image. -/
lemma comp_twist {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {φ : M → N}
    (hφ : Bijective φ) (he : IsAnnularBand I e) (he' : IsAnnularBand I (φ ∘ e)) (n : ℤ) (x : M) :
    φ (twist e n x) = twist (φ ∘ e) n (φ x) := by
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    rw [twist_apply he, ← comp_apply (f := φ), ← comp_apply (f := φ) (x := q), twist_apply he']
  · rw [twist_of_notMem hx, twist_of_notMem]
    rintro ⟨q, hq⟩
    exact hx ⟨q, hφ.1 hq⟩

/-- Turning a band by half a turn, which reverses the core, does not change the twist. -/
lemma twist_comp_neg (he : IsAnnularBand I e) (he' : IsAnnularBand I fun q => e (-q)) (n : ℤ) :
    twist (fun q => e (-q)) n = twist e n := funext fun x => by
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    have h := twist_apply he' n (-q)
    simp only [neg_neg] at h
    rw [h, twist_apply he]
    simp only [shear, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, neg_neg, step_neg]
    rw [show -(-q.1 + n * (1 - step q.2)) = q.1 + n * step q.2 + ((-n : ℤ) : ℝ) by
      push_cast; ring, he.apply_add_int]
  · rw [twist_of_notMem hx, twist_of_notMem]
    rintro ⟨q, hq⟩
    exact hx ⟨_, hq⟩

section Smooth

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] {e : ℝ → ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Near each point the graph of a family of bands is injective. -/
lemma injOn_graph (he : ∀ t, IsAnnularBand I (e t)) (a : ℝ) :
    InjOn (fun p : ℝ × (ℝ × ℝ) => (p.1, e p.1 p.2))
      {p | p.2.1 ∈ Ioo (a - 1 / 2) (a + 1 / 2)} := by
  rintro ⟨t, p⟩ hp ⟨t', p'⟩ hp' h
  obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
  obtain ⟨h₂, m, h₁⟩ := (he t).injective_mod p p' h'
  have hp₁ : p.1 ∈ Ioo (a - 1 / 2) (a + 1 / 2) := hp
  have hp₁' : p'.1 ∈ Ioo (a - 1 / 2) (a + 1 / 2) := hp'
  obtain rfl : m = 0 := by
    have h1 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [hp₁.2, hp₁'.1], by
      linarith [hp₁.1, hp₁'.2]⟩
    have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  simp only [Int.cast_zero, add_zero] at h₁
  exact Prod.ext rfl (Prod.ext h₁.symm h₂)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The graph of a smooth family of bands has bijective differentials. -/
lemma bijective_mfderiv_graph (hs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I ∞ fun p : ℝ × (ℝ × ℝ) =>
    e p.1 p.2) (he : ∀ t, IsAnnularBand I (e t)) (p : ℝ × (ℝ × ℝ)) :
    Bijective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ).prod I)
      (fun p : ℝ × (ℝ × ℝ) => (p.1, e p.1 p.2)) p) := by
  have hd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I (fun p : ℝ × (ℝ × ℝ) => e p.1 p.2) p :=
    hs.mdifferentiableAt (by simp)
  rw [mfderiv_prodMk mdifferentiableAt_fst hd]
  let T : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × E :=
    (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) Prod.fst p).prod
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I (fun p : ℝ × (ℝ × ℝ) => e p.1 p.2) p)
  have happ : ∀ v : ℝ × (ℝ × ℝ), T v = (v.1,
      mfderiv 𝓘(ℝ) I (fun t => e t p.2) p.1 v.1 +
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (e p.1) p.2 v.2) := fun v => by
    refine Prod.ext ?_ (mfderiv_prod_eq_add_apply hd)
    show mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) Prod.fst p v = v.1
    rw [mfderiv_fst]
    rfl
  show Bijective T
  have hb := (he p.1).bijective_mfderiv p.2
  refine ⟨(injective_iff_map_eq_zero T).2 fun v hv => ?_, fun w => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((happ v).symm.trans hv)
    have h₁' : v.1 = 0 := h₁
    refine Prod.ext h₁' (hb.1 ?_)
    rw [h₁'] at h₂
    refine Eq.trans ?_ (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I (e p.1) p.2)).symm
    exact (zero_add _).symm.trans ((congrArg (· + mfderiv 𝓘(ℝ, ℝ × ℝ) I (e p.1) p.2 v.2)
      (ContinuousLinearMap.map_zero _).symm).trans h₂)
  · let u : E := mfderiv 𝓘(ℝ) I (fun t => e t p.2) p.1 w.1
    obtain ⟨v₂, hv₂⟩ := hb.2 (w.2 - u)
    refine ⟨(w.1, v₂), (happ _).trans (Prod.ext rfl ?_)⟩
    show mfderiv 𝓘(ℝ) I (fun t => e t p.2) p.1 w.1 + mfderiv 𝓘(ℝ, ℝ × ℝ) I (e p.1) p.2 v₂ = w.2
    rw [hv₂]
    exact add_sub_cancel u w.2

variable (hs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I ∞ fun p : ℝ × (ℝ × ℝ) => e p.1 p.2)
  (he : ∀ t, IsAnnularBand I (e t))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include hs he in
/-- The graph of a smooth family of bands is a local diffeomorphism. -/
lemma isLocalDiffeomorphAt_graph (p : ℝ × (ℝ × ℝ)) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × (ℝ × ℝ) => (p.1, e p.1 p.2)) p :=
  isLocalDiffeomorphAt_of_injOn
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
    (contMDiff_fst.prodMk hs).contMDiffOn (injOn_graph he p.2.1)
    (fun q _ => bijective_mfderiv_graph hs he q)
      (show p.2.1 ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)

variable [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include hs he in
/-- The twists along a smooth family of bands form a smooth family. -/
theorem contMDiff_twist_family (n : ℤ) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => twist (e p.1) n p.2 := by
  rintro ⟨t, x⟩
  by_cases hx : x ∈ range (e t)
  · obtain ⟨q, rfl⟩ := hx
    refine ((isLocalDiffeomorphAt_graph hs he (t, q)).contMDiffAt_comp_iff_o).1 ?_
    have : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I ∞ fun p : ℝ × (ℝ × ℝ) => e p.1 (shear n p.2) :=
      hs.comp (contMDiff_fst.prodMk ((contDiff_shear n).contMDiff.comp contMDiff_snd))
    exact this.contMDiffAt.congr_of_eventuallyEq
      (.of_forall fun p => twist_apply (he p.1) n p.2)
  · set C := Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)
    have : CompactSpace C := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    have hcl : IsClosed ((fun q : (ℝ × M) × C => q.1) '' {q | e q.1.1 q.2 = q.1.2}) :=
      isClosedMap_fst_of_compactSpace _ <| isClosed_eq
        (hs.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
        (continuous_snd.comp continuous_fst)
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds (x := (t, x))
      (fun ⟨⟨_, c⟩, hc, h⟩ => hx ⟨c, by cases h; exact hc⟩)] with ⟨t', y⟩ hy
    by_cases hyr : y ∈ range (e t')
    · obtain ⟨⟨u, s⟩, rfl⟩ := hyr
      refine twist_apply_of_notMem_Icc (he t') n fun hmem => hy ?_
      refine ⟨((t', e t' (u, s)), ⟨(Int.fract u, s),
        ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hmem⟩⟩), ?_, rfl⟩
      show e t' (Int.fract u, s) = e t' (u, s)
      rw [← (he t').apply_add_int (Int.fract u) s ⌊u⌋, Int.fract_add_floor]
    · exact twist_of_notMem hyr n

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] hs he in
/-- The twist along a band is smooth. -/
theorem contMDiff_twist {e : ℝ × ℝ → M} (he : IsAnnularBand I e) (n : ℤ) :
    ContMDiff I I ∞ (twist e n) :=
  (contMDiff_twist_family (e := fun _ => e) (he.contMDiff.comp contMDiff_snd) (fun _ => he) n).comp
    (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)

end Smooth

end Band

end Canon
