/-
A knot of a crossingless link is moved to a height of its own.
-/
import Canon.Skein.RogerYang.Simple
import Canon.Lemmas.Skein.RogerYang.Span.Disc.Knot
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lifting one knot of a crossingless link

In a crossingless link the shadows of different components are disjoint off the punctures, so one
knot may be moved vertically to any height, and its band made to rise with unit speed.

## Main statements

* `Skein.RogerYang.Disc.IsCrossingless.core_regular`: the shadow of a knot is a regular loop and
  its band is transverse to the surface.
* `Skein.RogerYang.Disc.IsCrossingless.exists_lift`: the knot at a prescribed height.
-/

open scoped Manifold ContDiff
open Set Function Topology Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Disc

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- A band over a regular loop whose height changes across the band has injective differential. -/
theorem injective_mfderiv_graphBand {γ : ℝ → Sbar} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ)
    (himm : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ p.1 (1 : ℝ) ≠ 0) (hgt : fderiv ℝ g p (0, 1) ≠ 0) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun q => (γ q.1, g q)) p) := by
  have hg' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g p := hg.contMDiff.mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) p :=
    contDiff_fst.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ p.1 := hγ.mdifferentiableAt (by simp)
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => γ q.1) p =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    rw [show (fun q : ℝ × ℝ => γ q.1) = γ ∘ Prod.fst from rfl, mfderiv_comp p hγ' hfst,
      mfderiv_eq_fderiv, fderiv_fst]
    rfl
  have hd := mfderiv_prodMk (f := fun q : ℝ × ℝ => γ q.1) (g := g) (hγ'.comp p hfst) hg'
  rw [h1, mfderiv_eq_fderiv] at hd
  rw [hd]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ p.1 v.1 = 0 at hv1
  change fderiv ℝ g p v = 0 at hv2
  have hv1' : v.1 = 0 := by
    by_contra h0
    refine himm ((smul_eq_zero.1 ?_).resolve_left h0)
    refine (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ p.1) v.1 (1 : ℝ)).symm.trans ?_
    exact (congrArg (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ p.1 r) (mul_one v.1)).trans hv1
  have hv' : (v : ℝ × ℝ) = v.2 • ((0 : ℝ), (1 : ℝ)) :=
    Prod.ext (hv1'.trans (mul_zero v.2).symm) (mul_one v.2).symm
  rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at hv2
  exact Prod.ext hv1' (hv2.resolve_right hgt)

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {k m : ℕ}
  {c : Fin (k + 1) → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ} {L : Link V}

/-- A point of another component of a crossingless link does not lie over the shadow of a knot. -/
theorem IsCrossingless.fst_ne (h : L.IsCrossingless c a) (i : Fin (k + 1)) {p : Sbar × ℝ}
    (hp : p ∈ bandSystemSet (fun j => c (i.succAbove j)) a) (x : ℝ) :
    p.1 ≠ (c i (x, 0)).1 := by
  obtain ⟨hP, -, hvc, hva, hinj⟩ := h
  obtain ⟨⟨-, -, -, b4, -⟩, hV, -, -, -, -, -, -, h9⟩ := hP
  have hnV : (c i (x, 0)).1 ∉ V := hV _ ⟨i, x, 0, by simp, rfl⟩
  intro e
  rcases hp with ⟨j, y, t, ht, rfl⟩ | hp
  · have e' : (c (i.succAbove j) (y, 0)).1 = (c i (x, 0)).1 := (hvc _ y t ht).symm.trans e
    have := hinj _ (Or.inl (mem_iUnion.2 ⟨i.succAbove j, y, rfl⟩)) _
      (Or.inl (mem_iUnion.2 ⟨i, x, rfl⟩)) e' (e' ▸ hnV)
    exact Fin.succAbove_ne i j (b4 _ _ y 0 x 0 (by simp) (by simp) this).1
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    have e' : (a j (q.1, 0)).1 = (c i (x, 0)).1 := (hva j q hq).symm.trans e
    have := hinj _ (Or.inr (mem_iUnion.2 ⟨j, q.1, hq.1, rfl⟩)) _
      (Or.inl (mem_iUnion.2 ⟨i, x, rfl⟩)) e' (e' ▸ hnV)
    exact disjoint_left.1 h9 ⟨i, x, 0, by simp, this.symm⟩
      (mem_iUnion.2 ⟨j, (q.1, 0), ⟨hq.1, by simp⟩, rfl⟩)

/-- The shadow of a knot of a crossingless link is a simple loop: two parameters over one point
differ by an integer. -/
theorem IsCrossingless.core_injective (h : L.IsCrossingless c a) (i : Fin (k + 1)) {x y : ℝ}
    (e : (c i (x, 0)).1 = (c i (y, 0)).1) : ∃ l : ℤ, y = x + l := by
  obtain ⟨hP, -, -, -, hinj⟩ := h
  exact (hP.1.2.2.2.1 i i x 0 y 0 (by simp) (by simp)
    (hinj _ (Or.inl (mem_iUnion.2 ⟨i, x, rfl⟩)) _ (Or.inl (mem_iUnion.2 ⟨i, y, rfl⟩)) e
      (hP.2.1 _ ⟨i, x, 0, by simp, rfl⟩))).2.2

/-- The shadow of a knot of a crossingless link is regular, and the height of its band changes
across the band. -/
theorem IsCrossingless.core_regular (h : L.IsCrossingless c a) (i : Fin (k + 1)) :
    (∀ x, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun x => (c i (x, 0)).1) x (1 : ℝ) ≠ 0) ∧
      ∀ x t, |t| ≤ 1 → fderiv ℝ (fun q => (c i q).2) (x, t) (0, 1) ≠ 0 := by
  obtain ⟨hP, -, hvc, -, -⟩ := h
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q => (c i q).1 := contMDiff_fst.comp (hP.1.1 i)
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun q => (c i q).2 := contMDiff_snd.comp (hP.1.1 i)
  -- across the band the surface point stands still
  have hzero : ∀ x t, |t| ≤ 1 →
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => (c i q).1) (x, t) ((0 : ℝ), (1 : ℝ)) = 0 := by
    intro x t ht
    have htI : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
    have hl : ContDiff ℝ ∞ fun s : ℝ => (x, s) := contDiff_const.prodMk contDiff_id
    have h1 := ((hs.mdifferentiableAt (by simp) (x := (x, t))).hasMFDerivAt).comp t
      ((hl.contMDiff.mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt)
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) ((fun q => (c i q).1) ∘ fun s : ℝ => (x, s))
        (Icc (-1) 1) t 0 :=
      (hasMFDerivWithinAt_const ((c i (x, 0)).1) _ t).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs' => hvc i x s (abs_le.2 hs')) (hvc i x t ht)
    have h3 := (uniqueDiffOn_Icc (by norm_num) t htI).uniqueMDiffWithinAt.eq
      h1.hasMFDerivWithinAt h2
    have h4 := congrArg (fun f => f (1 : ℝ)) h3
    simp only [mfderiv_eq_fderiv] at h4
    have hfd : fderiv ℝ (fun s : ℝ => (x, s)) t (1 : ℝ) = ((0 : ℝ), (1 : ℝ)) := by
      rw [show fderiv ℝ (fun s : ℝ => (x, s)) t = _ from
        ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).fderiv]
      simp
    exact (congrArg _ hfd).symm.trans h4
  have hd : ∀ x t v, mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c i) (x, t) v =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => (c i q).1) (x, t) v,
        fderiv ℝ (fun q => (c i q).2) (x, t) v) := fun x t v => by
    have := mfderiv_prodMk (hs.mdifferentiableAt (by simp) (x := (x, t)))
      (hg.mdifferentiableAt (by simp) (x := (x, t)))
    rw [mfderiv_eq_fderiv] at this
    exact DFunLike.congr_fun this v
  have hgt : ∀ x t, |t| ≤ 1 → fderiv ℝ (fun q => (c i q).2) (x, t) (0, 1) ≠ 0 := by
    intro x t ht e
    have := hP.1.2.2.1 i x t ht (a₁ := ((0 : ℝ), (1 : ℝ))) (a₂ := 0)
      ((hd x t _).trans ((Prod.ext (hzero x t ht) e).trans (map_zero _).symm))
    exact one_ne_zero (congrArg Prod.snd this)
  refine ⟨fun x e => ?_, hgt⟩
  set g := fderiv ℝ (fun q => (c i q).2) (x, 0)
  have hgt0 := hgt x 0 (by simp)
  have hl : ContDiff ℝ ∞ fun s : ℝ => (s, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have he : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => (c i q).1) (x, 0) ((1 : ℝ), (0 : ℝ)) = 0 := by
    rw [show (fun x => (c i (x, 0)).1) = (fun q => (c i q).1) ∘ fun s : ℝ => (s, (0 : ℝ)) from rfl,
      mfderiv_comp x (hs.mdifferentiableAt (by simp))
        (hl.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv] at e
    have hfd : fderiv ℝ (fun s : ℝ => (s, (0 : ℝ))) x (1 : ℝ) = ((1 : ℝ), (0 : ℝ)) := by
      rw [show fderiv ℝ (fun s : ℝ => (s, (0 : ℝ))) x = _ from
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x)).fderiv]
      simp
    exact (congrArg _ hfd).symm.trans e
  set v : ℝ × ℝ := ((1 : ℝ), (0 : ℝ)) + (-(g (1, 0) / g (0, 1))) • ((0 : ℝ), (1 : ℝ)) with hv
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => (c i q).1) (x, 0) v = 0 := by
    rw [hv]
    refine ((map_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) he ((map_smul _ _ _).trans
      (congrArg (_ • ·) (hzero x 0 (by simp))))).trans ?_
    simp
  have h2 : g v = 0 := by
    rw [hv, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hgt0, add_neg_cancel]
  have := hP.1.2.2.1 i x 0 (by simp) (a₁ := v) (a₂ := 0)
    ((hd x 0 _).trans ((Prod.ext h1 h2).trans (map_zero _).symm))
  have h0 := congrArg Prod.fst this
  simp [hv] at h0
  exact one_ne_zero h0

/-- **A knot of a crossingless link is lifted** to any height: its band then rises or falls with
unit speed over the shadow of the knot, and the link is isotopic to the given one. -/
theorem IsCrossingless.exists_lift (h : L.IsCrossingless c a) (i : Fin (k + 1)) (T : ℝ) :
    ∃ (ε : ℝ) (h' : IsLinkParam V (update c i fun q => ((c i (q.1, 0)).1, T + ε * q.2)) a),
      |ε| = 1 ∧ LinkClass.mk (linkOf h') = LinkClass.mk L := by
  obtain ⟨hreg, hgt⟩ := IsCrossingless.core_regular h i
  have hfst : ∀ p ∈ bandSystemSet (fun j => c (i.succAbove j)) a, ∀ x, p.1 ≠ (c i (x, 0)).1 :=
    fun p hp => IsCrossingless.fst_ne h i hp
  have hcinj : ∀ {x y : ℝ}, (c i (x, 0)).1 = (c i (y, 0)).1 → ∃ l : ℤ, y = x + l :=
    fun e => IsCrossingless.core_injective h i e
  obtain ⟨hP, hL, hvc, -, -⟩ := h
  set γ : ℝ → Sbar := fun x => (c i (x, 0)).1 with hγdef
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := (contMDiff_fst.comp (hP.1.1 i)).comp
    (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun x : ℝ => (x, (0 : ℝ))).contMDiff
  set g : ℝ × ℝ → ℝ := fun q => (c i q).2 with hgdef
  have hg : ContDiff ℝ ∞ g := (contMDiff_snd.comp (hP.1.1 i)).contDiff
  -- the band rises everywhere or falls everywhere
  have hcont : Continuous fun q => fderiv ℝ g q (0, 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsign : ∃ ε : ℝ, |ε| = 1 ∧ ∀ x t, |t| ≤ 1 → 0 < ε * fderiv ℝ g (x, t) (0, 1) := by
    have hpre : IsPreconnected (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
      isPreconnected_univ.prod isPreconnected_Icc
    by_cases hall : ∀ x t, |t| ≤ 1 → 0 < fderiv ℝ g (x, t) (0, 1)
    · exact ⟨1, by simp, fun x t ht => by simpa using hall x t ht⟩
    · push Not at hall
      obtain ⟨x₀, t₀, ht₀, hle⟩ := hall
      refine ⟨-1, by simp, fun x t ht => ?_⟩
      by_contra hn
      obtain ⟨⟨x', t'⟩, hp, h0⟩ := hpre.intermediate_value (a := (x₀, t₀)) (b := (x, t))
        ⟨trivial, abs_le.1 ht₀⟩ ⟨trivial, abs_le.1 ht⟩ hcont.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, by linarith⟩)
      exact hgt x' t' (abs_le.2 hp.2) h0
  obtain ⟨ε, hε, hpos⟩ := hsign
  have hεsq : ε * ε = 1 := by rw [← abs_mul_abs_self ε, hε, one_mul]
  set G : ℝ → ℝ × ℝ → ℝ := fun u q => (1 - u) * g q + u * (T + ε * q.2) with hG
  have hGs : ∀ u, ContDiff ℝ ∞ (G u) := fun u =>
    (contDiff_const.mul hg).add (contDiff_const.mul (contDiff_const.add
      (contDiff_const.mul contDiff_snd)))
  have hGd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x t, |t| ≤ 1 → 0 < ε * fderiv ℝ (G u) (x, t) (0, 1) := by
    intro u hu x t ht
    have hd : HasFDerivAt (G u) ((1 - u) • fderiv ℝ g (x, t) +
        u • (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, t) :=
      (((hg.differentiable (by simp)) (x, t)).hasFDerivAt.const_mul (1 - u)).add
        (((hasFDerivAt_snd.const_mul ε).const_add T).const_mul u)
    rw [hd.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_snd', mul_one]
    rcases hu.2.lt_or_eq with h1 | rfl
    · nlinarith [mul_pos (sub_pos.2 h1) (hpos x t ht), mul_nonneg hu.1 (mul_self_nonneg ε)]
    · nlinarith
  have hband : ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => fun q => (γ q.1, G u q) := by
    intro u hu
    refine ⟨fun _ => (hγ.comp contDiff_fst.contMDiff).prodMk (hGs u).contMDiff,
      fun _ s t => ?_, fun _ s t ht => injective_mfderiv_graphBand hγ (hGs u) _ (hreg s)
        fun e => (hGd u hu s t ht).ne' (by rw [e, mul_zero]),
      fun p q s t s' t' ht ht' e => ?_, fun _ s t ht => BoundarylessManifold.isInteriorPoint⟩
    · simp only [γ, G, g, hP.1.2.1]
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨l, rfl⟩ := hcinj e1
      refine ⟨Subsingleton.elim _ _, ?_, l, rfl⟩
      have e3 : G u (s, t) = G u (s, t') := by
        refine e2.trans ?_
        have hper : Periodic (fun s => g (s, t')) 1 := fun s => by simp only [g, hP.1.2.1]
        simp only [G]
        rw [show g (s + l, t') = g (s, t') by simpa using hper.int_mul l s]
      have hmono : StrictMonoOn (fun τ => ε * G u (s, τ)) (Icc (-1) 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (continuous_const.mul ((hGs u).continuous.comp
            (continuous_const.prodMk continuous_id))).continuousOn fun τ hτ => ?_
        rw [interior_Icc] at hτ
        have hl : HasDerivAt (fun τ : ℝ => (s, τ)) ((0 : ℝ), (1 : ℝ)) τ :=
          (hasDerivAt_const τ s).prodMk (hasDerivAt_id τ)
        have := (((hGs u).differentiable (by simp)) (s, τ)).hasFDerivAt.comp_hasDerivAt τ hl
        rw [show (fun τ => ε * G u (s, τ)) = fun τ => ε * (G u ∘ fun τ => (s, τ)) τ from rfl,
          (this.const_mul ε).deriv]
        exact hGd u hu s τ (abs_le.2 ⟨hτ.1.le, hτ.2.le⟩)
      exact hmono.injOn (abs_le.1 ht) (abs_le.1 ht') (congrArg (ε * ·) e3)
  obtain ⟨h', he⟩ := mk_eq_of_knotFamily hP hL i (𝒞 := fun u q => (γ q.1, G u q))
    (((hγ.comp (contDiff_fst.comp contDiff_snd).contMDiff).prodMk
      (((contDiff_const.sub contDiff_fst).mul (hg.comp contDiff_snd)).add
        (contDiff_fst.mul (contDiff_const.add (contDiff_const.mul
          (contDiff_snd.comp contDiff_snd))))).contMDiff))
    (fun s t ht => Prod.ext (hvc i s t ht).symm (by simp [G, g])) hband
    (fun u _ p ⟨_, s, t, _, e⟩ => by
      have hmem : c i (s, 0) ∈ bandSet c := ⟨i, s, 0, by simp, rfl⟩
      rw [← e]
      exact hP.2.1 (c i (s, 0)) hmem)
    (fun u _ => disjoint_left.2 fun p ⟨_, s, t, _, e⟩ hp => hfst p hp s (e ▸ rfl))
  have hfun : (fun q : ℝ × ℝ => (γ q.1, G 1 q)) =
      fun q => ((c i (q.1, 0)).1, T + ε * q.2) := funext fun q => Prod.ext rfl (by simp [G])
  refine ⟨ε, hfun ▸ h', hε, ?_⟩
  rw [← he]
  exact congrArg LinkClass.mk (Subtype.ext (by simp only [linkOf, hfun]))

end Skein.RogerYang.Disc
