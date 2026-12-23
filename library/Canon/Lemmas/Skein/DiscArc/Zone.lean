/-
Ruled bands over arcs of the plane.
-/
import Canon.Lemmas.Skein.DiscArc.Cutoff
import Canon.Lemmas.Skein.DiscArc.PlanarBand
import Canon.Lemmas.Skein.HalfPlaneBand
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Ruled bands over arcs of the plane

The isotopies of arcs of the disc are made of *ruled bands*: over the point `γ t` of an arc of
the plane, at the height `σ t`, the band carries a short segment, which is vertical where the
tilt `β t` vanishes and horizontal, in the direction `N t`, where `β t = 1`.

## Main definitions and statements

* `Skein.DiscArc.ruledFst γ N β ε`, `Skein.DiscArc.ruledSnd β σ ε`: the plane coordinates
  `γ t + ε s β(t) N(t)` and the height `σ t + ε s (1 - β(t))` of the ruled band.
* `Skein.DiscArc.InjOver`, `Skein.DiscArc.ImmOver`: injectivity and injectivity of the
  differential over a set of parameters `t`.
* `Skein.DiscArc.isPlanarBand_ruled`: a thin ruled band which is injective and immersive over
  three overlapping zones of parameters is a planar band; two points with the same height have
  close parameters, hence lie over one zone.
* `Skein.DiscArc.injOver_ruled_of_inner`, `Skein.DiscArc.immOver_ruled_of_inner`: the zones near
  the ends, where the rulings are orthogonal to a direction along which the arc advances.
* `Skein.DiscArc.injOver_ruled_of_flat`, `Skein.DiscArc.immOver_ruled_of_flat`: the zones where
  the band is horizontal.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set

noncomputable section

namespace Skein.DiscArc

/-! ### Partial derivatives on the rectangle -/

/-- The restriction of a differentiable map of the rectangle to the line along the band through
a point has a derivative, the value of the differential on the first basis vector. -/
theorem hasDerivWithinAt_bandRect_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hf : DifferentiableWithinAt ℝ f bandRect p) :
    HasDerivWithinAt (fun t : ℝ => f (t, p.2)) (fderivWithin ℝ f bandRect p (1, 0))
      (Icc 0 1) p.1 := by
  have hc : HasDerivWithinAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : ℝ)) (Icc 0 1) p.1 :=
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => (t, p.2)) (Icc 0 1) bandRect := fun t ht => ⟨ht, hp.2⟩
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt p.1 hc hm

/-- The restriction of a differentiable map of the rectangle to the line across the band
through a point has a derivative, the value of the differential on the second basis vector. -/
theorem hasDerivWithinAt_bandRect_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hf : DifferentiableWithinAt ℝ f bandRect p) :
    HasDerivWithinAt (fun s : ℝ => f (p.1, s)) (fderivWithin ℝ f bandRect p (0, 1))
      (Icc (-1) 1) p.2 := by
  have hc : HasDerivWithinAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) (Icc (-1) 1) p.2 :=
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
  have hm : MapsTo (fun s : ℝ => (p.1, s)) (Icc (-1) 1) bandRect := fun s hs => ⟨hp.1, hs⟩
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt p.2 hc hm

/-- The derivative within the rectangle of a differentiable map, in terms of the derivatives of
its restrictions to the two lines through the point. -/
theorem fderivWithin_bandRect_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hf : DifferentiableWithinAt ℝ f bandRect p) (v : ℝ × ℝ) :
    fderivWithin ℝ f bandRect p v =
      v.1 • derivWithin (fun t => f (t, p.2)) (Icc 0 1) p.1 +
        v.2 • derivWithin (fun s => f (p.1, s)) (Icc (-1) 1) p.2 := by
  rw [(hasDerivWithinAt_bandRect_fst hp hf).derivWithin (uniqueDiffOn_Icc zero_lt_one p.1 hp.1),
    (hasDerivWithinAt_bandRect_snd hp hf).derivWithin (uniqueDiffOn_Icc (by norm_num) p.2 hp.2),
    ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The derivative within `[0, 1]` of the scalar product of a fixed vector with a curve. -/
theorem derivWithin_inner_left {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ν : EuclideanSpace ℝ (Fin 2)) (hγ : DifferentiableWithinAt ℝ γ (Icc 0 1) t)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t => ⟪ν, γ t⟫_ℝ) (Icc 0 1) t = ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ :=
  ((innerSL ℝ ν).hasFDerivAt.comp_hasDerivWithinAt t hγ.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

/-- A curve advances strictly along a direction on an interval of parameters where its velocity
has a positive component in that direction. -/
theorem strictMonoOn_inner_of_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ν : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hpos : ∀ t ∈ Icc a b, 0 < ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ) :
    StrictMonoOn (fun t => ⟪ν, γ t⟫_ℝ) (Icc a b) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (continuousOn_const.inner (hγ.continuousOn.mono hsub)) fun x hx => ?_
  rw [interior_Icc] at hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hx)
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
  rw [← derivWithin_of_mem_nhds hnhds,
    derivWithin_inner_left ν ((hγ.differentiableOn (by simp)) x hx') hx']
  exact hpos x (Ioo_subset_Icc_self hx)

/-! ### Ruled bands -/

/-- The plane coordinates of the *ruled band* over the arc `γ` with the field of directions `N`,
the tilt `β` and the half-width `ε`: the point `γ t + ε s β(t) N(t)`. -/
def ruledFst (γ N : ℝ → EuclideanSpace ℝ (Fin 2)) (β : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  γ p.1 + (ε * p.2 * β p.1) • N p.1

/-- The height of the ruled band with the tilt `β`, the slope `σ` and the half-width `ε`: the
number `σ t + ε s (1 - β(t))`. -/
def ruledSnd (β : ℝ → ℝ) (σ ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  σ * p.1 + ε * p.2 * (1 - β p.1)

/-- The plane coordinates of a family of ruled bands are smooth in all the variables. -/
theorem contDiffOn_ruledFst_family {Γ N : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {B : ℝ → ℝ → ℝ}
    (hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hN : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => N q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hB : ContDiff ℝ ∞ (fun q : ℝ × ℝ => B q.1 q.2)) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => ruledFst (Γ q.1) (N q.1) (B q.1) ε q.2)
      (Icc 0 1 ×ˢ bandRect) := by
  have hπ : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (Icc 0 1 ×ˢ bandRect)
      (Icc 0 1 ×ˢ Icc 0 1) := fun q hq => ⟨hq.1, hq.2.1⟩
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Γ q.1 q.2.1) (Icc 0 1 ×ˢ bandRect) :=
    hΓ.comp hπ.contDiffOn hmaps
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => N q.1 q.2.1) (Icc 0 1 ×ˢ bandRect) :=
    hN.comp hπ.contDiffOn hmaps
  have h3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => ε * q.2.2 * B q.1 q.2.1) :=
    (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul (hB.comp hπ)
  exact h1.add (h3.contDiffOn.smul h2)

/-- The heights of a family of ruled bands are smooth in all the variables. -/
theorem contDiff_ruledSnd_family {B : ℝ → ℝ → ℝ}
    (hB : ContDiff ℝ ∞ (fun q : ℝ × ℝ => B q.1 q.2)) (σ ε : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => ruledSnd (B q.1) σ ε q.2) := by
  have hπ : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact (contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add
    ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul
      (contDiff_const.sub (hB.comp hπ)))

variable {γ N : ℝ → EuclideanSpace ℝ (Fin 2)} {β : ℝ → ℝ} {σ ε : ℝ}

/-- The plane coordinates of a ruled band are smooth on the rectangle. -/
theorem contDiffOn_ruledFst (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hN : ContDiffOn ℝ ∞ N (Icc 0 1))
    (hβ : ContDiff ℝ ∞ β) (ε : ℝ) : ContDiffOn ℝ ∞ (ruledFst γ N β ε) bandRect := by
  have hmaps : MapsTo (Prod.fst : ℝ × ℝ → ℝ) bandRect (Icc 0 1) := fun q hq => hq.1
  have h3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ε * q.2 * β q.1) :=
    (contDiff_const.mul contDiff_snd).mul (hβ.comp contDiff_fst)
  exact (hγ.comp contDiff_fst.contDiffOn hmaps).add
    (h3.contDiffOn.smul (hN.comp contDiff_fst.contDiffOn hmaps))

/-- The height of a ruled band is smooth. -/
theorem contDiff_ruledSnd (hβ : ContDiff ℝ ∞ β) (σ ε : ℝ) : ContDiff ℝ ∞ (ruledSnd β σ ε) :=
  (contDiff_const.mul contDiff_fst).add
    ((contDiff_const.mul contDiff_snd).mul (contDiff_const.sub (hβ.comp contDiff_fst)))

/-- The derivative across the band of the plane coordinates of a ruled band. -/
theorem derivWithin_ruledFst_snd (γ N : ℝ → EuclideanSpace ℝ (Fin 2)) (β : ℝ → ℝ) (ε : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    derivWithin (fun s => ruledFst γ N β ε (p.1, s)) (Icc (-1) 1) p.2 =
      (ε * β p.1) • N p.1 := by
  have h : HasDerivAt (fun s : ℝ => γ p.1 + (ε * s * β p.1) • N p.1)
      ((ε * 1 * β p.1) • N p.1) p.2 :=
    ((((hasDerivAt_id p.2).const_mul ε).mul_const (β p.1)).smul_const (N p.1)).const_add (γ p.1)
  rw [mul_one] at h
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) p.2 hp.2)

/-- The derivative across the band of the height of a ruled band. -/
theorem derivWithin_ruledSnd_snd (β : ℝ → ℝ) (σ ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    derivWithin (fun s => ruledSnd β σ ε (p.1, s)) (Icc (-1) 1) p.2 = ε * (1 - β p.1) := by
  have h : HasDerivAt (fun s : ℝ => σ * p.1 + ε * s * (1 - β p.1))
      (ε * 1 * (1 - β p.1)) p.2 :=
    (((hasDerivAt_id p.2).const_mul ε).mul_const (1 - β p.1)).const_add (σ * p.1)
  rw [mul_one] at h
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) p.2 hp.2)

/-! ### Zones of parameters -/

/-- The pair `(g, z)` is injective on the part of the rectangle over the set `I` of
parameters. -/
def InjOver (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 ∈ I → q.1 ∈ I → g p = g q → z p = z q → p = q

/-- The differential within the rectangle of the pair `(g, z)` is injective at the points of
the rectangle over the set `I` of parameters. -/
def ImmOver (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ p ∈ bandRect, p.1 ∈ I → ∀ v : ℝ × ℝ, fderivWithin ℝ g bandRect p v = 0 →
    fderivWithin ℝ z bandRect p v = 0 → v = 0

/-- Two points of a ruled band over one parameter, where the direction of the ruling does not
vanish, are equal when they have the same plane coordinates and the same height. -/
theorem ruled_snd_eq {t s s' : ℝ} (hε : ε ≠ 0) (hN : N t ≠ 0)
    (h1 : ruledFst γ N β ε (t, s) = ruledFst γ N β ε (t, s'))
    (h2 : ruledSnd β σ ε (t, s) = ruledSnd β σ ε (t, s')) : s = s' := by
  simp only [ruledFst, ruledSnd, add_right_inj] at h1 h2
  have e1 : (ε * (s - s') * β t) • N t = 0 := by
    have : (ε * (s - s') * β t) • N t = (ε * s * β t) • N t - (ε * s' * β t) • N t := by
      rw [← sub_smul]
      ring_nf
    rw [this, h1, sub_self]
  have e1' : ε * (s - s') * β t = 0 := (smul_eq_zero.1 e1).resolve_right hN
  have e2 : ε * (s - s') = 0 := by linear_combination e1' + h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hε)

/-- A ruled band is injective over a zone of parameters on which a linear combination of its
coordinates and of its height is an injective function of the parameter alone. -/
theorem injOver_ruled_of_functional (ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ℝ) (m : ℝ → ℝ)
    {I : Set ℝ}
    (hm : ∀ q ∈ bandRect, q.1 ∈ I → ℓ (ruledFst γ N β ε q) + c * ruledSnd β σ ε q = m q.1)
    (hinj : InjOn m I) (hε : ε ≠ 0) (hN : ∀ t ∈ I, N t ≠ 0) :
    InjOver (ruledFst γ N β ε) (ruledSnd β σ ε) I := by
  intro p hp q hq hpI hqI h1 h2
  have e : m p.1 = m q.1 := by rw [← hm p hp hpI, ← hm q hq hqI, h1, h2]
  have e1 : p.1 = q.1 := hinj hpI hqI e
  have hp' : p = (q.1, p.2) := Prod.ext e1 rfl
  rw [hp'] at h1 h2
  exact Prod.ext e1 (ruled_snd_eq hε (hN q.1 hqI) h1 h2)

/-- The differential of a ruled band is injective over a zone of parameters near which a linear
combination of its coordinates and of its height is a function of the parameter alone, with
nonzero derivative. -/
theorem immOver_ruled_of_functional (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hN : ContDiffOn ℝ ∞ N (Icc 0 1)) (hβ : ContDiff ℝ ∞ β)
    (ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ℝ) (m : ℝ → ℝ) {I J : Set ℝ}
    (hI : ∀ t ∈ I, J ∈ 𝓝[Icc 0 1] t)
    (hm : ∀ q ∈ bandRect, q.1 ∈ J → ℓ (ruledFst γ N β ε q) + c * ruledSnd β σ ε q = m q.1)
    (hm' : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ J → derivWithin m (Icc 0 1) t ≠ 0) (hε : ε ≠ 0)
    (hNne : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ J → N t ≠ 0) :
    ImmOver (ruledFst γ N β ε) (ruledSnd β σ ε) I := by
  intro p hp hpI v h1 h2
  have hJ := hI p.1 hpI
  have hpJ : p.1 ∈ J := mem_of_mem_nhdsWithin hp.1 hJ
  have hG : DifferentiableWithinAt ℝ (ruledFst γ N β ε) bandRect p :=
    (contDiffOn_ruledFst hγ hN hβ ε).differentiableOn (by simp) p hp
  have hZ : DifferentiableWithinAt ℝ (ruledSnd β σ ε) bandRect p :=
    ((contDiff_ruledSnd hβ σ ε).differentiable (by simp)).differentiableAt.differentiableWithinAt
  have hu := HalfPlaneBand.uniqueDiffOn_bandRect p hp
  -- the derivative of the functional
  have hf : HasFDerivWithinAt (fun q => ℓ (ruledFst γ N β ε q) + c * ruledSnd β σ ε q)
      (ℓ.comp (fderivWithin ℝ (ruledFst γ N β ε) bandRect p) +
        c • fderivWithin ℝ (ruledSnd β σ ε) bandRect p) bandRect p :=
    (ℓ.hasFDerivAt.comp_hasFDerivWithinAt p hG.hasFDerivWithinAt).add
      (hZ.hasFDerivWithinAt.const_mul c)
  have e0 : fderivWithin ℝ (fun q => ℓ (ruledFst γ N β ε q) + c * ruledSnd β σ ε q) bandRect p
      v = 0 := by
    rw [hf.fderivWithin hu]
    simp [h1, h2]
  rw [fderivWithin_bandRect_apply hp hf.differentiableWithinAt] at e0
  have e1 : derivWithin (fun t => ℓ (ruledFst γ N β ε (t, p.2)) + c * ruledSnd β σ ε (t, p.2))
      (Icc 0 1) p.1 = derivWithin m (Icc 0 1) p.1 := by
    refine Filter.EventuallyEq.derivWithin_eq ?_ (hm p hp hpJ)
    filter_upwards [hJ, self_mem_nhdsWithin] with t htJ ht
    exact hm (t, p.2) ⟨ht, hp.2⟩ htJ
  have e2 : derivWithin (fun s => ℓ (ruledFst γ N β ε (p.1, s)) + c * ruledSnd β σ ε (p.1, s))
      (Icc (-1) 1) p.2 = 0 := by
    have hc : EqOn (fun s => ℓ (ruledFst γ N β ε (p.1, s)) + c * ruledSnd β σ ε (p.1, s))
        (fun _ => m p.1) (Icc (-1) 1) := fun s hs => hm (p.1, s) ⟨hp.1, hs⟩ hpJ
    rw [derivWithin_congr hc (hc hp.2), derivWithin_fun_const]
    rfl
  rw [e1, e2, smul_zero, add_zero, smul_eq_mul] at e0
  have hv1 : v.1 = 0 := (mul_eq_zero.1 e0).resolve_right (hm' p.1 hp.1 hpJ)
  -- the derivative across the band
  rw [fderivWithin_bandRect_apply hp hG, hv1, zero_smul, zero_add,
    derivWithin_ruledFst_snd γ N β ε hp] at h1
  rw [fderivWithin_bandRect_apply hp hZ, hv1, zero_smul, zero_add,
    derivWithin_ruledSnd_snd β σ ε hp, smul_eq_mul] at h2
  have hv2 : v.2 = 0 := by
    by_contra hne
    have a1 : (ε * β p.1) • N p.1 = 0 := (smul_eq_zero.1 h1).resolve_left hne
    have a2 : ε * (1 - β p.1) = 0 := (mul_eq_zero.1 h2).resolve_left hne
    have a3 : ε * β p.1 = 0 := (smul_eq_zero.1 a1).resolve_right (hNne p.1 hp.1 hpJ)
    exact hε (by linear_combination a2 + a3)
  exact Prod.ext hv1 hv2

/-! ### The zones near the ends -/

/-- A ruled band is injective over an interval of parameters on which the rulings are
orthogonal to a direction `ν` along which the arc advances. -/
theorem injOver_ruled_of_inner {ν : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hν : ∀ t ∈ Icc a b, ⟪ν, N t⟫_ℝ = 0)
    (hpos : ∀ t ∈ Icc a b, 0 < ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ) (hε : ε ≠ 0)
    (hN : ∀ t ∈ Icc a b, N t ≠ 0) :
    InjOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Icc a b) := by
  refine injOver_ruled_of_functional (innerSL ℝ ν) 0 (fun t => ⟪ν, γ t⟫_ℝ) (fun q _ hqI => ?_)
    (strictMonoOn_inner_of_pos ha hb hγ hpos).injOn hε hN
  simp [ruledFst, inner_add_right, inner_smul_right, hν q.1 hqI]

/-- The differential of a ruled band is injective over the parameters near which the rulings
are orthogonal to a direction `ν` along which the arc advances. -/
theorem immOver_ruled_of_inner {ν : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {I : Set ℝ}
    (hI : ∀ t ∈ I, Icc a b ∈ 𝓝[Icc 0 1] t) (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hN : ContDiffOn ℝ ∞ N (Icc 0 1)) (hβ : ContDiff ℝ ∞ β)
    (hν : ∀ t ∈ Icc a b, ⟪ν, N t⟫_ℝ = 0)
    (hpos : ∀ t ∈ Icc a b, 0 < ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ) (hε : ε ≠ 0)
    (hNne : ∀ t ∈ Icc a b, N t ≠ 0) :
    ImmOver (ruledFst γ N β ε) (ruledSnd β σ ε) I := by
  refine immOver_ruled_of_functional hγ hN hβ (innerSL ℝ ν) 0 (fun t => ⟪ν, γ t⟫_ℝ) hI
    (fun q _ hqI => ?_) (fun t ht htJ => ?_) hε fun t _ htJ => hNne t htJ
  · simp [ruledFst, inner_add_right, inner_smul_right, hν q.1 hqI]
  · rw [derivWithin_inner_left ν ((hγ.differentiableOn (by simp)) t ht) ht]
    exact (hpos t htJ).ne'

/-! ### The zones where the band is horizontal -/

/-- A ruled band is injective over a set of parameters on which it is horizontal, with
nonvanishing rulings. -/
theorem injOver_ruled_of_flat {I : Set ℝ} (hβI : ∀ t ∈ I, β t = 1) (hσ : σ ≠ 0) (hε : ε ≠ 0)
    (hN : ∀ t ∈ I, N t ≠ 0) : InjOver (ruledFst γ N β ε) (ruledSnd β σ ε) I := by
  refine injOver_ruled_of_functional 0 1 (fun t => σ * t) (fun q _ hqI => ?_)
    (fun t _ t' _ h => mul_left_cancel₀ hσ h) hε hN
  simp [ruledSnd, hβI q.1 hqI]

/-- The differential of a ruled band is injective over the parameters near which the band is
horizontal, with nonvanishing rulings. -/
theorem immOver_ruled_of_flat {I J : Set ℝ} (hI : ∀ t ∈ I, J ∈ 𝓝[Icc 0 1] t)
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hN : ContDiffOn ℝ ∞ N (Icc 0 1)) (hβ : ContDiff ℝ ∞ β)
    (hβJ : ∀ t ∈ J, β t = 1) (hσ : σ ≠ 0) (hε : ε ≠ 0) (hNne : ∀ t ∈ J, N t ≠ 0) :
    ImmOver (ruledFst γ N β ε) (ruledSnd β σ ε) I := by
  refine immOver_ruled_of_functional hγ hN hβ 0 1 (fun t => σ * t) hI (fun q _ hqI => ?_)
    (fun t ht _ => ?_) hε fun t _ htJ => hNne t htJ
  · simp [ruledSnd, hβJ q.1 hqI]
  · have h : HasDerivAt (fun t : ℝ => σ * t) (σ * 1) t := (hasDerivAt_id t).const_mul σ
    rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), mul_one]
    exact hσ

/-! ### Thin ruled bands are planar bands -/

/-- **A thin ruled band which is injective and immersive over three zones is a planar band.**
The tilt vanishes near the two ends, the half-width `ε` is small against the slope `σ` and the
scale `δ` of the zones `[0, 3 δ]`, `[2 δ, 1 - 2 δ]`, `[1 - 3 δ, 1]`: two points with the same
height have parameters at distance at most `δ / 2`, hence lie over one of the zones. -/
theorem isPlanarBand_ruled {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P Q : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hN : ContDiffOn ℝ ∞ N (Icc 0 1)) (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ t, 0 ≤ β t)
    (hβ1 : ∀ t, β t ≤ 1) (hβl : ∀ t, t ≤ δ → β t = 0) (hβr : ∀ t, 1 - δ ≤ t → β t = 0)
    (hδ : 0 < δ) (hε : 0 < ε) (hσ : 4 * ε ≤ |σ| * δ) (hP : γ 0 = P) (hQ : γ 1 = Q)
    (hmem : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 → ruledFst γ N β ε p ∈ K)
    (hinj₀ : InjOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Icc 0 (3 * δ)))
    (hinj : InjOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Icc (2 * δ) (1 - 2 * δ)))
    (hinj₁ : InjOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Icc (1 - 3 * δ) 1))
    (himm₀ : ImmOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Iio (3 * δ)))
    (himm : ImmOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Ioo (2 * δ) (1 - 2 * δ)))
    (himm₁ : ImmOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Ioi (1 - 3 * δ))) :
    IsPlanarBand K P Q (ruledFst γ N β ε) (ruledSnd β σ ε) := by
  have hσpos : 0 < |σ| := by
    by_contra h
    have h0 : |σ| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg σ)
    rw [h0] at hσ
    linarith
  have hbound : ∀ q ∈ bandRect, |ε * q.2 * (1 - β q.1)| ≤ ε := by
    intro q hq
    have h1 : |q.2| * |1 - β q.1| ≤ 1 := mul_le_one₀ (abs_le.2 hq.2) (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hβ1 q.1], by linarith [hβ0 q.1]⟩)
    rw [mul_assoc, abs_mul, abs_of_pos hε, abs_mul]
    exact mul_le_of_le_one_right hε.le h1
  refine ⟨contDiffOn_ruledFst hγ hN hβ ε, (contDiff_ruledSnd hβ σ ε).contDiffOn, ?_, ?_, hmem,
    ?_, ?_, ?_, ?_⟩
  · intro p hp q hq h1 h2
    have hclose : |p.1 - q.1| ≤ δ / 2 := by
      have e : σ * (p.1 - q.1) = ε * q.2 * (1 - β q.1) - ε * p.2 * (1 - β p.1) := by
        simp only [ruledSnd] at h2
        linear_combination h2
      have e' : |σ| * |p.1 - q.1| ≤ 2 * ε := by
        rw [← abs_mul, e]
        calc |ε * q.2 * (1 - β q.1) - ε * p.2 * (1 - β p.1)|
            ≤ |ε * q.2 * (1 - β q.1)| + |ε * p.2 * (1 - β p.1)| := abs_sub _ _
          _ ≤ 2 * ε := by linarith [hbound p hp, hbound q hq]
      by_contra hlt
      rw [not_le] at hlt
      have := mul_lt_mul_of_pos_left hlt hσpos
      linarith
    obtain ⟨c1, c2⟩ := abs_le.1 hclose
    by_cases a1 : p.1 < 2 * δ
    · exact hinj₀ p hp q hq ⟨hp.1.1, by linarith⟩ ⟨hq.1.1, by linarith⟩ h1 h2
    by_cases a2 : 1 - 2 * δ < p.1
    · exact hinj₁ p hp q hq ⟨by linarith, hp.1.2⟩ ⟨by linarith, hq.1.2⟩ h1 h2
    by_cases a3 : q.1 < 2 * δ
    · exact hinj₀ p hp q hq ⟨hp.1.1, by linarith⟩ ⟨hq.1.1, by linarith⟩ h1 h2
    by_cases a4 : 1 - 2 * δ < q.1
    · exact hinj₁ p hp q hq ⟨by linarith, hp.1.2⟩ ⟨by linarith, hq.1.2⟩ h1 h2
    · exact hinj p hp q hq ⟨not_lt.1 a1, not_lt.1 a2⟩ ⟨not_lt.1 a3, not_lt.1 a4⟩ h1 h2
  · intro p hp v h1 h2
    by_cases a1 : p.1 < 3 * δ
    · exact himm₀ p hp a1 v h1 h2
    by_cases a2 : 1 - 3 * δ < p.1
    · exact himm₁ p hp a2 v h1 h2
    · exact himm p hp ⟨by linarith, by linarith⟩ v h1 h2
  · intro s _
    simp [ruledFst, hβl 0 hδ.le, hP]
  · intro s _
    simp [ruledFst, hβr 1 (by linarith), hQ]
  · intro s _ s' _ hss'
    simp only [ruledSnd, hβl 0 hδ.le]
    nlinarith
  · intro s _ s' _ hss'
    simp only [ruledSnd, hβr 1 (by linarith)]
    nlinarith

/-- The zones near the two ends of a ruled band whose rulings are orthogonal, near each end, to
a direction along which the arc advances. -/
theorem ruled_end_zones {δ : ℝ} {ν₀ ν₁ : EuclideanSpace ℝ (Fin 2)} (hδ : 0 < δ)
    (hδ' : 8 * δ < 1) (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hN : ContDiffOn ℝ ∞ N (Icc 0 1))
    (hβ : ContDiff ℝ ∞ β) (hν₀ : ∀ t ∈ Icc 0 (3 * δ), ⟪ν₀, N t⟫_ℝ = 0)
    (hpos₀ : ∀ t ∈ Icc 0 (3 * δ), 0 < ⟪ν₀, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hν₁ : ∀ t ∈ Icc (1 - 3 * δ) 1, ⟪ν₁, N t⟫_ℝ = 0)
    (hpos₁ : ∀ t ∈ Icc (1 - 3 * δ) 1, 0 < ⟪ν₁, derivWithin γ (Icc 0 1) t⟫_ℝ) (hε : ε ≠ 0)
    (hNne : ∀ t ∈ Icc (0 : ℝ) 1, N t ≠ 0) :
    InjOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Icc 0 (3 * δ)) ∧
      InjOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Icc (1 - 3 * δ) 1) ∧
      ImmOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Iio (3 * δ)) ∧
      ImmOver (ruledFst γ N β ε) (ruledSnd β σ ε) (Ioi (1 - 3 * δ)) := by
  have hs₀ : Icc 0 (3 * δ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have hs₁ : Icc (1 - 3 * δ) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  refine ⟨injOver_ruled_of_inner le_rfl (by linarith) hγ hν₀ hpos₀ hε fun t ht => hNne t (hs₀ ht),
    injOver_ruled_of_inner (by linarith) le_rfl hγ hν₁ hpos₁ hε fun t ht => hNne t (hs₁ ht),
    immOver_ruled_of_inner (fun t ht => ?_) hγ hN hβ hν₀ hpos₀ hε fun t ht => hNne t (hs₀ ht),
    immOver_ruled_of_inner (fun t ht => ?_) hγ hN hβ hν₁ hpos₁ hε fun t ht => hNne t (hs₁ ht)⟩
  · exact mem_nhdsWithin.2 ⟨Iio (3 * δ), isOpen_Iio, ht, fun x hx => ⟨hx.2.1, hx.1.le⟩⟩
  · exact mem_nhdsWithin.2 ⟨Ioi (1 - 3 * δ), isOpen_Ioi, ht, fun x hx => ⟨hx.1.le, hx.2.2⟩⟩

/-! ### Families of ruled bands -/

/-- Thin ruled bands over a family of arcs of an open set stay in this set. -/
theorem exists_pos_ruledFst_mem {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsOpen K)
    {Γ N : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {B : ℝ → ℝ → ℝ} {δ : ℝ}
    (hΓ : ContinuousOn (fun q : ℝ × ℝ => Γ q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hN : ContinuousOn (fun q : ℝ × ℝ => N q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, Γ u t ∈ K)
    (hB0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 ≤ B u t) (hB1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, B u t ≤ 1)
    (hBl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ δ → B u t = 0)
    (hBr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 1 - δ ≤ t → B u t = 0) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 →
      ruledFst (Γ u) (N u) (B u) ε p ∈ K := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc δ (1 - δ) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono subset_rfl (Icc_subset_Icc hδ.le (by linarith))
  have hC : IsCompact ((fun q : ℝ × ℝ => Γ q.1 q.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc δ (1 - δ))) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hΓ.mono hsub)
  have hCK : (fun q : ℝ × ℝ => Γ q.1 q.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc δ (1 - δ)) ⊆ K := by
    rintro _ ⟨q, hq, rfl⟩
    exact hmem q.1 hq.1 q.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨r, hr, hrK⟩ := hC.exists_thickening_subset_open hK hCK
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hN
  have hMpos : 0 < |M| + 1 := by positivity
  refine ⟨r / (2 * (|M| + 1)), by positivity, fun ε hε u hu p hp h0 h1 => ?_⟩
  by_cases hl : p.1 ≤ δ
  · simp only [ruledFst, hBl u hu p.1 hl, mul_zero, zero_smul, add_zero]
    exact hmem u hu p.1 ⟨h0, h1⟩
  by_cases hr' : 1 - δ ≤ p.1
  · simp only [ruledFst, hBr u hu p.1 hr', mul_zero, zero_smul, add_zero]
    exact hmem u hu p.1 ⟨h0, h1⟩
  rw [not_le] at hl hr'
  refine hrK (Metric.mem_thickening_iff.2 ⟨Γ u p.1, ⟨(u, p.1), ⟨hu, hl.le, hr'.le⟩, rfl⟩, ?_⟩)
  have hn : ‖N u p.1‖ ≤ |M| + 1 :=
    (hM (u, p.1) ⟨hu, hp.1⟩).trans ((le_abs_self M).trans (by linarith))
  have hc : |ε * p.2 * B u p.1| ≤ ε := by
    have h1 : |p.2| * |B u p.1| ≤ 1 := mul_le_one₀ (abs_le.2 hp.2) (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hB0 u hu p.1], hB1 u hu p.1⟩)
    rw [mul_assoc, abs_mul, abs_of_pos hε.1, abs_mul]
    exact mul_le_of_le_one_right hε.1.le h1
  have hε2 : ε * (|M| + 1) ≤ r / 2 := by
    have := hε.2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  rw [ruledFst, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc |ε * p.2 * B u p.1| * ‖N u p.1‖ ≤ ε * (|M| + 1) :=
        mul_le_mul hc hn (norm_nonneg _) hε.1.le
    _ < r := by linarith

/-- A family of ruled planar bands which is smooth in all the variables, with tilts vanishing
at the two ends and half-width small against the slope, is a planar path. -/
theorem isPlanarPath_ruled {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P Q : EuclideanSpace ℝ (Fin 2)} (ord : Prop)
    {Γ N : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {B : ℝ → ℝ → ℝ}
    (hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hN : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => N q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hB : ContDiff ℝ ∞ (fun q : ℝ × ℝ => B q.1 q.2)) (hB0 : ∀ u, B u 0 = 0)
    (hB1 : ∀ u, B u 1 = 0) (hε : 0 ≤ ε) (hσ : 2 * ε < |σ|)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1,
      IsPlanarBand K P Q (ruledFst (Γ u) (N u) (B u) ε) (ruledSnd (B u) σ ε)) :
    IsPlanarPath K P Q ord (fun u => ruledFst (Γ u) (N u) (B u) ε)
      (fun u => ruledSnd (B u) σ ε) := by
  refine ⟨contDiffOn_ruledFst_family hΓ hN hB ε, (contDiff_ruledSnd_family hB σ ε).contDiffOn,
    hband, fun _ u _ s hs s' hs' h => ?_⟩
  simp only [ruledSnd, hB0 u, hB1 u, mul_zero, sub_zero, mul_one, zero_add] at h
  have e : σ = ε * (s - s') := by linear_combination -h
  have h1 : |s - s'| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  have h2 : |σ| ≤ 2 * ε := by
    rw [e, abs_mul, abs_of_nonneg hε]
    nlinarith
  linarith

/-- **A family of horizontal ruled bands is a planar path when thin enough.**  The arcs `Γ u`
of the open set `K` and the nonvanishing fields of directions `N u` depend smoothly on `u`; near
each end the arcs advance along a direction to which the fields are orthogonal.  The bands are
vertical at the ends and horizontal between the parameters `2 δ` and `1 - 2 δ`. -/
theorem exists_isPlanarPath_ruled_exact {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsOpen K)
    {P Q : EuclideanSpace ℝ (Fin 2)} (ord : Prop)
    {Γ N : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {δ : ℝ} {ν₀ ν₁ : EuclideanSpace ℝ (Fin 2)}
    (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hσ : σ ≠ 0)
    (hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hN : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => N q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, Γ u 0 = P) (hQ : ∀ u ∈ Icc (0 : ℝ) 1, Γ u 1 = Q)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, Γ u t ∈ K)
    (hν₀ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (3 * δ), ⟪ν₀, N u t⟫_ℝ = 0)
    (hpos₀ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (3 * δ),
      0 < ⟪ν₀, derivWithin (Γ u) (Icc 0 1) t⟫_ℝ)
    (hν₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (1 - 3 * δ) 1, ⟪ν₁, N u t⟫_ℝ = 0)
    (hpos₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (1 - 3 * δ) 1,
      0 < ⟪ν₁, derivWithin (Γ u) (Icc 0 1) t⟫_ℝ)
    (hNne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, N u t ≠ 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, IsPlanarPath K P Q ord
      (fun u => ruledFst (Γ u) (N u) (tiltCut δ) ε) (fun _ => ruledSnd (tiltCut δ) σ ε) := by
  have hσpos : 0 < |σ| := abs_pos.2 hσ
  obtain ⟨ε₁, hε₁, hmem'⟩ := exists_pos_ruledFst_mem (B := fun _ => tiltCut δ) hK hΓ.continuousOn
    hN.continuousOn hmem (fun _ _ t => tiltCut_nonneg δ t) (fun _ _ t => tiltCut_le_one δ t)
    (fun _ _ t ht => tiltCut_of_le hδ ht) (fun _ _ t ht => tiltCut_of_ge hδ ht) hδ
  have hB : ContDiff ℝ ∞ (fun q : ℝ × ℝ => tiltCut δ q.2) :=
    (contDiff_tiltCut δ).comp contDiff_snd
  refine ⟨min ε₁ (|σ| * δ / 4), lt_min hε₁ (by positivity), fun ε hε => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
  have hε2 : 4 * ε ≤ |σ| * δ := by linarith [hε.2.trans (min_le_right _ _)]
  have hε3 : 2 * ε < |σ| := by nlinarith
  refine isPlanarPath_ruled (B := fun _ => tiltCut δ) ord hΓ hN hB
    (fun _ => tiltCut_of_le hδ hδ.le) (fun _ => tiltCut_of_ge hδ (by linarith)) hε.1.le hε3
    fun u hu => ?_
  have hγu : ContDiffOn ℝ ∞ (Γ u) (Icc 0 1) :=
    hΓ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ⟨hu, ht⟩
  have hNu : ContDiffOn ℝ ∞ (N u) (Icc 0 1) :=
    hN.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ⟨hu, ht⟩
  obtain ⟨z1, z2, z3, z4⟩ := ruled_end_zones (β := tiltCut δ) (σ := σ) hδ hδ' hγu hNu
    (contDiff_tiltCut δ) (hν₀ u hu) (hpos₀ u hu) (hν₁ u hu) (hpos₁ u hu) hε.1.ne' (hNne u hu)
  have hmid : Icc (2 * δ) (1 - 2 * δ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by linarith) (by linarith)
  exact isPlanarBand_ruled hγu hNu (contDiff_tiltCut δ) (tiltCut_nonneg δ) (tiltCut_le_one δ)
    (fun t ht => tiltCut_of_le hδ ht) (fun t ht => tiltCut_of_ge hδ ht) hδ hε.1 hε2 (hP u hu)
    (hQ u hu) (hmem' ε ⟨hε.1, hε1⟩ u hu) z1
    (injOver_ruled_of_flat (fun t ht => tiltCut_of_mem hδ ht.1 ht.2) hσ hε.1.ne'
      fun t ht => hNne u hu t (hmid ht)) z2 z3
    (immOver_ruled_of_flat (J := Ioo (2 * δ) (1 - 2 * δ))
      (fun t ht => mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)) hγu hNu
      (contDiff_tiltCut δ) (fun t ht => tiltCut_of_mem hδ ht.1.le ht.2.le) hσ hε.1.ne'
      fun t ht => hNne u hu t (hmid (Ioo_subset_Icc_self ht))) z4

end Skein.DiscArc
