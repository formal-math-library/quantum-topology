/-
Lemmas only: systems of curves with fields in the cover of the solid torus.
-/
import Canon.Lemmas.SkeinCount.Bands.SolidTorus
import Mathlib.Algebra.Order.Floor.Ring
import Canon.Lemmas.Skein.GermLinkClass

/-!
# Systems of curves with fields

Periodic curves in `ℝ × ℂ` with fields across them are germs of bands in the solid torus, and
along a family of such systems the class of the bands is constant.

## Main results

* `SkeinsOnBranes.Hyperbolic.isBandGerm_cover_fieldLift`: the germs.
* `SkeinsOnBranes.Hyperbolic.linkClass_fieldLift_eq`: the class along families.
* `SkeinsOnBranes.Hyperbolic.eventually_forall_mem_of_isCompact`: uniformity on compact sets.
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff Real

noncomputable section

namespace SkeinsOnBranes

/-- A number is an integer away from a point of the unit interval. -/
theorem exists_int_sub_mem_Icc (a : ℝ) : ∃ k : ℤ, a - k ∈ Icc (0 : ℝ) 1 :=
  ⟨⌊a⌋, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩

namespace Hyperbolic

variable {n : ℕ}

/-- Two points of the cover with one image less than a deck translation apart are equal. -/
theorem eq_of_cover_eq {p q : ℝ × ℂ} (h : SolidTorus.cover p = SolidTorus.cover q)
    (hlt : |p.1 - q.1| < 2 * π) : p = q := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  refine Prod.ext ?_ (congrArg (fun x : Circle × ℂ => x.2) h)
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h1 : |(m : ℝ)| < 1 := by
    rw [hm, show q.1 + (m : ℝ) * (2 * π) - q.1 = (m : ℝ) * (2 * π) by ring, abs_mul,
      abs_of_pos hpi] at hlt
    exact (mul_lt_iff_lt_one_left hpi).1 hlt
  have h2 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  simp [hm, h2]

/-- A curve periodic modulo deck translations has one period. -/
theorem add_sub_eq {f : ℝ → ℝ × ℂ} (hf : Continuous f)
    (hper : ∀ θ, f (θ + 1) - f θ ∈ SolidTorus.deck) (θ : ℝ) :
    f (θ + 1) = f θ + (f 1 - f 0) := by
  have h := SolidTorus.isLatticeCover_cover.eq_of_forall_sub_mem (g := fun θ => f (θ + 1) - f θ)
    ((hf.comp (continuous_id.add continuous_const)).sub hf) hper 0 θ
  simp only [zero_add] at h
  rw [h, add_sub_cancel]

/-- Shifted by an integer, a curve periodic modulo deck translations is moved by one. -/
theorem cover_add_int {f : ℝ → ℝ × ℂ} (hper : ∀ θ, f (θ + 1) - f θ ∈ SolidTorus.deck) (θ : ℝ)
    (k : ℤ) : SolidTorus.cover (f (θ + k)) = SolidTorus.cover (f θ) := by
  have hp : Function.Periodic (fun x => SolidTorus.cover (f x)) 1 := fun x =>
    (SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 (hper x)
  simpa using hp.int_mul k θ

/-- The derivative of a curve periodic modulo deck translations is periodic. -/
theorem deriv_periodic {f : ℝ → ℝ × ℂ} (hf : Continuous f)
    (hper : ∀ θ, f (θ + 1) - f θ ∈ SolidTorus.deck) : Function.Periodic (deriv f) 1 := fun θ => by
  have h : (fun y => f (y + 1)) = fun y => f y + (f 1 - f 0) := funext (add_sub_eq hf hper)
  have h' := congrArg (fun g : ℝ → ℝ × ℂ => deriv g θ) h
  simp only [deriv_comp_add_const, deriv_add_const] at h'
  exact h'

variable {f v : Fin n → ℝ → ℝ × ℂ}

/-- Embedded curves with transverse fields give germs of bands in the solid torus. -/
theorem isBandGerm_cover_fieldLift (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hv : ∀ k, ContDiff ℝ ∞ (v k))
    (hper : ∀ k θ, f k (θ + 1) - f k θ ∈ SolidTorus.deck)
    (hvper : ∀ k, Function.Periodic (v k) 1)
    (hind : ∀ k θ, LinearIndependent ℝ ![deriv (f k) θ, v k θ])
    (hinj : ∀ i j a b, SolidTorus.cover (f i a) = SolidTorus.cover (f j b) →
      i = j ∧ ∃ k : ℤ, b = a + k) :
    IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ))
      fun k p => SolidTorus.cover (SolidTorus.fieldLift (f k) (v k) p) := by
  refine SolidTorus.isLatticeCover_cover.isBandGerm
    ⟨fun k => SolidTorus.contDiff_fieldLift (hf k) (hv k), fun k θ t => ?_, fun k θ => ?_,
      fun i j a b h => ?_⟩
  · simp only [SolidTorus.fieldLift, hvper k θ, add_sub_add_right_eq_sub]
    exact hper k θ
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [SolidTorus.fderiv_fieldLift (hf k) (hv k)] at hx
    obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 (hind k θ) _ _ hx
    exact Prod.ext e1 e2
  · simp only [SolidTorus.fieldLift_core] at h
    exact hinj i j a b ((SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 h)

/-- The class is constant along a smooth family of embedded curves with transverse fields. -/
theorem linkClass_fieldLift_eq {F G : ℝ → Fin n → ℝ → ℝ × ℂ}
    (hF : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 k p.2)
    (hG : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 k p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ))
      fun k p => SolidTorus.cover (SolidTorus.fieldLift (F u k) (G u k) p)) :
    (hgerm 0 (left_mem_Icc.2 zero_le_one)).linkClass =
      (hgerm 1 (right_mem_Icc.2 zero_le_one)).linkClass :=
  IsBandGerm.linkClass_eq_of_family
    (Φ := fun u k p => SolidTorus.cover (SolidTorus.fieldLift (F u k) (G u k) p))
    (fun k => SolidTorus.contMDiff_cover.comp
      (((hF k).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
        ((contDiff_snd.comp contDiff_snd).smul
          ((hG k).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))).contMDiff) hgerm

/-- A property holding near each point of a compact set holds on all of it, eventually. -/
theorem eventually_forall_mem_of_isCompact {Λ β : Type*} [TopologicalSpace β] {l : Filter Λ}
    {K : Set β} (hK : IsCompact K) {P : Λ → β → Prop}
    (h : ∀ y ∈ K, ∀ᶠ q in l ×ˢ 𝓝[K] y, P q.1 q.2) : ∀ᶠ a in l, ∀ y ∈ K, P a y := by
  refine hK.induction_on (p := fun s => ∀ᶠ a in l, ∀ y ∈ s, P a y) (by simp)
    (fun s t hst ht => ht.mono fun a ha y hy => ha y (hst hy))
    (fun s t hs ht => (hs.and ht).mono fun a ha y hy => hy.elim (ha.1 y) (ha.2 y)) fun y hy => ?_
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 (h y hy)
  exact ⟨{z | pb z}, hpb, hpa.mono fun a ha z hz => hp ha hz⟩

end Hyperbolic

end SkeinsOnBranes
