/-
Stein fillings by Morse functions and by strictly plurisubharmonic functions.
-/
import Canon.Lemmas.RefinedNotions.SteinSurface.Contact
import Canon.Lemmas.RefinedNotions.SteinSurface.Convexify
import Canon.Lemmas.RefinedNotions.SteinSurface.Levels
import Canon.Lemmas.RefinedNotions.SteinSurface.MorsePerturbation

/-!
# Stein fillings by Morse functions

A contact structure bounds a compact sublevel set of a strictly plurisubharmonic function exactly if
it bounds the domain of a Morse function all of whose levels are contact.

## Main results

* `RefinedNotions.IsContactBoundary.of_mfderiv_eq`: two functions with the same level and proportional
  differentials there have the same contact boundaries.
* `RefinedNotions.isSteinFillable_iff_isSteinDomain`: fillings by strictly plurisubharmonic functions.
* `RefinedNotions.isSteinFillable_iff_isSteinMorse`: fillings by Morse functions with contact levels.
-/

open scoped Manifold ContDiff Topology
open Set Manifold3

namespace RefinedNotions

variable {V : Type} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- A contact boundary depends on the function only through the level and the ray of its
differential there. -/
theorem IsContactBoundary.of_mfderiv_eq {f g : V → ℝ} {s t k : ℝ} {ι : M → V}
    (h : IsContactBoundary f s o α ι) (hfg : ∀ x, g x = t ↔ f x = s) (hk : 0 < k)
    (hd : ∀ x, f x = s → ∀ v : ℂ × ℂ, (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) g x v) =
      k * (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x v)) : IsContactBoundary g t o α ι := by
  have hι (y : M) : f (ι y) = s := (h.range_eq.subset (mem_range_self y)).1
  have h0 (x : V) (hx : f x = s) : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) g x = 0 ↔
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x = 0 := by
    refine ⟨fun h1 => ContinuousLinearMap.ext fun v => ?_,
      fun h1 => ContinuousLinearMap.ext fun v => ?_⟩
    · exact (mul_eq_zero.1 ((hd x hx v).symm.trans (DFunLike.congr_fun h1 v))).resolve_left hk.ne'
    · exact (hd x hx v).trans (mul_eq_zero_of_right k (DFunLike.congr_fun h1 v))
  refine ⟨⟨h.isEmbedding, h.contMDiff, h.injective_mfderiv, ?_, fun y b hb n hn =>
    h.isBoundaryFrame y b hb n ?_⟩, fun y v => (h.isComplexTangency y v).trans ?_⟩
  · rw [h.range_eq]
    ext x
    constructor
    · exact fun hx => ⟨(hfg x).2 hx.1, fun h1 => hx.2 ((h0 x hx.1).1 h1)⟩
    · exact fun hx => ⟨(hfg x).1 hx.1, fun h1 => hx.2 ((h0 x ((hfg x).1 hx.1)).2 h1)⟩
  · exact (mul_pos_iff_of_pos_left hk).1 (hn.trans_eq (hd _ (hι y) n))
  · have h1 := hd _ (hι y) (Complex.I • (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y v))
    exact ⟨fun h2 => h1.trans_lt (mul_neg_of_pos_of_neg hk h2),
      fun h2 => (smul_neg_iff_of_pos_left hk).1 (h1.symm.trans_lt h2)⟩

/-- **Stein fillability by strictly plurisubharmonic functions**: a contact form is Stein fillable
exactly if it is carried by the boundary of a compact sublevel set of such a function, at a regular
value. -/
theorem isSteinFillable_iff_isSteinDomain (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    IsSteinFillable o α ↔ IsContactForm o α ∧
      ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : ChartedSpace (ℂ × ℂ) V)
        (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ω V) (ρ : V → ℝ) (c : ℝ) (ι : M → V),
        IsSteinFillable.IsSteinDomain ρ c ∧ IsContactBoundary ρ c o α ι := by
  refine and_congr_right fun _ => ?_
  refine exists_congr fun V => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun ρ => exists_congr fun c => exists_congr fun ι =>
      and_congr_right fun h => ?_
  have hreg : {x | ρ x = c ∧ mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x ≠ 0} = {x | ρ x = c} :=
    Set.ext fun x => and_iff_left_of_imp (h.2.2.2 x)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, h4.trans hreg.symm, h5⟩, h6⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4.trans hreg, h5, h6⟩

/-- **Stein fillability by Morse functions**: a contact form is Stein fillable exactly if it is
carried by the boundary of the compact domain of a Morse function all of whose levels are contact,
off the critical points. -/
theorem isSteinFillable_iff_isSteinMorse (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    IsSteinFillable o α ↔ IsContactForm o α ∧
      ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : ChartedSpace (ℂ × ℂ) V)
        (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ω V) (f : V → ℝ) (ι : M → V),
        IsSteinMorse f ∧ IsContactBoundary f 1 o α ι := by
  rw [isSteinFillable_iff_isSteinDomain]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨V, _, _, _, _, ρ, c, ι, h, hι⟩
    obtain ⟨f, hf, hle, h0, hpsh, hnd, heq, k, hk, hd⟩ :=
      exists_isStrictlyPlurisubharmonicAt_morse h
    refine ⟨V, ‹_›, ‹_›, ‹_›, ‹_›, f, ι, ⟨hf, ?_, h0, fun x hx => ?_, hnd,
      fun t ht N _ _ _ oN j hj => ?_⟩, hι.of_mfderiv_eq heq hk hd⟩
    · simpa only [hle] using h.2.1
    · have h2 := (heq x).1 hx
      refine fun h1 => h.2.2.2 x h2 (ContinuousLinearMap.ext fun v => ?_)
      exact (mul_eq_zero.1 ((hd x h2 v).symm.trans (DFunLike.congr_fun h1 v))).resolve_left hk.ne'
    · refine (hj.exists_isContactForm_iff hf).2 fun y v hv _ _ => hpsh (j y) ?_ v hv
      exact (hj.range_eq.subset (mem_range_self y)).1.trans_le ht
  · rintro ⟨V, _, _, _, _, f, ι, h, hι⟩
    have hpos (x : V) (hx : f x ≤ 1) (hdx : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x ≠ 0) :
        IsPseudoconvexAt f x := by
      obtain ⟨N, _, _, _, oN, j, hj⟩ := exists_isRegularLevel h.contMDiff (f x)
      obtain ⟨y, rfl⟩ := hj.range_eq.superset ⟨rfl, hdx⟩
      exact (hj.exists_isContactForm_iff h.contMDiff).1 (h.isContact _ hx N oN j hj) y
    obtain ⟨ρ, hρ, heq, k, hk, hd⟩ := exists_isSteinDomain h.contMDiff h.isCompact h.regular
      h.nondegenerate hpos
    exact ⟨V, ‹_›, ‹_›, ‹_›, ‹_›, ρ, 1, ι, hρ, hι.of_mfderiv_eq heq hk hd⟩

end RefinedNotions
