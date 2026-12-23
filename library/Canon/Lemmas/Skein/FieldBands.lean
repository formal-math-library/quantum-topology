/-
Bands along given closed curves in the direction of a vector field.
-/
import Canon.Lemmas.Manifold.CompactCutoff
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Fibred.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Links framed by a vector field

Disjoint closed curves in a manifold which are nowhere tangent to a vector field are the cores of
bands in the direction of the field: the flow of the field moves the curves along short bands.

## Main result

* `Skein.Fibred.IsCoreSystem.exists_isBandFamily_of_field`: the bands.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- The differential of a map of the plane from its two partial differentials. -/
theorem mfderiv_apply_eq_add {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (s : ℝ)
    {c c' : E} (hc : (show E from mfderiv 𝓘(ℝ, ℝ) I (fun s => g (s, 0)) s (1 : ℝ)) = c)
    (hc' : (show E from mfderiv 𝓘(ℝ, ℝ) I (fun t => g (s, t)) 0 (1 : ℝ)) = c') (x : ℝ × ℝ) :
    (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) x) = x.1 • c + x.2 • c' := by
  have hd := (hg.mdifferentiable (by simp) (s, 0)).hasMFDerivAt
  have h1 : HasFDerivAt (fun s : ℝ => (s, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const 0 s)
  have h2 : HasFDerivAt (fun t : ℝ => (s, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const s 0).prodMk (hasFDerivAt_id 0)
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)
  have e1 : D (1, 0) = c :=
    (DFunLike.congr_fun (hd.comp s h1.hasMFDerivAt).mfderiv (1 : ℝ)).symm.trans hc
  have e2 : D (0, 1) = c' :=
    (DFunLike.congr_fun (hd.comp (0 : ℝ) h2.hasMFDerivAt).mfderiv (1 : ℝ)).symm.trans hc'
  have e : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by simp
  change D x = _
  rw [← e1, ← e2, ← map_smul, ← map_smul, ← map_add, ← e]

/-- **Links framed by a field.** -/
theorem IsCoreSystem.exists_isBandFamily_of_field {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    {v : ∀ x : M, TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I M))
    (hcv : ∀ i s, LinearIndependent ℝ ![(show E from mfderiv 𝓘(ℝ, ℝ) I (c i) s (1 : ℝ)),
      (show E from v (c i s))]) :
    ∃ (b : Fin n → ℝ × ℝ → M) (ε : ℝ), 0 < ε ∧ IsBandFamily I b ∧ (∀ i s, b i (s, 0) = c i s) ∧
      ∀ i s, (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (0, 1)) =
        ε • (show E from v (c i s)) := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := hc
  have hK : IsCompact (⋃ i, range (c i)) := isCompact_iUnion fun i =>
    Function.Periodic.compact_of_continuous (hper i) one_ne_zero (hsm i).continuous
  obtain ⟨f, hf, hfc, hfU, hf1, -⟩ := Manifold.exists_contMDiff_eq_one_nhdsSet I hK
    (I.isOpen_interior (M := M) (n := ∞) (by simp)) (iUnion_subset fun i => by
      rintro _ ⟨s, rfl⟩
      exact hint i s)
  let w : ∀ x : M, TangentSpace I x := fun x => f x • v x
  have hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M) := hf.smul_section hv
  have hwc (i : Fin n) (s : ℝ) : w (c i s) = v (c i s) := by
    have h := (hf1.filter_mono (nhds_le_nhdsSet (mem_iUnion.2 ⟨i, mem_range_self s⟩))).self_of_nhds
    simp only [w, h, one_smul]
  obtain ⟨Θ, hΘ, hΘ0, hΘw, -⟩ := Manifold.exists_contMDiff_flow hw hfc (fun x hx => hfU hx)
    fun x hx => by simp only [w, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  let g (a : ℝ) (i : Fin n) (p : ℝ × ℝ) : M := Θ (p.2 * a) (c i p.1)
  have hg (a : ℝ) (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g a i) :=
    hΘ.comp ((contDiff_snd.mul contDiff_const).contMDiff.prodMk
      ((hsm i).comp contDiff_fst.contMDiff))
  have hgc (a : ℝ) (i : Fin n) (s : ℝ) : g a i (s, 0) = c i s := by
    simp only [g, zero_mul, hΘ0]
  have hD (a : ℝ) (i : Fin n) (s : ℝ) (x : ℝ × ℝ) :
      (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (g a i) (s, 0) x) =
        x.1 • (show E from mfderiv 𝓘(ℝ, ℝ) I (c i) s (1 : ℝ)) +
          x.2 • a • (show E from v (c i s)) := by
    refine mfderiv_apply_eq_add (hg a i) s ?_ ?_ x
    · rw [show (fun s => g a i (s, 0)) = c i from funext (hgc a i)]
      rfl
    · refine (DFunLike.congr_fun ((hΘw (c i s)).comp_mul a 0).mfderiv (1 : ℝ)).trans
        ((one_smul ℝ _).trans ?_)
      exact congrArg (fun x : E => a • x)
        ((congrArg (fun x => (show E from w x)) (hgc a i s)).trans (hwc i s))
  have hgerm : IsBandGerm I (g 1) := by
    refine ⟨hg 1, fun i s t => congrArg (Θ (t * 1)) (hper i s), fun i s => ?_, fun i j s s' h => ?_,
      fun i s => ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have h1 := (hD 1 i s x).symm.trans hx
      rw [one_smul] at h1
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hcv i s) _ _ h1
      exact Prod.ext h1 h2
    · rw [hgc, hgc] at h
      exact hinj i j s s' h
    · rw [hgc]
      exact hint i s
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => g 1)
    (fun i => (hg 1 i).comp contDiff_snd.contMDiff) (fun _ _ => hgerm)
  have hthin : thinBand ε (g 1) = g ε := funext fun i => funext fun p => by
    refine (thinBand_apply ε (g 1) i p.1 p.2).trans ?_
    simp only [g, mul_one, mul_comm]
  refine ⟨g ε, ε, hε, hthin ▸ hfam 0 (left_mem_Icc.2 zero_le_one) ε hε le_rfl, hgc ε, fun i s => ?_⟩
  rw [hD, zero_smul, zero_add, one_smul]

end Skein.Fibred
