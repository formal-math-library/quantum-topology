/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.CableClass
import Canon.Lemmas.Skein.Transparency.LinkIsotopy

/-!
# The skein algebra of a surface at `A = ±1` is commutative

When `A ^ 2 = 1` every component of a link is transparent: it is threaded by `T₁ = X`, so a link
may be pushed through another one.  Pushing the lower factor of a product up through the upper
one shows that the skein algebra over `ℂ` of every Hausdorff oriented surface is commutative.

## Main result

* `Skein.SkeinAlgebra.mul_comm_of_sq_eq_one`: the skein algebra over `ℂ` is commutative when
  `A ^ 2 = 1`.
-/

open scoped Manifold ContDiff
open Set Polynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F) (A : ℂˣ)

/-- Threading `T₁` and `X` along a family of bands gives the class of the link that it sweeps. -/
theorem threadFamily_chebyshev_one_append {n k : ℕ}
    {b : Fin (n + k) → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (hU : (U : Set (F × ℝ)) = bandSet b) :
    threadFamily (thickenedOrientation o) A
        (Fin.append (fun _ : Fin n => Chebyshev.C ℂ ((1 : ℕ) : ℤ)) (fun _ : Fin k => X)) b =
      SkeinModule.mk (thickenedOrientation o) ℂ A U := by
  have hP : (Fin.append (fun _ : Fin n => Chebyshev.C ℂ ((1 : ℕ) : ℤ)) (fun _ : Fin k => X)) =
      fun i : Fin (n + k) => (X : ℂ[X]) ^ (fun _ : Fin (n + k) => 1) i := by
    funext i
    induction i using Fin.addCases with
    | left i => simp
    | right i => simp
  rw [hP]
  exact (threadSum_X_pow (R := ℂ) (fun _ : Fin (n + k) => 1) _).trans
    (congrArg _ (cable_one hb U hU))

/-- Two framed links commute in the skein algebra over `ℂ` when `A ^ 2 = 1`. -/
theorem SkeinAlgebra.mk_mul_mk_comm_of_sq_eq_one (hE : Module.finrank ℝ E = 2)
    (hA : (A : ℂ) ^ 2 = 1) (L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    SkeinModule.mk (thickenedOrientation o) ℂ A L * SkeinModule.mk (thickenedOrientation o) ℂ A L' =
      SkeinModule.mk (thickenedOrientation o) ℂ A L' *
        SkeinModule.mk (thickenedOrientation o) ℂ A L := by
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨k, c, hc, hL'⟩ := L'.exists_bands
  -- `L` is squeezed to the heights between `0` and `1`; `L'` goes from below `0` to above `1`
  let h : ℝ → ℝ := fun t => Height.up (Height.down t)
  let g : ℝ → ℝ := fun t => Height.up t + 1
  have hh : ContDiff ℝ ∞ h := Height.contDiff_up.comp Height.contDiff_down
  have hhd : ∀ t, 0 < deriv h t := fun t => by
    have e : deriv h t = deriv Height.up (Height.down t) * deriv Height.down t :=
      deriv_comp t (Height.contDiff_up.differentiable (by simp) _)
        (Height.contDiff_down.differentiable (by simp) _)
    rw [e]
    exact mul_pos (Height.deriv_up_pos _) (Height.deriv_down_pos _)
  have hg : ContDiff ℝ ∞ g := Height.contDiff_up.add contDiff_const
  have hgd : ∀ t, 0 < deriv g t := fun t => by
    have e : deriv g t = deriv Height.up t := deriv_add_const (f := Height.up) (1 : ℝ)
    rw [e]
    exact Height.deriv_up_pos t
  have hh0 : ∀ s, 0 < h s := fun s => Height.up_pos _
  have hh1 : ∀ s, h s < 1 := fun s => Real.exp_lt_one_iff.2 (Height.down_neg s)
  have hg1 : ∀ s, 1 < g s := fun s => by
    have := Height.up_pos s
    simp only [g]
    linarith
  let G : ℝ → Fin k → ℝ × ℝ → F × ℝ := fun u i p =>
    ((c i p).1, Height.mix Height.down g (u - 1) (c i p).2)
  let b₁ : Fin n → ℝ × ℝ → F × ℝ := fun i p => ((b i p).1, h (b i p).2)
  have hb₁ := hb.prodMap_id hh hhd
  have hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => G q.1 j q.2 := fun j =>
    Height.contMDiff_family_vector_const
      (H := fun q : ℝ × ℝ => Height.mix Height.down g (q.1 - 1) q.2)
      ((Height.contDiff_mix Height.contDiff_down hg).comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)) (hc.1 j)
  have hband : ∀ t ∈ Icc (1 : ℝ) 2, IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (G t) := fun t _ =>
    hc.prodMap_id (Height.contDiff_mix_apply Height.contDiff_down hg _)
      (Height.deriv_mix_pos (Height.contDiff_down.differentiable (by simp))
        (hg.differentiable (by simp)) Height.deriv_down_pos hgd _)
  have hG1 : G 1 = fun i p => ((c i p).1, Height.down (c i p).2) := by
    funext i p
    simp [G, Height.mix_zero]
  have hG2 : G 2 = fun i p => ((c i p).1, g (c i p).2) := by
    funext i p
    simp [G, show (2 : ℝ) - 1 = 1 by norm_num, Height.mix_one]
  have hu₁ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Fin.append b₁ (G 1)) := by
    rw [hG1]
    exact hb.append_prodMap_id hc hh hhd Height.contDiff_down Height.deriv_down_pos
      fun s t e => by linarith [hh0 s, Height.down_neg t]
  have hu₂ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Fin.append b₁ (G 2)) := by
    rw [hG2]
    exact hb.append_prodMap_id hc hh hhd hg hgd fun s t e => by linarith [hh1 s, hg1 t]
  have hc₁ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (G 1) := hband 1 ⟨le_rfl, one_le_two⟩
  have hc₂ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (G 2) := hband 2 ⟨one_le_two, le_rfl⟩
  let L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, n, b₁, hb₁, rfl⟩
  let M₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, k, G 1, hc₁, rfl⟩
  let M₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, k, G 2, hc₂, rfl⟩
  let U₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, n + k, _, hu₁, rfl⟩
  let U₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, n + k, _, hu₂, rfl⟩
  have himage : ∀ (m : ℕ) (a : Fin m → ℝ × ℝ → F × ℝ) (f : ℝ → ℝ),
      bandSet (fun i p => ((a i p).1, f (a i p).2)) = Prod.map id f '' bandSet a := fun m a f =>
    TangleStack.bandSet_comp (Prod.map id f) a
  have eL : SkeinModule.mk (thickenedOrientation o) ℂ A L₁ =
      SkeinModule.mk (thickenedOrientation o) ℂ A L :=
    SkeinModule.mk_eq_of_isotopic _ ℂ A (FramedLink.bandIsotopic_heightChange (L := L) hh hhd
      contDiff_id Height.deriv_id_pos
      ((himage n b h).trans (congrArg _ hL.symm)) (by simp)).isotopic
  have eM₁ : SkeinModule.mk (thickenedOrientation o) ℂ A M₁ =
      SkeinModule.mk (thickenedOrientation o) ℂ A L' :=
    SkeinModule.mk_eq_of_isotopic _ ℂ A (FramedLink.bandIsotopic_down (L := L') (by
      show bandSet (G 1) = _
      rw [hG1, himage k c Height.down]
      exact congrArg _ hL'.symm)).isotopic
  have eM₂ : SkeinModule.mk (thickenedOrientation o) ℂ A M₂ =
      SkeinModule.mk (thickenedOrientation o) ℂ A L' :=
    SkeinModule.mk_eq_of_isotopic _ ℂ A (FramedLink.bandIsotopic_heightChange (L := L') hg hgd
      contDiff_id Height.deriv_id_pos (by
        show bandSet (G 2) = _
        rw [hG2, himage k c g]
        exact congrArg _ hL'.symm) (by simp)).isotopic
  have key := threadFamily_chebyshev_append_eq_of_linkIsotopy hE3 (thickenedOrientation o) A
    Nat.one_pos (by rw [pow_one, show 4 = 2 * 2 from rfl, pow_mul, hA, one_pow])
    (by rw [mul_one, hA]) hG hband hb₁ hu₁ hu₂
  rw [threadFamily_chebyshev_one_append o A hu₁ U₁ rfl,
    threadFamily_chebyshev_one_append o A hu₂ U₂ rfl] at key
  have p₁ : SkeinModule.mk (thickenedOrientation o) ℂ A L₁ *
      SkeinModule.mk (thickenedOrientation o) ℂ A M₁ =
      SkeinModule.mk (thickenedOrientation o) ℂ A U₁ := by
    refine SkeinAlgebra.mk_mul_mk_of_above o ℂ A (fun p hp q hq _ => ?_)
      (TangleStack.bandSet_append b₁ (G 1))
    obtain ⟨i, s, t, -, rfl⟩ := hp
    obtain ⟨j, s', t', -, rfl⟩ := hq
    rw [hG1]
    exact (Height.down_neg _).trans (hh0 _)
  have p₂ : SkeinModule.mk (thickenedOrientation o) ℂ A M₂ *
      SkeinModule.mk (thickenedOrientation o) ℂ A L₁ =
      SkeinModule.mk (thickenedOrientation o) ℂ A U₂ := by
    refine SkeinAlgebra.mk_mul_mk_of_above o ℂ A (fun p hp q hq _ => ?_)
      ((TangleStack.bandSet_append b₁ (G 2)).trans (Set.union_comm _ _))
    obtain ⟨i, s, t, -, rfl⟩ := hp
    obtain ⟨j, s', t', -, rfl⟩ := hq
    rw [hG2]
    exact (hh1 _).trans (hg1 _)
  rw [← eL]
  nth_rewrite 1 [← eM₁]
  rw [← eM₂, p₁, p₂]
  exact key

/-- **The skein algebra at `A = ±1` is commutative.**  For every Hausdorff oriented surface the
skein algebra over `ℂ`, with the stacking product, is commutative when `A ^ 2 = 1`. -/
theorem SkeinAlgebra.mul_comm_of_sq_eq_one
    (hE : Module.finrank ℝ E = 2) (hA : (A : ℂ) ^ 2 = 1)
    (x y : SkeinAlgebra o ℂ A) : x * y = y * x := by
  have key : ∀ L (y : SkeinAlgebra o ℂ A),
      SkeinModule.mk (thickenedOrientation o) ℂ A L * y =
        y * SkeinModule.mk (thickenedOrientation o) ℂ A L := by
    intro L y
    have hy : y ∈ Submodule.span ℂ (range (SkeinModule.mk (thickenedOrientation o) ℂ A)) := by
      rw [SkeinModule.span_range_mk]
      trivial
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨L', rfl⟩ := hz
      exact mk_mul_mk_comm_of_sq_eq_one o A hE hA L L'
    | zero => rw [mul_zero, zero_mul]
    | add z w _ _ hz hw => rw [mul_add, add_mul, hz, hw]
    | smul a z _ hz => rw [mul_smul_comm, smul_mul_assoc, hz]
  have hx : x ∈ Submodule.span ℂ (range (SkeinModule.mk (thickenedOrientation o) ℂ A)) := by
    rw [SkeinModule.span_range_mk]
    trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨L, rfl⟩ := hz
    exact key L y
  | zero => rw [mul_zero, zero_mul]
  | add z w _ _ hz hw => rw [mul_add, add_mul, hz, hw]
  | smul a z _ hz => rw [mul_smul_comm, smul_mul_assoc, hz]

end Skein
