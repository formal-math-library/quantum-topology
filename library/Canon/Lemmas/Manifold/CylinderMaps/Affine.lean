import Canon.Lemmas.Manifold.CylinderMaps
import Canon.Lemmas.Manifold.IntervalOverPoint

/-!
# Affine maps of a cylinder

The maps `(y, t) ↦ (y, a + c t)` of the cylinder `M × [0, 1]` over a manifold `M` without
boundary: smoothness, the derivative, and the image.
-/

open Set Topology Manifold Fact.Manifold IntervalOverPoint
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Cylinder

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {a c : ℝ}

omit [TopologicalSpace M] in
/-- The height of the image of a point under an affine map of the cylinder that keeps it inside
itself. -/
theorem coe_affine_snd (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1)
    (p : M × Icc (0 : ℝ) 1) : ((affine a c p).2 : ℝ) = a + c * p.2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (h p.2 p.2.2))

/-- An affine map of the interval that keeps it inside itself is smooth. -/
private theorem contMDiff_projIcc_affine (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
      fun t : Icc (0 : ℝ) 1 => projIcc (0 : ℝ) 1 zero_le_one (a + c * t) := by
  have hk : ContDiff ℝ ∞ fun r : ℝ => a + c * r := by fun_prop
  refine contMDiff_iff_comp_subtypeVal_Icc.2 ⟨?_, ?_⟩
  · exact continuous_projIcc.comp (continuous_const.add (continuous_const.mul
      continuous_subtype_val))
  · exact (hk.comp_contMDiff contMDiff_subtypeVal_Icc).congr fun t =>
      congrArg Subtype.val (projIcc_of_mem zero_le_one (h t t.2))

/-- The derivative of an affine map of the interval: multiplication by the slope, up to the signs
of the preferred charts. -/
private theorem mfderiv_projIcc_affine (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1)
    (t : Icc (0 : ℝ) 1) (w : TangentSpace (𝓡∂ 1) t) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun t : Icc (0 : ℝ) 1 => projIcc (0 : ℝ) 1 zero_le_one (a + c * t))
        t w =
      (c * (chartSign t * chartSign (projIcc (0 : ℝ) 1 zero_le_one (a + c * t)))) • w := by
  set g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t => projIcc (0 : ℝ) 1 zero_le_one (a + c * t)
    with hg
  have hgd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) g t :=
    (contMDiff_projIcc_affine h).mdifferentiableAt (by simp)
  have hval : ∀ s, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s :=
    fun s => (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have hd : HasFDerivAt (fun r : ℝ => a + c * r) (c • ContinuousLinearMap.id ℝ ℝ) (t : ℝ) :=
    ((hasFDerivAt_id (t : ℝ)).const_smul c).const_add a
  have hk : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a + c * r) (t : ℝ) :=
    hd.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp t (hval (g t)) hgd
  have h2 : Subtype.val ∘ g = (fun r : ℝ => a + c * r) ∘ Subtype.val :=
    funext fun s => congrArg Subtype.val (projIcc_of_mem zero_le_one (h s s.2))
  have h3 := mfderiv_comp t hk (hval t)
  rw [h2, h3, mfderiv_eq_fderiv, hd.fderiv] at h1
  have h4 : c * (chartSign t * WithLp.ofLp w 0) =
      chartSign (g t) * WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡∂ 1) g t w) 0 := by
    have h5 := congrArg (fun L => L w) h1
    rw [← mfderiv_subtypeVal t w, ← mfderiv_subtypeVal (g t)]
    exact h5
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  change WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡∂ 1) g t w) 0 =
    c * (chartSign t * chartSign (g t)) * WithLp.ofLp w 0
  have h6 := congrArg (fun r => chartSign (g t) * r) h4
  simp only [← mul_assoc, chartSign_mul_self, one_mul] at h6
  rw [← h6]
  ring

/-- An affine map of the cylinder that keeps it inside itself is smooth. -/
theorem contMDiff_affine (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (affine (M := M) a c) :=
  contMDiff_fst.prodMk ((contMDiff_projIcc_affine h).comp contMDiff_snd)

/-- The derivative of an affine map of the cylinder: the identity along `M`, and multiplication
by `c` along the interval, up to the signs of the preferred charts of the interval. -/
theorem mfderiv_affine (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1)
    (p : M × Icc (0 : ℝ) 1) (v : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) p) :
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (affine a c) p v =
      (v.1, (c * (chartSign p.2 * chartSign (affine a c p).2)) • v.2) := by
  have hg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1)
      (fun t : Icc (0 : ℝ) 1 => projIcc (0 : ℝ) 1 zero_le_one (a + c * t)) p.2 :=
    (contMDiff_projIcc_affine h).mdifferentiableAt (by simp)
  have h1 := mfderiv_prodMap (I := 𝓡 n) (I' := 𝓡∂ 1) (J := 𝓡 n) (J' := 𝓡∂ 1) (p := p)
    (f := (id : M → M)) mdifferentiableAt_id hg
  have h2 : affine (M := M) a c =
      Prod.map id fun t : Icc (0 : ℝ) 1 => projIcc (0 : ℝ) 1 zero_le_one (a + c * t) := rfl
  rw [h2, h1, mfderiv_id]
  exact Prod.ext rfl (mfderiv_projIcc_affine h p.2 v.2)

omit [TopologicalSpace M] in
/-- An affine map of the cylinder with nonzero slope that keeps it inside itself is injective. -/
theorem injective_affine (hc : c ≠ 0) (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (affine (M := M) a c) := by
  intro p q hpq
  have h2 := congrArg (fun r : M × Icc (0 : ℝ) 1 => (r.2 : ℝ)) hpq
  simp only [coe_affine_snd h] at h2
  have h1 : (affine a c p).1 = (affine a c q).1 := congrArg Prod.fst hpq
  exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ hc (add_left_cancel h2)))

/-- An affine map of the cylinder with `c ≠ 0` that keeps it inside itself is a closed
embedding. -/
theorem isClosedEmbedding_affine [CompactSpace M] [T2Space M] (hc : c ≠ 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    IsClosedEmbedding (affine (M := M) a c) :=
  (continuous_fst.prodMk (continuous_projIcc.comp (continuous_const.add (continuous_const.mul
    (continuous_subtype_val.comp continuous_snd))))).isClosedEmbedding (injective_affine hc h)

omit [TopologicalSpace M] in
/-- The image of an increasing affine map of the cylinder: the part between the heights `a` and
`a + c`. -/
theorem range_affine (hc : 0 < c) (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    range (affine (M := M) a c) = {p | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ a + c} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rw [Set.mem_ofPred_eq, coe_affine_snd h]
    have h0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    have h1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have ht : ((p.2 : ℝ) - a) / c ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 h1) hc.le, (div_le_one hc).2 (by linarith)⟩
    refine ⟨(p.1, ⟨((p.2 : ℝ) - a) / c, ht⟩), Prod.ext rfl (Subtype.ext ?_)⟩
    refine (coe_affine_snd h (p.1, ⟨((p.2 : ℝ) - a) / c, ht⟩)).trans ?_
    change a + c * (((p.2 : ℝ) - a) / c) = p.2
    rw [mul_div_cancel₀ _ hc.ne']
    ring

end Manifold.Cylinder
