import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndModel
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.EndChart

/-!
# Straightening the end

Going up the cusp of the pair at parameter one, the bent coordinate of a slice is first kept; then,
where the height is set by the depth alone, it is switched along the path to the sheared horizontal
coordinate of the regular pair; higher up the height becomes the true height. This gives an
equivariant injective map of the high part of the cusp which is the model high up and develops
into the developing map lower down.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsEndCoordinate.exists_straightening`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups

namespace Canon.DeformedEnd

/-- A shear with equal moduli is the identity. -/
theorem shearBase_self {τ : ℂ} (h : τ.im ≠ 0) (z : ℂ) : shearBase τ τ z = z := by
  apply Complex.ext <;> simp [shearBase, h]

/-- A shear onto a modulus off the real axis is injective. -/
theorem shearBase_injective {τ₀ τ : ℂ} (h₀ : τ₀.im ≠ 0) (h : τ.im ≠ 0) :
    Function.Injective (shearBase τ₀ τ) := by
  intro a b hab
  have him := congrArg Complex.im hab
  have hre := congrArg Complex.re hab
  simp [shearBase, h] at him hre
  have hi : a.im = b.im := by field_simp at him; linarith
  exact Complex.ext (by rw [hi] at hre; linarith) hi

end Canon.DeformedEnd

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt LatticeCusp DeformedEnd
open scoped QuadraticAlgebra

/-- The high points of small depth. -/
def cuspSet : Set UpperHalfSpace3 := {p | 2 < p.height ∧ depth p < sliceBound}

/-- The high points of small depth form an open set. -/
theorem isOpen_cuspSet : IsOpen cuspSet :=
  (isOpen_lt continuous_const continuous_height).inter (isOpen_lt continuous_depth continuous_const)

namespace IsEndCoordinate

variable {Q : ℝ → Parameters} {u w : ℝ → ℂ} {K : ℝ × ℝ × ℂ → ℂ} {T : ℝ → ℂ}
  (hQ : IsEndPath Q u w) (hK : IsEndCoordinate Q u w K T)
include hQ hK

/-- There is a continuous injective map of the high points of small depth which turns the cusp
shifts into translations by `n + j T`, is the sheared model high up, and below is bent to the
scaled developing map. -/
theorem exists_straightening : ∃ (Ψ : UpperHalfSpace3 → UpperHalfSpace3) (H₀ : ℝ),
    ContinuousOn Ψ cuspSet ∧ InjOn Ψ cuspSet ∧
      (∀ p ∈ cuspSet, ∀ n j : ℤ, Ψ (toGroup (cuspShift n j) • p) =
        translationMatrix (n * 1 + j * T 1) • Ψ p) ∧
      (∀ p ∈ cuspSet, 3 * sliceBound / 4 < depth p →
        (bend (u 1) (Ψ p)).base = endScale (u 1) * ((Q 1).developing p).base ∧
          (bend (u 1) (Ψ p)).height = ‖endScale (u 1)‖ * ((Q 1).developing p).height) ∧
      ∀ p : UpperHalfSpace3, H₀ < p.height →
        p ∈ cuspSet ∧ Ψ p = shearPoint (toComplex longitude) (T 1) p := by
  have hB : (0 : ℝ) < sliceBound := by norm_num [sliceBound]
  set B := sliceBound with hBdef
  obtain ⟨e₁, he₁⟩ : ∃ e, e = 3 * B / 4 := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e, e = B / 2 := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ e, e = B / 4 := ⟨_, rfl⟩
  have h₂ : e₂ ∈ Ioo 0 B := ⟨by linarith, by linarith⟩
  -- the height to pass
  obtain ⟨C, hC, hcov⟩ := exists_compact_fundamental
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, endHeight Q u K (1, e₂, z) ≤ M := by
    have hc : Continuous fun z => endHeight Q u K (1, e₂, z) :=
      (continuousOn_endHeight hQ hK.continuousOn).comp_continuous
        (f := fun z : ℂ => ((1 : ℝ), e₂, z))
        (by fun_prop) fun _ => ⟨trivial, h₂, trivial⟩
    obtain ⟨M, hM⟩ := hC.bddAbove_image hc.continuousOn
    refine ⟨M, fun z => ?_⟩
    obtain ⟨y, hy, n, j, rfl⟩ := hcov z
    have h1 : Function.Periodic (fun z => endHeight Q u K (1, e₂, z)) 1 := fun z =>
      (hK.endHeight_add hQ 1 h₂ z).1
    have h2 : Function.Periodic (fun z => endHeight Q u K (1, e₂, z)) (toComplex longitude) :=
      fun z => (hK.endHeight_add hQ 1 h₂ z).2
    have h := ((h2.int_mul j) (y + n * 1)).trans ((h1.int_mul n) y)
    rw [← add_assoc]
    exact h.trans_le (hM ⟨y, hy, rfl⟩)
  set c := (max M (1 / e₃) + 1) / (e₁ - e₂) with hc
  have hc0 : 0 < c := by
    have he : (0 : ℝ) < 1 / e₃ := div_pos one_pos (by linarith)
    exact div_pos (by linarith [le_max_right M (1 / e₃)]) (by linarith)
  set ρ : ℝ → ℝ := fun e => c * (e₁ - e) with hρ
  have hρanti : StrictAnti ρ := fun a b hab => mul_lt_mul_of_pos_left (by linarith) hc0
  have hρ₂ : M < ρ e₂ ∧ 1 / e₃ < ρ e₂ := by
    have : ρ e₂ = max M (1 / e₃) + 1 := by
      simp only [hρ, hc]
      rw [div_mul_cancel₀ _ (by linarith)]
    constructor <;> linarith [le_max_left M (1 / e₃), le_max_right M (1 / e₃)]
  have hhigh : ∀ p ∈ cuspSet, p.height ≤ 1 / depth p := fun p hp => by
    obtain ⟨-, -, -, -, -, -, -, -, hle, -⟩ := exists_heavyCorner hp.1
    rw [le_div_iff₀ p.height_pos] at hle
    rwa [le_div_iff₀ (depth_pos p), mul_comm]
  set μ : ℝ → ℝ := fun e => max 0 (min 1 ((e - e₃) / (e₂ - e₃))) with hμ
  have hμ1 : ∀ e, e₂ ≤ e → μ e = 1 := fun e he => by
    have : 1 ≤ (e - e₃) / (e₂ - e₃) := (one_le_div (by linarith)).2 (by linarith)
    simp [hμ, min_eq_left this]
  have hμ0 : ∀ e, e ≤ e₃ → μ e = 0 := fun e he => by
    have : (e - e₃) / (e₂ - e₃) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [hμ, min_eq_right (this.trans zero_le_one), this]
  set β : UpperHalfSpace3 → ℂ := fun p =>
    shearBase (T (μ (depth p))) (T 1) (K (μ (depth p), depth p, p.base)) with hβ
  set α : UpperHalfSpace3 → ℝ := fun p =>
    if e₂ ≤ depth p then endHeight Q u K (1, depth p, p.base) else p.height with hα
  have hαpos : ∀ p, 0 < α p := fun p => by
    simp only [hα]; split_ifs
    exacts [endHeight_pos hQ _, p.height_pos]
  let Ψ : UpperHalfSpace3 → UpperHalfSpace3 := fun p =>
    ⟨β p, max (ρ (depth p)) (α p), lt_max_of_lt_right (hαpos p)⟩
  have hcoord : ∀ p ∈ cuspSet, depth p ∈ Ioo 0 B ∧ slicePoint (depth p) p.base = p := fun p hp =>
    ⟨⟨depth_pos p, hp.2⟩, slicePoint_eq hp.1 hp.2⟩
  have him := hK.im_modulus_ne_zero hQ
  -- the regimes
  have hupper : ∀ p ∈ cuspSet, e₂ ≤ depth p → max (ρ (depth p)) (α p) ≤ ρ e₂ := fun p hp he => by
    refine max_le (hρanti.antitone he) ?_
    rw [hα]; simp only [if_pos he]
    rcases he.eq_or_lt with h | h
    · rw [← h]; exact (hM _).trans hρ₂.1.le
    · obtain ⟨z, hz⟩ := (hK.bijective hQ 1 h₂).2 (K (1, depth p, p.base))
      exact ((hK.endHeight_lt hQ 1 h₂ (hcoord p hp).1 h hz).le.trans (hM z)).trans hρ₂.1.le
  have hmid : ∀ p ∈ cuspSet, e₃ ≤ depth p → depth p < e₂ → max (ρ (depth p)) (α p) = ρ (depth p) :=
    fun p hp h3 h2 => by
      refine max_eq_left ?_
      rw [hα]; simp only [if_neg (not_le.2 h2)]
      calc p.height ≤ 1 / depth p := hhigh p hp
        _ ≤ 1 / e₃ := one_div_le_one_div_of_le (by linarith) h3
        _ ≤ ρ (depth p) := hρ₂.2.le.trans (hρanti.antitone h2.le)
  have hfall : ∀ p ∈ cuspSet, ∀ q ∈ cuspSet, depth p < depth q → β p = β q →
      max (ρ (depth q)) (α q) < max (ρ (depth p)) (α p) := by
    intro p hp q hq hlt hb
    rcases le_or_gt e₂ (depth p) with h2 | h2
    · have h2q : e₂ ≤ depth q := h2.trans hlt.le
      have hKeq : K (1, depth p, p.base) = K (1, depth q, q.base) := by
        simpa [hβ, hμ1 _ h2, hμ1 _ h2q, shearBase_self (him 1)] using hb
      refine max_lt_max (hρanti hlt) ?_
      simp only [hα, if_pos h2, if_pos h2q]
      exact hK.endHeight_lt hQ 1 (hcoord p hp).1 (hcoord q hq).1 hlt hKeq
    · have hpρ : ρ e₂ < max (ρ (depth p)) (α p) := lt_max_of_lt_left (hρanti h2)
      rcases le_or_gt e₂ (depth q) with h2q | h2q
      · exact (hupper q hq h2q).trans_lt hpρ
      rcases le_or_gt e₃ (depth q) with h3q | h3q
      · rw [hmid q hq h3q h2q]
        exact lt_max_of_lt_left (hρanti hlt)
      · have hz : p.base = q.base := by
          have h := shearBase_injective (him 0) (him 1) (by
            simpa [hβ, hμ0 _ h3q.le, hμ0 _ (hlt.trans h3q).le] using hb)
          rwa [(hK.of_nonpos 0 le_rfl).2 _ (hcoord p hp).1,
            (hK.of_nonpos 0 le_rfl).2 _ (hcoord q hq).1] at h
        refine max_lt_max (hρanti hlt) ?_
        simp only [hα, if_neg (not_le.2 h2), if_neg (not_le.2 h2q)]
        refine not_le.1 fun hle => ?_
        rcases hle.eq_or_lt with heq | hh
        · exact hlt.ne (congrArg depth (UpperHalfSpace3.ext hz heq))
        · exact (strictAnti_depth hp.1 hh hz).not_gt hlt
  refine ⟨Ψ, max (c * e₁) (max (1 / e₃) 2), ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have hnhd := isOpen_cuspSet.mem_nhds hp
    have hd := continuous_depth.continuousAt (x := p)
    have hμc : Continuous fun q => μ (depth q) := by
      have := continuous_depth
      simp only [hμ]; fun_prop
    have htriple : ∀ {s : UpperHalfSpace3 → ℝ}, ContinuousAt s p →
        ContinuousAt (fun q => (s q, depth q, q.base)) p := fun hs =>
      hs.prodMk (hd.prodMk continuous_base.continuousAt)
    have hopen : IsOpen endDomain := isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)
    have hdom : ∀ s, ((s, depth p, p.base) : ℝ × ℝ × ℂ) ∈ endDomain := fun s =>
      ⟨trivial, (hcoord p hp).1, trivial⟩
    have hKc : ContinuousAt (fun q => K (μ (depth q), depth q, q.base)) p :=
      ContinuousAt.comp (g := K) (hK.continuousOn.continuousAt (hopen.mem_nhds (hdom _)))
        (htriple hμc.continuousAt)
    have hβc : ContinuousAt β p := by
      have hT := hK.continuous_modulus.continuousAt.comp (x := p) hμc.continuousAt
      simp only [hβ, shearBase]
      exact (Complex.continuous_ofReal.continuousAt.comp
        (Complex.continuous_re.continuousAt.comp hKc)).add
          ((Complex.continuous_ofReal.continuousAt.comp ((Complex.continuous_im.continuousAt.comp
            hKc).div (Complex.continuous_im.continuousAt.comp hT) (him _))).mul
            (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.comp
              (Complex.continuous_re.continuousAt.comp hT))))
    have hRc : ContinuousAt (fun q => endHeight Q u K (1, depth q, q.base)) p :=
      ContinuousAt.comp (g := endHeight Q u K)
        ((continuousOn_endHeight hQ hK.continuousOn).continuousAt (hopen.mem_nhds (hdom _)))
        (htriple continuousAt_const)
    have hρc : ContinuousAt (fun q => ρ (depth q)) p :=
      continuousAt_const.mul (continuousAt_const.sub hd)
    have hηc : ContinuousAt (fun q => max (ρ (depth q)) (α q)) p := by
      rcases lt_trichotomy (depth p) e₂ with h | h | h
      · refine ContinuousAt.congr
          (Filter.Tendsto.max hρc continuous_height.continuousAt :
            ContinuousAt (fun q => max (ρ (depth q)) q.height) p) ?_
        filter_upwards [hd.eventually_lt_const h] with q hq
        simp [hα, not_le.2 hq]
      · have h1 : endHeight Q u K (1, depth p, p.base) < ρ (depth p) := by
          rw [h]; exact (hM _).trans_lt hρ₂.1
        have h2 : p.height < ρ (depth p) := by
          rw [h]
          refine lt_of_le_of_lt ((hhigh p hp).trans ?_) hρ₂.2
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        refine hρc.congr ?_
        filter_upwards [hRc.eventually_lt hρc h1,
          continuous_height.continuousAt.eventually_lt hρc h2] with q hq1 hq2
        rw [max_eq_left]
        simp only [hα]; split_ifs <;> linarith
      · refine ContinuousAt.congr (Filter.Tendsto.max hρc hRc : ContinuousAt
          (fun q => max (ρ (depth q)) (endHeight Q u K (1, depth q, q.base))) p) ?_
        filter_upwards [hd.eventually_const_lt h] with q hq
        simp [hα, hq.le]
    refine (LatticeCusp.shear (0 : ℂ)).isInducing.continuousAt_iff.2 ?_
    refine hβc.prodMk (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    simpa [Function.comp_def, LatticeCusp.shear, Ψ] using hηc
  · -- injectivity
    intro p hp q hq hpq
    have hb : β p = β q := congrArg UpperHalfSpace3.base hpq
    have hh : max (ρ (depth p)) (α p) = max (ρ (depth q)) (α q) :=
      congrArg UpperHalfSpace3.height hpq
    rcases lt_trichotomy (depth p) (depth q) with h | h | h
    · exact absurd hh (hfall p hp q hq h hb).ne'
    · have hKeq : p.base = q.base := by
        simp only [hβ, ← h] at hb
        exact (hK.bijective hQ _ (hcoord p hp).1).1 (shearBase_injective (him _) (him 1) hb)
      rw [← (hcoord p hp).2, ← (hcoord q hq).2, h, hKeq]
    · exact absurd hh (hfall q hq p hp h hb.symm).ne
  · -- equivariance
    intro p hp n j
    have hd : depth (toGroup (cuspShift n j) • p) = depth p := depth_smul _ _
    have hb : (toGroup (cuspShift n j) • p).base =
        p.base + (n * 1 + j * toComplex longitude) := by
      rw [toGroup_cuspShift_smul, translationMatrix_smul_base]
    have hh : (toGroup (cuspShift n j) • p).height = p.height := by
      rw [toGroup_cuspShift_smul, translationMatrix_smul_height]
    ext1
    · rw [translationMatrix_smul_base]
      show β (toGroup (cuspShift n j) • p) = β p + _
      simp only [hβ, hd, hb]
      rw [hK.add_lattice _ (hcoord p hp).1]
      simp only [mul_one]
      exact shearBase_add (him _) _ _ n j
    · rw [translationMatrix_smul_height]
      show max (ρ (depth (toGroup (cuspShift n j) • p))) (α (toGroup (cuspShift n j) • p)) =
        max (ρ (depth p)) (α p)
      have hR : endHeight Q u K (1, depth p, p.base + (n * 1 + j * toComplex longitude)) =
          endHeight Q u K (1, depth p, p.base) := by
        have h1 : Function.Periodic (fun z => endHeight Q u K (1, depth p, z)) 1 := fun z =>
          (hK.endHeight_add hQ 1 (hcoord p hp).1 z).1
        have h2 : Function.Periodic (fun z => endHeight Q u K (1, depth p, z))
            (toComplex longitude) := fun z => (hK.endHeight_add hQ 1 (hcoord p hp).1 z).2
        rw [← add_assoc]
        exact ((h2.int_mul j) (p.base + n * 1)).trans ((h1.int_mul n) p.base)
      simp only [hα, hd, hb, hh, hR]
  · -- below
    intro p hp he
    have hlt : e₁ < depth p := by linarith
    have h2 : e₂ ≤ depth p := by linarith
    have hρneg : ρ (depth p) < 0 := mul_neg_of_pos_of_neg hc0 (by linarith)
    have hΨ : Ψ p = ⟨K (1, depth p, p.base), endHeight Q u K (1, depth p, p.base),
        endHeight_pos hQ _⟩ := by
      ext1
      · simp [Ψ, hβ, hμ1 _ h2, shearBase_self (him 1)]
      · have := endHeight_pos hQ (Q := Q) (u := u) (K := K) (1, depth p, p.base)
        simp only [Ψ, hα, if_pos h2, max_eq_right (hρneg.trans this).le]
    have hs : sliceImage Q 1 (depth p) p.base = (Q 1).developing p := by
      rw [sliceImage, (hcoord p hp).2]
    rw [hΨ, ← hs]
    refine ⟨(hK.bendBase_eq 1 _ (hcoord p hp).1 p.base), ?_⟩
    simp only [bend, endHeight]
    field_simp
  · -- the model
    intro p hp
    obtain ⟨h1, h2, h3⟩ : c * e₁ < p.height ∧ 1 / e₃ < p.height ∧ 2 < p.height :=
      ⟨(le_max_left _ _).trans_lt hp, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hp⟩
    have hd : depth p < e₃ := by
      obtain ⟨-, -, -, -, -, -, -, -, hle, -⟩ := exists_heavyCorner h3
      refine hle.trans_lt ?_
      rwa [one_div_lt p.height_pos (by linarith)]
    have hmem : p ∈ cuspSet := ⟨h3, lt_trans hd (by linarith)⟩
    refine ⟨hmem, ?_⟩
    ext1
    · simp only [Ψ, hβ, hμ0 _ hd.le, (hK.of_nonpos 0 le_rfl).1,
        (hK.of_nonpos 0 le_rfl).2 _ (hcoord p hmem).1, shearPoint]
    · have hρle : ρ (depth p) ≤ p.height := by
        simp only [hρ]; nlinarith [depth_pos p]
      simp only [Ψ, hα, if_neg (not_le.2 (by linarith : depth p < e₂)), shearPoint,
        max_eq_right hρle]

end IsEndCoordinate

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
