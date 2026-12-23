/-
The decorated points as framed representations.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.SliceFraming
import Canon.Lemmas.Teichmuller.Penner.LambdaLaurent

/-!
# The decorated space inside the representations of trace minus two at the cusps

Fix signs that form a cocycle, are minus one at the cusps and are those of the matrices of one
decorated point.  By continuity they are the signs of matrices at every decorated point, so every
decorated point gives a representation framed by Penner's vectors, with edge determinants the
lambda lengths up to constant signs.  Along a closed curve its trace is twice the hyperbolic cosine
of half the length, up to a sign that is the same at all points, and an invariant function that
vanishes at all of them vanishes wherever the edges of the framing do not degenerate.

## Main statements

* `Skein.RogerYang.exists_matrix_sign`: the signs are those of matrices at every point.
* `Skein.RogerYang.exists_decoratedRep`: the representations, their traces and the vanishing.
-/

open UpperHalfPlane Filter Topology FareySet FareySet.IdealTriangulation Matrix Teichmuller
open scoped MatrixGroups

noncomputable section

namespace Skein.RogerYang

/-- A real vector among the complex ones. -/
def complexVec (w : ℝ × ℝ) : Fin 2 → ℂ :=
  ![(w.1 : ℂ), (w.2 : ℂ)]

/-- The action of a real matrix on complex vectors. -/
theorem map_mulVec_complexVec (N : SL(2, ℝ)) (w : ℝ × ℝ) :
    (SpecialLinearGroup.map Complex.ofRealHom N).1 *ᵥ complexVec w =
      complexVec (mobVec N w) := by
  funext i
  fin_cases i <;>
    simp [complexVec, mobVec, mulVec, dotProduct, Fin.sum_univ_two]

/-- The determinant of real vectors. -/
theorem det_complexVec (u w : ℝ × ℝ) :
    cuspDet (complexVec u) (complexVec w) = (vecDet u w : ℂ) := by
  simp [complexVec, vecDet, cuspDet]

/-- A multiple of a real vector. -/
theorem complexVec_smul (z : ℝ) (w : ℝ × ℝ) : complexVec (z • w) = (z : ℂ) • complexVec w := by
  funext i
  fin_cases i <;> simp [complexVec]

variable {S X G C K : Type*} [TopologicalSpace S] [TopologicalSpace X] [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G X] [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
  [Fintype K] {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}
  {g k n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) K} {π : C × C × C → Fin n × Fin 3}

/-- **The signs of one point are those of matrices at every point.** -/
theorem exists_matrix_sign (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp K) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (B : Developing.BaseFace T) {ε : G → C → ℝ}
    (hε : ∀ a c, ε a c * ε a c = 1) {z₀ : K → ℝ} (hz₀ : ∀ e, 0 < z₀ e)
    (hbase : ∀ a, ∃ N : SL(2, ℝ), ∀ c,
      mobVec N (pennerVec T z₀ B c) = ε a c • pennerVec T z₀ B (a • c))
    {z : K → ℝ} (hz : ∀ e, 0 < z e) (a : G) :
    ∃ N : SL(2, ℝ), ∀ c, mobVec N (pennerVec T z B c) = ε a c • pennerVec T z B (a • c) := by
  obtain ⟨N₀, hN₀⟩ := hbase a
  obtain ⟨Φ, x, hx, -⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B hz
  obtain ⟨M, hM⟩ := hx.exists_matrix a
  have hη : ∀ c, ∃ η : ℝ, η * η = 1 ∧
      mobVec M (pennerVec T z B c) = η • pennerVec T z B (a • c) := fun c => by
    rcases hM c with h | h
    · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
    · exact ⟨-1, by ring, by rw [h, neg_one_smul]⟩
  choose η hη hmob using hη
  have hpair : ∀ c d, c ≠ d → η c * η d = ε a c * ε a d := fun c d hcd => by
    let D : C → C → (K → ℝ) → ℝ := fun c d y => vecDet (pennerVec T y B c) (pennerVec T y B d)
    have hdet : ∀ (y : K → ℝ) (N : SL(2, ℝ)) (s s' : ℝ),
        mobVec N (pennerVec T y B c) = s • pennerVec T y B (a • c) →
        mobVec N (pennerVec T y B d) = s' • pennerVec T y B (a • d) →
        D c d y * D (a • c) (a • d) y = s * s' * D (a • c) (a • d) y ^ 2 := by
      intro y N s s' h h'
      have e := vecDet_mobVec N (pennerVec T y B c) (pennerVec T y B d)
      rw [h, h'] at e
      simp only [D, vecDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e ⊢
      rw [← e]
      ring
    have hac : a • c ≠ a • d := fun h => hcd (MulAction.injective a h)
    obtain ⟨σ, -, hσ⟩ := IsLaurent.exists_sign (f := fun y => D c d y * D (a • c) (a • d) y)
      ((contDiffOn_vecDet_pennerVec T B c d).continuousOn.mul
        (contDiffOn_vecDet_pennerVec T B (a • c) (a • d)).continuousOn)
      fun y hy => mul_ne_zero (vecDet_pennerVec_ne_zero T hy B hcd)
        (vecDet_pennerVec_ne_zero T hy B hac)
    have hval : ∀ (y : K → ℝ), (∀ e, 0 < y e) → ∀ s : ℝ, s * s = 1 →
        D c d y * D (a • c) (a • d) y = s * D (a • c) (a • d) y ^ 2 → s = σ := by
      intro y hy s hs h
      have h0 : D (a • c) (a • d) y ^ 2 ≠ 0 :=
        pow_ne_zero _ (vecDet_pennerVec_ne_zero T hy B hac)
      have := hσ y hy
      rw [h, abs_mul, abs_of_nonneg (sq_nonneg (D (a • c) (a • d) y)), ← mul_assoc] at this
      have h1 : |s| = 1 := by
        nlinarith [abs_nonneg s, abs_mul_abs_self s]
      rw [h1, mul_one] at this
      exact mul_right_cancel₀ h0 this
    exact (hval z hz _ (by linear_combination η d * η d * hη c + hη d)
      (hdet z M _ _ (hmob c) (hmob d))).trans
      (hval z₀ hz₀ _ (by linear_combination ε a d * ε a d * hε a c + hε a d)
        (hdet z₀ N₀ _ _ (hN₀ c) (hN₀ d))).symm
  obtain ⟨c₀, -, -⟩ := T.exists_three
  have hs : ∀ d, η c₀ * ε a c₀ * η d = ε a d := fun d => by
    by_cases h : c₀ = d
    · subst h
      linear_combination ε a c₀ * hη c₀
    · linear_combination ε a c₀ * hpair c₀ d h + ε a d * hε a c₀
  rcases mul_self_eq_one_iff.1 (show η c₀ * ε a c₀ * (η c₀ * ε a c₀) = 1 by
    linear_combination ε a c₀ * ε a c₀ * hη c₀ + hε a c₀) with h1 | h1
  · exact ⟨M, fun c => by rw [hmob, ← hs c, h1, one_mul]⟩
  · refine ⟨-M, fun c => ?_⟩
    have : mobVec (-M) (pennerVec T z B c) = -mobVec M (pennerVec T z B c) := by
      refine Prod.ext ?_ ?_ <;> simp [mobVec] <;> ring
    rw [this, hmob, ← hs c, h1, neg_one_mul]
    exact (_root_.neg_smul _ _).symm

omit [CircularOrder C] in
/-- Matrices that move vectors with the signs of a cocycle form a representation. -/
theorem exists_hom_of_matrices {ε : G → C → ℂ}
    (hcoc : ∀ a b c, ε (a * b) c = ε a (b • c) * ε b c) {v : C → Fin 2 → ℂ} {c₁ c₂ : C}
    (h12 : cuspDet (v c₁) (v c₂) ≠ 0)
    (hex : ∀ a, ∃ M : SL(2, ℂ), ∀ c, M.1 *ᵥ v c = ε a c • v (a • c)) :
    ∃ r : G →* SL(2, ℂ), ∀ a c, (r a).1 *ᵥ v c = ε a c • v (a • c) := by
  choose M hM using hex
  have huniq : ∀ A A' : SL(2, ℂ), A.1 *ᵥ v c₁ = A'.1 *ᵥ v c₁ → A.1 *ᵥ v c₂ = A'.1 *ᵥ v c₂ →
      A = A' := fun A A' h1 h2 => by
    refine Subtype.ext ?_
    have hP : IsUnit (Matrix.of ![v c₁, v c₂]).transpose.det := by
      rw [det_transpose, det_fin_two]
      exact isUnit_iff_ne_zero.2 h12
    refine ((isUnit_iff_isUnit_det _).2 hP).mul_right_cancel ?_
    refine Matrix.ext fun i k => ?_
    fin_cases k
    · simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun h1 i
    · simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun h2 i
  refine ⟨MonoidHom.mk' M fun a b => huniq _ _ ?_ ?_, hM⟩ <;>
  · show _ = ((M a).1 * (M b).1) *ᵥ _
    rw [← mulVec_mulVec, hM, hM, mulVec_smul, hM, hcoc]
    simp only [mul_smul]
    exact smul_comm _ _ _

omit [CircularOrder C] in
/-- Real vectors moved by real matrices with the signs of a cocycle give a representation, whose
traces are read from two of the vectors. -/
theorem exists_hom_of_real {ε : G → C → ℝ}
    (hcoc : ∀ a b c, ε (a * b) c = ε a (b • c) * ε b c) {w : C → ℝ × ℝ} {c₁ c₂ : C}
    (h12 : vecDet (w c₁) (w c₂) ≠ 0)
    (hex : ∀ a, ∃ N : SL(2, ℝ), ∀ c, mobVec N (w c) = ε a c • w (a • c)) :
    ∃ r : G →* SL(2, ℂ),
      (∀ a c, (r a).1 *ᵥ complexVec (w c) = (ε a c : ℂ) • complexVec (w (a • c))) ∧
      ∀ a, ∃ N : SL(2, ℝ), (∀ c, mobVec N (w c) = ε a c • w (a • c)) ∧
        N 0 0 + N 1 1 = (ε a c₁ * vecDet (w (a • c₁)) (w c₂) +
          ε a c₂ * vecDet (w c₁) (w (a • c₂))) / vecDet (w c₁) (w c₂) ∧
        (r a).1.trace = ((N 0 0 + N 1 1 : ℝ) : ℂ) := by
  choose N hN using hex
  have h0 : cuspDet (complexVec (w c₁)) (complexVec (w c₂)) ≠ 0 := by
    rw [det_complexVec, Complex.ofReal_ne_zero]
    exact h12
  obtain ⟨r, hr⟩ := exists_hom_of_matrices (ε := fun a c => (ε a c : ℂ))
    (v := fun c => complexVec (w c)) (c₁ := c₁) (c₂ := c₂)
    (fun a b c => by rw [← Complex.ofReal_mul, hcoc]) h0 fun a =>
      ⟨SpecialLinearGroup.map Complex.ofRealHom (N a), fun c => by
        rw [map_mulVec_complexVec, hN, complexVec_smul]⟩
  refine ⟨r, hr, fun a => ⟨N a, hN a, ?_, ?_⟩⟩
  · rw [eq_div_iff h12, ← vecDet_mobVec_add, hN a c₁, hN a c₂]
    simp only [vecDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · refine mul_right_cancel₀ h0 ?_
    rw [trace_mul_det_pair, hr a c₁, hr a c₂, det_complexVec (w c₁) (w c₂), ← Complex.ofReal_mul,
      ← vecDet_mobVec_add, hN a c₁, hN a c₂, Complex.ofReal_add, ← det_complexVec,
      ← det_complexVec, complexVec_smul, complexVec_smul]

omit [Fintype K] in
/-- Generators of the stabilisers of the cusps move every other cusp. -/
theorem exists_generators (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp K) :
    ∃ t : C → G, (∀ c, MulAction.stabilizer G c = Subgroup.zpowers (t c)) ∧
      (∀ c, t c • c = c) ∧ ∀ c d, c ≠ d → t c • d ≠ d := by
  obtain ⟨n', T₁, π₁, hpat⟩ := T.exists_isPatternUnder hS.isOfType
  choose t ht ht1 using fun c => hpat.exists_stabilizer_eq_zpowers c
  have htc : ∀ c, t c • c = c := fun c =>
    MulAction.mem_stabilizer_iff.1 (ht c ▸ Subgroup.mem_zpowers (t c))
  refine ⟨t, ht, htc, fun c d h he => ?_⟩
  exact one_ne_zero (ht1 c 1 (by rw [zpow_one, T.eq_one_of_smul_eq _ c d h (htc c) he]))

omit [Fintype K] in
/-- The two ends of a lift of an edge differ. -/
theorem ne_of_isEdge (T : FareySet.IdealTriangulation G p cusp K) {c d : C}
    (h : T.IsEdge s(c, d)) : c ≠ d := fun hcd => by
  rw [IsEdge, T.label_eq_none_of_isDiag _ (Sym2.mk_isDiag_iff.2 hcd)] at h
  simp at h

/-- The product over the edges of the traces of the products of the generators at the two ends,
less two, is invariant. -/
theorem prod_trace_mem_invariantRing (T : FareySet.IdealTriangulation G p cusp K) (t : C → G) :
    (fun r => ∏ e, (CharacterVariety.character r (t (edgeLift T e).1 * t (edgeLift T e).2) - 2)) ∈
      CharacterVariety.invariantRing G := by
  rw [show (fun r => ∏ e, (CharacterVariety.character r
      (t (edgeLift T e).1 * t (edgeLift T e).2) - 2)) = ∏ e, fun r : G →* SL(2, ℂ) =>
      CharacterVariety.character r (t (edgeLift T e).1 * t (edgeLift T e).2) - 2 from
    funext fun r => by rw [Finset.prod_apply]]
  exact prod_mem fun e _ => sub_mem (CharacterVariety.character_apply_mem_invariantRing _)
    (Subalgebra.algebraMap_mem _ (2 : ℂ))

omit [CircularOrder C] in
/-- The matrices of a deck transformation are those of the vector model. -/
theorem eq_or_neg_of_sign {ε : G → C → ℝ} (hε : ∀ a c, ε a c * ε a c = 1) {w : C → ℝ × ℝ}
    {a : G} {N : SL(2, ℝ)} (hN : ∀ c, mobVec N (w c) = ε a c • w (a • c)) (c : C) :
    mobVec N (w c) = w (a • c) ∨ mobVec N (w c) = -w (a • c) := by
  rcases mul_self_eq_one_iff.1 (hε a c) with h | h
  · exact Or.inl (by rw [hN c, h, one_smul])
  · exact Or.inr (by rw [hN c, h]; exact neg_one_smul ℝ _)

/-- A function of the lambda lengths that is the trace of the matrices of a deck transformation
has one sign, and its absolute value is given by the length of the curve. -/
theorem exists_trace_sign (hS : Surface.IsPuncturedSurface j g k) [T2Space S]
    (T : FareySet.IdealTriangulation G p cusp K) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (B : Developing.BaseFace T) {ε : G → C → ℝ}
    (hε : ∀ a c, ε a c * ε a c = 1) {F : (K → ℝ) → ℝ} (hF : ContinuousOn F {z | ∀ e, 0 < z e})
    {a : G} (hN : ∀ z : K → ℝ, (∀ e, 0 < z e) → ∃ N : SL(2, ℝ),
      (∀ c, mobVec N (pennerVec T z B c) = ε a c • pennerVec T z B (a • c)) ∧
        N 0 0 + N 1 1 = F z)
    {cv : C(Circle, S)} {l : C(ℝ, X)}
    (hl : ∀ s : ℝ, p (l s) = cv (Circle.exp (2 * Real.pi * s))) (ha : a • l 0 = l 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x : DecoratedSpace j,
      F (fun e => Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2)) =
        σ * (2 * Real.cosh (FiniteAreaSpace.lengthFunction cv x.forget / 2)) := by
  have h2 : ∀ z : K → ℝ, (∀ e, 0 < z e) → 2 ≤ |F z| := fun z hz => by
    obtain ⟨Φ, x, hx, -⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B hz
    obtain ⟨N, hN, hNF⟩ := hN z hz
    exact hNF ▸ hx.two_le_abs_trace (eq_or_neg_of_sign hε hN)
      fun d d' h => vecDet_pennerVec_ne_zero T hz B h
  obtain ⟨σ, hσ, hFσ⟩ := IsLaurent.exists_sign hF fun z hz h => by
    have := h2 z hz
    rw [h, abs_zero] at this
    norm_num at this
  refine ⟨σ, hσ, fun x => ?_⟩
  obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS T hπ hL B
    (lam := fun e => ⟨Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2), Real.exp_pos _⟩)
    (x := x) fun e => rfl
  obtain ⟨N, hN, hNF⟩ := hN (fun e => Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2))
    fun e => Real.exp_pos _
  rw [hx.lengthFunction_eq hl ha (eq_or_neg_of_sign hε hN), hNF,
    mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arcosh (le_max_left _ _),
    max_eq_right (by linarith [h2 (fun e => Real.exp (DecoratedSpace.signedLength x
      (T₀.edgeSet e) / 2)) fun e => Real.exp_pos _]), mul_div_cancel₀ _ two_ne_zero,
    ← hFσ _ fun e => Real.exp_pos _]

/-- An invariant function that vanishes at representations framed by Penner's vectors for all
lambda lengths vanishes at every framed representation. -/
theorem apply_eq_zero_of_forall_pennerVec (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp K) (B : Developing.BaseFace T) {ε : G → C → ℂ}
    (hε : ∀ a c, ε a c * ε a c = 1) {f : (G →* SL(2, ℂ)) → ℂ}
    (hf : f ∈ CharacterVariety.invariantRing G)
    (h0 : ∀ z : K → ℝ, (∀ e, 0 < z e) → ∃ r : G →* SL(2, ℂ), f r = 0 ∧
      ∀ a c, (r a).1 *ᵥ complexVec (pennerVec T z B c) =
        ε a c • complexVec (pennerVec T z B (a • c)))
    {r : G →* SL(2, ℂ)} {v : C → Fin 2 → ℂ} (hv : IsFramed T ε r v) : f r = 0 := by
  choose σ hσ1 hσ using fun e => IsLaurent.exists_sign
    (contDiffOn_vecDet_pennerVec T B (edgeLift T e).1 (edgeLift T e).2).continuousOn
    fun z hz => vecDet_pennerVec_ne_zero T hz B (ne_of_isEdge T (show T.IsEdge _ by
      rw [IsEdge, label_edgeLift]; rfl))
  have hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b := fun a b h => by
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
    exact T.isInnerEdge_of_isOfType hS.isOfType i a b hi
  refine apply_eq_zero_of_isFramed hε hf
    (fun e => {z : ℂ | ∃ s : ℝ, 0 < s ∧ z = (σ e * s : ℝ)}) (fun e => ?_) (fun z hz => ?_) hv
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((σ e * (m + 1) : ℝ) : ℂ))
      (fun m m' h => ?_) fun m => ⟨m + 1, by positivity, rfl⟩
    rcases hσ1 e with h1 | h1 <;> simpa [h1] using h
  · choose s hs hzs using hz
    obtain ⟨r', hr0, hr'⟩ := h0 s hs
    refine ⟨r', fun c => complexVec (pennerVec T s B c), ⟨hr', fun c d h => ?_⟩,
      funext fun e => ?_, hr0⟩
    · rw [det_complexVec, Complex.ofReal_ne_zero]
      exact vecDet_pennerVec_ne_zero T hs B (ne_of_isEdge T h)
    · rw [edgeDet, det_complexVec, hσ e _ hs,
        abs_vecDet_pennerVec T hs B hin (label_edgeLift T e), hzs e]

/-- **The representations of the decorated points.**  Their traces along closed curves are the
hyperbolic cosines up to constant signs, they have trace minus two at the cusps, and an invariant
function vanishing at them vanishes at every such representation after multiplication by an
invariant function that does not vanish at them. -/
theorem exists_decoratedRep (hS : Surface.IsPuncturedSurface j g k) [T2Space S]
    (T : FareySet.IdealTriangulation G p cusp K) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (B : Developing.BaseFace T) {ε : G → C → ℝ}
    (hε : ∀ a c, ε a c * ε a c = 1) (hcoc : ∀ a b c, ε (a * b) c = ε a (b • c) * ε b c)
    (hpar : ∀ c t, MulAction.stabilizer G c = Subgroup.zpowers t → ε t c = -1)
    {z₀ : K → ℝ} (hz₀ : ∀ e, 0 < z₀ e)
    (hbase : ∀ a, ∃ N : SL(2, ℝ), ∀ c,
      mobVec N (pennerVec T z₀ B c) = ε a c • pennerVec T z₀ B (a • c)) :
    ∃ ρ : DecoratedSpace j → G →* SL(2, ℂ),
      (∀ x, ∀ (c : C) (t : G),
        MulAction.stabilizer G c = Subgroup.zpowers t → (ρ x t).1.trace = -2) ∧
      (∀ (cv : C(Circle, S)) (l : C(ℝ, X)) (a : G),
        (∀ s : ℝ, p (l s) = cv (Circle.exp (2 * Real.pi * s))) → a • l 0 = l 1 →
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ x : DecoratedSpace j, (ρ x a).1.trace =
          σ * ((2 * Real.cosh (FiniteAreaSpace.lengthFunction cv x.forget / 2) : ℝ) : ℂ)) ∧
      ∃ Gd ∈ CharacterVariety.invariantRing G, (∀ x, Gd (ρ x) ≠ 0) ∧
        (∀ r r' : G →* SL(2, ℂ),
          (∀ (c : C) (t : G), MulAction.stabilizer G c = Subgroup.zpowers t →
            (r t).1.trace = -2 ∧ (r' t).1.trace = -2) →
          (∀ a, r' a = r a ∨ r' a = -r a) → Gd r' = Gd r) ∧
        ∀ f ∈ CharacterVariety.invariantRing G, (∀ x, f (ρ x) = 0) → ∀ r : G →* SL(2, ℂ),
          (∀ (c : C) (t : G), MulAction.stabilizer G c = Subgroup.zpowers t →
            (r t).1.trace = -2) →
          f r * Gd r = 0 := by
  classical
  let D : C → C → (K → ℝ) → ℝ := fun c d y => vecDet (pennerVec T y B c) (pennerVec T y B d)
  let εc : G → C → ℂ := fun a c => (ε a c : ℂ)
  have hεc : ∀ a c, εc a c * εc a c = 1 := fun a c => by
    simp only [εc, ← Complex.ofReal_mul, hε, Complex.ofReal_one]
  have hcocc : ∀ a b c, εc (a * b) c = εc a (b • c) * εc b c := fun a b c => by
    simp only [εc, ← Complex.ofReal_mul, hcoc]
  obtain ⟨c₁, c₂, -, h12, -, -⟩ := T.exists_three
  have hD : ∀ {z : K → ℝ}, (∀ e, 0 < z e) → ∀ c d, c ≠ d →
      cuspDet (complexVec (pennerVec T z B c)) (complexVec (pennerVec T z B d)) ≠ 0 :=
    fun hz c d h => by
    rw [det_complexVec, Complex.ofReal_ne_zero]
    exact vecDet_pennerVec_ne_zero T hz B h
  let F : G → (K → ℝ) → ℝ := fun a z =>
    (ε a c₁ * D (a • c₁) c₂ z + ε a c₂ * D c₁ (a • c₂) z) / D c₁ c₂ z
  have hreal : ∀ {z : K → ℝ}, (∀ e, 0 < z e) → ∃ r : G →* SL(2, ℂ),
      (∀ a c, (r a).1 *ᵥ complexVec (pennerVec T z B c) =
        εc a c • complexVec (pennerVec T z B (a • c))) ∧
      ∀ a, ∃ N : SL(2, ℝ), (∀ c, mobVec N (pennerVec T z B c) = ε a c • pennerVec T z B (a • c)) ∧
        N 0 0 + N 1 1 = F a z ∧ (r a).1.trace = ((N 0 0 + N 1 1 : ℝ) : ℂ) := fun {z} hz =>
    exists_hom_of_real hcoc (vecDet_pennerVec_ne_zero T hz B h12) fun a =>
      exists_matrix_sign hS T hπ hL B hε hz₀ hbase hz a
  obtain ⟨t, ht, htc, htd⟩ := exists_generators hS T
  have hpar' : ∀ c, εc (t c) c = -1 := fun c => by
    simp only [εc, hpar c _ (ht c), Complex.ofReal_neg, Complex.ofReal_one]
  let y : DecoratedSpace j → K → ℝ := fun x e =>
    Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2)
  have hy : ∀ x e, 0 < y x e := fun x e => Real.exp_pos _
  choose ρ hρv hρ using fun x => hreal (hy x)
  refine ⟨ρ, fun x c s hs => ?_, fun cv l a hl ha => ?_, _, prod_trace_mem_invariantRing T t,
    fun x => ?_, fun r r' hr hsgn => ?_, fun f hf h0 r hr => ?_⟩
  · refine trace_eq_neg_two (u := complexVec (pennerVec T (y x) B c)) (fun h => ?_) ?_
    · obtain ⟨d, hd⟩ : ∃ d, c ≠ d := by
        by_cases h : c = c₁
        exacts [⟨c₂, h ▸ h12⟩, ⟨c₁, h⟩]
      refine hD (hy x) c d hd ?_
      simp [h, cuspDet]
    · rw [hρv, MulAction.mem_stabilizer_iff.1 (hs ▸ Subgroup.mem_zpowers s)]
      simp [εc, hpar c s hs]
  · have hcont : ContinuousOn (F a) {z | ∀ e, 0 < z e} := by
      have hc := fun c d => (contDiffOn_vecDet_pennerVec T B c d).continuousOn
      exact ((continuousOn_const.mul (hc _ _)).add (continuousOn_const.mul (hc _ _))).div (hc _ _)
        fun z hz => vecDet_pennerVec_ne_zero T hz B h12
    obtain ⟨σ, hσ, hF⟩ := exists_trace_sign hS T hπ hL B hε hcont (fun z hz => by
      obtain ⟨r, -, hr⟩ := hreal hz
      obtain ⟨N, hN, hNF, -⟩ := hr a
      exact ⟨N, hN, hNF⟩) hl ha
    refine ⟨(σ : ℂ), hσ.imp (fun h => by simp [h]) fun h => by simp [h], fun x => ?_⟩
    obtain ⟨N, -, hNF, hr⟩ := hρ x a
    rw [hr, hNF, hF x, Complex.ofReal_mul]
  · refine Finset.prod_ne_zero_iff.2 fun e _ h => ?_
    have hq := ne_of_isEdge T (show T.IsEdge s((edgeLift T e).1, (edgeLift T e).2) by
      rw [IsEdge, label_edgeLift]; rfl)
    refine trace_mul_ne_two (r := ρ x) hεc (hρv x) (hD (hy x)) (htc _) (htc _)
      (hpar' _) (hpar' _) (htd _ _ hq) (htd _ _ hq.symm) ?_
    rw [sub_eq_zero, CharacterVariety.character, map_mul] at h
    exact h
  · have heq : ∀ c, r' (t c) = r (t c) := fun c =>
      (hsgn (t c)).resolve_right fun h => by
        have h1 := (hr c _ (ht c)).2
        rw [h, SpecialLinearGroup.coe_neg, trace_neg, (hr c _ (ht c)).1] at h1
        norm_num at h1
    simp only [CharacterVariety.character, map_mul, heq]
  · by_cases hG : ∀ e, CharacterVariety.character r
        (t (edgeLift T e).1 * t (edgeLift T e).2) ≠ 2
    · obtain ⟨v, hv⟩ := exists_isFramed_of_trace (T := T) hεc hcocc ht hpar'
        (fun c => hr c _ (ht c)) fun e => by
          have := hG e
          rw [CharacterVariety.character, map_mul] at this
          exact this
      rw [apply_eq_zero_of_forall_pennerVec hS T B hεc hf (fun z hz => ?_) hv, zero_mul]
      obtain ⟨Φ, x, -, hlam⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B hz
      obtain rfl : y x = z := funext hlam
      exact ⟨ρ x, h0 x, hρv x⟩
    · push Not at hG
      obtain ⟨e, he⟩ := hG
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he, sub_self]), mul_zero]

end Skein.RogerYang
