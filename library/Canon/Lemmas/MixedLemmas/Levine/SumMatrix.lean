/-
Seifert matrices of connected sums.
-/
import Canon.Knot.SphereConnectedSum
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.SpanSum.Basic
import Canon.Lemmas.MixedLemmas.Levine.HalfSpace
import Canon.Lemmas.MixedLemmas.Levine.SumNormal

/-!
# Seifert matrices of connected sums

A connected sum of two knots bounds the boundary sum of two Seifert surfaces of them, glued along
a segment.  Curves of the two surfaces on different sides of a plane through the segment are not
linked, and together they form a basis, as their linking matrix is unimodular.  So the block sum
of two Seifert matrices of the summands is a Seifert matrix of the sum.

## Main results

* `MixedLemmas.Levine.exists_isSphereSeifertMatrix_fromBlocks`
-/

open Set Knot Matrix Module
open scoped Manifold ContDiff Topology

namespace MixedLemmas.Levine

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The linking matrix of any curves of a Seifert surface comes from a Seifert matrix of it. -/
theorem exists_eq_transpose_mul_mul (h : IsSeifertMatrix.IsOrientedSurface K F ν) {r r' : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (c : Fin r' → C(Circle, F))
    (hc : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    {W : Matrix (Fin r') (Fin r') ℤ} (hW : IsSeifertMatrix.OfCurves ν
      (fun i t => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) W) :
    ∃ P : Matrix (Fin r) (Fin r') ℤ, W = P.transpose * S * P := by
  obtain ⟨⟨g₀, hg₀⟩, hint, hedge, hν, hunit, ho⟩ := h
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hg₀.compactSpace
  have : ConnectedSpace F := hg₀.connectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  obtain ⟨x₀, a, b, hsm, hrep, hOf⟩ := hS
  choose g hg hb using hrep
  choose g' hg' using fun i => FundamentalGroup.exists_representsLoop x₀ (c i)
  let P : Matrix (Fin r) (Fin r') ℤ :=
    Matrix.of fun j i => b.repr (Additive.ofMul (Abelianization.of (g' i))) j
  have hev := eventually_curveLinkingNumber_eq_sum hF hint hedge hν hunit
    (fun γ w hγ hw => (ho γ w hγ hw).1) a g hg hsm c g' hg' hc P fun i => by
      rw [← b.sum_repr (Additive.ofMul (Abelianization.of (g' i)))]
      exact Finset.sum_congr rfl fun j _ => by rw [hb j]; rfl
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((hev.and hW).and hOf).exists
  refine ⟨P, ?_⟩
  ext i k
  refine (h2 i k).trans ((h1 i k).trans ?_)
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : curveLinkingNumber (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun t => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) + ε • ν (a l (Circle.exp t))) =
        S j l := (h3 j l).symm
  rw [e, Matrix.transpose_apply, mul_assoc]

/-- A matrix congruent to a Seifert matrix of a knot of `ℝ³` is a Seifert matrix of the image of
the knot in the 3-sphere. -/
theorem isSphereSeifertMatrix_toSphere {r : ℕ} {S P : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix K S) (hP : IsUnit P.det) :
    IsSphereSeifertMatrix K.toSphere (P.transpose * S * P) := by
  obtain ⟨F, ν, a, hF, hν, hunit, ho, hsm, hb, hS⟩ := IsSeifertMatrix.exists_curves one_pos hS
  exact ⟨K, F, ν, Link.IsotopicB.refl _, ⟨hF, hν, hunit, ho⟩, a, S, P, hsm, hb, hS, hP, rfl⟩

/-- **A Seifert matrix in curves off a flat cap.** -/
theorem exists_curves_of_flat (h : IsSeifertMatrix.IsOrientedSurface K F ν) {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S) {s δ : ℝ}
    (hs : s * s = 1) (hδ : 0 < δ)
    (hF : ∀ p : EuclideanSpace ℝ (Fin 3), -δ < s * p 0 → (p ∈ F ↔ p ∈ planeDisc)) :
    ∃ (c : Fin r → C(Circle, F)) (A : Matrix (Fin r) (Fin r) ℤ),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i z, s * (c i z : EuclideanSpace ℝ (Fin 3)) 0 < 0) ∧
      IsSeifertMatrix.OfCurves ν (fun i t => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) A ∧
      IsSphereSeifertMatrix K.toSphere A := by
  obtain ⟨x₀, a, b, hsm, hrep, -⟩ := hS
  choose c hac hc hside using fun i => exists_homotopic_of_flat hs hδ hF (a i) (hsm i)
  obtain ⟨⟨g₀, hg₀⟩, hint, hedge, hν, hunit, ho⟩ := id h
  obtain ⟨A, hA⟩ := exists_isSeifertMatrixOfCurves (isCompact_iff_compactSpace.2 hg₀.compactSpace)
    hint hedge hν hunit (fun γ w hγ hw => (ho γ w hγ hw).1)
    (fun i t => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hc
    (fun i t => by simp only [Circle.periodic_exp t]) fun i t => (c i (Circle.exp t)).2
  refine ⟨c, A, hc, hside, hA, ?_⟩
  have hK : IsSeifertMatrix K A := by
    refine ⟨F, ν, h, x₀, c, b, hc, fun i => ?_, hA⟩
    obtain ⟨g, hg, hb⟩ := hrep i
    exact ⟨g, hg.of_homotopic (hac i), hb⟩
  simpa using isSphereSeifertMatrix_toSphere hK (P := 1) (by simp)

/-- A small push-off keeps a closed curve on its side of a plane. -/
theorem eventually_side (hν : Continuous ν) {s : ℝ} (c : C(Circle, F))
    (hc : ∀ z, 0 < s * (c z : EuclideanSpace ℝ (Fin 3)) 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z, 0 < s * (c z + ε • ν (c z)) 0 := by
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set Circle), 0 < s * (c z + ε • ν (c z)) 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    have hcont : Continuous fun x : ℝ × Circle => s * (c x.2 + x.1 • ν (c x.2)) 0 := by fun_prop
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    simpa using hc z
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun ε hε z => hε z (mem_univ z)

/-- **The linking matrix of curves on the two sides of a plane** is a block sum. -/
theorem ofCurves_fromBlocks (hν : ContDiff ℝ ∞ ν) {r₁ r₂ : ℕ} (c₁ : Fin r₁ → C(Circle, F))
    (c₂ : Fin r₂ → C(Circle, F))
    (hc₁ : ∀ i, ContDiff ℝ ∞ fun t => (c₁ i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hc₂ : ∀ i, ContDiff ℝ ∞ fun t => (c₂ i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (h₁ : ∀ i z, (c₁ i z : EuclideanSpace ℝ (Fin 3)) 0 < 0)
    (h₂ : ∀ i z, 0 < (c₂ i z : EuclideanSpace ℝ (Fin 3)) 0)
    {A₁ : Matrix (Fin r₁) (Fin r₁) ℤ} {A₂ : Matrix (Fin r₂) (Fin r₂) ℤ}
    (hA₁ : IsSeifertMatrix.OfCurves ν (fun i t => c₁ i (Circle.exp t)) A₁)
    (hA₂ : IsSeifertMatrix.OfCurves ν (fun i t => c₂ i (Circle.exp t)) A₂) :
    IsSeifertMatrix.OfCurves ν
      (fun i t => Sum.elim c₁ c₂ (finSumFinEquiv.symm i) (Circle.exp t))
      ((fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv) := by
  have e₁ := Filter.eventually_all.2 fun i => eventually_side (s := -1) hν.continuous (c₁ i)
    fun z => by linarith [h₁ i z]
  have e₂ := Filter.eventually_all.2 fun i => eventually_side (s := 1) hν.continuous (c₂ i)
    fun z => by linarith [h₂ i z]
  filter_upwards [hA₁, hA₂, e₁, e₂] with ε hε₁ hε₂ hs₁ hs₂ i j
  have hzero : ∀ (s : ℝ) (a b : C(Circle, F)),
      (ContDiff ℝ ∞ fun t => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      (ContDiff ℝ ∞ fun t => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      (∀ z, s * (a z : EuclideanSpace ℝ (Fin 3)) 0 < 0) → (∀ z, 0 < s * (b z + ε • ν (b z)) 0) →
      0 = curveLinkingNumber (fun t => a (Circle.exp t))
        (IsSeifertMatrix.pushOff ν ε fun t => b (Circle.exp t)) := fun s a b ha hb hsa hsb =>
    (curveLinkingNumber_eq_zero_of_sides (s := s) (ha.of_le (by simp))
      (fun t => by simp only [Circle.periodic_exp t])
      ((hb.add ((hν.comp hb).const_smul ε)).of_le (by simp))
      ⟨fun z => b z + ε • ν (b z), by have := hν.continuous; fun_prop⟩ (fun t => rfl)
      (fun t => hsa _) fun t => hsb _).symm
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · exact hε₁ i j
  · exact hzero 1 (c₁ i) (c₂ j) (hc₁ i) (hc₂ j) (fun z => by linarith [h₁ i z]) (hs₂ j)
  · exact hzero (-1) (c₂ i) (c₁ j) (hc₂ i) (hc₁ j) (fun z => by linarith [h₂ i z]) (hs₁ j)
  · exact hε₂ i j

/-- **Curves with a unimodular linking matrix are a basis**: the matrix is a Seifert matrix, if
there are at least as many curves as rows of one. -/
theorem isSphereSeifertMatrix_of_isUnit (h : IsSeifertMatrix.IsOrientedSurface K F ν) {r r' : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (c : Fin r' → C(Circle, F))
    (hc : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    {W : Matrix (Fin r') (Fin r') ℤ} (hW : IsSeifertMatrix.OfCurves ν
      (fun i t => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) W)
    (hu : IsUnit (W - W.transpose).det) (hr : r ≤ r') : IsSphereSeifertMatrix K.toSphere W := by
  obtain ⟨P, rfl⟩ := exists_eq_transpose_mul_mul h hS c hc hW
  have e : P.transpose * S * P - (P.transpose * S * P).transpose =
      P.transpose * (S - S.transpose) * P := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [e] at hu
  have hinj : Function.Injective P.mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    refine eq_zero_of_mulVec_eq_zero hu.ne_zero ?_
    rw [← mulVec_mulVec, show P *ᵥ v = 0 from hv, mulVec_zero]
  obtain rfl : r = r' := hr.antisymm (by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj)
  rw [det_mul] at hu
  exact isSphereSeifertMatrix_toSphere ⟨F, ν, h, hS⟩ (isUnit_of_mul_isUnit_right hu)

/-- **A Seifert matrix of a boundary sum.**  The two surfaces are flat discs near the plane
`x = 0`, along which they are cut and joined. -/
theorem exists_isSphereSeifertMatrix_of_isSumPosition
    {κ₁ κ₂ κ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (κ₁ 0) (κ₂ 0) (κ 0)) {G₁ G₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hG₁ : IsOrientedSpan κ₁ G₁ μ₁)
    (hG₂ : IsOrientedSpan κ₂ G₂ μ₂) {δ : ℝ} (hδ : 0 < δ)
    (hf₁ : G₁ ∩ {p | -δ < p 0} = planeDisc ∩ {p | -δ < p 0})
    (hf₂ : G₂ ∩ {p | p 0 < δ} = planeDisc ∩ {p | p 0 < δ}) :
    ∃ (r₁ r₂ : ℕ) (A₁ : Matrix (Fin r₁) (Fin r₁) ℤ) (A₂ : Matrix (Fin r₂) (Fin r₂) ℤ),
      IsSphereSeifertMatrix κ₁.toSphere A₁ ∧ IsSphereSeifertMatrix κ₂.toSphere A₂ ∧
        IsSphereSeifertMatrix κ.toSphere
          ((fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv) := by
  obtain ⟨μ, hμ, ⟨e⟩⟩ := h.exists_isOrientedSpan_glue hG₁ hG₂ hδ hf₁ hf₂
  obtain ⟨g₁, hg₁, -, hr₁⟩ := hG₁.exists_isOfType
  obtain ⟨g₂, hg₂, -, hr₂⟩ := hG₂.exists_isOfType
  obtain ⟨g, hg, -, hr⟩ := hμ.exists_isOfType
  obtain ⟨ν₁, S₁, ho₁, hS₁⟩ := hG₁.exists_isSeifertMatrixOn hg₁
  obtain ⟨ν₂, S₂, ho₂, hS₂⟩ := hG₂.exists_isSeifertMatrixOn hg₂
  obtain ⟨ν, S, ho, hS⟩ := hμ.exists_isSeifertMatrixOn hg
  obtain ⟨c₁, A₁, hc₁, hs₁, hA₁, hK₁⟩ := exists_curves_of_flat ho₁ hS₁ (one_mul 1) hδ
    fun p hp => mem_iff_of_flat_right hf₁ (by simpa using hp)
  obtain ⟨c₂, A₂, hc₂, hs₂, hA₂, hK₂⟩ := exists_curves_of_flat ho₂ hS₂ (s := -1) (by norm_num) hδ
    fun p hp => mem_iff_of_flat_left hf₂ (by linarith)
  refine ⟨_, _, A₁, A₂, hK₁, hK₂, ?_⟩
  have hs₁' : ∀ i z, (c₁ i z : EuclideanSpace ℝ (Fin 3)) 0 < 0 := fun i z => by
    simpa using hs₁ i z
  have hs₂' : ∀ i z, 0 < (c₂ i z : EuclideanSpace ℝ (Fin 3)) 0 := fun i z => by
    linarith [hs₂ i z]
  -- the normal of the boundary sum is that of the two surfaces
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hG : ∀ p : EuclideanSpace ℝ (Fin 3), -δ < p 0 → p 0 < δ → (p ∈ G₁ ↔ p ∈ G₂) :=
    fun p h1 h2 => (mem_iff_of_flat_right hf₁ h1).trans (mem_iff_of_flat_left hf₂ h2).symm
  have hν₁ : ∀ p ∈ G₁ ∩ {p | p 0 ≤ 0}, ν p = ν₁ p := fun p hp => by
    have hπ : ∀ᶠ t in 𝓝 Real.pi, Real.cos t < 0 :=
      Real.continuous_cos.continuousAt.eventually (gt_mem_nhds (by simp))
    refine normal_eq_of_inter_eq (U := {p | p 0 < δ}) ho ho₁ (isOpen_lt hx0 continuous_const)
      (Set.ext fun q => and_congr_left fun hq => ⟨?_, fun h1 => ?_⟩)
      (isConnected_inter_nonpos_of_flat hG₁.isConnected hδ hf₁).isPreconnected
      (fun q hq => ⟨Or.inl hq, lt_of_le_of_lt hq.2 hδ⟩)
      (hπ.mono fun t ht => h.2.2.2 t ht.le) ?_ hp
    · rintro (h1 | h1)
      · exact h1.1
      · exact (hG q (by linarith [h1.2.out]) hq).2 h1.1
    · rcases le_total (q 0) 0 with h0 | h0
      · exact Or.inl ⟨h1, h0⟩
      · exact Or.inr ⟨(hG q (by linarith) hq).1 h1, h0⟩
    · rw [h.2.2.2 _ hπ.self_of_nhds.le]
      obtain ⟨-, -, -, h1⟩ := h.1
      exact ⟨hG₁.carrier_subset (mem_iUnion.2 ⟨0, _, rfl⟩), (h1 _ hπ.self_of_nhds).le⟩
  have hν₂ : ∀ p ∈ G₂ ∩ {p | 0 ≤ p 0}, ν p = ν₂ p := fun p hp => by
    have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Real.cos t :=
      Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp))
    refine normal_eq_of_inter_eq (U := {p | -δ < p 0}) ho ho₂ (isOpen_lt continuous_const hx0)
      (Set.ext fun q => and_congr_left fun hq => ⟨?_, fun h1 => ?_⟩)
      (isConnected_inter_nonneg_of_flat hG₂.isConnected hδ hf₂).isPreconnected
      (fun q hq => ⟨Or.inr hq, lt_of_lt_of_le (neg_lt_zero.2 hδ) hq.2⟩)
      (h0.mono fun t ht => h.2.2.1 t ht.le) ?_ hp
    · rintro (h1 | h1)
      · exact (hG q hq (by linarith [h1.2.out])).1 h1.1
      · exact h1.1
    · rcases le_total (q 0) 0 with h0 | h0
      · exact Or.inl ⟨(hG q hq (by linarith)).2 h1, h0⟩
      · exact Or.inr ⟨h1, h0⟩
    · rw [h.2.2.1 _ h0.self_of_nhds.le]
      obtain ⟨-, -, -, h1⟩ := h.2.1
      exact ⟨hG₂.carrier_subset (mem_iUnion.2 ⟨0, _, rfl⟩), (h1 _ h0.self_of_nhds).le⟩
  -- the curves of the two surfaces, in the boundary sum
  let d₁ : Fin (2 * g₁) → C(Circle, ↥(G₁ ∩ {p | p 0 ≤ 0} ∪ G₂ ∩ {p | 0 ≤ p 0})) := fun i =>
    ⟨fun z => ⟨c₁ i z, Or.inl ⟨(c₁ i z).2, (hs₁' i z).le⟩⟩, by fun_prop⟩
  let d₂ : Fin (2 * g₂) → C(Circle, ↥(G₁ ∩ {p | p 0 ≤ 0} ∪ G₂ ∩ {p | 0 ≤ p 0})) := fun i =>
    ⟨fun z => ⟨c₂ i z, Or.inr ⟨(c₂ i z).2, (hs₂' i z).le⟩⟩, by fun_prop⟩
  have hW := ofCurves_fromBlocks (ν := ν) ho.2.2.2.1 d₁ d₂ hc₁ hc₂ hs₁' hs₂'
    (hA₁.mono fun ε hε i j => (hε i j).trans (congrArg _ (funext fun t => by
      rw [IsSeifertMatrix.pushOff, IsSeifertMatrix.pushOff]
      exact congrArg _ (congrArg _ (hν₁ _ ⟨(c₁ j _).2, (hs₁' j _).le⟩).symm))))
    (hA₂.mono fun ε hε i j => (hε i j).trans (congrArg _ (funext fun t => by
      rw [IsSeifertMatrix.pushOff, IsSeifertMatrix.pushOff]
      exact congrArg _ (congrArg _ (hν₂ _ ⟨(c₂ j _).2, (hs₂' j _).le⟩).symm))))
  refine isSphereSeifertMatrix_of_isUnit ho hS _ (fun i => ?_) hW ?_ ?_
  · rcases finSumFinEquiv.symm i with i | i
    · exact hc₁ i
    · exact hc₂ i
  · have e : (fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv -
        ((fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv).transpose =
        (fromBlocks (A₁ - A₁.transpose) 0 0 (A₂ - A₂.transpose)).reindex finSumFinEquiv
          finSumFinEquiv := by
      ext i j
      simp only [reindex_apply, Matrix.sub_apply, submatrix_apply, transpose_apply]
      rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
    rw [e, det_reindex_self, det_fromBlocks_zero₂₁]
    exact hK₁.isUnit_det_sub_transpose.mul hK₂.isUnit_det_sub_transpose
  · rw [← hr, e.finrank_eq, ← hr₁, ← hr₂]
    exact Module.finrank_prod_le_add ℤ _ _

/-- **A Seifert matrix of a connected sum**: the block sum of Seifert matrices of the summands. -/
theorem exists_isSphereSeifertMatrix_fromBlocks
    {K₁ K₂ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) :
    ∃ (r₁ r₂ : ℕ) (A₁ : Matrix (Fin r₁) (Fin r₁) ℤ) (A₂ : Matrix (Fin r₂) (Fin r₂) ℤ),
      IsSphereSeifertMatrix K₁ A₁ ∧ IsSphereSeifertMatrix K₂ A₂ ∧
        IsSphereSeifertMatrix K
          ((fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv) := by
  have hcongr : ∀ {J J' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ}
      {A : Matrix (Fin r) (Fin r) ℤ}, J.IsotopicB J' → IsSphereSeifertMatrix J' A →
      IsSphereSeifertMatrix J A := fun hJ ⟨k, F, ν, hk, hrest⟩ => ⟨k, F, ν, hJ.trans hk, hrest⟩
  obtain ⟨k₁, k₂, k, i₁, i₂, i, hs⟩ := h
  obtain ⟨F₁, ν₁, h₁⟩ := exists_isOrientedSpan k₁
  obtain ⟨F₂, ν₂, h₂⟩ := exists_isOrientedSpan k₂
  -- surfaces of capped knots, flat near the cap
  obtain ⟨κ₁, G₁, μ₁, η₁, hη₁, hiso₁, hG₁, -, hcap₁, hflat₁⟩ := h₁.exists_isRightCapped_flat
  obtain ⟨κ₂, G₂, μ₂, η₂, hη₂, hiso₂, hG₂, -, hcap₂, hflat₂⟩ := h₂.exists_isLeftCapped_flat
  obtain ⟨κ, -, hκ⟩ := exists_isSumPosition_of_capped κ₁ κ₂ hcap₁ hcap₂
  obtain ⟨r₁, r₂, A₁, A₂, hA₁, hA₂, hA⟩ := exists_isSphereSeifertMatrix_of_isSumPosition hκ hG₁ hG₂
    (lt_min hη₁ hη₂)
    (Set.ext fun p => and_congr_left fun hp => mem_iff_of_flat_right hflat₁
      ((neg_le_neg (min_le_left η₁ η₂)).trans_lt hp))
    (Set.ext fun p => and_congr_left fun hp => mem_iff_of_flat_left hflat₂
      (lt_of_lt_of_le hp (min_le_right η₁ η₂)))
  refine ⟨r₁, r₂, A₁, A₂, hcongr (i₁.trans hiso₁.symm.toSphere) hA₁,
    hcongr (i₂.trans hiso₂.symm.toSphere) hA₂, hcongr (i.trans ?_) hA⟩
  exact (hs.isotopic ⟨κ₁, κ₂, κ, hiso₁, hiso₂, Link.IsotopicB.refl κ, hκ⟩).toSphere

end MixedLemmas.Levine
