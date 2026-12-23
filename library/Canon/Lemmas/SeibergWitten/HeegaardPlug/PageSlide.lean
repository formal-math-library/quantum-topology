/-
Maps that move points along the lines of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSaddle

/-!
# Slides along the lines through the pages

Between the pages of an aligned field its lines are coordinates, and the field does not depend on
the time. If we move the points of the pages to other times, then the two-form does not change, and
no vector becomes longer if the new time is slower.

## Main definition

* `SeibergWitten.HeegaardPlug.ExactField.IsSlideAt`: such maps, at a point.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.isLineMap_pageLine`: the coordinates far from the edges.
* `SeibergWitten.HeegaardPlug.AlignedField.isSlideAt_pageLine`: slides through the pages.
-/

open Complex EmbeddedContact.Flat Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- At the point `x` the map `g` takes the field to itself, up to the factor `c`. It makes no vector
longer, and preserves the two-form. -/
structure IsSlideAt (N : ExactField o) (g : M → M) (c : ℝ) (x : M) : Prop where
  coord_field : N.coord (g x) (mfderiv (𝓡 3) (𝓡 3) g x (N.vector (N.field x) x)) =
    c • N.field (g x)
  dotProduct_le (u : Fin 3 → ℝ) :
    let v := N.coord (g x) (mfderiv (𝓡 3) (𝓡 3) g x (N.vector u x))
    v ⬝ᵥ v ≤ u ⬝ᵥ u
  pullback_eq : pullback (𝓡 3) (𝓡 3) g (extDeriv (𝓡 3) N.form) x = extDeriv (𝓡 3) N.form x

variable {N : ExactField o} {τ : ℝ} {ν : ℂ} {n : ℂ × ℝ → M} {p q : ℂ × ℝ}

/-- The two-form in the coordinates of the lines. -/
theorem IsLineMap.extDeriv_eq (h : N.IsLineMap τ ν n p) (u v : ℂ × ℝ) : extDeriv (𝓡 3) N.form (n p)
    ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v] =
      (conj u.1 * v.1).im := by
  obtain ⟨K, h1, h2⟩ := h.exists_coord_eq h.im_pos
  have h3 : N.field (n p) ⬝ᵥ N.field (n p) = 1 := h.dotProduct_self
  refine (congrArg₂ (fun v w => extDeriv (𝓡 3) N.form (n p) ![v, w]) (N.vector_coord _ _).symm
    (N.vector_coord _ _).symm).trans ((N.extDeriv_apply _ _ _).trans ?_)
  rw [h1, h1]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
    add_zero, dotProduct_add, dotProduct_smul, dot_self_cross, dot_cross_self, (h2 u.1 v.1).2.2, h3,
    smul_eq_mul, mul_one, mul_zero]

/-- **Slides along the lines** are slower there. -/
theorem IsLineMap.isSlideAt (h : N.IsLineMap τ ν n p) (h' : N.IsLineMap τ ν n q)
    (hτ : τ = 1 ∨ τ = -1) {g : M → M} (hg : g (n p) = n q) {c : ℝ} (hc : |c| ≤ 1)
    (hgn : ∀ v : ℂ × ℝ, (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) g (n p)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v)) = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q (v.1, c * v.2)) :
    N.IsSlideAt g c (n p) := by
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  let D (q : ℂ × ℝ) : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q
  let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) g (n p)
  let Y (x : M) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℝ) := (N.coord x).toLinearMap
  let Z (x : M) (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := N.vector u x
  have hY (x u) : Y x (Z x u) = u := N.coord_vector x u
  have hZ (x v) : Z x (Y x v) = v := N.vector_coord x v
  have h0 (q : ℂ × ℝ) (h : N.IsLineMap τ ν n q) (r : ℝ) :
      D q (0, r) = (r * τ) • Z (n q) (N.field (n q)) := by
    have h1 : D q (0, 1) = τ • Z (n q) (N.field (n q)) := h.mfderiv_apply
    have h2 : ((0, r) : ℂ × ℝ) = r • (0, 1) := by simp
    rw [h2, map_smul, h1, smul_smul]
  have h1 (q : ℂ × ℝ) (h : N.IsLineMap τ ν n q) (v : ℂ × ℝ) :
      Y (n q) (D q v) ⬝ᵥ Y (n q) (D q v) = turnSq ν v := h.dotProduct_coord hτ h.im_pos v
  have h2 : Function.Surjective (D p) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D p).toLinearMap)
      (by simp)).1 ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have hν := h.im_pos
    have h2 := h1 p h v
    rw [show D p v = 0 from hv, map_zero, zero_dotProduct, turnSq_eq hν.ne'] at h2
    have h3 : 0 ≤ v.1.im ^ 2 / ν.im := by positivity
    have h4 := mul_nonneg hν.le (sq_nonneg (v.1.re - ν.re / ν.im * v.1.im))
    have h5 : v.1.im = 0 := by
      have h5 : v.1.im ^ 2 / ν.im = 0 := by linarith [sq_nonneg v.2]
      simpa [hν.ne'] using h5
    have h6 : v.2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith [sq_nonneg v.2])
    have h7 : v.1.re = 0 := by simpa [hν.ne', h5, h6] using h2
    exact Prod.ext (Complex.ext h7 h5) h6
  have h3 (v : ℂ × ℝ) : G (D p v) = D q (v.1, c * v.2) := hgn v
  refine ⟨?_, fun u => ?_, ?_⟩
  · change Y (g (n p)) (G (Z (n p) (N.field (n p)))) = _
    have h4 : Z (n p) (N.field (n p)) = D p (0, τ) := by rw [h0 p h, hττ, one_smul]
    rw [h4, h3, h0 q h', mul_assoc, hττ, mul_one, map_smul, hg, hY]
  · obtain ⟨v, hv⟩ := h2 (Z (n p) u)
    change Y (g (n p)) (G (Z (n p) u)) ⬝ᵥ Y (g (n p)) (G (Z (n p) u)) ≤ u ⬝ᵥ u
    rw [← hY (n p) u, ← hv, hZ, h3, hg, h1 q h', h1 p h]
    have h6 : (c * v.2) ^ 2 ≤ v.2 ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one c).2 hc)
    simp only [turnSq]
    linarith
  · ext u
    obtain ⟨v, hv⟩ := h2 (u 0)
    obtain ⟨v', hv'⟩ := h2 (u 1)
    have h4 : u = ![D p v, D p v'] := by
      funext i
      fin_cases i
      exacts [hv.symm, hv'.symm]
    rw [pullback_apply, h4]
    refine Eq.trans ?_ (h.extDeriv_eq v v').symm
    refine Eq.trans ?_ (h'.extDeriv_eq (v.1, c * v.2) (v'.1, c * v'.2))
    let W (x : M) (u : Fin 2 → EuclideanSpace ℝ (Fin 3)) : ℝ := extDeriv (𝓡 3) N.form x u
    change W (g (n p)) (fun i => G (![D p v, D p v'] i)) = W (n q) ![D q _, D q _]
    rw [hg, ← h3, ← h3]
    congr 1
    funext i
    fin_cases i <;> rfl

/-- A map that moves the points of the lines to other times has this derivative. -/
theorem IsLineMap.mfderiv_slide {z : ℂ} {t c : ℝ} {ϑ : ℝ → ℝ} (h : N.IsLineMap τ ν n (z, t))
    (h' : N.IsLineMap τ ν n (z, ϑ t)) {g : M → M} (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g (n (z, t)))
    (hϑ : HasDerivAt ϑ c t) (hgn : ∀ᶠ p in 𝓝 (z, t), g (n p) = n (p.1, ϑ p.2)) (v : ℂ × ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) g (n (z, t))
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (z, t) v)) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (z, ϑ t) (v.1, c * v.2) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℝ => (p.1, ϑ p.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (c • .snd ℝ ℂ ℝ)) (z, t) :=
    hasFDerivAt_fst.prodMk (hϑ.comp_hasFDerivAt (z, t) hasFDerivAt_snd)
  have h2 := HasMFDerivAt.comp (z, t) hg.hasMFDerivAt
    (h.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := HasMFDerivAt.comp (z, t) (g := n) (f := fun p : ℂ × ℝ => (p.1, ϑ p.2))
    (h'.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt h1.hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique h2 (h3.congr_of_eventuallyEq hgn)) v

end SeibergWitten.HeegaardPlug.ExactField

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The derivatives of the lines through the pages, also far from the edges. -/
theorem AlignedField.mfderiv_pageLine (N : AlignedField F A H P ν ε δ μ B) {j : Fin g ⊕ Fin g}
    {p : ℂ × ℝ} (hP : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) p.1)
    (hs : N.edgePoint j (P j p.1) p.2 ∈ F.page.source) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.pageLine j) p ∧ ∀ v : ℂ × ℝ,
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) p v) =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (N.edgePoint j (P j p.1) p.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) p.1 v.1, -(zeroSign j * v.2)) := by
  have h2 := F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds hs)
  let m (p : ℂ × ℝ) : S × ℝ := N.edgePoint j (P j p.1) p.2
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ m p :=
    (hP.comp p contDiff_fst.contMDiff.contMDiffAt).prodMk
      (contDiff_const.sub (contDiff_const.mul
        (contDiff_const.add contDiff_snd))).contMDiff.contMDiffAt
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) p.1
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) m p
      ((A.comp (.fst ℝ ℂ ℝ)).prod (-(zeroSign j • .snd ℝ ℂ ℝ))) :=
    ((hP.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.hasMFDerivAt).prodMk
        ((((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.const_add _).const_mul
          (zeroSign j)).const_sub (3 / 2)).hasMFDerivAt
  exact ⟨ContMDiffAt.comp p h2 h3, DFunLike.congr_fun
    (HasMFDerivAt.comp p (h2.mdifferentiableAt (by simp)).hasMFDerivAt h4).mfderiv⟩

/-- **The lines through the pages** are coordinates along each field that is that of the plug in the
pages, if they are such coordinates at one time. -/
theorem AlignedField.isLineMap_pageLine (N : AlignedField F A H P ν ε δ μ B) {G : ExactField o}
    (hG : G.frame = N.frame) (hGA : ∀ y ∉ A, G.form y = N.form y) (hB : H.radius 0 < B) (hε : 0 < ε)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) {j : Fin g ⊕ Fin g}
    {z : ℂ} (hP : ∀ᶠ y in 𝓝 z, F.height (P j y) = 0) (hPz : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z)
    {t t' : ℝ} (ht : t ∈ Ioo (-(1 - 2 * ε)) 0) (ht' : t' ∈ Ioo (-(1 - 2 * ε)) 0)
    (hs : N.edgePoint j (P j z) t ∈ F.page.source) {ν' : ℂ}
    (hν : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z ν') =
      I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z (1 : ℂ)))
    (h : N.IsLineMap (-zeroSign j) ν' (N.pageLine j) (z, t)) :
    N.edgePoint j (P j z) t' ∈ F.page.source ∧
      G.IsLineMap (-zeroSign j) ν' (N.pageLine j) (z, t') := by
  have h0 (t : ℝ) (ht : t ∈ Ioo (-(1 - 2 * ε)) 0) :
      (N.edgePoint j (P j z) t).2 ∈ Ioo (1 + ε) (2 - ε) := by
    have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
    rw [edgePoint]
    rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2]
  have hs' : N.edgePoint j (P j z) t' ∈ F.page.source := by
    obtain ⟨h1, h2⟩ := h0 t' ht'
    rw [F.page_source] at hs ⊢
    exact ⟨hs.1, ⟨by linarith, by linarith⟩, fun h3 => by linarith, fun h3 => by linarith⟩
  have he (t : ℝ) : N.edgePoint j (P j z) t =
      (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε) - zeroSign j * t) :=
    Prod.ext rfl (by simp only [edgePoint]; ring)
  -- near the points of the pages the fields are that of the plug
  have hA (y : M) (hy : y ∉ A) (i : Fin g ⊕ Fin g) : y ∉ N.handle i '' closedBall 0 H.core := by
    rintro ⟨p, hp, rfl⟩
    exact hy (N.handle_subset i ((N.handle i).map_source ((N.isScaled i).source_eq ▸
      closedBall_subset_ball ((H.le_radius 0 le_rfl).trans_lt hB) hp)))
  have h1 (t : ℝ) (ht : t ∈ Ioo (-(1 - 2 * ε)) 0) (hs : N.edgePoint j (P j z) t ∈ F.page.source) :
      ∀ᶠ y in 𝓝 (F.page (N.edgePoint j (P j z) t)), N.form y = F.form y ∧ G.form y = F.form y := by
    filter_upwards [(F.page.isOpen_image_source_inter
      (isOpen_Ioo.preimage continuous_snd)).mem_nhds ⟨_, ⟨hs, h0 t ht⟩, rfl⟩]
    rintro _ ⟨q, hq, rfl⟩
    have h1 := (hF q hq.1 hq.2).1
    have h2 := N.form_eq _ (hA _ h1)
    exact ⟨h2, (hGA _ h1).trans h2⟩
  obtain ⟨hxA, h2⟩ := hF _ hs' (h0 t' ht')
  have h3 (k) : G.frame k (F.page (N.edgePoint j (P j z) t')) =
      F.frame k (F.page (N.edgePoint j (P j z) t')) := by rw [hG, N.frame_eq _ hxA]
  have h4 := ExactField.field_eq_of_eventually ((h1 t' ht' hs').mono fun y hy => hy.2) h3
  have h5 : G.IsProductAt F.height F.page (N.edgePoint j (P j z) t') := by
    refine ⟨h2.contMDiffAt, h2.mfderiv_apply.trans ?_, fun w => ?_⟩
    · simp only [ExactField.vector, h4, h3]
    · exact (DFunLike.congr_fun (leftMul_congr h3 h4) _).trans (h2.leftMul_apply w)
  -- the two-form
  have h6 (t : ℝ) (hs : N.edgePoint j (P j z) t ∈ F.page.source) (v : ℂ) :
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page
        (N.edgePoint j (P j z) t) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z v, (0 : ℝ))) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (z, t) (v, (0 : ℝ)) := by
    refine Eq.trans ?_ ((N.mfderiv_pageLine (p := (z, t)) hPz hs).2 (v, 0)).symm
    rw [mul_zero, neg_zero]
  have h7 : extDeriv (𝓡 3) F.form (F.page (N.edgePoint j (P j z) t))
      ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (N.edgePoint j (P j z) t)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z (1 : ℂ), (0 : ℝ)),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (N.edgePoint j (P j z) t)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z I, (0 : ℝ))] = 1 := by
    rw [← extDeriv_congr_of_eventuallyEq ((h1 t ht hs).mono fun y hy => hy.1)]
    exact (congrArg₂ (fun u v => extDeriv (𝓡 3) N.form (F.page (N.edgePoint j (P j z) t)) ![u, v])
      (h6 t hs 1) (h6 t hs I)).trans h.extDeriv_apply
  refine ⟨hs', ?_⟩
  have h8 := h1 t' ht' hs'
  rw [he] at h5 hs' h4 h7 h8 hxA
  refine h5.isLineMap hPz (F.isSmoothChart_page.contMDiffOn.contMDiffAt
    (F.page.open_source.mem_nhds hs')) ?_ ?_ hP hν (.of_forall fun p => ?_)
  · intro v
    rw [extDeriv_congr_of_eventuallyEq (h8.mono fun y hy => hy.2)]
    exact (F.extDeriv_page_eq hs' (he t ▸ hs) _ _).trans h7
  · rw [h4, ← ExactField.field_eq_of_eventually (h8.mono fun y hy => hy.1) (N.frame_eq _ hxA)]
    exact N.dotProduct_self _ (hA _ hxA)
  · exact congrArg (fun t => F.page (P j p.1, t)) (by ring)

/-- **Slides along the lines through the pages.** -/
theorem AlignedField.isSlideAt_pageLine (N : AlignedField F A H P ν ε δ μ B) {G : ExactField o}
    (hG : G.frame = N.frame) (hGA : ∀ y ∉ A, G.form y = N.form y) (hB : H.radius 0 < B) (hε : 0 < ε)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) {j : Fin g ⊕ Fin g}
    {z : ℂ} (hP : ∀ᶠ y in 𝓝 z, F.height (P j y) = 0) (hPz : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo (-(1 - 2 * ε)) 0) (ht : t ∈ Ioo (-(1 - 2 * ε)) 0)
    (hs : N.edgePoint j (P j z) t₀ ∈ F.page.source) {ν' : ℂ}
    (hν : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z ν') =
      I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z (1 : ℂ)))
    (h : N.IsLineMap (-zeroSign j) ν' (N.pageLine j) (z, t₀)) {f : M → M} {ϑ : ℝ → ℝ}
    (hϑ : ContDiff ℝ ∞ ϑ) (hϑt : ϑ t ∈ Ioo (-(1 - 2 * ε)) 0) (hϑ' : |deriv ϑ t| ≤ 1)
    (hf : ∀ᶠ s in 𝓝 t, ∀ p, N.edgePoint j p s ∈ F.page.source →
      f (F.page (N.edgePoint j p s)) = F.page (N.edgePoint j p (ϑ s))) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (N.pageLine j (z, t)) ∧
      G.IsSlideAt f (deriv ϑ t) (N.pageLine j (z, t)) ∧ ∀ v : ℂ × ℝ,
        (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) f (N.pageLine j (z, t))
          (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (z, t) v)) =
            mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (z, ϑ t) (v.1, deriv ϑ t * v.2) := by
  have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
  have hσσ : (zeroSign j : ℝ) * zeroSign j = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  obtain ⟨h1, h2⟩ := N.isLineMap_pageLine hG hGA hB hε hF hP hPz ht₀ ht hs hν h
  obtain ⟨h3, h4⟩ := N.isLineMap_pageLine hG hGA hB hε hF hP hPz ht₀ hϑt hs hν h
  have h5 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (N.pageLine j (z, t)) := by
    let τ (s : ℝ) : ℝ := zeroSign j * (3 / 2 - s) - (1 / 2 - ε)
    have hτ (q : S × ℝ) : N.edgePoint j q.1 (τ q.2) = q := by
      refine Prod.ext rfl ?_
      change 3 / 2 - zeroSign j * (1 / 2 - ε + (zeroSign j * (3 / 2 - q.2) - (1 / 2 - ε))) = q.2
      linear_combination (q.2 - 3 / 2) * hσσ
    have hτt : τ (N.edgePoint j (P j z) t).2 = t := by
      change zeroSign j * (3 / 2 - (3 / 2 - zeroSign j * (1 / 2 - ε + t))) - (1 / 2 - ε) = t
      linear_combination (1 / 2 - ε + t) * hσσ
    have h5 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : S × ℝ => N.edgePoint j q.1 (ϑ (τ q.2))) (N.edgePoint j (P j z) t) := by
      refine contMDiffAt_fst.prodMk (ContMDiffAt.comp _ (g := fun s : ℝ =>
        3 / 2 - zeroSign j * (1 / 2 - ε + ϑ (τ s))) (ContDiff.contMDiff ?_).contMDiffAt
          contMDiffAt_snd)
      have : ContDiff ℝ ∞ τ := by fun_prop
      fun_prop
    have h6 : F.page (N.edgePoint j (P j z) t) ∈ F.page.target := F.page.map_source h1
    have h7 := F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt (F.page.open_target.mem_nhds h6)
    have h8 := F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds h3)
    have h9 : F.page.symm (F.page (N.edgePoint j (P j z) t)) = N.edgePoint j (P j z) t :=
      F.page.left_inv h1
    have h10 : τ (F.page.symm (F.page (N.edgePoint j (P j z) t))).2 = t := by rw [h9, hτt]
    refine (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) _ (g := F.page)
      (f := fun y => N.edgePoint j (F.page.symm y).1 (ϑ (τ (F.page.symm y).2))) ?_
        (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) _
          (g := fun q : S × ℝ => N.edgePoint j q.1 (ϑ (τ q.2))) ?_ h7)).congr_of_eventuallyEq ?_
    · rw [h10, h9]
      exact h8
    · rw [h9]
      exact h5
    · have h11 : Tendsto (fun y => τ (F.page.symm y).2) (𝓝 (F.page (N.edgePoint j (P j z) t)))
          (𝓝 t) := by
        have h11 : ContinuousAt (fun y => τ (F.page.symm y).2)
            (F.page (N.edgePoint j (P j z) t)) := by
          have := (F.page.symm.continuousAt h6).snd
          fun_prop
        rwa [ContinuousAt, h10] at h11
      filter_upwards [h11.eventually hf, F.page.open_target.mem_nhds h6] with y hy hy'
      have h12 := hy (F.page.symm y).1
      rw [hτ, F.page.right_inv hy'] at h12
      exact h12 (F.page.map_target hy')
  have h6 : ContinuousAt (fun p : ℂ × ℝ => N.edgePoint j (P j p.1) p.2) (z, t) :=
    (hPz.continuousAt.comp (f := Prod.fst) (x := (z, t)) continuousAt_fst).prodMk (by fun_prop)
  have h7 : ∀ᶠ p in 𝓝 (z, t), f (N.pageLine j p) = N.pageLine j (p.1, ϑ p.2) := by
    filter_upwards [h6.eventually (F.page.open_source.mem_nhds h1), continuousAt_snd.eventually hf]
      with p hp hp' using hp' _ hp
  have h8 := h2.mfderiv_slide h4 (h5.mdifferentiableAt (by simp))
    (hϑ.differentiable (by simp) t).hasDerivAt h7
  exact ⟨h5, h2.isSlideAt h4 (by rcases hσ with h | h <;> simp [h]) h7.self_of_nhds hϑ' h8, h8⟩

end SeibergWitten.HeegaardPlug
