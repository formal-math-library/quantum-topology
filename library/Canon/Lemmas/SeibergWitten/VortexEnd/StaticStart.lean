/-
Approximate solutions of the Seiberg-Witten equations along surfaces that do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticSetting
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticTube
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyMonopole

/-!
# Approximate solutions that do not move

Along a surface that does not move there are approximate solutions of the Seiberg-Witten equations
that do not move either. We join the explicit field of a normal section with static solutions near
the multiple orbits, with the vacuum, and with static solutions near the zeros of the perturbation.

## Main results

* `SeibergWitten.VortexEnd.StillSet.exists_isSurfaceStart_const_of_isJoined`: for a given normal
  section.
* `SeibergWitten.VortexEnd.StillSet.exists_isSurfaceStart_const`
-/

open Complex Filter Manifold MonopoleFloer Polynomial SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The polynomial of sheets on the core. -/
private theorem sheetPolynomial_eq_pow {m : ℕ} {a : Fin m → ℂ → ℂ} {b : ℂ} (h : ∀ j, a j b = 0)
    (ρ : ℝ) : sheetPolynomial ρ a b = X ^ m := by
  simp [sheetPolynomial, h]

/-- The degree is the number of the sheets. -/
private theorem natDegree_sheetPolynomial {m : ℕ} (a : Fin m → ℂ → ℂ) (ρ : ℝ) (b : ℂ) :
    (sheetPolynomial ρ a b).natDegree = m := by
  rw [sheetPolynomial, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]

/-- At ends with all sheets on the core the potential is that of a power. -/
private theorem isNearPotential_of_eq_zero {m : ℕ} {a : Fin m → ℂ → ℂ} {κ ρ τ φ S ε : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hε : 0 ≤ ε) (h : ∀ j (b : ℂ), S < b.re → a j b = 0) :
    IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) (fun _ => potential κ (X ^ m)) ∧
      IsEndVortex κ ρ S (sheetPolynomial ρ a) fun _ => potential κ (X ^ m) := by
  refine ⟨{ isNearPotential_core m ρ τ φ S hκ hε with norm_le := fun n b z hn hb => ?_ },
    fun b w hb => ?_⟩
  · refine (congrArg norm (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ n).eq_of_nhds).trans_le
      ((isNearPotential_core m ρ τ φ S hκ hε).norm_le n b z hn hb)
    have h1 : ContinuousAt (fun p : ℂ × ℂ => (p.1 / ρ).re) (ρ * b, z) := by fun_prop
    filter_upwards [h1.eventually_const_lt (u := S) (by simpa [hρ.ne'] using hb)] with p hp
    rw [sheetPolynomial_eq_pow fun j => h j _ hp, sheetPolynomial_zero]
  · rw [isEndVortex_core m ρ S hκ b w hb, endSection, endSection, sheetPolynomial_zero,
      sheetPolynomial_eq_pow fun j => h j b hb]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {T : ι → LinearTube e}
  {k : ι → ℕ}

section

variable {v : Y → Fin 3 → ℝ} {μ : Y → ℝ}

/-- The explicit field of a normal section that does not move. -/
private theorem exists_baseField (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {κ : ℝ} (hκ : 0 < κ)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hμ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ μ) {m : ℝ} (hm : 0 < m) (hμm : ∀ y, m ≤ μ y) {f : ℂ → ℝ}
    (hf : IsProfile κ f) {U : Set Y} {σ P B : Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u (fun _ => v) (univ ×ˢ U) (fun _ => σ) (fun _ => P) fun _ => B)
    {M : ℝ} (hμσ : ∀ y ∈ U, |μ y - 1| ≤ M * ‖σ y‖ ^ 2) {b₀ : Y → Fin 3 → ℝ}
    (hb₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b₀) : ∃ C c ρ₀ : ℝ, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ →
      ∃ A φ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ ∀ t y,
        (‖A y‖ ≤ C * ρ ∧ ‖φ y‖ ≤ C * ρ) ∧
        (‖A y - (vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) t y +
            strengthForm e (fun _ => v) (fun _ => μ) t y)‖ ≤ C / ρ ∧
          ‖φ y - √(μ y) • vortexSpinor κ f ρ (fun _ => σ) (fun _ => B) t y‖ ≤ C / ρ) ∧
        (y ∈ U → ‖pathError he u (fun _ y => (2 * κ * ρ ^ 2 * μ y) • v y - b₀ y) (fun _ => A)
          (fun _ => φ) t y‖ ≤ C * (Real.exp (-(c * ρ * ‖σ y‖)) + ρ⁻¹)) := by
  have h0 {f : ℝ → Y → ℍ[ℝ]} (t : ℝ)
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f t) :=
    hf.comp (f := fun y : Y => (t, y)) (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨C, c, ρ₀, hc, h1⟩ := hσ.exists_constant_ends hn hn1 hκ (.const he hv) (fun _ => hv1)
    (.const he hμ) hm (fun _ => hμm) hf (fun j => by
      fin_cases j
      exacts [.const he (h0 (f := fun _ => σ) 0 hσ.contMDiff),
        .const he (h0 (f := fun _ => P) 0 hσ.contMDiff_form),
        .const he (h0 (f := fun _ => B) 0 hσ.contMDiff_spinor)])
    (fun _ y h => hμσ y h.2) hb₀ one_pos
  refine ⟨C, c, ρ₀, hc, fun ρ hρ => ?_⟩
  obtain ⟨A, φ, hA, hφ, h2, h3⟩ := h1 ρ hρ
  obtain ⟨T, hT⟩ : ∃ T, T = ρ ^ (1 : ℝ) + 1 := ⟨_, rfl⟩
  refine ⟨A T, φ T, h0 T hA, h0 T hφ, fun t y => ?_⟩
  obtain ⟨h4, h5, h6⟩ := h3 T y
  refine ⟨h4, ?_, fun hy => ?_⟩
  · have h7 : vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) t y =
        vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) T y := by
      simp only [vortexForm, pathGradient, VortexSurface.pathDeriv, pathDirac, deriv_const]
    have h8 : strengthForm e (fun _ => v) (fun _ => μ) t y =
        strengthForm e (fun _ => v) (fun _ => μ) T y := by
      simp only [strengthForm, pathGradient, VortexSurface.pathDeriv, deriv_const]
    rw [h7, h8]
    exact h5
  · have h7 : ∀ᶠ p : ℝ × Y in 𝓝 (T, y), A p.1 p.2 = A T p.2 ∧ φ p.1 p.2 = φ T p.2 := by
      filter_upwards [continuous_fst.continuousAt.eventually_const_lt
        (show ρ ^ (1 : ℝ) < (T, y).1 by rw [hT]; exact lt_add_one _)] with p hp
      have h8 := h2 1 (.inl rfl) p.1 hp.le p.2
      have h9 := h2 1 (.inl rfl) T (by rw [hT]; exact (lt_add_one _).le) p.2
      simp only [one_mul] at h8 h9
      exact ⟨h8.1.trans h9.1.symm, h8.2.trans h9.2.symm⟩
    rw [pathError_const_apply, ← pathError_const_apply T, ← pathError_congr (h7.mono fun _ h => h.1)
      (h7.mono fun _ h => h.2)]
    exact h6 fun _ _ _ => ⟨trivial, hy⟩

end

/-- Cut-off functions for the pieces and for the tubes about multiple orbits. -/
private theorem exists_staticCutoff [Finite J] :
    ∃ χ : Option J ⊕ {i // 1 < k i} → Y → ℝ, (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (χ j)) ∧
      (∀ j y, χ j y ∈ Icc 0 1) ∧ (∀ j, ∀ y ∉ Sum.elim N.piece
        (fun i : {i // 1 < k i} => (T i).image (2 / 3 * (T i).radius)) j, ∀ᶠ z in 𝓝 y, χ j z = 0) ∧
      ∀ y, (y ∈ N.carrier ∨ ∃ i, 1 < k i ∧ y ∈ (T i).image ((T i).radius / 2)) →
        ∃ j, ∀ᶠ z in 𝓝 y, χ j z = 1 := by
  have hR (i : ι) := (T i).radius_pos
  obtain ⟨χ, h1, h2, h3, h4⟩ := N.exists_cutoff
  choose ψ h5 h6 h7 using fun i => exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    ((T i).isOpen_image he (d := 2 / 3 * (T i).radius) (by linarith [hR i])).isClosed_compl
    ((T i).isClosed_image_le (d := (T i).radius / 2) (by linarith [hR i]))
    (disjoint_compl_left_iff_subset.2 (image_mono fun p hp =>
      (show ‖p.2‖ ≤ _ from hp).trans_lt (by linarith [hR i])))
  refine ⟨Sum.elim χ fun i => ψ i, ?_, ?_, ?_, ?_⟩
  · rintro (j | i)
    exacts [h1 j, (ψ i).contMDiff]
  · rintro (j | i)
    exacts [h2 j, h7 i]
  · rintro (j | i)
    exacts [h3 j, fun y hy => eventually_nhdsSet_iff_forall.1 (h5 i) y hy]
  · rintro y (hy | ⟨i, hi, p, hp, rfl⟩)
    · obtain ⟨j, hj⟩ := h4 y hy
      exact ⟨.inl j, hj⟩
    · exact ⟨.inr ⟨i, hi⟩, eventually_nhdsSet_iff_forall.1 (h6 i) _
        ⟨p, (show ‖p.2‖ < _ from hp).le, rfl⟩⟩

/-- A cut-off function for the explicit field. -/
private theorem exists_staticRegion_cutoff [Finite ι] {V : Set Y}
    (hV : closure V ⊆ interior N.carrier) {r : ℝ} (hr : ∀ i, r < (T i).radius / 2) :
    ∃ ξ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ ∧
      (∀ y, 0 < ξ y → y ∉ V ∧ ∀ i, 1 < k i → y ∉ (T i).image r) ∧
      ∀ y ∉ interior N.carrier, (∀ i, 1 < k i → y ∉ (T i).image ((T i).radius / 2)) → ξ y = 1 := by
  have hR (i : ι) := (T i).radius_pos
  have h1 : IsClosed (closure V ∪ ⋃ i : {i // 1 < k i}, T i '' {p | ‖p.2‖ ≤ r}) :=
    isClosed_closure.union (isClosed_iUnion_of_finite fun i =>
      (T i).isClosed_image_le (by linarith [hR i, hr i]))
  have h2 : IsClosed ((interior N.carrier)ᶜ ∩
      ⋂ i : {i // 1 < k i}, ((T i).image ((T i).radius / 2))ᶜ) :=
    isOpen_interior.isClosed_compl.inter (isClosed_iInter fun i =>
      ((T i).isOpen_image he (by linarith [hR i])).isClosed_compl)
  obtain ⟨ξ, h3, h4, h5⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) h1 h2
    (disjoint_left.2 fun y hy hy' => by
      rcases hy with hy | hy
      · exact hy'.1 (hV hy)
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
        exact mem_iInter.1 hy'.2 i ⟨p, (show ‖p.2‖ ≤ r from hp).trans_lt (hr i), rfl⟩)
  refine ⟨ξ, ξ.contMDiff, fun y hy => ⟨fun h => hy.ne' (h3 (.inl (subset_closure h))),
    fun i hi ⟨p, hp, h⟩ => hy.ne' (h3 (.inr (mem_iUnion.2 ⟨⟨i, hi⟩, p, ?_, h⟩)))⟩, fun y hy h => h4
      ⟨hy, mem_iInter.2 fun i => h i i.2⟩⟩
  exact (show ‖p.2‖ < r from hp).le

omit [T2Space Y] [CompactSpace Y] in
/-- The field only depends on the polynomials at the points of the tube. -/
private theorem isNearTubeField_congr {T : LinearTube e} {κ ν ρ δ K : ℝ} {R : Set (ℝ × ℝ × ℂ)}
    {P P' : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsNearTubeField he u T κ ν ρ δ K R P g A φ)
    (hd : ∀ b, (P' b).natDegree = (P b).natDegree)
    (hP : ∀ s p, (s, p) ∈ R → P' ⟨s, p.1⟩ = P ⟨s, p.1⟩) :
    IsNearTubeField he u T κ ν ρ δ K R P' g A φ := by
  obtain ⟨j, θ, hj, h1, h2, h3, h4⟩ := h
  refine ⟨j, θ, hj, fun b => (h1 b).trans (by rw [hd]), h2, h3, fun s p hp => ?_⟩
  simpa only [tubeSpinor, endSection, flatPoint, hP s p hp] using h4 s p hp

omit [T2Space Y] [CompactSpace Y] in
/-- Fields on a smaller part of the product. -/
private theorem isPatchField_mono {w : ℝ → Y → Fin 3 → ℝ} {C ρ S : ℝ} {D D' : Set (ℝ × Y)}
    {A φ : ℝ → Y → ℍ[ℝ]} (h : IsPatchField he u w C ρ S D A φ) (hD : D' ⊆ D) :
    IsPatchField he u w C ρ S D' A φ :=
  ⟨fun p hp => h.contMDiffAt p (hD hp), fun p hp => h.norm_le p (hD hp),
    fun p hp => h.norm_pathError_le p (hD hp), fun ς hς p hp => h.eq_end ς hς p (hD hp)⟩

/-- **Approximate solutions that do not move**, from a normal section and solutions in the tubes. -/
private theorem exists_isSurfaceStart_of_tubes [MeasurableSpace Y] [BorelSpace Y] [Finite J]
    [Finite ι] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {κ : ℝ} (hκ : 0 < κ) {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {μ : Y → ℝ}
    (hμ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ μ) {m : ℝ} (hm : 0 < m) (hμm : ∀ y, m ≤ μ y)
    (hμT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → μ (T i p) = 1)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hNT : ∀ i, Disjoint N.domain ((T i).image (T i).radius)) {f : ℂ → ℝ} (hf : IsProfile κ f)
    {ε ε' r M d : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hr : ∀ i, r ≤ (T i).radius / 3) {V : Set Y}
    (hV : closure V ⊆ interior N.carrier) {σ P B : Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hσt : IsTransverseSection he u (fun _ => v) fun _ => σ)
    {r₁ : ℝ} (hr₁r : r₁ < r) (hσ : IsNormalSection he u (fun _ => v)
      (univ ×ˢ {y | y ∉ V ∧ ∀ i, 1 < k i → y ∉ (T i).image r₁}) (fun _ => σ) (fun _ => P)
        fun _ => B) (hR : IsRetraction e (fun _ => σ) d foot R)
    (hμσ : ∀ y ∉ V, (∀ i, 1 < k i → y ∉ (T i).image r₁) → |μ y - 1| ≤ M * ‖σ y‖ ^ 2)
    (hN : N.IsJoined (interior N.carrier) (fun _ => v) (fun _ => μ) (fun _ => σ) (fun _ => P)
      fun _ => B)
    (hZ : ∃ C ρ₀ : ℝ, ∀ j ρ, ρ₀ ≤ ρ → ∃ A φ : Y → ℍ[ℝ], N.IsZeroField j (fun _ => v) (fun _ => μ) κ
      ρ (ε / 2) C f (fun _ => σ) (fun _ => P) (fun _ => B) A φ) {ν : ι → ℝ}
    (hT : ∀ i, 1 < k i → ∃ K C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ A φ : Y → ℍ[ℝ],
      IsNearTubeField he u (T i) κ (ν i) ρ 0 K {q | ‖q.2.2‖ < (T i).radius} (fun _ => X ^ k i)
        (fun _ => potential κ (X ^ k i)) (fun _ => A) (fun _ => φ) ∧
      (∀ S, IsPatchField he u (fun _ y => (2 * κ * ρ ^ 2) • v y - 0) C ρ S
        (univ ×ˢ (T i).image (T i).radius) (fun _ => A) fun _ => φ) ∧
      ∀ t (p : ℝ × ℂ), r₁ < ‖p.2‖ → ‖p.2‖ < 7 / 10 * (T i).radius →
        ‖A (T i p) - vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) t (T i p)‖ ≤ C / ρ ∧
          ‖φ (T i p) - vortexSpinor κ f ρ (fun _ => σ) (fun _ => B) t (T i p)‖ ≤ C / ρ)
    {S₀ : ℝ} {a a' : (i : ι) → Fin (k i) → ℂ → ℂ}
    (ha : ∀ i, 1 < k i → ∀ j (b : ℂ), S₀ < b.re → a i j b = 0 ∧ a' i j b = 0) :
    ∃ K : ℝ, ∀ C : ℝ, ∃ C' ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ w : Y → Fin 3 → ℝ,
      N.IsPerturbation (fun _ => v) (fun _ => μ) κ ρ (C / ρ) 0 (fun _ => w) → ∃ A φ : Y → ℍ[ℝ],
        (∀ S l, S₀ ≤ S → IsSurfaceStart N (fun _ => v) (fun _ => μ) T k k k ν κ ρ S l r (C' / ρ) ε
          ε' K f (fun _ => σ) (fun _ => P) (fun _ => B) a a' (fun _ => A) fun _ => φ) ∧
        let E := pathError he u (fun _ => w) (fun _ => A) fun _ => φ
        (∀ y, ‖A y‖ ≤ C' * ρ ∧ ‖φ y‖ ≤ C' * ρ ∧ ‖E 0 y‖ ≤ C') ∧ windowMean e E 0 ≤ C' / ρ := by
  have hR₀ (i : ι) := (T i).radius_pos
  choose K C₁ ρ₁ hT using hT
  obtain ⟨K₀, hK₀⟩ := Finite.exists_le fun i : {i // 1 < k i} => K i i.2
  obtain ⟨C₁', hC₁'⟩ := Finite.exists_le fun i : {i // 1 < k i} => C₁ i i.2
  obtain ⟨ρ₁', hρ₁'⟩ := Finite.exists_le fun i : {i // 1 < k i} => ρ₁ i i.2
  refine ⟨K₀, fun C => ?_⟩
  obtain ⟨C₀, c₁, ρ₀, hc₁, hbase⟩ := exists_baseField hn hn1 hκ hv hv1 hμ hm hμm hf hσ
    (fun y hy => hμσ y hy.1 hy.2) (b₀ := 0) contMDiff_const
  obtain ⟨C₂, ρ₂, hpieces⟩ := N.exists_pieceFields hn hn1 hκ (.const he hv) (fun _ => hv1)
    (.const he hμ) hm (fun _ => hμm) hf hσ hN hZ
  -- the cut-off functions
  obtain ⟨χ, hχ, h01, hχ0, hχ1⟩ := exists_staticCutoff (N := N) (T := T) (k := k)
  obtain ⟨ξ, hξ, hξ0, hξ1⟩ := exists_staticRegion_cutoff (N := N) (T := T) (k := k) hV (r := r₁)
    fun i => by linarith [hr i, hR₀ i]
  obtain ⟨D, hD⟩ : ∃ D, D = Sum.elim N.piece
    fun i : {i // 1 < k i} => (T i).image (2 / 3 * (T i).radius) := ⟨_, rfl⟩
  rw [← hD] at hχ0
  set D₀ : Set (ℝ × Y) := univ ×ˢ {y | y ∉ interior N.carrier ∧
    ∀ i, 1 < k i → y ∉ (T i).image ((T i).radius / 2)}
  set Ω₁ : Set (ℝ × Y) := univ ×ˢ {y | y ∉ interior N.carrier ∧ ∀ i, 1 < k i → y ∉ (T i).image r}
  have hD₀Ω₁ : D₀ ⊆ Ω₁ := prod_mono_right fun y hy => ⟨hy.1, fun i hi h =>
    hy.2 i hi ((T i).image_subset (by linarith [hr i, hR₀ i]) h)⟩
  set C₃ := |C| + |C₀| + |C₁'| + |C₂| with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  obtain ⟨C', ρ₃, hjoint⟩ := exists_joinedField hn hn1 (hasBoundedDerivs_const he hv)
    (fun _ => hv1) hσ hR (fun p => hσt.mem_regularSet hn1 fun _ => hv1) hD₀Ω₁
    (χ := fun j _ => χ j) (D := fun j => univ ×ˢ D j) (fun j => hasBoundedDerivs_const he (hχ j))
    (fun j _ => h01 j)
    (fun j p hp => continuousAt_snd.eventually (hχ0 j p.2 fun h => hp ⟨trivial, h⟩))
    (fun p hp => by
      obtain ⟨j, hj⟩ := hχ1 p.2 (by
        by_contra! h
        exact hp ⟨trivial, fun h1 => h.1 (interior_subset h1), h.2⟩)
      exact ⟨j, continuousAt_snd.eventually hj⟩) (S := 0) (fun _ _ _ _ _ _ _ _ => rfl)
    (ξ := fun _ => ξ) (hasBoundedDerivs_const he hξ) (fun p hp => ⟨trivial, hξ0 p.2 hp⟩)
    (fun p hp => hξ1 p.2 hp.2.1 hp.2.2) hc₁ C₃
  obtain ⟨ρ₄, hslice⟩ := N.exists_isNearSlices_of_norm_sub_le hκ (half_lt_self hε) C'
  refine ⟨|C'| + C₃, max 1 (max ρ₀ (max ρ₁' (max ρ₂ (max ρ₃ ρ₄)))), fun ρ hρ w hw => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₀, hρ₁, hρ₂, hρ₃, hρ₄⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hC₀ : |C| + C₀ ≤ C₃ := by
    linarith [le_abs_self C₀, abs_nonneg C₁', abs_nonneg C₂]
  have hC₁ : C₁' + |C| ≤ C₃ := by
    linarith [le_abs_self C₁', abs_nonneg C₀, abs_nonneg C₂]
  have hC₂ : C₂ + |C| ≤ C₃ := by
    linarith [le_abs_self C₂, abs_nonneg C₀, abs_nonneg C₁']
  obtain ⟨A₀, φ₀, hA₀, hφ₀, hb⟩ := hbase ρ hρ₀
  choose A₁ φ₁ htube hp₁ hs₁ using fun i : {i // 1 < k i} => hT i i.2 ρ ((hρ₁' i).trans hρ₁)
  obtain ⟨A₂, φ₂, hp₂, hs₂, hij₂, hvac, hnear⟩ := hpieces ρ hρ₂
  have hdiv {x : ℝ} (hx : x ≤ C₃) : x / ρ ≤ C₃ / ρ ∧ x * ρ ≤ C₃ * ρ := by
    constructor <;> gcongr
  have hmem {i : ι} {y : Y} (hy : y ∈ (T i).image (2 / 3 * (T i).radius)) :
      y ∉ N.domain ∧ ∀ᶠ z in 𝓝 y, μ z = 1 := by
    have h1 : y ∈ (T i).image (T i).radius := (T i).image_subset (by linarith [hR₀ i]) hy
    refine ⟨fun h => disjoint_left.1 (hNT i) h h1, ?_⟩
    filter_upwards [((T i).isOpen_image he le_rfl).mem_nhds h1]
    rintro _ ⟨p, hp, rfl⟩
    exact hμT i p hp
  have G1 (t : ℝ) (y : Y) : (‖A₀ y‖ ≤ C₃ * ρ ∧ ‖φ₀ y‖ ≤ C₃ * ρ) ∧
      (‖A₀ y - (vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) t y +
        strengthForm e (fun _ => v) (fun _ => μ) t y)‖ ≤ C₃ / ρ ∧
        ‖φ₀ y - √(μ y) • vortexSpinor κ f ρ (fun _ => σ) (fun _ => B) t y‖ ≤ C₃ / ρ) ∧
      ((t, y) ∈ D₀ → ‖pathError he u (fun _ => w) (fun _ => A₀) (fun _ => φ₀) t y‖ ≤
        C₃ * (Real.exp (-(c₁ * ρ * ‖σ y‖)) + ρ⁻¹)) := by
    have h2 := hdiv (by linarith [abs_nonneg C] : C₀ ≤ C₃)
    refine ⟨(hb t y).1.imp h2.2.trans' h2.2.trans', (hb t y).2.1.imp h2.1.trans' h2.1.trans',
      fun h => ?_⟩
    have h3 := (hb t y).2.2 ⟨fun h' => h.2.1 (hV (subset_closure h')), fun i hi h' =>
      h.2.2 i hi ((T i).image_subset (by linarith [hr i, hR₀ i]) h')⟩
    refine ((norm_pathError_le_add _ (fun _ => w) _ _ t y).trans
      (add_le_add h3 (hw.norm_sub_le t y h.2.1))).trans ?_
    have h4 := Real.exp_pos (-(c₁ * ρ * ‖σ y‖))
    calc _ ≤ C₀ * (Real.exp (-(c₁ * ρ * ‖σ y‖)) + ρ⁻¹) +
          |C| * (Real.exp (-(c₁ * ρ * ‖σ y‖)) + ρ⁻¹) := by
            rw [div_eq_mul_inv]
            gcongr
            exacts [le_abs_self C, le_add_of_nonneg_left h4.le]
      _ = (|C| + C₀) * (Real.exp (-(c₁ * ρ * ‖σ y‖)) + ρ⁻¹) := by ring
      _ ≤ _ := by gcongr
  have G2 (j) : IsPatchField he u (fun _ => w) C₃ ρ 0 (univ ×ˢ D j) (fun _ => Sum.elim A₂ A₁ j)
      fun _ => Sum.elim φ₂ φ₁ j := by
    rw [hD]
    rcases j with i | i
    · refine (hp₂ i _).of_le hρ0 (abs_nonneg C) (fun p hp => ?_) hC₂
      refine (hw.norm_sub_field_le p.1 p.2 (N.piece_subset_domain i hp.2)).trans ?_
      gcongr
      exact le_abs_self C
    · refine (isPatchField_mono (hp₁ i 0) (prod_mono_right ((T i).image_subset
        (by linarith [hR₀ i])))).of_le hρ0 (abs_nonneg C) (fun p hp => ?_)
          ((add_le_add (hC₁' i) le_rfl).trans hC₁)
      have h1 := hw.norm_sub_le p.1 p.2
        fun h => (hmem hp.2).1 (N.carrier_subset_domain (interior_subset h))
      rw [(hmem hp.2).2.self_of_nhds, mul_one] at h1
      refine h1.trans ?_
      gcongr
      exact le_abs_self C
  have G3 (j) (p : ℝ × Y) (hp : p ∈ univ ×ˢ D j ∩ Ω₁) :
      ‖Sum.elim A₂ A₁ j p.2 - (vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) p.1 p.2 +
        strengthForm e (fun _ => v) (fun _ => μ) p.1 p.2)‖ ≤ C₃ / ρ ∧ ‖Sum.elim φ₂ φ₁ j p.2 -
          √(μ p.2) • vortexSpinor κ f ρ (fun _ => σ) (fun _ => B) p.1 p.2‖ ≤ C₃ / ρ := by
    rw [hD] at hp
    obtain ⟨⟨-, hp⟩, -, hpN, hpT⟩ := hp
    rcases j with i | i
    · have h2 := (hdiv (by linarith [abs_nonneg C] : C₂ ≤ C₃)).1
      exact (hs₂ i p.2 hp hpN p.1).imp h2.trans' h2.trans'
    · have h2 := (hdiv (by linarith [abs_nonneg C, hC₁' i] : C₁ i i.2 ≤ C₃)).1
      have h3 := (hmem hp).2
      rw [strengthForm_eq_zero (continuousAt_snd.eventually h3), add_zero, h3.self_of_nhds,
        Real.sqrt_one, one_smul]
      obtain ⟨q, hq, hpq⟩ := hp
      rw [← hpq]
      refine (hs₁ i p.1 q (hr₁r.trans_le (le_of_not_gt fun h => hpT i i.2 ⟨q, h, hpq⟩)) ?_).imp
        h2.trans' h2.trans'
      exact (show ‖q.2‖ < _ from hq).trans (by linarith [hR₀ i])
  have G4 (i j) (p : ℝ × Y) (hp : p ∈ univ ×ˢ D i ∩ univ ×ˢ D j) :
      ‖Sum.elim A₂ A₁ i p.2 - Sum.elim A₂ A₁ j p.2‖ ≤ C₃ / ρ ∧
        ‖Sum.elim φ₂ φ₁ i p.2 - Sum.elim φ₂ φ₁ j p.2‖ ≤ C₃ / ρ := by
    rw [hD] at hp
    obtain ⟨⟨-, hpi⟩, -, hpj⟩ := hp
    rcases i with i | i <;> rcases j with j | j
    · have h2 := (hdiv (by linarith [abs_nonneg C] : C₂ ≤ C₃)).1
      exact (hij₂ i j p.2 ⟨hpi, hpj⟩).imp h2.trans' h2.trans'
    · exact ((hmem hpj).1 (N.piece_subset_domain i hpi)).elim
    · exact ((hmem hpi).1 (N.piece_subset_domain j hpj)).elim
    · obtain rfl : i = j := by
        by_contra h
        exact disjoint_left.1 (hd fun h' => h (Subtype.ext h')) ((T i).image_subset
          (by linarith [hR₀ i]) hpi) ((T j).image_subset (by linarith [hR₀ j]) hpj)
      simp only [sub_self, norm_zero, and_self]
      positivity
  obtain ⟨A, φ, hA, hφ, ht, hs, hD', hsize, hwin⟩ := hjoint (T := 0) (w := fun _ => w)
    (A := fun j _ => Sum.elim A₂ A₁ j) (φ := fun j _ => Sum.elim φ₂ φ₁ j) (A₀ := fun _ => A₀)
    (φ₀ := fun _ => φ₀)
    (a := fun t y => vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) t y +
      strengthForm e (fun _ => v) (fun _ => μ) t y)
    (f := fun t y => √(μ y) • vortexSpinor κ f ρ (fun _ => σ) (fun _ => B) t y) hρ₃ le_rfl
    hw.continuous (hA₀.comp contMDiff_snd) (hφ₀.comp contMDiff_snd) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
    G1 G2 G3 G4
  obtain ⟨A', hA', φ', hφ'⟩ : ∃ A' : Y → ℍ[ℝ], A = (fun _ => A') ∧ ∃ φ' : Y → ℍ[ℝ],
      φ = fun _ => φ' := by
    have h1 (t : ℝ) (y : Y) : A t y = A 0 y ∧ φ t y = φ 0 y := by
      rcases le_total 0 t with h | h
      · simpa using ht 1 (.inl rfl) t h y
      · simpa using ht (-1) (.inr rfl) (-t) (by linarith) y
    exact ⟨A 0, funext₂ fun t y => (h1 t y).1, φ 0, funext₂ fun t y => (h1 t y).2⟩
  subst hA' hφ'
  rw [hD] at hD'
  have hdiv' {x : ℝ} (hx : x ≤ |C'| + C₃) : x / ρ ≤ (|C'| + C₃) / ρ ∧ x * ρ ≤ (|C'| + C₃) * ρ := by
    constructor <;> gcongr
  have hC' : C' ≤ |C'| + C₃ := by linarith [le_abs_self C']
  have htube' {i : ι} (hi : 1 < k i) {Q : Set (ℝ × ℝ × ℂ)}
      (hQ : ∀ q ∈ Q, ‖q.2.2‖ < 2 / 3 * (T i).radius) :
      IsNearTubeField he u (T i) κ (ν i) ρ ((|C'| + C₃) / ρ) K₀ Q (fun _ => X ^ k i)
        (fun _ => potential κ (X ^ k i)) (fun _ => A') fun _ => φ' :=
    (htube ⟨i, hi⟩).congr ((zero_add _).trans_le (hdiv' hC').1) (hK₀ ⟨i, hi⟩) fun s p hp =>
      ⟨(hQ _ hp).trans (by linarith [hR₀ i]),
        hD' (.inr ⟨i, hi⟩) (s, T i p) ⟨trivial, p, hQ _ hp, rfl⟩⟩
  refine ⟨A', φ', fun S l hS => ⟨⟨hA, hφ, fun i hi => ?_, fun i hi => ?_, fun i hi =>
    htube' hi fun q hq => hq.2.trans_le (by linarith [hr i])⟩,
    fun p hp hp' => (hs p ⟨trivial, hp', fun i hi => (hp i).1 hi⟩).imp (hdiv' hC').1.trans'
      (hdiv' hC').1.trans', fun t y hy => ?_, fun j => ?_⟩,
    fun y => ⟨(hsize 0 y).1.trans (hdiv' hC').2, (hsize 0 y).2.1.trans (hdiv' hC').2,
      (hsize 0 y).2.2.trans hC'⟩, (hwin 0).trans (hdiv' hC').1⟩
  · have h0 (j) (b : ℂ) (hb : S < b.re) : a i j b = 0 := (ha i hi j b (hS.trans_lt hb)).1
    obtain ⟨h1, h2⟩ := isNearPotential_of_eq_zero hκ hρ0 hε'.le h0
    refine ⟨_, h1, h2, isNearTubeField_congr (htube' hi fun q hq => hq.2) (fun b => ?_)
      fun s p hp => sheetPolynomial_eq_pow (fun j => h0 j _ (lt_neg_of_lt_neg hp.1)) ρ⟩
    rw [natDegree_sheetPolynomial, natDegree_X_pow]
  · have h0 (j) (b : ℂ) (hb : S < b.re) : a' i j b = 0 := (ha i hi j b (hS.trans_lt hb)).2
    obtain ⟨h1, h2⟩ := isNearPotential_of_eq_zero hκ hρ0 hε'.le h0
    refine ⟨_, h1, h2, isNearTubeField_congr (htube' hi fun q hq => hq.2) (fun b => ?_)
      fun s p hp => sheetPolynomial_eq_pow (fun j => h0 j _ hp.1) ρ⟩
    rw [natDegree_sheetPolynomial, natDegree_X_pow]
  · obtain ⟨h2, h3⟩ := hD' (.inl none) (t, y) ⟨trivial, hy⟩
    obtain ⟨h4, h5⟩ := hvac y hy
    rw [harmonicForm_const, ← h4]
    refine ⟨h2.trans (hdiv' hC').1, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h3 h5).trans ?_)⟩
    rw [← add_div]
    exact (hdiv' (by linarith [le_abs_self C', abs_nonneg C])).1
  · obtain ⟨g, hg⟩ := hnear j
    exact ⟨g, hslice ρ hρ₄ j (fun t y hy => hD' (.inl (some j)) (t, y) ⟨trivial, hy⟩) hg⟩

section Surface

variable {v : Y → Fin 3 → ℝ} {μ : Y → ℝ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a a' : (i : ι) → Fin (k i) → ℂ → ℂ} {s : Y → ℍ[ℝ]}

/-- In the tubes a section that does not move is a power of the coordinate, up to a factor without
zeros. -/
private theorem StillSet.HasSurface.exists_log_const
    (h : N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' fun _ => s)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (i : ι) : ∃ (n : ℤ) (f : Y → ℂ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧ ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 3 / 4 * (T i).radius → s (T i p) =
        orbitSpinor (exp (f (T i p)) *
          (exp (2 * Real.pi * I * n * p.1 / (T i).period) * p.2 ^ k i)) := by
  obtain ⟨d, hd⟩ := h.isSheetedEnd_right.exists_tendsto
  have h0 (p : ℝ × ℂ) (hp : (T i).radius / 2 ≤ ‖p.2‖) (hp' : ‖p.2‖ < (T i).radius) :
      s (T i p) ≠ 0 := by
    obtain ⟨c, S, hc, h1⟩ := h.exists_le_norm i ‖p.2‖ hp'
    exact norm_pos_iff.1 (hc.trans_le (h1 (|S| + 1) p
      ((le_abs_self S).trans_lt ((lt_add_one _).trans_le (le_abs_self _))) hp le_rfl))
  obtain ⟨n, f, S₀, _, -, hf, h1⟩ := exists_log_end he (T i) (m := k i) (c := fun _ _ => 0)
    (d := d i) (fun _ => ⟨1, one_pos, ⟨0, contDiffOn_const⟩, fun n =>
      (Asymptotics.isBigO_zero _ _).congr_left fun _ => by rw [iteratedFDeriv_fun_zero]; rfl⟩)
    (hasBoundedDerivs_const he hs) (x := s)
    ⟨1, one_pos, fun l => ⟨0, fun t _ y => by simp [pathDerivs_zero]⟩⟩ (fun _ p hp => by
      rw [← (h.isAdapted i 0).field_eq p hp, ← (h.isAdapted i 0).direction_eq p hp]
      exact h.imQ_mul 0 _) h0 (S := 0) fun t p _ hp => by
        refine (tendsto_nhds_unique tendsto_const_nhds (hd i p hp)).trans ?_
        simp [endPolynomial]
  refine ⟨n, f S₀, hf.contMDiff.comp (f := fun y => (S₀, y)) (contMDiff_const.prodMk contMDiff_id),
    fun p hp => ?_⟩
  simpa using (h1 S₀ p le_rfl hp).1

/-- In the tubes a section that does not move has no zeros off the cores. -/
theorem StillSet.HasSurface.exists_le_norm_const [Finite ι]
    (h : N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' fun _ => s)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) {r : ℝ} (hr : 0 < r) : ∃ c > 0, ∀ i (p : ℝ × ℂ),
      r ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 4 * (T i).radius → c ≤ ‖s (T i p)‖ := by
  have h1 (i : ι) : ∃ c > 0, ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 4 * (T i).radius →
      c ≤ ‖s (T i p)‖ := by
    obtain ⟨n, f, hf, h1⟩ := h.exists_log_const hs i
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨Real.exp (-C) * r ^ k i, by positivity, fun p hp hp' => ?_⟩
    rw [h1 p hp', norm_orbitSpinor, norm_mul, norm_mul, norm_phase, one_mul, norm_pow, norm_exp]
    gcongr
    linarith [abs_le.1 ((abs_re_le_norm _).trans (hC (T i p) trivial))]
  choose c hc h1 using h1
  obtain ⟨c₀, h2⟩ := Finite.exists_ge fun i => (⟨c i, hc i⟩ : {x : ℝ // 0 < x})
  exact ⟨c₀, c₀.2, fun i p hp hp' =>
    (show (c₀ : ℝ) ≤ c i from h2 i).trans (h1 i p hp hp')⟩

end Surface

/-- **Approximate solutions that do not move**, for a given normal section that does not move. -/
theorem StillSet.exists_isSurfaceStart_const_of_isJoined [MeasurableSpace Y] [BorelSpace Y]
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {v : Y → Fin 3 → ℝ} {μ : Y → ℝ} {T : ι → LinearTube e} {k : ι → ℕ}
      {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a a' : (i : ι) → Fin (k i) → ℂ → ℂ} {s : Y → ℍ[ℝ]},
      N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' (fun _ => s) → N.IsSlow δ →
      ∃ S₀ : ℝ, ∀ {σ P B : Y → ℍ[ℝ]} {r c d ε' : ℝ} {V' : Set Y} {foot : ℝ × Y → ℝ × Y}
        {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, 0 < ε' → 0 < r → (∀ i, r ≤ (T i).radius / 3) → V ⊆ V' →
      closure V' ⊆ interior N.carrier →
      let Ω : Set (ℝ × Y) := univ ×ˢ {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image (r / 4)}
      IsTransverseSection he u (fun _ => v) (fun _ => σ) →
      IsNormalSection he u (fun _ => v) Ω (fun _ => σ) (fun _ => P) (fun _ => B) →
      IsRetraction e (fun _ => σ) d foot R → IsPositiveMultiple Ω c (fun _ => s) (fun _ => σ) →
      (∀ i (p : ℝ × ℂ), r / 4 ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 4 * (T i).radius → c ≤ ‖s (T i p)‖) →
      N.IsJoined (interior N.carrier) (fun _ => v) (fun _ => μ) (fun _ => σ) (fun _ => P)
        (fun _ => B) →
      ∃ K : ℝ, ∀ C : ℝ, ∃ C' ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ w : Y → Fin 3 → ℝ,
        N.IsPerturbation (fun _ => v) (fun _ => μ) (1 / 2) ρ (C / ρ) 0 (fun _ => w) →
          ∃ A φ : Y → ℍ[ℝ], (∀ S l, S₀ ≤ S → IsSurfaceStart N (fun _ => v) (fun _ => μ) T k k k ν
              (1 / 2) ρ S l r (C' / ρ) ε ε' K f (fun _ => σ) (fun _ => P) (fun _ => B) a a'
                (fun _ => A) fun _ => φ) ∧
            let E := pathError he u (fun _ => w) (fun _ => A) fun _ => φ
            (∀ y, ‖A y‖ ≤ C' * ρ ∧ ‖φ y‖ ≤ C' * ρ ∧ ‖E 0 y‖ ≤ C') ∧ windowMean e E 0 ≤ C' / ρ := by
  obtain ⟨δ, hδ, hzero⟩ := exists_isZeroField (Y := Y) hf (half_pos hε)
  refine ⟨δ, hδ, fun {e he u} hu0 hu {J ι} _ _ {N v μ T k ν V Z a a' s} h hN => ?_⟩
  have hVT (i : ι) : Disjoint V ((T i).image (T i).radius) :=
    (h.disjoint_domain i).mono_left subset_union_left
  obtain ⟨S₀, ha⟩ := h.toIsSurfaceSection.exists_isSheets hVT
  refine ⟨S₀, fun {σ P B r c d ε' V' foot R} hε' hr hrT hVV' hV' => ?_⟩
  intro Ω hσt hσ hR hm hc hj
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hR₀ (i : ι) := (T i).radius_pos
  have h0 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Y → F}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.2) :
      ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f :=
    hf.comp (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  have hv := h0 h.isSteady_field.contMDiff
  have hμ := h0 h.isSteady_length.contMDiff
  have hs := h0 h.isSteady.contMDiff
  have hσ' := h0 hσ.contMDiff
  obtain ⟨m₀, hm₀, hμm⟩ := h.exists_pos
  obtain ⟨M, hM⟩ := h.exists_abs_sub_le
  obtain ⟨C₀, hC₀, hσC⟩ := hm.exists_norm_le
  have hμσ (y : Y) (hy : y ∉ V') (hy' : ∀ i, 1 < k i → y ∉ (T i).image (r / 4)) :
      |μ y - 1| ≤ |M| * C₀ ^ 2 * ‖σ y‖ ^ 2 := by
    refine ((hM 0 y fun h => hy (hVV' h)).trans (mul_le_mul_of_nonneg_right (le_abs_self M)
      (sq_nonneg _))).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact (hσC (0, y) ⟨trivial, hy, hy'⟩).1
  have hNT (i : ι) : Disjoint N.domain ((T i).image (T i).radius) :=
    (h.disjoint_domain i).mono_left subset_union_right
  -- in the tubes the section is a positive multiple of a power
  obtain ⟨c₁, hc₁, hsc⟩ := h.exists_le_norm_const hs (r := r / 4) (by positivity)
  obtain ⟨_, c₂, hc₂, hm⟩ := hm
  have hσs (i : ι) (p : ℝ × ℂ) (hp : r / 4 ≤ ‖p.2‖) (hp' : ‖p.2‖ ≤ 3 / 4 * (T i).radius) :
      ∃ b, c₂ ≤ b ∧ σ (T i p) = b • s (T i p) := by
    have h1 : T i p ∈ (T i).image (T i).radius := ⟨p, hp'.trans_lt (by linarith [hR₀ i]), rfl⟩
    obtain ⟨b, hb, -, -, -, hb'⟩ := hm (0, T i p) ⟨trivial, fun h => disjoint_left.1 (hNT i)
      (N.carrier_subset_domain (interior_subset (hV' (subset_closure h)))) h1, fun j _ hj => by
        obtain rfl : j = i := by
          by_contra hij
          exact disjoint_left.1 (h.disjoint_tube hij)
            ((T j).image_subset (by linarith [hrT j, hR₀ j]) hj) h1
        exact (((T j).apply_mem_image (hp'.trans_lt (by linarith [hR₀ j]))
          (by linarith [hrT j, hR₀ j])).1 hj).not_ge hp⟩
    exact ⟨b, hb, hb' (hc i p hp hp')⟩
  have hcore {m : ℕ} {a : Fin m → ℂ → ℂ} (h : HasCoreSheets m S₀ a) (j : Fin m) (b : ℂ)
      (hb : S₀ < b.re) : a j b = 0 := by
    obtain ⟨J, hJ, h, -⟩ := h
    have h1 := (Finset.card_eq_iff_eq_univ J).1 (hJ.trans (Fintype.card_fin m).symm)
    exact h j (h1 ▸ Finset.mem_univ j) b hb
  have hΩ : ∀ᶠ y in 𝓝ˢ (N.domain \ interior N.carrier), ∀ t, (t, y) ∈ Ω := by
    have h1 : IsClosed (closure V' ∪ ⋃ i, T i '' {p | ‖p.2‖ ≤ r / 4}) := isClosed_closure.union
      (isClosed_iUnion_of_finite fun i => (T i).isClosed_image_le (by linarith [hrT i, hR₀ i]))
    filter_upwards [h1.isOpen_compl.mem_nhdsSet.2 (fun y hy h2 => by
      rcases h2 with h2 | h2
      · exact hy.2 (hV' h2)
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h2
        exact disjoint_left.1 (hNT i) hy.1 ⟨p, (show ‖p.2‖ ≤ r / 4 from hp).trans_lt
          (by linarith [hrT i, hR₀ i]), rfl⟩)] with y hy t
    exact ⟨trivial, fun h => hy (.inl (subset_closure h)), fun i _ ⟨p, hp, h⟩ =>
      hy (.inr (mem_iUnion.2 ⟨i, p, (show ‖p.2‖ < r / 4 from hp).le, h⟩))⟩
  exact exists_isSurfaceStart_of_tubes hn hn1 one_half_pos hv (h.dotProduct_self 0) hμ
    hm₀ (hμm 0) (fun i p hp => h.length_eq_one i 0 p hp) h.disjoint_tube hNT hf hε hε' hrT hV' hσt
    (half_lt_self hr) (hσ.mono (prod_mono_right fun y hy => ⟨hy.1, fun i hi h1 =>
      hy.2 i hi ((T i).image_subset (by linarith) h1)⟩)) hR
    (fun y hy hy' => hμσ y hy fun i hi h1 => hy' i hi ((T i).image_subset (by linarith) h1)) hj
    (hzero hu0 hu hN h.isSteady_field h.dotProduct_self h.isSteady_length hm₀ hμm hσ
      (fun p hp => hμσ p.2 hp.2.1 hp.2.2) hΩ hj) (fun i hi => by
        obtain ⟨n, g, hg, hsg⟩ := h.exists_log_const hs i
        obtain ⟨σ₀, θ, q, hθ, hσ₀⟩ := exists_isTubeSection_const (T := T i) (r := r / 2)
          (d := 7 / 10 * (T i).radius) (h.isAdapted i 0).direction_eq hs hσ' hg (half_pos hr)
          (by linarith [hrT i, hR₀ i]) (by linarith [hR₀ i]) hsg (fun p hp hp' => by
            obtain ⟨b, hb, hb'⟩ := hσs i p (by linarith) hp'
            exact ⟨b, hc₂.trans_le hb, hb'⟩) (ν i)
        refine hθ.exists_static hn hn1 hv (h.dotProduct_self 0) (h.isAdapted i 0) one_half_pos
          (h.rotation_eq i (.inl hi)) hf (mul_pos hc₂ hc₁) (by linarith [hR₀ i]) hσ
            fun p hp hp' => ⟨hσ₀ p hp hp', ?_⟩
        obtain ⟨b, hb, hb'⟩ := hσs i p (by linarith) (by linarith [hR₀ i])
        rw [hb', norm_smul, Real.norm_of_nonneg (hc₂.le.trans hb)]
        exact mul_le_mul hb (hsc i p (by linarith) (by linarith [hR₀ i])) hc₁.le (hc₂.le.trans hb))
    fun i hi j b hb => ⟨hcore ((ha i).2.2 hi).2.2.1 j b hb, hcore ((ha i).2.2 hi).2.2.2 j b hb⟩

/-- **Approximate solutions that do not move** exist along each surface that does not move. -/
theorem StillSet.exists_isSurfaceStart_const [MeasurableSpace Y] [BorelSpace Y] {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {v : Y → Fin 3 → ℝ} {μ : Y → ℝ} {T : ι → LinearTube e} {k : ι → ℕ}
      {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a a' : (i : ι) → Fin (k i) → ℂ → ℂ} {s : Y → ℍ[ℝ]},
      N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' (fun _ => s) → N.IsSlow δ →
      ∃ S₀ : ℝ, ∀ {r c ε' : ℝ}, 0 < ε' → 0 < r → (∀ i, r ≤ (T i).radius / 3) → 0 < c →
      let Ω : Set (ℝ × Y) := univ ×ˢ {y | y ∉ interior N.carrier ∧ ∀ i, 1 < k i → y ∉ (T i).image r}
      ∃ (σ P B : Y → ℍ[ℝ]) (d K : ℝ) (foot : Y → Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        IsTransverseSection he u (fun _ => v) (fun _ => σ) ∧
        IsCurveSetting he u (fun _ => v) Ω (fun _ => σ) (fun _ => P) (fun _ => B) d
          (fun p => (p.1, foot p.2)) R ∧ IsPositiveMultiple Ω c (fun _ => s) (fun _ => σ) ∧
        N.IsJoined (interior N.carrier) (fun _ => v) (fun _ => μ) (fun _ => σ) (fun _ => P)
          (fun _ => B) ∧ ∀ C : ℝ, ∃ C' ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ w : Y → Fin 3 → ℝ,
            N.IsPerturbation (fun _ => v) (fun _ => μ) (1 / 2) ρ (C / ρ) 0 (fun _ => w) →
              ∃ A φ : Y → ℍ[ℝ], (∀ S l, S₀ ≤ S → IsSurfaceStart N (fun _ => v) (fun _ => μ) T k k k
                  ν (1 / 2) ρ S l r (C' / ρ) ε ε' K f (fun _ => σ) (fun _ => P) (fun _ => B) a a'
                    (fun _ => A) fun _ => φ) ∧
                let E := pathError he u (fun _ => w) (fun _ => A) fun _ => φ
                (∀ y, ‖A y‖ ≤ C' * ρ ∧ ‖φ y‖ ≤ C' * ρ ∧ ‖E 0 y‖ ≤ C') ∧
                  windowMean e E 0 ≤ C' / ρ := by
  obtain ⟨δ, hδ, H⟩ := StillSet.exists_isSurfaceStart_const_of_isJoined (Y := Y) hf hε
  refine ⟨min δ 1, by positivity, fun {e he u} hu0 hu {J ι} _ _ {N v μ T k ν V Z a a' s} h hN => ?_⟩
  obtain ⟨S₀, H⟩ := H hu0 hu h (hN.mono (min_le_left _ _))
  refine ⟨S₀, fun {r c ε'} hε' hr hrT hc => ?_⟩
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s := h.isSteady.contMDiff.comp
    (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨c₁, hc₁, hsc⟩ := h.exists_le_norm_const hs (r := r / 4) (by positivity)
  obtain ⟨V', hVV', hV', σ, P, B, d, foot, R, h1, h2, h3, h4⟩ := h.exists_isJoined_const hu hu0
    (hN.mono (min_le_right _ _)) (r := r / 4) (ε := min c c₁) (by positivity) (by positivity)
  obtain ⟨K, hK⟩ := H hε' hr hrT hVV' hV' h1
    h2.isNormalSection h2.isRetraction h3
    (fun i p hp hp' => (min_le_right _ _).trans (hsc i p hp hp')) h4
  have hΩ : univ ×ˢ {y | y ∉ interior N.carrier ∧ ∀ i, 1 < k i → y ∉ (T i).image r} ⊆
      (univ ×ˢ {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image (r / 4)} : Set (ℝ × Y)) :=
    prod_mono_right fun y hy => ⟨fun h => hy.1 (hV' (subset_closure h)), fun i hi h =>
      hy.2 i hi ((T i).image_subset (by linarith) h)⟩
  exact ⟨σ, P, B, d, K, foot, R, h1, { h2 with isNormalSection := h2.isNormalSection.mono hΩ },
    h3.mono hΩ (min_le_left _ _) fun _ _ => rfl, h4, hK⟩

end SeibergWitten.VortexEnd
