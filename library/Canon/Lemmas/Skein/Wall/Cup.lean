import Canon.Lemmas.Skein.Wall.CupModel
import Canon.Lemmas.Skein.Wall.CupStrand
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Wall.JunctionChain
import Canon.Lemmas.Skein.Wall.ShearGood
import Canon.Lemmas.Skein.Wall.TangencyNormal
import Canon.Lemmas.Skein.Wall.WallDisc

/-!
# A nondegenerate tangency with the wall is a cup move

The two ends of a family of germs of tangles whose cores have one nondegenerate tangency with the
wall have vertical realisations which are equivalent under the moves of the wall presentation
(`Skein.KRel.exists_wallEquiv_of_isWallTangency_of`).

The proof is a chain of families with cores in good position at all times, and one cup move.
All ambient maps are shears along the first coordinate of the wall chart of the tangency.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {n m : ℕ}

/-! ## Germs with equivalent realisations -/

variable (I o W) in
/-- The germs of tangles `(c, a)` and `(c', a')` have vertical realisations, with the states
`σ`, which are equivalent under the moves of the wall presentation. -/
def WallRelated (σ : Fin m → Bool → ℤˣ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T ∧
    IsVerticalRealisation I W c' a' σ T' ∧ WallEquiv o W T T'

section Related

variable {σ : Fin m → Bool → ℤˣ} {c c' c'' : Fin n → ℝ × ℝ → S × ℝ}
  {a a' a'' : Fin m → ℝ × ℝ → S × ℝ}

omit [FiniteDimensional ℝ E] in
/-- Having equivalent realisations is symmetric. -/
theorem WallRelated.symm (h : WallRelated I o W σ c a c' a') : WallRelated I o W σ c' a' c a := by
  obtain ⟨T, T', hT, hT', h⟩ := h
  exact ⟨T', T, hT', hT, h.symm⟩

omit [FiniteDimensional ℝ E] in
/-- Having equivalent realisations is transitive, when two vertical realisations of one germ
are equivalent. -/
theorem WallRelated.trans
    (hfrmu : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
      {σ : Fin m → Bool → ℤˣ} {T T' : StatedSurfaceTangle I S},
      IsVerticalRealisation I W c a σ T → IsVerticalRealisation I W c a σ T' → WallEquiv o W T T')
    (h : WallRelated I o W σ c a c' a') (h' : WallRelated I o W σ c' a' c'' a'') :
    WallRelated I o W σ c a c'' a'' := by
  obtain ⟨T, T', hT, hT', h⟩ := h
  obtain ⟨T₁, T₂, hT₁, hT₂, h'⟩ := h'
  exact ⟨T, T₂, hT, hT₂, (h.trans (hfrmu hT' hT₁)).trans h'⟩

end Related

section Families

variable
  (hgood : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
    IsTangleGermFamily I (I.boundary S) C A →
    (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
    ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
      IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')

include hgood

/-- Two members of a family of germs of tangles between which the cores are in good position
have equivalent realisations. -/
theorem wallRelated_of_isCoreGood_between {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hG : IsTangleGermFamily I (I.boundary S) C A) {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hcore : ∀ u ∈ uIcc p q, IsCoreGood o W (C u) (A u)) (σ : Fin m → Bool → ℤˣ) :
    WallRelated I o W σ (C p) (A p) (C q) (A q) := by
  have hτ : ContDiff ℝ ∞ fun t : ℝ => p + t * (q - p) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, p + t * (q - p) ∈ uIcc p q := by
    intro t ht
    have h := (convex_uIcc p q).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ht
    simpa [smul_eq_mul] using h
  have hsub : uIcc p q ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hp hq
  have hmaps : MapsTo (fun t : ℝ => p + t * (q - p)) (Icc 0 1) (Icc 0 1) :=
    fun t ht => hsub (hmem t ht)
  have h := hgood (hG.comp hτ hmaps) (fun u hu => hcore _ (hmem u hu)) σ
  simpa [WallRelated] using h

/-- A smooth family of diffeomorphisms of the thickened surface, which fix the points over the
boundary and keep the cores of a germ of a tangle in good position, joins germs with equivalent
realisations. -/
theorem wallRelated_of_diffeomorph_family {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I (I.boundary S) c a)
    {Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)}
    (hΞ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × S × ℝ => Ξ z.1 z.2)
    (hfix : ∀ v x, x.1 ∈ I.boundary S → Ξ v x = x)
    (hcore : ∀ v ∈ Icc (0 : ℝ) 1, IsCoreGood o W (fun i q => Ξ v (c i q)) fun j q => Ξ v (a j q))
    (σ : Fin m → Bool → ℤˣ) :
    WallRelated I o W σ (fun i q => Ξ 0 (c i q)) (fun j q => Ξ 0 (a j q))
      (fun i q => Ξ 1 (c i q)) fun j q => Ξ 1 (a j q) :=
  hgood (hg.isTangleGermFamily_diffeomorph hΞ hfix) hcore σ

end Families

/-! ## The normal form of a tangency -/

/-- **The normal form of a tangency with the wall, in its wall chart** (the conclusion of
`Skein.KRel.IsWallTangency.exists_normalForm`).  The functions `Xf`, `Yf`, `Zf` of the time and
the parameter are the coordinates, in the wall chart `ψ`, of the strand `|s - s₀| ≤ r` of the
component `k` at the times `|u - u₀| ≤ δ`; the strand stays in the slab `|x| < d`, runs
monotonically in the last two coordinates, lies on the side `ς x < 0` of the wall before the
event and crosses the wall twice after it; the box `|x| ≤ 8 d`, `y ∈ [Y₁, Y₂]`, `z ∈ [Z₁, Z₂]`
meets the cores in the strand only, and no other wall point over the component of the wall
through the chart has its height in `[Z₁, Z₂]`. -/
structure IsTangencyWindow (o : Manifold.Orientation I S) (W : Set S)
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (C : ℝ → Fin n → ℝ × ℝ → S × ℝ)
    (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) (u₀ : ℝ) (k : Fin n ⊕ Fin m) (s₀ : ℝ)
    (Xf Yf Zf : ℝ × ℝ → ℝ) (ς τ r r' δ δ' d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ : ℝ) : Prop where
  /-- The first coordinate of the strand is smooth. -/
  contDiff_x : ContDiff ℝ ∞ Xf
  /-- The second coordinate of the strand is smooth. -/
  contDiff_y : ContDiff ℝ ∞ Yf
  /-- The height of the strand is smooth. -/
  contDiff_z : ContDiff ℝ ∞ Zf
  /-- The side of the wall is a sign. -/
  sign : ς = 1 ∨ ς = -1
  /-- The direction of the time is a sign. -/
  dir : τ = 1 ∨ τ = -1
  /-- The strand is not a point. -/
  r_pos : 0 < r
  /-- The coordinates are those of the strand on a larger window of parameters. -/
  r_lt : r < r'
  /-- The window of times is not a point. -/
  δ_pos : 0 < δ
  /-- The coordinates are those of the strand on a larger window of times. -/
  δ_lt : δ < δ'
  /-- The size of the slab is positive. -/
  d_pos : 0 < d
  /-- The outer interval of the second coordinate begins before the inner one. -/
  y_lt : Y₁ < Y₁'
  /-- The inner interval of the second coordinate is not empty. -/
  y_lt' : Y₁' < Y₂'
  /-- The outer interval of the second coordinate ends after the inner one. -/
  y_lt'' : Y₂' < Y₂
  /-- The outer interval of the heights begins before the inner one. -/
  z_lt : Z₁ < Z₁'
  /-- The inner interval of the heights is not empty. -/
  z_lt' : Z₁' < Z₂'
  /-- The outer interval of the heights ends after the inner one. -/
  z_lt'' : Z₂' < Z₂
  /-- The parameters of the larger window are interior parameters of the component. -/
  subset_dom : Ioo (s₀ - r') (s₀ + r') ⊆ interior (coreDom (n := n) (m := m) k)
  /-- The times of the larger window are times of the family. -/
  subset_time : Ioo (u₀ - δ') (u₀ + δ') ⊆ Ioo (0 : ℝ) 1
  /-- The coordinates of the strand. -/
  coord : ∀ u ∈ Ioo (u₀ - δ') (u₀ + δ'), ∀ s ∈ Ioo (s₀ - r') (s₀ + r'),
    (core (C u) (A u) k s).1 ∈ e.source ∧
    Fibred.fibreInv ψ (core (C u) (A u) k s) = !₂[Xf (u, s), Yf (u, s), Zf (u, s)]
  /-- The strand in the slab, monotone in the last two coordinates, beside the wall before the
  event and outside its middle half. -/
  strand : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ s ∈ Icc (s₀ - r) (s₀ + r),
    |Xf (u, s)| < d ∧ deriv (fun t => Yf (u, t)) s ≠ 0 ∧ deriv (fun t => Zf (u, t)) s ≠ 0 ∧
    Zf (u, s) ∈ Ioo Z₁' Z₂' ∧ (|s - s₀| ≤ r / 2 → Yf (u, s) ∈ Ioo Y₁' Y₂') ∧
    (r / 2 ≤ |s - s₀| → ς * Xf (u, s) < 0) ∧
    (τ * (u - u₀) ≤ 0 → (u, s) ≠ (u₀, s₀) → ς * Xf (u, s) < 0)
  /-- The strand runs through the outer interval of the second coordinate. -/
  surj : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ y ∈ Icc Y₁ Y₂, ∃ s ∈ Icc (s₀ - r) (s₀ + r),
    Yf (u, s) = y
  /-- The two wall points after the event. -/
  cross : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), 0 < τ * (u - u₀) → ∃ sm sp : ℝ,
    s₀ - r / 2 < sm ∧ sm < sp ∧ sp < s₀ + r / 2 ∧ Xf (u, sm) = 0 ∧ Xf (u, sp) = 0 ∧
    0 < ς * deriv (fun t => Xf (u, t)) sm ∧ ς * deriv (fun t => Xf (u, t)) sp < 0 ∧
    ∀ s ∈ Icc (s₀ - r) (s₀ + r), (0 < ς * Xf (u, s) ↔ s ∈ Ioo sm sp) ∧
      (Xf (u, s) = 0 → s = sm ∨ s = sp)
  /-- The box meets the cores in the strand only. -/
  iso : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
    core (C u) (A u) k' s' ∈
      ψ '' {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} →
    ∃ s ∈ Icc (s₀ - r) (s₀ + r), SameParam k' k s' s
  /-- The heights of the other wall points over the component of the wall through the chart are
  not in the box. -/
  gap : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
    (core (C u) (A u) k' s').1 ∈ W →
    (¬∃ s ∈ Icc (s₀ - r) (s₀ + r), SameParam k' k s' s) →
    connectedComponentIn W (core (C u) (A u) k' s').1 = connectedComponentIn W (e.symm 0) →
    (core (C u) (A u) k' s').2 ∉ Icc Z₁ Z₂

namespace IsTangencyWindow

variable {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} {u₀ : ℝ}
  {k : Fin n ⊕ Fin m} {s₀ : ℝ} {Xf Yf Zf : ℝ × ℝ → ℝ}
  {ς τ r r' δ δ' d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ : ℝ}

section Basic

variable
  (hw : IsTangencyWindow o W e ψ C A u₀ k s₀ Xf Yf Zf ς τ r r' δ δ' d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂)

include hw

omit [FiniteDimensional ℝ E] in
/-- The times of the window are times of the larger window. -/
theorem mem_Ioo_time {u : ℝ} (hu : u ∈ Icc (u₀ - δ) (u₀ + δ)) :
    u ∈ Ioo (u₀ - δ') (u₀ + δ') :=
  ⟨by linarith [hu.1, hw.δ_lt], by linarith [hu.2, hw.δ_lt]⟩

omit [FiniteDimensional ℝ E] in
/-- The times of the window are times of the family. -/
theorem mem_Icc_time {u : ℝ} (hu : u ∈ Icc (u₀ - δ) (u₀ + δ)) : u ∈ Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self (hw.subset_time (hw.mem_Ioo_time hu))

omit [FiniteDimensional ℝ E] in
/-- The parameters of the strand are parameters of the larger window. -/
theorem mem_Ioo_param {s : ℝ} (hs : s ∈ Icc (s₀ - r) (s₀ + r)) :
    s ∈ Ioo (s₀ - r') (s₀ + r') :=
  ⟨by linarith [hs.1, hw.r_lt], by linarith [hs.2, hw.r_lt]⟩

omit [FiniteDimensional ℝ E] in
/-- The parameters of the strand are interior parameters of the component. -/
theorem Icc_subset_dom : Icc (s₀ - r) (s₀ + r) ⊆ interior (coreDom (n := n) (m := m) k) :=
  fun _ hs => hw.subset_dom (hw.mem_Ioo_param hs)

/-- The points of the strand, in the wall chart. -/
theorem core_eq (hψ : IsWallChart o W e ψ) {u s : ℝ} (hu : u ∈ Icc (u₀ - δ) (u₀ + δ))
    (hs : s ∈ Icc (s₀ - r) (s₀ + r)) :
    core (C u) (A u) k s = ψ !₂[Xf (u, s), Yf (u, s), Zf (u, s)] := by
  obtain ⟨h1, h2⟩ := hw.coord u (hw.mem_Ioo_time hu) s (hw.mem_Ioo_param hs)
  rw [← h2]
  exact (hψ.isFibreChart.apply_fibreInv (hψ.mem_range_iff.2 h1)).symm

/-- The heights of the points of the strand. -/
theorem core_snd (hψ : IsWallChart o W e ψ) {u s : ℝ} (hu : u ∈ Icc (u₀ - δ) (u₀ + δ))
    (hs : s ∈ Icc (s₀ - r) (s₀ + r)) : (core (C u) (A u) k s).2 = Zf (u, s) := by
  rw [hw.core_eq hψ hu hs, hψ.height]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The height is injective along the strand. -/
theorem injOn_z {u : ℝ} (hu : u ∈ Icc (u₀ - δ) (u₀ + δ)) :
    InjOn (fun s => Zf (u, s)) (Icc (s₀ - r) (s₀ + r)) :=
  injOn_of_deriv_ne_zero (hw.contDiff_z.comp (contDiff_const.prodMk contDiff_id))
    fun s hs => (hw.strand u hu s hs).2.2.1

omit [FiniteDimensional ℝ E] in
/-- The second coordinate is injective along the strand. -/
theorem injOn_y {u : ℝ} (hu : u ∈ Icc (u₀ - δ) (u₀ + δ)) :
    InjOn (fun s => Yf (u, s)) (Icc (s₀ - r) (s₀ + r)) :=
  injOn_of_deriv_ne_zero (hw.contDiff_y.comp (contDiff_const.prodMk contDiff_id))
    fun s hs => (hw.strand u hu s hs).2.1

/-- **Good position of a sheared member of the family.**  At a time of the window, the image of
the germ under a map which in the wall chart is a shear along the first coordinate with support
in the box is in good position, as soon as the first coordinate of the sheared strand has only
simple zeros. -/
theorem isCoreGood_xShear [T2Space S] (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I (I.boundary S) C A) (hev : IsWallTangency o W e C A u₀ k s₀)
    {u : ℝ} (hu : u ∈ Icc (u₀ - δ) (u₀ + δ)) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKbox : K ⊆ {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂})
    (Ξ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear g q)) (hΞK : ∀ x, x ∉ ψ '' K → Ξ x = x)
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Ξ x = x)
    (hzero : ∀ s ∈ Icc (s₀ - r) (s₀ + r), g !₂[Xf (u, s), Yf (u, s), Zf (u, s)] = 0 →
      deriv (fun t => g !₂[Xf (u, t), Yf (u, t), Zf (u, t)]) s ≠ 0) :
    IsCoreGood o W (fun i q => Ξ (C u i q)) fun j q => Ξ (A u j q) := by
  have hu01 := hw.mem_Icc_time hu
  have hs₀ : s₀ ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith [hw.r_pos], by linarith [hw.r_pos]⟩
  refine hψ.isCoreGood_comp_of_xShear (hG.isTangleGerm hu01) hK Ξ hΞ hΞK hfix
    hw.Icc_subset_dom (fun k' s' hs' hmem => hw.iso u hu k' s' hs' (image_mono hKbox hmem))
    (fun s hs => (hw.coord u (hw.mem_Ioo_time hu) s (hw.mem_Ioo_param hs)).1) ?_ ?_ ?_ ?_ ?_
  · -- transversality off the strand
    intro e' ψ' hψ' k' s' hs' hsrc h0 hoff
    by_cases hne : u = u₀
    · subst hne
      intro hder
      exact hoff ⟨s₀, hs₀, (hev.unique e' ψ' hψ' k' s' hs' hsrc h0 hder).symm⟩
    · exact (hev.good u hu01 hne).1 e' ψ' hψ' k' s' hs' hsrc h0
  · -- distinct heights off the strand
    intro k' k'' s' hs' s'' hs'' hW' hW'' _ _ hcomp hht
    by_cases hne : u = u₀
    · subst hne
      exact hev.heights k' k'' s' hs' s'' hs'' hW' hW'' hcomp hht
    · exact (hev.good u hu01 hne).2 k' k'' s' hs' s'' hs'' hW' hW'' hcomp hht
  · -- the gap of the heights
    intro k' s' hs' hW' hoff hcomp s hs heq
    refine hw.gap u hu k' s' hs' hW' hoff hcomp ?_
    rw [heq, hw.core_snd hψ hu hs]
    have hz := (hw.strand u hu s hs).2.2.2.1
    exact ⟨by linarith [hz.1, hw.z_lt], by linarith [hz.2, hw.z_lt'']⟩
  · -- the zeros along the strand
    intro s hs h0
    have hcoord : ∀ t ∈ Ioo (s₀ - r') (s₀ + r'),
        g (Fibred.fibreInv ψ (core (C u) (A u) k t)) = g !₂[Xf (u, t), Yf (u, t), Zf (u, t)] :=
      fun t ht => by rw [(hw.coord u (hw.mem_Ioo_time hu) t ht).2]
    have hev' : (fun t => g (Fibred.fibreInv ψ (core (C u) (A u) k t))) =ᶠ[𝓝 s]
        fun t => g !₂[Xf (u, t), Yf (u, t), Zf (u, t)] :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (hw.mem_Ioo_param hs)) hcoord
    rw [hev'.deriv_eq]
    exact hzero s hs (by rw [← hcoord s (hw.mem_Ioo_param hs)]; exact h0)
  · -- the heights along the strand
    intro s hs s' hs' heq
    simp only [hw.core_snd hψ hu hs, hw.core_snd hψ hu hs'] at heq
    exact hw.injOn_z hu hs hs' heq

omit [FiniteDimensional ℝ E] in
/-- The time before and the time after the event are times of the window. -/
theorem time_mem :
    u₀ - τ * δ ∈ Icc (u₀ - δ) (u₀ + δ) ∧ u₀ + τ * δ ∈ Icc (u₀ - δ) (u₀ + δ) := by
  have := hw.δ_pos
  rcases hw.dir with rfl | rfl <;> constructor <;> constructor <;> linarith

/-- The strand is shorter than half a period. -/
theorem r_lt_half (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I (I.boundary S) C A) :
    r < 1 / 2 := by
  have hu₀ : u₀ ∈ Icc (u₀ - δ) (u₀ + δ) := ⟨by linarith [hw.δ_pos], by linarith [hw.δ_pos]⟩
  rcases k with i | j
  · by_contra hcon
    rw [not_lt] at hcon
    have h1 : s₀ - 1 / 2 ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
    have h2 : s₀ - 1 / 2 + 1 ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
    have hper : core (C u₀) (A u₀) (Sum.inl i) (s₀ - 1 / 2 + 1) =
        core (C u₀) (A u₀) (Sum.inl i) (s₀ - 1 / 2) := by
      rw [core_inl, core_inl]
      exact (hG.isTangleGerm (hw.mem_Icc_time hu₀)).closed.2.1 i _ 0
    rw [hw.core_eq hψ hu₀ h1, hw.core_eq hψ hu₀ h2] at hper
    have hy := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1)
      (hψ.isFibreChart.injective hper)
    have := hw.injOn_y hu₀ h2 h1 hy
    linarith
  · have h1 := hw.subset_dom
    rw [coreDom_inr, interior_Icc] at h1
    have h2 := (Ioo_subset_Ioo_iff (by linarith [hw.r_pos, hw.r_lt] : s₀ - r' < s₀ + r')).1 h1
    linarith [hw.r_lt, h2.1, h2.2]

omit [FiniteDimensional ℝ E] in
/-- The strand at the time after the event has its auxiliary functions. -/
theorem exists_isCupStrand :
    ∃ (sm sp sm' sp' εZ : ℝ) (σb h χY χZ χs ℓ : ℝ → ℝ),
      IsCupStrand (fun s => Xf (u₀ + τ * δ, s)) (fun s => Yf (u₀ + τ * δ, s))
        (fun s => Zf (u₀ + τ * δ, s)) s₀ r ς d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ sm sp sm' sp' εZ σb h
        χY χZ χs ℓ := by
  have hub := hw.time_mem.2
  have hpos : 0 < τ * (u₀ + τ * δ - u₀) := by
    have := hw.δ_pos
    rcases hw.dir with rfl | rfl <;> linarith
  exact Skein.KRel.exists_isCupStrand
    (hw.contDiff_x.comp (contDiff_const.prodMk contDiff_id))
    (hw.contDiff_y.comp (contDiff_const.prodMk contDiff_id))
    (hw.contDiff_z.comp (contDiff_const.prodMk contDiff_id)) hw.sign hw.r_pos hw.d_pos hw.y_lt
    hw.y_lt'' hw.z_lt hw.z_lt''
    (fun s hs => by
      have h := hw.strand _ hub s hs
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
    (hw.surj _ hub) (hw.cross _ hub hpos)

section Chain

variable [T2Space S]
  (hgood : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
    IsTangleGermFamily I (I.boundary S) C A →
    (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
    ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
      IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')
  (hfrmu : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    {σ : Fin m → Bool → ℤˣ} {T T' : StatedSurfaceTangle I S},
    IsVerticalRealisation I W c a σ T → IsVerticalRealisation I W c a σ T' → WallEquiv o W T T')
  (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I (I.boundary S) C A)
  (hev : IsWallTangency o W e C A u₀ k s₀)

include hgood hfrmu hψ hG hev

/-- **Flattening the strand.**  The germ at the time before the event and the image, under the
flattening shear, of the germ at the time after the event have equivalent realisations: the
flattening shear at its stages keeps the strand before the event beside the wall, and the
flattened strand stays beside the wall during the event. -/
theorem wallRelated_flat {ξ χY χZ : ℝ → ℝ} (hξs : ContDiff ℝ ∞ ξ)
    (hξ : ∀ y ∈ Icc Y₁ Y₂, |ξ y| < d) (hY : IsBump χY Y₁ Y₁' Y₂' Y₂)
    (hZ : IsBump χZ Z₁ Z₁' Z₂' Z₂) (σ : Fin m → Bool → ℤˣ) :
    ∃ N : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      (∀ q, N (ψ q) = ψ (xShear (flatProfile 1 ς d ξ χY χZ) q)) ∧
      (∀ x, x ∉ ψ '' {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} → N x = x) ∧
      (∀ x : S × ℝ, x.1 ∈ I.boundary S → N x = x) ∧
      IsCoreGood o W (fun i q => N (C (u₀ + τ * δ) i q)) (fun j q => N (A (u₀ + τ * δ) j q)) ∧
      WallRelated I o W σ (C (u₀ - τ * δ)) (A (u₀ - τ * δ))
        (fun i q => N (C (u₀ + τ * δ) i q)) fun j q => N (A (u₀ + τ * δ) j q) := by
  obtain ⟨hua, hub⟩ := hw.time_mem
  have hfam := isXShearFamily_flatProfile hw.sign hw.d_pos hξs hξ hY hZ
    (t := Real.smoothTransition) Real.smoothTransition.contDiff
    fun v => ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hKbox : {q : EuclideanSpace ℝ (Fin 3) | |q 0| ≤ 8 * d ∧
      (q 1, q 2) ∈ Icc Y₁ Y₂ ×ˢ Icc Z₁ Z₂} ⊆
      {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} :=
    fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩
  obtain ⟨Ξ, hΞs, hΞ, hΞK, hfix⟩ := hψ.exists_diffeomorph_family_xShear hfam
  have hN : ∀ q, Ξ 1 (ψ q) = ψ (xShear (flatProfile 1 ς d ξ χY χZ) q) := fun q => by
    have h := hΞ 1 q
    simp only [Real.smoothTransition.one] at h
    exact h
  have hΞ0 : ∀ x, Ξ 0 x = x := fun x => by
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      have h := hΞ 0 q
      simp only [Real.smoothTransition.zero, flatProfile_zero] at h
      rw [h, xShear_of_eq rfl]
    · exact hΞK 0 x fun hx' => hx (image_subset_range _ _ hx')
  -- the flattened strand is beside the wall during the event
  have hgoodN : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ),
      IsCoreGood o W (fun i q => Ξ 1 (C u i q)) fun j q => Ξ 1 (A u j q) := by
    intro u hu
    refine hw.isCoreGood_xShear hψ hG hev hu hfam.isCompact hKbox (Ξ 1) hN (hΞK 1) (hfix 1)
      fun s hs h0 => ?_
    exfalso
    have hst := hw.strand u hu s hs
    have hneg : ς * flatProfile 1 ς d ξ χY χZ !₂[Xf (u, s), Yf (u, s), Zf (u, s)] < 0 := by
      by_cases hmid : |s - s₀| ≤ r / 2
      · exact flatProfile_neg_of_mem hw.sign hw.d_pos hξ hY hZ hw.y_lt hw.y_lt'' hst.1
          (hst.2.2.2.2.1 hmid) hst.2.2.2.1
      · exact flatProfile_neg_of_neg hw.sign hw.d_pos hξ hY hZ zero_le_one hst.1
          (hst.2.2.2.2.2.1 (not_le.1 hmid).le)
    rw [h0, mul_zero] at hneg
    exact lt_irrefl _ hneg
  refine ⟨Ξ 1, hN, fun x hx => hΞK 1 x fun hx' => hx (image_mono hKbox hx'), hfix 1,
    hgoodN _ hub, ?_⟩
  -- the flattening shear at its stages, before the event
  have h2 := wallRelated_of_diffeomorph_family hgood (hG.isTangleGerm (hw.mem_Icc_time hua)) hΞs
    hfix (fun v _ => ?_) σ
  · have e1 : (fun i q => Ξ 0 (C (u₀ - τ * δ) i q)) = C (u₀ - τ * δ) :=
      funext fun i => funext fun q => hΞ0 _
    have e2 : (fun j q => Ξ 0 (A (u₀ - τ * δ) j q)) = A (u₀ - τ * δ) :=
      funext fun j => funext fun q => hΞ0 _
    rw [e1, e2] at h2
    -- the flattening shear during the event
    have h3 := wallRelated_of_isCoreGood_between hgood (hG.comp_diffeomorph (Ξ 1) (hfix 1))
      (hw.mem_Icc_time hua) (hw.mem_Icc_time hub)
      (fun u hu => hgoodN u (uIcc_subset_Icc hua hub hu)) σ
    exact h2.trans hfrmu h3
  · refine hw.isCoreGood_xShear hψ hG hev hua hfam.isCompact hKbox (Ξ v) (hΞ v) (hΞK v) (hfix v)
      fun s hs h0 => ?_
    exfalso
    have hst := hw.strand _ hua s hs
    have hside : ς * Xf (u₀ - τ * δ, s) < 0 := by
      refine hst.2.2.2.2.2.2 ?_ fun h => ?_
      · have := hw.δ_pos
        rcases hw.dir with rfl | rfl <;> linarith
      · have h1 : u₀ - τ * δ = u₀ := congrArg Prod.fst h
        have := hw.δ_pos
        rcases hw.dir with rfl | rfl <;> linarith
    have hneg := flatProfile_neg_of_neg hw.sign hw.d_pos hξ hY hZ
      (Real.smoothTransition.nonneg v) (y := Yf (u₀ - τ * δ, s)) (z := Zf (u₀ - τ * δ, s))
      hst.1 hside
    rw [h0, mul_zero] at hneg
    exact lt_irrefl _ hneg

end Chain

section Needle

variable {σb χY χZ : ℝ → ℝ} (hψ : IsWallChart o W e ψ)
  (N : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
  (hN : ∀ q, N (ψ q) =
    ψ (xShear (flatProfile 1 ς d (fun y => Xf (u₀ + τ * δ, σb y)) χY χZ) q))

include hψ hN

/-- The points of the flattened strand, in the wall chart. -/
theorem flat_core_eq {s : ℝ} (hs : s ∈ Icc (s₀ - r) (s₀ + r)) :
    N (core (C (u₀ + τ * δ)) (A (u₀ + τ * δ)) k s) =
      ψ !₂[flatProfile 1 ς d (fun y => Xf (u₀ + τ * δ, σb y)) χY χZ
        !₂[Xf (u₀ + τ * δ, s), Yf (u₀ + τ * δ, s), Zf (u₀ + τ * δ, s)],
        Yf (u₀ + τ * δ, s), Zf (u₀ + τ * δ, s)] := by
  rw [hw.core_eq hψ hw.time_mem.2 hs, hN]
  rfl

variable (hG : IsTangleGermFamily I (I.boundary S) C A)
  (hNK : ∀ x, x ∉ ψ '' {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} → N x = x)

include hG hNK

/-- The points of the cores in the box, at the time after the event, are points of the strand,
also after the flattening shear. -/
theorem flat_iso {k' : Fin n ⊕ Fin m} {s' : ℝ} (hs' : s' ∈ coreDom (n := n) (m := m) k')
    {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ {q : EuclideanSpace ℝ (Fin 3) | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂})
    (hNq : N (core (C (u₀ + τ * δ)) (A (u₀ + τ * δ)) k' s') = ψ q) :
    ∃ s ∈ Icc (s₀ - r) (s₀ + r), SameParam k' k s' s ∧ q 1 = Yf (u₀ + τ * δ, s) := by
  have hub := hw.time_mem.2
  have hmem : core (C (u₀ + τ * δ)) (A (u₀ + τ * δ)) k' s' ∈
      ψ '' {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} := by
    by_contra hnot
    rw [hNK _ hnot] at hNq
    exact hnot (hNq ▸ mem_image_of_mem ψ hq)
  obtain ⟨s, hs, hsame⟩ := hw.iso _ hub k' s' hs' hmem
  refine ⟨s, hs, hsame, ?_⟩
  rw [hsame.core_eq (hG.isTangleGerm (hw.mem_Icc_time hub)), hw.flat_core_eq hψ N hN hs] at hNq
  exact (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1)
    (hψ.isFibreChart.injective hNq)).symm

end Needle

section Cup

variable [T2Space S] {sm sp sm' sp' εZ : ℝ} {σb h χY χZ χs ℓ : ℝ → ℝ}

/-- **The thin needle is a cup move.**  The flattened germ at the time after the event and its
image under a thin needle centred at the middle of the two wall points have equivalent
realisations: they are related by a cup move through the wall. -/
theorem wallRelated_needle (hW : IsWallCurve I W)
    (hfrme : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I (I.boundary S) C A)
    (hc : IsCupStrand (fun s => Xf (u₀ + τ * δ, s)) (fun s => Yf (u₀ + τ * δ, s))
      (fun s => Zf (u₀ + τ * δ, s)) s₀ r ς d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ sm sp sm' sp' εZ σb h χY
      χZ χs ℓ)
    (N : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hN : ∀ q, N (ψ q) =
      ψ (xShear (flatProfile 1 ς d (fun y => Xf (u₀ + τ * δ, σb y)) χY χZ) q))
    (hNK : ∀ x, x ∉ ψ '' {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} → N x = x)
    (hNfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → N x = x)
    (hNgood : IsCoreGood o W (fun i q => N (C (u₀ + τ * δ) i q))
      fun j q => N (A (u₀ + τ * δ) j q))
    (σ : Fin m → Bool → ℤˣ) :
    ∃ μ₀ > 0, ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      ∀ Ξ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      (∀ q, Ξ (ψ q) = ψ (xShear (needleProfile (-2 * d * ς)
        (fun y => 2 * (h y - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / μ) (fun y => χs (σb y))
        fun z => heightCut ((z - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / μ)) q)) →
      (∀ x, x ∉ range ψ → Ξ x = x) →
      WallRelated I o W σ (fun i q => N (C (u₀ + τ * δ) i q)) (fun j q => N (A (u₀ + τ * δ) j q))
        (fun i q => Ξ (N (C (u₀ + τ * δ) i q))) fun j q => Ξ (N (A (u₀ + τ * δ) j q)) := by
  have hub := hw.time_mem.2
  have hgub := hG.isTangleGerm (hw.mem_Icc_time hub)
  have hr := hw.r_pos
  have hmidI : ∀ s ∈ Icc (s₀ - r / 2) (s₀ + r / 2), s ∈ Icc (s₀ - r) (s₀ + r) :=
    fun s hs => hc.mem_Icc_of_mem_mid hs
  have hYd : ∀ t ∈ Icc (s₀ - r) (s₀ + r), deriv (fun s => Yf (u₀ + τ * δ, s)) t ≠ 0 :=
    fun t ht => (hw.strand _ hub t ht).2.1
  have hs₁ : s₀ - r / 2 ∈ Icc (s₀ - r / 2) (s₀ + r / 2) := ⟨le_rfl, by linarith⟩
  have hs₂ : s₀ + r / 2 ∈ Icc (s₀ - r / 2) (s₀ + r / 2) := ⟨by linarith, le_rfl⟩
  have hscmid : (sm + sp) / 2 ∈ Ioo (s₀ - r / 2) (s₀ + r / 2) :=
    hc.mem_mid_of_mem_window (Ioo_subset_Icc_self hc.centre_mem)
  have hy₁ := hc.y_mem _ hs₁
  have hy₂ := hc.y_mem _ hs₂
  -- the hypotheses of the model
  have hflat : ∀ s ∈ Icc (s₀ - r / 2) (s₀ + r / 2),
      core (fun i q => N (C (u₀ + τ * δ) i q)) (fun j q => N (A (u₀ + τ * δ) j q)) k s =
        ψ !₂[-2 * d * ς, Yf (u₀ + τ * δ, s), h (Yf (u₀ + τ * δ, s))] := by
    intro s hs
    rw [core_comp, hw.flat_core_eq hψ N hN (hmidI s hs),
      show flatProfile 1 ς d (fun y => Xf (u₀ + τ * δ, σb y)) χY χZ
        !₂[Xf (u₀ + τ * δ, s), Yf (u₀ + τ * δ, s), Zf (u₀ + τ * δ, s)] = -2 * d * ς from
        hc.flat_eq hs,
      show h (Yf (u₀ + τ * δ, s)) = Zf (u₀ + τ * δ, s) from hc.h_y s (hmidI s hs)]
  have hY : Yf (u₀ + τ * δ, (sm + sp) / 2) ∈
      Ioo (min (Yf (u₀ + τ * δ, s₀ - r / 2)) (Yf (u₀ + τ * δ, s₀ + r / 2)))
        (max (Yf (u₀ + τ * δ, s₀ - r / 2)) (Yf (u₀ + τ * δ, s₀ + r / 2))) :=
    apply_mem_Ioo_of_mem_Ioo hc.contDiff_y (fun t ht => hYd t (hmidI t ht)) hscmid
  have hZ : h (Yf (u₀ + τ * δ, (sm + sp) / 2)) ∈ Ioo Z₁ Z₂ := by
    rw [show h (Yf (u₀ + τ * δ, (sm + sp) / 2)) = Zf (u₀ + τ * δ, (sm + sp) / 2) from
      hc.h_y _ hc.centre_mem_Icc]
    have := hc.z_mem _ hc.centre_mem_Icc
    exact ⟨by linarith [this.1, hw.z_lt], by linarith [this.2, hw.z_lt'']⟩
  have hiso : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
      core (fun i q => N (C (u₀ + τ * δ) i q)) (fun j q => N (A (u₀ + τ * δ) j q)) k' s' ∈
        ψ '' {q | |q 0| ≤ 3 * |-2 * d * ς| ∧
          q 1 ∈ Icc (min (Yf (u₀ + τ * δ, s₀ - r / 2)) (Yf (u₀ + τ * δ, s₀ + r / 2)))
            (max (Yf (u₀ + τ * δ, s₀ - r / 2)) (Yf (u₀ + τ * δ, s₀ + r / 2))) ∧
          q 2 ∈ Icc Z₁ Z₂} →
      ∃ s ∈ Icc (s₀ - r / 2) (s₀ + r / 2), SameParam k' k s' s := by
    rintro k' s' hs' ⟨q, hq, hqeq⟩
    rw [core_comp] at hqeq
    have hq' : q ∈ {q : EuclideanSpace ℝ (Fin 3) |
        |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} := by
      refine ⟨?_, ⟨?_, ?_⟩, hq.2.2⟩
      · have := hq.1
        rw [hc.abs_xa] at this
        linarith [hw.d_pos]
      · exact le_trans (le_min (by linarith [hy₁.1, hw.y_lt]) (by linarith [hy₂.1, hw.y_lt]))
          hq.2.1.1
      · exact le_trans hq.2.1.2 (max_le (by linarith [hy₁.2, hw.y_lt'']) (by linarith [hy₂.2,
          hw.y_lt'']))
    obtain ⟨s, hs, hsame, hq1⟩ := hw.flat_iso hψ N hN hG hNK hs' hq' hqeq.symm
    refine ⟨s, mem_Icc_of_apply_mem_uIcc hc.contDiff_y hYd (hmidI _ hs₁) (hmidI _ hs₂)
      (by linarith) hs ?_, hsame⟩
    rw [← hq1]
    exact hq.2.1
  have hgap : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core (fun i q => N (C (u₀ + τ * δ) i q)) (fun j q => N (A (u₀ + τ * δ) j q)) k' s').1 ∈
        W →
      connectedComponentIn W
        (core (fun i q => N (C (u₀ + τ * δ) i q)) (fun j q => N (A (u₀ + τ * δ) j q)) k' s').1 =
          connectedComponentIn W (e.symm 0) →
      (core (fun i q => N (C (u₀ + τ * δ) i q)) (fun j q => N (A (u₀ + τ * δ) j q)) k' s').2 ∉
        Icc Z₁ Z₂ := by
    intro k' s' hs' hW' hcomp
    rw [core_comp] at hW' hcomp ⊢
    by_cases hon : ∃ s ∈ Icc (s₀ - r) (s₀ + r), SameParam k' k s' s
    · obtain ⟨s, hs, hsame⟩ := hon
      exfalso
      rw [hsame.core_eq hgub, hw.flat_core_eq hψ N hN hs, hψ.apply_eq] at hW'
      have h0 : flatProfile 1 ς d (fun y => Xf (u₀ + τ * δ, σb y)) χY χZ
          !₂[Xf (u₀ + τ * δ, s), Yf (u₀ + τ * δ, s), Zf (u₀ + τ * δ, s)] = 0 :=
        (hψ.symm_mem_wall_iff _).1 hW'
      have hneg : ς * flatProfile 1 ς d (fun y => Xf (u₀ + τ * δ, σb y)) χY χZ
          !₂[Xf (u₀ + τ * δ, s), Yf (u₀ + τ * δ, s), Zf (u₀ + τ * δ, s)] < 0 := hc.flat_neg hs
      rw [h0, mul_zero] at hneg
      exact lt_irrefl _ hneg
    · have hp : core (C (u₀ + τ * δ)) (A (u₀ + τ * δ)) k' s' ∉
          ψ '' {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} :=
        fun hmem => hon (hw.iso _ hub k' s' hs' hmem)
      rw [hNK _ hp] at hW' hcomp ⊢
      exact hw.gap _ hub k' s' hs' hW' hon hcomp
  have hχ1 : ∀ᶠ y in 𝓝 (Yf (u₀ + τ * δ, (sm + sp) / 2)), χs (σb y) = 1 := by
    have hσ : σb (Yf (u₀ + τ * δ, (sm + sp) / 2)) = (sm + sp) / 2 :=
      hc.σ_y _ hc.centre_mem_Icc
    have hmem : Ioo sm' sp' ∈ 𝓝 (σb (Yf (u₀ + τ * δ, (sm + sp) / 2))) := by
      rw [hσ]
      exact isOpen_Ioo.mem_nhds hc.centre_mem
    exact (hc.contDiff_σ.continuous.continuousAt.eventually_mem hmem).mono fun y hy =>
      hc.bump_s.eq_one _ (Ioo_subset_Icc_self hy)
  obtain ⟨μ₀, hμ₀, hmodel⟩ := hψ.exists_isWallCupMove_needle hW hfrme
    (hgub.comp_diffeomorph N hNfix) hNgood hscmid
    (by linarith [hw.r_lt_half hψ hG] : s₀ + r / 2 - (s₀ - r / 2) < 1)
    (fun s hs => hw.Icc_subset_dom (hmidI s hs)) hc.xa_ne_zero hc.contDiff_y
    (fun s hs => hYd s (hmidI s hs)) hc.contDiff_h hc.deriv_h hc.surjective_h hflat hY hZ hiso
    hgap (fun y => hc.bump_s.mem_Icc _) hχ1 σ
  refine ⟨μ₀, hμ₀, fun μ hμ hle Ξ hΞ hΞ' => ?_⟩
  obtain ⟨T, T', hT, hT', hmove⟩ := hmodel μ hμ hle Ξ hΞ hΞ'
  exact ⟨T, T', hT, hT',
    wallEquiv_of_isWallCupMove hT.isWallTransverse hT'.isWallTransverse hmove⟩

/-- **From the thin needle back to the germ after the event.**  The image of the flattened germ
under the thin needle and the germ at the time after the event have equivalent realisations:
the cut-off of the heights of the needle is widened, its hill is moved until its two wall points
are those of the strand, and the flattening shear and the needle are undone by the straight
line. -/
theorem wallRelated_needles
    (hgood : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A →
      (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
        IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')
    (hfrmu : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
      {σ : Fin m → Bool → ℤˣ} {T T' : StatedSurfaceTangle I S},
      IsVerticalRealisation I W c a σ T → IsVerticalRealisation I W c a σ T' → WallEquiv o W T T')
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I (I.boundary S) C A)
    (hev : IsWallTangency o W e C A u₀ k s₀)
    (hc : IsCupStrand (fun s => Xf (u₀ + τ * δ, s)) (fun s => Yf (u₀ + τ * δ, s))
      (fun s => Zf (u₀ + τ * δ, s)) s₀ r ς d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ sm sp sm' sp' εZ σb h χY
      χZ χs ℓ)
    (N : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hN : ∀ q, N (ψ q) =
      ψ (xShear (flatProfile 1 ς d (fun y => Xf (u₀ + τ * δ, σb y)) χY χZ) q))
    (hNK : ∀ x, x ∉ ψ '' {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} → N x = x)
    {μ : ℝ}
    (hμ : IsSmallNeedle (fun s => Zf (u₀ + τ * δ, s)) sm sp sm' sp' εZ Z₁ Z₂ μ)
    (Ξ₄ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hΞ₄ : ∀ q, Ξ₄ (ψ q) = ψ (xShear (needleProfile (-2 * d * ς)
      (fun y => 2 * (h y - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / μ) (fun y => χs (σb y))
      fun z => heightCut ((z - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / μ)) q))
    (hΞ₄' : ∀ x, x ∉ range ψ → Ξ₄ x = x) (σ : Fin m → Bool → ℤˣ) :
    WallRelated I o W σ (fun i q => Ξ₄ (N (C (u₀ + τ * δ) i q)))
      (fun j q => Ξ₄ (N (A (u₀ + τ * δ) j q))) (C (u₀ + τ * δ)) (A (u₀ + τ * δ)) := by
  have hub := hw.time_mem.2
  have hgub := hG.isTangleGerm (hw.mem_Icc_time hub)
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hT01 : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 :=
    fun v => ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hNrange : ∀ x, x ∉ range ψ → N x = x :=
    fun x hx => hNK x fun hx' => hx (image_subset_range _ _ hx')
  have hKbox : {q : EuclideanSpace ℝ (Fin 3) | |q 0| ≤ 8 * d ∧
      (q 1, q 2) ∈ Icc Y₁ Y₂ ×ˢ Icc Z₁ Z₂} ⊆
      {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} :=
    fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩
  have hR : 3 * |-2 * d * ς| ≤ 8 * d := by
    rw [hc.abs_xa]
    linarith [hw.d_pos]
  have hχ : ContDiff ℝ ∞ fun y => χs (σb y) := hc.bump_s.contDiff.comp hc.contDiff_σ
  have hχ01 : ∀ y, χs (σb y) ∈ Icc (0 : ℝ) 1 := fun y => hc.bump_s.mem_Icc _
  have hκμ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      2 * (h p.2 - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / μ :=
    (contDiff_const.mul ((hc.contDiff_h.comp contDiff_snd).sub contDiff_const)).div_const _
  have hκb : ContDiff ℝ ∞ fun p : ℝ × ℝ => εZ * ℓ (σb p.2) / √2 :=
    (contDiff_const.mul (hc.contDiff_ℓ.comp (hc.contDiff_σ.comp contDiff_snd))).div_const _
  have hζμ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      heightCut ((p.2 - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / μ) :=
    contDiff_heightCut.comp ((contDiff_snd.sub contDiff_const).div_const _)
  have hζZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => χZ p.2 := hc.bump_z.contDiff.comp contDiff_snd
  have hTfst : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 := hT.comp contDiff_fst
  -- the flattening shear, as a constant family
  have hflat := isXShearFamily_flatProfile hw.sign hw.d_pos (hc.contDiff_x.comp hc.contDiff_σ)
    hc.abs_ξ hc.bump_y hc.bump_z (t := fun _ => 1) contDiff_const
    fun _ => ⟨zero_le_one, le_rfl⟩
  -- first stage: the cut-off of the heights
  have hn5 := isXShearFamily_needleProfile hc.xa_ne_zero hR hκμ
    (ζ := fun p : ℝ × ℝ => (1 - Real.smoothTransition p.1) *
      heightCut ((p.2 - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / μ) +
      Real.smoothTransition p.1 * χZ p.2)
    (((contDiff_const.sub hTfst).mul hζμ).add (hTfst.mul hζZ))
    (fun p => by
      have h1 := hT01 p.1
      have h2 : heightCut ((p.2 - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / μ) ∈ Icc (0 : ℝ) 1 :=
        ⟨heightCut_nonneg _, heightCut_le_one _⟩
      have h3 := hc.bump_z.mem_Icc p.2
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 h1.2) h2.1, mul_nonneg h1.1 h3.1]
      · nlinarith [mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 h1.2),
          mul_le_mul_of_nonneg_left h3.2 h1.1])
    hχ hχ01 isCompact_Icc isCompact_Icc hc.bump_σ
    (fun v z hz => by
      simp only
      rw [hc.heightCut_eq_zero hμ hz, hc.bump_z.eq_zero_of_notMem_Icc hz]
      ring)
  obtain ⟨Ξ₅, hΞ₅s, hΞ₅, hΞ₅K, hfix₅⟩ := hψ.exists_diffeomorph_family_xShear (hflat.comp hn5)
  have h5 := wallRelated_of_diffeomorph_family hgood hgub hΞ₅s hfix₅ (fun v _ =>
    hw.isCoreGood_xShear hψ hG hev hub hflat.isCompact hKbox (Ξ₅ v) (hΞ₅ v) (hΞ₅K v) (hfix₅ v)
      fun s hs h0 => hc.deriv_ne_zero_of_heightCut hμ (Real.smoothTransition v) hs h0) σ
  -- second stage: the hill
  have hn6 := isXShearFamily_needleProfile hc.xa_ne_zero hR
    (κ := fun p : ℝ × ℝ => (1 - Real.smoothTransition p.1) *
      (2 * (h p.2 - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / μ) +
      Real.smoothTransition p.1 * (εZ * ℓ (σb p.2) / √2))
    (((contDiff_const.sub hTfst).mul hκμ).add (hTfst.mul hκb)) hζZ
    (fun p => hc.bump_z.mem_Icc p.2) hχ hχ01 isCompact_Icc isCompact_Icc hc.bump_σ
    (fun v z hz => hc.bump_z.eq_zero_of_notMem_Icc hz)
  obtain ⟨Ξ₆, hΞ₆s, hΞ₆, hΞ₆K, hfix₆⟩ := hψ.exists_diffeomorph_family_xShear (hflat.comp hn6)
  have h6 := wallRelated_of_diffeomorph_family hgood hgub hΞ₆s hfix₆ (fun v _ =>
    hw.isCoreGood_xShear hψ hG hev hub hflat.isCompact hKbox (Ξ₆ v) (hΞ₆ v) (hΞ₆K v) (hfix₆ v)
      fun s hs h0 => hc.deriv_ne_zero_of_hillParam hμ (hT01 v) hs h0) σ
  -- last stage: the straight line to the identity
  have hn7 := isXShearFamily_needleProfile hc.xa_ne_zero hR hκb hζZ
    (fun p => hc.bump_z.mem_Icc p.2) hχ hχ01 isCompact_Icc isCompact_Icc hc.bump_σ
    (fun v z hz => hc.bump_z.eq_zero_of_notMem_Icc hz)
  obtain ⟨Ξ₇, hΞ₇s, hΞ₇, hΞ₇K, hfix₇⟩ := hψ.exists_diffeomorph_family_xShear
    ((hflat.comp hn7).convex (isXShearFamily_id hflat.isCompact) hT hT01)
  have h7 := wallRelated_of_diffeomorph_family hgood hgub hΞ₇s hfix₇ (fun v _ =>
    hw.isCoreGood_xShear hψ hG hev hub hflat.isCompact hKbox (Ξ₇ v) (hΞ₇ v) (hΞ₇K v) (hfix₇ v)
      fun s hs h0 => hc.deriv_ne_zero_of_convex (hT01 v) hs h0) σ
  -- the junctions
  have hoff : ∀ (Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)),
      (∀ v x, x ∉ ψ '' {q : EuclideanSpace ℝ (Fin 3) | |q 0| ≤ 8 * d ∧
        (q 1, q 2) ∈ Icc Y₁ Y₂ ×ˢ Icc Z₁ Z₂} → Ξ v x = x) →
      ∀ v x, x ∉ range ψ → Ξ v x = x :=
    fun Ξ hΞK v x hx => hΞK v x fun hx' => hx (image_subset_range _ _ hx')
  have e5 : ∀ x, Ξ₅ 0 x = Ξ₄ (N x) := fun x => by
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      have h := hΞ₅ 0 q
      simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero] at h
      rw [h, hN, hΞ₄]
      rfl
    · rw [hoff Ξ₅ hΞ₅K 0 x hx, hNrange x hx, hΞ₄' x hx]
  have e6 : ∀ x, Ξ₆ 0 x = Ξ₅ 1 x := fun x => by
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      have h := hΞ₆ 0 q
      have h' := hΞ₅ 1 q
      simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero] at h
      simp only [Real.smoothTransition.one, sub_self, one_mul, zero_mul, zero_add] at h'
      rw [h, h']
    · rw [hoff Ξ₆ hΞ₆K 0 x hx, hoff Ξ₅ hΞ₅K 1 x hx]
  have e7 : ∀ x, Ξ₇ 0 x = Ξ₆ 1 x := fun x => by
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      have h := hΞ₇ 0 q
      have h' := hΞ₆ 1 q
      simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero] at h
      simp only [Real.smoothTransition.one, sub_self, one_mul, zero_mul, zero_add] at h'
      rw [h, h']
    · rw [hoff Ξ₇ hΞ₇K 0 x hx, hoff Ξ₆ hΞ₆K 1 x hx]
  have e8 : ∀ x, Ξ₇ 1 x = x := fun x => by
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      have h := hΞ₇ 1 q
      simp only [Real.smoothTransition.one, sub_self, one_mul, zero_mul, zero_add] at h
      rw [h, xShear_of_eq rfl]
    · exact hoff Ξ₇ hΞ₇K 1 x hx
  simp only [e5, e6, e7, e8] at h5 h6 h7
  exact (h5.trans hfrmu h6).trans hfrmu h7

/-- **The chain of the event.**  The germs at the time before the event and at the time after
the event have equivalent realisations. -/
theorem wallRelated_mid (hW : IsWallCurve I W)
    (hfrme : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    (hfrmu : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
      {σ : Fin m → Bool → ℤˣ} {T T' : StatedSurfaceTangle I S},
      IsVerticalRealisation I W c a σ T → IsVerticalRealisation I W c a σ T' → WallEquiv o W T T')
    (hgood : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A →
      (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
        IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I (I.boundary S) C A)
    (hev : IsWallTangency o W e C A u₀ k s₀) (σ : Fin m → Bool → ℤˣ) :
    WallRelated I o W σ (C (u₀ - τ * δ)) (A (u₀ - τ * δ)) (C (u₀ + τ * δ)) (A (u₀ + τ * δ)) := by
  obtain ⟨sm, sp, sm', sp', εZ, σb, h, χY, χZ, χs, ℓ, hc⟩ := hw.exists_isCupStrand
  -- the flattening shear
  obtain ⟨N, hN, hNK, hNfix, hNgood, h23⟩ := hw.wallRelated_flat hgood hfrmu hψ hG hev
    (ξ := fun y => Xf (u₀ + τ * δ, σb y)) (hc.contDiff_x.comp hc.contDiff_σ) hc.abs_ξ hc.bump_y
    hc.bump_z σ
  -- the size of the thin needle
  obtain ⟨μ₀, hμ₀, h4⟩ := hw.wallRelated_needle hW hfrme hψ hG hc N hN hNK hNfix hNgood σ
  obtain ⟨μ₁, hμ₁, hsmall⟩ := hc.exists_isSmallNeedle
  have hμpos : 0 < min μ₀ μ₁ := lt_min hμ₀ hμ₁
  have hμ := hsmall (min μ₀ μ₁) hμpos (min_le_right _ _)
  -- the thin needle
  have hR : 3 * |-2 * d * ς| ≤ 8 * d := by
    rw [hc.abs_xa]
    linarith [hw.d_pos]
  have hn4 := isXShearFamily_needleProfile hc.xa_ne_zero hR
    (κ := fun p : ℝ × ℝ => 2 * (h p.2 - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / min μ₀ μ₁)
    (ζ := fun p : ℝ × ℝ =>
      heightCut ((p.2 - h (Yf (u₀ + τ * δ, (sm + sp) / 2))) / min μ₀ μ₁))
    ((contDiff_const.mul ((hc.contDiff_h.comp contDiff_snd).sub contDiff_const)).div_const _)
    (contDiff_heightCut.comp ((contDiff_snd.sub contDiff_const).div_const _))
    (fun p => ⟨heightCut_nonneg _, heightCut_le_one _⟩)
    (hc.bump_s.contDiff.comp hc.contDiff_σ) (fun y => hc.bump_s.mem_Icc _) isCompact_Icc
    isCompact_Icc hc.bump_σ (fun v z hz => hc.heightCut_eq_zero hμ hz)
  obtain ⟨Ξ, -, hΞ, hΞK, -⟩ := hψ.exists_diffeomorph_family_xShear hn4
  have hΞ' : ∀ x, x ∉ range ψ → Ξ 0 x = x :=
    fun x hx => hΞK 0 x fun hx' => hx (image_subset_range _ _ hx')
  have h4' := h4 (min μ₀ μ₁) hμpos (min_le_left _ _) (Ξ 0) (hΞ 0) hΞ'
  have h567 := hw.wallRelated_needles hgood hfrmu hψ hG hev hc N hN hNK hμ (Ξ 0) (hΞ 0) hΞ' σ
  exact (h23.trans hfrmu h4').trans hfrmu h567

/-- **A nondegenerate tangency with the wall, in its normal form.**  The two ends of the family
have equivalent realisations. -/
theorem wallRelated (hW : IsWallCurve I W)
    (hfrme : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    (hfrmu : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
      {σ : Fin m → Bool → ℤˣ} {T T' : StatedSurfaceTangle I S},
      IsVerticalRealisation I W c a σ T → IsVerticalRealisation I W c a σ T' → WallEquiv o W T T')
    (hgood : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A →
      (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
        IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I (I.boundary S) C A)
    (hev : IsWallTangency o W e C A u₀ k s₀) (σ : Fin m → Bool → ℤˣ) :
    WallRelated I o W σ (C 0) (A 0) (C 1) (A 1) := by
  have hmid := hw.wallRelated_mid hW hfrme hfrmu hgood hψ hG hev σ
  have hδ := hw.δ_pos
  have hm : u₀ - δ ∈ Icc (u₀ - δ) (u₀ + δ) := ⟨le_rfl, by linarith⟩
  have hp : u₀ + δ ∈ Icc (u₀ - δ) (u₀ + δ) := ⟨by linarith, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm01 := hw.mem_Icc_time hm
  have hp01 := hw.mem_Icc_time hp
  -- before and after the window the cores are in good position
  have hbefore : WallRelated I o W σ (C 0) (A 0) (C (u₀ - δ)) (A (u₀ - δ)) :=
    wallRelated_of_isCoreGood_between hgood hG h0 hm01 (fun u hu => by
      have hu' := uIcc_subset_Icc h0 hm01 hu
      rw [uIcc_of_le hm01.1] at hu
      exact hev.good u hu' (by linarith [hu.2])) σ
  have hafter : WallRelated I o W σ (C (u₀ + δ)) (A (u₀ + δ)) (C 1) (A 1) :=
    wallRelated_of_isCoreGood_between hgood hG hp01 h1 (fun u hu => by
      have hu' := uIcc_subset_Icc hp01 h1 hu
      rw [uIcc_of_le hp01.2] at hu
      exact hev.good u hu' (by linarith [hu.1])) σ
  rcases hw.dir with hτ | hτ
  · rw [hτ, one_mul] at hmid
    exact (hbefore.trans hfrmu hmid).trans hfrmu hafter
  · rw [hτ] at hmid
    have e1 : u₀ - -1 * δ = u₀ + δ := by ring
    have e2 : u₀ + -1 * δ = u₀ - δ := by ring
    rw [e1, e2] at hmid
    exact (hbefore.trans hfrmu hmid.symm).trans hfrmu hafter

end Cup

end Basic

end IsTangencyWindow

/-- **A tangency, from three facts.**  The two ends of a family of germs of tangles whose cores have
one nondegenerate tangency with the wall have vertical realisations which are equivalent under
the moves of the wall presentation, given: germs with cores in good position have vertical
realisations (`hfrme`); two vertical realisations of one germ are equivalent (`hfrmu`); the two
ends of a family with cores in good position at all times have equivalent vertical realisations
(`hgood`). -/
theorem exists_wallEquiv_of_isWallTangency_of [T2Space S] (hE : Module.finrank ℝ E = 2)
    (hW : IsWallCurve I W)
    (hfrme : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    (hfrmu : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
      {σ : Fin m → Bool → ℤˣ} {T T' : StatedSurfaceTangle I S},
      IsVerticalRealisation I W c a σ T → IsVerticalRealisation I W c a σ T' → WallEquiv o W T T')
    (hgood : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A →
      (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
        IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')
    (hψ : IsWallChart o W e ψ) {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hG : IsTangleGermFamily I (I.boundary S) C A)
    {u₀ : ℝ} {k : Fin n ⊕ Fin m} {s₀ : ℝ} (hev : IsWallTangency o W e C A u₀ k s₀)
    (σ : Fin m → Bool → ℤˣ) :
    ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
      IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T' := by
  obtain ⟨Xf, Yf, Zf, ς, τ, r, r', δ, δ', d, Y₁, Y₁', Y₂', Y₂, Z₁, Z₁', Z₂', Z₂, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24⟩ := hev.exists_normalForm hE hW hψ hG
  have hw : IsTangencyWindow o W e ψ C A u₀ k s₀ Xf Yf Zf ς τ r r' δ δ' d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂'
      Z₂ :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24⟩
  exact hw.wallRelated hW hfrme hfrmu hgood hψ hG hev σ

end Skein.KRel
