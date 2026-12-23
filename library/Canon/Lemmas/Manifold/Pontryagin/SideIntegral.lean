/-
The part of the Pontryagin form of a closed four-manifold on one side of a neck.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.InteriorSignature
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.Pontryagin.DataLocality
import Canon.Lemmas.Manifold.Pontryagin.DataTransfer

/-!
# One side of a neck

Let the interior of a bounding manifold `W` be embedded in a closed four-manifold with tangent data
which agree with data on `W` up to a time of the end, and let the form vanish on a neck before this
time.  Cut off on the neck, the two forms have the same integral.

## Main results

* `Manifold.TangentData.integral_side_eq`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module TopologicalSpace
open BordismPresentation.Signature (Filling IsInterior)

noncomputable section

namespace Manifold.TangentData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Orientation I P} {Y : BordismB.ClosedOrientedManifold 3} {e : Y.carrier → P}
  {W : BordismB.Bounding I P o} {A : Filling Y} {j : A.carrier → W.carrier}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open scoped Classical in
/-- **One side of a neck.**  The filling `A`, the interior of `W`, is embedded by `ι` in the closed
manifold `V`, and the data on `V` agree with those on `W` at the points of `A` off the times `t ≥ b`
of the end.  When the form vanishes at the times between `a` and `b`, its part on `V` up to the
time `c` is smooth, with the integral of the part on `W` off the heights below `exp (-c)`. -/
theorem integral_side_eq [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E)]
    [BorelSpace (EuclideanSpace ℝ (Fin 1) × E)] [Nonempty Y.carrier]
    (he : Surjective e) (hA : IsInterior W univ e A j)
    {V : BordismB.ClosedOrientedManifold 4} {ι : A.carrier → V.carrier}
    (hι : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ι) (hιi : Injective ι)
    {oA : Orientation (𝓡 4) A.carrier} {oW : Orientation ((𝓡∂ 1).prod I) W.carrier}
    (hjo : oA.Preserves oW j) (hιo : oA.Preserves V.orientation ι)
    (D : TangentData ((𝓡∂ 1).prod I) W.carrier F) (D₁ : TangentData (𝓡 4) V.carrier F)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hD : ∀ x ∉ A.endMap '' {q | b ≤ q.1},
      (D₁.comap hι).AgreeAt (D.comap hA.isLocalDiffeomorph) x)
    (h0 : ∀ p : EuclideanHalfSpace 1 × P, Real.exp (-b) < p.1.1 0 → p.1.1 0 < Real.exp (-a) →
      D.form (W.collar p) = 0) :
    IsSmoothForm (𝓡 4) ((ι '' (A.endMap '' {q | c < q.1})ᶜ).piecewise D₁.form 0) ∧
    integral (𝓡 4) V.orientation ((ι '' (A.endMap '' {q | c < q.1})ᶜ).piecewise D₁.form 0) =
      integral ((𝓡∂ 1).prod I) oW
        ((W.collar '' {p | p.1.1 0 < Real.exp (-c)})ᶜ.piecewise D.form 0) := by
  have := W.compactSpace_boundary
  have hj := hA.isLocalDiffeomorph
  have hinv : ∀ z, invFun j (j z) = z := leftInverse_invFun hA.injective
  set f : W.carrier → V.carrier := ι ∘ invFun j
  have hfj : ∀ z, f (j z) = ι z := fun z => congrArg ι (hinv z)
  have hf : ∀ z, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) (𝓡 4) ∞ f (j z) := fun z =>
    isLocalDiffeomorphAt_of_eventually_comp_eq (hj z) (hι z) (Eventually.of_forall hfj)
  -- the open set near which the data agree
  set U : Set W.carrier := (W.collar '' {p | p.1.1 0 ≤ Real.exp (-b)})ᶜ
  set K : Set W.carrier := (W.collar '' {p | p.1.1 0 < Real.exp (-c)})ᶜ
  have hUo : IsOpen U := (isClosed_image_halfLineCoord_le
    W.isLocalDiffeomorph_collar.contMDiff.continuous (Real.exp (-b))).isOpen_compl
  have hK : IsClosed K := by
    refine (W.isLocalDiffeomorph_collar.isLocalHomeomorph.isOpenMap _ ?_).isClosed_compl
    exact isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hbc : Real.exp (-b) < Real.exp (-c) := Real.exp_lt_exp.2 (by linarith)
  have hKU : K ⊆ U := fun x hx ⟨p, hp, hpx⟩ =>
    hx ⟨p, lt_of_le_of_lt (show p.1.1 0 ≤ _ from hp) hbc, hpx⟩
  -- points of `U` are images of points off the far end
  have hUj : ∀ x ∈ U, ∃ z, j z = x ∧ z ∉ A.endMap '' {q | b ≤ q.1} := fun x hx => by
    obtain ⟨z, rfl⟩ : x ∈ range j := hA.range_eq.ge ⟨mem_univ x, fun hb => by
      obtain ⟨p, hp, rfl⟩ := W.boundary_eq.le hb
      exact hx ⟨p, (le_of_eq (show p.1.1 0 = 0 from hp)).trans (Real.exp_pos _).le, rfl⟩⟩
    refine ⟨z, rfl, ?_⟩
    rintro ⟨⟨t, y⟩, ht, rfl⟩
    refine hx ⟨_, ?_, (hA.apply_endMap t y).symm⟩
    show halfLineCoord (halfLineMk (Real.exp (-t))) ≤ Real.exp (-b)
    rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (neg_le_neg ht)
  have hUint : ∀ x ∈ U, ((𝓡∂ 1).prod I).IsInteriorPoint x := fun x hx => by
    obtain ⟨z, rfl, -⟩ := hUj x hx
    exact (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right
      (hA.range_eq.le (mem_range_self z)).2
  have hfU : ∀ x ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) (𝓡 4) ∞ f x := fun x hx => by
    obtain ⟨z, rfl, -⟩ := hUj x hx
    exact hf z
  have hinj : InjOn f U := fun x hx x' hx' h => by
    obtain ⟨z, rfl, -⟩ := hUj x hx
    obtain ⟨z', rfl, -⟩ := hUj x' hx'
    rw [hfj, hfj] at h
    rw [hιi h]
  have hpull : ∀ x ∈ U, pullback ((𝓡∂ 1).prod I) (𝓡 4) f D₁.form x = D.form x := fun x hx => by
    obtain ⟨z, rfl, hz⟩ := hUj x hx
    refine pullback_form_eq_of_agreeAt (D := D₁) D hι hj ?_ ((hf z).mdifferentiableAt (by simp)) hfj
    filter_upwards [(A.isClosed_image_ge b).isOpen_compl.mem_nhds hz] with z' hz'
    exact hD z' hz'
  have himg : ι '' (A.endMap '' {q | c < q.1})ᶜ = f '' K := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨j z, fun ⟨p, hp, hpz⟩ => hz ?_, hfj z⟩
      have hpos : 0 < halfLineCoord p.1 := (halfLineCoord_nonneg p.1).lt_of_ne fun h =>
        (hA.range_eq.le (mem_range_self z)).2 (hpz ▸ (W.boundary_eq.ge ⟨p, h.symm, rfl⟩))
      obtain ⟨y, hy⟩ := he p.2
      refine ⟨(-Real.log (halfLineCoord p.1), y), ?_, hA.injective ?_⟩
      · exact lt_neg.2 ((Real.log_lt_iff_lt_exp hpos).2 hp)
      · rw [hA.apply_endMap, neg_neg, Real.exp_log hpos, halfLineMk_coord, hy, ← hpz]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl, -⟩ := hUj x (hKU hx)
      refine ⟨z, ?_, (hfj z).symm⟩
      rintro ⟨⟨t, y⟩, ht, rfl⟩
      refine hx ⟨_, ?_, (hA.apply_endMap t y).symm⟩
      show halfLineCoord (halfLineMk (Real.exp (-t))) < Real.exp (-c)
      rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_exp.2 (neg_lt_neg ht)
  have hfc : ContinuousOn f U := fun x hx =>
    (hfU x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hfo : IsOpen (f '' U) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hfU x hx
    have hmap : Filter.map f (𝓝 x) = 𝓝 (f x) := by
      rw [map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hxΦ) hΦ), hΦ hxΦ]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ
    exact hmap ▸ image_mem_map (hUo.mem_nhds hx))
  have hDzero : ∀ x ∈ U, x ∉ K → D.form x = 0 := fun x hx hxK => by
    obtain ⟨p, hp, rfl⟩ := not_not.1 hxK
    refine h0 p (lt_of_not_ge fun h => hx ⟨p, h, rfl⟩) (lt_trans (show p.1.1 0 < _ from hp) ?_)
    exact Real.exp_lt_exp.2 (by linarith)
  have hD₁zero : ∀ y ∈ f '' U \ f '' K, D₁.form y = 0 := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
    have h1 := hpull x hx
    rw [hDzero x hx fun h => hxK (mem_image_of_mem f h)] at h1
    ext v
    obtain ⟨u, rfl⟩ : ∃ u : Fin 4 → TangentSpace ((𝓡∂ 1).prod I) x,
        (fun i => mfderiv ((𝓡∂ 1).prod I) (𝓡 4) f x (u i)) = v :=
      ⟨fun i => ((isInvertible_mfderiv (hfU x hx)).bijective.2 (v i)).choose,
        funext fun i => ((isInvertible_mfderiv (hfU x hx)).bijective.2 (v i)).choose_spec⟩
    exact DFunLike.congr_fun h1 u
  have ha : IsSmoothForm (𝓡 4) ((f '' K).piecewise D₁.form 0) :=
    isSmoothForm_piecewise_of_eq_zero D₁.isSmoothForm_form hfo
      (hK.isCompact.image_of_continuousOn (hfc.mono hKU)).isClosed (image_mono hKU) hD₁zero
  rw [himg]
  refine ⟨ha, (integral_eq_integral_of_injOn oW V.orientation hUo hK.isCompact hKU hUint
    (fun x hx => (hfU x hx).contMDiffAt.contMDiffWithinAt) hinj (fun x hx => ?_) ha
    (fun x hx => ?_) (fun x hx => piecewise_eq_of_notMem _ _ _ hx)
    fun y hy => piecewise_eq_of_notMem _ _ _ hy).symm⟩
  · obtain ⟨z, rfl, -⟩ := hUj x hx
    refine Orientation.PreservesAt.of_comp_right (hjo z) ?_ ((hf z).mdifferentiableAt (by simp))
      ((hj z).mdifferentiableAt (by simp))
    rw [show f ∘ j = ι from funext hfj]
    exact hιo z
  · by_cases hxK : x ∈ K
    · rw [piecewise_eq_of_mem _ _ _ hxK, ← hpull x hx]
      ext v
      rw [pullback_apply, pullback_apply, piecewise_eq_of_mem _ _ _ (mem_image_of_mem f hxK)]
    · have hfx : f x ∉ f '' K := fun ⟨x', hx', h⟩ => hxK (hinj (hKU hx') hx h ▸ hx')
      rw [piecewise_eq_of_notMem _ _ _ hxK]
      ext v
      rw [pullback_apply, piecewise_eq_of_notMem _ _ _ hfx]
      rfl

end Manifold.TangentData

end
