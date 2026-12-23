/-
The current of a limit near the edges of the pages.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.SeparatedPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WeakGraphs
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension
import Canon.Lemmas.SeibergWitten.MovingPath.FrameOfForms

/-!
# The current of a limit near the edges of the pages

Let the zeros of a sequence of solutions over a plug tend to a map `U` from a strip to the symmetric
product of a surface, and let `U` be given, near each edge of the strip, by a tuple of different
points in collars of the curves at this edge. Then the current of the limit is, near the edges of
the pages, the sum of the surfaces that these points describe.

## Main results

* `SeibergWitten.HeegaardPlug.IsFieldSequence.apply_eq_zero`,
  `SeibergWitten.HeegaardPlug.IsFieldSequence.vanishesOn`: without zeros the current vanishes.
* `SeibergWitten.HeegaardPlug.HasFieldLimit.isPageCurrent`: near the edges it is a sum of pages.
* `SeibergWitten.HeegaardPlug.AlignedField.IsPageCurrent.union`: sets without pages may be added.
-/

open Complex EmbeddedContact Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Strip

variable {g : ℕ} {ε ℓ : ℝ} (j : Fin g ⊕ Fin g)

/-- The points of the strip `ε < re ζ < 1 - ε` at the depth `-t` behind the edge at the zero `j`. -/
private def edgeMap (ε : ℝ) (p : ℝ × ℝ) : ℂ := ⟨1 / 2 + zeroSign j * (1 / 2 - ε + p.2), p.1⟩

/-- The coordinates of a point of the strip at the edge at the zero `j`. -/
private def edgeCoord (ε : ℝ) (ζ : ℂ) : ℝ × ℝ :=
  (ζ.im, zeroSign j * (ζ.re - 1 / 2) - (1 / 2 - ε))

private theorem zeroSign_mul_self : (zeroSign j : ℝ) * zeroSign j = 1 := by
  cases j <;> simp [zeroSign]

private theorem edgeMap_edgeCoord (ζ : ℂ) : edgeMap j ε (edgeCoord j ε ζ) = ζ := by
  apply Complex.ext
  · simp only [edgeMap, edgeCoord]
    linear_combination (ζ.re - 1 / 2) * zeroSign_mul_self j
  · rfl

private theorem edgeCoord_edgeMap (p : ℝ × ℝ) : edgeCoord j ε (edgeMap j ε p) = p := by
  refine Prod.ext rfl ?_
  simp only [edgeMap, edgeCoord]
  linear_combination (1 / 2 - ε + p.2) * zeroSign_mul_self j

private theorem continuous_edgeCoord : Continuous (edgeCoord j ε) := by
  unfold edgeCoord
  fun_prop

private theorem continuous_edgeMap : Continuous (edgeMap j ε) := by
  have : edgeMap j ε = fun x => equivRealProdCLM.symm
    (1 / 2 + zeroSign j * (1 / 2 - ε + x.2), x.1) := rfl
  rw [this]
  fun_prop

private theorem measurePreserving_edgeMap : MeasurePreserving (edgeMap j ε) := by
  have h1 : MeasurePreserving equivRealProdCLM.symm (volume : Measure (ℝ × ℝ)) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have h2 : MeasurePreserving (fun t : ℝ => 1 / 2 + zeroSign j * (1 / 2 - ε + t)) := by
    have h3 := measurePreserving_add_left volume (1 / 2 - ε)
    rcases zeroSign_eq j with h | h <;> rw [h]
    · simpa only [one_mul, Function.comp_def] using
        (measurePreserving_add_left volume (1 / 2 : ℝ)).comp h3
    · simpa only [neg_one_mul, ← sub_eq_add_neg, Function.comp_def] using
        (Measure.measurePreserving_sub_left volume (1 / 2 : ℝ)).comp h3
  exact h1.comp (Measure.measurePreserving_swap.comp ((MeasurePreserving.id volume).prod h2))

/-- The edges of the strip have disjoint neighbourhoods. -/
private theorem re_mem_Ioo (hℓ : 0 < ℓ) (hεℓ : ε + ℓ ≤ 1 / 2) {ζ : ℂ}
    (h : (edgeCoord j ε ζ).2 ∈ Ioo (-ℓ) 0) : ζ.re ∈ Ioo ε (1 - ε) ∧
      ∀ i : Fin g ⊕ Fin g, (edgeCoord i ε ζ).2 ∈ Ioo (-ℓ) 0 → (zeroSign i : ℝ) = zeroSign j := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun i ⟨h3, h4⟩ => ?_⟩
  · cases j <;> simp only [edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr] at h1 h2 <;>
      constructor <;> linarith
  · cases i <;> cases j <;> simp only [edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr] at * <;>
      linarith

end Strip

open Classical in
/-- The points of a tuple of different points. -/
private theorem count_points_mk {S : Type*} [TopologicalSpace S] {g : ℕ} {v : Fin g → S}
    (hv : Function.Injective v) (p : S) :
    (points (SymmetricProductSpace.mk v)).count p = if p ∈ range v then 1 else 0 := by
  have h1 : (points (SymmetricProductSpace.mk v)).Nodup := nodup_points_mk.2 hv
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    exact Multiset.count_eq_one_of_mem h1 (mem_points_mk.2 ⟨i, rfl⟩)
  · exact Multiset.count_eq_zero.2 fun h2 => h (mem_points_mk.1 h2)

section Form

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The values of a two-form are linear. -/
private theorem apply_smul_left {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (θ : PathForm M) (p : ℝ × M)
    (r : ℝ) (u v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    θ.apply he p (r • u) v = r * θ.apply he p u v := by
  let c := (he.toBasisAt (mem_univ p.2)).equivFun
  have h1 : c (r • u.2) = r • c u.2 := map_smul _ _ _
  change r * u.1 * (θ.1 p.1 p.2 ⬝ᵥ c v.2) - v.1 * (θ.1 p.1 p.2 ⬝ᵥ c (r • u.2)) +
    θ.2 p.1 p.2 ⬝ᵥ (c (r • u.2) ⨯₃ c v.2) = r * (u.1 * (θ.1 p.1 p.2 ⬝ᵥ c v.2) -
      v.1 * (θ.1 p.1 p.2 ⬝ᵥ c u.2) + θ.2 p.1 p.2 ⬝ᵥ (c u.2 ⨯₃ c v.2))
  rw [h1, LinearMap.map_smul₂, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- A two-form over the union of two open sets is a sum of two-forms over these sets. -/
private theorem exists_eq_add [T2Space M] [CompactSpace M] {θ : PathForm M} (hθ : θ.IsTest)
    {O W : Set M} (hO : IsOpen O) (hW : IsOpen W) (hs : θ.closedSupport ⊆ univ ×ˢ (O ∪ W)) :
    ∃ θ₁ θ₂ : PathForm M, θ = θ₁ + θ₂ ∧ θ₁.IsTest ∧ θ₂.IsTest ∧ θ₁.closedSupport ⊆ univ ×ˢ O ∧
      θ₂.closedSupport ⊆ univ ×ˢ W := by
  have hK := (hθ.isCompact_closedSupport.image continuous_snd).diff hW
  have hKO : Prod.snd '' θ.closedSupport \ W ⊆ O := by
    rintro _ ⟨⟨p, hp, rfl⟩, hpW⟩
    exact (hs hp).2.resolve_right hpW
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨ρ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := (⊤ : ℕ∞))
    hK.isClosed hKL
  have h2 (χ : M → ℝ) (V : Set M) (hV : IsClosed V) (h : ∀ x ∉ V, χ x = 0) :
      (PathForm.cutOff (fun _ => χ) θ).closedSupport ⊆ θ.closedSupport ∩ univ ×ˢ V := by
    refine subset_inter (closure_mono fun p hp hp0 => hp ?_)
      (closure_minimal (fun p hp => ⟨trivial, by_contra fun hp0 => hp ?_⟩) (isClosed_univ.prod hV))
    · obtain ⟨h3, h4⟩ := Prod.mk_eq_zero.1 hp0
      simp [PathForm.cutOff, h3, h4]
    · simp [PathForm.cutOff, h _ hp0]
  refine ⟨.cutOff (fun _ => ρ) θ, .cutOff (fun _ x => 1 - ρ x) θ, ?_,
    hθ.cutOff (isSmoothFunctionFamily_const ρ.contMDiff),
    hθ.cutOff (isSmoothFunctionFamily_const (contMDiff_const.sub ρ.contMDiff)),
    (h2 _ L hL.isClosed h0).trans (inter_subset_right.trans (prod_mono_right hLO)), fun p hp => ?_⟩
  · ext <;> simp [PathForm.cutOff] <;> ring
  · obtain ⟨V, hV, hKV, h3⟩ := mem_nhdsSet_iff_exists.1 h1
    obtain ⟨h4, -, h5⟩ := h2 (fun x => 1 - ρ x) Vᶜ hV.isClosed_compl (fun x hx => by
      have h6 : ρ x = 1 := h3 (not_not.1 hx)
      simp [h6]) hp
    exact ⟨trivial, by_contra fun h6 => h5 (hKV ⟨⟨p, h4, rfl⟩, h6⟩)⟩

end Form

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L : ℝ} {A A' : Set M} {ε D : ℝ} {Q : PathSequence o} {w d δ μ B δ₁ ℓ : ℝ} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {K : ℂ → S → ℕ∞}
  {B' E : ℂ → ℂ → ℕ∞} {U : ℂ → SymmetricProductSpace S g} {Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}

/-- The tuples at an edge of the strip. -/
private theorem exists_side (hUY : ∀ s, ∀ t ∈ Ioo (-ℓ) 0,
      (U ⟨1 - ε + t, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, t))) ∧
        U ⟨ε - t, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, t)))
    (j : Fin g ⊕ Fin g) : ∃ f : Fin g → Fin g ⊕ Fin g, Function.Injective f ∧
      (∀ i, (zeroSign i : ℝ) = zeroSign j ↔ i ∈ range f) ∧ ∀ ζ, (edgeCoord j ε ζ).2 ∈ Ioo (-ℓ) 0 →
        U ζ = SymmetricProductSpace.mk fun i => P (f i) (Y (f i) (edgeCoord j ε ζ)) := by
  cases j
  · have h0 : (-1 : ℝ) ≠ 1 := by norm_num
    refine ⟨Sum.inl, Sum.inl_injective, fun i => by cases i <;> simp [zeroSign, h0],
      fun ζ hζ => ?_⟩
    have h1 : ζ = ⟨1 - ε + (ζ.re - 1 / 2 - (1 / 2 - ε)), ζ.im⟩ := Complex.ext (by ring) rfl
    simp only [edgeCoord, zeroSign, Sum.elim_inl, one_mul] at hζ ⊢
    exact (congrArg U h1).trans (hUY ζ.im _ hζ).1
  · have h0 : (1 : ℝ) ≠ -1 := by norm_num
    refine ⟨Sum.inr, Sum.inr_injective, fun i => by cases i <;> simp [zeroSign, h0],
      fun ζ hζ => ?_⟩
    have h1 : ζ = ⟨ε - (-1 * (ζ.re - 1 / 2) - (1 / 2 - ε)), ζ.im⟩ := Complex.ext (by ring) rfl
    simp only [edgeCoord, zeroSign, Sum.elim_inr] at hζ ⊢
    exact (congrArg U h1).trans (hUY ζ.im _ hζ).2

variable [ChartedSpace ℂ S] {F : PlugField o ι a b c thin T L}

/-- The lines near the edges, as a part of the pages. -/
private theorem pageMap_edgeMap (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) {z : ℂ}
    (hz : P j z ∉ c.symm '' closedBall 0 1) (x : ℝ × ℝ) :
    F.pageMap (edgeMap j ε x, P j z) = (x.1, N.pageLine j (z, x.2)) := by
  simp only [PlugField.pageMap, discMap, edgeMap, F.height_eq_zero _ hz, sub_zero,
    AlignedField.pageLine]
  congr 3
  ring

/-- The integral of a two-form over a surface in the coordinates of the lines. -/
private theorem setIntegral_edgeMap (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    {Y : ℝ × ℝ → ℂ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hY : ContDiffOn ℝ ∞ Y V)
    (hl : ∀ x ∈ V, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.pageLine j) (Y x, x.2)) {γ : ℂ → ℝ × M}
    (hγ : ∀ x ∈ V, γ (edgeMap j ε x) = (x.1, N.pageLine j (Y x, x.2)))
    {E : ExactField o} (hE : ∀ x ∈ V, ∀ k, E.frame k (N.pageLine j (Y x, x.2)) =
      N.frame k (N.pageLine j (Y x, x.2))) (θ : PathForm M) {W : Set ℂ}
    (hW : edgeMap j ε ⁻¹' W = V) :
    (∫ ζ in W, let A : ℂ → ℝ × EuclideanSpace ℝ (Fin 3) :=
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) γ ζ
      θ.apply E.isFrame (γ ζ) (A 1) (A I)) =
      ∫ x in V, zeroSign j * θ.apply N.isFrame
        (x.1, N.pageLine j (Y x, x.2)) (0, N.pageVector j (Y x, x.2) (fderiv ℝ Y x (0, 1), 1))
          (1, N.pageVector j (Y x, x.2) (fderiv ℝ Y x (1, 0), 0)) := by
  rw [← (measurePreserving_edgeMap j).setIntegral_preimage_emb
    ((continuous_edgeMap j).measurableEmbedding
      (Function.LeftInverse.injective (edgeCoord_edgeMap j))), hW]
  refine setIntegral_congr_fun hV.measurableSet fun x hx => ?_
  -- the derivative of the surface
  have h1 : γ =ᶠ[𝓝 (edgeMap j ε x)]
      fun ζ => ((edgeCoord j ε ζ).1,
        N.pageLine j (Y (edgeCoord j ε ζ), (edgeCoord j ε ζ).2)) := by
    filter_upwards [(continuous_edgeCoord j).continuousAt.eventually
      (hV.mem_nhds ((edgeCoord_edgeMap j x).symm ▸ hx))] with ζ hζ
    rw [← hγ _ hζ, edgeMap_edgeCoord]
  let e' : ℂ →L[ℝ] ℝ × ℝ := imCLM.prod (zeroSign j • reCLM)
  have h2 : HasFDerivAt (edgeCoord j ε) e' (edgeMap j ε x) :=
    imCLM.hasFDerivAt.prodMk (((reCLM.hasFDerivAt.sub_const _).const_mul _).sub_const _)
  have h3 : HasFDerivAt (fun ζ => Y (edgeCoord j ε ζ)) (fderiv ℝ Y x ∘L e') (edgeMap j ε x) :=
    HasFDerivAt.comp _ (by
      rw [edgeCoord_edgeMap]
      exact ((hY.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt) h2
  have h4 (u : ℂ) : (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) γ (edgeMap j ε x) u :
      ℝ × EuclideanSpace ℝ (Fin 3)) =
        ((e' u).1, N.pageVector j (Y x, x.2) (fderiv ℝ Y x (e' u), (e' u).2)) := by
    have h5 : HasFDerivAt (fun ζ => (Y (edgeCoord j ε ζ), (edgeCoord j ε ζ).2))
        ((fderiv ℝ Y x ∘L e').prod (.snd ℝ ℝ ℝ ∘L e')) (edgeMap j ε x) :=
      h3.prodMk h2.snd
    have h6 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j)
        (Y (edgeCoord j ε (edgeMap j ε x)), (edgeCoord j ε (edgeMap j ε x)).2)
          (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (Y x, x.2)) := by
      rw [edgeCoord_edgeMap]
      exact ((hl x hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have h7 := HasMFDerivAt.comp (f := fun ζ => (Y (edgeCoord j ε ζ), (edgeCoord j ε ζ).2))
      (edgeMap j ε x) h6 h5.hasMFDerivAt
    rw [((h2.fst.hasMFDerivAt.prodMk h7).congr_of_eventuallyEq h1).mfderiv]
    rfl
  have h5 : e' 1 = (0, zeroSign j) := by simp [e']
  have h6 : e' I = (1, 0) := by simp [e']
  have h7 : N.pageVector j (Y x, x.2) (fderiv ℝ Y x (0, zeroSign j), zeroSign j) =
      zeroSign j • N.pageVector j (Y x, x.2) (fderiv ℝ Y x (0, 1), 1) := by
    have h8 : ((0, zeroSign j) : ℝ × ℝ) = (zeroSign j : ℝ) • (0, 1) := by simp
    refine (congrArg _ ?_).trans (map_smul (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (Y x, x.2))
      (zeroSign j : ℝ) (fderiv ℝ Y x (0, 1), (1 : ℝ)))
    rw [h8, map_smul, Prod.smul_mk, smul_eq_mul, mul_one]
  simp only [h4, h5, h6, hγ x hx, h7]
  rw [θ.apply_congr E.isFrame N.isFrame (p := (x.1, N.pageLine j (Y x, x.2))) (hE x hx),
    ← apply_smul_left]
  simp

/-- **Without zeros the current vanishes** at forms with support off the handles. -/
theorem IsFieldSequence.apply_eq_zero [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (h : IsFieldSequence F A' ε D Q) (hA : IsClosed A) (hFA : F.handles ⊆ A)
    {G : ℝ → M → Fin 3 → ℝ} {l : Filter ℕ} [l.NeBot]
    {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hτ : ∀ᶠ n in l, ∀ p : ℝ × M, p.2 ∉ A → τ n p = Q.form n p)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hΛ : TendsToCurrent e G l τ Λ) {θ : PathForm M}
    (hθ : θ.IsTest) (hc : ∃ c > 0, ∀ t y, G t y ⬝ᵥ G t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0)
    (hθA : ∀ p ∈ θ.closedSupport, p.2 ∉ A)
    (hs : ∀ᶠ n in l, ∀ p ∈ θ.closedSupport, p ∉ Q.smallSet n) : Λ θ = 0 := by
  refine tendsto_nhds_unique (hΛ θ hθ hc) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hτ, hs] with n h2 h3
  refine (integral_eq_zero_of_ae (.of_forall fun p => ?_)).symm
  by_cases hp : p ∈ θ.closedSupport
  · have h4 : τ n p = 0 := by
      rw [h2 p (hθA p hp)]
      refine (Q.isWindingForm n).eq_zero_of_eventually (Q.contMDiff_direction_field n)
        (Q.direction_field_self n) (Q.field n).contMDiff
        ((h.isPathOn n 1).isPathAt 0 (by simp) _ (h.tubeMap_notMem (q := 0) (by
          simpa using F.short.radius_pos))).smooth ?_ (h3 p hp)
      rw [h.field_eq]
      exact eventually_of_mem (hA.isOpen_compl.mem_nhds (hθA p hp)) fun y hy =>
        F.dotProduct_self y fun h1 => hy (hFA h1)
    simp [PathForm.wedge, PathForm.ofForm, h4]
  · exact PathForm.wedge_eq_zero _ hp

/-- **Without zeros the current vanishes** off the handles. -/
theorem IsFieldSequence.vanishesOn [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (h : IsFieldSequence F A' ε D Q) (hA : IsClosed A) (hFA : F.handles ⊆ A)
    {G : ℝ → M → Fin 3 → ℝ} {l : Filter ℕ} [l.NeBot]
    {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hτ : ∀ᶠ n in l, ∀ p : ℝ × M, p.2 ∉ A → τ n p = Q.form n p) (hl : l ≤ atTop)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hΛ : TendsToCurrent e G l τ Λ) {V : Set (ℝ × M)}
    (hV : ∀ p ∈ V, p.2 ∉ A ∧ ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ Q.smallSet q.1) :
    VanishesOn G Λ V := by
  intro θ hθ hs hc
  refine h.apply_eq_zero hA hFA hτ hΛ hθ hc (fun p hp => (hV p (hs hp)).1) (hl ?_)
  have h2 : {q : ℕ × ℝ × M | q.2 ∉ Q.smallSet q.1} ∈ atTop ×ˢ 𝓝ˢ θ.closedSupport :=
    hθ.isCompact_closedSupport.mem_prod_nhdsSet_of_forall fun p hp => (hV p (hs hp)).2
  obtain ⟨u, hu, v, hv, h3⟩ := mem_prod_iff.1 h2
  filter_upwards [hu] with n hn p hp
  have h4 : (n, p) ∈ u ×ˢ v := ⟨hn, subset_of_mem_nhdsSet hv hp⟩
  simpa only [mem_ofPred_eq] using h3 h4

/-- A set over which the functional vanishes may be added if the surfaces do not meet it. -/
theorem AlignedField.IsPageCurrent.union [T2Space M] [CompactSpace M]
    {N : AlignedField F A H P ν ε δ μ B} {O : Set M} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (h : N.IsPageCurrent δ₁ ℓ O Y Λ) {W : Set M} (hW : IsOpen W) {G : ℝ → M → Fin 3 → ℝ}
    (hG : ∃ c > 0, ∀ t, ∀ x ∈ W, c ≤ G t x ⬝ᵥ G t x) (hΛ : VanishesOn G Λ (univ ×ˢ W))
    (hY : ∀ j s, ∀ t ∈ Ioo (-ℓ) 0, N.pageLine j (Y j (s, t), t) ∉ W) :
    N.IsPageCurrent δ₁ ℓ (O ∪ W) Y Λ := by
  refine ⟨h.isOpen.union hW, fun j z t hz ht => .inl (h.pageLine_mem j z t hz ht), h.contMDiffAt,
    h.contDiffOn, h.abs_im_lt, h.fderiv_apply, fun θ hθ hs => ?_⟩
  obtain ⟨θ₁, θ₂, rfl, hθ₁, hθ₂, hs₁, hs₂⟩ := exists_eq_add hθ h.isOpen hW hs
  obtain ⟨c, hc, hG⟩ := hG
  have h1 : Λ θ₂ = 0 := hΛ θ₂ hθ₂ hs₂ ⟨c, hc, fun t y hy =>
    PathForm.eq_zero_of_notMem_closedSupport (p := (t, y)) fun h1 => hy.not_ge (hG t y (hs₂ h1).2)⟩
  rw [map_add, h1, add_zero, h.apply_eq θ₁ hθ₁ hs₁]
  refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun
    (MeasurableSet.univ.prod measurableSet_Ioo) fun x hx => ?_
  obtain ⟨h2, h3⟩ := PathForm.eq_zero_of_notMem_closedSupport
    (p := (x.1, N.pageLine j (Y j x, x.2))) fun h2 => hY j x.1 x.2 hx.2 (hs₂ h2).2
  simp only at h2 h3
  simp only [PathForm.apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, h2, h3, add_zero]

variable (hε : 0 < ε) (hℓ : 0 < ℓ) (hεℓ : ε + ℓ ≤ 1 / 2)
  (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₁ (P j))
  (hPd : ∀ i j, i ≠ j → (zeroSign i : ℝ) = zeroSign j →
    Disjoint (P i '' {z | |z.im| < δ₁}) (P j '' {z | |z.im| < δ₁}))
  (hPc : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → P j z ∉ c.symm '' closedBall 0 1)

include hε hℓ hεℓ hPc

private theorem page_mem_source (F : PlugField o ι a b c thin T L) {j : Fin g ⊕ Fin g} {ζ : ℂ}
    (hζ : (edgeCoord j ε ζ).2 ∈ Ioo (-ℓ) 0) {z : ℂ} (hz : |z.im| < δ₁) :
    P j z ≠ c.symm 0 ∧ (P j z, 2 - ζ.re) ∈ F.page.source ∧ 2 - ζ.re ∈ Ioo (1 + ε) (2 - ε) := by
  have h1 := (re_mem_Ioo j hℓ hεℓ hζ).1
  have h2 : P j z ≠ c.symm 0 := fun h => hPc j z hz ⟨0, by simp, h.symm⟩
  exact ⟨h2, F.mem_page_source_of_mem_Ioo h2 ⟨by linarith [h1.2], by linarith [h1.1]⟩,
    by linarith [h1.2], by linarith [h1.1]⟩

include hP

/-- The lines near the edges are smooth. -/
private theorem contMDiffAt_pageLine (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    {z : ℂ} (hz : |z.im| < δ₁) {t : ℝ} (ht : t ∈ Ioo (-ℓ) 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.pageLine j) (z, t) := by
  have h1 : (edgeCoord j ε (edgeMap j ε (0, t))).2 ∈ Ioo (-ℓ) 0 := by rwa [edgeCoord_edgeMap]
  have h2 := (page_mem_source hε hℓ hεℓ hPc F h1 hz).2.1
  have h3 : (2 - (edgeMap j ε (0, t)).re) = 3 / 2 - zeroSign j * (1 / 2 - ε + t) := by
    simp only [edgeMap]
    ring
  rw [h3] at h2
  have h4 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z :=
    (hP j).contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hz)
  have h5 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℂ × ℝ => (P j p.1, 3 / 2 - zeroSign j * (1 / 2 - ε + p.2))) (z, t) := by
    refine (ContMDiffAt.comp (z, t) h4 contDiff_fst.contMDiff.contMDiffAt).prodMk ?_
    exact ContDiffAt.contMDiffAt (by fun_prop)
  exact (F.isSmoothChart_page.contMDiffOn.contMDiffAt
    (F.page.open_source.mem_nhds h2)).comp (z, t) h5

/-- The lines near the edges fill an open set. -/
private theorem isOpen_lines [RiemannSurface S] (N : AlignedField F A H P ν ε δ μ B) :
    IsOpen {x | ∃ j z t, |z.im| < δ₁ ∧ t ∈ Ioo (-ℓ) 0 ∧ N.pageLine j (z, t) = x} := by
  let V (j : Fin g ⊕ Fin g) : Set (S × ℝ) :=
    (P j '' {z | |z.im| < δ₁}) ×ˢ {r | (edgeCoord j ε (2 - r : ℝ)).2 ∈ Ioo (-ℓ) 0}
  have h1 : {x | ∃ j z t, |z.im| < δ₁ ∧ t ∈ Ioo (-ℓ) 0 ∧ N.pageLine j (z, t) = x} =
      ⋃ j, F.page '' V j := by
    ext x
    simp only [mem_iUnion]
    refine exists_congr fun j => ⟨?_, ?_⟩
    · rintro ⟨z, t, hz, ht, rfl⟩
      refine ⟨(P j z, 3 / 2 - zeroSign j * (1 / 2 - ε + t)), ⟨⟨z, hz, rfl⟩, ?_⟩, rfl⟩
      have h2 : ((2 - (3 / 2 - zeroSign j * (1 / 2 - ε + t)) : ℝ) : ℂ) = edgeMap j ε (0, t) := by
        refine Complex.ext ?_ rfl
        simp only [edgeMap, ofReal_re]
        ring
      rw [mem_ofPred_eq, h2, edgeCoord_edgeMap]
      exact ht
    · rintro ⟨⟨_, r⟩, ⟨⟨z, hz, rfl⟩, hr⟩, rfl⟩
      refine ⟨z, _, hz, hr, congrArg F.page (Prod.ext rfl ?_)⟩
      have h2 := congrArg Complex.re (edgeMap_edgeCoord (ε := ε) j (2 - r : ℝ))
      simp only [edgeMap, ofReal_re] at h2
      change 3 / 2 - zeroSign j * (1 / 2 - ε + (edgeCoord j ε (2 - r : ℝ)).2) = r
      linarith
  rw [h1]
  refine isOpen_iUnion fun j => F.page.isOpen_image_of_subset_source ((hP j).isOpen_image.prod
    (isOpen_Ioo.preimage (continuous_snd.comp ((continuous_edgeCoord j).comp (by fun_prop))))) ?_
  rintro ⟨_, r⟩ ⟨⟨z, hz, rfl⟩, hr⟩
  have h2 := (page_mem_source hε hℓ hεℓ hPc F hr hz).2.1
  simpa using h2

include hPd

open Classical in
/-- The two-forms of the zeros tend to the surfaces near the edges. -/
private theorem tendsto_pages [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannSurface S] [Nonempty S] (N : AlignedField F A H P ν ε δ μ B)
    (h : IsFieldSequence F A' ε D Q) (hA : A ⊆ A') (hL : HasFieldLimit Q F ε K B' E)
    (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧ ∀ p ≠ c.symm 0, K ζ p = (points (U ζ)).count p)
    (hY : ∀ j, ContDiffOn ℝ ∞ (Y j) (univ ×ˢ Ioo (-ℓ) 0) ∧ ∀ s, ∀ t ∈ Ioo (-ℓ) 0,
      |(Y j (s, t)).im| < δ₁)
    (hUY : ∀ s, ∀ t ∈ Ioo (-ℓ) 0,
      (U ⟨1 - ε + t, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, t))) ∧
        U ⟨ε - t, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, t)))
    {θ : PathForm M} (hθ : θ.IsTest) (hs : θ.closedSupport ⊆ univ ×ˢ
      {x | ∃ j z t, |z.im| < δ₁ ∧ t ∈ Ioo (-ℓ) 0 ∧ N.pageLine j (z, t) = x}) :
    Tendsto (fun n => ∫ p : ℝ × M, θ.wedge (.ofForm F.frame (Q.form n)) p.1 p.2
      ∂(volume.prod (frameVolume F.frame))) atTop (𝓝 (∑ j, ∫ x in univ ×ˢ Ioo (-ℓ) 0,
        zeroSign j * θ.apply N.isFrame (x.1, N.pageLine j (Y j x, x.2))
          (0, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1))
            (1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0)))) := by
  let Ω : Set (ℂ × S) := {q | ∃ j, (edgeCoord j ε q.1).2 ∈ Ioo (-ℓ) 0 ∧
    ∃ z : ℂ, |z.im| < δ₁ ∧ P j z = q.2}
  let y (j : Fin g ⊕ Fin g) (ζ : ℂ) : S :=
    if (edgeCoord j ε ζ).2 ∈ Ioo (-ℓ) 0 then P j (Y j (edgeCoord j ε ζ)) else c.symm 0
  have hΩp (q : ℂ × S) (hq : q ∈ Ω) : q.2 ≠ c.symm 0 ∧ (q.2, 2 - q.1.re) ∈ F.page.source ∧
      2 - q.1.re ∈ Ioo (1 + ε) (2 - ε) := by
    obtain ⟨j, h1, z, hz, h2⟩ := hq
    exact h2 ▸ page_mem_source hε hℓ hεℓ hPc F h1 hz
  have hΩA (q : ℂ × S) (hq : q ∈ Ω) : (F.pageMap q).2 ∉ A' :=
    (h.isProductAt _ (hΩp q hq).2.1 (hΩp q hq).2.2).1
  have hO (j) : IsOpen (P j '' {z | |z.im| < δ₁}) := (hP j).isOpen_image
  have hΩ : IsOpen Ω := by
    have h1 : Ω = ⋃ j, {q : ℂ × S | (edgeCoord j ε q.1).2 ∈ Ioo (-ℓ) 0} ∩
        Prod.snd ⁻¹' (P j '' {z | |z.im| < δ₁}) := by
      ext q
      simp [Ω]
    rw [h1]
    exact isOpen_iUnion fun j => (isOpen_Ioo.preimage (continuous_snd.comp
      ((continuous_edgeCoord j).comp continuous_fst))).inter ((hO j).preimage continuous_snd)
  have hinj : InjOn F.pageMap Ω := fun q hq q' hq' h1 => by
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (F.page.injOn (hΩp q hq).2.1 (hΩp q' hq').2.1 h3)
    have h6 : q.1.im - F.height q.2 = q'.1.im - F.height q'.2 := h2
    rw [show q.2 = q'.2 from h4] at h6
    exact Prod.ext (Complex.ext (sub_right_injective h5) (sub_left_injective h6)) h4
  have hya {j} {ζ : ℂ} (hζ : (edgeCoord j ε ζ).2 ∈ Ioo (-ℓ) 0) :
      y j ζ = P j (Y j (edgeCoord j ε ζ)) := if_pos hζ
  have hyΩ (j) (ζ : ℂ) : (ζ, y j ζ) ∈ Ω ↔ (edgeCoord j ε ζ).2 ∈ Ioo (-ℓ) 0 := by
    refine ⟨fun h1 => by_contra fun h2 => (hΩp _ h1).1 (if_neg h2), fun h1 => ?_⟩
    exact ⟨j, h1, _, (hY j).2 _ _ h1, (hya h1).symm⟩
  have hsideEq {i j : Fin g ⊕ Fin g} (hij : (zeroSign i : ℝ) = zeroSign j) :
      edgeCoord i ε = edgeCoord j ε := by
    unfold edgeCoord
    rw [hij]
  have h1 := PathSequence.tendsto_wedge (P := Q) (Φ := F.pageMap) (N := K) (y := y) (D := D) hΩ hinj
    (fun q hq => h.isBoxAt_pageMap (hΩp q hq).2.1 (hΩp q hq).2.2)
    (fun q hq => h.isSteadyAt (hΩA q hq)) (fun q hq => h.isBoundedAt _ (hΩA q hq))
    (fun q hq => hL.page q (hΩp q hq).1 ⟨by linarith [(hΩp q hq).2.2.2], by
      linarith [(hΩp q hq).2.2.1]⟩)
    (fun j ζ hζ => ?_) (fun i j ζ hi hij => ?_) (fun q hq => ?_) h.field_eq hθ (fun p hp => ?_)
  · have h2 : (∑ j, ∫ ζ in {ζ | (ζ, y j ζ) ∈ Ω},
        let A : ℂ → ℝ × EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun ζ => F.pageMap (ζ, y j ζ)) ζ
        θ.apply F.isFrame (F.pageMap (ζ, y j ζ)) (A 1) (A I)) =
          ∑ j, ∫ x in univ ×ˢ Ioo (-ℓ) 0,
            zeroSign j * θ.apply N.isFrame (x.1, N.pageLine j (Y j x, x.2))
              (0, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1))
                (1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 (x : ℝ × ℝ) (hx : x ∈ univ ×ˢ Ioo (-ℓ) 0) :
          F.pageMap (edgeMap j ε x, y j (edgeMap j ε x)) = (x.1, N.pageLine j (Y j x, x.2)) := by
        have h4 := hya (j := j) (ζ := edgeMap j ε x) (by rw [edgeCoord_edgeMap]; exact hx.2)
        rw [edgeCoord_edgeMap] at h4
        rw [h4, pageMap_edgeMap N j (hPc j _ ((hY j).2 _ _ hx.2))]
      refine setIntegral_edgeMap N j (isOpen_univ.prod isOpen_Ioo) (hY j).1
        (fun x hx => contMDiffAt_pageLine hε hℓ hεℓ hP hPc N j ((hY j).2 _ _ hx.2) hx.2) h3
        (fun x hx k => (N.frame_eq _ (fun h4 => ?_) k).symm) θ ?_
      · have h5 := hΩA (edgeMap j ε x, y j (edgeMap j ε x)) ((hyΩ _ _).2 (by
          rw [edgeCoord_edgeMap]
          exact hx.2))
        rw [h3 x hx] at h5
        exact h5 (hA h4)
      · ext x
        simp only [mem_preimage, mem_ofPred_eq, hyΩ, edgeCoord_edgeMap, mem_prod, mem_univ,
          true_and]
    rwa [h2] at h1
  · have h2 := (hyΩ j ζ).1 hζ
    obtain ⟨f, hf, hfj, hfU⟩ := exists_side hUY j
    obtain ⟨i, hi⟩ := (hfj j).1 rfl
    obtain ⟨π, hπ⟩ := exists_contMDiffAt_points (W := fun i => P (f i) '' {z | |z.im| < δ₁})
      (fun i => hO _) fun i i' hii' => hPd _ _ (hf.ne hii')
        (((hfj _).2 ⟨i, rfl⟩).trans ((hfj _).2 ⟨i', rfl⟩).symm)
    have h3 (ζ' : ℂ) (h3 : (edgeCoord j ε ζ').2 ∈ Ioo (-ℓ) 0) :=
      hπ (fun i => P (f i) (Y (f i) (edgeCoord j ε ζ'))) fun i _ =>
        mem_image_of_mem _ ((hY (f i)).2 _ _ h3)
    have h4 : y j =ᶠ[𝓝 ζ] fun ζ' => π (U ζ') i := by
      filter_upwards [(continuous_snd.comp (continuous_edgeCoord j)).continuousAt.eventually
        (isOpen_Ioo.mem_nhds h2)] with ζ' h4
      rw [hfU ζ' h4, (h3 ζ' h4).1, hya h4]
      simp only [hi]
    have h5 := (h3 ζ h2).2 i
    rw [← hfU ζ h2] at h5
    exact ((h5.comp ζ (hU ζ (re_mem_Ioo j hℓ hεℓ h2).1).1).mdifferentiableAt
      (by simp)).congr_of_eventuallyEq h4
  · by_contra h2
    have h3 := (hyΩ i ζ).1 hi
    have h4 := (hyΩ j ζ).1 (hij ▸ hi)
    rw [hya h3, hya h4] at hij
    exact (hPd i j h2 ((re_mem_Ioo j hℓ hεℓ h4).2 i h3)).notMem_of_mem_left
      ⟨_, (hY i).2 _ _ h3, rfl⟩ ⟨_, (hY j).2 _ _ h4, hij.symm⟩
  · obtain ⟨j, h2, z, hz, h3⟩ := id hq
    obtain ⟨f, hf, hfj, hfU⟩ := exists_side hUY j
    have h4 : Function.Injective fun i => P (f i) (Y (f i) (edgeCoord j ε q.1)) := by
      intro i i' h4
      by_contra hii'
      exact (hPd _ _ (hf.ne hii')
        (((hfj _).2 ⟨i, rfl⟩).trans ((hfj _).2 ⟨i', rfl⟩).symm)).notMem_of_mem_left
          ⟨_, (hY (f i)).2 _ _ h2, rfl⟩ ⟨_, (hY (f i')).2 _ _ h2, h4.symm⟩
    have h5 : q.2 ∈ range (fun i => P (f i) (Y (f i) (edgeCoord j ε q.1))) ↔
        ∃ i, y i q.1 = q.2 := by
      constructor
      · rintro ⟨i, hi⟩
        have h6 := hsideEq ((hfj (f i)).2 ⟨i, rfl⟩)
        refine ⟨f i, (hya ?_).trans ?_⟩
        · rwa [h6]
        · rw [h6]
          exact hi
      · rintro ⟨i', hi'⟩
        have h6 := (hyΩ i' q.1).1 (hi' ▸ hq)
        have h7 := (re_mem_Ioo j hℓ hεℓ h2).2 i' h6
        obtain ⟨i, rfl⟩ := (hfj i').1 h7
        exact ⟨i, by rw [← hi', hya h6, hsideEq h7]⟩
    rw [(hU _ (re_mem_Ioo j hℓ hεℓ h2).1).2 _ (hΩp q hq).1, hfU _ h2, count_points_mk h4]
    refine ⟨fun h6 => ?_, fun h6 => ?_⟩
    · rw [if_pos (h5.2 h6), Nat.cast_one]
    · rw [if_neg fun h7 => (h5.1 h7).elim h6, Nat.cast_zero]
  · obtain ⟨-, j, z, t, hz, ht, hp⟩ := hs hp
    refine ⟨(edgeMap j ε (p.1, t), P j z), ⟨j, ?_, z, hz, rfl⟩, ?_⟩
    · rwa [edgeCoord_edgeMap]
    · rw [pageMap_edgeMap N j (hPc j z hz), hp]

open Classical in
/-- **The current is a sum of pages** near their edges. -/
theorem HasFieldLimit.isPageCurrent [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannSurface S] [Nonempty S] {N : AlignedField F A H P ν ε δ μ B}
    (hL : HasFieldLimit Q F ε K B' E) (h : IsFieldSequence F A' ε D Q) (hA : IsClosed A)
    (hFA : F.handles ⊆ A) (hAA : A ⊆ A')
    (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧ ∀ p ≠ c.symm 0, K ζ p = (points (U ζ)).count p)
    (hY : ∀ j, ContDiffOn ℝ ∞ (Y j) (univ ×ˢ Ioo (-ℓ) 0) ∧ ∀ s, ∀ t ∈ Ioo (-ℓ) 0,
      |(Y j (s, t)).im| < δ₁ ∧ fderiv ℝ (Y j) (s, t) (1, 0) =
        zeroSign j * quarterTurn (ν j (Y j (s, t), 0)) (fderiv ℝ (Y j) (s, t) (0, 1)))
    (hUY : ∀ s, ∀ t ∈ Ioo (-ℓ) 0,
      (U ⟨1 - ε + t, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, t))) ∧
        U ⟨ε - t, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, t)))
    {G : ℝ → M → Fin 3 → ℝ} {l : Filter ℕ} [l.NeBot]
    {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hτ : ∀ᶠ n in l, ∀ p : ℝ × M, p.2 ∉ A → τ n p = Q.form n p) (hl : l ≤ atTop)
    (hG : ∀ t, ∀ x ∉ A, G t x ⬝ᵥ G t x = 1) (hΛ : TendsToCurrent N.frame G l τ Λ) {W : Set M}
    (hW : IsOpen W)
    (hWQ : ∀ x ∈ W, x ∉ A ∧ ∀ t, ∀ᶠ q in atTop ×ˢ 𝓝 (t, x), q.2 ∉ Q.smallSet q.1) :
    N.IsPageCurrent δ₁ ℓ ({x | ∃ j z t, |z.im| < δ₁ ∧ t ∈ Ioo (-ℓ) 0 ∧ N.pageLine j (z, t) = x} ∪ W)
      Y Λ := by
  -- points of the pages
  have hOA (x : M)
      (hx : ∃ j z t, |z.im| < δ₁ ∧ t ∈ Ioo (-ℓ) 0 ∧ N.pageLine j (z, t) = x) : x ∉ A' := by
    obtain ⟨j, z, t, hz, ht, rfl⟩ := hx
    have h1 := page_mem_source hε hℓ hεℓ hPc F (ζ := edgeMap j ε (0, t))
      (by rwa [edgeCoord_edgeMap]) hz
    have h2 := (h.isProductAt _ h1.2.1 h1.2.2).1
    rwa [show F.page (P j z, 2 - (edgeMap j ε (0, t)).re) = N.pageLine j (z, t) from
      congrArg Prod.snd (pageMap_edgeMap N j (hPc j z hz) (0, t))] at h2
  refine .union ⟨isOpen_lines hε hℓ hεℓ hP hPc N, fun j z t hz ht => ⟨j, z, t, hz, ht, rfl⟩,
    fun j z t hz ht => contMDiffAt_pageLine hε hℓ hεℓ hP hPc N j hz ht, fun j => (hY j).1,
    fun j s t ht => ((hY j).2 s t ht).1, fun j s t ht => ((hY j).2 s t ht).2, fun θ hθ hs => ?_⟩
      hW ⟨1, one_pos, fun t x hx => (hG t x (hWQ x hx).1).ge⟩ (h.vanishesOn hA hFA hτ hl hΛ
        fun p hp => ⟨(hWQ p.2 hp.2).1, (hWQ p.2 hp.2).2 p.1⟩) fun j s t ht hW => ?_
  · have h1 := (tendsto_pages hε hℓ hεℓ hP hPd hPc N h hAA hL hU
      (fun j => ⟨(hY j).1, fun s t ht => ((hY j).2 s t ht).1⟩) hUY hθ hs).mono_left hl
    refine tendsto_nhds_unique (hΛ θ hθ ⟨1, one_pos, fun t y hy =>
      PathForm.eq_zero_of_notMem_closedSupport (p := (t, y)) fun h2 =>
        hy.ne (hG t y fun h3 => hOA y (hs h2).2 (hAA h3))⟩) (h1.congr' ?_)
    filter_upwards [hτ] with n hn
    exact (PathForm.integral_wedge_congr N.isFrame F.isFrame hA.isOpen_compl
      (fun x hx k => N.frame_eq x hx k) hn (hs.trans (prod_mono_right fun x hx h2 =>
        hOA x hx (hAA h2)))).symm
  · have hYt := ((hY j).2 s t ht).1
    have h1 : (edgeCoord j ε (edgeMap j ε (s, t))).2 ∈ Ioo (-ℓ) 0 := by rwa [edgeCoord_edgeMap]
    have h2 := page_mem_source hε hℓ hεℓ hPc F h1 hYt
    have h3 := pageMap_edgeMap N j (hPc j _ hYt) (s, t)
    have h4 := (hL.page (edgeMap j ε (s, t), P j (Y j (s, t))) h2.1 ⟨by linarith [h2.2.2.2], by
      linarith [h2.2.2.1]⟩).eq_zero_iff (D := D) (by
        rw [h3]
        exact h.isSteadyAt (hOA _ ⟨j, _, _, hYt, ht, rfl⟩))
          (h.isBoxAt_pageMap h2.2.1 h2.2.2).map_nhds
    rw [h3] at h4
    have h5 := h4.2 ((hWQ _ hW).2 s)
    obtain ⟨f, -, hfj, hfU⟩ := exists_side hUY j
    obtain ⟨i, hi⟩ := (hfj j).1 rfl
    rw [(hU _ (re_mem_Ioo j hℓ hεℓ h1).1).2 _ h2.1, Nat.cast_eq_zero, Multiset.count_eq_zero,
      hfU _ h1, edgeCoord_edgeMap] at h5
    exact h5 (mem_points_mk.2 ⟨i, by rw [hi]⟩)

end SeibergWitten.HeegaardPlug
