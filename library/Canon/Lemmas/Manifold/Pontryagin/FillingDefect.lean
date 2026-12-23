/-
The defect of tangent data on a filling depends on the data near the boundary alone.
-/
import Canon.Lemmas.Manifold.Pontryagin.SideIntegral
import Canon.Lemmas.Manifold.SignatureDiffeomorph

/-!
# The defect of tangent data on a filling

Let a closed three-manifold bound two compact oriented four-manifolds with tangent data which agree
along the collars near the boundary, where the form vanishes.  Then three times the signature minus
the integral of the Pontryagin form is the same for both.  The data near the boundary, turned
round, continue over the second manifold, and with this continuation the data on the first, and
those on the second, give data on the closed manifolds glued from the first and the second, and from
two copies of the second; Hirzebruch's formula for these two gives the claim.  The formula is a
hypothesis here, with the vector spaces in which a framing of the boundary gives data.

## Main results

* `Manifold.TangentData.exists_integral_double_eq_sub`: the integral over a double.
* `Manifold.TangentData.integral_form_eq_three_mul_of_isSignature`: Hirzebruch's formula over any
  model and for data in any vector space.
* `Manifold.TangentData.three_mul_signature_sub_integral_form_eq`: the independence of the filling.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module TopologicalSpace
open BordismPresentation.Signature (Filling IsInterior exists_isInterior)

noncomputable section

namespace Manifold.TangentData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Orientation I P} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E)] [BorelSpace (EuclideanSpace ℝ (Fin 1) × E)]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H' P'] [IsManifold I' ∞ P']
  {o' : Orientation I' P'}
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E')] [BorelSpace (EuclideanSpace ℝ (Fin 1) × E')]

section Double

variable {Y : BordismB.ClosedOrientedManifold 3} [Nonempty Y.carrier] {e : Y.carrier → P}
  {e' : Y.carrier → P'} {W : BordismB.Bounding I P o} {W' : BordismB.Bounding I' P' o'}
  {A B : Filling Y} {j : A.carrier → W.carrier} {j' : B.carrier → W'.carrier}

omit [Nonempty Y.carrier] in
/-- The end of a filling, flipped, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endMap_flip (B : Filling Y) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (B.endMap ∘ Filling.flip) := fun q =>
  IsLocalDiffeomorphAt.comp (𝓡 4) _ (Filling.isLocalDiffeomorph_flip q)
    (B.isLocalDiffeomorph_endMap _)

open scoped Classical in
/-- **The Pontryagin integral of a double.**  Data on two bounding manifolds which agree along the
ends, the time of one being turned round, at the times between `a` and `b`, give data on the double
of their interiors; when the form vanishes at these times, its integral is the difference of the
integrals of the two forms cut off at the time `c`. -/
theorem exists_integral_double_eq_sub [FiniteDimensional ℝ F] (he : Surjective e)
    (he' : Surjective e') (hA : IsInterior W univ e A j) (hB : IsInterior W' univ e' B j')
    (D : TangentData ((𝓡∂ 1).prod I) W.carrier F)
    (D' : TangentData ((𝓡∂ 1).prod I') W'.carrier F)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (h : ∀ q : ℝ × Y.carrier, a < q.1 → q.1 < b →
      ((D.comap hA.isLocalDiffeomorph).comap A.isLocalDiffeomorph_endMap).AgreeAt
        ((D'.comap hB.isLocalDiffeomorph).comap (isLocalDiffeomorph_endMap_flip B)) q)
    (h0 : ∀ p : EuclideanHalfSpace 1 × P, Real.exp (-b) < p.1.1 0 → p.1.1 0 < Real.exp (-a) →
      D.form (W.collar p) = 0) :
    ∃ D₁ : TangentData (𝓡 4) (A.double B).carrier F,
      integral (𝓡 4) (A.double B).orientation D₁.form =
        integral ((𝓡∂ 1).prod I) W.orientation
            ((W.collar '' {p | p.1.1 0 < Real.exp (-c)})ᶜ.piecewise D.form 0) -
          integral ((𝓡∂ 1).prod I') W'.orientation
            ((W'.collar '' {p | p.1.1 0 < Real.exp c})ᶜ.piecewise D'.form 0) := by
  set G := A.doubleGluing B
  let ιA : A.carrier → (A.double B).carrier := G.inl
  let ιB : B.carrier → (A.double B).carrier := G.inr
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ιA := A.isLocalDiffeomorph_inl_double B
  have hr : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ιB := A.isLocalDiffeomorph_inr_double B
  have hend : ∀ t y, ιA (A.endMap (t, y)) = ιB (B.endMap (-t, y)) := fun t y =>
    (A.inr_endMap B t y).symm
  -- the double is covered by the parts up to any two times which overlap
  have hcov : ∀ (x : (A.double B).carrier) (s t : ℝ), s ≤ t →
      x ∈ ιA '' (A.endMap '' {q | t < q.1})ᶜ ∨ x ∈ ιB '' (B.endMap '' {q | -s < q.1})ᶜ := by
    intro x s t hst
    obtain ⟨z | z, rfl⟩ := G.surjective_proj x
    · by_cases hz : z ∈ A.endMap '' {q | t < q.1}
      · obtain ⟨⟨u, y⟩, hu, rfl⟩ := hz
        refine .inr ⟨B.endMap (-u, y), ?_, (hend u y).symm⟩
        rintro ⟨q, hq, hqu⟩
        obtain rfl := B.injective_endMap hqu
        linarith [show t < u from hu, show -s < -u from hq]
      · exact .inl ⟨z, hz, rfl⟩
    · by_cases hz : z ∈ B.endMap '' {q | -s < q.1}
      · obtain ⟨⟨u, y⟩, hu, rfl⟩ := hz
        refine .inl ⟨A.endMap (-u, y), ?_, (hend (-u) y).trans (by rw [neg_neg]; rfl)⟩
        rintro ⟨q, hq, hqu⟩
        obtain rfl := A.injective_endMap hqu
        linarith [show -s < u from hu, show t < -u from hq]
      · exact .inr ⟨z, hz, rfl⟩
  have hab : a < b := hac.trans hcb
  have hov : ∀ x ∈ (A.endMap '' {q | b ≤ q.1})ᶜ, ∀ z ∈ (B.endMap '' {q | -a ≤ q.1})ᶜ,
      ιA x = ιB z → ∃ q, A.endMap q = x ∧
        ((D.comap hA.isLocalDiffeomorph).comap A.isLocalDiffeomorph_endMap).AgreeAt
          ((D'.comap hB.isLocalDiffeomorph).comap (isLocalDiffeomorph_endMap_flip B)) q := by
    intro x hx z hz hxz
    obtain ⟨⟨⟨t, y⟩, rfl⟩, hσ⟩ := G.inl_eq_inr_iff.1 hxz
    obtain rfl : B.endMap (-t, y) = z := (A.flipMap_endMap B t y).symm.trans hσ
    exact ⟨(t, y), rfl, h _ (lt_of_not_ge fun ht => hz ⟨(-t, y), neg_le_neg ht, rfl⟩)
      (lt_of_not_ge fun ht => hx ⟨(t, y), ht, rfl⟩)⟩
  have hcov' : ιA '' (A.endMap '' {q | b ≤ q.1})ᶜ ∪ ιB '' (B.endMap '' {q | -a ≤ q.1})ᶜ = univ := by
    refine eq_univ_of_forall fun x => (hcov x c c le_rfl).imp ?_ ?_
    · exact fun hx => image_mono (compl_subset_compl.2 (image_mono fun q hq => hcb.trans_le hq)) hx
    · exact fun hx => image_mono (compl_subset_compl.2 (image_mono fun q hq =>
        (neg_lt_neg hac).trans_le hq)) hx
  obtain ⟨D₁, hD, hD'⟩ := TangentData.exists_glue (D.comap hA.isLocalDiffeomorph)
    (D'.comap hB.isLocalDiffeomorph) hl hr G.inl_injective G.inr_injective
    (A.isClosed_image_ge b).isOpen_compl (B.isClosed_image_ge (-a)).isOpen_compl hcov'
    A.isLocalDiffeomorph_endMap (isLocalDiffeomorph_endMap_flip B) (fun q => hend q.1 q.2) hov
  -- the form of the second data vanishes on the neck as well
  have h0' : ∀ p : EuclideanHalfSpace 1 × P', Real.exp (- -a) < p.1.1 0 →
      p.1.1 0 < Real.exp (- -b) → D'.form (W'.collar p) = 0 := by
    intro p hpa hpb
    rw [neg_neg] at hpa hpb
    obtain ⟨y, hy⟩ := he' p.2
    have hpos : 0 < p.1.1 0 := (Real.exp_pos a).trans hpa
    set t := Real.log (p.1.1 0)
    have hta : a < t := (Real.lt_log_iff_exp_lt hpos).2 hpa
    have htb : t < b := (Real.log_lt_iff_lt_exp hpos).2 hpb
    have hp : j' ((B.endMap ∘ Filling.flip) (t, y)) = W'.collar p := by
      refine (hB.apply_endMap (-t) y).trans (congrArg W'.collar (Prod.ext ?_ hy))
      rw [neg_neg, Real.exp_log hpos]
      exact halfLineMk_coord p.1
    rw [← hp, ← form_comap_eq_zero_iff hB.isLocalDiffeomorph,
      ← form_comap_eq_zero_iff (isLocalDiffeomorph_endMap_flip B)]
    have hopen : IsOpen {q : ℝ × Y.carrier | a < q.1 ∧ q.1 < b} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    rw [← form_eq_of_eventually_agreeAt (eventually_of_mem (hopen.mem_nhds ⟨hta, htb⟩)
      fun q hq => h q hq.1 hq.2), form_comap_eq_zero_iff, form_comap_eq_zero_iff, hA.apply_endMap]
    refine h0 _ ?_ ?_
    · show _ < halfLineCoord (halfLineMk (Real.exp (-t)))
      rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_exp.2 (neg_lt_neg htb)
    · show halfLineCoord (halfLineMk (Real.exp (-t))) < _
      rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_exp.2 (neg_lt_neg hta)
  obtain ⟨hs, hi⟩ := integral_side_eq he hA hl G.inl_injective hA.preserves
    (A.preserves_inl_double B) D D₁ hac hcb (fun x hx => hD x hx) h0
  obtain ⟨hs', hi'⟩ := integral_side_eq he' hB hr G.inr_injective
    (Orientation.preserves_neg_neg_iff.2 hB.preserves) (A.preserves_inr_double B) D' D₁
    (neg_lt_neg hcb) (neg_lt_neg hac) (fun x hx => hD' x hx) h0'
  set a₁ := (ιA '' (A.endMap '' {q | c < q.1})ᶜ).piecewise D₁.form 0
  set b₁ := (ιB '' (B.endMap '' {q | -c < q.1})ᶜ).piecewise D₁.form 0
  have hsplit : D₁.form = fun x => a₁ x + b₁ x := funext fun x => by
    by_cases hxa : x ∈ ιA '' (A.endMap '' {q | c < q.1})ᶜ
    · by_cases hxb : x ∈ ιB '' (B.endMap '' {q | -c < q.1})ᶜ
      · obtain ⟨z, hz, rfl⟩ := hxa
        obtain ⟨z', hz', hzz⟩ := hxb
        obtain ⟨⟨⟨t, y⟩, rfl⟩, hσ⟩ := G.inl_eq_inr_iff.1 hzz.symm
        obtain rfl : B.endMap (-t, y) = z' := (A.flipMap_endMap B t y).symm.trans hσ
        obtain rfl : t = c := le_antisymm (not_lt.1 fun ht => hz ⟨(t, y), ht, rfl⟩)
          (not_lt.1 fun ht => hz' ⟨(-t, y), neg_lt_neg ht, rfl⟩)
        have hzero : D₁.form (ιA (A.endMap (t, y))) = 0 := by
          rw [← form_comap_eq_zero_iff hl, form_eq_of_eventually_agreeAt (eventually_of_mem
            ((A.isClosed_image_ge b).isOpen_compl.mem_nhds ?_) hD), form_comap_eq_zero_iff,
            hA.apply_endMap]
          · refine h0 _ ?_ ?_
            · show _ < halfLineCoord (halfLineMk (Real.exp (-t)))
              rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_lt_exp.2 (neg_lt_neg hcb)
            · show halfLineCoord (halfLineMk (Real.exp (-t))) < _
              rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_lt_exp.2 (neg_lt_neg hac)
          · rintro ⟨q, hq, hqt⟩
            obtain rfl := A.injective_endMap hqt
            exact hcb.not_ge hq
        have ha0 : a₁ (ιA (A.endMap (t, y))) = 0 := by
          simp only [a₁, Set.piecewise, hzero]
          split_ifs <;> rfl
        have hb0 : b₁ (ιA (A.endMap (t, y))) = 0 := by
          simp only [b₁, Set.piecewise, hzero]
          split_ifs <;> rfl
        rw [hzero, ha0, hb0, add_zero]
      · simp only [a₁, b₁, piecewise_eq_of_mem _ _ _ hxa, piecewise_eq_of_notMem _ _ _ hxb]
        exact (add_zero _).symm
    · have hxb := (hcov x c c le_rfl).resolve_left hxa
      simp only [a₁, b₁, piecewise_eq_of_notMem _ _ _ hxa, piecewise_eq_of_mem _ _ _ hxb]
      exact (zero_add _).symm
  refine ⟨D₁, ?_⟩
  rw [hsplit, integral_add_of_continuousInCharts (𝓡 4) _ hs.continuousInCharts
    hs'.continuousInCharts finrank_euclideanSpace_fin.symm, hi, hi', neg_neg, sub_eq_add_neg]
  congr 1
  unfold integral
  split_ifs with h4
  · exact chartSum_neg_orientation ((𝓡∂ 1).prod I') W'.orientation _ h4 _ _ _ _
  · exact neg_zero.symm

end Double

omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E)]
  [BorelSpace (EuclideanSpace ℝ (Fin 1) × E)] [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E')]
  [BorelSpace (EuclideanSpace ℝ (Fin 1) × E')] in
/-- The collar of a bounding manifold, its boundary renamed by a diffeomorphism. -/
theorem isLocalDiffeomorph_collar_comp (W' : BordismB.Bounding I' P' o')
    (ψ : P ≃ₘ^∞⟮I, I'⟯ P') : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I') ∞
      fun p : EuclideanHalfSpace 1 × P => W'.collar (p.1, ψ p.2) := fun p =>
  (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap
    (ψ.isLocalDiffeomorph p.2)).comp _ _ (W'.isLocalDiffeomorph_collar (p.1, ψ p.2))

omit [FiniteDimensional ℝ E] [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E)]
  [BorelSpace (EuclideanSpace ℝ (Fin 1) × E)] in
/-- The boundary of a bounding manifold with a signature in dimension four has dimension three. -/
theorem finrank_eq_three_of_isSignature [FiniteDimensional ℝ E] {W : BordismB.Bounding I P o}
    {n : ℤ} (hn : IsSignature 1 W.orientation n) : finrank ℝ E = 3 := by
  obtain ⟨z, -, hz, -⟩ := hn
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = 2 * 1 + 2 * 1 := hz.1
  rw [finrank_prod, finrank_euclideanSpace_fin] at h
  omega

variable (hH : ∀ (n : ℕ) (V : BordismB.ClosedOrientedManifold 4)
  (D : TangentData (𝓡 4) V.carrier
    ((ℝ × EuclideanSpace ℝ (Fin 3)) × (Fin n → EuclideanSpace ℝ (Fin 4)))),
  integral (𝓡 4) V.orientation D.form = 3 * (BordismPresentation.Signature.signature V : ℝ))
include hH

/-- Hirzebruch's formula for data in any vector space. -/
theorem integral_form_eq_of_signatureFormula [FiniteDimensional ℝ F]
    (V : BordismB.ClosedOrientedManifold 4) (D : TangentData (𝓡 4) V.carrier F) :
    integral (𝓡 4) V.orientation D.form =
      3 * (BordismPresentation.Signature.signature V : ℝ) := by
  let e := (finBasis ℝ F).equivFunL
  let i : F →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) × (Fin (finrank ℝ F) → EuclideanSpace ℝ (Fin 4)) :=
    (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.pi fun j =>
      ((ContinuousLinearMap.proj j).comp e.toContinuousLinearMap).smulRight
        (EuclideanSpace.single 0 1))
  let p : (ℝ × EuclideanSpace ℝ (Fin 3)) × (Fin (finrank ℝ F) → EuclideanSpace ℝ (Fin 4)) →L[ℝ] F :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun j =>
      (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℝ _ _)))
  have h : ∀ u, p (i u) = u := fun u => by
    refine (congrArg e.symm (funext fun j => ?_)).trans (e.symm_apply_apply u)
    simp [i]
  rw [← D.form_enlarge i p h]
  exact hH _ V _

/-- **The defect of tangent data on a filling** depends on the data near the boundary alone, when
the form vanishes there; the boundary is not empty. -/
theorem three_mul_signature_sub_integral_form_eq_of_nonempty [FiniteDimensional ℝ F] [Nonempty P]
    {W : BordismB.Bounding I P o} {W' : BordismB.Bounding I' P' o'} (ψ : P ≃ₘ^∞⟮I, I'⟯ P')
    (hψ : o.Preserves o' ψ) {n n' : ℤ} (hn : IsSignature 1 W.orientation n)
    (hn' : IsSignature 1 W'.orientation n') (D : TangentData ((𝓡∂ 1).prod I) W.carrier F)
    (D' : TangentData ((𝓡∂ 1).prod I') W'.carrier F) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p : EuclideanHalfSpace 1 × P, p.1.1 0 < ε →
      (D.comap W.isLocalDiffeomorph_collar).AgreeAt
        (D'.comap (isLocalDiffeomorph_collar_comp W' ψ)) p)
    (h0 : ∀ p : EuclideanHalfSpace 1 × P, p.1.1 0 < ε → D.form (W.collar p) = 0) :
    3 * (n : ℝ) - integral ((𝓡∂ 1).prod I) W.orientation D.form =
      3 * (n' : ℝ) - integral ((𝓡∂ 1).prod I') W'.orientation D'.form := by
  classical
  have hE := finrank_eq_three_of_isSignature hn
  have := W.compactSpace_boundary
  have : T2Space P := BordismPresentation.Signature.t2Space_boundary W
  have : BoundarylessManifold I P := ⟨W.isInteriorPoint_boundary⟩
  obtain ⟨Y₀, _, _, _, oY, Φ, hΦ⟩ := exists_euclidean_oriented I hE P o
  have : CompactSpace Y₀ := Φ.toHomeomorph.compactSpace
  have : T2Space Y₀ := Φ.symm.toHomeomorph.isEmbedding.t2Space
  let Y : BordismB.ClosedOrientedManifold 3 := { carrier := Y₀, orientation := oY }
  have : Nonempty Y.carrier := ⟨Φ (Classical.arbitrary P)⟩
  let e : Y.carrier → P := Φ.symm
  have hes : Surjective e := Φ.symm.surjective
  have hel : IsLocalDiffeomorph (𝓡 3) I ∞ e := Φ.symm.isLocalDiffeomorph
  have heo : Y.orientation.Preserves o e := Orientation.Preserves.diffeomorph_symm hΦ
  obtain ⟨A, j, hA⟩ := exists_isInterior (Y := Y) W hE hel Φ.symm.injective heo (U := ⊤)
    isClosed_univ fun x => ⟨fun _ => hes x, fun _ => trivial⟩
  let e' : Y.carrier → P' := ψ ∘ e
  have hes' : Surjective e' := ψ.surjective.comp hes
  have hel' : IsLocalDiffeomorph (𝓡 3) I' ∞ e' := (Φ.symm.trans ψ).isLocalDiffeomorph
  have hE' := finrank_eq_three_of_isSignature hn'
  obtain ⟨B, j', hB⟩ := exists_isInterior (Y := Y) W' hE' hel' (ψ.injective.comp Φ.symm.injective)
    (Orientation.Preserves.diffeomorph_trans (f := Φ.symm) heo hψ) (U := ⊤)
    isClosed_univ fun x => ⟨fun _ => hes' x, fun _ => trivial⟩
  have hj := hA.isLocalDiffeomorph
  have hj' := hB.isLocalDiffeomorph
  -- the ends read in the collars
  let κ : ℝ × Y.carrier → EuclideanHalfSpace 1 × P := fun q =>
    (halfLineMk (Real.exp (-q.1)), e q.2)
  have hκ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod I) ∞ κ := fun q =>
    (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.1).prodMap (hel q.2)).comp _ _
      (BordismPresentation.Signature.isLocalDiffeomorph_prod_halfLineMk_exp_neg (q.1, e q.2))
  have hκ0 : ∀ q : ℝ × Y.carrier, (κ q).1.1 0 = Real.exp (-q.1) := fun q =>
    halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hcomplete' : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  let c' : EuclideanHalfSpace 1 × P → W'.carrier := fun p => W'.collar (p.1, ψ p.2)
  have hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I') ∞ c' :=
    isLocalDiffeomorph_collar_comp W' ψ
  have hWκ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod I) ∞ (W.collar ∘ κ) := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (hκ q) (W.isLocalDiffeomorph_collar _)
  have hWκ' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod I') ∞ (c' ∘ κ) :=
    fun q => IsLocalDiffeomorphAt.comp _ _ (hκ q) (hc' _)
  set a := -Real.log ε
  have ha : Real.exp (-a) = ε := by rw [neg_neg, Real.exp_log hε]
  -- the data agree along the ends
  let DY : TangentData (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y.carrier) F :=
    (D'.comap hj').comap B.isLocalDiffeomorph_endMap
  have hDY : ∀ q : ℝ × Y.carrier, a < q.1 →
      ((D.comap hj).comap A.isLocalDiffeomorph_endMap).AgreeAt DY q := fun q hq => by
    have h1 := agreeAt_comap_comap (D := D) hj A.isLocalDiffeomorph_endMap hWκ
      (fun q => (hA.apply_endMap q.1 q.2).symm) q
    have h2 := agreeAt_comap_comap (D := D) W.isLocalDiffeomorph_collar hκ hWκ (fun _ => rfl) q
    have h3 := agreeAt_comap_comap (D := D') hj' B.isLocalDiffeomorph_endMap hWκ'
      (fun q => (hB.apply_endMap q.1 q.2).symm) q
    have h4 := agreeAt_comap_comap (D := D') hc' hκ hWκ' (fun _ => rfl) q
    refine h1.trans (h2.symm.trans (AgreeAt.trans (AgreeAt.comap hκ (h (κ q) ?_))
      (h4.trans h3.symm)))
    rw [hκ0, ← ha]
    exact Real.exp_lt_exp.2 (neg_lt_neg hq)
  -- data on the second filling which continue the flipped data
  let k : ℝ × Y.carrier → W'.carrier := j' ∘ B.endMap ∘ Filling.flip
  have hk : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod I') ∞ k := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_endMap_flip B q) (hj' _)
  have hki : Injective k := hB.injective.comp (B.injective_endMap.comp fun p q hpq =>
    Prod.ext (neg_injective (Prod.ext_iff.1 hpq).1) (Prod.ext_iff.1 hpq).2)
  obtain ⟨m, DB, U, -, hCU, hDB⟩ := DY.exists_extension hk hki
    ((isCompact_Icc.prod isCompact_univ).image hk.contMDiff.continuous :
      IsCompact (k '' (Icc a (a + 2) ×ˢ univ))).isClosed (image_subset_range _ _)
  let i : F →L[ℝ] F × (Fin m → EuclideanSpace ℝ (Fin 1) × E') := ContinuousLinearMap.inl ℝ F _
  let r : F × (Fin m → EuclideanSpace ℝ (Fin 1) × E') →L[ℝ] F := ContinuousLinearMap.fst ℝ F _
  have hri : ∀ u, r (i u) = u := fun u => rfl
  have hflip : ∀ q : ℝ × Y.carrier, a < q.1 → q.1 < a + 2 → (DY.enlarge i r hri).AgreeAt
      ((DB.comap hj').comap (isLocalDiffeomorph_endMap_flip B)) q := fun q hq hq' =>
    (hDB q (hCU ⟨q, ⟨⟨hq.le, hq'.le⟩, mem_univ _⟩, rfl⟩)).symm.trans
      (agreeAt_comap_comap (D := DB) hj' (isLocalDiffeomorph_endMap_flip B) hk
        (fun _ => rfl) q).symm
  have hform : ∀ p : EuclideanHalfSpace 1 × P', p.1.1 0 < ε → D'.form (W'.collar p) = 0 :=
    fun p hp => by
      have hopen : IsOpen {p : EuclideanHalfSpace 1 × P | p.1.1 0 < ε} :=
        isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
      have h1 : D'.form (c' (p.1, ψ.symm p.2)) = 0 := by
        rw [← form_comap_eq_zero_iff hc', ← form_eq_of_eventually_agreeAt
          (eventually_of_mem (hopen.mem_nhds (show (p.1, ψ.symm p.2).1.1 0 < ε from hp)) h),
          form_comap_eq_zero_iff]
        exact h0 _ hp
      rwa [show c' (p.1, ψ.symm p.2) = W'.collar p from
        congrArg W'.collar (Prod.ext rfl (ψ.apply_symm_apply p.2))] at h1
  obtain ⟨D₁, h₁⟩ := exists_integral_double_eq_sub hes hes' hA hB (D.enlarge i r hri) DB
    (a := a) (c := a + 1) (b := a + 2) (by linarith) (by linarith)
    (fun q hq hq' => ((hDY q hq).enlarge i r hri).trans (hflip q hq hq')) fun p _ hp => by
      rw [form_enlarge]
      exact h0 p (hp.trans_eq ha)
  obtain ⟨D₂, h₂⟩ := exists_integral_double_eq_sub hes' hes' hB hB (D'.enlarge i r hri) DB
    (a := a) (c := a + 1) (b := a + 2) (by linarith) (by linarith) hflip fun p _ hp => by
      rw [form_enlarge]
      exact hform p (hp.trans_eq ha)
  have hae : Real.exp (-(a + 1)) < ε := by
    rw [← ha]
    exact Real.exp_lt_exp.2 (by linarith)
  have hcut : (W.collar '' {p | p.1.1 0 < Real.exp (-(a + 1))})ᶜ.piecewise
      (D.enlarge i r hri).form 0 = D.form := funext fun x => by
    by_cases hx : x ∈ (W.collar '' {p | p.1.1 0 < Real.exp (-(a + 1))})ᶜ
    · rw [piecewise_eq_of_mem _ _ _ hx, form_enlarge]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      obtain ⟨p, hp, rfl⟩ := not_not.1 hx
      exact (h0 p (lt_trans hp hae)).symm
  have hcut' : (W'.collar '' {p | p.1.1 0 < Real.exp (-(a + 1))})ᶜ.piecewise
      (D'.enlarge i r hri).form 0 = D'.form := funext fun x => by
    by_cases hx : x ∈ (W'.collar '' {p | p.1.1 0 < Real.exp (-(a + 1))})ᶜ
    · rw [piecewise_eq_of_mem _ _ _ hx, form_enlarge]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      obtain ⟨p, hp, rfl⟩ := not_not.1 hx
      exact (hform p (lt_trans hp hae)).symm
  have hrA := hA.range_eq.trans (compl_eq_univ_sdiff _).symm
  have hrB := hB.range_eq.trans (compl_eq_univ_sdiff _).symm
  rw [integral_form_eq_of_signatureFormula hH, hcut,
    BordismPresentation.Signature.signature_double_eq_sub_of_range_core hE hE' hes hes' hj
      hA.injective hA.preserves hrA hA.apply_endMap hj' hB.injective hB.preserves hrB
      hB.apply_endMap hn hn'] at h₁
  rw [integral_form_eq_of_signatureFormula hH, hcut',
    BordismPresentation.Signature.signature_double_eq_sub_of_range_core hE' hE' hes' hes' hj'
      hB.injective hB.preserves hrB hB.apply_endMap hj' hB.injective hB.preserves hrB
      hB.apply_endMap hn' hn'] at h₂
  push_cast at h₁ h₂
  linarith

/-- Hirzebruch's formula over any model without boundary. -/
theorem integral_form_eq_three_mul_of_isSignature {E₄ : Type} [NormedAddCommGroup E₄]
    [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] [MeasurableSpace E₄] [BorelSpace E₄] {H₄ : Type}
    [TopologicalSpace H₄] {K : ModelWithCorners ℝ E₄ H₄} (hE : finrank ℝ E₄ = 4) {M : Type}
    [TopologicalSpace M] [ChartedSpace H₄ M] [IsManifold K ∞ M] [T2Space M] [CompactSpace M]
    [BoundarylessManifold K M] {oM : Orientation K M} {n : ℤ} (hn : IsSignature 1 oM n)
    [FiniteDimensional ℝ F] (D : TangentData K M F) : integral K oM D.form = 3 * (n : ℝ) := by
  obtain ⟨M', _, _, _, o', Φ, hΦ⟩ := exists_euclidean_oriented K hE M oM
  have : CompactSpace M' := Φ.toHomeomorph.compactSpace
  have : T2Space M' := Φ.symm.toHomeomorph.isEmbedding.t2Space
  let V : BordismB.ClosedOrientedManifold 4 := { carrier := M', orientation := o' }
  have hc : CompleteSpace E₄ := FiniteDimensional.complete ℝ E₄
  let D' : TangentData (𝓡 4) V.carrier F := D.comap Φ.symm.isLocalDiffeomorph
  have hV := hn.map_diffeomorph Φ hΦ (finrank_euclideanSpace_fin.trans hE.symm)
  rw [BordismPresentation.Signature.eq_signature V hV,
    ← integral_form_eq_of_signatureFormula hH V D']
  symm
  exact integral_eq_integral_of_injOn (f := Φ.symm) o' oM isOpen_univ isCompact_univ Subset.rfl
    (fun x _ => BoundarylessManifold.isInteriorPoint) Φ.symm.contMDiff.contMDiffOn
    Φ.symm.injective.injOn (fun x _ => Orientation.Preserves.diffeomorph_symm hΦ x)
    D.isSmoothForm_form (fun x _ => (D.pullback_form_comap Φ.symm.isLocalDiffeomorph x).symm)
    (fun x hx => (hx (mem_univ x)).elim)
    fun y hy => (hy ⟨Φ y, mem_univ _, Φ.symm_apply_apply y⟩).elim

/-- **The defect of tangent data on a filling** depends on the data near the boundary alone, when
the form vanishes there: three times the signature minus the integral of the form is the same for
two fillings, of boundaries which a diffeomorphism identifies, with tangent data which agree along
the collars near the boundary. -/
theorem three_mul_signature_sub_integral_form_eq_of_diffeomorph [FiniteDimensional ℝ F]
    {W : BordismB.Bounding I P o} {W' : BordismB.Bounding I' P' o'} (ψ : P ≃ₘ^∞⟮I, I'⟯ P')
    (hψ : o.Preserves o' ψ) {n n' : ℤ} (hn : IsSignature 1 W.orientation n)
    (hn' : IsSignature 1 W'.orientation n') (D : TangentData ((𝓡∂ 1).prod I) W.carrier F)
    (D' : TangentData ((𝓡∂ 1).prod I') W'.carrier F) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p : EuclideanHalfSpace 1 × P, p.1.1 0 < ε →
      (D.comap W.isLocalDiffeomorph_collar).AgreeAt
        (D'.comap (isLocalDiffeomorph_collar_comp W' ψ)) p)
    (h0 : ∀ p : EuclideanHalfSpace 1 × P, p.1.1 0 < ε → D.form (W.collar p) = 0) :
    3 * (n : ℝ) - integral ((𝓡∂ 1).prod I) W.orientation D.form =
      3 * (n' : ℝ) - integral ((𝓡∂ 1).prod I') W'.orientation D'.form := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have : IsEmpty P' := ψ.symm.toEquiv.isEmpty
    have hd : finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = 4 := by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_eq_three_of_isSignature hn]
    have hd' : finrank ℝ (EuclideanSpace ℝ (Fin 1) × E') = 4 := by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_eq_three_of_isSignature hn']
    have : BoundarylessManifold ((𝓡∂ 1).prod I) W.carrier :=
      ⟨fun x => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right
        fun hx => hP.false (W.boundary_eq.le hx).choose.2⟩
    have : BoundarylessManifold ((𝓡∂ 1).prod I') W'.carrier :=
      ⟨fun x => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right
        fun hx => isEmptyElim (W'.boundary_eq.le hx).choose.2⟩
    rw [integral_form_eq_three_mul_of_isSignature hH hd hn D,
      integral_form_eq_three_mul_of_isSignature hH hd' hn' D', sub_self, sub_self]
  · exact three_mul_signature_sub_integral_form_eq_of_nonempty hH ψ hψ hn hn' D D' hε h h0

/-- The case of one boundary. -/
theorem three_mul_signature_sub_integral_form_eq [FiniteDimensional ℝ F]
    {W W' : BordismB.Bounding I P o} {n n' : ℤ} (hn : IsSignature 1 W.orientation n)
    (hn' : IsSignature 1 W'.orientation n') (D : TangentData ((𝓡∂ 1).prod I) W.carrier F)
    (D' : TangentData ((𝓡∂ 1).prod I) W'.carrier F) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p : EuclideanHalfSpace 1 × P, p.1.1 0 < ε →
      (D.comap W.isLocalDiffeomorph_collar).AgreeAt (D'.comap W'.isLocalDiffeomorph_collar) p)
    (h0 : ∀ p : EuclideanHalfSpace 1 × P, p.1.1 0 < ε → D.form (W.collar p) = 0) :
    3 * (n : ℝ) - integral ((𝓡∂ 1).prod I) W.orientation D.form =
      3 * (n' : ℝ) - integral ((𝓡∂ 1).prod I) W'.orientation D'.form :=
  three_mul_signature_sub_integral_form_eq_of_diffeomorph hH (Diffeomorph.refl I P ∞)
    (Orientation.Preserves.id o) hn hn' D D' hε h h0

end Manifold.TangentData

end
