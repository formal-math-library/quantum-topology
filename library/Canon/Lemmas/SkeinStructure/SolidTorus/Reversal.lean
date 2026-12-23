/-
Reversing all the components of the links of a framed HOMFLYPT skein.
-/
import Canon.Homfly.FramedSkein
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Homfly.FramedSkein.Reversal
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Skein.OrientedBall

/-!
# Reversing the links of a framed HOMFLYPT skein

Running every component backwards keeps the signs of the crossings, the framing and the value of
the trivial circle, so it induces an involution of the skein.

## Main results

* `SkeinStructure.IsFramedSkeinTriple.comp_reverse`, `SkeinStructure.IsFramingTwistAt.comp_reverse`:
  the relations are carried to relations.
* `SkeinStructure.exists_reversal`: the involution of the skein.
* `SkeinStructure.exists_algEquiv_reversal`: on the skein algebra of a surface it is an
  automorphism of algebras.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff
open Set Function Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [TopologicalSpace M] in
/-- Bands run backwards sweep out the same set. -/
theorem bandSet_comp_reverse {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    bandSet (fun i p => b i (-p.1, p.2)) = bandSet b := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, -s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, -s, t, ht, by simp⟩

omit [TopologicalSpace M] in
/-- Running along is kept when both families are run backwards. -/
theorem RunsAlong.comp_reverse {n m : ℕ} {U : Set M} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin m → ℝ × ℝ → M} (h : RunsAlong U b b') :
    RunsAlong U (fun i p => b i (-p.1, p.2)) fun i p => b' i (-p.1, p.2) := by
  intro i s hs
  obtain ⟨j, ε, ρ, hε, hρ, he⟩ := h i (-s) hs
  have hmem : ∀ u ∈ Ioo (s - ε) (s + ε), -u ∈ Ioo (-s - ε) (-s + ε) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨j, ε, fun u => -ρ (-u), hε, fun u hu w hw huw =>
    neg_lt_neg (hρ (hmem w hw) (hmem u hu) (neg_lt_neg huw)), fun u hu => ?_⟩
  simpa only [neg_neg] using he (-u) (hmem u hu)

/-- The half turn about the third axis is two quarter turns. -/
theorem quarterTurn_quarterTurn (p : EuclideanSpace ℝ (Fin 3)) :
    quarterTurn (quarterTurn p) = !₂[-p 0, -p 1, p 2] := by
  simp only [quarterTurn_apply]
  ext k
  fin_cases k <;> simp

/-- The half turn keeps the standard crossing. -/
theorem image_halfTurn_crossingTangle :
    quarterTurn '' (quarterTurn '' crossingTangle) = crossingTangle := by
  rw [image_quarterTurn, image_quarterTurn]
  ext p
  simp [crossingTangle, hill]

/-- The half turn keeps the oriented smoothing. -/
theorem image_halfTurn_zeroSmoothing :
    quarterTurn '' (quarterTurn '' zeroSmoothing) = zeroSmoothing := by
  rw [← inftySmoothing_eq_image_quarterTurn, ← zeroSmoothing_eq_image_quarterTurn]

omit [TopologicalSpace M] in
/-- A piece of a band seen in a picture is, run backwards, a piece of the band run backwards in
the picture after a half turn. -/
theorem window_comp_halfTurn {φ : EuclideanSpace ℝ (Fin 3) → M} {b : ℝ × ℝ → M}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ t s, quarterTurn (quarterTurn (σ (t, s))) = σ (-t, -s)) {t₀ c e : ℝ}
    (h : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b (t₀ + c * t, e * s) = φ (σ (t, s)))
    {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    b (-(-t₀ + c * t), -e * s) = (φ ∘ quarterTurn ∘ quarterTurn) (σ (t, s)) := by
  rw [comp_apply, comp_apply, hσ, ← h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (-s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  congr 2 <;> ring

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A skein triple run backwards is a skein triple. -/
theorem IsFramedSkeinTriple.comp_reverse {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M}
    {bz : Fin m → ℝ × ℝ → M} (h : IsFramedSkeinTriple o bp bm bz) :
    IsFramedSkeinTriple o (fun i p => bp i (-p.1, p.2)) (fun i p => bm i (-p.1, p.2))
      fun i p => bz i (-p.1, p.2) := by
  obtain ⟨φ, hφ, hp, hm, hz, ⟨i, t₀, c, e, hc, he, hwin⟩, ⟨i', t₀', c', e', hc', he', hwin'⟩,
    hinter, hout, hzin, hzout, hr, hr'⟩ := h
  have hball : (φ ∘ quarterTurn ∘ quarterTurn) '' standardBall = φ '' standardBall := by
    simp only [image_comp, image_quarterTurn_standardBall]
  have hpic : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      quarterTurn '' (quarterTurn '' S) = S →
        (φ ∘ quarterTurn ∘ quarterTurn) '' (S ∩ standardBall) = φ '' (S ∩ standardBall) :=
    fun S hS => by
      rw [image_comp, image_comp, image_inter quarterTurn.injective,
        image_inter quarterTurn.injective, image_quarterTurn_standardBall,
        image_quarterTurn_standardBall, hS]
  have hσ : ∀ {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ t s, !₂[-σ (t, s) 0, -σ (t, s) 1, σ (t, s) 2] = σ (-t, -s)) →
        ∀ t s, quarterTurn (quarterTurn (σ (t, s))) = σ (-t, -s) := fun hs t s =>
    (quarterTurn_quarterTurn _).trans (hs t s)
  refine ⟨φ ∘ quarterTurn ∘ quarterTurn, hφ.comp_quarterTurn.comp_quarterTurn, hp.comp_reverse,
    hm.comp_reverse, hz.comp_reverse, ⟨i, -t₀, c, -e, hc, by rwa [abs_neg], fun t ht s hs =>
        ⟨?_, ?_⟩⟩,
    ⟨i', -t₀', c', -e', hc', by rwa [abs_neg], fun t ht s hs => ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact window_comp_halfTurn (hσ fun t s => by simp [overStrip, hill, neg_div])
      (fun t ht s hs => (hwin t ht s hs).1) ht hs
  · exact window_comp_halfTurn (hσ fun t s => by simp [oppositeUnderStrip, hill, neg_div])
      (fun t ht s hs => (hwin t ht s hs).2) ht hs
  · exact window_comp_halfTurn (hσ fun t s => by simp [underStrip, hill, neg_div])
      (fun t ht s hs => (hwin' t ht s hs).1) ht hs
  · exact window_comp_halfTurn (hσ fun t s => by simp [oppositeOverStrip, hill, neg_div])
      (fun t ht s hs => (hwin' t ht s hs).2) ht hs
  · rw [bandSet_comp_reverse, hball, hinter, hpic _ image_halfTurn_crossingTangle]
  · rw [hball]
    exact fun k s t ht hn => hout k (-s) t ht hn
  · rw [bandSet_comp_reverse, hball, hzin, hpic _ image_halfTurn_zeroSmoothing]
  · rw [bandSet_comp_reverse, bandSet_comp_reverse, hball, hzout]
  · rw [hball]
    exact RunsAlong.comp_reverse hr
  · rw [hball]
    exact RunsAlong.comp_reverse hr'

/-- A twist of the framing run backwards is a twist of the framing. -/
theorem IsFramingTwistAt.comp_reverse {n : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n}
    {c : ℝ × ℝ → M} (h : IsFramingTwistAt o b k c) :
    IsFramingTwistAt o (fun i p => b i (-p.1, p.2)) k fun p => c (-p.1, p.2) := by
  obtain ⟨hb, hb', ⟨ρ, hρ, hcore⟩, L, L', hL, hL', htw⟩ := h
  have e : update (fun i p => b i (-p.1, p.2)) k (fun p => c (-p.1, p.2)) =
      fun i (p : ℝ × ℝ) => update b k c i (-p.1, p.2) := by
    funext i
    rcases eq_or_ne i k with rfl | hi
    · simp
    · simp [hi]
  exact ⟨hb.comp_reverse, e ▸ hb'.comp_reverse, ⟨fun s => -ρ (-s),
    fun u w huw => neg_lt_neg (hρ (neg_lt_neg huw)),
    fun s => by simpa only [neg_neg] using hcore (-s)⟩, L, L',
    by rw [bandSet_comp_reverse, hL], by rw [e, bandSet_comp_reverse, hL'], htw⟩

omit [IsManifold I ∞ M] in
/-- Isotopic links run backwards are isotopic. -/
theorem isotopic_comp_reverse {L L' : OrientedFramedLink I M} (h : L.Isotopic L') :
    OrientedLinkClass.mk (fun i p => L.2.1 i (-p.1, p.2)) L.2.2.comp_reverse =
      OrientedLinkClass.mk (fun i p => L'.2.1 i (-p.1, p.2)) L'.2.2.comp_reverse := by
  induction h with
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
    refine Quotient.sound (Relation.EqvGen.rel _ _
      ⟨fun u i p => F u i (-p.1, p.2), σ, e, fun i => ?_, fun u hu => (hfam u hu).comp_reverse,
        he, funext fun i => funext fun p => congrFun (congrFun h0 i) (-p.1, p.2),
        fun i s t => h1 i (-s) t⟩)
    exact (hF i).comp (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk
      ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd))))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The half turn about the first axis as a linear automorphism of three-space. -/
def ballFlip : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearMap.equivOfDetNeZero (Matrix.toLpLin 2 2 (Matrix.diagonal ![(1 : ℝ), -1, -1]))
    (by simp [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
        Fin.prod_univ_three])).toContinuousLinearEquiv

/-- The half turn about the first axis sends `(x, y, z)` to `(x, -y, -z)`. -/
theorem ballFlip_apply (p : EuclideanSpace ℝ (Fin 3)) : ballFlip p = !₂[p 0, -p 1, -p 2] := by
  show Matrix.toLpLin 2 2 (Matrix.diagonal ![(1 : ℝ), -1, -1]) p = _
  ext k
  fin_cases k <;> simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- The half turn about the first axis maps the standard cube onto itself. -/
theorem image_ballFlip_standardBall : ballFlip '' standardBall = standardBall := by
  have h : ∀ p, ballFlip (ballFlip p) = p := fun p => by
    rw [ballFlip_apply, ballFlip_apply]
    ext k
    fin_cases k <;> simp
  have hmem : ∀ p ∈ standardBall, ballFlip p ∈ standardBall := fun p hp k => by
    rw [ballFlip_apply]
    fin_cases k <;> simpa using hp _
  exact Subset.antisymm (image_subset_iff.2 hmem) fun p hp => ⟨_, hmem p hp, h p⟩

/-- A ball turned about its first axis is a ball. -/
theorem IsOrientedBall.comp_ballFlip {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) : IsOrientedBall o (φ ∘ ballFlip) := by
  refine ⟨hφ.1.comp ballFlip.contDiff.contMDiff, fun x => ?_, fun p hp q hq hpq =>
    ballFlip.injective (hφ.2.2 ?_ ?_ hpq)⟩
  · refine (hφ.2.1 (ballFlip x)).comp
      (Manifold.Orientation.euclidean_preserves_of_det_pos ballFlip ?_ x)
      (hφ.1.mdifferentiableAt (by simp))
      ((ballFlip.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    show 0 < LinearMap.det (Matrix.toLpLin 2 2 (Matrix.diagonal ![(1 : ℝ), -1, -1]))
    simp [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Fin.prod_univ_three]
  · exact image_ballFlip_standardBall ▸ mem_image_of_mem _ hp
  · exact image_ballFlip_standardBall ▸ mem_image_of_mem _ hq

omit [TopologicalSpace M] [IsManifold I ∞ M] in
/-- The trivial circle run backwards is the trivial circle of the turned ball. -/
theorem circleBand_comp_reverse (φ : EuclideanSpace ℝ (Fin 3) → M) :
    (fun i (p : ℝ × ℝ) => circleBand φ i (-p.1, p.2)) = circleBand (φ ∘ ballFlip) := by
  funext i p
  simp only [circleBand, comp_apply, ballFlip_apply, flatRing]
  simp [Real.cos_neg, Real.sin_neg]

omit [TopologicalSpace M] [IsManifold I ∞ M] in
/-- Running two families put together backwards. -/
theorem append_comp_reverse {n m : ℕ} (b : Fin n → ℝ × ℝ → M) (c : Fin m → ℝ × ℝ → M) :
    (fun i (p : ℝ × ℝ) => Fin.append b c i (-p.1, p.2)) =
      Fin.append (fun i p => b i (-p.1, p.2)) fun i p => c i (-p.1, p.2) := by
  funext i
  induction i using Fin.addCases <;> simp

variable {R : Type*} [CommRing R] (a z δ : R)

/-- Running all components backwards induces an involution of the skein. -/
theorem exists_reversal (o : Manifold.Orientation I M) :
    ∃ r : FramedSkein o a z δ ≃ₗ[R] FramedSkein o a z δ,
      (∀ x, r (r x) = x) ∧ ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
        r (FramedSkein.mk o a z δ b hb) =
          FramedSkein.mk o a z δ (fun i p => b i (-p.1, p.2)) hb.comp_reverse := by
  let f : FramedSkein o a z δ →ₗ[R] FramedSkein o a z δ :=
    FramedSkein.lift
      (Quotient.lift
        (fun L : OrientedFramedLink I M =>
          FramedSkein.mk o a z δ (fun i p => L.2.1 i (-p.1, p.2)) L.2.2.comp_reverse)
        fun _ _ h => FramedSkein.mk_congr o a z δ (isotopic_comp_reverse h))
      (fun _ _ _ _ _ _ _ _ h => FramedSkein.mk_triple _ _ _ (IsFramedSkeinTriple.comp_reverse h))
      (fun n b k c hb hc h => by
        have h1 := IsFramingTwistAt.comp_reverse h
        refine Eq.trans (FramedSkein.mk_congr o a z δ ?_) (FramedSkein.mk_twist h1.1 h1.2.1 h1)
        exact OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => by
          rcases eq_or_ne i k with hi | hi <;> simp [hi])
      (fun n b φ hb hb' hφ hd => by
        have h0 := hb'.comp_reverse
        rw [append_comp_reverse, circleBand_comp_reverse] at h0
        have hd' : Disjoint ((φ ∘ ballFlip) '' standardBall)
            (bandSet fun i (p : ℝ × ℝ) => b i (-p.1, p.2)) := by
          rwa [image_comp, image_ballFlip_standardBall, bandSet_comp_reverse]
        refine Eq.trans (FramedSkein.mk_congr o a z δ ?_)
          (FramedSkein.mk_circle hb.comp_reverse h0 (IsOrientedBall.comp_ballFlip hφ) hd')
        exact OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => by
          show (fun p : ℝ × ℝ => Fin.append b (circleBand φ) i (-p.1, p.2)) = _
          rw [← circleBand_comp_reverse, ← append_comp_reverse]
          rfl)
  have hf : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      f (FramedSkein.mk o a z δ b hb) =
        FramedSkein.mk o a z δ (fun i p => b i (-p.1, p.2)) hb.comp_reverse :=
    fun n b hb => FramedSkein.lift_mk _ _ _ _ b hb
  have hff : f.comp f = LinearMap.id := FramedSkein.hom_ext fun n b hb => by
    rw [LinearMap.comp_apply, hf, hf, LinearMap.id_apply]
    exact FramedSkein.mk_congr o a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => by simp)
  exact ⟨LinearEquiv.ofLinearMap f f hff hff, fun x => LinearMap.congr_fun hff x, hf⟩

/-- On the skein algebra of a surface running all components backwards is an automorphism. -/
theorem exists_algEquiv_reversal [FiniteDimensional ℝ E] [T2Space M]
    (oF : Manifold.Orientation I M) :
    ∃ r : FramedSkeinAlgebra oF a z δ ≃ₐ[R] FramedSkeinAlgebra oF a z δ,
      (∀ x, r (r x) = x) ∧ ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M × ℝ)
        (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
        r (FramedSkein.mk (thickenedOrientation oF) a z δ b hb) =
          FramedSkein.mk _ a z δ (fun i p => b i (-p.1, p.2)) hb.comp_reverse := by
  obtain ⟨r, hr, hmk⟩ := exists_reversal a z δ (thickenedOrientation oF)
  have h1 : r 1 = (1 : FramedSkeinAlgebra oF a z δ) := by
    refine (hmk 0 Fin.elim0 (IsBandFamily.of_fin_zero _)).trans ?_
    exact FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0)
  have hcomp : (FramedSkeinAlgebra.mul oF a z δ).compr₂ r.toLinearMap =
      (FramedSkeinAlgebra.mul oF a z δ).compl₁₂ r.toLinearMap r.toLinearMap := by
    refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun n' b' hb' => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      FramedSkeinAlgebra.mul_mk, hmk, hmk, hmk, FramedSkeinAlgebra.mul_mk]
    exact FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _)
      fun i => by induction i using Fin.addCases <;> simp)
  exact ⟨AlgEquiv.ofLinearEquiv r h1 fun x y => LinearMap.congr_fun₂ hcomp x y, hr, hmk⟩

end SkeinStructure
