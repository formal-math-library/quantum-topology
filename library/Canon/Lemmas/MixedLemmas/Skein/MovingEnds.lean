/-
Relative framed links whose ends move inside fixed framed points.
-/
import Canon.Lemmas.Skein.Relative.StandardPosition
import Canon.Lemmas.StatementNotions.Manifold.InverseFamily

/-!
# Links whose ends move inside fixed framed points

Replacing every framed point by a sub-arc does not change the relative skein module
(`Skein.subBandEquivalent_subArc`).  So a relative framed link which ends on sub-arcs of the framed
points `η` has a class in the relative skein module of `η`.  This file shows that this class does
not change when the link moves and its ends move inside the framed points `η`.

## Main definitions

* `MixedLemmas.Skein.subArcEquiv`: the relative skein module of the framed points `η` is that of the
  sub-arcs `η i ∘ θ i`.

## Main results

* `MixedLemmas.Skein.exists_subArcParam_family`: sub-arcs which contain a given arc for all times of
  a smooth family.
* `MixedLemmas.Skein.subArcEquiv_symm_mk_eq_of_family`: the class does not change along a family.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

/-- **An arc inside a moving arc.**  Let `θ v` be a smooth family of reparametrisations onto
sub-arcs, all of which contain the sub-arc that `φ` runs through in their interior.  Then `φ` is
`θ v` after a reparametrisation onto a sub-arc, which depends smoothly on `v`. -/
theorem exists_subArcParam_family {θ : ℝ → ℝ → ℝ}
    (hθ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => θ q.1 q.2) (univ ×ˢ Icc (-1) 1))
    (hθs : ∀ v, IsSubArcParam (θ v)) {φ : ℝ → ℝ} (hφ : IsSubArcParam φ)
    (hφθ : ∀ v, ∀ t ∈ Icc (-1 : ℝ) 1, φ t ∈ Icc (θ v (-1)) (θ v 1)) :
    ∃ ψ : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ψ q.1 q.2) (univ ×ˢ Icc (-1) 1) ∧
      (∀ v, IsSubArcParam (ψ v)) ∧ ∀ v, ∀ t ∈ Icc (-1 : ℝ) 1, θ v (ψ v t) = φ t := by
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hU : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc hlt
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 hlt.le
  have hp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 hlt.le
  obtain ⟨Θ, hΘ, hΘθ⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex (P := ℝ)
    (V := ℝ) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ hlt hθ
  rw [univ_prod_univ, contDiffOn_univ] at hΘ
  replace hΘθ : ∀ v, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (v, t) = θ v t := fun v t ht => hΘθ v trivial t ht
  have hlen : ∀ v, 0 < Θ (v, 1) - Θ (v, -1) := fun v => by
    rw [hΘθ v 1 hp, hΘθ v (-1) hm]
    exact sub_pos.2 ((hθs v).strictMonoOn hm hp hlt)
  -- the family, brought to the interval `[-1, 1]`
  set f : ℝ × ℝ → ℝ := fun q =>
    (2 * Θ q - Θ (q.1, 1) - Θ (q.1, -1)) / (Θ (q.1, 1) - Θ (q.1, -1)) with hf
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ (q.1, 1) := hΘ.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ (q.1, -1) := hΘ.comp (by fun_prop)
  have hfs : ContDiff ℝ ∞ f :=
    (((contDiff_const.mul hΘ).sub h1).sub h2).div (h1.sub h2) fun q => (hlen q.1).ne'
  have hder : ∀ v, ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun s => Θ (v, s))
      (derivWithin (θ v) (Icc (-1) 1) t) t := fun v t ht => by
    have hd : DifferentiableAt ℝ (fun s => Θ (v, s)) t :=
      (hΘ.comp (contDiff_prodMk_right v)).differentiable (by simp) t
    have h := hd.hasDerivAt
    rwa [← hd.derivWithin (hU t ht), derivWithin_congr (fun s hs => hΘθ v s hs) (hΘθ v t ht)] at h
  obtain ⟨w, hw, hwf⟩ := StatementNotions.exists_contDiff_inverse_family hfs (fun v t ht => by
      have h := ((((hder v t ht).const_mul 2).sub_const (Θ (v, 1))).sub_const
        (Θ (v, -1))).div_const (Θ (v, 1) - Θ (v, -1))
      rw [show deriv (fun s => f (v, s)) t = _ from h.deriv]
      exact div_pos (mul_pos two_pos ((hθs v).2.1 t ht)) (hlen v))
    (fun v => by
      rw [hf]
      field_simp [(hlen v).ne']
      ring)
    (fun v => by
      rw [hf]
      field_simp [(hlen v).ne']
      ring)
  -- the value at a point of the moving arc
  have hval : ∀ v, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, θ v s = φ t ∧
      w (v, (2 * φ t - Θ (v, 1) - Θ (v, -1)) / (Θ (v, 1) - Θ (v, -1))) = s := fun v t ht => by
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hlt.le (hθs v).1.continuousOn (hφθ v t ht)
    refine ⟨s, hs, hst, ?_⟩
    rw [← hwf v s hs, hf]
    simp only [hΘθ v s hs, hst]
  refine ⟨fun v t => w (v, (2 * φ t - Θ (v, 1) - Θ (v, -1)) / (Θ (v, 1) - Θ (v, -1))), ?_,
    fun v => ?_, fun v t ht => ?_⟩
  · have hφ2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => φ q.2) (univ ×ˢ Icc (-1) 1) :=
      hφ.1.comp contDiff_snd.contDiffOn fun q hq => hq.2
    exact hw.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
      ((((contDiff_const.contDiffOn.mul hφ2).sub h1.contDiffOn).sub h2.contDiffOn).div
        (h1.sub h2).contDiffOn fun q _ => (hlen q.1).ne'))
  · set χ : ℝ → ℝ := fun t =>
      w (v, (2 * φ t - Θ (v, 1) - Θ (v, -1)) / (Θ (v, 1) - Θ (v, -1))) with hχ
    have hmem : MapsTo χ (Icc (-1) 1) (Icc (-1) 1) := fun t ht => by
      obtain ⟨s, hs, -, h⟩ := hval v t ht
      rw [hχ]
      simpa only [h] using hs
    have hθχ : ∀ t ∈ Icc (-1 : ℝ) 1, θ v (χ t) = φ t := fun t ht => by
      obtain ⟨s, hs, hst, h⟩ := hval v t ht
      rw [hχ]
      simpa only [h] using hst
    have hsm : ContDiffOn ℝ ∞ χ (Icc (-1) 1) :=
      hw.comp_contDiffOn (contDiff_const.contDiffOn.prodMk
        ((((contDiff_const.contDiffOn.mul hφ.1).sub contDiff_const.contDiffOn).sub
          contDiff_const.contDiffOn).div_const _))
    refine ⟨hsm, fun t ht => ?_, hmem⟩
    have hd : DifferentiableWithinAt ℝ χ (Icc (-1) 1) t := hsm.differentiableOn (by simp) t ht
    have hc := derivWithin_comp t ((hθs v).1.differentiableOn (by simp) _ (hmem ht)) hd hmem
    have he : derivWithin (θ v ∘ χ) (Icc (-1) 1) t = derivWithin φ (Icc (-1) 1) t :=
      derivWithin_congr hθχ (hθχ t ht)
    rw [he] at hc
    exact pos_of_mul_pos_right (hc ▸ hφ.2.1 t ht) ((hθs v).2.1 _ (hmem ht)).le
  · obtain ⟨s, -, hst, h⟩ := hval v t ht
    exact (congrArg (θ v) h).trans hst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ}

/-- Two linear maps out of the relative skein module of the framed points `ξ` which take the class
of every parametrised link to the class of each of its sub-bands with the framed points `ξ'`,
sub-arcs of `ξ`, are equal. -/
theorem eq_of_forall_subRect {o : Manifold.Orientation I W} {ξ ξ' : Fin k → ℝ → W} {R : Type*}
    [CommRing R] {A : Rˣ} (hξ : IsFramedPoints I univ ξ) {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ i, IsSubArcParam (φ i)) (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (φ i t))
    {e e' : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R] Directed.RelSkeinModule o univ ξ' R A}
    (he : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (ν : Fin m → ℝ × ℝ → ℝ),
      IsRelLinkParam I univ ξ b a → IsSubBandParam ξ ξ' a ν →
      e (Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a)) =
        Directed.RelSkeinModule.mk o univ ξ' R A (bandSet b ∪ arcSet (subRect a ν)))
    (he' : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (ν : Fin m → ℝ × ℝ → ℝ),
      IsRelLinkParam I univ ξ b a → IsSubBandParam ξ ξ' a ν →
      e' (Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a)) =
        Directed.RelSkeinModule.mk o univ ξ' R A (bandSet b ∪ arcSet (subRect a ν))) : e = e' := by
  refine LinearEquiv.toLinearMap_injective (Directed.RelSkeinModule.hom_ext fun L hL => ?_)
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨ν, hν, -, -⟩ := hp.exists_isSubBandParam hξ hφ hξ'
  exact (he n m b a ν hp hν).trans (he' n m b a ν hp hν).symm

/-- The convex combination of two reparametrisations onto sub-arcs, read from the two ends of a
rectangle. -/
def blendArcs (φ₀ φ₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - q.1) * -φ₀ (-q.2) + q.1 * φ₁ q.2

/-- **Blended sub-arcs cut out sub-bands.**  A rectangle which runs from the framed point `ξ i₀` to
the framed point `ξ i₁` is cut down to the sub-arcs `ψ i₀` and `ψ i₁` by the map
`MixedLemmas.Skein.blendArcs`. -/
theorem isSubBandParam_blendArcs {ξ ξ' : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    {a : Fin m → ℝ × ℝ → W} {i₀ i₁ : Fin m → Fin k}
    (hi : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ (i₀ j) (-t) ∧ a j (1, t) = ξ (i₁ j) t)
    {ψ : Fin k → ℝ → ℝ} (hψ : ∀ i, IsSubArcParam (ψ i))
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (ψ i t)) :
    IsSubBandParam ξ ξ' a fun j => blendArcs (ψ (i₀ j)) (ψ (i₁ j)) := by
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.le, zero_le_one⟩
  have hneg : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have hsm : ∀ j, ContDiffOn ℝ ∞ (blendArcs (ψ (i₀ j)) (ψ (i₁ j))) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    fun j => ((contDiff_const.sub contDiff_fst).contDiffOn.mul
      ((hψ _).1.comp contDiff_snd.neg.contDiffOn fun q hq => hneg hq.2).neg).add
      (contDiff_fst.contDiffOn.mul ((hψ _).1.comp contDiff_snd.contDiffOn fun q hq => hq.2))
  refine ⟨hsm, fun j q hq => ?_, fun j q hq => ?_, fun j i i' hii t ht => ?_⟩
  · have d₀ := (((hψ (i₀ j)).1.differentiableOn (by simp) _ (hneg hq.2)).hasDerivWithinAt.comp q.2
      (hasDerivWithinAt_neg q.2 _) hneg).neg
    have d₁ := ((hψ (i₁ j)).1.differentiableOn (by simp) _ hq.2).hasDerivWithinAt
    have e := KRel.hasDerivWithinAt_snd_of_rect hq.1 ((hsm j).differentiableOn (by simp) q hq)
    rw [(uniqueDiffOn_Icc (by norm_num) q.2 hq.2).eq_deriv _ e
      ((d₀.const_mul (1 - q.1)).add (d₁.const_mul q.1))]
    have p₀ := (hψ (i₀ j)).2.1 _ (hneg hq.2)
    have p₁ := (hψ (i₁ j)).2.1 _ hq.2
    rcases hq.1.1.eq_or_lt with h | h
    · simpa [← h] using p₀
    · have := mul_nonneg (sub_nonneg.2 hq.1.2) p₀.le
      have := mul_pos h p₁
      linarith
  · have e₀ := hneg ((hψ (i₀ j)).2.2 (hneg hq.2))
    have e₁ := (hψ (i₁ j)).2.2 hq.2
    exact (convex_Icc (-1 : ℝ) 1) e₀ e₁ (sub_nonneg.2 hq.1.2) hq.1.1 (by ring)
  · obtain rfl : i = i₀ j := (hξ.2.2.1 i (i₀ j) 0 h00 0 h00 (by
      rw [← neg_zero, ← (hii 0 h00).1, (hi j 0 h00).1])).1
    obtain rfl : i' = i₁ j := (hξ.2.2.1 i' (i₁ j) 0 h00 0 h00 (by
      rw [← (hii 0 h00).2, (hi j 0 h00).2])).1
    exact ⟨by rw [hξ' _ _ (hneg ht)]; simp [blendArcs], by rw [hξ' _ _ ht]; simp [blendArcs]⟩

section Equiv

variable (o : Manifold.Orientation I W) {η : Fin k → ℝ → W} (hη : IsFramedPoints I univ η)
  {θ : Fin k → ℝ → ℝ} (hθ : ∀ i, IsSubArcParam (θ i)) (R : Type*) [CommRing R] (A : Rˣ)

/-- The relative skein module of the framed points `η` is that of their sub-arcs `η i ∘ θ i`: the
class of a link goes to the class of its sub-bands. -/
def subArcEquiv : Directed.RelSkeinModule o univ η R A ≃ₗ[R]
    Directed.RelSkeinModule o univ (fun i t => η i (θ i t)) R A :=
  (subBandEquivalent_subArcs_of o R A (fun _ hξ i _ hφ => subBandEquivalent_subArc o R A hξ i hφ)
    hη hθ).choose

/-- The class of a link goes to the class of each of its sub-bands. -/
theorem subArcEquiv_mk {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {ν : Fin m → ℝ × ℝ → ℝ}
    (hp : IsRelLinkParam I univ η b a) (hν : IsSubBandParam η (fun i t => η i (θ i t)) a ν) :
    subArcEquiv o hη hθ R A (Directed.RelSkeinModule.mk o univ η R A (bandSet b ∪ arcSet a)) =
      Directed.RelSkeinModule.mk o univ (fun i t => η i (θ i t)) R A
        (bandSet b ∪ arcSet (subRect a ν)) :=
  (subBandEquivalent_subArcs_of o R A (fun _ hξ i _ hφ => subBandEquivalent_subArc o R A hξ i hφ)
    hη hθ).choose_spec n m b a ν hp hν

omit hθ in
/-- Passing to sub-arcs twice is passing to the sub-arcs of the sub-arcs: the class of a link whose
framed points are the sub-arcs `η i ∘ θ i` goes, in the relative skein module of smaller sub-arcs
`η i ∘ φ i`, to the class of its sub-bands. -/
theorem subArcEquiv_subArcEquiv_symm_mk (hθ : ∀ i, IsSubArcParam (θ i)) {φ ψ : Fin k → ℝ → ℝ}
    (hφ : ∀ i, IsSubArcParam (φ i)) (hψ : ∀ i, IsSubArcParam (ψ i))
    (hθψ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, φ i t = θ i (ψ i t)) {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {ν : Fin m → ℝ × ℝ → ℝ}
    (hp : IsRelLinkParam I univ (fun i t => η i (θ i t)) b a)
    (hν : IsSubBandParam (fun i t => η i (θ i t)) (fun i t => η i (φ i t)) a ν) :
    subArcEquiv o hη hφ R A ((subArcEquiv o hη hθ R A).symm
      (Directed.RelSkeinModule.mk o univ _ R A (bandSet b ∪ arcSet a))) =
      Directed.RelSkeinModule.mk o univ (fun i t => η i (φ i t)) R A
        (bandSet b ∪ arcSet (subRect a ν)) := by
  have hηθ : IsFramedPoints I univ fun i t => η i (θ i t) := hη.comp_univ hθ
  have hηφ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, η i (φ i t) = η i (θ i (ψ i t)) := fun i t ht => by
    rw [hθψ i t ht]
  obtain ⟨e, he⟩ := (subBandEquivalent_subArcs_of o R A
    (fun _ hξ i _ hφ => subBandEquivalent_subArc o R A hξ i hφ) hηθ hψ).trans
    (subBandEquivalent_of_isEndReparam o (ξ' := fun i t => η i (φ i t)) (hηθ.comp_univ hψ)
      (τ := fun _ t => t) (fun _ => KRel.isEndReparam_id) hηφ R A) hηθ hψ
    (φ' := fun _ t => t) (fun _ => isSubArcParam_id) (fun _ _ _ => rfl) hηφ
  have h : subArcEquiv o hη hφ R A = (subArcEquiv o hη hθ R A).trans e := by
    refine eq_of_forall_subRect hη hφ (fun _ _ _ => rfl)
      (fun _ _ _ _ _ hp hν => subArcEquiv_mk o hη hφ R A hp hν) fun n m b a ν hp hν => ?_
    obtain ⟨ν₁, hν₁, -, -⟩ := hp.exists_isSubBandParam hη hθ
      (ξ' := fun i t => η i (θ i t)) fun _ _ _ => rfl
    have hp₁ := hν₁.isRelLinkParam hp hη
    obtain ⟨ν₂, hν₂, -, -⟩ := hp₁.exists_isSubBandParam hηθ hψ hηφ
    rw [LinearEquiv.trans_apply, subArcEquiv_mk o hη hθ R A hp hν₁, he _ _ b _ ν₂ hp₁ hν₂]
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A
      ((hν₁.comp hν₂).relBandIsotopic hν hp hη)
  rw [h, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he _ _ b a ν hp hν]

end Equiv

section Family

variable (o : Manifold.Orientation I W) {η : Fin k → ℝ → W} (hη : IsFramedPoints I univ η)
  (R : Type*) [CommRing R] (A : Rˣ) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
  {θ : ℝ → Fin k → ℝ → ℝ} {i₀ i₁ : Fin m → Fin k}

/-- The class of a moving link does not change while the sub-arcs of the framed points `η` on which
it ends all contain one system of sub-arcs. -/
theorem subArcEquiv_symm_mk_eq_of_forall_mem
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hθ : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => θ q.1 i q.2) (univ ×ˢ Icc (-1) 1))
    (hθs : ∀ v i, IsSubArcParam (θ v i))
    (hp : ∀ v, IsRelLinkParam I univ (fun i t => η i (θ v i t)) (b v) (a v))
    (hi : ∀ v j, ∀ t ∈ Icc (-1 : ℝ) 1, a v j (0, t) = η (i₀ j) (θ v (i₀ j) (-t)) ∧
      a v j (1, t) = η (i₁ j) (θ v (i₁ j) t))
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ i, IsSubArcParam (φ i))
    (hφθ : ∀ v i, ∀ t ∈ Icc (-1 : ℝ) 1, φ i t ∈ Icc (θ v i (-1)) (θ v i 1)) :
    (subArcEquiv o hη (hθs 0) R A).symm (Directed.RelSkeinModule.mk o univ _ R A
        (bandSet (b 0) ∪ arcSet (a 0))) =
      (subArcEquiv o hη (hθs 1) R A).symm (Directed.RelSkeinModule.mk o univ _ R A
        (bandSet (b 1) ∪ arcSet (a 1))) := by
  choose ψ hψ hψs hθψ using fun i =>
    exists_subArcParam_family (θ := fun v => θ v i) (hθ i) (fun v => hθs v i) (hφ i)
      fun v t ht => hφθ v i t ht
  have hηθ : ∀ v, IsFramedPoints I univ fun i t => η i (θ v i t) := fun v => hη.comp_univ (hθs v)
  have hνp : ∀ v, IsSubBandParam (fun i t => η i (θ v i t)) (fun i t => η i (φ i t)) (a v)
      fun j => blendArcs (ψ (i₀ j) v) (ψ (i₁ j) v) := fun v =>
    isSubBandParam_blendArcs (hηθ v) (hi v) (ψ := fun i => ψ i v) (fun i => hψs i v)
      fun i t ht => by rw [hθψ i v t ht]
  -- the class of the sub-bands over the common sub-arcs
  have key : ∀ v, subArcEquiv o hη hφ R A ((subArcEquiv o hη (hθs v) R A).symm
      (Directed.RelSkeinModule.mk o univ _ R A (bandSet (b v) ∪ arcSet (a v)))) =
      Directed.RelSkeinModule.mk o univ (fun i t => η i (φ i t)) R A
        (bandSet (b v) ∪ arcSet (subRect (a v) fun j => blendArcs (ψ (i₀ j) v) (ψ (i₁ j) v))) :=
    fun v => subArcEquiv_subArcEquiv_symm_mk o hη R A (hθs v) hφ (fun i => hψs i v)
      (fun i t ht => (hθψ i v t ht).symm) (hp v) (hνp v)
  have hiso : Directed.RelBandIsotopic I univ (fun i t => η i (φ i t))
      (bandSet (b 0) ∪ arcSet (subRect (a 0) fun j => blendArcs (ψ (i₀ j) 0) (ψ (i₁ j) 0)))
      (bandSet (b 1) ∪ arcSet (subRect (a 1) fun j => blendArcs (ψ (i₀ j) 1) (ψ (i₁ j) 1))) := by
    refine ⟨n, m, b, fun v => subRect (a v) fun j => blendArcs (ψ (i₀ j) v) (ψ (i₁ j) v), hb,
      fun j => ?_, fun v _ => (hνp v).isRelLinkParam (hp v) (hηθ v), rfl, rfl⟩
    have h₀ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => ψ (i₀ j) q.1 (-q.2.2))
        (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
      (hψ (i₀ j)).comp (f := fun q : ℝ × ℝ × ℝ => ((q.1, -q.2.2) : ℝ × ℝ)) (by fun_prop)
        fun q hq => ⟨mem_univ _, neg_le_neg hq.2.2.2, neg_le.1 hq.2.2.1⟩
    have h₁ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => ψ (i₁ j) q.1 q.2.2)
        (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
      (hψ (i₁ j)).comp (f := fun q : ℝ × ℝ × ℝ => ((q.1, q.2.2) : ℝ × ℝ)) (by fun_prop)
        fun q hq => ⟨mem_univ _, hq.2.2⟩
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
    have hν : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => blendArcs (ψ (i₀ j) q.1) (ψ (i₁ j) q.1) q.2)
        (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
      ((contDiff_const.sub hs).contDiffOn.mul h₀.neg).add (hs.contDiffOn.mul h₁)
    exact (ha j).comp (contMDiffOn_iff_contDiffOn.2
      (contDiff_fst.contDiffOn.prodMk (hs.contDiffOn.prodMk hν))) fun q hq =>
      ⟨mem_univ _, hq.2.1, (hνp q.1).mem j q.2 hq.2⟩
  refine (subArcEquiv o hη hφ R A).injective ?_
  rw [key 0, key 1]
  exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hiso

/-- **The class of a link whose ends move inside the framed points `η` does not change.** -/
theorem subArcEquiv_symm_mk_eq_of_family
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hθ : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => θ q.1 i q.2) (univ ×ˢ Icc (-1) 1))
    (hθs : ∀ v i, IsSubArcParam (θ v i))
    (hp : ∀ v, IsRelLinkParam I univ (fun i t => η i (θ v i t)) (b v) (a v))
    (hi : ∀ v j, ∀ t ∈ Icc (-1 : ℝ) 1, a v j (0, t) = η (i₀ j) (θ v (i₀ j) (-t)) ∧
      a v j (1, t) = η (i₁ j) (θ v (i₁ j) t)) (u u' : ℝ) :
    (subArcEquiv o hη (hθs u) R A).symm (Directed.RelSkeinModule.mk o univ _ R A
        (bandSet (b u) ∪ arcSet (a u))) =
      (subArcEquiv o hη (hθs u') R A).symm (Directed.RelSkeinModule.mk o univ _ R A
        (bandSet (b u') ∪ arcSet (a u'))) := by
  set x : ℝ → Directed.RelSkeinModule o univ η R A := fun u => (subArcEquiv o hη (hθs u) R A).symm
    (Directed.RelSkeinModule.mk o univ _ R A (bandSet (b u) ∪ arcSet (a u))) with hx
  suffices h : IsLocallyConstant x from h.apply_eq_of_preconnectedSpace u u'
  refine (IsLocallyConstant.iff_eventually_eq x).2 fun u₀ => ?_
  have hhalf : IsSubArcParam fun t => 0 + 1 / 2 * t :=
    IsSubArcParam.affine (by norm_num) (by norm_num) (by norm_num)
  have hcont : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Continuous fun u => θ u i t := fun i t ht =>
    (hθ i).continuousOn.comp_continuous (f := fun u : ℝ => (u, t)) (by fun_prop)
      fun u => ⟨mem_univ _, ht⟩
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ i, θ u i (-1) < θ u₀ i (-1 / 2) ∧ θ u₀ i (1 / 2) < θ u i 1 := by
    refine eventually_all.2 fun i => ?_
    exact ((hcont i _ hm).tendsto u₀ |>.eventually_lt_const
      ((hθs u₀ i).strictMonoOn hm (by norm_num) (by norm_num))).and
      ((hcont i _ hp1).tendsto u₀ |>.eventually_const_lt
        ((hθs u₀ i).strictMonoOn (by norm_num) hp1 (by norm_num)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu
  -- a time which runs from `u₀` to `u` inside the ball
  set τ : ℝ → ℝ := fun v => u₀ + Real.smoothTransition v * (u - u₀) with hτ
  have hτs : ContDiff ℝ ∞ τ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hτb : ∀ v, τ v ∈ Metric.ball u₀ ε := fun v => by
    rw [Metric.mem_ball, Real.dist_eq] at hu ⊢
    rw [hτ, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg v)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one v)).trans_lt hu
  have key := subArcEquiv_symm_mk_eq_of_forall_mem o hη R A (b := fun v => b (τ v))
    (a := fun v => a (τ v)) (θ := fun v => θ (τ v)) (i₀ := i₀) (i₁ := i₁)
    (fun i => (hb i).comp (((hτs.comp contDiff_fst).prodMk contDiff_snd).contMDiff))
    (fun j => (ha j).comp (((hτs.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn)
      fun q hq => ⟨mem_univ _, hq.2⟩)
    (fun i => (hθ i).comp (((hτs.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
      fun q hq => ⟨mem_univ _, hq.2⟩)
    (fun v i => hθs (τ v) i) (fun v => hp (τ v)) (fun v j t ht => hi (τ v) j t ht)
    (φ := fun i => θ u₀ i ∘ fun t => 0 + 1 / 2 * t) (fun i => (hθs u₀ i).comp hhalf)
    fun v i t ht => by
      have h1 := hball _ (hτb v) i
      have h2 : 0 + 1 / 2 * t ∈ Icc (-1 : ℝ) 1 := hhalf.2.2 ht
      have hmono := (hθs u₀ i).strictMonoOn.monotoneOn
      exact ⟨h1.1.le.trans (hmono (by norm_num) h2 (by linarith [ht.1])),
        (hmono h2 (by norm_num) (by linarith [ht.2])).trans h1.2.le⟩
  have h0 : τ 0 = u₀ := by simp [hτ]
  have h1 : τ 1 = u := by simp [hτ]
  change x (τ 0) = x (τ 1) at key
  rw [h0, h1] at key
  exact key.symm

end Family

end MixedLemmas.Skein
