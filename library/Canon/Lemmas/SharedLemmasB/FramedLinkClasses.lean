/-
Framed links with a normal field against framed links given by annuli.
-/
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Skein.CoreLink
import Canon.Lemmas.Skein.FramingPushoff

/-!
# The class of a framed link of Euclidean space determines its curves and its field

A framed link of `ℝ³` in the sense of `Knot.FramedLink`, curves with a normal field, sweeps out a
framed link in the sense of `Skein.FramedLink`, a union of embedded annuli, whose isotopy class is
`Knot.FramedLink.skeinClass`. Two framed links have one class exactly when, after a change of the
numbering and of the directions of the components, they are isotopic with their fields.

## Main definitions

* `SharedLemmasB.FramedLinks.reorient`: a framed link with some components run backwards.

## Main results

* `SharedLemmasB.FramedLinks.skeinClass_eq_iff`: the framed links with one class.
-/

open Set Knot Skein GaussLinking
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.FramedLinks

variable {n : ℕ}

/-- A framed link with some components run backwards. -/
def reorient {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Knot.FramedLink F n)
    (ε : Fin n → Bool) : Knot.FramedLink F n where
  toLink := K.toLink.reorient ε
  framing i t := K.framing i (Link.flip (ε i) t)
  contDiff_framing' i :=
    (K.contDiff_framing i).comp (contMDiff_iff_contDiff.1 (Link.contMDiff_flip (ε i)))
  periodic_framing' i t := by
    cases ε i
    · exact K.periodic_framing i t
    · simp only [Link.flip_true, neg_add]
      exact (K.periodic_framing i).sub_eq (-t)
  not_tangent' i t c h := by
    change K.framing i (Link.flip (ε i) t) =
      c • deriv (fun t => K.toFun i (Link.flip (ε i) t)) t at h
    cases hε : ε i <;> rw [hε] at h
    · exact K.not_tangent i t c h
    · refine K.not_tangent i (-t) (-c) (h.trans ?_)
      simp only [Link.flip_true]
      rw [deriv_comp_neg, smul_neg, neg_smul]

/-- The self-linking integral of a band. -/
def edgeLinking (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) : ℝ :=
  gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1))

/-- Links whose components run inside those of a link differ from it by the directions. -/
theorem exists_reorient_isotopic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L L' : Link 𝓘(ℝ, F) F n) (h : ∀ i, range (L' i) ⊆ range (L i)) :
    ∃ ε, (L.reorient ε).IsotopicB L' := by
  choose τ c hval hc hd using fun i =>
    Link.exists_ne_zero_smul_deriv_of_range_subset (L.contDiff i) (L.periodic i)
      (L.deriv_ne_zero i) (fun _ _ h => (L.injective h).2) (L'.contDiff i) (h i)
      (L'.deriv_ne_zero i 0)
  refine ⟨fun i => decide (c i < 0), Link.isotopic_of_range_subset _ L' (fun i => ?_) fun i => ?_⟩
  · rintro _ hx
    obtain ⟨t, rfl⟩ := h i hx
    exact ⟨Link.flip (decide (c i < 0)) t, by rw [Link.reorient_apply, Link.flip_flip]⟩
  · by_cases h : c i < 0
    · have hfun : (L.reorient fun i => decide (c i < 0)) i = fun t => L i (-t) := by
        funext t
        simp [Link.flip, h]
      refine ⟨0, -τ i, ?_, -c i, by linarith, ?_⟩
      · simp only [hfun, neg_neg, hval]
      · rw [hfun, deriv_comp_neg, neg_neg, smul_neg, neg_smul, neg_neg, hd]
    · have hfun : (L.reorient fun i => decide (c i < 0)) i = L i := by
        funext t
        simp [Link.flip, h]
      exact ⟨0, τ i, by rw [hfun, hval], c i, lt_of_le_of_ne (not_lt.1 h) (hc i).symm,
        by rw [hfun, hd]⟩

/-- The cores and the self-linking integrals of a family of bands are those of a framed link, up to
the numbering and the directions of the components. -/
def Matches (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : Fin n → ℝ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (σ : Equiv.Perm (Fin n))
      (ε : Fin n → Bool),
    ((L.reindex σ).reorient ε).IsotopicB (Knot.FramedLink.ofBands b hb).toLink ∧
      ∀ i, edgeLinking b i = e (σ i)

variable {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {e : Fin n → ℝ}
  {b b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- An isotopy of bands keeps the matching. -/
theorem Matches.of_family {F : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u)) :
    Matches L e (F 0) ↔ Matches L e (F 1) := by
  have h := isotopic_ofBands_of_family F hF hb
  have h' : ∀ i, edgeLinking (F 0) i = edgeLinking (F 1) i := fun i =>
    gaussLinking_edgeCurve_eq_of_family hF hb i i
  exact ⟨fun ⟨_, σ, ε, h₁, h₂⟩ => ⟨_, σ, ε, h₁.trans h, fun i => (h' i).symm.trans (h₂ i)⟩,
    fun ⟨_, σ, ε, h₁, h₂⟩ => ⟨_, σ, ε, h₁.trans h.symm, fun i => (h' i).trans (h₂ i)⟩⟩

/-- The matching depends on the set swept out by the bands. -/
theorem Matches.of_bandSet_eq (h : Matches L e b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b') (hs : bandSet b' = bandSet b) :
    Matches L e b' := by
  obtain ⟨hb, σ, δ, h₁, h₂⟩ := h
  obtain ⟨ε, τ, d, Θp, Θm, hτ, hd, hΘp, hΘm, hsp, hsm, hP, hN⟩ :=
    hb'.isEdgePresentation.exists_reparam hb (hb'.iUnion_range_annulus.trans hs)
  have hτabs : ∀ i, |τ i| ≤ 1 := fun i => by
    rcases hτ i with hx | hx <;> rw [hx] <;> norm_num
  -- the cores are moved to the edges
  have h₃ : (Knot.FramedLink.ofBands b hb).toLink.IsotopicB
      (hb.levelLink (fun i => τ (ε.symm i)) fun i => hτabs _) := by
    rw [← hb.levelLink_zero]
    exact hb.isotopic_levelLink _ _ _ _
  have h₄ : (hb'.levelLink (fun _ => 1) (fun _ => by simp)).IsotopicB
      (Knot.FramedLink.ofBands b' hb').toLink := by
    rw [← hb'.levelLink_zero]
    exact hb'.isotopic_levelLink _ _ _ _
  obtain ⟨δ', h₅⟩ := exists_reorient_isotopic
    ((hb.levelLink (fun i => τ (ε.symm i)) fun i => hτabs _).reindex ε)
    (hb'.levelLink (fun _ => 1) (fun _ => by simp)) fun k => by
      change _ ⊆ range (hb.levelLink (fun i => τ (ε.symm i)) (fun i => hτabs _) (ε k))
      rw [hb'.range_levelLink, hb.range_levelLink]
      rintro _ ⟨s, rfl⟩
      refine ⟨Θp k s, ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact (coords3_injective (hP k s)).symm
  refine ⟨hb', σ * ε, fun i => xor (δ (ε i)) (δ' i), ?_, fun k => ?_⟩
  · have h₆ : (L.reindex (σ * ε)).reorient (fun i => xor (δ (ε i)) (δ' i)) =
        (((L.reindex σ).reorient δ).reindex ε).reorient δ' := by
      ext i t
      simp only [Link.reorient_apply, Link.reindex_apply, Equiv.Perm.coe_mul, Function.comp_apply]
      cases δ (ε i) <;> cases δ' i <;> simp [Link.flip]
    rw [h₆]
    exact ((((h₁.trans h₃).reindex ε).reorient δ').trans h₅).trans h₄
  · refine Eq.trans ?_ (h₂ (ε k))
    have hne : τ k ≠ -τ k := by
      rcases hτ k with hx | hx <;> rw [hx] <;> norm_num
    have hdd : (d k : ℝ) * d k = 1 := by
      rcases hd k with hx | hx <;> rw [hx] <;> norm_num
    rw [edgeLinking, funext (hP k), funext (hN k), gaussLinking_comp_reparam_of_degree
      (hb.contDiff_edgeCurve_apply (ε k) (τ k) ENat.LEInfty.out)
      (hb.contDiff_edgeCurve_apply (ε k) (-τ k) ENat.LEInfty.out)
      (fun s => hb.edgeCurve_add_one _ _ s) (fun s => hb.edgeCurve_add_one _ _ s)
      (fun s t => hb.edgeCurve_ne (hτabs k) (by rw [abs_neg]; exact hτabs k) (Or.inr hne) s t)
      (hΘp k) (hΘm k) (hd k) (hd k) (hsp k) (hsm k), hb.gaussLinking_edgeCurve_sign (ε k) (hτ k),
      hdd, one_mul]
    rfl

/-- Isotopic framed links match the same framed links. -/
theorem exists_matches_iff_of_isotopic
    {A B : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : A.IsotopicB B) :
    (∃ b, Matches L e b ∧ (A : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b) ↔
      ∃ b, Matches L e b ∧ (B : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b := by
  induction h with
  | rel A B h =>
    obtain ⟨m, F, hF, hb, h₀, h₁⟩ := h
    constructor
    · rintro ⟨b, hm, hA⟩
      obtain rfl := (hm.choose).card_eq_of_bandSet_eq (hb 0 (by simp)) (h₀.symm.trans hA)
      exact ⟨F 1, (Matches.of_family hF hb).1
        (hm.of_bandSet_eq (hb 0 (by simp)) (h₀.symm.trans hA)), h₁⟩
    · rintro ⟨b, hm, hB⟩
      obtain rfl := (hm.choose).card_eq_of_bandSet_eq (hb 1 (by simp)) (h₁.symm.trans hB)
      exact ⟨F 0, (Matches.of_family hF hb).2
        (hm.of_bandSet_eq (hb 1 (by simp)) (h₁.symm.trans hB)), h₀⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The directions of the components do not change the class. -/
theorem skeinClass_reorient {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Knot.FramedLink F n) (ε : Fin n → Bool) : (reorient K ε).skeinClass = K.skeinClass := by
  obtain ⟨w, hw, hband⟩ := K.exists_pos_isBandFamily
  have h := hband w hw le_rfl
  have hs : ∀ i, (bif ε i then (-1 : ℝ) else 1) = 1 ∨ (bif ε i then (-1 : ℝ) else 1) = -1 :=
    fun i => by cases ε i <;> simp
  have hb : (reorient K ε).bandOfWidth w =
      fun i p => K.bandOfWidth w i ((bif ε i then (-1 : ℝ) else 1) * p.1, p.2) := by
    funext i p
    change K.toFun i (Link.flip (ε i) _) + _ • K.framing i (Link.flip (ε i) _) = _
    cases ε i <;> simp [Link.flip, Knot.FramedLink.bandOfWidth]
  have h' : IsBandFamily 𝓘(ℝ, F) ((reorient K ε).bandOfWidth w) := hb ▸ h.mulSign hs
  rw [(reorient K ε).skeinClass_eq hw h', K.skeinClass_eq hw h]
  congr 1
  apply Skein.FramedLink.ext
  rw [Knot.FramedLink.coe_bandLink, Knot.FramedLink.coe_bandLink, hb, bandSet_mulSign _ hs]

/-- **Framed links with one class.** Two framed links of `ℝ³` given by curves with a normal field
sweep out isotopic unions of annuli exactly when they are isotopic after a change of the numbering
and of the directions of the components. -/
theorem skeinClass_eq_iff {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    K.skeinClass = K'.skeinClass ↔
      ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), (reorient (K.reindex σ) ε).IsotopicB K' := by
  constructor
  · intro hK
    obtain ⟨w, hw, hband⟩ := K.exists_pos_isBandFamily
    obtain ⟨w', hw', hband'⟩ := K'.exists_pos_isBandFamily
    have h := hband w hw le_rfl
    have h' := hband' w' hw' le_rfl
    rw [K.skeinClass_eq hw h, K'.skeinClass_eq hw' h'] at hK
    have hcore : ∀ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) {w : ℝ}
        (h : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)),
        (Knot.FramedLink.ofBands (K.bandOfWidth w) h).toLink = K.toLink := fun K w h => by
      refine Link.ext fun i θ => ?_
      change K.bandOfWidth w i (θ / (2 * Real.pi), 0) = K.toFun i θ
      rw [Knot.FramedLink.bandOfWidth_zero_right, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    have hm : Matches K.toLink (edgeLinking (K.bandOfWidth w)) (K.bandOfWidth w) :=
      ⟨h, 1, fun _ => false, by rw [hcore]; exact Link.IsotopicB.refl _, fun _ => rfl⟩
    obtain ⟨b, hb, hset⟩ := (exists_matches_iff_of_isotopic (Quotient.exact hK)).1 ⟨_, hm, rfl⟩
    obtain ⟨_, σ, ε, h₁, h₂⟩ := hb.of_bandSet_eq h' hset
    rw [hcore] at h₁
    refine ⟨σ, ε, Knot.FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq.2
      ⟨h₁, min w w', lt_min hw hw', fun x hx hx' i => ?_⟩⟩
    rw [← K'.gaussLinking_edgeCurve_bandOfWidth h' hw' hx (hx'.trans (min_le_right _ _))]
    refine Eq.trans ?_ (h₂ i).symm
    rw [edgeLinking, K.gaussLinking_edgeCurve_bandOfWidth h hw hx (hx'.trans (min_le_left _ _))]
    have hper : Function.Periodic (K.pushoff (σ i) x) (2 * Real.pi) := fun t => by
      rw [Knot.FramedLink.pushoff, K.toLink.periodic, K.periodic_framing, Knot.FramedLink.pushoff]
    refine (linkingIntegral_comp_cond (K.toLink.periodic (σ i)) hper (ε i) (ε i)).trans ?_
    cases ε i <;> simp
  · rintro ⟨σ, ε, h⟩
    rw [← h.skeinClass_eq, skeinClass_reorient, Knot.FramedLink.skeinClass_eq_of_perm (L := K)
      (K := K.reindex σ) σ (fun _ _ => rfl) fun _ _ => rfl]

end SharedLemmasB.FramedLinks
