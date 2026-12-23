/-
The crossing relation of the classical values of links.
-/
import Canon.Lemmas.Skein.RibbonSurgery.CrossingValue
import Canon.Lemmas.Skein.RogerYang.Classical.BandProduct
import Canon.Lemmas.Skein.RogerYang.Classical.EndTransport
import Canon.Lemmas.Skein.RogerYang.Classical.PuncturesLift
import Canon.Lemmas.Skein.RogerYang.Classical.StandingPieces
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Surface.TypeCompact
import Canon.Skein.RogerYang

/-!
# The crossing relation of the classical values

A depth puts the links of a punctured surface among the boundary tangles of a lifted thickened
surface, where the matrices of strips are a transport whose band values are the classical values.
So surgery at a crossing turns the identity between the matrices of the six strips in the ball
into the relation between the values of a crossing and of its two smoothings.

## Main statements

* `Skein.RogerYang.Classical.isStripTransport_linkStripMatrix`: the transport.
* `Skein.RogerYang.Classical.linkValue_crossingTriple`: **the crossing relation**.
-/

open scoped Manifold ContDiff MatrixGroups Matrix
open UpperHalfPlane Set Topology Teichmuller Skein.FrameSign
open Skein.RibbonSurgery
  (IsStrip IsStripTransport IsImmersedBall PortPairing crossing_value_eq_add)
open Skein.RibbonSurgery.SmoothingPieces (IsSpeedChange)

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {U : Type*} [TopologicalSpace U] {ι : U → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → U} {Γ : Subgroup SL(2, ℝ)} {h : Puncture ι → ℝ}
  {E : ∀ v, EndModel ι j N p Γ v (h v)} {σ : Sbar → ℍ} {d : Sbar → ℝ}

/-- The complex matrix of a strip of the lifted thickened surface. -/
def liftStripMatrix (E : ∀ v, EndModel ι j N p Γ v (h v)) (σ : Sbar → ℍ)
    (S : ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ) (ℓ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (linkStripMatrix E σ (punctureProj ∘ S) ℓ).map Complex.ofRealHom

omit [TopologicalSpace U] in
/-- A strip of lifted points projects to a strip of a link. -/
theorem isLinkStrip_punctureProj (hd : IsPunctureDepth (range ι)ᶜ d)
    {S : ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ} {ℓ : ℝ}
    (hS : IsStrip (punctureModel.prod 𝓘(ℝ, ℝ)) (range (punctureLift d)) S ℓ) :
    IsLinkStrip ι (punctureProj ∘ S) ℓ := by
  have hsm := contMDiff_punctureProj.comp_contMDiffOn hS.contMDiffOn
  refine ⟨⟨hS.pos, hsm, fun z hz => injective_mfderivWithin_of_comp hd.contMDiff_punctureLift
    ((hsm z hz).mdifferentiableWithinAt (by simp)) (uniqueMDiffOn_rect hS.pos z hz) hz
    (fun q hq => (punctureLift_punctureProj (hS.mapsTo hq)).symm)
    (hS.injective_mfderivWithin z hz), mapsTo_univ _ _, fun x _ t _ hb => ?_⟩, fun x hx => ?_⟩
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  · by_contra hn
    refine hS.notMem_boundary x hx 0 (by norm_num) ?_
    obtain ⟨q, hq⟩ := hS.mapsTo (mk_zero_mem_rect (Ioo_subset_Icc_self hx))
    rw [← hq]
    refine hd.mem_boundary_punctureLift.2 ?_
    rwa [Function.comp_apply, ← hq, punctureProj_punctureLift] at hn

variable [IsManifold (𝓡 2) ∞ Sbar]
  (hι : IsOpenEmbedding ι) (hΓ : IsSpinGroup ι j N p Γ) (hσ : IsLiftSection ι p σ)
  (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
  (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
  (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
include hι hΓ hσ hτ hj hN

/-- **The matrices of strips of links form a transport** on the lifted thickened surface. -/
theorem isStripTransport_linkStripMatrix (hd : IsPunctureDepth (range ι)ᶜ d) :
    IsStripTransport (punctureModel.prod 𝓘(ℝ, ℝ)) (range (punctureLift d)) (liftStripMatrix E σ)
      (fun b => (liftStripMatrix E σ b 1).trace) (fun b => liftStripMatrix E σ b 1 0 0) where
  congr S S' ℓ hS e := by
    rw [liftStripMatrix, liftStripMatrix, linkStripMatrix_congr hι hΓ hσ
      (S' := punctureProj ∘ S') (isLinkStrip_punctureProj hd hS)
      fun q hq => congrArg punctureProj (e hq)]
  transpose S ℓ hS := by
    rw [liftStripMatrix, liftStripMatrix, ← Matrix.transpose_map,
      ← linkStripMatrix_reverse hι hΓ hσ hτ (isLinkStrip_punctureProj hd hS)]
    rfl
  mul S a b ha hb hS := by
    rw [liftStripMatrix, liftStripMatrix, liftStripMatrix, ← Matrix.map_mul,
      linkStripMatrix_mul hι hΓ hσ hτ hj hN ha hb (isLinkStrip_punctureProj hd hS)]
    rfl
  closed b hb hT ℓ hℓ := by
    obtain ⟨hs, -, himm, -, hint⟩ := hb
    have hS : IsStrip (punctureModel.prod 𝓘(ℝ, ℝ)) (range (punctureLift d)) b 1 := by
      refine ⟨one_pos, (hs 0).contMDiffOn, fun z hz => ?_, fun z hz => hT ⟨mem_univ _, hz.2⟩,
        fun x _ t ht hbd => ?_⟩
      · rw [mfderivWithin_eq_mfderiv (uniqueMDiffOn_rect one_pos z hz)
          ((hs 0).mdifferentiableAt (by simp))]
        exact himm 0 z.1 z.2 (abs_le.2 hz.2)
      · exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hint 0 x t (abs_le.2 ht)) hbd
    refine congrArg Matrix.trace ?_
    rw [liftStripMatrix, liftStripMatrix, ← linkStripMatrix_scale hι hΓ hσ hτ
      (isLinkStrip_punctureProj hd hS) (inv_pos.2 hℓ) (inv_mul_cancel₀ hℓ.ne')]
    simp only [Function.comp_def, div_eq_inv_mul]
  entry b hb hT ℓ hℓ := by
    obtain ⟨-, hs, himm, -, hbd, -⟩ := hb
    have hS : IsStrip (punctureModel.prod 𝓘(ℝ, ℝ)) (range (punctureLift d)) b 1 :=
      ⟨one_pos, hs 0, himm 0, hT, fun x hx t ht hb => by
        rcases (hbd 0 (x, t) ⟨Ioo_subset_Icc_self hx, ht⟩).1 hb with e | e <;> simp only at e <;>
          linarith [hx.1, hx.2]⟩
    refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) ?_
    rw [liftStripMatrix, liftStripMatrix, ← linkStripMatrix_scale hι hΓ hσ hτ
      (isLinkStrip_punctureProj hd hS) (inv_pos.2 hℓ) (inv_mul_cancel₀ hℓ.ne')]
    simp only [Function.comp_def, div_eq_inv_mul]

omit hι hσ hj hN hΓ hτ [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace U] in
/-- The matrix of a ribbon in the ball is its matrix over the punctured surface. -/
theorem liftStripMatrix_ball {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    (hV : ∀ q ∈ standardBall, (φ q).1 ∈ range ι) {e : ℝ} {G : PortPairing} {lam : Fin 4 → ℝ}
    (hlam : ∀ c, 0 < lam c) {θ : Fin 2 → ℝ → ℝ}
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r)) (r : Fin 2)
    (x y : Fin 2) :
    liftStripMatrix E σ (fun q => punctureBall φ (G.ribbon r (θ r q.1, e * q.2)))
        (ballLen lam G r) x y =
      ((stripMatrix ι j N p Γ σ (ballStrip φ e G θ r) (ballLen lam G r) x y : ℝ) : ℂ) := by
  have h : ∀ u, |u| ≤ 3 → (φ (G.ribbon r (u, e * 0))).1 ∈ range ι := fun u hu =>
    hV _ ((G.mem_standardBall_iff r u _ (by norm_num)).2 hu)
  have h₀ : (ballStrip φ e G θ r (0, 0)).1 ∈ range ι := h _ (by
    rw [(hθ r).apply_zero (hlam _)]
    norm_num)
  have h₁ : (ballStrip φ e G θ r (ballLen lam G r, 0)).1 ∈ range ι := h _ (by
    rw [(hθ r).apply_len (hlam _)]
    norm_num)
  change ((linkStripMatrix E σ (ballStrip φ e G θ r) (ballLen lam G r) x y : ℝ) : ℂ) = _
  rw [linkStripMatrix, if_pos h₀, if_pos h₁]

variable [T2Space Sbar]

/-- The values of the bands of a link are the values of the transport. -/
theorem prod_liftStripMatrix (hfin : (range ι)ᶜ.Finite) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ}
    {a : Fin m → ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ}
    (hl : IsLinkParam (range ι)ᶜ (fun i => punctureProj ∘ c i) fun k => punctureProj ∘ a k) :
    ((∏ i, (liftStripMatrix E σ (c i) 1).trace) * ∏ k, liftStripMatrix E σ (a k) 1 0 0) =
      (∏ i, knotValue ι j N p Γ (punctureProj ∘ c i)) *
        ∏ k, arcBandValue E (punctureProj ∘ a k) := by
  have hV : ∀ i s, ((punctureProj ∘ c i) (s, (0 : ℝ))).1 ∈ range ι := fun i s =>
    not_not.1 (hl.2.1 _ ⟨i, s, 0, by norm_num, rfl⟩)
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [← trace_linkStripMatrix (E := E) hι hΓ hσ hl.1 hV i, Matrix.trace_fin_two,
      Matrix.trace_fin_two, Complex.ofReal_add]
    rfl
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [← linkStripMatrix_arc hι hΓ hσ hτ hj hN hfin (hl.single_rect k)]
    rfl

omit hι hΓ hσ hτ hj hN

/-- **The crossing relation.**  A functional that gives every link the product of the classical
values of its knots and arcs is additive at crossings. -/
theorem linkValue_crossingTriple {o : Manifold.Orientation (𝓡 2) Sbar} {g n : ℕ}
    (hι : Surface.IsPuncturedSurface ι g n)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hΓ : IsSpinGroup ι j N p Γ) (E : ∀ v, EndModel ι j N p Γ v (h v))
    {W : Link (range ι)ᶜ → ℂ}
    (hW : ∀ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam (range ι)ᶜ c a → L.1 = bandSystemSet c a →
        W L = (∏ i, knotValue ι j N p Γ (c i)) * ∏ k, arcBandValue E (a k))
    {Lp LA LB : Link (range ι)ᶜ} (hT : IsCrossingTriple o Lp LA LB) :
    W Lp = W LA + W LB := by
  classical
  obtain ⟨hS, hιo, hfin, -⟩ := hι
  have : CompactSpace Sbar := hS.compactSpace
  have hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x) := by
    intro x
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    refine congrArg Prod.fst (hτ.injective (x, (0 : ℝ)) (v, (0 : ℝ)) ?_)
    change WithLp.ofLp (D v) + (0 : ℝ) • WithLp.ofLp (N x) = 0
    rw [hv, zero_smul, add_zero, WithLp.ofLp_zero]
  have hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x) := by
    intro x hx
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x
    obtain ⟨v, hv⟩ : N x ∈ range D := hx
    refine one_ne_zero (congrArg Prod.snd (hτ.injective (x, (0 : ℝ)) (-v, (1 : ℝ)) ?_))
    change WithLp.ofLp (D (-v)) + (1 : ℝ) • WithLp.ofLp (N x) = 0
    rw [map_neg, hv, one_smul, WithLp.ofLp_neg, neg_add_cancel]
  obtain ⟨σ, hσ⟩ := exists_isLiftSection hιo.injective hΓ.isUniformization
  obtain ⟨φ, hφ, hball, ⟨n₀, m₀, c, a, hca, hset, hover, hunder⟩, hp, hA, hB, hoA, hoB⟩ := hT
  have hφi : IsImmersedBall ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ := .of_isOrientedBall hφ
  have hφV : ∀ q ∈ standardBall, (φ q).1 ∈ range ι := fun q hq => not_not.1 (hball q hq)
  -- a depth that is `1` under the ball
  obtain ⟨d, hd, hd1⟩ := exists_isPunctureDepth (V := (range ι)ᶜ) hfin
    ((isCompact_standardBall.image hφi.contMDiff.continuous).image continuous_fst)
    (disjoint_left.2 fun x hx hxV => by
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hx
      exact hxV (hφV q hq))
  have heq : EqOn (punctureBall φ) (punctureLift d ∘ φ) standardBall :=
    punctureBall_eqOn fun q hq => hd1 _ ⟨φ q, ⟨q, hq, rfl⟩, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := punctureBall_isBall hφi.contMDiff hφi.injective_mfderiv hφi.injOn
  have hφ' : IsImmersedBall (punctureModel.prod 𝓘(ℝ, ℝ)) (punctureBall φ) := ⟨h1, h2, h3, h4⟩
  have hinj : Function.Injective (punctureLift (Sbar := Sbar) d) := fun x y e => by
    rw [← punctureProj_punctureLift d x, e, punctureProj_punctureLift]
  have himage : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), A ⊆ standardBall →
      punctureBall φ '' A = punctureLift d '' (φ '' A) := fun A hA => by
    rw [image_image]
    exact image_congr fun q hq => heq (hA hq)
  -- the functional on sets of lifted points
  let W' : Set ((Sbar × EuclideanHalfSpace 1) × ℝ) → ℂ := fun A =>
    if hA : ∃ L : Link (range ι)ᶜ, L.1 = punctureProj '' A then W hA.choose else 0
  have hW' : ∀ L : Link (range ι)ᶜ, W' (punctureLift d '' L.1) = W L := fun L => by
    have e : L.1 = punctureProj '' (punctureLift d '' L.1) := by
      simp only [image_image, punctureProj_punctureLift, image_id']
    have hA : ∃ L' : Link (range ι)ᶜ, L'.1 = punctureProj '' (punctureLift d '' L.1) := ⟨L, e⟩
    simp only [W', dif_pos hA]
    exact congrArg W (Subtype.ext (hA.choose_spec.trans e.symm))
  have hprod : ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ)
      (a : Fin m → ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ),
      IsTangleParam punctureModel (punctureEnds (range ι)ᶜ) c a →
      bandSystemSet c a ⊆ range (punctureLift d) →
      W' (bandSystemSet c a) = (∏ i, (liftStripMatrix E σ (c i) 1).trace) *
        ∏ k, liftStripMatrix E σ (a k) 1 0 0 := by
    intro n m c a hca hr
    obtain ⟨hl, hs⟩ := isLinkParam_punctureProj hca hd hr
    rw [prod_liftStripMatrix hιo hΓ hσ hτ hj hN hfin hl,
      ← hW ⟨_, n, m, _, _, hl, rfl⟩ n m _ _ hl rfl, ← hW' ⟨_, n, m, _, _, hl, rfl⟩]
    refine congrArg W' ?_
    simp only [hs, image_image]
    exact ((image_congr fun x hx => punctureLift_punctureProj (hr hx)).trans (image_id _)).symm
  -- parametrisations and strips of the three lifted links
  have hlink : ∀ L : Link (range ι)ᶜ, ∃ (n m : ℕ)
      (c : Fin n → ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ)
      (a : Fin m → ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ),
      IsTangleParam punctureModel (punctureEnds (range ι)ᶜ) c a ∧
        punctureLift d '' L.1 = bandSystemSet c a := fun L => by
    obtain ⟨n, m, c, a, h, e⟩ := L.2
    refine ⟨n, m, _, _, h.isTangleParam_punctureLift hd hfin, ?_⟩
    rw [e]
    exact (TangleStack.bandSystemSet_comp (punctureLift d) c a).symm
  have hstrip : ∀ R : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, R z ∈ standardBall) →
      (IsCrossStrip c φ R ∨ IsArcCrossStrip a φ R) →
      IsCrossStrip (fun i => punctureLift d ∘ c i) (punctureBall φ) R ∨
        IsArcCrossStrip (fun k => punctureLift d ∘ a k) (punctureBall φ) R := by
    rintro R hR (⟨i, t₀, w, e, hw, he, H⟩ | ⟨i, t₀, w, e, hw, he, H⟩)
    · refine Or.inl ⟨i, t₀, w, e, hw, he, fun t ht s hs => ?_⟩
      simp only [heq (hR (t, s) ⟨ht, hs⟩), Function.comp_apply, H t ht s hs]
    · refine Or.inr ⟨i, t₀, w, e, hw, he, fun t ht s hs => ?_⟩
      obtain ⟨l₀, l₁, e'⟩ := H t ht s hs
      refine ⟨l₀, l₁, ?_⟩
      simp only [heq (hR (t, s) ⟨ht, hs⟩), Function.comp_apply, e']
  have hin : ∀ (L : Link (range ι)ᶜ) (A : Set (EuclideanSpace ℝ (Fin 3))),
      L.1 ∩ φ '' standardBall = φ '' (A ∩ standardBall) →
      punctureLift d '' L.1 ∩ punctureBall φ '' standardBall =
        punctureBall φ '' (A ∩ standardBall) := fun L A e => by
    rw [himage _ subset_rfl, himage _ inter_subset_right, ← image_inter hinj, e]
  have hout : ∀ L : Link (range ι)ᶜ, Lp.1 \ φ '' standardBall = L.1 \ φ '' standardBall →
      punctureLift d '' Lp.1 \ punctureBall φ '' standardBall =
        punctureLift d '' L.1 \ punctureBall φ '' standardBall := fun L e => by
    rw [himage _ subset_rfl, ← image_sdiff hinj, ← image_sdiff hinj, e]
  have : T2Space (EuclideanHalfSpace 1) := inferInstanceAs (T2Space (Subtype _))
  rw [← hW' Lp, ← hW' LA, ← hW' LB]
  refine crossing_value_eq_add (isStripTransport_linkStripMatrix hιo hΓ hσ hτ hj hN hd) hprod hφ'
    ((himage _ subset_rfl).subset.trans (image_subset_range _ _)) (image_subset_range _ _)
    ⟨n₀, m₀, _, _, hca.isTangleParam_punctureLift hd hfin,
      by rw [hset]; exact (TangleStack.bandSystemSet_comp (punctureLift d) c a).symm,
      hstrip _ (fun z hz => overRibbon_mem_standardBall hz) hover,
      hstrip _ (fun z hz => underRibbon_mem_standardBall hz) hunder⟩
    (hin Lp _ hp) (hlink LA) (hin LA _ hA) (hout LA hoA) (hlink LB) (hin LB _ hB) (hout LB hoB) ?_
  intro lam e θP θA θB hlam he hθP hθA hθB i
  have key := stripMatrix_ballStrip_crossing hιo hΓ.isUniformization hΓ.neg_one_notMem hσ hτ hφi
    he hφV hlam hθP hθA hθB i
  simp only at key ⊢
  rw [liftStripMatrix_ball hφV hlam hθP, liftStripMatrix_ball hφV hlam hθP,
    liftStripMatrix_ball hφV hlam hθA, liftStripMatrix_ball hφV hlam hθA,
    liftStripMatrix_ball hφV hlam hθB, liftStripMatrix_ball hφV hlam hθB]
  exact_mod_cast key

end Skein.RogerYang.Classical

end
