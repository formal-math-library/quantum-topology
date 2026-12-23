import Canon.Lyubashenko.Proofs.Bichrome.SphereFormula
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureSplitting
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.LinearAlgebra.IsotropicBlock
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.AppendedCores

/-!
# Deleting red components with their meridians

Some red components of a link in open tubes, together with red meridians of theirs framed along
them, are deleted from beside a graph off the tubes for the product of the two circle factors
each: the slam-dunk is a surgery of the sphere on the pair which is the identity off the tube.

## Main results

* `Canon.RibbonValue.RedLaws.value_meridianPairs`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon.RibbonValue

open Skein.RibbonLevel
open EmbeddedRibbonGraph (IsCarriedBy)
open SolidTorus (coverManifoldOrientation)
open Link (tubeCover onSolidTorus)
open Link.IsOpenTubeFamily (sphereTube)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The quarter squeeze of the slam-dunk is the squeeze of tubes. -/
private theorem squeeze_quarter (z : ℂ) :
    BorromeanTubes.squeeze (1 / 4) z = Canon.squeeze (1 / 4) z := by
  rw [Canon.squeeze_eq (by norm_num), BorromeanTubes.squeeze,
    OpenPartialHomeomorph.univUnitBall_apply, smul_smul]

/-- A meridian framed along its component has framing number zero. -/
private theorem hasPushOffLinking_meridian {T : Link}
    {τ : Fin T.numComponents → ℝ × ℂ → E3} (h : T.IsOpenTubeFamily τ) (i : Fin T.numComponents) :
    HasPushOffLinking (fun t => τ i (0, unitPoint t))
      (fun t => fderiv ℝ (τ i) (0, unitPoint t) ((2 * π)⁻¹, 0)) 0 := by
  have hr : ∀ t, rimPoint t = unitPoint t := fun t => by
    rw [rimPoint_eq, unitPoint, Circle.coe_exp]
  have hη : ContDiff ℝ ∞ fun z : ℂ => τ i (0, z) :=
    (h.smooth i).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ z w, fderiv ℝ (fun z : ℂ => τ i (0, z)) z w = fderiv ℝ (τ i) (0, z) (0, w) :=
    fun z w => by
      have h' : HasFDerivAt (fun z : ℂ => τ i (0, z)) _ z :=
        (((h.smooth i).differentiable (by simp)) (0, z)).hasFDerivAt.comp z
          ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z))
      rw [h'.fderiv]
      rfl
  have key := hasPushOffLinking_rim_zero hη
    (fun z _ a b e => by
      rw [hd, hd] at e
      exact congrArg Prod.snd ((h.deriv_bijective i _).1 e))
    (fun a _ b _ e => (h.eq_imp i i _ _ e).2.1)
    (v := fun t => fderiv ℝ (τ i) (0, unitPoint t) ((2 * π)⁻¹, 0))
    ((((h.smooth i).fderiv_right (by norm_num)).comp
      (contDiff_const.prodMk contDiff_unitPoint)).clm_apply contDiff_const)
    (fun t => by simp only [unitPoint_add_one])
    fun t w e => by
      rw [hd, hr] at e
      have := congrArg Prod.fst ((h.deriv_bijective i _).1 e)
      simp [Real.pi_ne_zero] at this
  simpa only [hr] using key

/-- The indices of inertia of a unimodular two by two matrix with a zero on the diagonal. -/
private theorem sigma_eq_one {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.IsSymm) (h0 : A 1 1 = 0)
    (h1 : A 0 1 = 1) :
    sigPos (IntegralForm.realForm A) = 1 ∧ sigNeg (IntegralForm.realForm A) = 1 := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    (Equiv.sumComm _ _).trans finSumFinEquiv
  have he : ∀ x, e (.inl x) = 1 := fun x => by rw [Subsingleton.elim x 0]; rfl
  have h := IntegralForm.sigPos_eq_of_isotropic (A := A.submatrix e e) (hA.submatrix e) (by
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fin_two, h0, h1, hA.apply 0 1, h1]
      norm_num)
    (by
      ext x y
      show A (e (.inl x)) (e (.inl y)) = 0
      rw [he, he, h0]) rfl
  have hq : (IntegralForm.realForm (A.submatrix e e)).Equivalent (IntegralForm.realForm A) :=
    ⟨⟨LinearEquiv.funCongrLeft ℝ ℝ e.symm, fun x => by
      show IntegralForm.realForm A (x ∘ e.symm) = IntegralForm.realForm (A.submatrix e e) x
      rw [IntegralForm.realForm_eq_dotProduct, IntegralForm.realForm_eq_dotProduct,
        ← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv, comp_equiv_symm_dotProduct]⟩⟩
  rw [hq.sigPos_eq, hq.sigNeg_eq] at h
  simpa using h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The surgery of the sphere on a component in a positive tube and its meridian: it fixes a
graph off the tube, both indices of inertia are one and the meridian has framing number zero. -/
private theorem exists_slamDunk {T : Link} {τ : Fin T.numComponents → ℝ × ℂ → E3}
    {f : Fin T.numComponents → ℤ} (hτ : T.HasTubeFramings τ f) (i : Fin T.numComponents)
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p)
    (G : ClosedGraph C) (hG : ∀ q, τ i q ∉ G.1.image) :
    ∃ (P : SphereSurgery) (e : Fin 2 ≃ Fin P.link.numComponents),
      (∀ t, P.link.curve (e 0) t = T.curve i t) ∧
      (∀ t, P.link.curve (e 1) t = τ i (0, unitPoint t)) ∧
      P.link.framingNumber (e 0) = f i ∧ P.link.framingNumber (e 1) = 0 ∧
      P.link.sigmaPos = 1 ∧ P.link.sigmaNeg = 1 ∧
      IsCarriedBy (P.glue ∘ toSphereThree) G.1 (inSphere G) := by
  have hsys : IsTubeSystem τ := hτ.1.isTubeSystem
  have hΦ := hτ.1.isOrientedTube_sphereTube hsys hp
  obtain ⟨R, ψ, hψ, hfix⟩ := SlamDunk.exists_isFramedSurgeryGluing hΦ
  let F : Fin 2 → Circle × ℂ → E3 :=
    fun b => onSolidTorus (τ i) ∘ SlamDunk.pairTube (finTwoEquiv b)
  let θ : Fin 2 → ℝ × ℂ → E3 := fun b => F b ∘ tubeCover
  have hinj : Injective (onSolidTorus (τ i)) := hsys.injective_onSolidTorus i
  have hθ : IsTubeSystem θ := isTubeSystem_comp_tubeCover
    (fun b q => (SlamDunk.isLocalDiffeomorph_pairTube _ q).comp _ _
      (hsys.isLocalDiffeomorph_onSolidTorus i _))
    (fun b => hinj.comp (SlamDunk.injective_pairTube _)) fun a b p q e => by_contra fun hab =>
      disjoint_left.1 (hψ.link.disjoint (finTwoEquiv.injective.ne hab))
        (⟨p, congrArg toSphereThree e⟩ : _ ∈ range _) ⟨q, rfl⟩
  have g := hθ.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange
    (hψ.reindex finTwoEquiv).isSurgeryExchange
  have hon : ∀ q, onSolidTorus (τ i) (tubeCover q) = τ i q :=
    Link.onSolidTorus_tubeCover (hτ.1.periodic i)
  have hθ0 : θ 0 = fun q => τ i (q.1, Canon.squeeze (1 / 4) q.2) := funext fun q => by
    refine Eq.trans ?_ (hon _)
    exact congrArg (onSolidTorus (τ i)) (Prod.ext rfl (squeeze_quarter q.2))
  have hθ1 : ∀ t z, θ 1 (t, z) = τ i (Complex.arg (1 + BorromeanTubes.squeeze (1 / 4) (conj z)) /
      (2 * π), (‖1 + BorromeanTubes.squeeze (1 / 4) (conj z)‖ : ℂ) * unitPoint t) := fun t z => by
    refine Eq.trans ?_ (hon _)
    refine congrArg (onSolidTorus (τ i)) (Prod.ext ?_ rfl)
    show Circle.exp _ = Circle.exp (_ * (_ / _))
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    rfl
  -- the framings of the two tubes
  let v : Fin 2 → ℤ := ![f i, 0]
  have hc0 : ∀ t, θ 0 (t, 0) = T.curve i t := fun t => by
    simp only [hθ0, Canon.squeeze_zero, hτ.1.core]
  have hc1 : ∀ t, θ 1 (t, 0) = τ i (0, unitPoint t) := fun t => by
    rw [hθ1, map_zero, BorromeanTubes.squeeze_zero, add_zero, Complex.arg_one, zero_div,
      norm_one, Complex.ofReal_one, one_mul]
  have htub : hθ.coreLink.HasTubeFramings θ v := ⟨hθ.isOpenTubeFamily, fun b => by
    have hd : AreDisjointLoops (hθ.coreLink.curve b) fun t => θ b (t, 1) := by
      simpa using hθ.isOpenTubeFamily.areDisjointLoops b (c := 1) one_ne_zero
    refine ⟨hd, ?_⟩
    obtain rfl | rfl : b = (0 : Fin 2) ∨ b = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨b, rfl⟩
    · obtain ⟨h, hl⟩ := (hτ.shrink (δ := fun _ => 1 / 4) fun _ => by norm_num).2 i
      refine Eq.trans ?_ hl
      unfold Canon.linkingNumber
      rw [show hθ.coreLink.curve (0 : Fin 2) = T.curve i from funext hc0, hθ0]
    · refine linkingNumber_eq_of_eq_intCast _ ?_
      -- a concentric circle misses the disc of the meridian
      have hsq : BorromeanTubes.squeeze (1 / 4) (1 : ℂ) = ((1 / 4 * (√2)⁻¹ : ℝ) : ℂ) := by
        rw [squeeze_quarter, Canon.squeeze_eq (by norm_num)]
        simp [Complex.real_smul, one_add_one_eq_two]
      have hc : 1 < 1 + 1 / 4 * (√2)⁻¹ := by
        have : (0 : ℝ) < (√2)⁻¹ := by positivity
        linarith
      have hδ : (fun t => θ 1 (t, 1)) =
          fun t => τ i (0, ((1 + 1 / 4 * (√2)⁻¹ : ℝ) : ℂ) * unitPoint t) := funext fun t => by
        rw [hθ1, map_one, hsq, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.arg_ofReal_of_nonneg (by linarith), zero_div, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have hrim : (fun t => θ 1 (t, 0)) = fun t => τ i (0, rimPoint t) := funext fun t => by
        rw [hc1, rimPoint_eq, unitPoint, Circle.coe_exp]
      show gaussLinkingIntegral (fun t => θ 1 (t, 0)) (fun t => θ 1 (t, 1)) = ((0 : ℤ) : ℝ)
      rw [hrim, hδ, Int.cast_zero]
      refine gaussLinkingIntegral_eq_zero_of_disc
        (η := fun z => τ i (0, z)) ((hτ.1.smooth i).comp (contDiff_const.prodMk contDiff_id))
        (((hτ.1.smooth i).comp (contDiff_const.prodMk
          (contDiff_const.mul contDiff_unitPoint))).of_le (by simp))
        (fun t => by simp only [unitPoint_add_one]) fun z hz t e => ?_
      have h2 : z = _ := (hτ.1.eq_imp i i _ _ e).2.1
      rw [h2, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), unitPoint, Circle.norm_coe, mul_one] at hz
      linarith⟩
  let D : SpatialFramedLink :=
    ⟨hθ.coreLink, Link.tubeVector (L := hθ.coreLink) θ, hθ.isOpenTubeFamily.isFraming_tubeVector⟩
  have hD : ∀ b : Fin 2, D.framingNumber b = v b := fun b =>
    SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking (F := D) b (htub.hasPushOffLinking b)
  let P : SphereSurgery :=
    ⟨D, θ, ψ, fun b => (sphereTube τ i ∘ SlamDunk.newTube (finTwoEquiv b)) ∘ tubeCover,
      (funext hD : D.framingNumber = v).symm ▸ htub, g⟩
  refine ⟨P, Equiv.refl _, hc0, hc1, hD 0, hD 1, ?_⟩
  have hlk : D.linkingMatrix (0 : Fin 2) (1 : Fin 2) = 1 := by
    refine (D.isSymm_linkingMatrix.apply (1 : Fin 2) (0 : Fin 2)).trans ?_
    refine (dif_neg (show ¬(1 : Fin 2) = 0 by decide)).trans ?_
    have h := hτ.1.linkingNumber_tubeMeridian_of_positive (hp 0)
      (hτ.1.areDisjointLoops_tubeMeridian i i)
    rw [if_pos rfl] at h
    refine Eq.trans ?_ h
    unfold Link.linkingNumber Canon.linkingNumber
    rw [show D.curve (0 : Fin 2) = T.curve i from funext hc0,
      show D.curve (1 : Fin 2) = fun t => τ i (0, unitPoint t) from funext hc1]
  obtain ⟨hp', hn'⟩ := sigma_eq_one D.isSymm_linkingMatrix
    (by rw [show D.linkingMatrix (1 : Fin 2) (1 : Fin 2) = D.framingNumber (1 : Fin 2) from
      dif_pos rfl, hD]; rfl) hlk
  refine ⟨hp', hn', ?_⟩
  -- the surgery is the identity near the graph
  have hcl : IsClosed (sphereTube τ i '' {q | ‖q.2‖ ≤ R}) := by
    rw [show {q : Circle × ℂ | ‖q.2‖ ≤ R} = univ ×ˢ Metric.closedBall (0 : ℂ) R by ext q; simp]
    exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      hΦ.isOpenEmbedding.continuous).isClosed
  refine (show IsCarriedBy toSphereThree G.1 (inSphere G) from .of_tangentMap_eq (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) fun _ _ _ => rfl).congr fun x hx => ?_
  have hx' : x ∈ (toSphereThree ⁻¹' (sphereTube τ i '' {q | ‖q.2‖ ≤ R}))ᶜ := by
    rintro ⟨q, -, hq⟩
    exact hG _ (toSphereThree_injective hq ▸ hx)
  filter_upwards [(hcl.preimage continuous_toSphereThree).isOpen_compl.mem_nhds hx'] with y hy
  exact hfix _ hy

namespace RedLaws

variable {k : Type w} [Field k] {Z : ClosedGraph C → k} {ρ : C} {Adm : ClosedGraph C → Prop}
  {dp dm : k}

/-- A red component in a tube with a red meridian framed along it. -/
theorem value_meridianPair (hZ : RedLaws Z ρ Adm dp dm) {T : Link}
    {τ : Fin T.numComponents → ℝ × ℂ → E3} {f : Fin T.numComponents → ℤ}
    (hτ : T.HasTubeFramings τ f) (i : Fin T.numComponents) {G : ClosedGraph C} (hA : Adm G)
    (hR : ∀ q, τ i q ∉ G.1.image) (L : SpatialFramedLink) (e : Fin 2 ≃ Fin L.numComponents)
    (hcore : ∀ t, L.curve (e 0) t = T.curve i t) (hfr : L.framingNumber (e 0) = f i)
    (hmer : ∀ t, L.curve (e 1) t = τ i (0, unitPoint t))
    (hframe : ∀ t, L.framing (e 1) t = fderiv ℝ (τ i) (0, unitPoint t) ((2 * π)⁻¹, 0))
    (hd : Disjoint L.toFramedLink.image G.1.image) :
    Z (redLoops ρ G L hd) = dp * dm * Z G := by
  rcases hτ.1.preservesOrientationAt_of_tubeSign i with ⟨-, hp⟩ | ⟨-, hn⟩
  · exact key hZ hτ i hp hA hR L e hcore hfr hmer hframe hd
  -- a negative tube is turned over and the meridian run backwards
  classical
  let τ' : Fin T.numComponents → ℝ × ℂ → E3 := fun j p => τ j (p.1, conj p.2)
  have h' : T.IsOpenTubeFamily τ' := hτ.1.conjDiscs fun _ => true
  have hτ' : T.HasTubeFramings τ' f := ⟨h', fun j => by simpa [τ'] using hτ.2 j⟩
  have e' : τ' i = τ i ∘ discReflection := funext fun p => by simp [τ']
  have hp' : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
      (τ' i) p := fun p => by
    have h1 := preservesOrientationAt_neg_neg_iff.2 (hn (discReflection p))
    rw [neg_neg] at h1
    rw [e']
    exact PreservesOrientationAt.comp (g := τ i) (f := discReflection) h1
      (preservesOrientationAt_neg_cover det_discReflection_neg p)
      ((hτ.1.smooth i).differentiable (by simp) _).mdifferentiableAt
      (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  let s : Fin L.numComponents → Bool := fun j => decide (j = e 1)
  have hs0 : s (e 0) = false := by simp [s]
  have hs1 : s (e 1) = true := by simp [s]
  have hu : ∀ t, conj (unitPoint t) = unitPoint (-t) := fun t => by
    rw [unitPoint, unitPoint, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg]
  have hd' : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image := by
    rw [(L.reverseComponents s).toFramedLink_image_eq]
    exact (L.toLink.image_reverseComponents_eq s).symm ▸ L.toFramedLink_image_eq ▸ hd
  rw [← hZ.value_reverse G L s hd hd' hA]
  refine key hZ hτ' i hp' hA (fun q => hR _) (L.reverseComponents s) e (fun t => ?_)
    ((L.framingNumber_reverseComponents s _).trans hfr) (fun t => ?_) (fun t => ?_) hd'
  · show (if s (e 0) then L.curve (e 0) (-t) else L.curve (e 0) t) = _
    rw [hs0]
    exact hcore t
  · show (if s (e 1) then L.curve (e 1) (-t) else L.curve (e 1) t) = _
    rw [hs1, if_pos rfl, hmer, ← hu]
  · show (if s (e 1) then L.framing (e 1) (-t) else L.framing (e 1) t) = _
    rw [hs1, if_pos rfl, hframe, e', fderiv_comp _ ((hτ.1.smooth i).differentiable (by simp) _)
      discReflection.differentiableAt, ContinuousLinearEquiv.fderiv]
    simp [hu]
where
  key (hZ : RedLaws Z ρ Adm dp dm) {T : Link}
      {τ : Fin T.numComponents → ℝ × ℂ → E3} {f : Fin T.numComponents → ℤ}
      (hτ : T.HasTubeFramings τ f) (i : Fin T.numComponents)
      (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p)
      {G : ClosedGraph C} (hA : Adm G)
      (hR : ∀ q, τ i q ∉ G.1.image) (L : SpatialFramedLink) (e : Fin 2 ≃ Fin L.numComponents)
      (hcore : ∀ t, L.curve (e 0) t = T.curve i t) (hfr : L.framingNumber (e 0) = f i)
      (hmer : ∀ t, L.curve (e 1) t = τ i (0, unitPoint t))
      (hframe : ∀ t, L.framing (e 1) t = fderiv ℝ (τ i) (0, unitPoint t) ((2 * π)⁻¹, 0))
      (hd : Disjoint L.toFramedLink.image G.1.image) :
      Z (redLoops ρ G L hd) = dp * dm * Z G := by
    obtain ⟨P, eP, hc0, hc1, hf0, hf1, hp', hn', hcar⟩ := exists_slamDunk hτ i hp G hR
    have hLm : L.framingNumber (e 1) = 0 := by
      refine L.framingNumber_eq_of_hasPushOffLinking _ ?_
      rw [funext hmer, funext hframe]
      exact hasPushOffLinking_meridian hτ.1 i
    have hdP : Disjoint P.link.toFramedLink.image G.1.image := by
      rw [P.link.toFramedLink_image_eq]
      refine disjoint_left.2 fun x hx => ?_
      obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨b, rfl⟩ := eP.surjective b
      fin_cases b
      · exact fun hm => hR (t, 0) (by rw [hτ.1.core, ← hc0]; exact hm)
      · exact fun hm => hR _ (hc1 t ▸ hm)
    rw [hZ.congr_framingNumber hA L P.link (e.symm.trans eP) (fun j t => ?_) (fun j => ?_) hd hdP,
      hZ.value_redLoops_eq_factor_mul P G G hA hdP hcar, hp', hn', pow_one, pow_one]
    · obtain ⟨b, rfl⟩ := e.surjective j
      rw [Equiv.trans_apply, e.symm_apply_apply]
      fin_cases b
      exacts [(hc0 t).trans (hcore t).symm, (hc1 t).trans (hmer t).symm]
    · obtain ⟨b, rfl⟩ := e.surjective j
      rw [Equiv.trans_apply, e.symm_apply_apply]
      fin_cases b
      exacts [hf0.trans hfr.symm, hf1.trans hLm.symm]

/-- **Deletion.** Red components in tubes and red meridians framed along them give the product of
the two circle factors each beside a graph off those tubes. -/
theorem value_meridianPairs (hZ : RedLaws Z ρ Adm dp dm) {T : Link}
    {τ : Fin T.numComponents → ℝ × ℂ → E3} {f : Fin T.numComponents → ℤ}
    (hτ : T.HasTubeFramings τ f) {n : ℕ} (ι : Fin n → Fin T.numComponents)
    (hι : Function.Injective ι) {G : ClosedGraph C} (hA : Adm G)
    (hR : ∀ j q, τ (ι j) q ∉ G.1.image) (L : SpatialFramedLink)
    (e : Fin n ⊕ Fin n ≃ Fin L.numComponents)
    (hcore : ∀ j t, L.curve (e (.inl j)) t = T.curve (ι j) t)
    (hfr : ∀ j, L.framingNumber (e (.inl j)) = f (ι j))
    (hmer : ∀ j t, L.curve (e (.inr j)) t = τ (ι j) (0, unitPoint t))
    (hframe : ∀ j t,
      L.framing (e (.inr j)) t = fderiv ℝ (τ (ι j)) (0, unitPoint t) ((2 * π)⁻¹, 0))
    (hd : Disjoint L.toFramedLink.image G.1.image) :
    Z (redLoops ρ G L hd) = (dp * dm) ^ n * Z G := by
  induction n generalizing L with
  | zero =>
    rw [← hZ.value_congr (isIsotopic_withLoops_of_numComponents_eq_zero G L.toFramedLink
      (show L.numComponents = 0 by simpa using (Fintype.card_congr e).symm) (fun _ => ρ) hd) hA,
      pow_zero, one_mul]
  | succ n ih =>
    let a : Fin (n + n) → Fin L.numComponents := fun x =>
      e ((finSumFinEquiv.symm x).map Fin.succ Fin.succ)
    let b : Fin 2 → Fin L.numComponents := ![e (.inl 0), e (.inr 0)]
    have hb2 : Function.Injective b := by
      intro x y h
      fin_cases x <;> fin_cases y <;> first | rfl | exact absurd (e.injective h) (by simp)
    have hab : ∀ x y, a x ≠ b y := fun x y h => by
      fin_cases y <;> have h' := e.injective h <;>
        revert h' <;> rcases finSumFinEquiv.symm x with j | j <;> simp [Fin.succ_ne_zero]
    have ha : Function.Injective a := e.injective.comp
      (((Fin.succ_injective n).sumMap (Fin.succ_injective n)).comp finSumFinEquiv.symm.injective)
    have hal : ∀ j, a (finSumFinEquiv (.inl j)) = e (.inl j.succ) := fun j =>
      congrArg (fun x => e (Sum.map Fin.succ Fin.succ x)) (finSumFinEquiv.symm_apply_apply _)
    have har : ∀ j, a (finSumFinEquiv (.inr j)) = e (.inr j.succ) := fun j =>
      congrArg (fun x => e (Sum.map Fin.succ Fin.succ x)) (finSumFinEquiv.symm_apply_apply _)
    have hbij : Function.Bijective (Sum.elim a b) := by
      refine ⟨ha.sumElim hb2 hab, fun i => ?_⟩
      obtain ⟨j | j, rfl⟩ := e.surjective i <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      exacts [⟨.inr 0, rfl⟩, ⟨.inl (finSumFinEquiv (.inl j)), hal j⟩,
        ⟨.inr 1, rfl⟩, ⟨.inl (finSumFinEquiv (.inr j)), har j⟩]
    let A := L.selectComponents ⟨a, ha⟩
    let B := L.selectComponents ⟨b, hb2⟩
    let e₁ : Fin L.numComponents ≃ Fin (n + n) ⊕ Fin 2 := (Equiv.ofBijective _ hbij).symm
    obtain ⟨h₁, h₂, -, hval⟩ := hZ.split hA L.toFramedLink A.toFramedLink B.toFramedLink e₁
      (fun i => by
        obtain ⟨i, rfl⟩ := e₁.symm.surjective i
        refine Eq.trans ?_ (congrArg (Sum.elim A.toFramedLink.band B.toFramedLink.band)
          (e₁.apply_symm_apply i)).symm
        cases i <;> rfl) hd
    have hAfr : ∀ x, A.framingNumber x = L.framingNumber (a x) := fun x => rfl
    have hrec : Z (redLoops ρ G A h₁) = (dp * dm) ^ n * Z G := by
      refine ih (fun j => ι j.succ) (hι.comp (Fin.succ_injective n)) (fun j => hR j.succ) A
        finSumFinEquiv (fun j t => ?_) (fun j => ?_) (fun j t => ?_) (fun j t => ?_) h₁
      · show L.curve (a _) t = _
        exact (congrArg (fun x => L.curve x t) (hal j)).trans (hcore j.succ t)
      · rw [hAfr]
        exact (congrArg (fun x => L.framingNumber x) (hal j)).trans (hfr j.succ)
      · show L.curve (a _) t = _
        exact (congrArg (fun x => L.curve x t) (har j)).trans (hmer j.succ t)
      · show L.framing (a _) t = _
        exact (congrArg (fun x => L.framing x t) (har j)).trans (hframe j.succ t)
    rw [hval, hZ.value_meridianPair hτ (ι 0) (hZ.adm_withLoops _ h₁ hA) (fun q => ?_) B
      (Equiv.refl _) (hcore 0) (hfr 0) (hmer 0) (hframe 0) h₂, hrec]
    · ring
    rw [image_withLoops, A.toFramedLink_image_eq]
    rintro (hq | hq)
    · obtain ⟨x, t, hx⟩ := mem_iUnion.1 hq
      change L.curve (a x) t = _ at hx
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective x
      obtain j | j := j <;> simp only [a, Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr] at hx
      · rw [hcore, ← hτ.1.core] at hx
        exact Fin.succ_ne_zero j (hι (hτ.1.eq_imp _ _ _ _ hx).1)
      · rw [hmer] at hx
        exact Fin.succ_ne_zero j (hι (hτ.1.eq_imp _ _ _ _ hx).1)
    · exact hR 0 q hq

end RedLaws

end Canon.RibbonValue

end
