import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Reglued
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidePieces
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Tubes

/-!
# Surgery on a layered link reglues the sphere by the word

Cut along a collar in space and glue again by the inverse of the composite twist of a word: the
result is integral surgery on the layered link of the word with its framing numbers.

## Main results

* `LayerCollar.isIntegralSurgery_layeredLink`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open Link (tubeCover surjective_tubeCover)
open RegluingTwist (knotTube newTorus halfTwist)

/-- The exchange of the circles turns one polar form into the other. -/
theorem exchangeCircles_tubeCover (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    exchangeCircles (tubeCover (u, (r : ℂ) * unitPoint t)) = tubeCover (t,
      (r : ℂ) * unitPoint u) := by
  have hn : ‖(r : ℂ) * unitPoint t‖ = r := by
    rw [unitPoint, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  have h0 : (r : ℂ) * unitPoint t ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    linarith
  refine Prod.ext (Circle.ext ?_) ?_
  · change ((Circle.exp ((r : ℂ) * unitPoint t).arg : Circle) : ℂ) = _
    rw [RegluingTwist.coe_exp_arg h0, hn, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
    rfl
  · change ((‖(r : ℂ) * unitPoint t‖ : ℝ) : ℂ) * _ = _
    rw [hn]
    rfl

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [T2Space F] [CompactSpace F]

omit [T2Space F] [CompactSpace F] in
/-- A word split at a letter. -/
theorem TwistWord.split_at (w : List (SignedBand F)) (i : Fin w.length) :
    w = w.take i ++ w[i] :: w.drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i.1 w, List.drop_eq_getElem_cons i.2]
  rfl

/-- Regluing the sphere along a collar by the inverse of the composite twist of a word is integral
surgery on the layered link of the word with its framing numbers. -/
theorem LayerCollar.isIntegralSurgery_layeredLink (c : LayerCollar F)
    {V : Set SphereThree}
    (hV : IsSideCollar (X := orientedSphereThree.carrier) (toSphereThree ∘ c.toFun) V)
    (w : List (SignedBand F)) {N : ClosedOrientedManifold 3}
    {jA : hV.lowPiece → N.carrier} {jB : hV.highPiece → N.carrier}
    (g' : IsGlueData (orientedSphereThree.orientation.restrict hV.lowPiece)
      (orientedSphereThree.orientation.restrict hV.highPiece) hV.lowEnd hV.highEnd
      ((TwistWord.toDiffeomorph w).symm : F → F) jA jB) :
    (c.layeredLink w).toLink.IsIntegralSurgery (c.layeredLink w).framingNumber N.orientation := by
  set L := c.layeredLink w
  set CA := hV.lowEnd
  have hA : IsCollar CA := hV.isCollar_lowEnd
  obtain ⟨ψ, hψ, hψA, hψreg⟩ :=
    hV.isGlueData.exists_regluedMap w g' hA hV.isCollar_highEnd
  set G := wordTurn CA 0 w
  let b : Fin L.numComponents → SignedBand F := fun i => w[i.1]'i.2
  let T : Fin L.numComponents → Circle × ℂ → hV.lowPiece := fun i =>
    bandTube (raise CA (i.1 : ℝ)) (b i).band
  have hT : ∀ i, IsCollar (raise CA ((i : Fin L.numComponents) : ℕ)) := fun i => hA.raise _
  have hTcov : ∀ i p, T i (tubeCover p) = CA ((b i).band (p.1, p.2.re), (i.1 : ℝ) + p.2.im) :=
    fun i p => bandTube_tubeCover (C := raise CA (i.1 : ℝ)) (b i).isAnnularBand p
  have htube : ∀ i p, toSphereThree (c.layerTube w i p) =
      (T i (knotTube (-(b i).sign) (tubeCover p))).1 := fun i p => by
    rw [← LayerCollar.tubeCover_turnDisc, hTcov]
    rfl
  -- points of a tube near its core
  have hnear : ∀ i q, |q.2.im| < 1 / 4 → ∃ p t, T i q = CA (p, t) ∧ |t - (i.1 : ℝ)| < 1 / 4 := by
    intro i q hq
    obtain ⟨p, rfl⟩ := surjective_tubeCover q
    exact ⟨_, _, hTcov i p, by simpa [Link.tubeCover] using hq⟩
  have hkn : ∀ i q, |(knotTube (-(b i).sign) q).2.im| < 1 / 4 := fun i q =>
    (Complex.abs_im_le_norm _).trans_lt (BorromeanTubes.norm_squeeze_lt (by norm_num) _)
  have hnt : ∀ i q, |(newTorus (-(b i).sign) q).2.im| < 1 / 4 := fun i q =>
    (Complex.abs_im_le_norm _).trans_lt (BorromeanTubes.norm_squeeze_lt (by norm_num) _)
  -- near the core only the first letters and the band itself turn
  have hsplit : ∀ i q, |q.2.im| < 1 / 4 → G (T i q) =
      wordTurn CA 0 (w.take i.1) (T i (q.1 * halfTwist (-(b i).sign) q.2, q.2)) := by
    intro i q hq
    obtain ⟨p, t, hp, ht⟩ := hnear i q hq
    rw [abs_lt] at ht
    have hw := TwistWord.split_at w i
    have h1 : G (T i q) = wordTurn CA 0 (w.take i.1)
        (halfTurn CA (b i) i.1 (wordTurn CA (i.1 + 1) (w.drop (i.1 + 1)) (T i q))) := by
      change wordTurn CA 0 w _ = _
      conv_lhs => rw [hw, wordTurn_append]
      rw [List.length_take, min_eq_left (show i.1 ≤ w.length from i.2.le), zero_add]
      rfl
    rw [h1, hp, wordTurn_apply_of_lt hA _ _ (by push_cast; linarith), ← hp]
    exact congrArg _ (fibreTurn_apply (injective_bandTube (hT i) (b i).isAnnularBand) q)
  -- the curves in the sphere
  have hcurve : ∀ i t, toSphereThree (L.curve i t) = (T i (tubeCover (t, 0))).1 := fun i t => by
    rw [hTcov]
    rfl
  have himage : ∀ x : SphereThree,
      x ∈ L.toLink.sphereImage ↔ ∃ i z, (T i (z, (0 : ℂ))).1 = x := fun x => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact ⟨i, _, (hcurve i t).symm⟩
    · rintro ⟨i, z, rfl⟩
      obtain ⟨⟨t, y⟩, hp⟩ := surjective_tubeCover ((z, 0) : Circle × ℂ)
      obtain rfl : y = 0 := congrArg Prod.snd hp
      exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, (hcurve i t).trans (by rw [hp])⟩
  have hreg : ∀ q ∉ L.toLink.sphereImage, ∀ i : Fin w.length, q ∉
      (Subtype.val : hV.lowPiece → orientedSphereThree.carrier) ''
        (CA '' (w[i].core.range ×ˢ {((i : ℕ) : ℝ)})) := by
    rintro q hq i ⟨-, ⟨⟨p, s⟩, ⟨⟨t, ht⟩, hs⟩, rfl⟩, rfl⟩
    refine hq ((himage _).2 ⟨i, (tubeCover (t, 0)).1, ?_⟩)
    refine (congrArg Subtype.val (hTcov i (t, 0))).trans ?_
    have ht' : (b i).band (t, 0) = p := ht
    rw [show s = (i.1 : ℝ) from hs, ← ht']
    simp
  -- the images of the cores
  have hcore : ∀ i (z : Circle), ψ (T i (z, 0)).1 =
      jA (wordTurn CA 0 (w.take i.1) (T i (z * halfTwist (-(b i).sign) 0, 0))) := fun i z => by
    rw [hψA]
    exact congrArg jA (hsplit i (z, 0) (by simp))
  let σ : Fin L.numComponents → ℝ × ℂ → N.carrier := fun i p =>
    jA (wordTurn CA 0 (w.take i.1) (T i (newTorus (-(b i).sign) (tubeCover p))))
  have hσcore : ∀ i t, ∃ z, σ i (t, 0) = ψ (T i (z, 0)).1 := fun i t =>
    ⟨(newTorus (-(b i).sign) (tubeCover (t, 0))).1 * (halfTwist (-(b i).sign) 0)⁻¹, by
      rw [hcore, inv_mul_cancel_right]
      simp [σ, newTorus, BorromeanTubes.squeeze_zero, Link.tubeCover]⟩
  refine ⟨c.layerTube w, ψ, σ, c.hasTubeFramings_layerTube w, ?_⟩
  refine
    { tubes := c.isOpenTubeFamily_layerTube w
      exterior_localDiffeomorph := fun q hq => (hψreg q (hreg q hq)).1
      exterior_injective := hψ.1.injOn
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := fun i p => ?_
      solid_periodic := fun i t z => ?_
      gluing := fun i t u r hr => ?_
      core_eq_imp := fun i j s t e => ?_
      core_notMem := fun i t => ?_
      cover := fun y => ?_ }
  · have hx' : toSphereThree x ∉ L.toLink.sphereImage := fun h =>
      hx (toSphereThree_injective.mem_set_image.1 h)
    exact isPositiveFrame_differential_single (f := ψ ∘ toSphereThree)
      (PreservesOrientationAt.comp (g := ψ) (o' := orientedSphereThree.orientation)
        (hψreg _ (hreg _ hx')).2 (preservesOrientationAt_toSphereThree x)
        ((hψreg _ (hreg _ hx')).1.mdifferentiableAt (by simp))
        (contMDiff_toSphereThree.mdifferentiableAt (by simp)))
  · obtain ⟨q, s, hqs, hs⟩ := hnear i _ (hnt i (tubeCover p))
    have hloc := (wordTurn_regular hA (orientedSphereThree.orientation.restrict hV.lowPiece) 0
      (w.take i.1) (a := T i (newTorus (-(b i).sign) (tubeCover p))) fun j h => ?_).1
    · exact (((CircleSurgery.isLocalDiffeomorph_tubeCover p).comp _ _
        (RegluingTwist.isLocalDiffeomorph_newTorus _ _)).comp _ _
          (isLocalDiffeomorph_bandTube (hT i) (b i).isAnnularBand _)).comp _ _
            (hloc.comp _ _ (g'.isLocalDiffeomorph_left _))
    · rw [hqs, hA.injective.mem_set_image] at h
      have h' : s = ((0 : ℕ) : ℝ) + (j.1 : ℕ) := h.2
      rw [abs_lt] at hs
      have hj : (j.1 : ℝ) + 1 ≤ (i.1 : ℕ) := by
        exact_mod_cast (j.2.trans_le (List.length_take_le _ _) : j.1 < i.1)
      push_cast at h'
      linarith
  · change jA (wordTurn CA 0 (w.take i.1) (T i (newTorus _ (tubeCover (t + 1, z))))) = _
    rw [show tubeCover (t + 1, z) = tubeCover (t, z) from Prod.ext
      (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl]
  · have h0 : (r : ℂ) * unitPoint t ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
    rw [htube, hψA]
    refine congrArg jA ?_
    rw [hsplit i _ (hkn i _)]
    refine congrArg (fun q => wordTurn CA 0 (w.take i.1) (T i q)) ?_
    rw [← exchangeCircles_tubeCover t u hr]
    exact (RegluingTwist.halfTwist_knotTube (-(b i).sign) _ h0).symm
  · have e1 := g'.injective_left e
    have hlevel : ∀ k (z : ℝ), ∃ p, wordTurn CA 0 (w.take (k : Fin L.numComponents).1)
        (T k (newTorus (-(b k).sign) (tubeCover (z, 0)))) = CA (p, (k.1 : ℝ)) := fun k z => by
      obtain ⟨⟨v, y⟩, hv⟩ := surjective_tubeCover (newTorus (-(b k).sign) (tubeCover (z, 0)))
      obtain rfl : y = 0 := (congrArg Prod.snd hv).trans
        (by simp [newTorus, BorromeanTubes.squeeze_zero, Link.tubeCover])
      rw [← hv, hTcov]
      simpa using exists_wordTurn_apply hA 0 (w.take k.1) ((b k).band (v, 0)) (k.1 : ℝ)
    obtain ⟨p, hp⟩ := hlevel i s
    obtain ⟨p', hp'⟩ := hlevel j t
    obtain rfl : i = j := Fin.ext (Nat.cast_injective (R := ℝ)
      (congrArg Prod.snd (hA.injective (hp.symm.trans (e1.trans hp')))))
    have h := RegluingTwist.injective_newTorus _
      (injective_bandTube (hT i) (b i).isAnnularBand ((bijective_wordTurn hA 0 _).1 e1))
    exact ⟨rfl, (Link.exists_int_of_tubeCover_eq h).2⟩
  · rintro ⟨q, hq, e⟩
    obtain ⟨z, hz⟩ := hσcore i t
    exact hq ((himage q).2 ⟨i, z, hψ.1 (hz.symm.trans e.symm)⟩)
  · obtain ⟨q, rfl⟩ := hψ.2 y
    by_cases hq : q ∈ L.toLink.sphereImage
    · obtain ⟨i, z, rfl⟩ := (himage q).1 hq
      refine .inr ⟨i, ?_⟩
      obtain ⟨⟨t, x⟩, ht⟩ := surjective_tubeCover
        ((RegluingTwist.newTorusChange (-(b i).sign)).invFun (z * halfTwist (-(b i).sign) 0, 0))
      refine ⟨t, ?_⟩
      obtain rfl : x = 0 := (congrArg Prod.snd ht).trans
        (by simp [RegluingTwist.newTorusChange])
      rw [hcore]
      change jA (wordTurn CA 0 _ (T i (newTorus _ (tubeCover (t, 0))))) = _
      rw [ht]
      have h := (RegluingTwist.newTorusChange (-(b i).sign)).right_inv
        (z * halfTwist (-(b i).sign) 0, (0 : ℂ))
      refine congrArg (fun q => jA (wordTurn CA 0 (w.take i.1) (T i q))) ?_
      exact Prod.ext (congrArg Prod.fst h :)
        (by simp [newTorus, RegluingTwist.newTorusChange, BorromeanTubes.squeeze_zero])
    · exact .inl ⟨q, hq, rfl⟩

end Canon
