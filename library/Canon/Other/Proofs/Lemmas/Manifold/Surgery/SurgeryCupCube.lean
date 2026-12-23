import Canon.Other.Proofs.Lemmas.Manifold.CupCube.Tubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryFirstHomology
import Canon.Other.Proofs.Manifold.CupCube

/-!
# Cubes modulo two on a surgery

On the surgery along a framed link with linking matrix `A` the classes of degree one modulo two
are the vectors `y` with `A y` even, and the cube of the class of `y` is `(y · A y) / 2`.

## Main results

* `Canon.SpatialFramedLink.hasNonzeroCupCube_iff`
-/

noncomputable section

open Set Topology Matrix
open scoped Manifold ContDiff

namespace Canon

open LinkHomology GroupCocycle SolidTorusCore Link Link.IsOpenTubeFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

namespace Link.IsSurgeryGluing

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The new solid tori as maps of the cover. -/
def coverTube (g : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents) : C(ℝ × ℂ, M) :=
  ⟨σ i, continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt⟩

theorem isCoverTubeFamily_coverTube (g : L.IsSurgeryGluing o τ ψ σ) :
    IsCoverTubeFamily g.coverTube where
  periodic := g.solid_periodic
  isOpenMap i := (IsLocalDiffeomorph.isLocalHomeomorph
    fun p => g.solid_localDiffeomorph i p).isOpenMap
  eq_imp i j p q h := by
    have e : onSolidTorus (σ i) (tubeCover p) = onSolidTorus (σ j) (tubeCover q) := by
      rw [onSolidTorus_tubeCover (g.solid_periodic i), onSolidTorus_tubeCover (g.solid_periodic j)]
      exact h
    obtain ⟨hij, h1, h2⟩ := g.onSolidTorus_injective e
    obtain ⟨h3, k, hk⟩ := exists_int_of_tubeCover_eq (Prod.ext h1 h2)
    exact ⟨hij, h3, k, hk⟩

/-- Off the cores of the new solid tori lies the image of the complement of the link. -/
theorem exists_homeomorph_compl_coverTubeCores (g : L.IsSurgeryGluing o τ ψ σ) :
    ∃ e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(coverTubeCores g.coverTube)ᶜ, ∀ q, (e q).1 = g.exteriorMap q := by
  obtain ⟨-, -, -, hm, hE⟩ := g.exists_coresHomeomorph
  have hset : coresCompl (newSolidTorus σ) = (coverTubeCores g.coverTube)ᶜ := by
    rw [coresCompl, compl_inj_iff]
    ext x
    simp only [coverTubeCores, mem_iUnion, mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, a, rfl⟩
      exact ⟨i, Complex.arg a / (2 * Real.pi), rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨i, (tubeCover (t, 0)).1, onSolidTorus_tubeCover (g.solid_periodic i) (t, 0)⟩
  exact ⟨hE.homeomorph.trans (Homeomorph.setCongr hset), fun q => rfl⟩

end Link.IsSurgeryGluing

/-- A loop read off a path between equal points, conjugated by chosen paths to them. -/
private theorem mk_trans_trans_symm {X : Type*} [TopologicalSpace X] {x : X}
    (B : ∀ y : X, Path x y) {a b : X} (q : Path a b) (h : b = a) :
    Path.Homotopic.Quotient.mk ((B a).trans (q.trans (B b).symm)) =
      Path.Homotopic.Quotient.mk (((B a).trans (q.cast rfl h.symm)).trans (B a).symm) := by
  subst h
  exact Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩

namespace SpatialFramedLink

variable {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- The angles round a based meridian of a tube are, modulo two, the unit vector of its
component. -/
theorem angleHom_meridianLoop (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (j : Fin F.numComponents) {x y : ↥(F.toLink.sphereImage)ᶜ} (c : Path x y) (l : Path y y)
    (hl : ∀ t : unitInterval, (l t).1 = toSphereThree (τ j (0, unitPoint t)))
    (i : Fin F.numComponents) :
    (((F.toLink.angleHom x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((c.trans l).trans c.symm)))).toAdd i : ℤ) : ZMod 2) = if i = j then 1 else 0 := by
  classical
  have hne : ∀ t, unitPoint t ≠ 0 := fun t => Circle.coe_ne_zero _
  have hup : ∀ t : ℝ, unitPoint (t + 1) = unitPoint t := fun t => congrArg Subtype.val
    (show Circle.exp (2 * Real.pi * (t + 1)) = Circle.exp (2 * Real.pi * t) by
      rw [mul_add, mul_one, Circle.exp_add_two_pi])
  have hupd : ContDiff ℝ ∞ unitPoint := by
    rw [show unitPoint = fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) from
      funext fun t => Circle.coe_exp _]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp
  have hoff : ∀ k t, τ k (0, unitPoint t) ∈ F.toLink.complement := fun k t hm => by
    obtain ⟨i, s, e⟩ := mem_iUnion.1 hm
    rw [← hτ.1.core] at e
    exact hne t (hτ.1.eq_imp _ _ _ _ e).2.1.symm
  have hf : ∀ k, ContDiff ℝ ∞ (Function.uncurry fun r t : ℝ => τ k (0, (r : ℂ) * unitPoint t)) :=
    fun k => (hτ.1.smooth k).comp (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hupd.comp contDiff_snd)))
  have hdis : ∀ k i, AreDisjointLoops (fun t => τ k (0, unitPoint t)) (F.curve i) := fun k i =>
    { contDiff_left := ((hτ.1.smooth k).comp (contDiff_const.prodMk hupd)).of_le (by simp)
      contDiff_right := (F.smooth i).of_le (by simp)
      periodic_left := fun t => by show τ k (0, _) = τ k (0, _); rw [hup]
      periodic_right := F.periodic i
      apply_ne := fun s t e => hoff k s (mem_iUnion.2 ⟨i, t, e.symm⟩) }
  have hval : ∀ k {y' : ↥(F.toLink.sphereImage)ᶜ} (c' : Path x y') (l' : Path y' y'),
      (∀ t : unitInterval, (l' t).1 = toSphereThree (τ k (0, unitPoint t))) → ∀ i,
      (F.toLink.angleHom x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((c'.trans l').trans c'.symm)))).toAdd i = Canon.linkingNumber (hdis k i) := by
    intro k y' c' l' hl' i
    let z : ↥F.toLink.complement := ⟨τ k (0, unitPoint 0), hoff k 0⟩
    obtain rfl : y' = F.toLink.complementMap z := Subtype.ext (l'.source ▸ hl' 0)
    let lC : Path z z :=
      { toFun := fun t => ⟨τ k (0, unitPoint t), hoff k t⟩
        continuous_toFun := ((hτ.1.smooth k).continuous.comp
          (continuous_const.prodMk (hupd.continuous.comp continuous_subtype_val))).subtype_mk _
        source' := rfl
        target' := Subtype.ext (by
          show τ k (0, _) = τ k (0, _)
          rw [← hup 0, zero_add]; rfl) }
    obtain rfl : l' = lC.map F.toLink.complementMap.continuous :=
      Path.ext (funext fun t => Subtype.ext (hl' t))
    rw [angleHom_trans_conj]
    exact F.toLink.isLinkingHom_angleHom z (fun t => τ k (0, unitPoint t)) (hdis k) lC
      (fun t => rfl) i
  have hoffdiag : ∀ k i, i ≠ k → Canon.linkingNumber (hdis k i) = 0 := fun k i hik => by
    refine linkingNumber_eq_of_eq_intCast _ ?_
    have hd : ∀ r : ℝ, AreDisjointLoops (fun t => τ k (0, (r : ℂ) * unitPoint t)) (F.curve i) :=
      fun r =>
      { contDiff_left := ((hf k).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
        contDiff_right := (F.smooth i).of_le (by simp)
        periodic_left := fun t => by show τ k (0, _) = τ k (0, _); rw [hup]
        periodic_right := F.periodic i
        apply_ne := fun s t e => hik (hτ.1.eq_imp k i _ _ (e.trans (hτ.1.core i t).symm)).1.symm }
    have key := gaussLinkingIntegral_eq_of_homotopy
      (Γ := fun (r : ℝ) t => τ k (0, (r : ℂ) * unitPoint t)) (Δ := fun _ => F.curve i)
      (hf k).continuous (contDiff_deriv_snd (hf k)).continuous
      ((F.smooth i).continuous.comp continuous_snd)
      (((F.smooth i).continuous_deriv (by simp)).comp continuous_snd) hd 1 0
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at key
    rw [key]
    simp [gaussLinkingIntegral, Matrix.det_fin_three]
  have hdiag : ∀ k, ((Canon.linkingNumber (hdis k k) : ℤ) : ZMod 2) = 1 := fun k => by
    by_contra h
    obtain ⟨μ, hμ, hgen⟩ := hτ.1.exists_meridianLoops x
    let Q : FundamentalGroup ↥(F.toLink.sphereImage)ᶜ x →* Multiplicative (ZMod 2) :=
      (AddMonoidHom.toMultiplicative ((Int.castAddHom (ZMod 2)).comp
        (Pi.evalAddMonoidHom (fun _ => ℤ) k))).comp (F.toLink.angleHom x)
    have hQ := hgen _ Q fun m => by
      obtain ⟨y', c', l', hl', e⟩ := hμ m
      refine Multiplicative.toAdd.injective ?_
      show (((F.toLink.angleHom x (μ m)).toAdd k : ℤ) : ZMod 2) = 0
      rw [e, hval m c' l' hl']
      rcases eq_or_ne k m with rfl | hkm
      · revert h
        generalize ((Canon.linkingNumber (hdis k k) : ℤ) : ZMod 2) = u
        revert u; decide
      · rw [hoffdiag m k hkm, Int.cast_zero]
    obtain ⟨γ, hγ⟩ := F.exists_angleHom_toAdd_eq x (Pi.single k 1)
    have := congrArg Multiplicative.toAdd (DFunLike.congr_fun hQ γ)
    simp [Q, hγ] at this
  rw [hval j c l hl i]
  split_ifs with hij
  · subst hij; exact hdiag i
  · rw [hoffdiag j i hij, Int.cast_zero]

/-- On a surgery the cube of a class is half the value of the linking form at its vector. -/
theorem evalChain_cube_eq (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) {c : singularChains M 3} (hc : IsFundamentalCycle o c)
    (w₀ : ↥(F.toLink.sphereImage)ᶜ) {a : SingularSimplex M 1 → ZMod 2}
    (ha : modTwoCoboundary M 1 a = 0) (y : Fin F.numComponents → ℤ)
    (hy : ∀ l : Path w₀ w₀, a (Hurewicz.pathSimplex (l.map g.exteriorMap.continuous)) =
      ((∑ i, y i * (F.toLink.angleHom w₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd i : ℤ) : ZMod 2)) :
    evalChain (cupProductModTwo 0 (cupProductModTwo 0 a a 2) a 3) c =
      ∑ j, (((F.linkingMatrix *ᵥ y) j / 2 : ℤ) : ZMod 2) * (y j : ZMod 2) := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have := g.t2Space
  obtain ⟨e, he⟩ := g.exists_homeomorph_compl_coverTubeCores
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  have : PathConnectedSpace ↥(coverTubeCores g.coverTube)ᶜ :=
    e.surjective.pathConnectedSpace e.continuous
  let R : C(↥(coverTubeCores g.coverTube)ᶜ, ↥(F.toLink.sphereImage)ᶜ) := ⟨e.symm, e.symm.continuous⟩
  have hR : R (e w₀) = w₀ := e.symm_apply_apply w₀
  let yhom : (Fin F.numComponents → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ i, y i * v i
      map_zero' := by simp
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib] }
  let χ : FundamentalGroup ↥(coverTubeCores g.coverTube)ᶜ (e w₀) →* Multiplicative ℤ :=
    ((AddMonoidHom.toMultiplicative yhom).comp (F.toLink.angleHom w₀)).comp
      (FundamentalGroup.mapOfEq R hR)
  have hχ : ∀ l : Path (e w₀) (e w₀), a (Hurewicz.pathSimplex (l.map continuous_subtype_val)) =
      (((χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd : ℤ) : ZMod 2) := by
    intro l
    let l' : Path w₀ w₀ := (l.map R.continuous).cast hR.symm hR.symm
    have e1 : FundamentalGroup.mapOfEq R hR
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l') :=
      FundamentalGroup.mapOfEq_apply ..
    have e2 : Hurewicz.pathSimplex (l'.map g.exteriorMap.continuous) =
        Hurewicz.pathSimplex (l.map continuous_subtype_val) := by
      refine ContinuousMap.ext fun t => ?_
      show g.exteriorMap (e.symm (l _)) = (l _).1
      rw [← he, e.apply_symm_apply]
    rw [← e2, hy l']
    show _ = (((yhom (F.toLink.angleHom w₀ (FundamentalGroup.mapOfEq R hR _)).toAdd) : ℤ) : ZMod 2)
    rw [e1]
    rfl
  rw [g.isCoverTubeFamily_coverTube.evalChain_cube_eq_sum hc ha (e w₀) χ hχ]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- the loops of the tube as loops off the link
  have key : ∀ (p : ℝ × ℂ) (d : unitInterval → ℝ × ℂ),
      (∀ t, d t = (t : ℝ) • p) →
      g.isCoverTubeFamily_coverTube.logTube j p = g.isCoverTubeFamily_coverTube.logTube j 0 →
      ∀ q : unitInterval → SphereThree, (∀ t, q t ∈ (F.toLink.sphereImage)ᶜ) →
        (∀ t, σ j ((d t).1, Complex.exp (d t).2) = ψ (q t)) →
        ∃ (z : ↥(F.toLink.sphereImage)ᶜ) (b : Path w₀ z) (l : Path z z), (∀ t, (l t).1 = q t) ∧
          (χ (loopAlong (e w₀) (g.isCoverTubeFamily_coverTube.logTube j) 0 p)).toAdd =
            yhom (F.toLink.angleHom w₀ (FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk ((b.trans l).trans b.symm)))).toAdd := by
    intro p d hd hp q hq hσq
    let P : Path (0 : ℝ × ℂ) p :=
      { toFun := fun t => (t : ℝ) • p
        source' := by simp
        target' := by simp }
    let lE := ((P.map (g.isCoverTubeFamily_coverTube.logTube j).continuous).cast rfl hp.symm)
    refine ⟨_, ((basePath (e w₀) _).map R.continuous).cast hR.symm rfl,
      lE.map R.continuous, fun t => ?_, ?_⟩
    · show (e.symm (g.isCoverTubeFamily_coverTube.logTube j ((t : ℝ) • p))).1 = q t
      rw [show e.symm (g.isCoverTubeFamily_coverTube.logTube j ((t : ℝ) • p)) = ⟨q t, hq t⟩ from
        e.injective (by
          rw [e.apply_symm_apply]
          refine Subtype.ext ?_
          rw [he, ← hd]
          exact hσq t)]
    · show yhom (F.toLink.angleHom w₀ (FundamentalGroup.mapOfEq R hR _)).toAdd = _
      rw [loopAlong_eq_closedPath (e w₀) _ P, show closedPath (e w₀)
          (P.map (g.isCoverTubeFamily_coverTube.logTube j).continuous) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((basePath (e w₀) _).trans lE).trans (basePath (e w₀) _).symm)) from ?_,
        mapOfEq_conj R hR]
      rw [closedPath, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans]
      exact congrArg FundamentalGroup.fromPath (mk_trans_trans_symm (basePath (e w₀)) _ hp)
  have hout : ∀ (u : ℝ) {z : ℂ}, z ≠ 0 → toSphereThree (τ j (u, z)) ∈ (F.toLink.sphereImage)ᶜ :=
    fun u z hz hm => hτ.1.sphereTube_notMem (i := j) (a := (tubeCover (u, z)).1) hz (by
      show toSphereThree (onSolidTorus (τ j) (tubeCover (u, z))) ∈ _
      rw [onSolidTorus_tubeCover (hτ.1.periodic j)]
      exact hm)
  have hunit : unitPoint 0 = 1 := by simp [unitPoint]
  obtain ⟨z₁, b₁, l₁, hl₁, h₁⟩ := key (0, 2 * Real.pi * Complex.I) _ (fun _ => rfl)
    (by simpa using (g.isCoverTubeFamily_coverTube.logTube_add j 0).2)
    (fun t => toSphereThree (τ j ((t : ℝ), 1))) (fun t => hout _ one_ne_zero) fun t => by
      have hg := g.gluing j 0 t 1 one_pos
      rw [hunit] at hg
      simp only [Complex.ofReal_one, one_mul] at hg
      rw [← hg]
      simp only [Prod.smul_mk, smul_zero]
      congr 2
      rw [unitPoint, Circle.coe_exp]
      congr 1
      simp [Complex.real_smul]
      ring
  obtain ⟨z₂, b₂, l₂, hl₂, h₂⟩ := key (1, 0) _ (fun _ => rfl)
    (by simpa using (g.isCoverTubeFamily_coverTube.logTube_add j 0).1)
    (fun t => toSphereThree (τ j (0, unitPoint t))) (fun t => hout _ (Circle.coe_ne_zero _))
      fun t => by
      have hg := g.gluing j t 0 1 one_pos
      rw [hunit] at hg
      simp only [Complex.ofReal_one, one_mul] at hg
      rw [← hg]
      simp
  rw [h₁, h₂, F.angleHom_longitude hτ j b₁ l₁ hl₁]
  refine congrArg₂ (· * ·) (congrArg (fun v : ℤ => ((v / 2 : ℤ) : ZMod 2)) ?_) ?_
  · show ∑ i, y i * F.linkingMatrix j i = ∑ i, F.linkingMatrix j i * y i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · show ((∑ i, y i * _ : ℤ) : ZMod 2) = _
    rw [Int.cast_sum, Finset.sum_eq_single j]
    · rw [Int.cast_mul, angleHom_meridianLoop hτ j b₂ l₂ hl₂, if_pos rfl, mul_one]
    · intro i _ hij
      rw [Int.cast_mul, angleHom_meridianLoop hτ j b₂ l₂ hl₂, if_neg hij, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h

/-- A surgery has a class with nonzero cube exactly when some vector with even image under the
linking matrix `A` has `y · A y` not divisible by four. -/
theorem hasNonzeroCupCube_iff (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) :
    HasNonzeroCupCube M ↔ ∃ y : Fin F.numComponents → ℤ,
      (∀ i, (2 : ℤ) ∣ (F.linkingMatrix *ᵥ y) i) ∧ ¬(4 : ℤ) ∣ y ⬝ᵥ (F.linkingMatrix *ᵥ y) := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have := g.t2Space
  have := g.compactSpace
  have := g.connectedSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := 2) o
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  obtain ⟨w₀⟩ : Nonempty ↥(F.toLink.sphereImage)ᶜ := inferInstance
  obtain ⟨φ, hsurj, hker, hφ⟩ := F.exists_homologyPresentation hτ g w₀
  have hcube : ∀ a : SingularSimplex M 1 → ZMod 2, modTwoCoboundary M 1 a = 0 →
      ((∃ b, modTwoCoboundary M 2 b = cupProductModTwo 0 (cupProductModTwo 0 a a 2) a 3) ↔
        evalChain (cupProductModTwo 0 (cupProductModTwo 0 a a 2) a 3) c = 0) := fun a ha =>
    hc.exists_modTwoCoboundary_eq_iff (by
      rw [cupProductModTwo_eq_frontBack]
      exact evalChain_frontBack_boundary (modTwoCoboundary_cupSquare ha) ha)
  have hhalf : ∀ y : Fin F.numComponents → ℤ, (∀ i, (2 : ℤ) ∣ (F.linkingMatrix *ᵥ y) i) →
      ((∑ j, (((F.linkingMatrix *ᵥ y) j / 2 : ℤ) : ZMod 2) * (y j : ZMod 2)) = 0 ↔
        (4 : ℤ) ∣ y ⬝ᵥ (F.linkingMatrix *ᵥ y)) := fun y hy => by
    have e : y ⬝ᵥ (F.linkingMatrix *ᵥ y) = 2 * ∑ j, (F.linkingMatrix *ᵥ y) j / 2 * y j := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← Int.mul_ediv_cancel' (hy j)]
      ring
    rw [e, show ∑ j, (((F.linkingMatrix *ᵥ y) j / 2 : ℤ) : ZMod 2) * (y j : ZMod 2) =
      ((∑ j, (F.linkingMatrix *ᵥ y) j / 2 * y j : ℤ) : ZMod 2) by push_cast; rfl,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · exact fun h => by simpa using mul_dvd_mul_left (2 : ℤ) h
    · exact fun h => Int.dvd_of_mul_dvd_mul_left two_ne_zero (by simpa using h)
  constructor
  · rintro ⟨a, ha, hne⟩
    obtain ⟨A, hA, -⟩ := exists_loopHom (g.exteriorMap w₀) ha
    let H : AbelianizedFundamentalGroup M (g.exteriorMap w₀) →+ ZMod 2 :=
      MonoidHom.toAdditiveLeft (Abelianization.lift A)
    let y : Fin F.numComponents → ℤ := fun i => ((H (φ (Pi.single i 1))).val : ℤ)
    have hlin : ∀ v : Fin F.numComponents → ℤ, H (φ v) = ((∑ i, y i * v i : ℤ) : ZMod 2) := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_zsmul]
      simp only [y, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        zsmul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have heven : ∀ k, (2 : ℤ) ∣ (F.linkingMatrix *ᵥ y) k := fun k => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
      have h0 := hlin (F.linkingMatrix *ᵥ Pi.single k 1)
      rw [(hker _).2 ⟨_, rfl⟩, map_zero] at h0
      rw [h0]
      show ((∑ i, F.linkingMatrix k i * y i : ℤ) : ZMod 2) = _
      refine congrArg Int.cast (Finset.sum_congr rfl fun i _ => ?_)
      rw [mulVec_single_one, Matrix.col_apply, mul_comm, F.isSymm_linkingMatrix.apply]
    have hy : ∀ l : Path w₀ w₀, a (Hurewicz.pathSimplex (l.map g.exteriorMap.continuous)) =
        ((∑ i, y i * (F.toLink.angleHom w₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd i : ℤ) : ZMod 2) :=
      fun l => by
        rw [← hlin, hφ, ← hA]
        exact (congrArg Multiplicative.toAdd (Abelianization.lift_apply_of A _)).symm
    refine ⟨y, heven, fun h4 => ?_⟩
    have h := (hhalf y heven).2 h4
    rw [← F.evalChain_cube_eq hτ g hc w₀ ha y hy] at h
    obtain ⟨b, hb⟩ := (hcube a ha).2 h
    exact hne b hb
  · rintro ⟨y, heven, h4⟩
    let f : (Fin F.numComponents → ℤ) →+ ZMod 2 :=
      { toFun := fun v => ((∑ i, y i * v i : ℤ) : ZMod 2)
        map_zero' := by simp
        map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib] }
    have hf : φ.ker ≤ f.ker := fun v hv => by
      obtain ⟨u, rfl⟩ := (hker v).1 hv
      show ((y ⬝ᵥ (F.linkingMatrix *ᵥ u) : ℤ) : ZMod 2) = 0
      rw [dotProduct_mulVec, ← mulVec_transpose, F.isSymm_linkingMatrix.eq]
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ?_
      exact Finset.dvd_sum fun i _ => (heven i).mul_right _
    let H : AbelianizedFundamentalGroup M (g.exteriorMap w₀) →+ ZMod 2 :=
      φ.liftOfSurjective hsurj ⟨f, hf⟩
    let A : FundamentalGroup M (g.exteriorMap w₀) →* Multiplicative (ZMod 2) :=
      (AddMonoidHom.toMultiplicativeRight H).comp Abelianization.of
    obtain ⟨a, ha, hA⟩ := exists_cocycle_of_hom (g.exteriorMap w₀) A
    have hy : ∀ l : Path w₀ w₀, a (Hurewicz.pathSimplex (l.map g.exteriorMap.continuous)) =
        ((∑ i, y i * (F.toLink.angleHom w₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd i : ℤ) : ZMod 2) :=
      fun l => by
        rw [← hA]
        show H (abelianizedClass (FundamentalGroup.map g.exteriorMap w₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)))) = _
        rw [← hφ]
        exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    refine ⟨a, ha, fun b hb => h4 ((hhalf y heven).1 ?_)⟩
    rw [← F.evalChain_cube_eq hτ g hc w₀ ha y hy]
    exact (hcube a ha).1 ⟨b, hb⟩

end SpatialFramedLink

end Canon

end
