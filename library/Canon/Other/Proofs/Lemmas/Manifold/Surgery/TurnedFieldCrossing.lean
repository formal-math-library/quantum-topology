import Canon.Other.Proofs.Lemmas.FiniteType.PositiveTriple
import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.Link.SpaceComplementClasses
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotIndex
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldWinding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TurnedField
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanDegreeDeriv

/-!
# The degree of the turn at transverse circles of zeros

When `w` vanishes on a link `C` and its derivative there carries positive normal planes of `C` to
planes positive for `v`, the turn from `v` to the turned field has on each normal disc of `C` the
degree that the disc sweeps along `C`. So on a two-chain with boundary off `C` it is minus the sum
of the linking numbers of the boundary with the components of `C`.

## Main results

* `Canon.FieldDegree.IsTurn.exists_normalDisc`
* `Canon.FieldDegree.IsTurn.degree_eq_neg_sum_linkingCocycle`
-/

noncomputable section

open Set Filter Topology Function
open scoped Real Manifold ContDiff

namespace Canon

namespace Link

/-- A smooth regular curve of period one, injective modulo the period, is a link of one
component. -/
def ofCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ContDiff ℝ ∞ γ) (hp : Periodic γ 1)
    (hd : ∀ t, deriv γ t ≠ 0) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) : Link where
  numComponents := 1
  curve _ := γ
  smooth _ := hγ
  periodic _ := hp
  deriv_ne_zero _ := hd
  eq_imp i j s t e := ⟨Subsingleton.elim i j, hinj s t e⟩

end Link

namespace FieldDegree

/-- A scalar that vanishes at a point times a continuous vector has the derivative of the scalar
times the value of the vector. -/
theorem hasFDerivAt_smul_of_eq_zero {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : V → ℝ} {c' : V →L[ℝ] ℝ} {f : V → F} {a : V}
    (hc : HasFDerivAt c c' a) (hc0 : c a = 0) (hf : ContinuousAt f a) :
    HasFDerivAt (fun x => c x • f x) (c'.smulRight (f a)) a := by
  have h1 : HasFDerivAt (fun x => c x • f a) (c'.smulRight (f a)) a := hc.smul_const (f a)
  have h2 : HasFDerivAt (fun x => c x • (f x - f a)) (0 : V →L[ℝ] F) a := by
    rw [hasFDerivAt_iff_isLittleO]
    have hO : (fun x => c x) =O[𝓝 a] fun x => x - a := by
      simpa [hc0] using hc.isBigO_sub
    have ho : (fun x => f x - f a) =o[𝓝 a] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using hf.tendsto.sub_const (f a))
    have := hO.norm_right.smul_isLittleO ho
    simpa [hc0] using this.norm_right
  convert h1.add h2 using 1
  · funext x
    rw [Pi.add_apply, ← smul_add, add_sub_cancel]
  · rw [add_zero]

/-- The plane and time coordinates of space: the time is the first coordinate. -/
def crossingCoordinates : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] ℂ × ℝ :=
  UnknotTube.splitEquiv.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℂ)

theorem det_comp_crossingCoordinates (D : ℂ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3))) :
    (D.comp (crossingCoordinates : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ × ℝ)).det =
      tripleProduct (D (0, 1)) (D (1, 0)) (D (Complex.I, 0)) := by
  set T := D.comp (crossingCoordinates : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ × ℝ)
  have h := CircleSurgery.tripleProduct_map T.toLinearMap !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1]
  rw [show tripleProduct !₂[(1 : ℝ), 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] = 1 by
    simp [tripleProduct, Matrix.det_fin_three], mul_one] at h
  exact h.symm

/-- The zero of the crossing maps. -/
def crossingPoint : ℂ × ℝ := (0, 1 / 2)

/-- The times at which the crossing maps are read. -/
def crossingRegion : Set (ℂ × ℝ) := univ ×ˢ Ioo (-(1 / 4) : ℝ) (5 / 4)

/-- Two maps of the cylinder over the plane with one zero each at the same point, with Jacobians
of one sign there, have the same degree on cycles away from that point. -/
theorem chainDegree_pushChain_eq_of_crossing {F₁ F₂ : C(ℂ × ℝ, (EuclideanSpace ℝ (Fin 3)))}
    {D₁ D₂ : ℂ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3))} (h₁ : HasFDerivAt F₁ D₁ crossingPoint)
    (h₂ : HasFDerivAt F₂ D₂ crossingPoint)
    (hz₁ : ∀ q ∈ crossingRegion, F₁ q = 0 ↔ q = crossingPoint)
    (hz₂ : ∀ q ∈ crossingRegion, F₂ q = 0 ↔ q = crossingPoint)
    (hsign : 0 < tripleProduct (D₁ (0, 1)) (D₁ (1, 0)) (D₁ (Complex.I, 0)) *
      tripleProduct (D₂ (0, 1)) (D₂ (1, 0)) (D₂ (Complex.I, 0)))
    {c : singularChains (ℂ × ℝ) 3} (hc : c ∈ chainsWithin crossingRegion 3)
    (hcyc : IsCycleAway {crossingPoint} c) :
    chainDegree 0 (pushChain F₁ 3 c) = chainDegree 0 (pushChain F₂ 3 c) := by
  rw [chainDegree, chainDegree]
  congr 1
  rw [← det_comp_crossingCoordinates, ← det_comp_crossingCoordinates] at hsign
  have key : ∀ P : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] ℂ × ℝ, ∀
      (F : C(ℂ × ℝ, (EuclideanSpace ℝ (Fin 3)))) (D : ℂ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3))),
      HasFDerivAt F D crossingPoint → (∀ q ∈ crossingRegion, F q = 0 ↔ q = crossingPoint) →
      0 < (D.comp (P : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ × ℝ)).det →
      degreeAt 0 (pushChain F 3 c) = degreeAt (P.symm crossingPoint)
        (pushChain ⟨P.symm, P.symm.continuous⟩ 3 c) := by
    intro P F D hF hzero hdet
    set U : Set (EuclideanSpace ℝ (Fin 3)) := P ⁻¹' crossingRegion
    have hU : IsOpen U := (isOpen_univ.prod isOpen_Ioo).preimage P.continuous
    have ha : P.symm crossingPoint ∈ U := by
      show P (P.symm crossingPoint) ∈ crossingRegion
      rw [P.apply_symm_apply]
      exact ⟨trivial, by norm_num [crossingPoint]⟩
    set c' := pushChain (⟨P.symm, P.symm.continuous⟩ : C(ℂ × ℝ, (EuclideanSpace ℝ (Fin 3)))) 3 c
    have hc' : c' ∈ chainsWithin U 3 :=
      pushChain_mem_chainsWithin _ (fun q hq => by simpa [U] using hq) hc
    obtain ⟨z, hz⟩ := exists_pushChain_eq hc'
    have hzc : IsCycleAway ((Subtype.val : U → (EuclideanSpace ℝ (Fin 3))) ⁻¹'
        {P.symm crossingPoint}) z := by
      have hc2 : IsCycleAway ({P.symm crossingPoint} : Set (EuclideanSpace ℝ (Fin 3))) c' :=
        hcyc.pushChain _ fun q hq h => hq (P.symm.injective h)
      rw [isCycleAway_succ, ← hz, ← pushChain_singularBoundary] at hc2
      have := chainRestriction_mem_preimage (U := U) hc2
      rw [chainRestriction_pushChain, preimage_compl] at this
      exact isCycleAway_succ.2 this
    have hD : HasFDerivAt (F ∘ P) (D.comp (P : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ × ℝ))
        (P.symm crossingPoint) :=
      HasFDerivAt.comp _ (by rwa [P.apply_symm_apply]) P.hasFDerivAt
    have hmain := degreeAt_pushChain_eq_of_hasFDerivAt hU ha (F ∘ P)
      (F.comp ⟨fun p : U => P p, P.continuous.comp continuous_subtype_val⟩) (fun p => rfl)
      ((hzero (P _) ha).2 (P.apply_symm_apply _))
      (fun p hp h0 => P.injective (((hzero _ hp).1 h0).trans (P.apply_symm_apply _).symm))
      hD hdet hzc
    rw [hz] at hmain
    rw [← hmain]
    refine congrArg (degreeAt 0) ?_
    rw [show F.comp ⟨fun p : U => P p, P.continuous.comp continuous_subtype_val⟩ =
      (F.comp ⟨P, P.continuous⟩).comp (subtypeInclusion U) from rfl, pushChain_comp, hz,
      ← pushChain_comp]
    exact congrArg (fun f => pushChain f 3 c)
      (ContinuousMap.ext fun q => by simp [P.apply_symm_apply])
  rcases mul_pos_iff.1 hsign with ⟨hp₁, hp₂⟩ | ⟨hn₁, hn₂⟩
  · rw [key _ F₁ D₁ h₁ hz₁ hp₁, key _ F₂ D₂ h₂ hz₂ hp₂]
  · -- the opposite coordinates
    let Q' : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] ℂ × ℝ := (ContinuousLinearEquiv.neg ℝ).trans
        crossingCoordinates
    have hneg : ∀ D : ℂ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3)),
        (D.comp (Q' : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ × ℝ)).det =
        -(D.comp (crossingCoordinates : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ × ℝ)).det := fun D => by
      have e : (D.comp (Q' : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ × ℝ)).toLinearMap =
          (-1 : ℝ) • (D.comp (crossingCoordinates : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ ×
              ℝ)).toLinearMap :=
        LinearMap.ext fun x => by simp [Q']
      show LinearMap.det _ = -LinearMap.det _
      rw [e, LinearMap.det_smul, finrank_euclideanSpace_fin]
      norm_num
    rw [key Q' F₁ D₁ h₁ hz₁ (by rw [hneg]; linarith),
      key Q' F₂ D₂ h₂ hz₂ (by rw [hneg]; linarith)]

namespace IsTurn

variable {E : Set (EuclideanSpace ℝ (Fin 3))} {v w : (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} {ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ} {C : Link}

/-- Each component of the transverse zeros has a normal disc whose boundary links it once, up to
sign, and no other, and on which the turn has as degree minus that linking number. -/
theorem exists_normalDisc (h : IsTurn E C.image v w ρ) (hE : IsOpen E) (hCE : C.image ⊆ E)
    (hw0 : ∀ j t, w (C.curve j t) = 0)
    (htr : ∀ j t, ∃ D : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)), HasFDerivAt w
        D (C.curve j t) ∧ ∀ a b,
      0 < tripleProduct (deriv (C.curve j) t) a b →
        0 < tripleProduct (v (C.curve j t)) (D a) (D b))
    (j : Fin C.numComponents) :
    ∃ (d : singularChains E 2) (y : singularChains ↥C.complement 1) (ε : ℤ),
      pushChain (subtypeInclusion C.complement) 1 y =
          pushChain (subtypeInclusion E) 1 (singularBoundary E 1 d) ∧
        (∀ k, evalChain (C.linkingCocycle k) (pushChain C.complementMap 1 y) =
          if k = j then ε else 0) ∧
        (ε = 1 ∨ ε = -1) ∧ h.degree d = -ε := by
  -- a tube whose discs stay where the weight is one
  obtain ⟨τ₀, hτ₀⟩ := C.exists_isOpenTubeFamily
  set N : Set (EuclideanSpace ℝ (Fin 3)) := interior (E ∩ {x | ρ x = 1})
  have hCN : C.image ⊆ N := fun x hx => mem_interior_iff_mem_nhds.2
    (inter_mem (hE.mem_nhds (hCE hx)) (h.weight_eq_one x hx))
  obtain ⟨r, hr, hrN⟩ := hτ₀.exists_thin j (C := Nᶜ) isOpen_interior.isClosed_compl
    fun t => not_not_intro (hCN (mem_iUnion.2 ⟨j, t, rfl⟩))
  have hτ := hτ₀.shrink (δ := fun _ => r) fun _ => hr
  set τ := fun i (p : ℝ × ℂ) => τ₀ i (p.1, squeeze r p.2)
  have hgN : ∀ z, τ j (0, z) ∈ N := fun z => not_not.1 (hrN 0 _ (norm_squeeze_lt hr z))
  let g : C(ℂ, (EuclideanSpace ℝ (Fin 3))) := ⟨fun z => τ j (0, z),
    (hτ.smooth j).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let gE : C(ℂ, E) := ⟨fun z => ⟨g z, (interior_subset (hgN z)).1⟩, g.continuous.subtype_mk _⟩
  have hginj : ∀ z z', g z = g z' → z = z' := fun z z' e => (hτ.eq_imp j j _ _ e).2.1
  have hgC : ∀ z, g z ∈ C.image → z = 0 := fun z hz => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hz
    exact ((hτ.eq_imp i j (t, 0) (0, z) ((hτ.core i t).trans e)).2.1).symm
  -- the disc and its circle
  let e₀ : C(unitInterval, ℂ) :=
    ⟨fun t => unitPoint t, contDiff_unitPoint.continuous.comp continuous_subtype_val⟩
  obtain ⟨c, hc⟩ := exists_boundary_eq_of_cycle (z := (pathSimplex e₀).toChain) (by
    rw [singularBoundary_pathSimplex, show e₀ 1 = e₀ 0 by simp [e₀, unitPoint], sub_self])
  have hcirc : ∀ t, τ j (0, unitPoint t) ∈ C.complement := fun t hm =>
    Circle.coe_ne_zero _ (hgC _ hm)
  let eC : C(unitInterval, ↥C.complement) :=
    ⟨fun t => ⟨τ j (0, e₀ t), hcirc t⟩, (g.continuous.comp e₀.continuous).subtype_mk _⟩
  have hd := fun k => hτ.areDisjointLoops_tubeMeridian j k
  obtain ⟨ε, hε, hlk⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ k, Canon.linkingNumber (hd k) = if k = j then ε else 0 := by
    have hb : Bijective (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ j) 0) := by
      rw [differential, mfderiv_eq_fderiv]
      exact hτ.deriv_bijective j 0
    rcases preservesOrientationAt_or_neg (o := SolidTorus.coverManifoldOrientation)
      (o' := standardOrientation 3) hb with hp | hp
    · exact ⟨1, .inl rfl, fun k => hτ.linkingNumber_tubeMeridian_of_positive hp (hd k)⟩
    · exact ⟨-1, .inr rfl, fun k => hτ.linkingNumber_tubeMeridian_of_negative hp (hd k)⟩
  refine ⟨pushChain gE 2 c, (pathSimplex eC).toChain, ε, ?_, fun k => ?_, hε, ?_⟩
  · rw [← pushChain_singularBoundary, hc, ← pushChain_comp, pushChain_toChain, pushChain_toChain]
    rfl
  · rw [pushChain_toChain, evalChain_toChain, ← hlk k]
    exact C.linkingCocycle_eq_linkingNumber k (C.complementMap.comp eC) (hd k) fun t => rfl
  -- the circle as a link, and the core with its time shifted by one half
  have hder : ∀ t, deriv (fun t => τ j (0, unitPoint t)) t ≠ 0 := fun t => by
    have hd' : HasDerivAt (fun t => τ j (0, unitPoint t)) _ t :=
      ((hτ.smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_unitPoint t))
    rw [hd'.deriv]
    intro h0
    have := congrArg Prod.snd ((hτ.deriv_bijective j _).1 (h0.trans (map_zero _).symm))
    simp [Real.pi_ne_zero, unitPoint] at this
  let K : Link := Link.ofCurve (fun t => τ j (0, unitPoint t))
    ((hτ.smooth j).comp (contDiff_const.prodMk contDiff_unitPoint))
    (fun t => by simp [unitPoint, mul_add, Circle.exp_add]) hder fun s t e => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext (hginj _ _ e).symm :
        Circle.exp (2 * π * t) = Circle.exp (2 * π * s))
      exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)⟩
  set δ := fun t => C.curve j (t + -(1 / 2))
  have hcd : AreDisjointLoops (fun t => τ j (0, unitPoint t)) δ :=
    GridPolygon.areDisjointLoops_shift (hd j) _
  have hδK : ∀ t, δ t ∈ K.complement := fun t hm => by
    obtain ⟨_, s, e⟩ := mem_iUnion.1 hm
    exact hcd.apply_ne s t e
  have hδ0 : δ 0 ∉ range g := by
    rintro ⟨z, e⟩
    obtain ⟨-, hz, k, hk⟩ :=
      hτ.eq_imp j j (0, z) ((0 : ℝ) + -(1 / 2), 0) (e.trans (hτ.core j _).symm)
    have : (2 * k : ℤ) = -1 := by
      have : (2 : ℝ) * k = -1 := by linarith
      exact_mod_cast this
    omega
  have hsweep := sweepDegree_loop_eq_neg_linkingNumber (A := range g) K (0 : Fin 1) hcd.symm hδK
    (S := pushChain g 2 c) (pushChain_mem g (fun z => mem_range_self z) c)
    (by rw [← pushChain_singularBoundary, hc, pushChain_toChain]; rfl) hδ0
  have hlk' : Canon.linkingNumber hcd.symm = ε := by
    rw [linkingNumber_comm hcd]
    exact (GridPolygon.linkingNumber_shift (hd j) _).trans ((hlk j).trans (if_pos rfl))
  replace hsweep := hsweep.trans (congrArg Neg.neg hlk')
  rw [sweepDegree_toChain, sweepEdge, ← pushChain_prismChain, ← pushChain_comp] at hsweep
  rw [IsTurn.degree, ← pushChain_prismChain, ← pushChain_comp, ← hsweep]
  -- both maps cross transversally at the same point with the same sign
  obtain ⟨D, hD, hpos⟩ := htr j 0
  have hg0 : g 0 = C.curve j 0 := hτ.core j 0
  let A : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := (fderiv ℝ (τ j) (0, 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hgA : HasFDerivAt g A 0 :=
    ((hτ.smooth j).differentiable (by simp) _).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℂ))
  have hvc : ContinuousAt v (g 0) := by
    rw [hg0]
    exact h.continuousOn_left.continuousAt (hE.mem_nhds (hCE (mem_iUnion.2 ⟨j, 0, rfl⟩)))
  have hρ1 : ∀ z, ρ (g z) = 1 := fun z => (interior_subset (hgN z)).2
  let F₁ : C(ℂ × ℝ, (EuclideanSpace ℝ (Fin 3))) := h.map.comp (gE.prodMap (ContinuousMap.id ℝ))
  have hF₁ : ∀ q, F₁ q = Real.cos (π * q.2) • v (g q.1) + Real.sin (π * q.2) • w (g q.1) := by
    intro q
    simp [F₁, IsTurn.map, gE, hρ1]
  have hπ : HasFDerivAt (fun q : ℂ × ℝ => π * q.2) (π • ContinuousLinearMap.snd ℝ ℂ ℝ)
      crossingPoint := hasFDerivAt_snd.const_mul π
  have hF₁' : HasFDerivAt F₁ ((-(π • ContinuousLinearMap.snd ℝ ℂ ℝ)).smulRight (v (g 0)) +
      (D.comp A).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) crossingPoint := by
    have hcos := hasFDerivAt_smul_of_eq_zero (f := fun q : ℂ × ℝ => v (g q.1)) hπ.cos
      (by simp [crossingPoint, ← div_eq_mul_inv])
      (ContinuousAt.comp (g := v) (f := fun q : ℂ × ℝ => g q.1) (x := crossingPoint) hvc
        (g.continuous.comp continuous_fst).continuousAt)
    have hwg : HasFDerivAt (fun q : ℂ × ℝ => w (g q.1))
        ((D.comp A).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) crossingPoint := by
      have : HasFDerivAt (w ∘ g) (D.comp A) 0 := HasFDerivAt.comp 0 (by rwa [hg0]) hgA
      exact HasFDerivAt.comp (g := w ∘ g) (f := Prod.fst) crossingPoint this hasFDerivAt_fst
    refine ((hcos.add (hπ.sin.smul hwg)).congr_of_eventuallyEq
      (Eventually.of_forall hF₁)).congr_fderiv ?_
    ext q <;> simp [crossingPoint, ← div_eq_mul_inv, hg0, hw0]
  let F₂ : C(ℂ × ℝ, (EuclideanSpace ℝ (Fin 3))) :=
    (sweepMap (curveEdge δ hcd.contDiff_right.continuous)).comp (g.prodMap (ContinuousMap.id ℝ))
  have hF₂ : ∀ q : ℂ × ℝ, F₂ q = g q.1 - δ (projIcc 0 1 zero_le_one q.2 : ℝ) := fun q => by
    show g q.1 - δ (stdSimplexHomeomorphUnitInterval (stdSimplexHomeomorphUnitInterval.symm
      (projIcc 0 1 zero_le_one q.2)) : ℝ) = _
    rw [Homeomorph.apply_symm_apply]
  have hF₂' : HasFDerivAt F₂ (A.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) -
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (deriv (C.curve j) 0)) crossingPoint := by
    have hδd : HasDerivAt δ (deriv (C.curve j) 0) (1 / 2 : ℝ) := by
      refine HasDerivAt.comp_add_const (1 / 2 : ℝ) (-(1 / 2)) ?_
      rw [add_neg_cancel]
      exact ((C.smooth j).differentiable (by simp) _).hasDerivAt
    have hev : ∀ᶠ q : ℂ × ℝ in 𝓝 crossingPoint, F₂ q = g q.1 - δ q.2 := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show (0 : ℝ) < crossingPoint.2 by norm_num [crossingPoint])
          (show crossingPoint.2 < (1 : ℝ) by norm_num [crossingPoint]))] with q hq
      rw [hF₂, projIcc_of_mem _ hq]
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    exact (HasFDerivAt.comp (g := ⇑g) (f := Prod.fst) crossingPoint hgA hasFDerivAt_fst).sub
      ((HasFDerivAt.comp (g := δ) (f := Prod.snd) crossingPoint hδd.hasFDerivAt
        hasFDerivAt_snd).congr_fderiv (by ext q <;> simp))
  refine chainDegree_pushChain_eq_of_crossing (F₁ := F₁) (F₂ := F₂) hF₁' hF₂' (fun q hq => ?_)
    (fun q hq => ?_) ?_ ?_ ?_
  · constructor
    · intro h0
      by_cases hC : g q.1 ∈ C.image
      · have hz := hgC _ hC
        rw [hF₁, hz, hg0, hw0, smul_zero, add_zero, smul_eq_zero] at h0
        obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 (h0.resolve_right
          (h.ne_zero _ (hCE (mem_iUnion.2 ⟨j, 0, rfl⟩))))
        refine Prod.ext hz ?_
        have hn' : q.2 = (2 * n + 1) / 2 :=
          mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hn)
        have h1 := hq.2.1
        have h2 := hq.2.2
        rw [hn'] at h1 h2
        have h3 : (-1 : ℝ) < n := by linarith
        have h4 : (n : ℝ) < 1 := by linarith
        norm_cast at h3 h4
        obtain rfl : n = 0 := by omega
        rw [hn']; norm_num [crossingPoint]
      · exact absurd h0 (h.map_ne_zero hC)
    · rintro rfl
      rw [hF₁]
      simp [crossingPoint, ← div_eq_mul_inv, hg0, hw0]
  · rw [hF₂, sub_eq_zero]
    constructor
    · intro e
      obtain ⟨-, hz, k, hk⟩ := hτ.eq_imp j j (0, q.1)
        ((projIcc 0 1 zero_le_one q.2 : ℝ) + -(1 / 2), 0) (e.trans (hτ.core j _).symm)
      have hb := (projIcc (0 : ℝ) 1 zero_le_one q.2).2
      have h3 : (-1 : ℝ) < k := by linarith [hb.1]
      have h4 : (k : ℝ) < 1 := by linarith [hb.2]
      norm_cast at h3 h4
      obtain rfl : k = 0 := by omega
      refine Prod.ext hz ?_
      simp only [coe_projIcc, Int.cast_zero] at hk
      have hp : max 0 (min 1 q.2) = 1 / 2 := by linarith
      show q.2 = 1 / 2
      rcases le_total q.2 0 with h0 | h0
      · simp [h0] at hp
      rcases le_total q.2 1 with h1 | h1
      · simpa [h0, h1] using hp
      · simp [h1] at hp
    · rintro rfl
      show τ j (0, 0) = _
      rw [hτ.core, projIcc_of_mem _ (by norm_num [crossingPoint])]
      simp [δ, crossingPoint]
  · simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply,
      neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_one,
      mul_zero, neg_zero, zero_smul, map_zero, zero_add, add_zero, sub_zero, zero_sub, one_smul,
      neg_smul]
    set γ' := deriv (C.curve j) 0
    set a := A 1
    set b := A Complex.I
    rw [hg0]
    have hneg : ∀ (r : ℝ) (x y z : (EuclideanSpace ℝ (Fin 3))),
        tripleProduct (-(r • x)) y z = -r * tripleProduct x y z := by
      intro r x y z
      simp [tripleProduct, Matrix.det_fin_three]
      ring
    have hswap : ∀ x y z : (EuclideanSpace ℝ (Fin 3)), tripleProduct x z y = -tripleProduct x y z
        := by
      intro x y z
      simp [tripleProduct, Matrix.det_fin_three]
      ring
    have hne : tripleProduct γ' a b ≠ 0 := by
      have hT := det_comp_crossingCoordinates
        ((fderiv ℝ (τ j) (0, 0)).comp
          (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ : ℂ × ℝ →L[ℝ] ℝ × ℂ))
      have hγ : γ' = fderiv ℝ (τ j) (0, 0) (1, 0) := by
        have := ((hτ.smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
        refine Eq.trans ?_ this.deriv
        exact congrArg (fun f => deriv f 0) (funext fun t => (hτ.core j t).symm)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk] at hT
      rw [show a = fderiv ℝ (τ j) (0, 0) (0, 1) from rfl,
        show b = fderiv ℝ (τ j) (0, 0) (0, Complex.I) from rfl, hγ, ← hT]
      refine fun h0 => zero_ne_one' ℝ ?_
      have hbij : Bijective (((fderiv ℝ (τ j) (0, 0)).comp
          (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ : ℂ × ℝ →L[ℝ] ℝ × ℂ)).comp
            (crossingCoordinates : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ × ℝ)).toLinearMap :=
        ((hτ.deriv_bijective j _).comp (ContinuousLinearEquiv.bijective _)).comp
          crossingCoordinates.bijective
      exact absurd h0 (LinearEquiv.ofBijective _ hbij).isUnit_det'.ne_zero
    rw [hneg, show -γ' = -((1 : ℝ) • γ') by rw [one_smul], hneg]
    have hπ0 := Real.pi_pos
    rcases hne.lt_or_gt with hlt | hgt
    · have h' := hpos b a (by rw [hswap]; linarith)
      rw [hswap] at h'
      nlinarith [mul_pos h' (neg_pos.2 hlt)]
    · nlinarith [mul_pos (hpos a b hgt) hgt]
  · exact chainsWithin_mono (A := (univ : Set ℂ) ×ˢ Icc (0 : ℝ) 1) (B := crossingRegion)
      (fun q hq => ⟨trivial, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
      (prismChain_one_mem_chainsWithin (c := c) (by simp [chainsWithin_univ]))
  · have hb : singularBoundary ℂ 1 c ∈ chainsWithin {z : ℂ | z ≠ 0} 1 := by
      rw [hc]
      refine toChain_mem_chainsOf ?_
      rintro _ ⟨t, rfl⟩
      exact Circle.coe_ne_zero _
    have hsub : ({z : ℂ | z ≠ 0} ×ˢ univ : Set (ℂ × ℝ)) ⊆ ({crossingPoint}ᶜ : Set (ℂ × ℝ)) :=
      fun q hq e => hq.1 (congrArg Prod.fst e)
    rw [isCycleAway_succ, singularBoundary_prismChain]
    refine sub_mem (sub_mem
      (pushChain_mem _ (B := ({crossingPoint}ᶜ : Set (ℂ × ℝ))) (fun z e => ?_) c)
      (pushChain_mem _ (B := ({crossingPoint}ᶜ : Set (ℂ × ℝ))) (fun z e => ?_) c))
      (chainsWithin_mono hsub (prismChain_mem_chainsWithin 1 hb))
    · simpa [crossingPoint] using congrArg Prod.snd e
    · simpa [crossingPoint] using congrArg Prod.snd e

/-- The degree of the turn on a chain with boundary off the zeros is minus the sum of the linking
numbers of the boundary with their components. -/
theorem degree_eq_neg_sum_linkingCocycle (h : IsTurn E C.image v w ρ) (hE : IsOpen E)
    (hCE : C.image ⊆ E) (hw0 : ∀ j t, w (C.curve j t) = 0)
    (htr : ∀ j t, ∃ D : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)), HasFDerivAt w
        D (C.curve j t) ∧ ∀ a b,
      0 < tripleProduct (deriv (C.curve j) t) a b →
        0 < tripleProduct (v (C.curve j t)) (D a) (D b))
    (S : singularChains E 2) {y : singularChains ↥C.complement 1}
    (hy : pushChain (subtypeInclusion C.complement) 1 y =
      pushChain (subtypeInclusion E) 1 (singularBoundary E 1 S)) :
    h.degree S = -∑ j, evalChain (C.linkingCocycle j) (pushChain C.complementMap 1 y) := by
  choose d yd ε hyd hlk hε hdeg using h.exists_normalDisc hE hCE hw0 htr
  have haway : ∀ {S : singularChains E 2} {y : singularChains ↥C.complement 1},
      pushChain (subtypeInclusion C.complement) 1 y =
        pushChain (subtypeInclusion E) 1 (singularBoundary E 1 S) →
      IsCycleAway (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C.image) S := by
    intro S y hy
    have hm : pushChain (subtypeInclusion E) 1 (singularBoundary E 1 S) ∈
        chainsWithin (C.imageᶜ) 1 := hy ▸ pushChain_mem _ (fun p => p.2) y
    have := chainRestriction_mem_preimage (U := E) hm
    rw [chainRestriction_pushChain, preimage_compl] at this
    exact (isCycleAway_succ (z := S)).2 this
  set n := fun j => evalChain (C.linkingCocycle j) (pushChain C.complementMap 1 y)
  set S' := S - ∑ j, (n j * ε j) • d j
  set y' := y - ∑ j, (n j * ε j) • yd j
  have hy' : pushChain (subtypeInclusion C.complement) 1 y' =
      pushChain (subtypeInclusion E) 1 (singularBoundary E 1 S') := by
    simp only [y', S', map_sub, map_sum, map_zsmul, hy, hyd]
  have hy'0 : singularBoundary _ 0 y' = 0 := pushChain_subtypeInclusion_injective _ (by
    rw [pushChain_singularBoundary, hy', ← pushChain_singularBoundary, singularBoundary_boundary,
      map_zero, map_zero])
  obtain ⟨T, hT⟩ := C.exists_boundary_eq_of_linkingCocycle_complementMap_eq_zero hy'0 fun k => by
    simp only [y', map_sub, map_sum, map_zsmul, hlk, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases hε k with e | e <;> simp [n, e]
  -- so the rest is null away from the zeros, in space and so in the domain
  obtain ⟨W, hW⟩ := exists_boundary_eq_of_cycle (z := pushChain (subtypeInclusion E) 2 S' -
      pushChain (subtypeInclusion C.complement) 2 T)
    (by rw [map_sub, ← pushChain_singularBoundary, ← pushChain_singularBoundary, hT, hy', sub_self])
  have hnull : IsNullAway (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C.image) S' := by
    refine IsNullAway.of_pushChain C.isCompact_image.isClosed (by rwa [hE.interior_eq])
      (haway hy') ⟨W, ?_⟩
    rw [hW, sub_sub_cancel]
    exact pushChain_mem _ (fun p => p.2) T
  have hdsum : ∀ s : Finset (Fin C.numComponents),
      IsCycleAway (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C.image) (∑ j ∈ s, (n j * ε j) • d j)
          ∧
        h.degree (∑ j ∈ s, (n j * ε j) • d j) = -∑ j ∈ s, n j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : IsCycleAway (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C.image)
          (0 : singularChains E 2) := by
        simp [IsCycleAway]
      simpa [h0] using h.degree_zsmul h0 0
    | insert k s hk ih =>
      have hk' := (haway (hyd k)).zsmul (n k * ε k)
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      refine ⟨?_, ?_⟩
      · rw [IsCycleAway, map_add]
        exact add_mem hk' ih.1
      · rw [h.degree_add hk' ih.1, h.degree_zsmul (haway (hyd k)), ih.2, hdeg]
        rcases hε k with e | e <;> simp [e] <;> ring
  have hsplit := h.degree_add (haway hy') (hdsum Finset.univ).1
  rw [h.degree_eq_zero_of_isNullAway hnull, sub_add_cancel, zero_add, (hdsum _).2] at hsplit
  exact hsplit

end IsTurn

end FieldDegree

end Canon

end
