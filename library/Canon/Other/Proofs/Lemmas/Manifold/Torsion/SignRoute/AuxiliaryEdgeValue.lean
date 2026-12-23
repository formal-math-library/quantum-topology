import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CoreEdgeLinking

/-!
# The boundary of a weighted fundamental cycle at an auxiliary circle

In a setup of a surgery a further circle off the link is carried to a circle of a subcomplex. The
fundamental cycle weighted by the linking values of a component, changed by a potential, has as
boundary at an edge of that circle the incidence of its head where the component is the circle,
and nothing where it misses the tube of the circle.

## Main results

* `Canon.Link.IsOpenTubeFamily.linkingNumber_discCircle_at`
* `Canon.Link.IsSurgeryGluing.weightedChain_weightedChain_eq_incidence_of_auxiliary`,
  `Canon.Link.IsSurgeryGluing.weightedChain_weightedChain_eq_zero_of_auxiliary`
-/

noncomputable section

open Set Topology Function ComplexConjugate
open scoped Manifold ContDiff Real

namespace Canon.Link

open SolidTorus (coverManifoldOrientation)
open BasedChainComplex (weightedChain)

namespace IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {i j : Fin L.numComponents} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The unit circles in the discs of a tube link a curve off the punctured tube alike. -/
theorem linkingNumber_discCircle_shift (h : L.IsOpenTubeFamily τ) (y : ℝ)
    (hoff : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ∀ s, c s ≠ τ i p)
    (hd : AreDisjointLoops (fun t => τ i (y, unitPoint t)) c) :
    ∃ hd₀ : AreDisjointLoops (fun t => τ i (0, unitPoint t)) c,
      Canon.linkingNumber hd = Canon.linkingNumber hd₀ := by
  have hd₀ : AreDisjointLoops (fun t => τ i (0, unitPoint t)) c :=
    { contDiff_left := ((h.smooth i).comp (contDiff_const.prodMk
        contDiff_unitPoint)).of_le (by simp)
      contDiff_right := hd.contDiff_right
      periodic_left := fun t => by simp [unitPoint_add_one]
      periodic_right := hd.periodic_right
      apply_ne := fun s t e => hoff (0, unitPoint s) (Circle.coe_ne_zero _) t e.symm }
  refine ⟨hd₀, ?_⟩
  rw [← linkingNumber_comm hd, ← linkingNumber_comm hd₀]
  refine GridPolygon.linkingNumber_eq_of_deformation hd.symm hd₀.symm
    (H := fun u t => τ i ((1 - (projIcc 0 1 zero_le_one u : ℝ)) * y, unitPoint t)) ?_
    (fun u => by rw [show unitPoint 1 = unitPoint 0 by simpa using unitPoint_add_one 0])
    (fun t => by simp) (fun t => by simp) fun u t s => hoff _ (Circle.coe_ne_zero _) s
  exact (h.smooth i).continuous.comp
    ((((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).mul
      continuous_const).comp continuous_fst).prodMk
        ((show Continuous unitPoint by unfold unitPoint; fun_prop).comp continuous_snd))

/-- The unit circle in any disc of a positive tube links the core once and no other component. -/
theorem linkingNumber_discCircle_at (h : L.IsOpenTubeFamily τ)
    (hp : PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) 0) (y : ℝ)
    (hd : AreDisjointLoops (fun t => τ i (y, unitPoint t)) (L.curve j)) :
    Canon.linkingNumber hd = if j = i then 1 else 0 := by
  obtain ⟨hd₀, e⟩ := h.linkingNumber_discCircle_shift y (fun p hp0 s e => hp0
    (h.eq_imp j i (s, 0) p ((h.core j s).trans e)).2.1.symm) hd
  exact e.trans (h.linkingNumber_tubeMeridian_of_positive hp hd₀)

/-- The unit circle in any disc of a tube does not link a curve off the tube. -/
theorem linkingNumber_discCircle_at_of_notMem (h : L.IsOpenTubeFamily τ) (y : ℝ)
    (hoff : ∀ p s, c s ≠ τ i p) (hd : AreDisjointLoops (fun t => τ i (y, unitPoint t)) c) :
    Canon.linkingNumber hd = 0 := by
  obtain ⟨hd₀, e⟩ := h.linkingNumber_discCircle_shift y (fun p _ => hoff p) hd
  have key : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : AreDisjointLoops γ c),
      γ = (fun t => τ i (0, ((1 : ℝ) : ℂ) * unitPoint t)) → Canon.linkingNumber hγ = 0 := by
    rintro γ hγ rfl
    exact h.linkingNumber_discCircle_of_notMem one_pos one_lt_two (fun t z _ => hoff (t, z)) hγ
  exact e.trans (key hd₀ (funext fun t => by simp))

/-- With the discs conjugated tubes of a link are tubes of it. -/
theorem comp_discReflection (h : L.IsOpenTubeFamily τ) :
    L.IsOpenTubeFamily fun k => τ k ∘ discReflection where
  smooth k := (h.smooth k).comp (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).contDiff
  periodic k t z := h.periodic k t _
  deriv_bijective k p := by
    rw [fderiv_comp p ((h.smooth k).differentiable (by simp) _)
      discReflection.differentiableAt, ContinuousLinearEquiv.fderiv]
    exact (h.deriv_bijective k _).comp discReflection.bijective
  eq_imp k l p q e := by
    obtain ⟨hkl, hz, hm⟩ := h.eq_imp k l _ _ e
    exact ⟨hkl, (starRingEnd ℂ).injective hz, hm⟩
  core k t := by simpa using h.core k t

end IsOpenTubeFamily

namespace IsSurgeryGluing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)] [Fintype (Cell M 3)]
  [DecidableEq (Cell M 2)] {o : ManifoldOrientation (𝓡 3) M}
  {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
  {U : Link} {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  (hτU : U.IsOpenTubeFamily τU) {i : Fin U.numComponents}
  (hoff : ∀ p, toSphereThree (τU i p) ∉ L.sphereImage)
  {h : M ≃ₜ M} (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M))
  (T : SmoothTriangulation 3 M) {ι : Type*} [Fintype ι]
  {face : ∀ n, Cell M n → Finset (Fin T.numVertices)}
  (hs : IsSimplicialCells (fun p => (T.homeo.symm p : Fin T.numVertices → ℝ)) face)
  {n : Cell M 3 → ℤ}
  (hcyc : ∀ F', ∑ t, ∑ k : Fin 4, (if hs.facet t k = F' then (-1) ^ (k : ℕ) * n t else 0) = 0)
  (hfund : IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain))
  {fc : ι → Finset (Fin T.numVertices)} (hfc : Injective fc)
  (hcell : ∀ k a, ∃ r, fc r = face k a) (hface : ∀ r, ∃ k a, face k a = fc r) {d : ι → ι → ℤ}
  (hd : ∀ r s, d r s = simplexIncidence (fc r) (fc s)) {μ : ι → ℝ}
  (hμ : ∀ t r, fc r = face 3 t → μ r = n t) (hμ₀ : ∀ r, μ r ≠ 0 → (fc r).card = 4)
  {C Qb : Finset (Fin T.numVertices)} (hQC : Qb ⊆ C)
  (hC : ∀ r, fc r ⊆ C → (fc r).card ≤ 2)
  {L' : Link} (hL : L.sphereImage ⊆ L'.sphereImage)
  (e : ↥(L'.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) (he : ∀ q, (e q : M) = h (ψ q))
  {Φ : C(ℝ × ℂ, M)} (hΦ : ∀ p, Φ p = h (ψ (toSphereThree (τU i p))))
  (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p) (hopen : IsOpenMap Φ)
  (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
  (hoffC : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ p ∉ T.simplex C)
  (hcore : range (fun t : ℝ => Φ (t, 0)) = T.simplex Qb)
  (θ : ↥(T.simplex C)ᶜ → ℤ) {j : Fin L'.numComponents}
  {w : ι → ι → ℝ}
  (hw : ∀ r s, fc r ⊆ fc s → ¬fc r ⊆ C →
    ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (T.homeo.symm x : Fin T.numVertices → ℝ) = simplexBarycentre (fc s) →
      (T.homeo.symm y : Fin T.numVertices → ℝ) = simplexBarycentre (fc r) →
      (∀ t : unitInterval, (γ t : M) ∈ T.simplex (fc s)) →
        w r s = ((L'.linkingCocycle j (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          (θ y - θ x) : ℤ) : ℝ))
  {t : ι} (ht : fc t ⊆ Qb) {p p' : Fin T.numVertices} (hpp : p ≠ p')
  (htp : fc t = {p, p'}) {x y : ℝ} (hxy : x < y) (hx : Φ (x, 0) ∈ T.simplex {p})
  (hy : Φ (y, 0) ∈ T.simplex {p'}) (hseg : ∀ s ∈ Icc x y, Φ (s, 0) ∈ T.simplex (fc t))

include g hτU hoff hh hcyc hfund hfc hcell hface hd hμ hμ₀ hQC hC hL he hΦ hper hopen hinj
    hoffC hcore hw ht
  hpp htp hxy hx hy hseg

/-- At an edge of an auxiliary circle the boundary of the weighted fundamental cycle is the number
of times the circles in the discs of its tube link the component, times the incidence of the head
of the edge. -/
theorem weightedChain_weightedChain_eq_of_auxiliary {k : ℤ}
    (hpU : ∀ x : ℝ, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
      (τU i) (x, 0))
    (hlk : ∀ (y' : ℝ) (hd' : AreDisjointLoops (fun s => τU i (y', unitPoint s)) (L'.curve j)),
      Canon.linkingNumber hd' = k) :
    weightedChain d 1 (weightedChain d w μ) t = (k : ℝ) * simplexIncidence {p'} (fc t) := by
  let q : M → Fin T.numVertices → ℝ := fun p => (T.homeo.symm p : Fin T.numVertices → ℝ)
  have hsimp : ∀ Q, T.simplex Q = q ⁻¹' closedSimplex Q := T.simplex_eq_preimage_closedSimplex
  let ι' : ↥(q ⁻¹' closedSimplex C)ᶜ ≃ₜ ↥(T.simplex C)ᶜ := Homeomorph.setCongr (by rw [hsimp])
  let c : C(↥(q ⁻¹' closedSimplex C)ᶜ, ↥(L'.sphereImage)ᶜ) := ι'.trans e.symm
  let cj : C(ℝ × ℂ, ℝ × ℂ) := ⟨fun p => (p.1, conj p.2),
    continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd)⟩
  let Φ₀ : C(ℝ × ℂ, M) := (h.symm : C(M, M)).comp Φ
  have hΦ₀ : ∀ p, Φ₀ p = ψ (toSphereThree (τU i p)) := fun p =>
    (congrArg h.symm (hΦ p)).trans (h.symm_apply_apply _)
  have hτoff : ∀ p, τU i p ∉ L.image := fun p hp => hoff p (mem_image_of_mem _ hp)
  have hpos : ∀ s, IsPositiveTubeAt o Φ₀ s := fun s => by
    have hd₁ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree)
        (τU i (s, 0)) :=
      ((g.exterior_localDiffeomorph _ (hoff _)).mdifferentiableAt (by simp)).comp _
        ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
    have hd₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (τU i) (s, 0) :=
      ((hτU.smooth i).differentiable (by simp) _).mdifferentiableAt
    have hco : (Φ₀ : ℝ × ℂ → M) = (ψ ∘ toSphereThree) ∘ τU i := funext hΦ₀
    exact isPositiveTubeAt_of_preservesOrientationAt (hco ▸ hd₁.comp _ hd₂)
      (hco ▸ (g.preservesOrientationAt (hτoff _)).comp (hpU s) hd₁ hd₂)
  have hvert : ∀ {z : M} {v : Fin T.numVertices}, z ∈ T.simplex {v} → q z = Pi.single v 1 := by
    intro z v hz
    obtain ⟨⟨-, h1⟩, h0⟩ := (hsimp _).subset hz
    have h0' : ∀ u, u ≠ v → q z u = 0 := fun u hu => h0 u (by simpa using hu)
    funext u
    by_cases hu : u = v
    · subst hu
      rw [Pi.single_eq_same, ← h1, Finset.sum_eq_single u (fun u' _ hu' => h0' u' hu') (by simp)]
    · rw [Pi.single_eq_of_ne hu, h0' u hu]
  let δθ : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1 → ℤ := fun s =>
    θ (ι' (s (simplexVertex 1))) - θ (ι' (s (simplexVertex 0)))
  let f₀ : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1 → ℤ := fun s =>
    L'.linkingCocycle j (c.comp s) + δθ s
  have hf₀ : ∀ z, evalChain f₀ (singularBoundary ↥(q ⁻¹' closedSimplex C)ᶜ 1 z) = 0 := by
    intro z
    have e' : evalChain (fun s => L'.linkingCocycle j (c.comp s) +
        (θ (ι' (s (simplexVertex 1))) - θ (ι' (s (simplexVertex 0))))) =
        (evalChain (L'.linkingCocycle j)).comp (pushChain c 1) +
          evalChain fun s : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1 =>
            θ (ι' (s (simplexVertex 1))) - θ (ι' (s (simplexVertex 0))) :=
      singularChains_addHom_ext fun s => by simp [evalChain_toChain, pushChain_toChain]
    have e'' : ((evalChain fun s : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1 =>
        θ (ι' (s (simplexVertex 1))) - θ (ι' (s (simplexVertex 0)))).comp
          (singularBoundary ↥(q ⁻¹' closedSimplex C)ᶜ 1)) = 0 :=
      singularChains_addHom_ext fun s => by
        simp [singularBoundary_toChain, Fin.sum_univ_three, SingularSimplex.face,
          evalChain_toChain, simplexVertex, stdSimplex.map_vertex, Fin.succAbove]
    show evalChain f₀ _ = 0
    rw [show f₀ = _ from rfl, e', AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        pushChain_singularBoundary,
      L'.evalChain_linkingCocycle_boundary, zero_add]
    exact DFunLike.congr_fun e'' z
  have hlong : ∀ (y' : ℝ) (γ : C(unitInterval, ↥(q ⁻¹' closedSimplex C)ᶜ)),
      (∀ s : unitInterval, (γ s : M) = Φ.comp cj (y', unitPoint (-(s : ℝ)))) →
        f₀ (Canon.pathSimplex γ) = -(-k) := by
    intro y' γ hγ
    have hγ' : ∀ s : unitInterval, (γ s : M) = h (ψ (toSphereThree (τU i (y', unitPoint s)))) :=
      fun s => by
        rw [hγ, ← hΦ]
        show Φ (y', conj (unitPoint (-(s : ℝ)))) = _
        congr 2
        simp [unitPoint, ← Complex.exp_conj, map_ofNat, Complex.exp_neg]
    have hpt : ∀ s : ℝ, (e.symm ⟨Φ (y', unitPoint s), hoffC _ (Circle.coe_ne_zero _)⟩ :
        SphereThree) = toSphereThree (τU i (y', unitPoint s)) := fun s => by
      have h' := he (e.symm ⟨Φ (y', unitPoint s), hoffC _ (Circle.coe_ne_zero _)⟩)
      rw [e.apply_symm_apply] at h'
      exact (g.exterior_injective (hoff _) (fun hm => (e.symm _).2 (hL hm))
        (h.injective ((hΦ _).symm.trans h'))).symm
    have hd' : AreDisjointLoops (fun s => τU i (y', unitPoint s)) (L'.curve j) :=
      { contDiff_left :=
          ((hτU.smooth i).comp (contDiff_const.prodMk contDiff_unitPoint)).of_le (by simp)
        contDiff_right := (L'.smooth j).of_le (by simp)
        periodic_left := fun s => by simp [unitPoint_add_one]
        periodic_right := L'.periodic j
        apply_ne := fun s u e' => (e.symm ⟨_, hoffC (y', unitPoint s) (Circle.coe_ne_zero _)⟩).2
          (by rw [hpt, e']; exact mem_image_of_mem _ (mem_iUnion.2 ⟨j, u, rfl⟩)) }
    have hcl : γ 1 = γ 0 := Subtype.ext (by
      rw [hγ', hγ']
      simp [show unitPoint 1 = unitPoint 0 by simpa using unitPoint_add_one 0])
    have hv : ∀ l : Fin 2, (Canon.pathSimplex γ) (simplexVertex l) = γ (if l = 1 then 1 else 0) :=
      fun l => congrArg γ (Subtype.ext (by fin_cases l <;> simp [simplexVertex]))
    show L'.linkingCocycle j (c.comp (Canon.pathSimplex γ)) +
      (θ (ι' ((Canon.pathSimplex γ) _)) - θ (ι' ((Canon.pathSimplex γ) _))) = _
    rw [hv, hv, neg_neg, if_pos rfl, if_neg (by decide : (0 : Fin 2) ≠ 1), hcl, sub_self, add_zero]
    refine (L'.linkingCocycle_eq_linkingNumber j (c.comp γ) hd' fun s => ?_).trans (hlk y' hd')
    refine (congrArg (fun z => (e.symm z : SphereThree)) (Subtype.ext ?_)).trans (hpt s)
    show (γ s : M) = Φ (y', unitPoint s)
    rw [hγ', hΦ]
  have hg : ∀ r s, fc r ⊆ fc s → ¬fc r ⊆ C →
      ∀ (x' y' : ↥(q ⁻¹' closedSimplex C)ᶜ) (γ : Path x' y'),
        q x' = simplexBarycentre (fc s) → q y' = simplexBarycentre (fc r) →
          (∀ u : unitInterval, q (γ u) ∈ closedSimplex (fc s)) →
            w r s = (f₀ (Hurewicz.pathSimplex γ) : ℝ) := by
    intro r s hrs hr x' y' γ hx' hy' hγ
    rw [hw r s hrs hr (ι' x') (ι' y') (γ.map ι'.continuous) hx' hy'
      fun u => (hsimp (fc s)).ge (hγ u)]
    have h0 : (Hurewicz.pathSimplex γ) (simplexVertex 0) = x' :=
      (congrArg γ (Subtype.ext (by simp [simplexVertex]))).trans γ.source
    have h1 : (Hurewicz.pathSimplex γ) (simplexVertex 1) = y' :=
      (congrArg γ (Subtype.ext (by simp [simplexVertex]))).trans γ.target
    show _ = ((L'.linkingCocycle j (c.comp (Hurewicz.pathSimplex γ)) +
      (θ (ι' _) - θ (ι' _)) : ℤ) : ℝ)
    rw [h0, h1]
    rfl
  refine (hs.weightedChain_weightedChain_eq_of_arc hh hcyc hfund
    hfc hcell hface hd hμ hμ₀ hQC hC
    (Φ := Φ.comp cj) (Φ₀ := Φ₀) (fun p => ?_) hpos (fun p k => hper (cj p) k)
    (hopen.comp ((Homeomorph.refl ℝ).prodCongr Complex.conjCLE.toHomeomorph).isOpenMap)
    (fun p q hpq => ?_) (fun p hp => hsimp C ▸ hoffC (cj p) (by simpa [cj] using hp))
    (Eq.trans (by simp [cj]) (hcore.trans (hsimp Qb)))
    (v := -k) hf₀ hlong hg ht hpp htp hxy
    (by simpa [cj] using hvert hx) (by simpa [cj] using hvert hy)
    (fun s hs' => by simpa [cj] using (hsimp (fc t)).subset (hseg s hs'))).trans (by simp)
  · show Φ (p.1, conj (conj p.2)) = h (h.symm (Φ p))
    rw [Complex.conj_conj, h.apply_symm_apply]
  · obtain ⟨h2, hk⟩ := hinj _ _ hpq
    exact ⟨(starRingEnd ℂ).injective h2, hk⟩

/-- With the disc of the tube conjugated where it is negative, the boundary is the number of times
the circles in its discs link the component times the incidence of the head. -/
theorem exists_positive_weightedChain_eq :
    ∃ τ' : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3), U.IsOpenTubeFamily τ' ∧
      (∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ' i) p) ∧
      (∀ p, ∃ p', τ' i p = τU i p') ∧
      ∀ k : ℤ, (∀ (y' : ℝ) (hd' : AreDisjointLoops (fun s => τ' i (y', unitPoint s)) (L'.curve j)),
          Canon.linkingNumber hd' = k) →
        weightedChain d 1 (weightedChain d w μ) t = (k : ℝ) * simplexIncidence {p'} (fc t) := by
  rcases hτU.preservesOrientationAt_of_tubeSign i with ⟨-, hp⟩ | ⟨-, hp⟩
  · exact ⟨τU, hτU, hp, fun p => ⟨p, rfl⟩, fun k hlk =>
      g.weightedChain_weightedChain_eq_of_auxiliary hτU hoff hh T hs hcyc hfund hfc hcell hface hd
        hμ hμ₀ hQC hC hL e he hΦ hper hopen hinj hoffC hcore θ hw ht hpp htp hxy hx hy hseg
        (fun x => hp (x, 0)) hlk⟩
  have hp' : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
      (τU i ∘ discReflection) p := fun p => by
    have h1 := preservesOrientationAt_neg_neg_iff.2 (hp (discReflection p))
    rw [neg_neg] at h1
    exact PreservesOrientationAt.comp (g := τU i) (f := discReflection) h1
      (preservesOrientationAt_neg_cover det_discReflection_neg p)
      ((hτU.smooth i).differentiable (by simp) _).mdifferentiableAt
      (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  refine ⟨fun k => τU k ∘ discReflection, hτU.comp_discReflection, hp',
    fun p => ⟨_, rfl⟩, fun k hlk => ?_⟩
  let cj : C(ℝ × ℂ, ℝ × ℂ) := ⟨discReflection, discReflection.continuous⟩
  have hcj : ∀ s : ℝ, cj (s, 0) = (s, 0) := fun s => by simp [cj]
  exact g.weightedChain_weightedChain_eq_of_auxiliary hτU.comp_discReflection
    (fun p => hoff _) hh T hs hcyc hfund hfc hcell hface hd hμ hμ₀ hQC hC hL e he
    (Φ := Φ.comp cj) (fun p => hΦ _) (fun p k => hper (cj p) k)
    (hopen.comp discReflection.toHomeomorph.isOpenMap)
    (fun p q hpq => ⟨(starRingEnd ℂ).injective (hinj _ _ hpq).1, (hinj _ _ hpq).2⟩)
    (fun p hp => hoffC (cj p) (by simpa [cj] using hp))
    (Eq.trans (by simp [hcj]) hcore) θ hw ht hpp htp hxy (by simpa [hcj] using hx)
    (by simpa [hcj] using hy) (fun s hs' => by simpa [hcj] using hseg s hs')
    (fun x => hp' (x, 0)) hlk

/-- Where the component is the auxiliary circle the boundary at an edge of the circle is the
incidence of its head. -/
theorem weightedChain_weightedChain_eq_incidence_of_auxiliary (hj : L'.curve j = U.curve i) :
    weightedChain d 1 (weightedChain d w μ) t = simplexIncidence {p'} (fc t) := by
  obtain ⟨τ', hτ', hp, -, key⟩ := g.exists_positive_weightedChain_eq hτU hoff hh T hs hcyc hfund
    hfc hcell hface hd hμ hμ₀ hQC hC hL e he hΦ hper hopen hinj hoffC hcore θ hw ht hpp htp hxy hx
    hy hseg
  refine (key 1 fun y' hd' => ?_).trans (by simp)
  revert hd'
  rw [hj]
  exact fun hd' => (hτ'.linkingNumber_discCircle_at (hp 0) y' hd').trans (if_pos rfl)

/-- Where the component misses the tube of the auxiliary circle the boundary at an edge of the
circle vanishes. -/
theorem weightedChain_weightedChain_eq_zero_of_auxiliary (hj : ∀ p s, L'.curve j s ≠ τU i p) :
    weightedChain d 1 (weightedChain d w μ) t = 0 := by
  obtain ⟨τ', hτ', -, hr, key⟩ := g.exists_positive_weightedChain_eq hτU hoff hh T hs hcyc hfund
    hfc hcell hface hd hμ hμ₀ hQC hC hL e he hΦ hper hopen hinj hoffC hcore θ hw ht hpp htp hxy hx
    hy hseg
  refine (key 0 fun y' hd' => hτ'.linkingNumber_discCircle_at_of_notMem y'
      (fun p s => ?_) hd').trans
    (by simp)
  obtain ⟨q, hq⟩ := hr p
  exact hq ▸ hj q s

end IsSurgeryGluing

end Canon.Link

end
