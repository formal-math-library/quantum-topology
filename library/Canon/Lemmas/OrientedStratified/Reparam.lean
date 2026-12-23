/-
Changes of the coordinate of a half line in a product of stratified manifolds.
-/
import Canon.Lemmas.OrientedStratified.Interior

/-!
# Changes of the coordinate of the half line

A diffeomorphism `e` between open subsets of `[0, ∞)` that keeps the end point gives an
isomorphism `(x, t) ↦ (x, e t)` of open subspaces of `X × [0, ∞)` when it is increasing, and one
onto `X × [0, ∞)` with all orientations reversed when it is decreasing.

* `OrientedStratified.Stratification.isOrientedIsoAt_reparam`: the increasing case.
* `OrientedStratified.Stratification.isOrientedIsoAt_reparam_rev`: the decreasing case.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped ContDiff Manifold

noncomputable section

universe u

namespace SignedModel

variable {j : ℕ}

/-- A change of the last coordinate by a diffeomorphism of open subsets of the half line, the
sign multiplied by that of the derivative, is a smooth change of coordinates. -/
theorem exists_mem_smoothGroupoid_mapLast {σ : ℤˣ} (e : OpenPartialHomeomorph ℝ ℝ)
    (hs : ContDiffOn ℝ ∞ e e.source) (hs' : ContDiffOn ℝ ∞ e.symm e.target)
    (hd : ∀ t ∈ e.source, 0 < sign σ * deriv e t)
    (hpos : ∀ t ∈ e.source, 0 < t ↔ 0 < e t) (hzero : ∀ t ∈ e.source, t = 0 ↔ e t = 0) :
    ∃ τ ∈ smoothGroupoid (lastIn j (Ici (0 : ℝ))),
      τ.source = {p | (p.2 : Fin (j + 1) → ℝ) (Fin.last j) ∈ e.source} ∧
      ∀ p ∈ τ.source, (τ p).1 = σ * p.1 ∧ ((τ p).2 : Fin (j + 1) → ℝ) = mapLast j e p.2 := by
  classical
  have hnn : ∀ t ∈ e.source, 0 ≤ t ↔ 0 ≤ e t := fun t ht => by
    constructor <;> intro h <;> rcases h.lt_or_eq with h | h
    · exact ((hpos t ht).1 h).le
    · exact ((hzero t ht).1 h.symm).ge
    · exact ((hpos t ht).2 h).le
    · exact ((hzero t ht).2 h.symm).ge
  have hnn' : ∀ t ∈ e.target, 0 ≤ t ↔ 0 ≤ e.symm t := fun t ht => by
    simpa [e.right_inv ht] using (hnn _ (e.map_target ht)).symm
  have hpos' : ∀ t ∈ e.target, 0 < t ↔ 0 < e.symm t := fun t ht => by
    simpa [e.right_inv ht] using (hpos _ (e.map_target ht)).symm
  have hd' : ∀ t ∈ e.target, 0 < sign σ * deriv e.symm t := fun t ht => by
    have hx := e.map_target ht
    have h₁ : HasDerivAt e (deriv e (e.symm t)) (e.symm t) :=
      ((hs.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
    have h₂ : HasDerivAt e.symm (deriv e.symm t) t :=
      ((hs'.contDiffAt (e.open_target.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hcomp : HasDerivAt (e ∘ e.symm) (deriv e (e.symm t) * deriv e.symm t) t := h₁.comp t h₂
    have hid : HasDerivAt (e ∘ e.symm) 1 t :=
      (hasDerivAt_id t).congr_of_eventuallyEq
        (eventually_of_mem (e.open_target.mem_nhds ht) fun u hu => e.right_inv hu)
    have hmul := hcomp.unique hid
    have hx' := hd _ hx
    have key : (sign σ * deriv e (e.symm t)) * (sign σ * deriv e.symm t) = 1 := by
      rw [mul_mul_mul_comm, sign_mul_self, one_mul, hmul]
    by_contra hle
    nlinarith [not_lt.1 hle]
  let last : SignedModel (lastIn j (Ici (0 : ℝ))) → ℝ := fun p =>
    (p.2 : Fin (j + 1) → ℝ) (Fin.last j)
  have hlast : Continuous last :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  let step : (ℝ → ℝ) → SignedModel (lastIn j (Ici (0 : ℝ))) →
      SignedModel (lastIn j (Ici (0 : ℝ))) :=
    fun φ p => if h : 0 ≤ φ (last p) then
      (σ * p.1, ⟨mapLast j φ p.2, by
        show mapLast j φ p.2 (Fin.last j) ∈ Ici (0 : ℝ)
        rwa [mapLast_last]⟩)
    else p
  have step_eq : ∀ (φ : ℝ → ℝ) p, 0 ≤ φ (last p) →
      (step φ p).1 = σ * p.1 ∧ ((step φ p).2 : Fin (j + 1) → ℝ) = mapLast j φ p.2 :=
    fun φ p h => by simp [step, h]
  have inv : ∀ (f f' : OpenPartialHomeomorph ℝ ℝ),
      (∀ t ∈ f.source, 0 ≤ t ↔ 0 ≤ f t) → (∀ t, t ∈ f.source → f' (f t) = t) →
      ∀ p, last p ∈ f.source → step f' (step f p) = p := by
    intro f f' hf hff p hp
    obtain ⟨h1, h2⟩ := step_eq f p ((hf _ hp).1 p.2.2)
    have h3 : last (step f p) = f (last p) := by
      show ((step f p).2 : Fin (j + 1) → ℝ) (Fin.last j) = _
      rw [h2, mapLast_last]
    obtain ⟨h4, h5⟩ := step_eq f' (step f p) (by rw [h3, hff _ hp]; exact p.2.2)
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [h4, h1, ← mul_assoc, Int.units_mul_self, one_mul]
    · rw [h5, h2, mapLast_mapLast, mapLast_eq_self]
      exact hff _ hp
  have cont : ∀ (f : OpenPartialHomeomorph ℝ ℝ), (∀ t ∈ f.source, 0 ≤ t ↔ 0 ≤ f t) →
      ContinuousOn (step f) (last ⁻¹' f.source) := by
    intro f hf
    have heq : ∀ p ∈ last ⁻¹' f.source,
        (step f p).1 = σ * p.1 ∧ ((step f p).2 : Fin (j + 1) → ℝ) = mapLast j f p.2 :=
      fun p hp => step_eq f p ((hf _ hp).1 p.2.2)
    refine ContinuousOn.prodMk (f := fun p => (step f p).1) (g := fun p => (step f p).2) ?_ ?_
    · exact (continuous_of_discreteTopology.comp continuous_fst).continuousOn.congr
        fun p hp => (heq p hp).1
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      have hsn : Continuous fun p : SignedModel (lastIn j (Ici (0 : ℝ))) =>
          ((snocEquiv j).symm p.2).1 :=
        continuous_fst.comp
          ((snocEquiv j).symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
      exact ((snocEquiv j).continuous.comp_continuousOn (hsn.continuousOn.prodMk
        (f.continuousOn.comp hlast.continuousOn fun _ h => h))).congr fun p hp => (heq p hp).2
  let τ : OpenPartialHomeomorph (SignedModel (lastIn j (Ici (0 : ℝ))))
      (SignedModel (lastIn j (Ici (0 : ℝ)))) :=
    { toFun := step e
      invFun := step e.symm
      source := last ⁻¹' e.source
      target := last ⁻¹' e.target
      map_source' := fun p hp => by
        show ((step e p).2 : Fin (j + 1) → ℝ) (Fin.last j) ∈ e.target
        rw [(step_eq e p ((hnn _ hp).1 p.2.2)).2, mapLast_last]
        exact e.map_source hp
      map_target' := fun p hp => by
        show ((step e.symm p).2 : Fin (j + 1) → ℝ) (Fin.last j) ∈ e.source
        rw [(step_eq e.symm p ((hnn' _ hp).1 p.2.2)).2, mapLast_last]
        exact e.map_target hp
      left_inv' := inv e e.symm hnn fun t ht => e.left_inv ht
      right_inv' := inv e.symm e hnn' fun t ht => e.right_inv ht
      open_source := e.open_source.preimage hlast
      open_target := e.open_target.preimage hlast
      continuousOn_toFun := cont e hnn
      continuousOn_invFun := cont e.symm hnn' }
  have change : ∀ (f : OpenPartialHomeomorph ℝ ℝ), ContDiffOn ℝ ∞ f f.source →
      (∀ t ∈ f.source, 0 < sign σ * deriv f t) → (∀ t ∈ f.source, 0 < t ↔ 0 < f t) →
      (∀ t ∈ f.source, 0 ≤ t ↔ 0 ≤ f t) →
      ∀ p, last p ∈ f.source → IsSmoothChangeAt 1 (step f) p := by
    intro f hfs hfd hfp hfn p hp
    have h : IsSmoothChangeAt σ (fun q => ((step f q).1 * σ, (step f q).2)) p := by
      refine isSmoothChangeAt_of_mapLast (φ := f) ?_ (hfs.contDiffAt (f.open_source.mem_nhds hp))
        (hfd _ hp) (by rw [interior_Ici]; exact hfp _ hp)
      filter_upwards [hlast.continuousAt.preimage_mem_nhds (f.open_source.mem_nhds hp)] with q hq
      obtain ⟨h1, h2⟩ := step_eq f q ((hfn _ hq).1 q.2.2)
      exact ⟨by rw [h1, mul_comm σ, mul_assoc, Int.units_mul_self, mul_one], h2⟩
    have h' := h.comp (isSmoothChangeAt_mulSign σ _)
    rw [Int.units_mul_self] at h'
    refine h'.congr (Eventually.of_forall fun q => Prod.ext ?_ rfl)
    show (step f q).1 = σ * ((step f q).1 * σ)
    rw [mul_comm, mul_assoc, Int.units_mul_self, mul_one]
  exact ⟨τ, ⟨fun p hp => change e hs hd hpos hnn p hp,
    fun p hp => change e.symm hs' hd' hpos' hnn' p hp⟩, rfl,
    fun p hp => step_eq e p ((hnn _ hp).1 p.2.2)⟩

end SignedModel

namespace MaximalAtlas

variable {j : ℕ} {G : StructureGroupoid (SignedModel (univ : Set (Fin j → ℝ)))}
  {G' : StructureGroupoid (SignedModel (lastIn j (Ici (0 : ℝ))))} [ClosedUnderRestriction G']
  {X : Type*} [TopologicalSpace X]

/-- A product chart followed by a change of the coordinate of the half line is a chart in which
that change of coordinate reads as the identity. -/
theorem exists_reparam_charts (a : MaximalAtlas G X) (hG : ∀ τ ∈ G, liftPartial (Ici 0) τ ∈ G')
    {σ : ℤˣ} (e : OpenPartialHomeomorph ℝ ℝ)
    (τ : OpenPartialHomeomorph (SignedModel (lastIn j (Ici (0 : ℝ))))
      (SignedModel (lastIn j (Ici (0 : ℝ)))))
    (hτ : τ ∈ G')
    (hτs : τ.source = {p | (p.2 : Fin (j + 1) → ℝ) (Fin.last j) ∈ e.source})
    (hτv : ∀ p ∈ τ.source, (τ p).1 = σ * p.1 ∧
      ((τ p).2 : Fin (j + 1) → ℝ) = mapLast j e p.2)
    (p : X × (Ici 0 : Set ℝ)) (hp : (p.2 : ℝ) ∈ e.source)
    (f : X × (Ici 0 : Set ℝ) → X × (Ici 0 : Set ℝ))
    (hf : ∀ q : X × (Ici 0 : Set ℝ), (q.2 : ℝ) ∈ e.source →
      (f q).1 = q.1 ∧ ((f q).2 : ℝ) = e q.2) :
    ∃ E ∈ (a.prod (Ici 0) hG).charts, ∃ E' ∈ (a.prod (Ici 0) hG).charts, p ∈ E.source ∧
      MapsTo f E.source E'.source ∧
        ∀ q ∈ E.source, (E q).1 = σ * (E' (f q)).1 ∧ (E q).2 = (E' (f q)).2 := by
  obtain ⟨c, hc, hx⟩ := a.exists_mem_source p.1
  have hE' := prodChart_mem_prod (K := Ici 0) (G' := G') a hG hc
  have hlast : ∀ q : X × (Ici 0 : Set ℝ),
      ((prodChart (Ici 0) c q).2 : Fin (j + 1) → ℝ) (Fin.last j) = q.2 := fun q => by
    simp [prodChart, prodModel, snocEquiv_apply]
  have hmem : ∀ q ∈ (prodChart (Ici 0) c ≫ₕ τ).source,
      q.1 ∈ c.source ∧ (q.2 : ℝ) ∈ e.source := by
    rintro q ⟨⟨⟨h1, -⟩, -⟩, h2⟩
    rw [hτs] at h2
    exact ⟨h1, by simpa [hlast] using h2⟩
  refine ⟨prodChart (Ici 0) c ≫ₕ τ, (a.prod (Ici 0) hG).trans_mem hE' hτ, _, hE',
    ⟨⟨⟨hx, trivial⟩, trivial⟩, ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hτs]
    simpa [hlast] using hp
  · obtain ⟨h1, h2⟩ := hmem q hq
    exact ⟨⟨(hf q h2).1.symm ▸ h1, trivial⟩, trivial⟩
  · obtain ⟨h1, h2⟩ := hmem q hq
    obtain ⟨hv1, hv2⟩ := hτv (prodChart (Ici 0) c q) hq.2
    refine ⟨?_, Subtype.ext ?_⟩
    · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hv1]
      simp [prodChart, prodModel, (hf q h2).1]
    · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hv2]
      simp [prodChart, prodModel, mapLast, snocEquiv_apply, snocEquiv_symm_apply,
        (hf q h2).1, (hf q h2).2]

end MaximalAtlas

namespace OrientedStratified.Stratification

variable {n : ℕ} {X : Type u} [TopologicalSpace X] (S : Stratification fullSpace n X) {σ : ℤˣ}
  (e : OpenPartialHomeomorph ℝ ℝ) (hs : ContDiffOn ℝ ∞ e e.source)
  (hs' : ContDiffOn ℝ ∞ e.symm e.target) (hd : ∀ t ∈ e.source, 0 < sign σ * deriv e t)
  (hpos : ∀ t ∈ e.source, 0 < t ↔ 0 < e t) (hzero : ∀ t ∈ e.source, t = 0 ↔ e t = 0)
  (p : X × (Ici 0 : Set ℝ)) (hp : (p.2 : ℝ) ∈ e.source)
  (f : X × (Ici 0 : Set ℝ) → X × (Ici 0 : Set ℝ))
  (hf : ∀ q : X × (Ici 0 : Set ℝ), (q.2 : ℝ) ∈ e.source →
    (f q).1 = q.1 ∧ ((f q).2 : ℝ) = e q.2)

include hs hs' hd hpos hzero hp hf

/-- In every step of the product, `f` reads as the identity after changing signs by `σ`. -/
theorem exists_reparam_strata :
    (∃ E ∈ S.prodHalf.orientation.charts, ∃ E' ∈ S.prodHalf.orientation.charts, p ∈ E.source ∧
      MapsTo f E.source E'.source ∧
        ∀ q ∈ E.source, (E q).1 = σ * (E' (f q)).1 ∧ (E q).2 = (E' (f q)).2) ∧
      (∀ᶠ q in 𝓝 p, ∀ j, f q ∈ S.prodHalf.skeleton j ↔ q ∈ S.prodHalf.skeleton j) ∧
      ∀ j (hx : p ∈ S.prodHalf.stratum j), ∃ φ : S.prodHalf.stratum j → S.prodHalf.stratum j,
        (∀ᶠ q in 𝓝 ⟨p, hx⟩, (φ q : X × (Ici 0 : Set ℝ)) = f q) ∧
        ∃ E ∈ (S.prodHalf.strataAtlas j).charts, ∃ E' ∈ (S.prodHalf.strataAtlas j).charts,
          (⟨p, hx⟩ : S.prodHalf.stratum j) ∈ E.source ∧ MapsTo φ E.source E'.source ∧
            ∀ q ∈ E.source, (E q).1 = σ * (E' (φ q)).1 ∧ (E q).2 = (E' (φ q)).2 := by
  classical
  have hev : ∀ᶠ q in 𝓝 p, (q.2 : ℝ) ∈ e.source :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hp)
  refine ⟨?_, hev.mono fun q hq j => ?_, fun j hx => ?_⟩
  · obtain ⟨τ, hτ, hτs, hτv⟩ :=
      exists_mem_smoothGroupoid_mapLast (j := n) e hs hs' hd hpos hzero
    exact MaximalAtlas.exists_reparam_charts
      (G' := degreeGroupoid (lastIn n (Ici (0 : ℝ)))) S.orientation
      (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) e τ
      (smoothGroupoid_le_degreeGroupoid hτ) hτs hτv p hp f hf
  · cases j with
    | zero => exact Iff.rfl
    | succ j => show (f q).1 ∈ S.skeleton j ↔ q.1 ∈ S.skeleton j; rw [(hf q hq).1]
  · cases j with
    | zero => exact absurd hx.1 id
    | succ j =>
      let ψ := prodStratumHomeomorph S.skeleton (Ici 0) j
      let g : stratumOf S.skeleton j × (Ici 0 : Set ℝ) → stratumOf S.skeleton j × (Ici 0 : Set ℝ) :=
        fun q => (q.1, (f (q.1, q.2)).2)
      obtain ⟨τ, hτ, hτs, hτv⟩ :=
        exists_mem_smoothGroupoid_mapLast (j := j) e hs hs' hd hpos hzero
      obtain ⟨E, hE, E', hE', hpE, hm, hEq⟩ := MaximalAtlas.exists_reparam_charts
        (G' := smoothGroupoid (lastIn j (Ici (0 : ℝ)))) (S.strataAtlas j)
        (fun _ => liftPartial_mem_smoothGroupoid (Ici 0)) e τ hτ hτs hτv (ψ ⟨p, hx⟩) hp g
        fun q hq => ⟨rfl, (hf _ hq).2⟩
      let A := (S.strataAtlas j).prod (Ici 0) (G' := smoothGroupoid (lastIn j (Ici (0 : ℝ))))
        fun _ => liftPartial_mem_smoothGroupoid (Ici 0)
      have lift : ∀ F ∈ A.charts, ψ.toOpenPartialHomeomorph ≫ₕ F ∈
          (S.prodHalf.strataAtlas (j + 1)).charts := fun F hF => by
        show ψ.toOpenPartialHomeomorph ≫ₕ F ∈ (A.comap ψ ψ.isLocalHomeomorph).charts
        unfold MaximalAtlas.comap
        exact MaximalAtlas.subset_generate _ _ ⟨F, hF, fun q hq => hq.2, fun q _ => rfl⟩
      refine ⟨ψ.symm ∘ g ∘ ψ, ?_, _, lift E hE, _, lift E' hE', ⟨trivial, hpE⟩,
        fun q hq => ⟨trivial, by
          change ψ (ψ.symm (g (ψ q))) ∈ E'.source
          rw [ψ.apply_symm_apply]
          exact hm hq.2⟩, fun q hq => ?_⟩
      · filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with q hq
        exact Prod.ext (hf q.1 hq).1.symm rfl
      · change (E (ψ q)).1 = σ * (E' (ψ (ψ.symm (g (ψ q))))).1 ∧
          (E (ψ q)).2 = (E' (ψ (ψ.symm (g (ψ q))))).2
        rw [ψ.apply_symm_apply]
        exact hEq _ hq.2

omit hd in
/-- An increasing change of the coordinate of the half line preserves all orientations. -/
theorem isOrientedIsoAt_reparam (hd : ∀ t ∈ e.source, 0 < deriv e t) :
    S.prodHalf.IsOrientedIsoAt S.prodHalf f p := by
  obtain ⟨⟨E, hE, E', hE', hpE, hm, hEq⟩, hsk, hstr⟩ := S.exists_reparam_strata e hs hs'
    (σ := 1) (fun t ht => by simpa [sign_one] using hd t ht) hpos hzero p hp f hf
  refine ⟨⟨E, hE, E', hE', hpE, hm, fun q hq => ?_⟩, hsk, fun j hx => ?_⟩
  · exact (Prod.ext (by simpa using (hEq q hq).1) (hEq q hq).2).symm
  · obtain ⟨φ, hφ, F, hF, F', hF', hpF, hmF, hFq⟩ := hstr j hx
    exact ⟨φ, hφ, F, hF, F', hF', hpF, hmF,
      fun q hq => (Prod.ext (by simpa using (hFq q hq).1) (hFq q hq).2).symm⟩

omit hd in
/-- A decreasing change of the coordinate of the half line reverses all orientations. -/
theorem isOrientedIsoAt_reparam_rev (hd : ∀ t ∈ e.source, deriv e t < 0) :
    S.prodHalf.IsOrientedIsoAt S.prodHalf.rev f p := by
  obtain ⟨⟨E, hE, E', hE', hpE, hm, hEq⟩, hsk, hstr⟩ := S.exists_reparam_strata e hs hs'
    (σ := -1) (fun t ht => by
      have := hd t ht
      simp [sign]
      linarith) hpos hzero p hp f hf
  refine ⟨⟨E, hE, _, MaximalAtlas.trans_mem_push _ _ rfl rev_mem_degreeGroupoid hE', hpE,
    fun q hq => ⟨hm hq, trivial⟩, fun q hq => ?_⟩, hsk, fun j hx => ?_⟩
  · exact Prod.ext (hEq q hq).1.symm (hEq q hq).2.symm
  · obtain ⟨φ, hφ, F, hF, F', hF', hpF, hmF, hFq⟩ := hstr j hx
    exact ⟨φ, hφ, F, hF, _, MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid hF', hpF,
      fun q hq => ⟨hmF hq, trivial⟩, fun q hq => Prod.ext (hFq q hq).1.symm (hFq q hq).2.symm⟩

end OrientedStratified.Stratification
