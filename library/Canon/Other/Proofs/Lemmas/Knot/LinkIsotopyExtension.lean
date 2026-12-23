import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension

/-!
# Isotopy extension for links

A smooth family of links is realised by an ambient isotopy: each member is carried onto every
sufficiently close one by the isotopy of a small vector field, so all members are isotopic as
oriented links.
-/

noncomputable section

open scoped ContDiff Manifold NNReal Topology
open Set Filter Function

namespace Canon

namespace Link

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A component of a link, as a knot. -/
def componentKnot (L : Link) (i : Fin L.numComponents) : Knot :=
  Knot.ofCurve (L.curve i) (L.smooth i) (L.periodic i) (L.deriv_ne_zero i) fun s t h => by
    obtain ⟨-, k, hk⟩ := L.eq_imp i i s t h
    refine (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩)
    simp [hk]

lemma componentKnot_curve (L : Link) (i : Fin L.numComponents) :
    (L.componentKnot i).curve = L.curve i := rfl

lemma isCompact_range_curve (L : Link) (i : Fin L.numComponents) :
    IsCompact (range (L.curve i)) :=
  (L.periodic i).compact_of_continuous one_ne_zero (L.smooth i).continuous

/-- A smooth time-dependent vector field with prescribed values at the parameters of a link at
each time at which these are periodic, zero at `u₀` and on a closed set `F` near which they
vanish. -/
theorem exists_prescribed_field (L : Link) {f : Fin L.numComponents → ℝ → ℝ → Space}
    (hf : ∀ i, ContDiff ℝ ∞ (uncurry (f i))) {u₀ : ℝ} (h₀ : ∀ i t, f i u₀ t = 0)
    {F U : Set Space} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U)
    (hz : ∀ i u t, L.curve i t ∈ U → f i u t = 0) :
    ∃ X : ℝ × Space → Space, ContDiff ℝ ∞ X ∧ (∀ x, X (u₀, x) = 0) ∧
      (∀ u, ∀ x ∈ F, X (u, x) = 0) ∧
      ∀ i u t, Periodic (f i u) 1 → X (u, L.curve i t) = f i u t := by
  classical
  let T : ℝ × Space → Set Space := fun p => {v | ((p.1 = u₀ ∨ p.2 ∈ F) → v = 0) ∧
    ∀ i t, Periodic (f i p.1) 1 → L.curve i t = p.2 → v = f i p.1 t}
  have hT : ∀ p, Convex ℝ (T p) := fun p v hv w hw a b _ _ hab =>
    ⟨fun h => by rw [hv.1 h, hw.1 h]; simp,
      fun i t hp ht => by rw [hv.2 i t hp ht, hw.2 i t hp ht, ← add_smul, hab, one_smul]⟩
  have hloc : ∀ p, ∃ U ∈ 𝓝 p, ∃ g : ℝ × Space → Space,
      ContMDiffOn 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Space) ∞ g U ∧ ∀ q ∈ U, g q ∈ T q := by
    intro p
    by_cases hpF : p.2 ∈ F
    · exact ⟨Prod.snd ⁻¹' U, continuous_snd.continuousAt (hU.mem_nhds (hFU hpF)), fun _ => 0,
        contMDiffOn_const, fun q hq => ⟨fun _ => rfl, fun i t _ ht => by
          rw [hz i q.1 t (ht ▸ hq)]⟩⟩
    have hFn : Fᶜ ∈ 𝓝 p.2 := hF.isOpen_compl.mem_nhds hpF
    by_cases hp : p.2 ∈ L.image
    · obtain ⟨i, t₀, ht₀⟩ := mem_iUnion.mp hp
      obtain ⟨U, hU, τ, hτ, hτU⟩ := (L.componentKnot i).exists_local_parameter t₀
      rw [componentKnot_curve] at hU hτU
      rw [ht₀] at hU
      set W : Set Space := U ∩ (⋃ j : {j // j ≠ i}, range (L.curve j))ᶜ
      have hW : W ∈ 𝓝 p.2 := by
        refine inter_mem hU ((isCompact_iUnion fun j : {j // j ≠ i} =>
          L.isCompact_range_curve j).isClosed.isOpen_compl.mem_nhds ?_)
        simp only [mem_compl_iff, mem_iUnion, not_exists, mem_range]
        rintro ⟨j, hj⟩ t ht
        exact hj (L.eq_imp j i t t₀ (ht.trans ht₀.symm)).1
      refine ⟨Prod.snd ⁻¹' (W ∩ Fᶜ), continuous_snd.continuousAt (inter_mem hW hFn),
        fun q => f i q.1 (τ q.2), ?_, fun q hq' => ⟨fun h => ?_,
        fun j t hper ht => ?_⟩⟩
      · rw [contMDiffOn_iff_contDiffOn]
        have hτ' : ContDiffOn ℝ ∞ (fun q : ℝ × Space => τ q.2) (Prod.snd ⁻¹' (W ∩ Fᶜ)) :=
          hτ.comp contDiff_snd.contDiffOn fun q hq => hq.1.1
        exact (hf i).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hτ')
      · show f i q.1 (τ q.2) = 0
        rw [h.resolve_right hq'.2, h₀]
      · have hq : q.2 ∈ W := hq'.1
        obtain rfl : j = i := by
          by_contra hj
          exact hq.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, t, ht⟩)
        have hc := hτU t (ht ▸ hq.1)
        rw [ht] at hc
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp hc)
        simp at hk
        show f j q.1 (τ q.2) = _
        rw [show τ q.2 = t - k by linarith]
        simpa using (hper.int_mul k).sub_eq t
    · exact ⟨Prod.snd ⁻¹' L.imageᶜ,
        continuous_snd.continuousAt (L.isCompact_image.isClosed.isOpen_compl.mem_nhds hp),
        fun _ => 0, contMDiffOn_const,
        fun q hq => ⟨fun _ => rfl, fun i t _ ht => absurd (show q.2 ∈ L.image from mem_iUnion.mpr ⟨i, t, ht⟩) hq⟩⟩
  obtain ⟨X₀, hX₀⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × Space) hT hloc
  exact ⟨X₀, contMDiff_iff_contDiff.mp X₀.contMDiff, fun x => (hX₀ (u₀, x)).1 (.inl rfl),
    fun u x hx => (hX₀ (u, x)).1 (.inr hx), fun i u t hp => (hX₀ (u, L.curve i t)).2 i t hp rfl⟩

/-- A smooth time-dependent vector field, zero at `u₀` and on a closed set `F`, whose translation
at each time close to `u₀` is the end of an ambient isotopy and carries the member `u₀` of a
smooth family of links onto the member at that time, parameter by parameter; the points of the
member in an open set around `F` do not move. -/
theorem exists_vectorField_fixing (L : Link) {H : Fin L.numComponents → ℝ → ℝ → Space}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) {u₀ : ℝ} (h₀ : ∀ i, L.curve i = H i u₀)
    {F U : Set Space} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U)
    (hstat : ∀ i u t, L.curve i t ∈ U → H i u t = H i u₀ t) :
    ∃ X : ℝ × Space → Space, ContDiff ℝ ∞ X ∧ (∀ x, X (u₀, x) = 0) ∧
      (∀ u, ∀ x ∈ F, X (u, x) = 0) ∧
      ∀ᶠ u in 𝓝 u₀, (∀ i, Periodic (H i u) 1) →
        ∃ ψ : AmbientIsotopy, (∀ x, ψ.toFun 1 x = x + X (u, x)) ∧
          ∀ i t, ψ.toFun 1 (H i u₀ t) = H i u t := by
  obtain ⟨X₀, hXs, hX₀u, hX₀F, hX₀⟩ := L.exists_prescribed_field (f := fun i u t => H i u t - H i u₀ t)
    (fun i => (hH i).sub ((hH i).comp (contDiff_const.prodMk contDiff_snd)))
    (u₀ := u₀) (fun i t => sub_self _) hF hU hFU fun i u t h => sub_eq_zero.2 (hstat i u t h)
  obtain ⟨R, hR⟩ := L.isCompact_image.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : Space) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  set X : ℝ × Space → Space := fun p => χ p.2 • X₀ p with hX
  have hXd : ContDiff ℝ ∞ X := (χ.contDiff.comp contDiff_snd).smul hXs
  have hout : ∀ p : ℝ × Space, max R 1 + 1 < ‖p.2‖ → X p = 0 := fun p hp => by
    rw [hX]
    simp [χ.zero_of_le_dist (x := p.2) (by simpa [dist_eq_norm] using hp.le)]
  have hfd : ∀ u x, fderiv ℝ (fun y => X (u, y)) x =
      (fderiv ℝ X (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ Space) := fun u x =>
    ((hXd.differentiable (by simp) (u, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right u x)).fderiv
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ x ∈ Metric.closedBall (0 : Space) (max R 1 + 1),
      ‖fderiv ℝ (fun y => X (u, y)) x‖₊ < 1 / 2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun p : ℝ × Space => ‖fderiv ℝ (fun y => X (p.1, y)) p.2‖₊ := by
      simp_rw [hfd]
      exact (((hXd.continuous_fderiv (by simp))).clm_comp continuous_const).nnnorm
    have h0 : fderiv ℝ (fun y => X (u₀, y)) x = 0 := by
      rw [show (fun y => X (u₀, y)) = fun _ => (0 : Space) from
        funext fun y => by simp [hX, hX₀u y]]
      simp
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [h0]))
  refine ⟨X, hXd, fun x => by simp [hX, hX₀u x], fun u x hx => by simp [hX, hX₀F u x hx], ?_⟩
  filter_upwards [hev] with u hu hper
  have hsmall : ∀ x, ‖fderiv ℝ (fun y => X (u, y)) x‖₊ ≤ 1 / 2 := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : Space) (max R 1 + 1)
    · exact (hu x hx).le
    · have he : (fun y => X (u, y)) =ᶠ[𝓝 x] fun _ => (0 : Space) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        exact hout (u, y) (by simpa using hy)
      simp [he.fderiv_eq]
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_small
    (hXd.comp (contDiff_const.prodMk contDiff_id)) hsmall
  refine ⟨ψ, fun x => hψ x, fun i t => ?_⟩
  have hd : X₀ (u, L.curve i t) = H i u t - H i u₀ t := hX₀ i u t fun t => by
    simp [hper i t, (show Periodic (H i u₀) 1 from h₀ i ▸ L.periodic i) t]
  have hχ : χ (L.curve i t) = 1 := χ.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR (mem_iUnion.mpr ⟨i, t, rfl⟩)))
  rw [hψ, ← h₀ i, hX]
  show L.curve i t + χ (L.curve i t) • X₀ (u, L.curve i t) = H i u t
  rw [hχ, one_smul, hd, h₀ i, add_sub_cancel]

/-- A smooth time-dependent vector field, zero at `u₀`, whose translation at each time close to
`u₀` is the end of an ambient isotopy and carries the member `u₀` of a smooth family of links
onto the member at that time, parameter by parameter. -/
theorem exists_vectorField (L : Link) {H : Fin L.numComponents → ℝ → ℝ → Space}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) {u₀ : ℝ} (h₀ : ∀ i, L.curve i = H i u₀) :
    ∃ X : ℝ × Space → Space, ContDiff ℝ ∞ X ∧ (∀ x, X (u₀, x) = 0) ∧
      ∀ᶠ u in 𝓝 u₀, (∀ i, Periodic (H i u) 1) →
        ∃ ψ : AmbientIsotopy, (∀ x, ψ.toFun 1 x = x + X (u, x)) ∧
          ∀ i t, ψ.toFun 1 (H i u₀ t) = H i u t := by
  obtain ⟨X, hX, h0, -, hev⟩ := L.exists_vectorField_fixing hH h₀ isClosed_empty isOpen_empty
    subset_rfl fun _ _ _ h => h.elim
  exact ⟨X, hX, h0, hev⟩

/-- Links given by the same curves, with any numbering, are isotopic. -/
lemma isIsotopic_of_curve_eq {n : ℕ} {L L' : Link} (e : Fin n ≃ Fin L.numComponents)
    (e' : Fin n ≃ Fin L'.numComponents) (h : ∀ i, L.curve (e i) = L'.curve (e' i)) :
    L.IsIsotopic L' :=
  ⟨e.symm.trans e', .refl, fun _ => .id, fun i t => by
    simpa [AmbientIsotopy.refl, CircleReparam.id] using congrFun (h (e.symm i)) t⟩

/-- An ambient isotopy carries one end of a smooth family of links over an interval onto the
other, parameter by parameter, and ends at the identity on a closed set `F` if the points of the
family in an open set around `F` do not move. -/
theorem exists_ambientIsotopy_of_family_fixing {n : ℕ} {H : Fin n → ℝ → ℝ → Space}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) {a b : ℝ}
    (hfam : ∀ u ∈ uIcc a b, ∃ (L : Link) (e : Fin n ≃ Fin L.numComponents),
      ∀ i, L.curve (e i) = H i u)
    {F U : Set Space} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U)
    (hstat : ∀ i, ∀ u ∈ uIcc a b, ∀ t, H i u t ∈ U → ∀ v, H i v t = H i u t) :
    ∃ ψ : AmbientIsotopy, (∀ i t, ψ.toFun 1 (H i a t) = H i b t) ∧
      ∀ x ∈ F, ψ.toFun 1 x = x := by
  choose K e hK using hfam
  let P : uIcc a b → Prop := fun u => ∃ ψ : AmbientIsotopy,
    (∀ i t, ψ.toFun 1 (H i a t) = H i u t) ∧ ∀ x ∈ F, ψ.toFun 1 x = x
  have hP : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun u => ?_
    let e₀ := e u u.2
    obtain ⟨X, -, -, hXF, hev⟩ := exists_vectorField_fixing (K u u.2)
      (H := fun j => H (e₀.symm j)) (u₀ := (u : ℝ)) (fun j => hH _)
      (fun j => by simpa [e₀] using hK u u.2 (e₀.symm j)) hF hU hFU fun j v t ht => by
        have e1 := congrFun (hK u u.2 (e₀.symm j)) t
        simp only [e₀, Equiv.apply_symm_apply] at e1
        exact hstat _ u u.2 t (e1 ▸ ht) v
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with v hv
    obtain ⟨ψ, hψX, hψ⟩ := hv fun j => hK v v.2 (e₀.symm j) ▸ (K v v.2).periodic _
    have hψ' : ∀ i t, ψ.toFun 1 (H i u t) = H i v t := fun i t => by simpa using hψ (e₀ i) t
    have hψF : ∀ x ∈ F, ψ.toFun 1 x = x := fun x hx => by rw [hψX, hXF _ x hx, add_zero]
    refine propext ⟨fun ⟨φ, hφ, hφF⟩ => ⟨φ.trans ψ.symm, fun i t => ?_, fun x hx => ?_⟩,
      fun ⟨φ, hφ, hφF⟩ => ⟨φ.trans ψ, fun i t => ?_, fun x hx => ?_⟩⟩
    · show ψ.invFun 1 (φ.toFun 1 _) = _
      rw [hφ, ← hψ', ψ.left_inv]
    · show ψ.invFun 1 (φ.toFun 1 x) = x
      conv_lhs => rw [hφF x hx, ← hψF x hx]
      exact ψ.left_inv 1 x
    · show ψ.toFun 1 (φ.toFun 1 _) = _
      rw [hφ, hψ']
    · show ψ.toFun 1 (φ.toFun 1 x) = x
      rw [hφF x hx, hψF x hx]
  have hpre : PreconnectedSpace (uIcc a b) :=
    Subtype.preconnectedSpace isPreconnected_uIcc
  exact (hP.apply_eq_of_preconnectedSpace ⟨a, left_mem_uIcc⟩ ⟨b, right_mem_uIcc⟩).mp
    ⟨.refl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- An ambient isotopy carries one end of a smooth family of links over an interval onto the
other, parameter by parameter. -/
theorem exists_ambientIsotopy_of_family {n : ℕ} {H : Fin n → ℝ → ℝ → Space}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) {a b : ℝ}
    (hfam : ∀ u ∈ uIcc a b, ∃ (L : Link) (e : Fin n ≃ Fin L.numComponents),
      ∀ i, L.curve (e i) = H i u) :
    ∃ ψ : AmbientIsotopy, ∀ i t, ψ.toFun 1 (H i a t) = H i b t :=
  let ⟨ψ, hψ, _⟩ := exists_ambientIsotopy_of_family_fixing hH hfam isClosed_empty isOpen_empty
    subset_rfl fun _ _ _ _ h => h.elim
  ⟨ψ, hψ⟩

/-- The members of a smooth family of links over an interval are isotopic. -/
theorem isIsotopic_of_family {n : ℕ} {H : Fin n → ℝ → ℝ → Space}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) {a b : ℝ}
    (hfam : ∀ u ∈ uIcc a b, ∃ (L : Link) (e : Fin n ≃ Fin L.numComponents),
      ∀ i, L.curve (e i) = H i u)
    {La Lb : Link} (ea : Fin n ≃ Fin La.numComponents) (ha : ∀ i, La.curve (ea i) = H i a)
    (eb : Fin n ≃ Fin Lb.numComponents) (hb : ∀ i, Lb.curve (eb i) = H i b) :
    La.IsIsotopic Lb := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_family hH hfam
  refine ⟨ea.symm.trans eb, ψ, fun _ => .id, fun j t => ?_⟩
  rw [← ea.apply_symm_apply j, ha, hψ]
  simp [hb, CircleReparam.id]

end Link

end Canon
