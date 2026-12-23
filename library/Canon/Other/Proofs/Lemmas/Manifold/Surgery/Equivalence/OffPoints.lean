import Canon.Other.Proofs.Lemmas.Manifold.Orientation.OffFinite
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Existence

/-!
# Surgery and homeomorphisms off finitely many points

A homeomorphism which is a diffeomorphism away from finitely many points carries surgeries along
tubes missing these points to surgeries, with results related in the same way. So goodness passes
along such homeomorphisms in both directions.

## Main results

* `Canon.IsHomeomorphicOffPoints.refl`, `symm`, `trans`
* `Canon.IsHomeomorphicOffPoints.exists_isSurgeryEquivalent`
* `Canon.IsSurgeryGood.of_isHomeomorphicOffPoints`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {M N : ClosedOrientedManifold 3}

/-- A bijection which is a local diffeomorphism at a point has an inverse which is one, preserving
orientation if it does. -/
theorem isLocalDiffeomorphAt_symm_and_preserves (h : M.carrier ≃ₜ N.carrier) {x : M.carrier}
    (hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x)
    (ho : PreservesOrientationAt M.orientation N.orientation h x) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h.symm (h x) ∧
      PreservesOrientationAt N.orientation M.orientation h.symm (h x) := by
  have hid : (h.symm : N.carrier → M.carrier) ∘ h = id := funext h.symm_apply_apply
  have hs : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h.symm (h x) :=
    hl.of_comp_right (hid ▸ (Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph x)
  exact ⟨hs, ho.of_comp_right (hid ▸ preservesOrientationAt_id x)
    (hs.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))⟩

/-- Being homeomorphic off finitely many points is symmetric. -/
theorem IsHomeomorphicOffPoints.symm (h : IsHomeomorphicOffPoints M N) :
    IsHomeomorphicOffPoints N M := by
  obtain ⟨f, P, hP, hf, hd⟩ := h
  refine ⟨f.symm, f '' P, hP.image f, hf.homeomorph_symm, fun y hy => ?_⟩
  have hx : f.symm y ∉ P := fun hm => hy ⟨_, hm, f.apply_symm_apply y⟩
  have hs := isLocalDiffeomorphAt_symm_and_preserves f (hd _ hx).1 (hd _ hx).2
  rw [f.apply_symm_apply] at hs
  exact hs

/-- Being homeomorphic off finitely many points is reflexive. -/
theorem IsHomeomorphicOffPoints.refl (M : ClosedOrientedManifold 3) :
    IsHomeomorphicOffPoints M M :=
  ⟨Homeomorph.refl _, ∅, finite_empty,
    isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
      (isOrientationPreserving_id _),
    fun x _ => ⟨(Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph x,
      preservesOrientationAt_id x⟩⟩

/-- Being homeomorphic off finitely many points is transitive. -/
theorem IsHomeomorphicOffPoints.trans {P : ClosedOrientedManifold 3}
    (h : IsHomeomorphicOffPoints M N) (h' : IsHomeomorphicOffPoints N P) :
    IsHomeomorphicOffPoints M P := by
  obtain ⟨f, A, hA, hf, hfd⟩ := h
  obtain ⟨g, B, hB, hg, hgd⟩ := h'
  refine ⟨f.trans g, A ∪ f ⁻¹' B, hA.union (hB.preimage f.injective.injOn),
    hg.homeomorph_trans hf, fun x hx => ?_⟩
  obtain ⟨hxA, hxB⟩ := not_or.1 hx
  obtain ⟨hlf, hof⟩ := hfd x hxA
  obtain ⟨hlg, hog⟩ := hgd (f x) hxB
  exact ⟨hlf.comp _ _ hlg,
    (show PreservesOrientationAt N.orientation P.orientation g (f x) from hog).comp hof
      (hlg.mdifferentiableAt (by simp)) (hlf.mdifferentiableAt (by simp))⟩

/-- A surgery on the target of a homeomorphism off finitely many points is, up to such a
homeomorphism, a surgery on its source. -/
theorem IsHomeomorphicOffPoints.exists_isSurgeryEquivalent (h : IsHomeomorphicOffPoints M N)
    {N' : ClosedOrientedManifold 3} (hN : IsSurgeryEquivalent N N') :
    ∃ M', IsSurgeryEquivalent M M' ∧ IsHomeomorphicOffPoints M' N' := by
  classical
  obtain ⟨φ, P, hP, hφ, hd⟩ := h
  rcases isEmpty_or_nonempty N.carrier with hNe | hNe
  · obtain ⟨_, _, _, _, g₀⟩ := hN
    have := g₀.isEmpty
    have : IsEmpty M.carrier := ⟨fun x => isEmptyElim (φ x)⟩
    let e : M.carrier ≃ₜ N'.carrier := ⟨Equiv.equivOfIsEmpty _ _,
      continuous_of_const fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩
    exact ⟨M, .refl M, e, ∅, finite_empty, ⟨e.continuous, fun x => isEmptyElim x⟩,
      fun x => isEmptyElim x⟩
  set X := φ '' P
  -- tubes for the surgery on the target that miss the exceptional points
  obtain ⟨n, τ, σ, ψ, g, hin⟩ := hN.exists_tubes_avoiding (X := X) (hP.image φ)
  -- pulled back to the source
  have hsm : ∀ y ∈ Xᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ.symm y ∧
      PreservesOrientationAt N.orientation M.orientation φ.symm y := fun y hy => by
    have hx : φ.symm y ∉ P := fun hm => hy ⟨_, hm, φ.apply_symm_apply y⟩
    have hs := isLocalDiffeomorphAt_symm_and_preserves φ (hd _ hx).1 (hd _ hx).2
    rw [φ.apply_symm_apply] at hs
    exact hs
  have hsysM : IsTubeSystem fun j => φ.symm ∘ τ j :=
    g.source_tubes.comp (U := Xᶜ) hin (fun y hy => (hsm y hy).1) φ.symm.injective.injOn
  obtain ⟨M', σ', ψ', g'⟩ := hsysM.exists_isSurgeryExchange M.orientation
  refine ⟨M', ⟨n, _, σ', ψ', g'⟩, ?_⟩
  have : Nonempty M.carrier := ⟨φ.symm hNe.some⟩
  have hcM : ∀ x, x ∈ tubeCores (fun j => φ.symm ∘ τ j) ↔ φ x ∈ tubeCores τ := fun x => by
    simp only [tubeCores, mem_iUnion, mem_range, comp_apply]
    exact exists_congr fun j => exists_congr fun t => φ.symm_apply_eq
  set inv := invFunOn ψ' (tubeCores fun j => φ.symm ∘ τ j)ᶜ
  let H : M'.carrier → N'.carrier := fun y =>
    if hy : ∃ q : Fin n × (ℝ × ℂ), σ' q.1 q.2 = y then σ hy.choose.1 hy.choose.2
    else ψ (φ (inv y))
  have hHσ : ∀ i p, H (σ' i p) = σ i p := fun i p => by
    have hy : ∃ q : Fin n × (ℝ × ℂ), σ' q.1 q.2 = σ' i p := ⟨(i, p), rfl⟩
    change dite _ _ _ = _
    rw [dif_pos hy]
    exact g.target_tubes.congr_apply (g'.target_tubes.eq_imp _ _ _ _ hy.choose_spec)
  have hHψ : ∀ x, x ∉ tubeCores (fun j => φ.symm ∘ τ j) → H (ψ' x) = ψ (φ x) := fun x hx => by
    by_cases hy : ∃ q : Fin n × (ℝ × ℂ), σ' q.1 q.2 = ψ' x
    · obtain ⟨⟨i, p⟩, hp⟩ := hy
      have hp0 : p.2 ≠ 0 := fun h0 => g'.notMem_tubeCores hx
        (hp ▸ g'.target_tubes.mem_tubeCores_iff.2 h0)
      obtain ⟨r, u, hr, ep⟩ := exists_eq_mul_unitPoint hp0
      rw [← hp, hHσ]
      have hp' : p = (p.1, (r : ℂ) * unitPoint u) := Prod.ext rfl ep
      rw [hp', g'.exchange i p.1 u r hr] at hp
      have hne : φ.symm (τ i (u, r * unitPoint p.1)) ∉ tubeCores fun j => φ.symm ∘ τ j :=
        fun hm => mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
          (hsysM.mem_tubeCores_iff.1 hm)
      rw [← g'.injOn hne hx hp, φ.apply_symm_apply, hp', g.exchange i p.1 u r hr]
    · change dite _ _ _ = _
      rw [dif_neg hy]
      exact congrArg (fun z => ψ (φ z)) (g'.injOn.leftInvOn_invFunOn hx)
  have hsplit : ∀ y, (∃ i p, σ' i p = y) ∨
      ∃ x, x ∉ tubeCores (fun j => φ.symm ∘ τ j) ∧ ψ' x = y := fun y => by
    by_cases hy : y ∈ tubeCores σ'
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 hy
      exact .inl ⟨i, _, e⟩
    · exact .inr (g'.image_compl.ge hy)
  have hin' : ∀ x, x ∉ tubeCores (fun j => φ.symm ∘ τ j) → φ x ∉ tubeCores τ :=
    fun x hx => mt (hcM x).2 hx
  have hinj : Injective H := by
    intro y z e
    rcases hsplit y with ⟨i, p, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases hsplit z with ⟨j, q, rfl⟩ | ⟨x', hx', rfl⟩
    · rw [hHσ, hHσ] at e
      exact g'.target_tubes.congr_apply (g.target_tubes.eq_imp _ _ _ _ e)
    · rw [hHσ, hHψ x' hx'] at e
      have hp : p.2 ≠ 0 := fun h0 =>
        g.notMem_tubeCores (hin' x' hx') (e ▸ g.target_tubes.mem_tubeCores_iff.2 h0)
      obtain ⟨q, hq, eq'⟩ := g'.exists_eq i hp
      have hq' := mt (hsysM.mem_tubeCores_iff (i := i)).1 hq
      have e' : H (σ' i p) = ψ (φ x') := (hHσ i p).trans e
      rw [eq', hHψ _ hq'] at e'
      rw [eq', φ.injective (g.injOn (hin' _ hq') (hin' x' hx') e')]
    · rw [hHσ, hHψ x hx] at e
      have hq : q.2 ≠ 0 := fun h0 =>
        g.notMem_tubeCores (hin' x hx) (e.symm ▸ g.target_tubes.mem_tubeCores_iff.2 h0)
      obtain ⟨p, hp, ep'⟩ := g'.exists_eq j hq
      have hp' := mt (hsysM.mem_tubeCores_iff (i := j)).1 hp
      have e' : H (σ' j q) = ψ (φ x) := (hHσ j q).trans e.symm
      rw [ep', hHψ _ hp'] at e'
      rw [ep', φ.injective (g.injOn (hin' _ hp') (hin' x hx) e')]
    · rw [hHψ x hx, hHψ x' hx'] at e
      rw [φ.injective (g.injOn (hin' x hx) (hin' x' hx') e)]
  have hsurj : Surjective H := by
    intro w
    by_cases hw : w ∈ tubeCores σ
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 hw
      exact ⟨σ' i (t, 0), (hHσ _ _).trans e⟩
    · obtain ⟨y, hy, rfl⟩ := g.image_compl.ge hw
      have hx : φ.symm y ∉ tubeCores (fun j => φ.symm ∘ τ j) := fun hm =>
        hy (by simpa using (hcM _).1 hm)
      exact ⟨ψ' (φ.symm y), by rw [hHψ _ hx, φ.apply_symm_apply]⟩
  have hHnear : ∀ x, x ∉ tubeCores (fun j => φ.symm ∘ τ j) → H ∘ ψ' =ᶠ[𝓝 x] ψ ∘ φ :=
    fun x hx => by
      filter_upwards [hsysM.isOpen_compl_tubeCores.mem_nhds hx] with z hz using hHψ z hz
  have hcont : Continuous H := continuous_iff_continuousAt.2 fun y => by
    rcases hsplit y with ⟨i, p, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [ContinuousAt, ← (g'.target_tubes.isLocalDiffeomorph i).isLocalHomeomorph.map_nhds_eq p,
        tendsto_map'_iff]
      exact ((g.target_tubes.isLocalDiffeomorph i).contMDiff.continuous.tendsto p).congr'
        (.of_forall fun q => (hHσ i q).symm) |>.trans (by rw [hHσ])
    · obtain ⟨Φ, hxΦ, hΦ⟩ := g'.isLocalDiffeomorphAt x hx
      have hm : Filter.map ψ' (𝓝 x) = 𝓝 (ψ' x) := by
        rw [Filter.map_congr (eventually_of_mem (Φ.open_source.mem_nhds hxΦ) fun z hz => hΦ hz),
          hΦ hxΦ]
        exact Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ
      rw [ContinuousAt, ← hm, tendsto_map'_iff, hHψ x hx]
      exact ((g.isLocalDiffeomorphAt _ (hin' x hx)).contMDiffAt.continuousAt.comp
        φ.continuous.continuousAt).tendsto.congr' (hHnear x hx).symm
  let e : M'.carrier ≃ₜ N'.carrier :=
    hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H ⟨hinj, hsurj⟩)
  suffices hgood : ∀ y ∉ ψ' '' P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H y ∧
      PreservesOrientationAt M'.orientation N'.orientation H y from
    ⟨e, ψ' '' P, hP.image ψ', isTopologicallyOrientationPreserving_of_finite e (hP.image ψ')
      (fun y hy => (hgood y hy).1) fun y hy => (hgood y hy).2, hgood⟩
  -- away from the images of the exceptional points it is an orientation-preserving diffeomorphism
  intro y hy
  by_cases hc : y ∈ tubeCores σ'
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hc
    have hld : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H (σ' i p) := fun p => by
      refine (g'.target_tubes.isLocalDiffeomorph i p).of_comp_right ?_
      rw [show H ∘ σ' i = σ i from funext (hHσ i)]
      exact g.target_tubes.isLocalDiffeomorph i p
    refine ⟨hld _, ?_⟩
    -- along a tube, starting from a point off the core
    set q₀ : ℝ × ℂ := (t, 1)
    obtain ⟨x, hx, hxe⟩ := g'.exists_eq i (p := q₀) one_ne_zero
    simp only [comp_apply] at hxe
    have hx' : φ.symm (τ i x) ∉ tubeCores fun j => φ.symm ∘ τ j :=
      mt hsysM.mem_tubeCores_iff.1 hx
    have hPx : φ.symm (τ i x) ∉ P := fun hm =>
      hin i x ⟨_, hm, φ.apply_symm_apply _⟩
    have h0 : PreservesOrientationAt M'.orientation N'.orientation H (σ' i q₀) := by
      rw [hxe]
      refine PreservesOrientationAt.of_comp_right (g'.preservesOrientationAt hx') ?_
        (by rw [show (ψ' (φ.symm (τ i x))) = σ' i q₀ from hxe.symm]
            exact (hld q₀).mdifferentiableAt (by simp))
        ((g'.isLocalDiffeomorphAt _ hx').mdifferentiableAt (by simp))
      refine PreservesOrientationAt.congr ?_ (hHnear _ hx')
      exact (g.preservesOrientationAt (hin' _ hx')).comp (hd _ hPx).2
        ((g.isLocalDiffeomorphAt _ (hin' _ hx')).mdifferentiableAt (by simp))
        ((hd _ hPx).1.mdifferentiableAt (by simp))
    exact PreservesOrientationAt.of_isPreconnected
      (isPreconnected_range (g'.target_tubes.isLocalDiffeomorph i).contMDiff.continuous)
      (fun z ⟨p, hp⟩ => hp ▸ (hld p).contMDiffAt.of_le (by simp))
      (fun z ⟨p, hp⟩ => hp ▸ bijective_differential (hld p) (by simp)) (mem_range_self q₀) h0
      (mem_range_self _)
  · obtain ⟨x, hx, rfl⟩ := g'.image_compl.ge hc
    have hPx : x ∉ P := fun hm => hy ⟨x, hm, rfl⟩
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H (ψ' x) :=
      (g'.isLocalDiffeomorphAt x hx).of_comp_right
        (((hd x hPx).1.comp _ _ (g.isLocalDiffeomorphAt _ (hin' x hx))).congr_of_eventuallyEq
          (hHnear x hx))
    refine ⟨hl, ?_⟩
    refine PreservesOrientationAt.of_comp_right (g'.preservesOrientationAt hx) ?_
      (hl.mdifferentiableAt (by simp))
      ((g'.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))
    exact ((g.preservesOrientationAt (hin' x hx)).comp (hd x hPx).2
      ((g.isLocalDiffeomorphAt _ (hin' x hx)).mdifferentiableAt (by simp))
      ((hd x hPx).1.mdifferentiableAt (by simp))).congr (hHnear x hx)

/-- Goodness passes along homeomorphisms off finitely many points. -/
theorem IsSurgeryGood.of_isHomeomorphicOffPoints (hM : IsSurgeryGood M)
    (h : IsHomeomorphicOffPoints M N) : IsSurgeryGood N := fun _ hN => by
  obtain ⟨M', hMM', hoh⟩ := h.exists_isSurgeryEquivalent hN
  obtain ⟨X, hX, hXoff⟩ := hM M' hMM'
  exact ⟨X, hX, hoh.symm.trans hXoff⟩

end Canon
