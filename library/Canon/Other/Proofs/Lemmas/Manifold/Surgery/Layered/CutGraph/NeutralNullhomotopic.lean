import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.Topology.LoopDiscs

/-!
# Neutral steps keep null curves

If a map sends every curve of a maximal cut system to a loop bounding a disc, then it does so to
every curve missing the system: the surface cut along the system and capped by discs is a sphere,
over which the map extends. So neutral steps keep the property that all curves of a system bound
discs.

## Main results

* `CutVertex.exists_disc_of_disjoint`: curves missing the system;
* `CutVertex.IsNeutralStep.exists_disc`: neighbouring systems.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon

/-- A continuous loop on the points of a simple closed curve bounds a disc after a map if the
curve does. -/
theorem SimpleClosedCurve.exists_disc_of_mem_range {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {X : Type*} [TopologicalSpace X] {f : F → X}
    {s : Set X} (γ : SimpleClosedCurve (𝓡 2) F) {D : ℂ → X}
    (hD : ContinuousOn D (closedBall 0 1)) (hs : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s)
    (hDt : ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = f (γ t)) {q : ℝ → F}
    (hq : Continuous q) (hp : Periodic q 1) (hr : ∀ t, q t ∈ γ.range) :
    ∃ D' : ℂ → X, ContinuousOn D' (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, D' z ∈ s) ∧
      ∀ t : ℝ, D' (Complex.exp (2 * π * Complex.I * t)) = f (q t) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hc : Continuous (γ.periodic.lift : AddCircle (1 : ℝ) → F) :=
    continuous_coinduced_dom.2 γ.contMDiff_toFun.continuous
  have hi : Injective (γ.periodic.lift : AddCircle (1 : ℝ) → F) := fun a b hab => by
    induction a using QuotientAddGroup.induction_on with
    | _ u =>
      induction b using QuotientAddGroup.induction_on with
      | _ v =>
        obtain ⟨n, hn⟩ := γ.injective_mod u v hab
        exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp [hn]⟩)
  choose u hu using hr
  set v : ℝ → AddCircle (1 : ℝ) := fun t => (u t : AddCircle (1 : ℝ))
  have hv : ∀ t, γ.periodic.lift (v t) = q t := fun t => hu t
  have hvc : Continuous v := by
    rw [(hc.isClosedEmbedding hi).isInducing.continuous_iff]
    exact hq.congr fun t => (hv t).symm
  have hvp : Periodic v 1 := fun t => hi (by rw [hv, hv, hp t])
  obtain ⟨D', hD', hs', hDt'⟩ := exists_disc_reparam hD hs
    (w := fun t => (AddCircle.toCircle (v t) : ℂ))
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hvc))
    (fun t => by simp [hvp t]) fun t => Circle.norm_coe _
  refine ⟨D', hD', hs', fun t => ?_⟩
  rw [hDt', AddCircle.toCircle_apply_mk, Circle.coe_exp, ← hu t, ← hDt]
  push_cast
  ring_nf

namespace CutVertex

/-- A connected closed surface of Euler characteristic two is simply connected. -/
private theorem simplyConnectedSpace_of_hasEulerChar_two {R : ClosedOrientedManifold 2}
    [ConnectedSpace R.carrier] (h : HasEulerChar R.carrier 2) :
    SimplyConnectedSpace R.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let T : ClosedOrientedManifold 2 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := ManifoldOrientation.sphere 2 }
  obtain ⟨m, e₁, -⟩ := StandardSurface.exists_diffeomorph_standardSurface R
  obtain rfl : m = 0 := by
    have := h.unique ((StandardSurface.hasEulerChar_surface m).of_homeomorph
      e₁.toHomeomorph.symm)
    omega
  obtain ⟨e₂, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType T isSurfaceOfType_sphere
  let φ : R.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    e₁.toHomeomorph.trans e₂.toHomeomorph.symm
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  exact φ.toHomotopyEquiv.simplyConnectedSpace

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {n : ℕ} {X : Type*}
  [TopologicalSpace X] {f : S.carrier → X} {s : Set X}

/-- If a map sends all curves of a maximal cut system to loops bounding discs, then it sends every
curve missing the system to such a loop. -/
theorem exists_disc_of_disjoint (x : CutVertex n S.carrier) (hf : Continuous f)
    (hs : ∀ p, f p ∈ s)
    (hx : ∀ i, ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = f (x.curve i t))
    {γ : SimpleClosedCurve (𝓡 2) S.carrier} (hγ : ∀ i, Disjoint (x.curve i).range γ.range) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = f (γ t) := by
  classical
  -- bands round the curves, disjoint from one another and from the given one
  obtain ⟨O, hO, hOd⟩ := exists_pairwise_disjoint_open
    (K := fun o : Option (Fin n) => o.elim γ.range fun i => (x.curve i).range)
    (by rintro (_ | i) <;> exact SimpleClosedCurve.isCompact_range _)
    (by
      rintro (_ | i) (_ | j) hij
      exacts [absurd rfl hij, (hγ j).symm, hγ i,
        x.isCutSystem.1 fun h => hij (congrArg some h)])
  choose e he hcore heO using fun i =>
    (x.curve i).exists_band_subset S.orientation (hO (some i)).1 (hO (some i)).2
  have hd : Pairwise (Disjoint on fun i => range (e i)) := fun i j hij =>
    (hOd (fun h => hij (Option.some_injective _ h))).mono (heO i) (heO j)
  have hoff : ∀ i q t, e i q ≠ γ t := fun i q t h =>
    disjoint_left.1 (hOd (Option.some_ne_none i)) (heO i ⟨q, rfl⟩)
      (h ▸ (hO none).2 ⟨t, rfl⟩)
  obtain ⟨C⟩ := nonempty_bandCapping e he hd
  have hcompl : coreCompl e = (⋃ i, (x.curve i).range)ᶜ := by
    ext y
    simp only [coreCompl, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, hcore]
    exact ⟨fun h i ⟨t, ht⟩ => h i t ht, fun h i t ht => h i ⟨t, ht⟩⟩
  have : ConnectedSpace C.surface.carrier := C.connectedSpace (hcompl ▸ x.isCutSystem.2)
  obtain ⟨φ, -⟩ := x.exists_diffeomorph_standardSurface
  have := simplyConnectedSpace_of_hasEulerChar_two (R := C.surface) (by
    simpa using C.hasEulerChar _
      ((StandardSurface.hasEulerChar_surface n).of_homeomorph φ.toHomeomorph.symm))
  -- the discs, each with a collar down to the core
  have hk : ∀ k : Fin n × Bool, ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = f (e k.1 (t, coreSide k.2)) := fun k => by
    obtain ⟨D, hD, hDs, hDt⟩ := hx k.1
    simpa using exists_disc_of_homotopy hD hDs
      (H := fun p => f (e k.1 (p.2, coreSide k.2 * p.1)))
      (hf.comp ((he k.1).contMDiff.continuous.comp (by fun_prop)))
      (fun u t => congrArg f ((he k.1).periodic t _)) (fun p => hs _)
      (fun t => by simp [hDt, hcore])
  choose D hD hDs hDt using hk
  -- the map on the capped surface
  set L := Complex.orthonormalBasisOneI.repr
  set K : Set C.surface.carrier := (⋃ k, C.disc k '' ball 0 1)ᶜ
  have hKc : IsClosed K := (isOpen_iUnion fun k =>
    (C.isLocalDiffeomorph_disc k).isOpenMap _ isOpen_ball).isClosed_compl
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have hKn : K ⊆ (range fun k => C.disc k 0)ᶜ := fun y hy ⟨k, hky⟩ =>
    hy (mem_iUnion.2 ⟨k, 0, mem_ball_self one_pos, hky⟩)
  let Φ : ((Fin n × Bool) × closedBall (0 : ℂ) 1) ⊕ K → C.surface.carrier :=
    Sum.elim (fun q => C.disc q.1 (L q.2)) Subtype.val
  let G : C(((Fin n × Bool) × closedBall (0 : ℂ) 1) ⊕ K, X) :=
    ⟨Sum.elim (fun q => D q.1 q.2) fun y => f (C.invFun y),
      (continuous_prod_of_discrete_left.2 fun k => (hD k).domRestrict).sumElim
        (hf.comp (C.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val
          fun y => hKn y.2))⟩
  have hΦ : Continuous Φ := (continuous_prod_of_discrete_left.2 fun k =>
    (C.isLocalDiffeomorph_disc k).contMDiff.continuous.comp
      (L.continuous.comp continuous_subtype_val)).sumElim continuous_subtype_val
  have hsurj : Surjective Φ := fun y => by
    by_cases hy : y ∈ K
    · exact ⟨.inr ⟨y, hy⟩, rfl⟩
    · obtain ⟨k, v, hv, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
      exact ⟨.inl (k, ⟨L.symm v, by simpa using (mem_ball_zero_iff.1 hv).le⟩), by simp [Φ]⟩
  have hrim : ∀ k (z : closedBall (0 : ℂ) 1), C.disc k (L z) ∈ K →
      D k z = f (C.invFun (C.disc k (L z))) := fun k z hz => by
    have hn : ‖L (z : ℂ)‖ = 1 :=
      le_antisymm (by rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.1 z.2)
      (not_lt.1 fun h => hz (mem_iUnion.2 ⟨k, _, mem_ball_zero_iff.2 h, rfl⟩))
    obtain ⟨t, ht⟩ : ∃ t, turnPolar (t, 1) = L (z : ℂ) := ⟨_, hn ▸ turnPolar_arg (L (z : ℂ))⟩
    have hz' : (z : ℂ) = Complex.exp (2 * π * Complex.I * t) := L.injective (by
      rw [← ht, turnPolar]
      refine congrArg L ?_
      push_cast
      ring_nf)
    obtain ⟨i, b⟩ := k
    have h := C.toFun_band i b (t, coreSide b) (by simp [coreSide_mul_self])
    rw [coreSide_mul_self, ht] at h
    rw [← h, C.leftInvOn (apply_mem_coreCompl he hd i (coreSide_ne_zero b)), hz', hDt]
  have hG : FactorsThrough G Φ := by
    rintro (⟨k, z⟩ | y) (⟨k', z'⟩ | y') h
    · change C.disc k (L z) = C.disc k' (L z') at h
      obtain rfl : k = k' := by_contra fun hne =>
        disjoint_left.1 (C.disjoint_disc hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
      obtain rfl : z = z' := Subtype.ext (L.injective (C.injective_disc k h))
      rfl
    · change C.disc k (L z) = y' at h
      exact (hrim k z (h ▸ y'.2)).trans (congrArg (f ∘ C.invFun) h)
    · change (y : C.surface.carrier) = C.disc k' (L z') at h
      exact ((hrim k' z' (h ▸ y.2)).trans (congrArg (f ∘ C.invFun) h.symm)).symm
    · obtain rfl : y = y' := Subtype.ext h
      rfl
  have hq : IsQuotientMap (ContinuousMap.mk Φ hΦ) := IsQuotientMap.of_surjective_continuous hsurj hΦ
  let g := hq.lift G hG
  have hgΦ : ∀ a, g (Φ a) = G a := fun a => DFunLike.congr_fun (hq.lift_comp G hG) a
  have hgs : ∀ y, g y ∈ s := fun y => by
    obtain ⟨a, rfl⟩ := hsurj y
    rw [hgΦ]
    rcases a with ⟨k, z⟩ | y
    exacts [hDs k z z.2, hs _]
  -- the curve of the capped surface bounds a disc
  have hmem : ∀ t, γ t ∈ coreCompl e := fun t i u h => hoff i _ t h
  obtain ⟨E, hE, hEt⟩ := exists_disc_of_simplyConnected (ℓ := fun t => C.toFun (γ t))
    (C.contMDiffOn_toFun.continuousOn.comp_continuous γ.contMDiff_toFun.continuous hmem)
    fun t => congrArg C.toFun (γ.periodic t)
  refine ⟨g ∘ E, g.continuous.comp_continuousOn hE, fun z _ => hgs _, fun t => ?_⟩
  have hK : C.toFun (γ t) ∈ K := by
    intro h
    obtain ⟨⟨i, b⟩, v, -, hv⟩ := mem_iUnion.1 h
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h0 =>
      C.mapsTo_toFun (hmem t) ⟨(i, b), by rw [← hv, h0]⟩
    set a := (Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π)
    have hpos : (0 : ℝ) < coreSide b * (coreSide b * ‖v‖) := by
      rwa [← mul_assoc, coreSide_mul_self, one_mul]
    have h := C.toFun_band i b (a, coreSide b * ‖v‖) hpos
    rw [← mul_assoc, coreSide_mul_self, one_mul, turnPolar_arg, hv] at h
    exact hoff i _ t (C.leftInvOn.injOn (apply_mem_coreCompl he hd i
      (mul_ne_zero (coreSide_ne_zero b) hv0.ne')) (hmem t) h)
  rw [comp_apply, hEt]
  exact (hgΦ (.inr ⟨_, hK⟩)).trans (congrArg f (C.leftInvOn (hmem t)))

/-- Neutral steps keep the property that a map sends all curves to loops bounding discs. -/
theorem IsNeutralStep.exists_disc {x y : CutVertex n S.carrier} (h : x.IsNeutralStep y)
    (hf : Continuous f) (hs : ∀ p, f p ∈ s)
    (hx : ∀ i, ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = f (x.curve i t)) (j : Fin n) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = f (y.curve j t) := by
  rcases h with ⟨h, σ, ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩, hxy⟩ | ⟨i, σ, hdis, hkeep⟩
  · obtain ⟨i, rfl⟩ := σ.surjective j
    obtain ⟨D, hD, hDs, hDt⟩ := hx i
    set q : ℝ → S.carrier := fun t => (Φ 1).symm (y.curve (σ i) t)
    obtain ⟨D', hD', hDs', hDt'⟩ := (x.curve i).exists_disc_of_mem_range hD hDs hDt (q := q)
      ((Φ 1).symm.continuous.comp (y.curve (σ i)).contMDiff_toFun.continuous)
      (fun t => congrArg (Φ 1).symm ((y.curve (σ i)).periodic t))
      (fun t => by
        obtain ⟨p, hp, hpe⟩ : y.curve (σ i) t ∈ h '' (x.curve i).range := by
          rw [hxy]; exact ⟨t, rfl⟩
        rw [← hΦ1] at hpe
        simpa [q, ← hpe] using hp)
    obtain ⟨E, hE, hEs, hEt⟩ := exists_disc_of_homotopy hD' hDs'
      (H := fun p => f (Φ p.1 (q p.2)))
      (hf.comp (hΦ.continuous.comp (continuous_fst.prodMk
        (((Φ 1).symm.continuous.comp (y.curve (σ i)).contMDiff_toFun.continuous).comp
          continuous_snd))))
      (fun u t => by simp [q, (y.curve (σ i)).periodic t]) (fun p => hs _)
      (fun t => by simp [hDt', hΦ0])
    exact ⟨E, hE, hEs, fun t => by simp [hEt, q]⟩
  · obtain ⟨k, rfl⟩ := σ.surjective j
    by_cases hk : k = i
    · subst hk
      refine x.exists_disc_of_disjoint hf hs hx fun l => ?_
      by_cases hl : l = k
      · exact hl ▸ hdis
      · rw [hkeep l hl]
        exact y.isCutSystem.1 fun e => hl (σ.injective e)
    · obtain ⟨D, hD, hDs, hDt⟩ := hx k
      exact (x.curve k).exists_disc_of_mem_range hD hDs hDt
        (y.curve (σ k)).contMDiff_toFun.continuous (y.curve (σ k)).periodic
        fun t => hkeep k hk ▸ ⟨t, rfl⟩

end CutVertex

end Canon

end
