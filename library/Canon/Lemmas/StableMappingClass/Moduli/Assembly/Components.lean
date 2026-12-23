/-
Forgetting a point keeps the property that every component meets the boundary.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.SmoothCurves
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Connected
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation

/-!
# Components of moduli spaces meet the boundary

A deformation of a curve without nodes is a homeomorphism, so it carries an additional marked
point along.  Hence forgetting the last point maps open sets of smooth curves to open sets, and a
clopen set of smooth curves in a compact `M̄_{g,n+1}` to a clopen set of smooth curves in
`M̄_{g,n}`.  So if every nonempty clopen set of `M̄_{g,n}` contains a curve with a node, so does
every one of `M̄_{g,n+1}`.

## Main results

* `StableMappingClass.Moduli.exists_smooth_curve`: another choice of marks on a smooth curve.
* `StableMappingClass.Moduli.isOpen_image_of_isStabilisation`: forgetting is open on smooth curves.
* `StableMappingClass.Moduli.exists_nodes_of_isClopen`: the boundary is met everywhere.
-/

open Function Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n k : ℕ}

/-- A curve without nodes has no node pairs. -/
theorem nodePairs_eq_empty {C : StableNodalCurve g n} (hC : C.nodes = 0) : C.nodePairs = ∅ :=
  haveI : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  range_eq_empty _

/-- A curve without nodes is its own nodal curve. -/
theorem injective_toGlued {C : StableNodalCurve g n} (hC : C.nodes = 0) : Injective C.toGlued :=
  fun _ _ h => eq_of_toGlued_eq (by simp [branchSet_eq_empty hC]) h

/-- A curve without nodes is connected of genus `g`. -/
theorem genus_connectedComponent_eq {C : StableNodalCurve g n} (hC : C.nodes = 0) (x : C.carrier) :
    connectedComponent x = univ ∧ Surface.genus (connectedComponent x) = g := by
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  have hu : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  let : Unique (ConnectedComponents C.carrier) :=
    uniqueOfSubsingleton (ConnectedComponents.mk x)
  have h := C.genus_eq
  rw [finsum_unique, Nat.card_unique, hC] at h
  refine ⟨hu, ?_⟩
  rw [genus_eq_of_homeomorph (Homeomorph.setCongr
    (t := {y | ConnectedComponents.mk y = default})
    (hu.trans (eq_univ_of_forall fun y => Subsingleton.elim (ConnectedComponents.mk y) _).symm))]
  exact Nat.add_right_cancel h

/-- The surface of a smooth curve has the genus of the curve. -/
theorem genus_carrier_of_nodes_eq_zero {C : StableNodalCurve g n} (hC : C.nodes = 0) :
    Surface.genus C.carrier = g := by
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  obtain ⟨x⟩ := ‹ConnectedSpace C.carrier›.toNonempty
  obtain ⟨hu, hg⟩ := genus_connectedComponent_eq hC x
  rw [hu, genus_eq_of_homeomorph (Homeomorph.Set.univ C.carrier)] at hg
  exact hg

/-- **Other marks on a smooth curve.**  Any injective choice of marks, as many as stability asks,
on the surface of a curve without nodes gives such a curve. -/
theorem exists_smooth_curve (C : StableNodalCurve g n) (hC : C.nodes = 0) (m : Fin k → C.carrier)
    (hm : Injective m) (hk : 2 < 2 * g + k) :
    ∃ (D : StableNodalCurve g k) (e : RiemannSurface.Biholomorph C.carrier D.carrier),
      D.nodes = 0 ∧ ∀ j, D.mark j = e.toEquiv (m j) :=
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  exists_smooth_of_connected (genus_carrier_of_nodes_eq_zero hC) hk m hm

/-- **Forgetting the last mark of a smooth curve** gives a smooth curve. -/
theorem exists_forget_smooth (hg : 2 < 2 * g + n) {C' : StableNodalCurve g (n + 1)}
    (hC' : C'.nodes = 0) :
    ∃ (C : StableNodalCurve g n) (e : RiemannSurface.Biholomorph C'.carrier C.carrier),
      C.nodes = 0 ∧ (∀ j, C.mark j = e.toEquiv (C'.mark j.castSucc)) ∧ C'.IsStabilisation C := by
  obtain ⟨C, e, hC, hm⟩ := exists_smooth_curve C' hC' (fun j : Fin n => C'.mark j.castSucc)
    (C'.injective_mark.comp (Fin.castSucc_injective n)) hg
  refine ⟨C, e, hC, hm, e.toEquiv.symm, e.mdifferentiable_invFun,
    (biholHomeomorph e).symm.isOpenEmbedding, Or.inl ⟨e.toEquiv.symm.surjective, ?_, fun j => ?_⟩⟩
  · rw [nodePairs_eq_empty hC', nodePairs_eq_empty hC, image_empty]
  · rw [hm, e.toEquiv.symm_apply_apply]

/-- **A deformation carries a further mark along**: a curve within `(e '' K, ε)` of a smooth
curve without the last mark is the stabilisation of one within `(K, ε)` of it with that mark. -/
theorem exists_isDeformationWithin_stabilisation (hg : 2 < 2 * g + n)
    {C' : StableNodalCurve g (n + 1)} {C D : StableNodalCurve g n} (hC' : C'.nodes = 0)
    (hC : C.nodes = 0) {e : RiemannSurface.Biholomorph C'.carrier C.carrier}
    (he : ∀ j, C.mark j = e.toEquiv (C'.mark j.castSucc)) {K : Set C'.carrier} {ε : ℝ}
    (hD : C.IsDeformationWithin (e.toEquiv '' K) ε D) :
    ∃ D' : StableNodalCurve g (n + 1),
      C'.IsDeformationWithin K ε D' ∧ D'.IsStabilisation D := by
  obtain ⟨f, hf₁, hf₂, hf₃, hf₄, -, U, h, hU, hKU, hh, hfh, hdil⟩ := hD
  have hCn : C.nodeSet = ∅ :=
    haveI : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
    range_eq_empty _
  have hDn : D.nodes = 0 := by
    by_contra h0
    simpa [hCn] using hf₃ (mem_range_self (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin D.nodes))
  have hfi : Injective f := injOn_univ.1 (by simpa [hCn] using hf₄)
  obtain ⟨q, hq⟩ := hf₁ (C.toGlued (e.toEquiv (C'.mark (Fin.last n))))
  obtain ⟨y, rfl⟩ := surjective_toGlued D q
  have hy : y ∉ range D.mark := by
    rintro ⟨j, rfl⟩
    rw [hf₂, he] at hq
    exact (Fin.castSucc_lt_last j).ne
      (C'.injective_mark (e.toEquiv.injective (injective_toGlued hC hq)))
  obtain ⟨D', e', hD'n, hD'm⟩ := exists_smooth_curve D hDn (Fin.snoc D.mark y)
    (Fin.snoc_injective_iff.2 ⟨D.injective_mark, hy⟩) (by omega)
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  have : IsEmpty (Fin D'.nodes) := by rw [hD'n]; infer_instance
  let φ : C(C.Glued, C'.Glued) := liftGlued C
    ⟨fun x => C'.toGlued (e.toEquiv.symm x),
      (continuous_toGlued C').comp e.mdifferentiable_invFun.continuous⟩ isEmptyElim
  let f' : C(D'.Glued, C'.Glued) := liftGlued D'
    ⟨fun x => φ (f (D.toGlued (e'.toEquiv.symm x))), φ.continuous.comp (f.continuous.comp
      ((continuous_toGlued D).comp e'.mdifferentiable_invFun.continuous))⟩ isEmptyElim
  have hf' : ∀ z x, f (D.toGlued z) = C.toGlued (e.toEquiv x) →
      f' (D'.toGlued (e'.toEquiv z)) = C'.toGlued x := fun z x hzx => by
    show φ (f (D.toGlued (e'.toEquiv.symm (e'.toEquiv z)))) = _
    rw [e'.toEquiv.symm_apply_apply, hzx]
    exact congrArg C'.toGlued (e.toEquiv.symm_apply_apply x)
  refine ⟨D', ⟨f', fun p => ?_, fun i => ?_, fun q hq => ?_, ?_, fun p hp => ?_,
    e.toEquiv ⁻¹' U, e'.toEquiv ∘ h ∘ e.toEquiv, hU.preimage e.mdifferentiable_toFun.continuous,
    fun x hx => hKU (mem_image_of_mem _ hx), ?_, fun x hx => hf' _ x (hfh _ hx), ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := surjective_toGlued C' p
    obtain ⟨q, hq⟩ := hf₁ (C.toGlued (e.toEquiv x))
    obtain ⟨z, rfl⟩ := surjective_toGlued D q
    exact ⟨_, hf' z x hq⟩
  · rw [hD'm]
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hf' _ _ hq
    | cast j => rw [Fin.snoc_castSucc]; exact hf' _ _ (by rw [hf₂, he])
  · obtain ⟨k, -⟩ := hq
    exact isEmptyElim k
  · refine Injective.injOn fun p q hpq => ?_
    obtain ⟨a, rfl⟩ := surjective_toGlued D' p
    obtain ⟨b, rfl⟩ := surjective_toGlued D' q
    change φ (f (D.toGlued (e'.toEquiv.symm a))) = φ (f (D.toGlued (e'.toEquiv.symm b))) at hpq
    obtain ⟨u, hu⟩ := surjective_toGlued C (f (D.toGlued (e'.toEquiv.symm a)))
    obtain ⟨v, hv⟩ := surjective_toGlued C (f (D.toGlued (e'.toEquiv.symm b)))
    rw [← hu, ← hv] at hpq
    obtain rfl : u = v := e.toEquiv.symm.injective (injective_toGlued hC' hpq)
    rw [e'.toEquiv.symm.injective (injective_toGlued hDn (hfi (hu.symm.trans hv)))]
  · obtain ⟨k, -⟩ := hp
    exact (Fin.cast hC' k).elim0
  · exact (contMDiff_real_of_mdifferentiable e'.mdifferentiable_toFun).comp_contMDiffOn
      (hh.comp (contMDiff_real_of_mdifferentiable e.mdifferentiable_toFun).contMDiffOn
        fun x hx => hx)
  · have dh : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (e.toEquiv x) := fun x hx =>
      (hh.contMDiffAt (hU.mem_nhds (hKU (mem_image_of_mem _ hx)))).mdifferentiableAt one_ne_zero
    have de : ∀ x, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.toEquiv x := fun x =>
      (contMDiff_real_of_mdifferentiable e.mdifferentiable_toFun x).mdifferentiableAt one_ne_zero
    have h1 : HasDilatationLE (h ∘ e.toEquiv) K ε := by
      simpa using HasDilatationLE.comp (ε := 0) hdil (hasDilatationLE_of_isOpenEmbedding
        e.mdifferentiable_toFun (biholHomeomorph e).isOpenEmbedding K le_rfl)
        (fun x _ => de x) dh (by simp)
    have h2 : HasDilatationLE (e'.toEquiv ∘ h ∘ e.toEquiv) K ε := by
      simpa using HasDilatationLE.comp (δ := 0) (hasDilatationLE_of_isOpenEmbedding
        e'.mdifferentiable_toFun (biholHomeomorph e').isOpenEmbedding _ le_rfl) h1
        (fun x hx => (dh x hx).comp x (de x))
        (fun x _ => (contMDiff_real_of_mdifferentiable e'.mdifferentiable_toFun _
          ).mdifferentiableAt one_ne_zero) (by simp)
    exact h2
  · refine ⟨e'.toEquiv, e'.mdifferentiable_toFun, (biholHomeomorph e').isOpenEmbedding,
      Or.inl ⟨e'.toEquiv.surjective, ?_, fun j => ?_⟩⟩
    · rw [nodePairs_eq_empty hD'n, nodePairs_eq_empty hDn, image_empty]
    · rw [hD'm, Fin.snoc_castSucc]

/-- **Forgetting the last point is open on smooth curves.** -/
theorem isOpen_image_of_isStabilisation (hg : 2 < 2 * g + n)
    {p : StableNodalCurve.Moduli g (n + 1) → StableNodalCurve.Moduli g n}
    (hp : ∀ (C' : StableNodalCurve g (n + 1)) (C : StableNodalCurve g n), C'.IsStabilisation C →
      p (.mk C') = .mk C)
    {U : Set (StableNodalCurve.Moduli g (n + 1))} (hU : IsOpen U)
    (hsm : ∀ C, StableNodalCurve.Moduli.mk C ∈ U → C.nodes = 0) : IsOpen (p '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨C', rfl⟩ := exists_mk_eq x
  obtain ⟨C, e, hC, he, hst⟩ := exists_forget_smooth hg (hsm C' hx)
  rw [hp C' C hst]
  obtain ⟨K, hK, -, ε, hε, hKU⟩ := hU C' hx
  refine (nhds_hasBasis C).mem_iff.2 ⟨(e.toEquiv '' K, ε),
    ⟨hK.image e.mdifferentiable_toFun.continuous, by simp [branchSet_eq_empty hC], hε⟩, ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  obtain ⟨D', hD', hst'⟩ := exists_isDeformationWithin_stabilisation hg (hsm C' hx) hC he hD
  exact ⟨_, hKU D' hD', hp D' D hst'⟩

/-- **The boundary meets every nonempty clopen set**, if it does so with one point fewer. -/
theorem exists_nodes_of_isClopen [CompactSpace (StableNodalCurve.Moduli g (n + 1))]
    [T2Space (StableNodalCurve.Moduli g n)] (hg : 2 < 2 * g + n)
    {p : StableNodalCurve.Moduli g (n + 1) → StableNodalCurve.Moduli g n} (hpc : Continuous p)
    (hp : ∀ (C' : StableNodalCurve g (n + 1)) (C : StableNodalCurve g n), C'.IsStabilisation C →
      p (.mk C') = .mk C)
    (hbd : ∀ V : Set (StableNodalCurve.Moduli g n), IsClopen V → V.Nonempty →
      ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0)
    {U : Set (StableNodalCurve.Moduli g (n + 1))} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ C, StableNodalCurve.Moduli.mk C ∈ U ∧ C.nodes ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨C₀, ⟨x, hx, hxC⟩, hC₀⟩ := hbd (p '' U)
    ⟨(hU.1.isCompact.image hpc).isClosed, isOpen_image_of_isStabilisation hg hp hU.2 hcon⟩
    (hne.image p)
  obtain ⟨C', rfl⟩ := exists_mk_eq x
  obtain ⟨C, -, hC, -, hst⟩ := exists_forget_smooth hg (hcon C' hx)
  rw [hp C' C hst] at hxC
  obtain ⟨f, hf⟩ := mk_eq_mk_iff.1 hxC
  obtain ⟨σ, -⟩ := hf.exists_equiv
  exact hC₀ ((Fin.equiv_iff_eq.1 ⟨σ⟩).symm.trans hC)

end StableMappingClass.Moduli
