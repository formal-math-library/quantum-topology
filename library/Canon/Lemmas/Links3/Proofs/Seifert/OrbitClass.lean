import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibreLoop
import Canon.Published3.Seifert.FibreClass

/-!
# Orbit classes and classes of regular fibres

The proofs take the class of an orbit in a fibred solid torus round the base point, the official
definition takes a regular fibre anywhere and joins it to the base point.  The classes are the same,
also when the space has a boundary.

## Main results

* `Published3.Links.OrbitClass.isOrbitClass_pow`
* `Published3.Links.OrbitClass.isOrbitClass_iff`
-/

open Set Metric FundamentalGroup Manifold3 SeifertFibration Topology
open NormalSurfaces.TorusFamily

noncomputable section

namespace Published3.Links.OrbitClass

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {x : M}

/-- The open part of a fibred solid torus is open, by invariance of domain. -/
private theorem isOpenEmbedding (S : SeifertFibration M) {φ : ℂ × Circle → M} (hc : Continuous φ)
    (hi : Function.Injective φ) : IsOpenEmbedding φ := by
  obtain ⟨-, -, hM, -⟩ := S.isOrientableManifold
  exact .of_continuous_injective_isOpenMap hc hi <|
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin (2 + 1)))
      (F := EuclideanSpace ℝ (Fin 3)) rfl
      (ι := fun y : EuclideanHalfSpace 3 => y.1) continuous_subtype_val Subtype.val_injective
      (fun a => TopManifold.exists_chart_prod
        ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
        (TopManifold.exists_chart_circle a.2))
      (fun q => ⟨chartAt (EuclideanHalfSpace 3) q, mem_chart_source _ q⟩) hc hi

/-- A tube without twist can be moved along its disc. -/
private theorem isTube_translate {φ : ℂ × Circle → M} (h : S.IsTube 0 1 φ) (c : ℂ) :
    S.IsTube 0 1 fun a => φ (a.1 + c, a.2) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    ((Homeomorph.addRight c).prodCongr (Homeomorph.refl _)).isOpenEmbedding
  isCoprime := h.isCoprime
  ne_zero := h.ne_zero
  rel_iff a x := (h.rel_iff _ x).trans (by simp [tubeAct])

/-- The fibre through a point of a tube off its core is the core of a fibred solid torus of
multiplicity one. -/
private theorem exists_fibredTube [T2Space M] {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    (h : S.IsTube p q φ) {b : ℂ × Circle} (hb : b.1 ≠ 0) :
    ∃ V : S.FibredTube, V.α = 1 ∧ V.core = {y | S.fibres (φ b) y} := by
  obtain ⟨ψ, hψ, -, ⟨c, rfl⟩, hc⟩ := h.mem_regularPart_of_ne_zero hb
  refine ⟨(isTube_translate hψ c.1).toFibredTube one_pos, rfl, ?_⟩
  rw [FibredTube.core_eq _ c.2, show ((isTube_translate hψ c.1).toFibredTube one_pos).toFun
    (⟨0, mem_closedBall_self zero_le_one⟩, c.2) = ψ c from congrArg ψ (Prod.ext (by simp) rfl)]
  have hcb : S.fibres (ψ c) (φ b) := S.fibreMk_eq_iff.1 hc
  exact Set.ext fun y => ⟨S.fibres.trans (S.fibres.symm hcb), S.fibres.trans hcb⟩

/-- In a fibred solid torus the orbit class at one point represents the orbit of any other. -/
private theorem representsLoop_loop (K : FibreModel S) (a b : K.carrier) :
    RepresentsLoop (K.loopClass a rfl) (K.loop b) := by
  have h₁ : RepresentsLoop (Circle.positiveGenerator 1) (ContinuousMap.id Circle) :=
    (Circle.representsLoop_iff _ _).2 (by
      rw [Circle.fundamentalGroupEquiv_positiveGenerator, Circle.degree_id])
  have h₂ : RepresentsLoop (K.loopClass b rfl) (K.loop b) := h₁.map_of_eq (K.loop b) (K.loop_one b)
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall _ _).isPathConnected (nonempty_closedBall.2 zero_le_one))
  let c : Path (K.coord a) (K.coord b) := PathConnectedSpace.somePath _ _
  let Γ : Path (a : M) b := ((c.map K.coord.symm.continuous).map continuous_subtype_val).cast
    (by simp) (by simp)
  have hcongr : ∀ {u v : K.carrier} {w : M} (hu : (u : M) = w) (hv : (v : M) = w),
      K.loopClass u hu = K.loopClass v hv := fun hu hv => by
    obtain rfl := Subtype.ext (hu.trans hv.symm)
    rfl
  have h₃ : fundamentalGroupMulEquivOfPath Γ (K.loopClass a rfl) = K.loopClass b rfl :=
    (congrArg _ (hcongr rfl Γ.source)).trans
      ((K.mulEquivOfPath_loopClass Γ fun t => (K.coord.symm (c t)).2).trans (hcongr Γ.target rfl))
  exact (representsLoop_mulEquivOfPath_iff Γ).1 (h₃ ▸ h₂)

/-- A loop round the core of a fibred solid torus of multiplicity `α` has an orbit class as its
power with exponent `α`. -/
theorem isOrbitClass_pow {V : S.FibredTube} {g : FundamentalGroup M x}
    (hg : RepresentsLoop g (Seifert.coreLoop V)) : IsOrbitClass S (g ^ V.α) := by
  have := S.t2Space
  have : LocallyPathConnectedSpace M := by
    obtain ⟨-, -, hM, -⟩ := S.isOrientableManifold
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  let f := V.isClosedEmbedding.isEmbedding.toHomeomorph
  let K : FibreModel S :=
    { carrier := range V.toFun
      p := V.p
      q := V.α
      coord := f.symm
      isCoprime := V.isCoprime
      q_ne_zero := Int.natCast_ne_zero.2 V.α_pos.ne'
      saturated := fun a ha b hab => V.mem_range_of_rel a b hab ha
      rel_iff := by
        rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
        refine (V.rel_toFun_iff a b).trans (exists_congr fun θ => ?_)
        show _ ↔ f.symm (f b) = solidTorusAct V.p V.α θ (f.symm (f a))
        rw [f.symm_apply_apply, f.symm_apply_apply] }
  let y : K.carrier := ⟨V.centre, mem_range_self _⟩
  have hy : V.centre ∈ interior K.carrier :=
    subset_interior_iff_mem_nhdsSet.2 V.range_mem_nhdsSet ⟨_, rfl, rfl⟩
  have hloop : (Seifert.coreLoop V).comp ⟨fun θ : Circle => θ ^ (V.α : ℤ), continuous_zpow _⟩ =
      K.loop y := by
    ext θ
    show V.toFun _ = ((f (solidTorusAct V.p V.α θ (f.symm (f _))) : range V.toFun) : M)
    rw [f.symm_apply_apply]
    exact congrArg V.toFun (Prod.ext (Subtype.ext (by simp [solidTorusAct_fst]))
      (by simp [solidTorusAct_snd]))
  have hg' := representsLoop_zpow hg V.α
  rw [hloop, zpow_natCast] at hg'
  obtain ⟨Γ₁, h₁⟩ := hg'
  obtain ⟨Γ₂, h₂⟩ := representsLoop_loop K y y
  have h : IsOrbitClass S (K.loopClass y rfl) := ⟨K, hy, .inl rfl⟩
  have h' := (h.mulEquivOfPath Γ₂).mulEquivOfPath Γ₁.symm
  rwa [h₂, ← h₁, fundamentalGroupMulEquivOfPath_symm_apply] at h'

/-- **The orbit classes are the classes of the regular fibres.** -/
theorem isOrbitClass_iff {d : FundamentalGroup M x} :
    IsOrbitClass S d ↔ Seifert.IsRegularFibreClass S d := by
  have := S.t2Space
  have : LocallyPathConnectedSpace M := by
    obtain ⟨-, -, hM, -⟩ := S.isOrientableManifold
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  constructor
  · intro hd
    obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds_nat x
    let K : FibreModel S := ⟨N, p, q, e, hpq, Int.natCast_ne_zero.2 hq, hsat, he⟩
    have hx : x ∈ interior K.carrier := subset_interior_iff_mem_nhdsSet.2 hN (S.fibres.refl x)
    -- a fibre off the core
    let φ : ℂ × Circle → M := fun a => e.symm (FibredTube.discCoord a)
    let u (a : ℂ × Circle) : K.carrier := e.symm (FibredTube.discCoord a)
    have hu (a θ) : K.loop (u a) θ = φ (tubeAct p q θ a) := by
      show ((e.symm (solidTorusAct p q θ (e (u a))) : N) : M) = φ (tubeAct p q θ a)
      rw [e.apply_symm_apply, FibredTube.solidTorusAct_discCoord]
    have hφ : S.IsTube p q φ := by
      have hd := isOpenEmbedding_discMap (0 : ℂ) one_pos
      have hc : Continuous (FibredTube.discCoord : ℂ × Circle → _) :=
        ((hd.continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd
      refine ⟨isOpenEmbedding S (continuous_subtype_val.comp (e.symm.continuous.comp hc))
        fun a b h => ?_, hpq, hq, fun a y => ?_⟩
      · have h' := e.symm.injective (Subtype.ext h)
        exact Prod.ext (hd.injective (congrArg (fun b => (b.1 : ℂ)) h')) (congrArg (·.2) h')
      · exact (Set.ext_iff.1 (K.range_loop (u a)) y).symm.trans
          (exists_congr fun θ => by rw [hu, eq_comm])
    obtain ⟨V, hV, hcore⟩ := exists_fibredTube hφ (b := (1, 1)) one_ne_zero
    have hu0 : ((K.coord (u (1, 1))).1 : ℂ) ≠ 0 := by
      show ((e (u (1, 1))).1 : ℂ) ≠ 0
      rw [e.apply_symm_apply]
      simp [FibredTube.discCoord, discMap]
    have key := representsLoop_loop K ⟨x, interior_subset hx⟩ (u (1, 1))
    have hr : range (K.loop (u (1, 1))) = V.core := (K.range_loop _).trans hcore.symm
    rcases hd.eq_or_inv K hx with rfl | rfl
    · exact ⟨V, _, hV, K.injective_loop hu0, hr, key⟩
    · refine ⟨V, (K.loop (u (1, 1))).comp ⟨_, continuous_inv⟩, hV,
        (K.injective_loop hu0).comp inv_injective, ?_, key.inv fun _ => rfl⟩
      rw [← hr]
      exact inv_surjective.range_comp (K.loop (u (1, 1)))
  · rintro ⟨V, γ, hV, hγ, hr, hd⟩
    have key : ∀ g : FundamentalGroup M x, RepresentsLoop g (Seifert.coreLoop V) →
        IsOrbitClass S g := fun g hg => by
      simpa [hV] using isOrbitClass_pow hg
    have hinj : Function.Injective (Seifert.coreLoop V) := fun θ η h =>
      congrArg (·.2) (V.isClosedEmbedding.injective h)
    have hrange : range γ = range (Seifert.coreLoop V) := by
      rw [hr]
      ext y
      exact ⟨fun ⟨a, ha, hy⟩ => ⟨a.2, hy ▸ congrArg V.toFun (Prod.ext (Subtype.ext ha.symm) rfl)⟩,
        fun ⟨θ, hy⟩ => ⟨_, rfl, hy⟩⟩
    rcases hd.of_range_eq hγ hinj hrange with h | h
    · exact key _ h
    · obtain ⟨K', hK', h' | h'⟩ := key _ h
      · exact ⟨K', hK', .inr (by rw [← h', inv_inv])⟩
      · exact ⟨K', hK', .inl (inv_inj.1 h')⟩

end Published3.Links.OrbitClass

end
