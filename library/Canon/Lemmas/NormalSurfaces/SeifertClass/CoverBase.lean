/-
Inputs of the cover of the subgroup of the fibre: the marked fibre and positivity.
-/
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverSheets
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedPresentation

/-!
# The marked fibre, and positivity of local homeomorphisms

The fibre of a marked presentation is the class of a regular fibre at the base point. A connected
covering whose loops at one point are the powers of that class is a cover of the subgroup of the
fibre. A local homeomorphism from the plane times the circle is positive everywhere, or is so after
the circle is reversed.

## Main results

* `NormalSurfaces.SeifertClass.MarkedPresentation.isFibreClass_fibre`: the marked fibre.
* `NormalSurfaces.SeifertClass.isFibreCovering_of_range`: covers from one base point.
* `NormalSurfaces.SeifertClass.forall_isPositiveAt_or_invTorus_of_isLocalHomeomorph`: positivity.
-/

open Set Topology FundamentalGroup Manifold3
open scoped Manifold unitInterval

namespace NormalSurfaces.SeifertClass

universe u

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M}

/-- A covering with the powers of a fibre class as its loops at one point is a cover of the
subgroup of the fibre. -/
theorem isFibreCovering_of_range {E : Type*} [TopologicalSpace E] [PathConnectedSpace E]
    (hM : TopManifold.boundary 3 M = ∅) {π : C(E, M)} (hcov : IsCoveringMap π) {e₀ : E} {x : M}
    (he₀ : π e₀ = x) {d : FundamentalGroup M x} (hd : IsFibreClass S d) (hinf : ¬ IsOfFinOrder d)
    (hrange : (mapOfEq π he₀).range = Subgroup.zpowers d) : IsFibreCovering S π := by
  subst he₀
  rw [show mapOfEq π (rfl : π e₀ = π e₀) = FundamentalGroup.map π e₀ from
    MonoidHom.ext (mapOfEq_rfl π)] at hrange
  refine ⟨hcov, fun e d' hd' => ?_, fun e d' hd' => ?_⟩ <;>
    obtain ⟨c⟩ : Nonempty (Path e₀ e) := ⟨PathConnectedSpace.somePath e₀ e⟩ <;>
    set T := fundamentalGroupMulEquivOfPath (c.map π.continuous) <;>
    have hT : d' = T d ∨ d' = (T d)⁻¹ :=
      (hd.mulEquivOfPath hM (c.map π.continuous)).eq_or_eq_inv hd'
  · have hnat : ∀ g, FundamentalGroup.map π e (fundamentalGroupMulEquivOfPath c g) =
        T (FundamentalGroup.map π e₀ g) := fun g => by
      rw [← mapOfEq_rfl π, ← mapOfEq_rfl π g]
      exact (mulEquivOfPath_mapOfEq π rfl rfl c _ (fun _ => rfl) g).symm
    have hz : Subgroup.zpowers d' = Subgroup.zpowers (T d) := by
      rcases hT with rfl | rfl <;> simp
    rw [hz, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers, ← hrange, MonoidHom.map_range]
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath c).surjective g
      exact ⟨g, (hnat g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, hnat g⟩
  · intro hf
    have hf' : IsOfFinOrder (T d) := by
      rcases hT with e' | e' <;> rw [e'] at hf
      · exact hf
      · simpa using hf.inv
    exact hinf (by simpa using T.symm.toMonoidHom.isOfFinOrder hf')

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The marked fibre is a regular fibre.** -/
theorem MarkedPresentation.isFibreClass_fibre {ε : Bool} {g r : ℕ} {α : Fin r → ℕ}
    {β : Fin r → ℤ} {b : ℤ} (P : MarkedPresentation o S ε g α β b) :
    IsFibreClass S (P.presentation (PresentedGroup.of none)) := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  set V := P.tube
  -- the twisted parametrisation, on which the fibres are straight, spread over the plane
  let cut : ℂ → Metric.closedBall (0 : ℂ) 1 := fun z => ⟨z / (max 1 ‖z‖ : ℝ), by
    have h1 : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1,
      div_le_one h1]
    exact le_max_right _ _⟩
  have hcut : Continuous cut := by
    refine (continuous_id.div (Complex.continuous_ofReal.comp (by fun_prop)) fun z => ?_).subtype_mk
      _
    exact Complex.ofReal_ne_zero.2 (lt_max_of_lt_left one_pos).ne'
  let K : C(ℂ × Circle, M) := ⟨fun v => V.toFun (⟨((v.2 ^ V.p : Circle) : ℂ) * (cut v.1 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 (cut v.1).2⟩, v.2),
    V.isClosedEmbedding.continuous.comp (Continuous.prodMk (Continuous.subtype_mk
      ((continuous_circleCoe.comp ((continuous_zpow V.p).comp continuous_snd)).mul
        (continuous_subtype_val.comp (hcut.comp continuous_fst))) fun v => by
      rw [mem_closedBall_zero_iff]
      simp only [Pi.mul_apply, Function.comp_apply, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 (cut v.1).2) continuous_snd)⟩
  have hcut1 : (cut 1 : ℂ) = 1 := by simp [cut]
  have hcut0 : (cut 0 : ℂ) = 0 := by simp [cut]
  have hend : K (1, 1) = (P.torusPoint : M) := by
    rw [P.torusPoint_eq]
    exact congrArg V.toFun (Prod.ext (Subtype.ext (by simp [hcut1])) rfl)
  have horbit : ∀ a : ℂ × Circle, mapOfEq (orbit 0 1 a) orbit_one (Circle.positiveGenerator 1) =
      turn a := fun a => by rw [mapOfEq_orbit, pow_one]
  -- on the core it is the tube
  have htube : S.IsTube V.p 1 V.openTube := by
    have h := V.isTube_openTube
    rwa [P.α_eq] at h
  have hcore : IsFibreClass S (mapOfEq K (rfl : K (0, 1) = K (0, 1)) (turn (0, 1))) := by
    have hxy : V.openTube (0, 1) = K (0, 1) :=
      V.openTube_zero_one.trans
        (congrArg V.toFun (Prod.ext (Subtype.ext (by simp [hcut0])) rfl))
    refine ⟨V.p, 1, V.openTube, htube, (0, 1), hxy, Or.inl ?_⟩
    rw [pow_one, ← horbit]
    refine (mapOfEq_mapOfEq K _ orbit_one rfl _).trans (Eq.trans ?_
      (mapOfEq_mapOfEq (tubeMap htube) _ orbit_one hxy _).symm)
    refine mapOfEq_congr (ContinuousMap.ext fun θ => ?_) _ _ _
    exact congrArg V.toFun (Prod.ext (Subtype.ext (by
      simp [orbit, tubeAct, hcut0, SeifertFibration.FibredTube.discCoord, discMap_zero])) rfl)
  let seg : Path ((0 : ℂ), (1 : Circle)) (1, 1) := (Path.segment (0 : ℂ) 1).prod (Path.refl 1)
  have hbdry := hcore.mulEquivOfPath hM ((seg.map K.continuous).cast rfl hend.symm)
  rw [mulEquivOfPath_mapOfEq K rfl hend seg _ (fun _ => rfl), mulEquivOfPath_turn] at hbdry
  have hF : fromPath (Path.Homotopic.Quotient.mk (P.torusFibre.map continuous_subtype_val)) =
      mapOfEq K hend (turn (1, 1)) := by
    rw [← horbit, mapOfEq_mapOfEq, positiveGenerator_one]
    refine ((mapOfEq_apply _ _ _).trans ?_).symm
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    show K (tubeAct 0 1 (Circle.exp (2 * Real.pi * (t : ℝ))) (1, 1)) = (P.torusFibre t : M)
    rw [P.torusFibre_eq]
    exact congrArg V.toFun (Prod.ext (Subtype.ext (by simp [tubeAct, hcut1, V]))
      (by simp [tubeAct]))
  rw [← hF] at hbdry
  have h := hbdry.mulEquivOfPath hM (P.tether.map continuous_subtype_val).symm
  rw [← FundamentalGroup.mk_trans_trans_symm] at h
  convert h using 1
  rw [P.presentation_of none, P.gen_none]
  refine congrArg Path.Homotopic.Quotient.mk ?_
  simp [Path.map_trans, Path.map_symm]

/-- A local homeomorphism from the plane times the circle is positive everywhere, or is so after
the direction of the circle is reversed. -/
theorem forall_isPositiveAt_or_invTorus_of_isLocalHomeomorph (o : Manifold.Orientation (𝓡 3) M)
    {ψ : ℂ × Circle → M} (hψ : IsLocalHomeomorph ψ) :
    (∀ a, IsPositiveAt o ψ a) ∨ ∀ a, IsPositiveAt o (ψ ∘ invTorus) a := by
  have hloc : ∀ a, ∃ W : Set (ℂ × Circle), IsOpen W ∧ a ∈ W ∧ InjOn ψ W := fun a => by
    obtain ⟨e, ha, rfl⟩ := hψ a
    exact ⟨e.source, e.open_source, ha, e.injOn⟩
  have hopen : ∀ o' : Manifold.Orientation (𝓡 3) M, IsOpen {a | IsPositiveAt o' ψ a} := fun o' =>
    isOpen_iff_mem_nhds.2 fun a ha => by
      obtain ⟨W, hW, haW, hi⟩ := hloc a
      exact eventually_isPositiveAt hW hψ.continuous.continuousOn hi haW ha
  have hneg : {a | IsPositiveAt (-o) ψ a} = {a | IsPositiveAt o ψ a}ᶜ := ext fun a => by
    obtain ⟨W, hW, haW, hi⟩ := hloc a
    exact isPositiveAt_neg_iff_not hW hψ.continuous.continuousOn hi haW
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hclopen : IsClopen {a | IsPositiveAt o ψ a} :=
    ⟨isOpen_compl_iff.1 (hneg ▸ hopen (-o)), hopen o⟩
  rcases isClopen_iff.1 hclopen with h | h
  · refine Or.inr fun a => ?_
    have hn : invTorus a ∈ {a | IsPositiveAt (-o) ψ a} := by simp [hneg, h]
    simpa [invTorus] using isPositiveAt_neg_iff_inv.1 (hn : IsPositiveAt (-o) ψ (invTorus a))
  · exact Or.inl fun a => (h ▸ mem_univ a : a ∈ {a | IsPositiveAt o ψ a})

/-- Reversing the circle and the disc keeps positivity. -/
theorem isPositiveAt_comp_inv_conj {ψ : ℂ × Circle → M} {a : ℂ × Circle}
    (h : IsPositiveAt o ψ (invTorus (conjTorus a))) :
    IsPositiveAt o (ψ ∘ invTorus ∘ conjTorus) a := by
  have h1 := isPositiveAt_neg_iff_inv.1 (isPositiveAt_neg_neg.2 h)
  rw [isPositiveAt_neg_iff_conj] at h1
  simpa [invTorus, conjTorus, Function.comp_assoc] using h1

end NormalSurfaces.SeifertClass
