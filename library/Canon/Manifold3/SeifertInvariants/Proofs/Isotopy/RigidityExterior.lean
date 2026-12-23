/-
The complement of a fibre.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverIrreducible
import Canon.Manifold3.SeifertInvariants.Proofs.FibreCover
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RigidityFibreExterior

/-!
# The complement of a fibre

The complement of a fibre of a closed Seifert manifold is Seifert fibred, and its regular fibres
have infinite order in its group.  If the symbol is not excluded the quotient by their subgroup is
infinite, as no power of a meridian is a power of the fibre, so the cover of this subgroup is the
plane times the circle and the complement is irreducible.  The manifold itself need neither be
irreducible nor have fibres of infinite order.

## Main results

* `Manifold3.SeifertFibration.isIrreducible_compl_fibre`
* `Manifold3.SeifertFibration.injective_map_compl_fibre`
-/

open Set Topology FundamentalGroup NormalSurfaces.SeifertClass Function
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertFibration

/-- Maps of the circle whose first is injective and whose images are nested carry the positive
class to equal or inverse classes, the second being injective. -/
theorem mapOfEq_positiveGenerator_eq_or_inv {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : C(Circle, X)} (hf : Injective f) (hg : Injective g) (hsub : range f ⊆ range g)
    (h1 : f 1 = g 1) :
    mapOfEq f h1 (Circle.positiveGenerator 1) =
        FundamentalGroup.map g 1 (Circle.positiveGenerator 1) ∨
      mapOfEq f h1 (Circle.positiveGenerator 1) =
        (FundamentalGroup.map g 1 (Circle.positiveGenerator 1))⁻¹ := by
  let e := (g.continuous.isClosedEmbedding hg).isEmbedding.toHomeomorph
  let s : C(Circle, Circle) := ⟨fun θ => e.symm ⟨f θ, hsub (mem_range_self θ)⟩,
    e.symm.continuous.comp (f.continuous.subtype_mk _)⟩
  have hs : g.comp s = f := ContinuousMap.ext fun θ =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hsi : Injective s := fun θ η h => hf (by rw [← hs]; exact congrArg g h)
  have hs1 : s 1 = 1 := hg (by rw [← ContinuousMap.comp_apply, hs, h1])
  have key : mapOfEq f h1 (Circle.positiveGenerator 1) =
      FundamentalGroup.map g 1 (mapOfEq s hs1 (Circle.positiveGenerator 1)) := by
    rw [← mapOfEq_rfl g (mapOfEq s hs1 _), mapOfEq_mapOfEq g s hs1 rfl]
    exact mapOfEq_congr hs.symm _ _ _
  rcases mapOfEq_positiveGenerator_of_injective s hsi hs1 with h | h
  · exact Or.inl (by rw [key, h])
  · exact Or.inr (by rw [key, h, map_inv])

/-- A loop of infinite order is injective on groups. -/
theorem injective_map_of_not_isOfFinOrder {X : Type*} [TopologicalSpace X] (f : C(Circle, X))
    (hf : ¬ IsOfFinOrder (FundamentalGroup.map f 1 (Circle.positiveGenerator 1))) :
    Injective (FundamentalGroup.map f 1) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  set e := Circle.fundamentalGroupEquiv 1
  have hn : g = Circle.positiveGenerator 1 ^ Multiplicative.toAdd (e g) := e.injective (by
    rw [map_zpow, Circle.fundamentalGroupEquiv_positiveGenerator, ← ofAdd_zsmul]
    simp)
  rw [hn, map_zpow] at hg
  have h0 : Multiplicative.toAdd (e g) = 0 := by
    by_contra h0
    exact hf (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, h0, hg⟩)
  rw [hn, h0, zpow_zero]

section Open

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : SeifertFibration M}

/-- An injective circle in the fibre of a regular point of an open union of fibres is a class of
a regular fibre there. -/
theorem isFibreClass_of_injective {U : Set M} (hU : IsOpen U)
    (hsat : ∀ a ∈ U, ∀ b, S.fibres.r a b → b ∈ U) (γ : C(Circle, U)) (hγ : Injective γ)
    (hreg : S.fibreMk (γ 1 : M) ∈ S.regularPart)
    (hfib : ∀ θ, S.fibres (γ 1 : M) (γ θ)) :
    IsFibreClass (S.restrict U hU hsat) (FundamentalGroup.map γ 1 (Circle.positiveGenerator 1))
    := by
  have := S.t2Space
  obtain ⟨p, q, φ, hφ, hφU, hφ0⟩ := S.exists_isTube TopManifold.boundary_eq_empty_of_chartedSpace
    (γ 1 : M) (W := U) (hU.mem_nhdsSet.2 fun y hy => hsat _ (γ 1).2 y (S.fibres.symm hy))
  have hq : q = 1 := by
    by_contra hq
    have := hφ.ne_zero
    refine (hφ.toFibredTube one_pos).not_mem_regularPart (show 2 ≤ q by omega) ?_
    show S.fibreMk (φ (((1 : ℝ) : ℂ) * 0, 1)) ∈ S.regularPart
    rw [mul_zero, hφ0]
    exact hreg
  subst hq
  have hφU' : ∀ a, φ a ∈ U := fun a => hφU (mem_range_self a)
  have hψ : (S.restrict U hU hsat).IsTube p 1 fun a => ⟨φ a, hφU' a⟩ :=
    ⟨IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal hφ.isOpenEmbedding, hφ.isCoprime,
      hφ.ne_zero, fun a x => (hφ.rel_iff a x.1).trans (exists_congr fun θ =>
        (@Subtype.ext_iff _ _ x ⟨_, hφU' _⟩).symm)⟩
  set ω := (NormalSurfaces.SeifertClass.tubeMap hψ).comp (orbit p 1 ((0 : ℂ), (1 : Circle))) with hω
  have hω1 : γ 1 = ω 1 := Subtype.ext (((congrArg φ orbit_one).trans hφ0).symm)
  have hωi : Injective ω := fun θ η h => by
    have := congrArg Prod.snd (hφ.isOpenEmbedding.injective (congrArg Subtype.val h))
    simpa [orbit, tubeAct] using this
  have hd : IsFibreClass (S.restrict U hU hsat)
      (FundamentalGroup.map ω 1 (Circle.positiveGenerator 1)) := by
    rw [← mapOfEq_rfl ω]
    exact isFibreClass_orbit hψ (a := ((0 : ℂ), (1 : Circle)))
      (Subtype.ext (congrArg φ orbit_one.symm) : _ = ω 1)
  have key : ∀ {x} (hx : γ 1 = x), IsFibreClass (S.restrict U hU hsat)
      (mapOfEq γ hx (Circle.positiveGenerator 1)) → IsFibreClass (S.restrict U hU hsat)
        (FundamentalGroup.map γ 1 (Circle.positiveGenerator 1)) := by
    intro x hx
    subst hx
    rw [mapOfEq_rfl]
    exact id
  refine key hω1 ?_
  rcases mapOfEq_positiveGenerator_eq_or_inv hγ hωi (by
      rintro _ ⟨η, rfl⟩
      obtain ⟨θ, hθ⟩ := (hφ.rel_iff (0, 1) (γ η : M)).1 (hφ0.symm ▸ hfib η)
      exact ⟨θ, Subtype.ext hθ.symm⟩) hω1 with h | h
  · rwa [h]
  · rw [h]; exact hd.inv

end Open

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {S : SeifertFibration M} {J : SeifertSymbol}

/-- The fibre on the torus of a tube, as a loop. -/
def boundaryFibre (V : S.FibredTube) {A : Set M} (hA : ∀ z, V.boundaryPoint z ∈ A) :
    C(Circle, A) :=
  (boundaryMap V hA).comp ⟨fun θ => (θ ^ V.p, θ ^ (V.α : ℤ)), by fun_prop⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CompactSpace M]
  [ConnectedSpace M] in
/-- Its class is that of the slope of the fibre. -/
theorem map_boundaryFibre (V : S.FibredTube) {A : Set M} (hA : ∀ z, V.boundaryPoint z ∈ A) :
    mapOfEq (boundaryFibre V hA) (by simp [boundaryFibre]) (Circle.positiveGenerator 1) =
      FundamentalGroup.map (boundaryMap V hA) (1, 1) (torusClass (1, 1) V.p V.α) := by
  let c : C(Circle, Circle × Circle) := ⟨fun θ => (θ ^ V.p, θ ^ (V.α : ℤ)), by fun_prop⟩
  have hc : c 1 = (1, 1) := by simp [c]
  rw [← mapOfEq_rfl (boundaryMap V hA) (torusClass (1, 1) V.p V.α), ← mk_slopePath,
    show fromPath (Path.Homotopic.Quotient.mk (slopePath (1, 1) V.p V.α)) =
      mapOfEq c hc (Circle.positiveGenerator 1) from ?_, mapOfEq_mapOfEq]
  · rfl
  · rw [positiveGenerator_one]
    refine ((mapOfEq_apply c hc _).trans ?_).symm
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => by simp [c, slopePath, circleLoop]))

omit [IsManifold (𝓡 3) 1 M] [CompactSpace M] in
/-- The complement of a fibre is path connected. -/
theorem pathConnectedSpace_compl_fibre (b : Quotient S.fibres) :
    PathConnectedSpace ↥(S.fibreMk ⁻¹' {b}ᶜ) := by
  have := S.t2Space
  have := S.t2Space_fibreSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  refine pathConnectedSpace_preimage isClosed_singleton.isOpen_compl ?_
  simpa using Surface.isConnected_compl_discs_union (M := Quotient S.fibres) (n := 0)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (finite_singleton b)
    (fun x _ => isPlanarAt_of_charted x) fun j => j.elim0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CompactSpace M]
  [ConnectedSpace M] in
/-- The complement of a fibre is open and a union of fibres. -/
theorem isOpen_and_saturated_compl_fibre (b : Quotient S.fibres) :
    IsOpen (S.fibreMk ⁻¹' {b}ᶜ) ∧
      ∀ a ∈ S.fibreMk ⁻¹' {b}ᶜ, ∀ c, S.fibres.r a c → c ∈ S.fibreMk ⁻¹' {b}ᶜ := by
  have := S.t2Space
  have := S.t2Space_fibreSpace
  refine ⟨isClosed_singleton.isOpen_compl.preimage S.continuous_fibreMk, fun a ha c hc => ?_⟩
  rwa [mem_preimage, ← S.fibreMk_eq_iff.2 hc]

/-- In the complement of a fibre there is a class of a regular fibre which has infinite order and
generates a normal subgroup; the group is countable and, if the symbol is not excluded, the
quotient by this subgroup is infinite. -/
theorem exists_fibreClass_compl (hS : S.HasInvariants o J) (b : Quotient S.fibres) :
    ∃ (x : ↥(S.fibreMk ⁻¹' {b}ᶜ)) (d : FundamentalGroup ↥(S.fibreMk ⁻¹' {b}ᶜ) x),
      IsFibreClass (S.restrict _ (isOpen_and_saturated_compl_fibre b).1
        (isOpen_and_saturated_compl_fibre b).2) d ∧
      ¬ IsOfFinOrder d ∧ Countable (FundamentalGroup ↥(S.fibreMk ⁻¹' {b}ᶜ) x) ∧
      ∃ _ : (Subgroup.zpowers d).Normal,
        ¬ J.IsIsotopyExcluded → Infinite (_ ⧸ Subgroup.zpowers d) := by
  obtain ⟨c, rfl⟩ := S.fibreMk_surjective b
  obtain ⟨V, hV, hVx, -, hnormal, hinf, honly⟩ := exists_tube_slope hS c
  have hU : V.coreᶜ = S.fibreMk ⁻¹' {S.fibreMk c}ᶜ := Set.ext fun y => by
    rw [mem_compl_iff, V.mem_core_iff, hVx]
    rfl
  obtain ⟨hopen, hsat⟩ := isOpen_and_saturated_compl_fibre (S := S) (S.fibreMk c)
  revert hV
  rw [hU]
  intro hV hnormal hinf honly
  set d := FundamentalGroup.map (boundaryMap V hV) (1, 1) (torusClass (1, 1) V.p V.α) with hd
  refine ⟨_, d, ?_, (hinf (1, 1)).2.1, (hinf (1, 1)).2.2, hnormal (1, 1), fun he => ?_⟩
  · let γ := boundaryFibre V hV
    have hγ1 : γ 1 = boundaryMap V hV (1, 1) := by simp [γ, boundaryFibre]
    have h := isFibreClass_of_injective hopen hsat γ (fun θ η h => by
      have h' := congrArg (fun a : Metric.closedBall (0 : ℂ) 1 × Circle => ((a.1 : ℂ), a.2))
        (V.isClosedEmbedding.injective (congrArg Subtype.val h))
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h'
      obtain ⟨u, v, huv⟩ := V.isCoprime
      rw [← zpow_one θ, ← zpow_one η, ← huv, zpow_add, zpow_add, mul_comm u, mul_comm v,
        zpow_mul, zpow_mul, zpow_mul, zpow_mul, show θ ^ V.p = η ^ V.p from Subtype.ext e₁,
        show θ ^ (V.α : ℤ) = η ^ (V.α : ℤ) from e₂])
      (show S.fibreMk (γ 1 : M) ∈ S.regularPart by rw [hγ1]; exact (hinf (1, 1)).1)
      (fun θ => (V.rel_toFun_iff _ _).2 ⟨θ, by
        refine Prod.ext (Subtype.ext ?_) ?_ <;>
          simp [solidTorusAct_fst, solidTorusAct_snd]⟩)
    have key : ∀ {x} (hx : γ 1 = x), IsFibreClass (S.restrict _ hopen hsat)
        (mapOfEq γ hx (Circle.positiveGenerator 1)) := by
      intro x hx
      subst hx
      rw [mapOfEq_rfl]
      exact h
    rw [hd, ← map_boundaryFibre]
    exact key hγ1
  have := hnormal (1, 1)
  refine not_finite_iff_infinite.1 fun hfin => ?_
  set m := FundamentalGroup.map (boundaryMap V hV) (1, 1) (torusClass (1, 1) 1 0)
  obtain ⟨k, hk, hk1⟩ :=
    isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (m : _ ⧸ Subgroup.zpowers d))
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk1
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hk1
  have h1 : FundamentalGroup.map (boundaryMap V hV) (1, 1)
      (torusClass (1, 1) ((k : ℤ) - j * V.p) (-(j * V.α))) = 1 := by
    rw [show torusClass (1, 1) ((k : ℤ) - j * V.p) (-(j * V.α)) =
      torusClass (1, 1) 1 0 ^ (k : ℤ) * torusClass (1, 1) V.p V.α ^ (-j) by
        rw [torusClass_zpow, torusClass_zpow, torusClass_mul]; congr 1 <;> ring,
      map_mul, map_zpow, map_zpow, zpow_neg, ← hd, hj, zpow_natCast]
    exact mul_inv_cancel _
  have h2 := honly he (1, 1) ((k : ℤ) - j * V.p) (-(j * V.α)) (by
    rw [h1, Subgroup.zpowers_one_eq_bot]; infer_instance)
  have h3 : (k : ℤ) * V.α = 0 := by linarith
  have := Nat.mul_pos hk V.α_pos
  exact this.ne' (by exact_mod_cast h3)

/-- **The complement of a fibre is irreducible**, if the symbol is not excluded. -/
theorem isIrreducible_compl_fibre (hS : S.HasInvariants o J) (he : ¬ J.IsIsotopyExcluded)
    (b : Quotient S.fibres) : IsIrreducible ↥(S.fibreMk ⁻¹' {b}ᶜ) := by
  obtain ⟨x, d, hd, hinf, hcount, hN, hquot⟩ := exists_fibreClass_compl hS b
  have := hquot he
  have := S.t2Space
  have := pathConnectedSpace_compl_fibre b
  obtain ⟨hopen, hsat⟩ := isOpen_and_saturated_compl_fibre b
  let U : TopologicalSpace.Opens M := ⟨S.fibreMk ⁻¹' {b}ᶜ, hopen⟩
  have : ConnectedSpace U := (inferInstance : ConnectedSpace ↥(S.fibreMk ⁻¹' {b}ᶜ))
  obtain ⟨E, tE, aE, π, hπ, ⟨e, hex⟩, hfib, hconn, -⟩ :=
    exists_isQuotientCoveringMap_fibre (M := U) (QuotientGroup.mk' (Subgroup.zpowers d))
      (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) hd hinf
  have := hπ.toContinuousConstSMul
  have : Countable (FundamentalGroup U x ⧸ Subgroup.zpowers d) :=
    QuotientGroup.mk_surjective.countable
  have hfibre : ∀ y, (π ⁻¹' {y}).Infinite ∧ (π ⁻¹' {y}).Countable := fun y => by
    obtain ⟨e', he'⟩ := hπ.surjective y
    exact ⟨infinite_coe_iff.1 ((hπ.fiberEquivGroup ⟨e', he'⟩).infinite_iff.2 inferInstance),
      countable_coe_iff.1 (hπ.fiberEquivGroup ⟨e', he'⟩).injective.countable⟩
  obtain ⟨H, -⟩ := exists_positive_coordinates (o.restrictOpens U) hfib (fun y => (hfibre y).1)
    (fun y => (hfibre y).2) hex hd
  have := hfib.t2Space
  have : NoncompactSpace E := ⟨fun h => noncompact_univ (ℂ × Circle)
    (image_univ_of_surjective H.symm.surjective ▸ h.image H.symm.continuous)⟩
  exact IsIrreducible.of_isQuotientCoveringMap hπ fun c hc =>
    forall_bicollar_exists_ball_of_homeomorph H isIrreducible_complex_prod_circle c hc

/-- **Regular fibres in the complement of a fibre are injective on groups.** -/
theorem injective_map_compl_fibre (hS : S.HasInvariants o J) (b : Quotient S.fibres)
    (γ : C(Circle, ↥(S.fibreMk ⁻¹' {b}ᶜ))) (hγ : Injective γ)
    (hreg : S.fibreMk (γ 1 : M) ∈ S.regularPart) (hfib : ∀ θ, S.fibres (γ 1 : M) (γ θ)) :
    Injective (FundamentalGroup.map γ 1) := by
  obtain ⟨x, d, hd, hinf, -⟩ := exists_fibreClass_compl hS b
  obtain ⟨hopen, hsat⟩ := isOpen_and_saturated_compl_fibre b
  have := pathConnectedSpace_compl_fibre b
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(S.fibreMk ⁻¹' {b}ᶜ) :=
    (inferInstance : ChartedSpace _ (⟨_, hopen⟩ : TopologicalSpace.Opens M))
  let Γ : Path (γ 1) x := PathConnectedSpace.somePath _ _
  have hd' := (isFibreClass_of_injective hopen hsat γ hγ hreg hfib).mulEquivOfPath
    TopManifold.boundary_eq_empty_of_chartedSpace Γ
  refine injective_map_of_not_isOfFinOrder γ fun hfin => hinf ?_
  have h := (fundamentalGroupMulEquivOfPath Γ).toMonoidHom.isOfFinOrder hfin
  rcases hd.eq_or_eq_inv hd' with e | e <;> rw [MulEquiv.coe_toMonoidHom, e] at h
  · exact h
  · exact isOfFinOrder_inv_iff.1 h

end Manifold3.SeifertFibration

end
