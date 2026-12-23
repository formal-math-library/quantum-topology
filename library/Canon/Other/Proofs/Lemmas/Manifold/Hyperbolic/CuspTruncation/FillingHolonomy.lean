import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.HolonomyOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup

/-!
# The holonomy of a hyperbolic filling

When a filling of a truncation with one cusp is hyperbolic, the inclusion of the truncation lifts
to hyperbolic space. So the group of the truncation maps onto that of the filling, the translation
of the slope goes to the identity, and Poincaré extensions go to Poincaré extensions, as the lift
is a local homeomorphism up to homotopy.

## Main results

* `Canon.IsHoroballTruncationBy.exists_fillingHom`
-/

noncomputable section

open Set Topology Filter
open scoped MatrixGroups unitInterval

namespace Canon

open UpperHalfSpace3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {Γ Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : Unit → SL(2, ℂ)} {h : Unit → ℝ}
  {a b : Unit → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
  {e : Unit → Torus → M}

/-- The quotient retracts onto a truncation, homotopically to a map onto its interior which is a
local homeomorphism. -/
theorem IsHoroballTruncationBy.exists_retraction (H : IsHoroballTruncationBy Γ g h a b j e) :
    ∃ r r' : C(MulAction.orbitRel.Quotient Γ UpperHalfSpace3, M), (∀ x, r (j x) = x) ∧
      r.Homotopic r' ∧ IsOpenEmbedding r' ∧ range r' = (⋃ i, range (e i))ᶜ := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  set f : Unit → ℝ → ℝ := fun i t => min t (h i)
  have hcont : Continuous (changeHeight η E f) := continuousOn_univ.1 <|
    continuousOn_changeHeight hE.isOpenEmbedding hE.eta_lt
      (fun i => hE.isClosed_image i _ (hE.eta_lt i)) (fun i t _ ht => min_eq_left ht)
      (fun i p _ _ => by fun_prop) fun i p hp _ => lt_min hp (hE.eta_lt i)
  have hinj := hE.isOpenEmbedding.injective
  have hmem : ∀ y, changeHeight η E f y ∈ range j := fun y => by
    by_cases hy : ∃ i p, η i < p.2 ∧ E i p = y
    · obtain ⟨i, p, hp, rfl⟩ := hy
      rw [changeHeight_apply f hinj hp, hE.mem_range_iff (lt_min hp (hE.eta_lt i))]
      exact min_le_right _ _
    · simp only [not_exists, not_and] at hy
      rw [changeHeight_of_notMem f hy, hE.range_eq]
      simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
      exact fun i p hp => hy i p ((hE.eta_lt i).trans hp)
  have hfix : ∀ x, changeHeight η E f (j x) = j x := fun x => by
    by_cases hy : ∃ i p, η i < p.2 ∧ E i p = j x
    · obtain ⟨i, p, hp, hpx⟩ := hy
      rw [← hpx, changeHeight_apply f hinj hp]
      show E i (p.1, min p.2 (h i)) = E i p
      rw [min_eq_left ((hE.mem_range_iff hp).1 (hpx ▸ mem_range_self x))]
    · simp only [not_exists, not_and] at hy
      exact changeHeight_of_notMem f hy
  let r : C(MulAction.orbitRel.Quotient Γ UpperHalfSpace3, M) :=
    ⟨fun y => H.isEmbedding.toHomeomorph.symm ⟨_, hmem y⟩,
      H.isEmbedding.toHomeomorph.symm.continuous.comp (hcont.subtype_mk _)⟩
  have hjr : ∀ y, j (r y) = changeHeight η E f y := fun y =>
    congrArg Subtype.val (H.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmem y⟩)
  have hrj : ∀ x, r (j x) = x := fun x => H.isEmbedding.injective ((hjr _).trans (hfix x))
  obtain ⟨Φ, hΦ⟩ := exists_openCore_homeomorph hE
  obtain ⟨φ, hφs, hφt, hφj⟩ := H.exists_coreInclusion hE
  let incl : C(openCore h E, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hhom := hΦ.symm.comp (ContinuousMap.Homotopic.refl
    (Φ.symm : C(MulAction.orbitRel.Quotient Γ UpperHalfSpace3, openCore h E)))
  rw [show (Φ : C(openCore h E, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).comp
      (Φ.symm : C(_, openCore h E)) = ContinuousMap.id _ from
    ContinuousMap.ext Φ.apply_symm_apply] at hhom
  refine ⟨r, r.comp (incl.comp Φ.symm), hrj,
    by simpa using (ContinuousMap.Homotopic.refl r).comp hhom.symm, ?_, ?_⟩
  · have hr : ∀ y ∈ openCore h E, r y = φ.symm y := fun y hy => by
      have hy' : φ (φ.symm y) = y := φ.right_inv (hφt ▸ hy)
      conv_lhs => rw [← hy', hφj]
      exact hrj _
    have h1 : IsOpenEmbedding fun z : φ.target => φ.symm z :=
      φ.symm.isOpenEmbedding_restrict
    have h2 := (h1.comp ((Homeomorph.setCongr hφt.symm).isOpenEmbedding)).comp
      Φ.symm.isOpenEmbedding
    refine (congrArg IsOpenEmbedding ?_).mp h2
    exact funext fun y => (hr _ (Φ.symm y).2).symm
  · refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, rfl⟩ hmem'
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hmem'
      set q := Φ.symm y
      have hq : j (r q.1) = q.1 := by
        obtain ⟨x, hx⟩ := (range_eq_openCore_union hE).symm.subset (Or.inl q.2)
        rw [← hx, hrj]
      have h3 : j (e i z) = q.1 := (congrArg j hz).trans hq
      rw [hE.apply_torus] at h3
      exact lt_irrefl (h i) ((cuspEnd_mem_openCore_iff hE (p := (z, h i)) (hE.eta_lt i)).1
        (h3 ▸ q.2))
    · obtain hy | hy := (range_eq_openCore_union hE).subset (mem_range_self x)
      · exact ⟨Φ ⟨j x, hy⟩, by simp [incl, hrj]⟩
      · simp only [mem_iUnion, mem_image] at hy
        obtain ⟨i, z, hz, hzx⟩ := hy
        exact absurd (mem_iUnion.2 ⟨i, H.isEmbedding.injective hzx ▸ hz⟩) hx

/-- The group of a truncation with one cusp maps onto that of a hyperbolic filling, with the
translation of the slope sent to the identity and Poincaré extensions to Poincaré extensions. -/
theorem IsHoroballTruncationBy.exists_fillingHom [T2Space N]
    (H : IsHoroballTruncationBy Γ g h a b j e) {p q : ℤ} {hpq : IsCoprime p q}
    (hN : IsDehnFilling e (fun _ => Slope.ofCoprime p q hpq) N) (hΔ : IsUniformizingGroup Δ N) :
    ∃ ρ : Γ →* Δ, Function.Surjective ρ ∧
      (∀ (γ : Γ) (A : SL(2, ℂ)), γ.1 = toIsometryEquiv A → ∃ B, (ρ γ).1 = toIsometryEquiv B) ∧
      ∀ τ : Γ, (∀ x : UpperHalfSpace3,
          τ • g () • x = g () • translationMatrix (q * a () + p * b ()) • x) → ρ τ = 1 := by
  obtain ⟨e, rfl⟩ : ∃ e₀, e = fun _ => e₀ := ⟨e (), rfl⟩
  obtain ⟨jN, tori, hf⟩ := hN
  have : LocallyPathConnectedSpace UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  obtain ⟨r, r', hrj, hrr, hr', hrange⟩ := H.exists_retraction
  obtain ⟨π, hπ, hπs, horb⟩ := hΔ.exists_isCoveringMap
  have : LocallyPathConnectedSpace N :=
    (hπ.isLocalHomeomorph.isOpenMap.isQuotientMap hπ.continuous hπs).locallyPathConnectedSpace
  have : PathConnectedSpace M := Function.Surjective.pathConnectedSpace
    (f := fun x => r (H.proj x))
    (fun x => (H.proj_surjective (j x)).imp fun y hy => (congrArg r hy).trans (hrj x))
    (r.continuous.comp H.continuous_proj)
  set J : C(M, N) := ⟨jN, hf.isClosedEmbedding.continuous⟩
  let P : C(UpperHalfSpace3, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨H.proj, H.continuous_proj⟩
  obtain ⟨G⟩ := hrr
  let G' : C(I × UpperHalfSpace3, N) :=
    ⟨fun tx => J (G (tx.1, P tx.2)), J.continuous.comp ((map_continuous G).comp
      (continuous_fst.prodMk (P.continuous.comp continuous_snd)))⟩
  set x₀ : UpperHalfSpace3 := g () • ⟨0, h (), H.height_pos ()⟩
  obtain ⟨y₀, hy₀⟩ := hπs (J (r (P x₀)))
  obtain ⟨F, ⟨hFx, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts (J.comp (r.comp P)) x₀ y₀ hy₀
  have hG0 : ∀ x, G' (0, x) = π (F x) := fun x =>
    (congrArg J (G.apply_zero _)).trans (congrFun hF x).symm
  set L := hπ.liftHomotopy G' F hG0
  have hLπ : ∀ t x, π (L (t, x)) = G' (t, x) := fun t x =>
    congrFun (hπ.liftHomotopy_lifts G' F hG0) (t, x)
  have hL0 : ∀ x, L (0, x) = F x := hπ.liftHomotopy_zero G' F hG0
  have hPγ : ∀ (γ : Γ) x, P (γ • x) = P x := fun γ x => H.proj_eq_proj.2 ⟨γ, rfl⟩
  have hπδ : ∀ (δ : Δ) y, π (δ • y) = π y := fun δ y => (horb _ _).2 ⟨δ, rfl⟩
  -- equivariance
  have hex : ∀ γ : Γ, ∃ δ : Δ, ∀ x, F (γ • x) = δ • F x := fun γ => by
    have hγ : ∀ x, π (F (γ • x)) = π (F x) := fun x =>
      (congrFun hF _).trans ((congrArg (fun y => J (r y)) (hPγ γ x)).trans (congrFun hF x).symm)
    obtain ⟨δ, hδ⟩ := (horb _ _).1 (hγ x₀)
    exact ⟨δ, congrFun (hπ.eq_of_comp_eq (g₁ := fun x => F (γ • x)) (g₂ := fun x => δ • F x)
      (F.continuous.comp (continuous_const_smul γ)) ((continuous_const_smul δ).comp F.continuous)
      (funext fun x => (hγ x).trans (hπδ δ _).symm) x₀ hδ.symm)⟩
  choose ρ₀ hρ₀ using hex
  let ρ : Γ →* Δ := MonoidHom.mk' ρ₀ fun γ γ' => hΔ.eq_of_smul_eq (p := F x₀) <| by
    rw [mul_smul, ← hρ₀, ← hρ₀, ← hρ₀, mul_smul]
  refine ⟨ρ, fun δ => ?_, fun γ A hA => ?_, fun τ hτ => ?_⟩
  · -- every element is seen on a loop of the truncation
    set a₀ : M := r (P x₀)
    let c := PathConnectedSpace.somePath (F x₀) (δ • F x₀)
    have h0 : J a₀ = π (F x₀) := (congrFun hF x₀).symm
    obtain ⟨ℓ, hℓ⟩ := hf.surjective_map a₀
      (FundamentalGroup.fromPath ⟦(c.map hπ.continuous).cast h0 (h0.trans (hπδ δ _).symm)⟧)
    obtain ⟨l, rfl⟩ : ∃ l, FundamentalGroup.fromPath ⟦l⟧ = ℓ :=
      ⟨Quotient.out ℓ.toPath, congrArg FundamentalGroup.fromPath (Quotient.out_eq _)⟩
    have hhom : (l.map J.continuous).Homotopic
        ((c.map hπ.continuous).cast h0 (h0.trans (hπδ δ _).symm)) :=
      Quotient.exact (congrArg FundamentalGroup.toPath hℓ)
    -- lift the loop to hyperbolic space
    have : IsCancelSMul Γ UpperHalfSpace3 :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 H.isUniformizingGroup.eq_one_of_smul_eq
    have := H.isUniformizingGroup.properlyDiscontinuous
    have hcov : IsQuotientCoveringMap H.proj Γ :=
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    have hstart : j a₀ = H.proj x₀ := by
      show j (r (P x₀)) = P x₀
      obtain ⟨m, hm⟩ : P x₀ ∈ range j :=
        ⟨e (Circle.exp (2 * Real.pi * 0), Circle.exp (2 * Real.pi * 0)),
          H.apply_torus () 0 0 ⟨0, h (), H.height_pos ()⟩ (by simp) rfl⟩
      rw [← hm, hrj]
    let m : C(I, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
      ⟨fun t => j (l t), H.isEmbedding.continuous.comp l.continuous⟩
    set l' := hcov.isCoveringMap.liftPath m x₀ (by simp [m, hstart])
    have hl'0 : l' 0 = x₀ := hcov.isCoveringMap.liftPath_zero _ _ _
    have hl' : ∀ t, H.proj (l' t) = j (l t) :=
      congrFun (hcov.isCoveringMap.liftPath_lifts m x₀ _)
    obtain ⟨γ, hγ⟩ := H.proj_eq_proj.1 (show H.proj (l' 1) = H.proj x₀ by
      rw [hl', l.target, hstart])
    refine ⟨γ, hΔ.eq_of_smul_eq (p := F x₀) ?_⟩
    have h1 : (⟨fun t => F (l' t), by fun_prop⟩ : C(I, UpperHalfSpace3)) =
        hπ.liftPath (l.map J.continuous).toContinuousMap (F x₀) (by simp [h0]) :=
      (hπ.eq_liftPath_iff' _).2 ⟨funext fun t => (congrFun hF _).trans
        (congrArg J ((congrArg r (hl' t)).trans (hrj _))), by simp [hl'0]⟩
    have h2 : c.toContinuousMap = hπ.liftPath
        ((c.map hπ.continuous).cast h0 (h0.trans (hπδ δ _).symm)).toContinuousMap (F x₀)
          (by simp [h0]) :=
      (hπ.eq_liftPath_iff' _).2 ⟨funext fun _ => rfl, c.source⟩
    have h3 := hπ.liftPath_apply_one_eq_of_homotopicRel hhom (F x₀) (by simp [h0]) (by simp [h0])
    rw [← h1, ← h2] at h3
    show ρ₀ γ • F x₀ = δ • F x₀
    rw [← hρ₀, hγ]
    exact h3.trans c.target
  · -- at the end of the homotopy the lift is a local homeomorphism
    have hLγ : ∀ t x, L (t, γ • x) = ρ₀ γ • L (t, x) := fun t x =>
      congrFun (hπ.eq_of_comp_eq (g₁ := fun s => L (s, γ • x)) (g₂ := fun s => ρ₀ γ • L (s, x))
        (by fun_prop) (by fun_prop)
        (funext fun s => by simp [Function.comp_apply, hLπ, hπδ, G', hPγ]) 0
        (by simp [hL0, hρ₀])) t
    have hunion := hf.range_union
    have himage : range (J.comp r') = (range (tori ()))ᶜ := by
      rw [ContinuousMap.coe_comp, range_comp, hrange, iUnion_const]
      have htorus : jN '' range e = range jN ∩ range (tori ()) :=
        (hf.image_torus ()).trans (hf.inter_eq ()).symm
      ext n
      constructor
      · rintro ⟨x, hx, rfl⟩ hn
        obtain ⟨z, hz, hzx⟩ : jN x ∈ jN '' range e := htorus ▸ ⟨mem_range_self x, hn⟩
        exact hx (hf.isClosedEmbedding.injective hzx ▸ hz)
      · intro hn
        obtain ⟨x, rfl⟩ := (hunion.symm ▸ mem_univ n : n ∈ range jN ∪ range
          (tori ())).resolve_right hn
        exact ⟨x, fun hx => hn (htorus.subset (mem_image_of_mem jN hx)).2, rfl⟩
    have hJr : IsOpenEmbedding (J.comp r') :=
      ⟨hf.isClosedEmbedding.isEmbedding.comp hr'.isEmbedding,
        himage ▸ (hf.isClosedEmbedding_solidTorus ()).isClosed_range.isOpen_compl⟩
    have := H.isUniformizingGroup.properlyDiscontinuous
    have : IsCancelSMul Γ UpperHalfSpace3 :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 H.isUniformizingGroup.eq_one_of_smul_eq
    have hcov : IsQuotientCoveringMap H.proj Γ :=
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    have hloc : IsLocalHomeomorph fun x => L (1, x) :=
      IsLocalHomeomorph.of_comp (g := π)
        (by
          rw [show π ∘ (fun x => L (1, x)) = J.comp r' ∘ H.proj from
            funext fun x => (hLπ 1 x).trans (congrArg J (G.apply_one _))]
          exact hJr.isLocalHomeomorph.comp hcov.isCoveringMap.isLocalHomeomorph)
        hπ.isLocalHomeomorph
        (by fun_prop)
    suffices h : ∀ x, L (1, A • x) = ρ₀ γ • L (1, x) from
      let ⟨B, hB⟩ := exists_toIsometryEquiv_of_semiconj hloc A _ h
      ⟨B, hB.symm⟩
    intro x
    have hAx : A • x = γ • x := by
      show _ = γ.1 x
      rw [hA, toIsometryEquiv_apply]
    show L (1, A • x) = ρ₀ γ • L (1, x)
    rw [hAx, hLγ]
  · -- the slope dies in the filling
    obtain ⟨c, ⟨K⟩⟩ := hf.nullhomotopic_slopeCurve rfl
    set w : ℂ := q * a () + p * b ()
    let seg : C(ℝ, UpperHalfSpace3) :=
      ⟨fun s => g () • (⟨(s : ℂ) * w, h (), H.height_pos ()⟩ : UpperHalfSpace3), by
        refine (continuous_const_smul _).comp (isInducing_toEuclidean.continuous_iff.2 ?_)
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop⟩
    let K' : C(I × ℝ, N) := ⟨fun ts => K (ts.1, Circle.exp (2 * Real.pi * ts.2)),
      (map_continuous K).comp (by fun_prop)⟩
    have hseg : ∀ s : ℝ, r (P (seg s)) = e (torusCurve p q (Circle.exp (2 * Real.pi * s))) := by
      intro s
      have hb : (⟨(s : ℂ) * w, h (), H.height_pos ()⟩ : UpperHalfSpace3).base =
          ((s * q : ℝ) : ℂ) * a () + ((s * p : ℝ) : ℂ) * b () := by
        simp only [w]; push_cast; ring
      have := H.apply_torus () (s * q) (s * p) _ hb rfl
      rw [show P (seg s) = _ from this.symm, hrj]
      congr 1
      simp only [torusCurve, ContinuousMap.coe_mk]
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul]
      ring_nf
    have hK0 : ∀ s, K' (0, s) = π ((F.comp seg) s) := fun s =>
      (K.apply_zero _).trans ((congrArg J (hseg s)).symm.trans (congrFun hF _).symm)
    set L' := hπ.liftHomotopy K' (F.comp seg) hK0
    have hL'π : ∀ t s, π (L' (t, s)) = K' (t, s) := fun t s =>
      congrFun (hπ.liftHomotopy_lifts K' _ hK0) (t, s)
    have hend : L' (1, 1) = L' (1, 0) := congrFun (hπ.eq_of_comp_eq (g₁ := fun s => L' (1, s))
      (g₂ := fun _ => L' (1, 0)) (by fun_prop) continuous_const
      (funext fun s => by simp [hL'π, K']) 0 rfl) 1
    have hall : ∀ t, L' (t, 1) = L' (t, 0) := congrFun (hπ.eq_of_comp_eq
      (g₁ := fun t => L' (t, 1)) (g₂ := fun t => L' (t, 0)) (by fun_prop) (by fun_prop)
      (funext fun t => by simp [hL'π, K']) 1 hend)
    have h01 := hall 0
    rw [hπ.liftHomotopy_zero, hπ.liftHomotopy_zero] at h01
    have hs1 : seg 1 = τ • seg 0 := by
      simp only [seg, ContinuousMap.coe_mk]
      rw [hτ]
      congr 1
      refine UpperHalfSpace3.ext ?_ ?_ <;>
        simp [translationMatrix_smul_base, translationMatrix_smul_height, w]
    refine hΔ.eq_of_smul_eq (p := F (seg 0)) ?_
    show ρ₀ τ • F (seg 0) = _
    rw [← hρ₀, one_smul, ← hs1]
    exact h01

end Canon

end
