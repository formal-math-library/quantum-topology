/-
Cocycles of degree two near the fibres over glued curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.OrbitCover
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Pairs
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionClass
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetBaseChange
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.GluingDescent
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Glued

/-!
# Degree two near the fibres over glued smooth curves

Off finitely many points the fibre of forgetting over a glued smooth curve is covered by the fibres
over the curves glued, once on each side of a separating node and up to the exchange of the
branches at a non-separating one.  So near it the cocycles of degree two are combinations, up to
null ones, of one class non-null on each of these fibres.

## Main results

* `exists_isNullNear_sub_smul_glueNonsep`: one class over a non-separating node.
* `exists_isNullNear_sub_smul_glueSep`: two classes over a separating node.
-/

open AlgebraicTopology Function Set Topology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

section Germs

variable {X : Type 1} [TopologicalSpace X]

/-- Near finitely many points the cocycles of positive degree are null. -/
theorem isExactNear_of_finite [T2Space X] {S : Set X} (hS : S.Finite)
    (hX : ∀ x : X, IsAcyclicAt x) {m : ℕ} (hm : 1 ≤ m) : IsExactNear S m := by
  classical
  refine isExactNear_biUnion 1 (hS.toFinset.image fun s => {s}) (fun F hF => ?_)
    (fun F _ x _ => hX x) S hS.isCompact
    (fun x hx => mem_iUnion₂.2 ⟨{x}, Finset.mem_image.2 ⟨x, hS.mem_toFinset.2 hx, rfl⟩, rfl⟩) m hm
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hF
  exact ⟨isCompact_singleton, hasDimLT_singleton s⟩

/-- Exact near a set is null there. -/
theorem IsExactNear.isNullNear {S : Set X} {m : ℕ} (h : IsExactNear S m)
    {u : singularCochain X ℂ m} (hu : IsClosedNear S u) : IsNullNear S u :=
  let ⟨N, hN, hSN, hu⟩ := hu
  let ⟨N', hN', hSN', _, hk⟩ := h N hN hSN u hu
  ⟨N', hN', hSN', hk⟩

/-- A cocycle is one near every set. -/
theorem isClosedNear_cocycle {k : ℕ} (T : singularCocyclesB ℂ X ℂ k) (S : Set X) :
    IsClosedNear S T.1 :=
  ⟨univ, isOpen_univ, subset_univ S, isRelCocycleOn_univ_iff.2 (by
    rw [mem_singularCocycles_iff.1 T.2]
    exact isVanishingOn_zero _ _)⟩

/-- The cocycle pulled back by a map which misses its support is zero. -/
theorem transport_eq_zero_of_disjoint {W : Type 1} [TopologicalSpace W] {k : ℕ} {S : Set X}
    {T : singularCochain X ℂ k} (hT : IsRelCocycleOn S univ T) {f : C(W, X)} (hf : ∀ w, f w ∉ S) :
    singularCochainTransport ℂ f k T = 0 :=
  isVanishingOn_univ_iff.1
    ((isVanishingOn_transport f hT.1).mono fun w _ => ⟨mem_univ _, hf w⟩)

/-- **A cover injective off finitely many points** detects the null cocycles of degree two near
the part of a compact set it covers. -/
theorem isNullNear_inter_range [T2Space X] {W : Type 1} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] (π : C(W, X)) {F T : Set X} (hF : IsCompact F) (hT : T.Finite)
    (hπT : (π ⁻¹' T).Finite) (hinj : ∀ w w', π w ∈ F \ T → π w' = π w → w' = w)
    (hX : ∀ x : X, IsAcyclicAt x) (hW : ∀ w : W, IsAcyclicAt w) {c : singularCochain X ℂ 2}
    (hc : IsClosedNear F c) (h : IsNullNear (π ⁻¹' F) (singularCochainTransport ℂ π 2 c)) :
    IsNullNear (F ∩ range π) c := by
  let _ : MulAction PUnit.{1} W :=
    { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul PUnit.{1} W := ⟨fun _ => continuous_id⟩
  exact isNullNear_of_pullback_of_orbits_off (A := PUnit.{1}) π (fun _ _ => rfl)
    (hF.inter_right (isCompact_range π.continuous).isClosed) hT.isClosed (fun x hx => hx.1.2)
    (fun w w' hw hww' => ⟨1, (hinj w w' ⟨hw.1.1, hw.2⟩ hww').symm⟩) (fun x _ => hX x) hW
    (isExactNear_of_finite (hπT.subset (preimage_mono inter_subset_right)) hW le_rfl)
    (hc.mono inter_subset_left)
    ((isExactNear_of_finite (hT.subset inter_subset_right) hX one_le_two).isNullNear
      (hc.mono (inter_subset_left.trans inter_subset_left)))
    (h.mono (preimage_mono inter_subset_left))

/-- **The tube**, for the slices at the points of the second factor. -/
theorem isNullNear_prod_singleton_right {Q : Type 1} [TopologicalSpace Q] {q : Q}
    (hq : IsLocallyContractibleAt q) {F : Set X} (hF : IsCompact F) {j : ℕ}
    {u : singularCochain (X × Q) ℂ j} (hu : IsClosedNear (F ×ˢ {q}) u)
    (h : IsNullNear F (singularCochainTransport ℂ (slice q) j u)) :
    IsNullNear (F ×ˢ {q}) u := by
  let sw : C(X × Q, Q × X) := ContinuousMap.prodSwap
  let ws : C(Q × X, X × Q) := ContinuousMap.prodSwap
  have := (isNullNear_prod_singleton hq hF ((hu.transport ws).mono fun z hz => ⟨hz.2, hz.1⟩)
    (by rwa [singularCochainTransport_comp])).transport sw
  rw [singularCochainTransport_comp, show ws.comp sw = ContinuousMap.id (X × Q) from
    ContinuousMap.ext fun _ => rfl, singularCochainTransport_id] at this
  exact this.mono fun z hz => ⟨hz.2, hz.1⟩

end Germs

variable {M : ModuliIntersectionData.{1}} {g g' g₁ g₂ n n₁ n₂ : ℕ}

/-- Gluing with a new point on the first curve meets finitely many points finitely often. -/
theorem finite_preimage_glueSepLeft (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) {T : Set (M.space g (n + 1))} (hT : T.Finite) :
    (glueSepLeft M h h' ⁻¹' T).Finite := by
  obtain ⟨e, he⟩ := exists_isGluingHomeomorph M hM
  refine hT.preimage' fun x _ => ?_
  refine ((he.finite_fibre_glueSep h (show n₁ + 1 + n₂ = n + 1 by omega)
    ((M.relabel (g := g) (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last n))).hom x)).preimage
    (f := fun w : M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1) =>
      ((M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom w.1, w.2))
    (Injective.injOn fun a b hab => ?_)).subset fun w (hw : glueSepLeft M h h' w = x) => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
    refine Prod.ext ?_ h₂
    have := congrArg
      (M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom h₁
    rwa [relabel_relabel, relabel_relabel, Equiv.swap_mul_self, relabel_one_apply,
      relabel_one_apply] at this
  · show M.glueSep (n₁ := n₁ + 1) h _ _ = _
    rw [← hw]
    show _ = (M.relabel (g := g) _).hom ((M.relabel (g := g) _).hom _)
    rw [relabel_relabel, mul_inv_cancel, relabel_one_apply]
    rfl

/-- Gluing with a new point on the second curve meets finitely many points finitely often. -/
theorem finite_preimage_glueSepRight (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) {T : Set (M.space g (n + 1))} (hT : T.Finite) :
    (glueSepRight M h h' ⁻¹' T).Finite := by
  obtain ⟨e, he⟩ := exists_isGluingHomeomorph M hM
  refine hT.preimage' fun x _ => ?_
  refine ((he.finite_fibre_glueSep h (show n₁ + (n₂ + 1) = n + 1 by omega) x).preimage
    (f := fun w : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2) =>
      (w.1, (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom w.2))
    (Injective.injOn fun a b hab => ?_)).subset fun w (hw : glueSepRight M h h' w = x) => hw
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
  refine Prod.ext h₁ ?_
  have := congrArg
    (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom h₂
  rwa [relabel_relabel, relabel_relabel, Equiv.swap_mul_self, relabel_one_apply,
    relabel_one_apply] at this

/-- Gluing with a new point meets finitely many points finitely often. -/
theorem finite_preimage_glueNonsepNew (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    {T : Set (M.space g (n + 1))} (hT : T.Finite) : (glueNonsepNew M h ⁻¹' T).Finite := by
  obtain ⟨e, he⟩ := exists_isGluingHomeomorph M hM
  refine hT.preimage' fun x _ => ((he.finite_fibre_glueNonsep h x).preimage
    (f := (M.relabel (g := g')
      (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))).hom)
    (Injective.injOn (LeftInverse.injective (g := (M.relabel (g := g')
      (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))⁻¹).hom) fun u => by
        rw [relabel_relabel, inv_mul_cancel, relabel_one_apply]))).subset fun w hw => hw

/-- **One class spans over a non-separating node**: near the fibre over the gluing of a smooth
curve a cocycle of degree two is, up to a null one, a multiple of a cocycle whose pull-back to
the curves with the further point pushes forward to one. -/
theorem exists_isNullNear_sub_smul_glueNonsep (hM : M.IsDeligneMumford) (hR : RelabelFacts M)
    (h : g' + 1 = g) (hs : 2 < 2 * g + n) (hs' : 2 < 2 * g' + (n + 2))
    (hd : 3 * g' + (n + 2) - 3 ≠ 0) {p : M.space g' (n + 2)}
    (hp : p ∉ M.toModularGluingData.boundary g' (n + 2))
    {T : singularCocyclesB ℂ (M.space g (n + 1)) ℂ 2}
    (hT : IsPushforward (M.forget hs') (M.integral g' (n + 3)) (M.integral g' (n + 2))
      (ComplexCohomology.pullback (glueNonsepNew M h)
        (ComplexCohomology.of 2 (Submodule.Quotient.mk T))) 1)
    {w : singularCochain (M.space g (n + 1)) ℂ 2}
    (hw : IsClosedNear (M.forget hs ⁻¹' {M.glueNonsep (n := n) h p}) w) :
    ∃ r : ℂ, IsNullNear (M.forget hs ⁻¹' {M.glueNonsep (n := n) h p}) (w - r • T.1) := by
  obtain ⟨hTY, hKY, wY, cY, hY, hiY⟩ := exists_isOrbifoldAtlas_space hM hs' hd
  obtain ⟨hTW, hKW, wW, cW, hW, -⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g') (n := n + 3) (by omega) (by omega)
  obtain ⟨hTX, hKX, wX, cX, hX, -⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g) (n := n + 1) (by omega) (by omega)
  obtain ⟨e₀, -⟩ := id hM
  have := StableMappingClass.Moduli.t2Space g n
  have := (e₀ g n).symm.t2Space
  set q := glueNonsepNew M (n := n) h
  set F := M.forget hs ⁻¹' {M.glueNonsep (n := n) h p} with hFdef
  set s := Equiv.swap (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
  set s₀ := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  set ρ := (M.relabel (g := g') s).hom
  set c := Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
  have hswap : ∀ u, M.glueNonsep (n := n + 1) h ((M.relabel (g := g')
      (Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))).hom u) =
        M.glueNonsep (n := n + 1) h u := fun u =>
    congrArg (fun f => TopCat.Hom.hom f u) (M.glueNonsep_swap (n := n + 1) h)
  have hqρ : ∀ u, q (ρ u) = q u := fun u => by
    show M.glueNonsep (n := n + 1) h ((M.relabel (g := g') c).hom (ρ u)) =
      M.glueNonsep (n := n + 1) h ((M.relabel (g := g') c).hom u)
    rw [relabel_relabel, Equiv.mul_swap_eq_swap_mul, ← relabel_relabel,
      show c (Fin.last n).castSucc.castSucc = (Fin.last (n + 1)).castSucc from
        ((Equiv.symm_apply_eq _).1 (cycleIcc_symm_one n)).symm,
      show c (Fin.last (n + 1)).castSucc = Fin.last (n + 2) from
        ((Equiv.symm_apply_eq _).1 (cycleIcc_symm_two n)).symm]
    exact hswap _
  have hfρ : ∀ u, M.forget hs' (ρ u) = (M.relabel (g := g') s₀).hom (M.forget hs' u) := fun u => by
    rw [← forget_relabel_apply M hR hs', show extendPerm s₀ = s from extendPerm_swap _ _]
  have hq : ∀ u, M.forget hs (q u) = M.glueNonsep (n := n) h (M.forget hs' u) := fun u =>
    DFunLike.congr_fun (forget_comp_glueNonsepNew M hM h hs hs') u
  set A := M.forget hs' ⁻¹' {p}
  set B := M.forget hs' ⁻¹' {(M.relabel (g := g') s₀).hom p}
  have hAF : A ⊆ q ⁻¹' F := fun u (hu : M.forget hs' u = p) => by
    show M.forget hs (q u) = _
    rw [hq, hu]
  have hinv : ∀ u, (M.relabel (g := g') s₀).hom ((M.relabel (g := g') s₀).hom u) = u := fun u => by
    rw [relabel_relabel, Equiv.swap_mul_self, relabel_one_apply]
  have hBA : B ⊆ ρ ⁻¹' A := fun u (hu : M.forget hs' u = _) => by
    show M.forget hs' (ρ u) = p
    rw [hfρ, hu, hinv]
  have hBF : B ⊆ q ⁻¹' F := fun u hu => by
    show q u ∈ F
    rw [← hqρ]
    exact hAF (hBA hu)
  have hFAB : q ⁻¹' F ⊆ A ∪ B := fun u hu =>
    forget_eq_of_forget_glueNonsepNew hM h hs hs' hp (w := u) hu
  -- the coefficient
  let T' : singularCocyclesB ℂ (M.space g' (n + 3)) ℂ 2 := singularCocycleMap ℂ ℂ 2 q T
  have hT' : IsPushforward (M.forget hs') (M.integral g' (n + 3)) hY.integral
      (ComplexCohomology.of 2 (Submodule.Quotient.mk T')) ((1 : ℂ) • 1) := by
    rw [one_smul, ← hiY]
    rwa [pullback_of_mk] at hT
  obtain ⟨r, hr⟩ := exists_isNullNear_sub_smul hM hs' hp ((hw.transport q).mono hAF)
    (isClosedNear_cocycle T' _) (not_isNullNear_preimage hY hd one_ne_zero hT' p)
  refine ⟨r, ?_⟩
  have hc : IsClosedNear F (w - r • T.1) := hw.sub (isClosedNear_cocycle (r • T) F)
  have hA : IsNullNear A (singularCochainTransport ℂ q 2 (w - r • T.1)) := by
    rw [map_sub, map_smul]
    exact hr
  have hB : IsNullNear B (singularCochainTransport ℂ q 2 (w - r • T.1)) := by
    have := hA.transport ρ
    rw [singularCochainTransport_comp, show q.comp ρ = q from ContinuousMap.ext hqρ] at this
    exact this.mono hBA
  have hAc : IsCompact A := (isClosed_singleton.preimage (M.forget hs').continuous).isCompact
  have hBc : IsCompact B := (isClosed_singleton.preimage (M.forget hs').continuous).isCompact
  have hAB : IsNullNear (A ∪ B) (singularCochainTransport ℂ q 2 (w - r • T.1)) := by
    by_cases hps : (M.relabel (g := g') s₀).hom p = p
    · rw [show B = A by simp only [A, B, hps], union_self]
      exact hA
    refine IsNullNear.union hAc hBc ((hc.transport q).mono (union_subset hAF hBF)) hA hB
      (isExtendableFrom_of_isNullNear fun v _ => ?_)
    rw [show A ∩ B = ∅ from eq_empty_of_forall_notMem fun u hu => hps (hu.2.symm.trans hu.1)]
    exact isNullNear_empty v
  -- descent
  obtain ⟨S, hS, hcov, hfib⟩ := exists_finite_glueNonsepNew_cover hM h hs hp
  let G : Subgroup (Equiv.Perm (Fin (n + 3))) := Subgroup.zpowers s
  have := Fintype.ofFinite G
  let _ : MulAction G (M.space g' (n + 3)) :=
    { smul := fun σ u => (M.relabel (g := g') σ.1).hom u
      one_smul := fun u => relabel_one_apply u
      mul_smul := fun σ τ u => (relabel_relabel σ.1 τ.1 u).symm }
  have : ContinuousConstSMul G (M.space g' (n + 3)) :=
    ⟨fun σ => (M.relabel (g := g') σ.1).hom.continuous⟩
  have hπA : ∀ (σ : G) u, q (σ • u) = q u := by
    rintro ⟨σ, hσ⟩
    show ∀ u, q ((M.relabel (g := g') σ).hom u) = q u
    change σ ∈ Subgroup.zpowers s at hσ
    rw [Subgroup.zpowers_eq_closure] at hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx => obtain rfl := mem_singleton_iff.1 hx; exact hqρ
    | one => exact fun u => by rw [relabel_one_apply]
    | mul x y _ _ hx hy => exact fun u => by rw [← relabel_relabel, hx, hy]
    | inv x _ hx => exact fun u => by rw [← hx, relabel_relabel, mul_inv_cancel, relabel_one_apply]
  refine isNullNear_of_pullback_of_orbits_off q hπA
    (isClosed_singleton.preimage (M.forget hs).continuous).isCompact hS.isClosed hcov
    (fun u u' hu huu' => ?_) (fun x _ => isAcyclicAt_of_isOrbifoldAtlas hX x)
    (isAcyclicAt_of_isOrbifoldAtlas hW)
    (isExactNear_of_finite ((finite_preimage_glueNonsepNew hM h hS).subset
      (preimage_mono inter_subset_right)) (isAcyclicAt_of_isOrbifoldAtlas hW) le_rfl) hc
    ((isExactNear_of_finite (hS.subset inter_subset_right) (isAcyclicAt_of_isOrbifoldAtlas hX)
      one_le_two).isNullNear (hc.mono inter_subset_left)) (hAB.mono hFAB)
  rcases hfib u u' hu huu' with rfl | rfl
  · exact ⟨1, one_smul _ _⟩
  · exact ⟨⟨s, Subgroup.mem_zpowers s⟩, rfl⟩

/-- **Two classes span over a separating node**: near the fibre over the gluing of smooth curves a
cocycle of degree two is, up to a null one, a combination of two cocycles, each pulled back from
the curves of its side, where its class pushes forward to one, and zero on the other side. -/
theorem exists_isNullNear_sub_smul_glueSep (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (hn₁ : n₁ ≠ 0) (hs : 2 < 2 * g + n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) (hd₁ : 3 * g₁ + (n₁ + 1) - 3 ≠ 0)
    (hd₂ : 3 * g₂ + (n₂ + 1) - 3 ≠ 0) {p : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)}
    (hp₁ : p.1 ∉ M.toModularGluingData.boundary g₁ (n₁ + 1))
    (hp₂ : p.2 ∉ M.toModularGluingData.boundary g₂ (n₂ + 1))
    {T₁ T₂ : singularCocyclesB ℂ (M.space g (n + 1)) ℂ 2}
    {D₁ : ComplexCohomology (M.space g₁ (n₁ + 2))} {D₂ : ComplexCohomology (M.space g₂ (n₂ + 2))}
    (e₁ : ComplexCohomology.pullback (glueSepLeft M h h')
      (ComplexCohomology.of 2 (Submodule.Quotient.mk T₁)) =
        ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 2)))
          D₁)
    (f₁ : IsPushforward (M.forget hs₁) (M.integral g₁ (n₁ + 2)) (M.integral g₁ (n₁ + 1)) D₁ 1)
    (z₁ : singularCochainTransport ℂ (glueSepRight M h h') 2 T₁.1 = 0)
    (e₂ : ComplexCohomology.pullback (glueSepRight M h h')
      (ComplexCohomology.of 2 (Submodule.Quotient.mk T₂)) =
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2), M.space g₂ (n₂ + 2)))
          D₂)
    (f₂ : IsPushforward (M.forget hs₂) (M.integral g₂ (n₂ + 2)) (M.integral g₂ (n₂ + 1)) D₂ 1)
    (z₂ : singularCochainTransport ℂ (glueSepLeft M h h') 2 T₂.1 = 0)
    {w : singularCochain (M.space g (n + 1)) ℂ 2}
    (hw : IsClosedNear (M.forget hs ⁻¹' {M.glueSep h h' p}) w) :
    ∃ r₁ r₂ : ℂ, IsNullNear (M.forget hs ⁻¹' {M.glueSep h h' p})
      (w - r₁ • T₁.1 - r₂ • T₂.1) := by
  have hn : n ≠ 0 := by omega
  obtain ⟨hTX, hKX, wX, cX, hX, -⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g) (n := n + 1) (by omega) (by omega)
  obtain ⟨hTY₁, hKY₁, wY₁, cY₁, hY₁, hiY₁⟩ := exists_isOrbifoldAtlas_space hM hs₁ hd₁
  obtain ⟨hTY₂, hKY₂, wY₂, cY₂, hY₂, hiY₂⟩ := exists_isOrbifoldAtlas_space hM hs₂ hd₂
  obtain ⟨hTU₁, hKU₁, wU₁, cU₁, hU₁, -⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g₁) (n := n₁ + 2) (by omega) (by omega)
  obtain ⟨hTU₂, hKU₂, wU₂, cU₂, hU₂, -⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g₂) (n := n₂ + 2) (by omega) (by omega)
  obtain ⟨e₀, -⟩ := id hM
  have := StableMappingClass.Moduli.t2Space g n
  have := (e₀ g n).symm.t2Space
  set L := glueSepLeft M h h'
  set R := glueSepRight M h h'
  set F := M.forget hs ⁻¹' {M.glueSep h h' p}
  set A₁ := M.forget hs₁ ⁻¹' {p.1}
  set A₂ := M.forget hs₂ ⁻¹' {p.2}
  have hL : ∀ u, M.forget hs (L u) = M.glueSep h h' (M.forget hs₁ u.1, u.2) := fun u =>
    DFunLike.congr_fun (forget_comp_glueSepLeft M hM h h' hs hs₁) u
  have hR : ∀ u, M.forget hs (R u) = M.glueSep h h' (u.1, M.forget hs₂ u.2) := fun u =>
    DFunLike.congr_fun (forget_comp_glueSepRight M hM h h' hs hs₂) u
  have hLF : L ⁻¹' F = A₁ ×ˢ {p.2} := Set.ext fun u => by
    refine ⟨fun hu => ?_, fun ⟨(h₁ : M.forget hs₁ u.1 = p.1), (h₂ : u.2 = p.2)⟩ => ?_⟩
    · obtain ⟨h₁, h₂⟩ :=
        Prod.ext_iff.1 (forget_eq_of_forget_glueSepLeft hM h h' hn hs hs₁ hp₁ hp₂ (w := u) hu)
      exact ⟨h₁, h₂⟩
    · show M.forget hs (L u) = _
      rw [hL, h₁, h₂]
  have hRF : R ⁻¹' F = {p.1} ×ˢ A₂ := Set.ext fun u => by
    refine ⟨fun hu => ?_, fun ⟨(h₁ : u.1 = p.1), (h₂ : M.forget hs₂ u.2 = p.2)⟩ => ?_⟩
    · obtain ⟨h₁, h₂⟩ :=
        Prod.ext_iff.1 (forget_eq_of_forget_glueSepRight hM h h' hn hs hs₂ hp₁ hp₂ (w := u) hu)
      exact ⟨h₁, h₂⟩
    · show M.forget hs (R u) = _
      rw [hR, h₁, h₂]
  let jL : C(M.space g₁ (n₁ + 2), M.space g (n + 1)) := L.comp (slice p.2)
  let jR : C(M.space g₂ (n₂ + 2), M.space g (n + 1)) := R.comp (sliceAt p.1)
  have hjL : A₁ ⊆ jL ⁻¹' F := fun u hu => hLF.superset (show (u, p.2) ∈ A₁ ×ˢ {p.2} from ⟨hu, rfl⟩)
  have hjR : A₂ ⊆ jR ⁻¹' F := fun u hu => hRF.superset (show (p.1, u) ∈ {p.1} ×ˢ A₂ from ⟨rfl, hu⟩)
  -- the coefficients
  let U₁ : singularCocyclesB ℂ (M.space g₁ (n₁ + 2)) ℂ 2 := singularCocycleMap ℂ ℂ 2 jL T₁
  let U₂ : singularCocyclesB ℂ (M.space g₂ (n₂ + 2)) ℂ 2 := singularCocycleMap ℂ ℂ 2 jR T₂
  have hV₁ : IsPushforward (M.forget hs₁) (M.integral g₁ (n₁ + 2)) hY₁.integral
      (ComplexCohomology.of 2 (Submodule.Quotient.mk U₁)) ((1 : ℂ) • 1) := by
    rw [one_smul, ← hiY₁, ← pullback_of_mk, ← singularCohomologyRingMap_map, e₁,
      singularCohomologyRingMap_map,
      show ContinuousMap.fst.comp (slice p.2) = ContinuousMap.id (M.space g₁ (n₁ + 2)) from rfl,
      singularCohomologyRingMap_id]
    exact f₁
  have hV₂ : IsPushforward (M.forget hs₂) (M.integral g₂ (n₂ + 2)) hY₂.integral
      (ComplexCohomology.of 2 (Submodule.Quotient.mk U₂)) ((1 : ℂ) • 1) := by
    rw [one_smul, ← hiY₂, ← pullback_of_mk, ← singularCohomologyRingMap_map, e₂,
      singularCohomologyRingMap_map,
      show ContinuousMap.snd.comp (sliceAt p.1) = ContinuousMap.id (M.space g₂ (n₂ + 2)) from rfl,
      singularCohomologyRingMap_id]
    exact f₂
  obtain ⟨r₁, hr₁⟩ := exists_isNullNear_sub_smul hM hs₁ hp₁ ((hw.transport jL).mono hjL)
    (isClosedNear_cocycle U₁ _) (not_isNullNear_preimage hY₁ hd₁ one_ne_zero hV₁ p.1)
  obtain ⟨r₂, hr₂⟩ := exists_isNullNear_sub_smul hM hs₂ hp₂ ((hw.transport jR).mono hjR)
    (isClosedNear_cocycle U₂ _) (not_isNullNear_preimage hY₂ hd₂ one_ne_zero hV₂ p.2)
  refine ⟨r₁, r₂, ?_⟩
  set v := w - r₁ • T₁.1 - r₂ • T₂.1
  have hv : IsClosedNear F v :=
    (hw.sub (isClosedNear_cocycle (r₁ • T₁) F)).sub (isClosedNear_cocycle (r₂ • T₂) F)
  have hvL : IsNullNear (L ⁻¹' F) (singularCochainTransport ℂ L 2 v) := by
    rw [hLF]
    refine isNullNear_prod_singleton_right (isLocallyContractibleAt_of_isOrbifoldAtlas hY₂ _)
      (isClosed_singleton.preimage (M.forget hs₁).continuous).isCompact
      (hLF ▸ hv.transport L) ?_
    simp only [v, map_sub, map_smul, z₂, smul_zero, sub_zero,
      singularCochainTransport_comp]
    exact hr₁
  have hvR : IsNullNear (R ⁻¹' F) (singularCochainTransport ℂ R 2 v) := by
    rw [hRF]
    refine isNullNear_prod_singleton (isLocallyContractibleAt_of_isOrbifoldAtlas hY₁ _)
      (isClosed_singleton.preimage (M.forget hs₂).continuous).isCompact
      (hRF ▸ hv.transport R) ?_
    simp only [v, map_sub, map_smul, z₁, smul_zero, sub_zero,
      singularCochainTransport_comp]
    exact hr₂
  -- descent on each side
  obtain ⟨S, hS, hcov, hinjL, hinjR, hdisj⟩ :=
    exists_finite_glueSep_cover hM h h' hn₁ hs hp₁ hp₂
  have hF : IsCompact F := (isClosed_singleton.preimage (M.forget hs).continuous).isCompact
  have hXa := isAcyclicAt_of_isOrbifoldAtlas hX
  have hWL : ∀ u : M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1), IsAcyclicAt u := fun u =>
    ((isLocallyContractibleAt_of_isOrbifoldAtlas hU₁ u.1).prod
      (isLocallyContractibleAt_of_isOrbifoldAtlas hY₂ u.2)).isAcyclicAt
  have hWR : ∀ u : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2), IsAcyclicAt u := fun u =>
    ((isLocallyContractibleAt_of_isOrbifoldAtlas hY₁ u.1).prod
      (isLocallyContractibleAt_of_isOrbifoldAtlas hU₂ u.2)).isAcyclicAt
  have hnL := isNullNear_inter_range L hF hS (finite_preimage_glueSepLeft hM h h' hS) hinjL hXa
    hWL hv hvL
  have hnR := isNullNear_inter_range R hF hS (finite_preimage_glueSepRight hM h h' hS) hinjR hXa
    hWR hv hvR
  have hcL : IsCompact (F ∩ range L) := hF.inter_right (isCompact_range L.continuous).isClosed
  have hcR : IsCompact (F ∩ range R) := hF.inter_right (isCompact_range R.continuous).isClosed
  have hext : ∀ {A B : Set (M.space g (n + 1))}, B.Finite → IsExtendableFrom A B 1 := fun hB =>
    isExtendableFrom_of_isNullNear fun u hu =>
      (isExactNear_of_finite hB hXa le_rfl).isNullNear hu
  have hS' : (F ∩ S).Finite := hS.subset inter_subset_right
  have hsub : F ⊆ (F ∩ range L ∪ F ∩ range R) ∪ (F ∩ S) := fun x hx => by
    by_cases hxS : x ∈ S
    · exact .inr ⟨hx, hxS⟩
    · exact .inl ((hcov ⟨hx, hxS⟩).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩)
  refine (IsNullNear.union (hcL.union hcR) hS'.isCompact
    (hv.mono (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left))
    ?_ ((isExactNear_of_finite hS' hXa one_le_two).isNullNear (hv.mono inter_subset_left))
    (hext (hS'.subset inter_subset_right))).mono hsub
  refine IsNullNear.union hcL hcR (hv.mono (union_subset inter_subset_left inter_subset_left))
    hnL hnR (hext (hS.subset fun x hx => ?_))
  exact by_contra fun hxS => hdisj x ⟨hx.1.1, hxS⟩ ⟨hx.1.2, hx.2.2⟩

end StableMappingClass.Recon
