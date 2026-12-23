/-
The lifts to the universal cover of a minimal level, on the boundary.
-/
import Canon.Lemmas.Covering.PreimageComponent
import Canon.Manifold3.ThurstonNorm.Proofs.CleanLevels.BoundarySheet
import Canon.Manifold3.ThurstonNorm.Proofs.CleanLevels.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryInjective

/-!
# Levels on the boundary of the universal cover

In the setting of `Manifold3.CleanLevels.isRetractOf_liftLevel` a component of the boundary of
the universal cover lies over the cylinder on one boundary circle of a sheet, which carries its
group injectively, so it is a plane. The level in the cylinder is one circle of degree one, so
the level meets the plane in one line, a retract of it.

## Main results

* `Manifold3.CleanLevels.injective_map_cylinder`
* `Manifold3.CleanLevels.isRetractOf_boundary_liftLevel`
-/

noncomputable section

open Set Function Topology Filter Surface
open scoped Real Manifold

universe u

namespace Manifold3.CleanLevels

/-- **The cylinder over a boundary circle is injective on fundamental groups**, and projects to
the circle by a homotopy equivalence. -/
theorem injective_map_cylinder {S : Type} [TopologicalSpace S] {g n : ℕ} (hS : IsOfType S g n 0)
    (hχ : 2 < 2 * g + n) {γ : C(Circle, S)} (hγi : Injective γ) (hγ : ∀ z, ¬ IsPlanarAt (γ z)) :
    ∃ w : C(↥{a : ℝ × S | a.2 ∈ range γ}, Circle), (∀ a, γ (w a) = a.1.2) ∧
      ∀ a, Bijective (FundamentalGroup.map w a) ∧ Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥{a : ℝ × S | a.2 ∈ range γ}, ℝ × S)) a) := by
  classical
  have := hS.t2Space
  have := hS.compactSpace
  obtain ⟨cS, hSi, hSb, -, -⟩ := hS.exists_boundary_circles_finrank_kernel
  obtain ⟨j, hj⟩ := exists_range_eq_of_injective hSi hγi fun z => (hSb _).1 (hγ z)
  have hn : 0 < n := j.pos
  have hM := hS.isTopologicalManifold
  have hbd : ∀ y, y ∈ Canon.manifoldBoundary 2 S ↔ ¬ IsPlanarAt y := fun y => by
    rw [← hM.boundary_eq_other, hS.topManifold_boundary_eq_setOf_not_isPlanarAt]
    rfl
  have hP := hM.toOther.isPi1Injective_manifoldBoundary_two fun x => by
    obtain ⟨e⟩ := hS.nonempty_mulEquiv_freeGroup hn x
    have : Nonempty (Fin (2 * g + n - 1)) := ⟨⟨0, by omega⟩⟩
    exact e.surjective.nontrivial
  have hγe : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγi).isEmbedding
  let w₀ : ↥(range γ) ≃ₜ Circle := hγe.toHomeomorph.symm
  have hw₀ : ∀ y : ↥(range γ), γ (w₀ y) = y.1 := fun y =>
    congrArg Subtype.val (hγe.toHomeomorph.apply_symm_apply y)
  -- the boundary retracts to the circle
  let V : Set ↥(Canon.manifoldBoundary 2 S) := Subtype.val ⁻¹' range γ
  have hV : IsClopen V := by
    refine ⟨(isCompact_range γ.continuous).isClosed.preimage continuous_subtype_val,
      isClosed_compl_iff.1 ?_⟩
    rw [show Vᶜ = Subtype.val ⁻¹' ⋃ i : {i // i ≠ j}, range (cS i.1) from Subset.antisymm
      (fun y hy => by
        obtain ⟨i, z, hz⟩ := (hSb _).1 ((hbd _).1 y.2)
        exact mem_iUnion.2 ⟨⟨i, fun h => hy (show y.1 ∈ range γ from hj ▸ h ▸ ⟨z, hz⟩)⟩, z, hz⟩)
      (fun y hy hyV => by
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 hy
        obtain ⟨z', hz'⟩ : y.1 ∈ range (cS j) := hj ▸ hyV
        exact i.2 (hSi _ _ _ _ (hz.trans hz'.symm)).1)]
    exact (isClosed_iUnion_of_finite fun i : {i // i ≠ j} =>
      (isCompact_range (cS i.1).continuous).isClosed).preimage continuous_subtype_val
  let ρ : ↥(Canon.manifoldBoundary 2 S) → Circle := fun y =>
    if h : y.1 ∈ range γ then w₀ ⟨y.1, h⟩ else 1
  have hρin : ∀ y : V, ρ y.1 = w₀ ⟨y.1.1, y.2⟩ := fun y => dif_pos y.2
  have hρ : Continuous ρ := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ V
    · refine (hV.2.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, hy⟩)).1 ?_
      rw [show ρ ∘ (Subtype.val : V → _) = fun v => w₀ ⟨v.1.1, v.2⟩ from funext hρin]
      exact (w₀.continuous.comp (by fun_prop)).continuousAt
    · exact (continuousAt_const (y := (1 : Circle))).congr
        (eventually_of_mem (hV.1.isOpen_compl.mem_nhds hy)
          fun v hv => show (1 : Circle) = ρ v from
            (dif_neg (c := v.1 ∈ range γ) (t := fun h => w₀ ⟨v.1, h⟩) (e := fun _ => 1) hv).symm)
  let Γ : Set (ℝ × S) := {a | a.2 ∈ range γ}
  have hmem : ∀ a : Γ, a.1.2 ∈ Canon.manifoldBoundary 2 S := fun a => by
    obtain ⟨z, hz⟩ := a.2
    exact (hbd _).2 (hz ▸ hγ z)
  let h : C(Γ, ↥(Canon.manifoldBoundary 2 S)) := ⟨fun a => ⟨a.1.2, hmem a⟩, by fun_prop⟩
  let w : C(Γ, Circle) := (⟨ρ, hρ⟩ : C(_, Circle)).comp h
  have hwa : ∀ a : Γ, γ (w a) = a.1.2 := fun a =>
    (congrArg γ (dif_pos (show (h a).1 ∈ range γ from a.2))).trans (hw₀ _)
  refine ⟨w, hwa, fun a => ?_⟩
  let E : ContinuousMap.HomotopyEquiv Γ Circle :=
    ⟨w, ⟨fun z => ⟨((0 : ℝ), γ z), ⟨z, rfl⟩⟩, by fun_prop⟩,
      ⟨{ toFun := fun u => ⟨((u.1 : ℝ) * u.2.1.1, u.2.1.2), u.2.2⟩
         continuous_toFun := by fun_prop
         map_zero_left := fun u => Subtype.ext (Prod.ext (by simp) (hwa u).symm)
         map_one_left := fun u => Subtype.ext (by simp) }⟩,
      ⟨{ toFun := fun u => u.2
         continuous_toFun := by fun_prop
         map_zero_left := fun z => (hγi (hwa _)).symm
         map_one_left := fun z => rfl }⟩⟩
  have hbij : Bijective (FundamentalGroup.map w a) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.map_bijective _ _
  refine ⟨hbij, fun u v huv => hbij.1 ?_⟩
  let ι : C(Γ, ℝ × S) := ⟨Subtype.val, continuous_subtype_val⟩
  let incl : C(↥(Canon.manifoldBoundary 2 S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  have k₁ : ∀ γ', FundamentalGroup.map incl (h a) (FundamentalGroup.map h a γ') =
      FundamentalGroup.map (ContinuousMap.snd : C(ℝ × S, S)) (ι a)
        (FundamentalGroup.map ι a γ') := fun γ' => by
    induction γ' using Path.Homotopic.Quotient.ind with | mk γ' => rfl
  have k₂ : ∀ γ', FundamentalGroup.map w a γ' = FundamentalGroup.map (⟨ρ, hρ⟩ : C(_, Circle))
      (h a) (FundamentalGroup.map h a γ') := fun γ' => by
    induction γ' using Path.Homotopic.Quotient.ind with | mk γ' => rfl
  rw [k₂, k₂, hP (h a) ((k₁ u).trans ((congrArg _ huv).trans (k₁ v).symm))]

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] {f : C(N, Circle)}
  {b₀ : Circle} {q : C(ℝ × ↥(f ⁻¹' {b₀}), N)} (hq : IsCoveringMap q)
  (hqf : ∀ a, f (q a) = b₀ * Circle.exp a.1) (hqi : ∀ s y y', q (s, y) = q (s, y') → y = y')
  (hqs : ∀ x s, f x = b₀ * Circle.exp s → ∃ y, q (s, y) = x)
  {d g n : ℕ} {X : Fin d → Set ↥(f ⁻¹' {b₀})} (hXo : ∀ i, IsOpen (X i))
  (hXd : Pairwise fun i j => Disjoint (X i) (X j)) (hXu : ⋃ i, X i = univ)
  (hXt : ∀ i, IsOfType (X i) g n 0)
  {h : C(N, Circle)} {L : C(N, ℝ)} (hL : ∀ x, h x = f x * Circle.exp (L x))
  {p : Circle} {U : Set Circle} (hU : IsOpen U) (hp : p ∈ U)
  {e : ↥(h ⁻¹' U) ≃ₜ ↥U × ↥(h ⁻¹' {p})} (he : ∀ x, ((e x).1 : Circle) = h x)
  {k : ℕ} {C : Fin k → Set ↥(h ⁻¹' {p})} {g' n' : Fin k → ℕ} (hCo : ∀ j, IsOpen (C j))
  (hCd : Pairwise fun i j => Disjoint (C i) (C j)) (hCu : ⋃ j, C j = univ)
  (hCt : ∀ j, IsOfType (C j) (g' j) (n' j) 0)
  (hsum : ∑ j, chiMinusOfType (g' j) (n' j) ≤ d * chiMinusOfType g n)

include hq hqf hqi hqs hXo hXd hXu hXt hL hU hp he hCo hCd hCu hCt hsum in
/-- **Without pieces of complexity zero, every component of the boundary of the universal cover
is a plane, and the lifted level meets it in one line, a retract of it.** -/
theorem isRetractOf_boundary_liftLevel [ChartedSpace (EuclideanHalfSpace 3) N]
    (hχ : 2 < 2 * g + n) (hclean : ∀ j, chiMinusOfType (g' j) (n' j) ≠ 0)
    {X' : Type u} [TopologicalSpace X'] [SimplyConnectedSpace X'] {π' : X' → N}
    (hπ : IsCoveringMap π') {Λ : C(X', ℝ)} (hΛ : ∀ x, h (π' x) = p * Circle.exp (Λ x))
    {t : ℝ} (ht : Circle.exp t = 1) {x₁ : X'} (hx₁ : π' x₁ ∈ (𝓡∂ 3).boundary N) :
    Nonempty (↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) ≃ₜ ℝ × ℝ) ∧
      SimplyConnectedSpace ↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) ∧
      Nonempty (↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ ∩ {x | Λ x = t}) ≃ₜ ℝ) ∧
      (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ ∩ {x | Λ x = t}).IsRetractOf
        (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) := by
  classical
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) N
  obtain ⟨i, Q, r₀, hQc, hQs, hQx, hr₀, hlev⟩ :=
    exists_sheet_liftLevel hq hqf hqs hXo hXd hXu hXt hL (by omega) hπ hΛ ht
  have := (hXt i).t2Space
  have hql : IsLocalHomeomorph fun a : ℝ × ↥(X i) => q (a.1, a.2.1) :=
    hq.isLocalHomeomorph.comp
      (IsOpenEmbedding.id.prodMap (hXo i).isOpenEmbedding_subtypeVal).isLocalHomeomorph
  have hB : ∀ x, π' x ∈ (𝓡∂ 3).boundary N ↔ ¬ IsPlanarAt (Q x).2 := fun x => by
    rw [← Canon.manifoldBoundary_eq_boundary, ← hQx x]
    exact not_congr (isPlanarAt_iff_of_isLocalHomeomorph
      (fun s : ℝ => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ s⟩) (hXt i) _ hql (Q x).1 (Q x).2).symm
  obtain ⟨cS, hSi, hSb, -, -⟩ := (hXt i).exists_boundary_circles_finrank_kernel
  obtain ⟨j, z₁, hz₁⟩ := (hSb _).1 ((hB x₁).1 hx₁)
  have hcSi : Injective (cS j) := fun z z' h => (hSi _ _ _ _ h).2
  have hcSn : ∀ z, ¬ IsPlanarAt (cS j z) := fun z => (hSb _).2 ⟨j, z, rfl⟩
  obtain ⟨δ, ψ, hδi, hδ, hδr, hψ⟩ := exists_circle_sheetLevel hq hqf hqi hqs hXo hXd hXu hXt hL
    hU hp he hCo hCd hCu hCt hsum hχ hclean hr₀ i hcSi hcSn
  obtain ⟨w, hw, hwΓ⟩ := injective_map_cylinder (hXt i) hχ hcSi hcSn
  let Γ : Set (ℝ × ↥(X i)) := {a | a.2 ∈ range (cS j)}
  let Bs : Set (ℝ × ↥(X i)) := range δ
  have hsub : Bs ⊆ Γ := fun a ha => (hδr.subset ha).2
  let ν : ℝ × Circle ≃ₜ Γ :=
    { toFun := fun v => ⟨(v.1, cS j v.2), ⟨v.2, rfl⟩⟩
      invFun := fun a => (a.1.1, w a)
      left_inv := fun v => Prod.ext rfl (hcSi (hw _))
      right_inv := fun a => Subtype.ext (Prod.ext rfl (hw a))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace Γ := ν.surjective.pathConnectedSpace ν.continuous
  have : LocallyPathConnectedSpace Γ := ν.symm.isOpenEmbedding.locallyPathConnectedSpace
  let Δ : Circle ≃ₜ Bs := (δ.continuous.isClosedEmbedding hδi).isEmbedding.toHomeomorph
  have : PathConnectedSpace Bs := Δ.surjective.pathConnectedSpace Δ.continuous
  -- the circle carries the group of the cylinder
  let ι : C(Bs, Γ) := ⟨inclusion hsub, continuous_inclusion hsub⟩
  have hι : ∀ b, Bijective (FundamentalGroup.map ι b) := fun b => by
    obtain ⟨z, rfl⟩ := Δ.surjective b
    have hΔ : Bijective (FundamentalGroup.map (Δ : C(Circle, Bs)) z) :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
        Δ.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _
    have heq : w.comp (ι.comp (Δ : C(Circle, Bs))) = ψ := ContinuousMap.ext fun z =>
      hcSi ((hw _).trans (hδ z))
    have hG : Bijective (FundamentalGroup.map (w.comp (ι.comp (Δ : C(Circle, Bs)))) z) := by
      rw [heq]; exact hψ z
    have key : ∀ γ', FundamentalGroup.map (w.comp (ι.comp (Δ : C(Circle, Bs)))) z γ' =
        FundamentalGroup.map w (ι (Δ z)) (FundamentalGroup.map ι (Δ z)
          (FundamentalGroup.map (Δ : C(Circle, Bs)) z γ')) := fun γ' => by
      induction γ' using Path.Homotopic.Quotient.ind with | mk γ' => rfl
    refine ⟨fun u v huv => ?_, fun y => ?_⟩
    · obtain ⟨u, rfl⟩ := hΔ.2 u
      obtain ⟨v, rfl⟩ := hΔ.2 v
      exact congrArg _ (hG.1 ((key u).trans ((congrArg _ huv).trans (key v).symm)))
    · obtain ⟨γ', hγ'⟩ := hG.2 (FundamentalGroup.map w (ι (Δ z)) y)
      exact ⟨_, (hwΓ (ι (Δ z))).1.1 ((key γ').symm.trans hγ')⟩
  have hinjB : ∀ b : Bs, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Bs, ℝ × ↥(X i))) b) := fun b u v huv => by
    have key : ∀ γ', FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Bs, ℝ × ↥(X i))) b γ' = FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(Γ, ℝ × ↥(X i))) (ι b)
          (FundamentalGroup.map ι b γ') := fun γ' => by
      induction γ' using Path.Homotopic.Quotient.ind with | mk γ' => rfl
    exact (hι b).1 ((hwΓ _).2 ((key u).symm.trans (huv.trans (key v))))
  have hid : ∀ a : Γ, Surjective (FundamentalGroup.map
      (⟨inclusion (subset_refl Γ), continuous_inclusion _⟩ : C(Γ, Γ)) a) := fun a y => ⟨y, by
    induction y using Path.Homotopic.Quotient.ind with | mk y => rfl⟩
  -- the component lies over the cylinder
  have hx₁Γ : Q x₁ ∈ Γ := ⟨z₁, hz₁⟩
  set K := connectedComponentIn (Q ⁻¹' Γ) x₁
  have hK : connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ = K := by
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx₁) fun x hx => ?_) (connectedComponentIn_mono _ fun x hx => ?_)
    · exact subset_range_of_isPreconnected hSi
        (isPreconnected_connectedComponentIn.image (fun x => (Q x).2) (by fun_prop))
        (fun y ⟨x', hx', hy⟩ => (hSb y).1 (hy ▸ (hB x').1
          (connectedComponentIn_subset (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ hx')))
        ⟨x₁, mem_connectedComponentIn hx₁, rfl⟩ (i := j) ⟨z₁, hz₁⟩ ⟨x, hx, rfl⟩
    · obtain ⟨z, hz⟩ := (hx : (Q x).2 ∈ range (cS j))
      exact (hB x).2 (hz ▸ hcSn z)
  rw [hK]
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have : SimplyConnectedSpace (ℝ × ℝ) := SimplyConnectedSpace.prod
  obtain ⟨e₂⟩ : Nonempty (↥K ≃ₜ ℝ × ℝ) := by
    obtain ⟨e⟩ := hQc.nonempty_homeomorph_component_inter_preimage (subset_refl Γ) hid
      (fun a => (hwΓ a).2) hx₁Γ (W := ℝ × ℝ) (θ := fun v => ν (Prod.map id Circle.exp v))
      ((IsCoveringMap.id.prodMap Circle.isCoveringMap_exp).homeomorph_comp ν)
      (ν.surjective.comp (surjective_id.prodMap Circle.exp_surjective))
    exact ⟨(Homeomorph.setCongr
      (inter_eq_left.2 (connectedComponentIn_subset (Q ⁻¹' Γ) x₁)).symm).trans e⟩
  have hS : K ∩ {x | Λ x = t} = K ∩ Q ⁻¹' Bs := by
    ext x
    refine and_congr_right fun hx => ?_
    show Λ x = t ↔ Q x ∈ range δ
    rw [hδr, hlev]
    exact ⟨fun h => ⟨h, connectedComponentIn_subset (Q ⁻¹' Γ) x₁ hx⟩, fun h => h.1⟩
  obtain ⟨e₁⟩ : Nonempty (↥(K ∩ {x | Λ x = t}) ≃ₜ ℝ) := by
    obtain ⟨e⟩ := hQc.nonempty_homeomorph_component_inter_preimage hsub (fun b => (hι b).2) hinjB
      hx₁Γ (θ := fun s => Δ (Circle.exp s)) (Circle.isCoveringMap_exp.homeomorph_comp Δ)
      (Δ.surjective.comp Circle.exp_surjective)
    exact ⟨(Homeomorph.setCongr hS).trans e⟩
  have hsc : SimplyConnectedSpace ↥K := e₂.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨⟨e₂⟩, hsc, ⟨e₁⟩, inter_subset_left, ?_⟩
  -- the retraction
  have hcl : IsClosedEmbedding (inclusion (inter_subset_left : K ∩ {x | Λ x = t} ⊆ K)) :=
    ⟨IsEmbedding.inclusion _, by
      rw [show range (inclusion (inter_subset_left : K ∩ {x | Λ x = t} ⊆ K)) =
          {x : K | Λ x.1 = t} from Subset.antisymm (range_subset_iff.2 fun x => x.2.2)
        fun x hx => ⟨⟨x.1, x.2, hx⟩, rfl⟩]
      exact isClosed_eq (by fun_prop) continuous_const⟩
  obtain ⟨g₀, hg₀⟩ := (e₁ : C(↥(K ∩ {x | Λ x = t}), ℝ)).exists_extension'
    (e₂.isClosedEmbedding.comp hcl)
  let r : X' → X' := fun x => if hx : x ∈ K then (e₁.symm (g₀ (e₂ ⟨x, hx⟩))).1 else x
  have hr : K.domRestrict r = fun x => (e₁.symm (g₀ (e₂ x))).1 :=
    funext fun x => dif_pos x.2
  refine ⟨r, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, hr]
    fun_prop
  · show r x ∈ _
    rw [show r x = _ from dif_pos hx]
    exact (e₁.symm _).2
  · rw [show r x = _ from dif_pos hx.1]
    have := congrFun hg₀ ⟨x, hx⟩
    exact congrArg Subtype.val ((congrArg e₁.symm this).trans (e₁.symm_apply_apply _))

end Manifold3.CleanLevels

end
