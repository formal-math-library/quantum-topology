/-
The twisted cocycles of the homology classes of a covering of a four-manifold.
-/
import Canon.Lemmas.TopologicalTheories.Rho.ComplexCochain
import Canon.Lemmas.TopologicalTheories.Rho.Solution.FundamentalValue
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Interior
import Canon.Lemmas.TopologicalTheories.Rho.TwistedTransfer
import Canon.Lemmas.Knot.Solvable.InteriorCovering
import Canon.Lemmas.MixedLemmas.HalfSolvable.CycleDual
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.Transfer
import Canon.Lemmas.TopManifold.SphereProductHomology

/-!
# Twisted cocycles from the classes of a covering

Let `W` be a compact oriented four-manifold with boundary, `p : E → W` a regular covering and `a` a
system of coefficients on `W` that is trivial on the loops of `E`.  A class of degree two of `E` has
a dual cocycle with compact support in the interior, and the twisted transfer of this cocycle is a
twisted cocycle of `W` relative to the boundary.  The twisted product of two such cocycles on the
relative fundamental cycle is, up to a factor that depends on the cycle only, the sum of the
intersection numbers of the first class with the translates of the second.

## Main results

* `FarTopology.Rho.exists_twistedCocycles`: the cocycles, their products and their augmentations.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology CassonGordon
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopManifold.IsRhoInvariant MixedLemmas SingularHomology
open Finsupp (linearCombination)

noncomputable section

/-- Two cocycles with compact support and the same cup pairings have the same values on cycles. -/
theorem AlgebraicTopology.Oriented.linearCombination_eq_of_forall_cupPairing {M : Type}
    [TopologicalSpace M] [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop}
    (hO : IsOrientation O) (hn : n ≠ 0) {j q : ℕ} (hjq : j + q = n) {φ φ' : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCocycles univ q) (hφ' : φ' ∈ compactSupportCocycles univ q)
    (h : ∀ ψ, singularCoboundary ℚ M ℚ j ψ = 0 → cupPairing O univ ψ φ = cupPairing O univ ψ φ')
    {b : singularChain M q} (hb : singularChainBoundary M q b = 0) :
    linearCombination ℤ φ b = linearCombination ℤ φ' b := by
  let l : singularCochain M ℚ q →ₗ[ℚ] ℚ :=
    { toFun := fun φ => linearCombination ℤ φ b
      map_add' := fun φ φ' => linearCombination_add_cochain φ φ' b
      map_smul' := fun r φ => linearCombination_smul_cochain r φ b }
  obtain ⟨ψ, hψ, hψl⟩ := (isPoincareDualityOn_univ hO hn).exists_cupPairing_eq hjq l
    fun η hη => by
      cases q with
      | zero => rw [mem_compactSupportCoboundaries_zero.1 hη]; exact zero_mem _
      | succ m =>
        obtain ⟨γ, -, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hη
        exact (linearCombination_singularCoboundary_eq m γ b).trans (by rw [hb, map_zero])
  exact (hψl φ hφ).symm.trans ((h ψ (by rwa [cocyclesOn_univ] at hψ)).trans (hψl φ' hφ'))

/-- The transfer of a cochain to an open subset, seen on this subset. -/
theorem CassonGordon.singularCochainMap_liftSum {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] {G : Type*} [AddGroup G] [AddAction G E] {U : Set X} {p : E → ↥U}
    (hp : IsAddQuotientCoveringMap p G) {n : ℕ} (K : Set E) (φ : singularCochain E ℚ n) :
    singularCochainMap ℚ ℚ n ⟨Subtype.val, continuous_subtype_val⟩ (liftSum hp K φ) =
      liftSum (HalfSolvable.isAddQuotientCoveringMap_univ hp) K φ := by
  refine funext fun σ =>
    finsum_mem_congr (Set.ext fun s => and_congr_left fun _ => ?_) fun _ _ => rfl
  exact (singularSimplexMap_injective n (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))
    Subtype.val_injective).eq_iff (a := singularSimplexMap n (coverProj
      (HalfSolvable.isAddQuotientCoveringMap_univ hp)) s)

namespace FarTopology.Rho

section Transfer

variable {W E : Type} [TopologicalSpace W] [T2Space W] [TopologicalSpace E] [T2Space E] {G : Type*}
  [AddGroup G] [AddAction G E] {p : E → ↥(manifoldInterior 4 W)}
  (hp : IsAddQuotientCoveringMap p G) {Γ : Type} [Group Γ] {a : singularCochain W Γ 1} {u : E → Γ}
  {v : G → Γ} {O : singularChain ↥(manifoldInterior 4 W) 4 → ↥(manifoldInterior 4 W) → Prop}
  {z : singularChain W 4}

/-- **The twisted transfer to a four-manifold** of the cocycles with compact support on a covering
of its interior, with the products and the augmentations. -/
theorem exists_twistedTransferMap [PathConnectedSpace ↥(manifoldInterior 4 W)]
    (hU : IsOpen (manifoldInterior 4 W)) (hO : IsOrientation O) (hz : IsRelativeFundamentalCycle z)
    (ha : IsGroupCocycle a)
    (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌, a (singularSimplexMap 1 (coverProj hp) e) =
      u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
    (hv : ∀ g e, (u (g +ᵥ e))⁻¹ * u e = v g) :
    ∃ (T : compactSupportCocycles (univ : Set E) 2 → equivariantCocycles a (boundary 4 W))
      (t : compactSupportCocycles (univ : Set E) 2 → singularCochain W ℚ 2) (r : ℚ), r ≠ 0 ∧
      (∀ φ φ', (Function.support fun g => Oriented.cupPairing
          (pullbackOrientation ⟨p, hp.continuous⟩ O) univ
          (singularCochainMap ℚ ℚ 2 (translate hp g) φ.1) φ'.1).Finite ∧
        cupValue a 2 2 4 z (T φ).1 (T φ').1 = r • ∑ᶠ g, MonoidAlgebra.single (v g)
          ((Oriented.cupPairing (pullbackOrientation ⟨p, hp.continuous⟩ O) univ
            (singularCochainMap ℚ ℚ 2 (translate hp g) φ.1) φ'.1 : ℚ) : ℂ)) ∧
      ∀ φ, singularCoboundary ℚ W ℚ 2 (t φ) = 0 ∧
        (∃ K, IsCompact K ∧ K ⊆ manifoldInterior 4 W ∧ IsVanishingOn (t φ) Kᶜ) ∧
        (∃ η : singularCochain W ℂ 1, IsVanishingOn η (boundary 4 W) ∧
          singularCoboundary ℂ W ℂ 1 η =
            (fun σ => MonoidAlgebra.lift ℂ ℂ Γ 1 ((T φ).1 σ)) - complexCochain (t φ)) ∧
        ∀ ψ, singularCoboundary ℚ ↥(manifoldInterior 4 W) ℚ 2 ψ = 0 →
          Oriented.cupPairing O univ ψ
              (singularCochainMap ℚ ℚ 2 ⟨Subtype.val, continuous_subtype_val⟩ (t φ)) =
            Oriented.cupPairing (pullbackOrientation ⟨p, hp.continuous⟩ O) univ
              (singularCochainMap ℚ ℚ 2 ⟨p, hp.continuous⟩ ψ) φ.1 := by
  have hp' := HalfSolvable.isAddQuotientCoveringMap_univ hp
  have hpO : IsOrientation (pullbackOrientation ⟨p, hp.continuous⟩ O) :=
    hO.pullback hp.isCoveringMap.isLocalHomeomorph
  let ι : C(↥(manifoldInterior 4 W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hU.isOpenEmbedding_subtypeVal
  have hbd : Disjoint (boundary 4 W) (range ι) := disjoint_left.2 (by
    rintro _ hw ⟨y, rfl⟩
    exact mem_manifoldInterior_iff.1 y.2 hw)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥(manifoldInterior 4 W))
  obtain ⟨r, hr, hrz⟩ := exists_value_eq_smul hO hι hz.1 hbd x₀ (fun b hb =>
    hz.2 x₀ (mem_manifoldInterior_iff.1 x₀.2) b hb) (MonoidAlgebra ℂ Γ)
  choose K hK hφK using fun φ : compactSupportCocycles (univ : Set E) 2 =>
    (show ∃ K, IsCompact K ∧ IsVanishingOn φ.1 Kᶜ from
      let ⟨K, hK, _, h⟩ := φ.2.1; ⟨K, hK, h⟩)
  have hφ : ∀ φ : compactSupportCocycles (univ : Set E) 2, singularCoboundary ℚ E ℚ 2 φ.1 = 0 :=
    fun φ => φ.2.2
  choose T hT hTK hTU using fun φ =>
    exists_twistedTransfer hp hu hU ha (hK φ) (hφK φ) (hφ φ)
  choose t ht htK htU using fun φ => exists_transferCochain hp hU (hK φ) (hφK φ) (hφ φ)
  have hKU : ∀ φ, coverProj hp '' K φ ⊆ manifoldInterior 4 W := fun φ =>
    image_subset_iff.2 fun e _ => coverProj_mem hp e
  have hKb : ∀ φ, boundary 4 W ⊆ (coverProj hp '' K φ)ᶜ := fun φ w hw h =>
    mem_manifoldInterior_iff.1 (hKU φ h) hw
  refine ⟨fun φ => ⟨T φ, mem_relativeCochains_iff_forall.2 fun σ hσ =>
    mem_relativeCochains_iff_forall.1 (hTK φ) σ fun s => hKb φ (hσ s), hT φ⟩, t, r, hr,
    fun φ φ' => ?_, fun φ => ⟨ht φ, ⟨_, (hK φ).image (coverProj hp).continuous, hKU φ, htK φ⟩, ?_,
      fun ψ hψ => ?_⟩⟩
  · let L := p '' K φ'
    have hL : IsCompact L := (hK φ').image hp.continuous
    obtain ⟨zL, hzL⟩ := exists_isOrientedFundamentalChain hO hL
    have hω : singularCoboundary ℤ W (MonoidAlgebra ℂ Γ) 4 (twistedCup a 2 2 4 (T φ) (T φ')) =
        0 := by
      refine (singularCoboundary_twistedCup ha 2 2 _ _).trans ?_
      rw [hT, hT]
      funext σ
      simp [twistedCup]
    have h1 := hrz L hL _ hω (fun σ hσ => by
      have h : ∀ s, toMap σ s ∈ (coverProj hp '' K φ')ᶜ := fun s ⟨e, he, hes⟩ =>
        hσ s ⟨p e, ⟨e, he, rfl⟩, hes⟩
      simp [twistedCup, mem_relativeCochains_iff_forall.1 (hTK φ') _
        (InfiniteRank.forall_toMap_map_mem _ h)]) zL hzL
    rw [linearCombination_singularCochainMap_eq] at h1
    obtain ⟨hfin, h2⟩ := cupValue_twistedTransfer hp hu (hK φ) (hK φ') (hφK φ) (hφK φ') (hTU φ)
      (hTU φ') hv (c := singularChainPush 4 ι zL)
      (singularChainPush_mem_singularChainsIn_of_forall 4 ι (T := manifoldInterior 4 W)
        (fun y => Subtype.mem y) zL)
    have hcoef : ∀ g, linearCombination ℤ (liftSum hp (K φ')
        (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 (singularCochainMap ℚ ℚ 2 (translate hp g) φ.1)
          φ'.1)) (singularChainPush 4 ι zL) =
          Oriented.cupPairing (pullbackOrientation ⟨p, hp.continuous⟩ O) univ
            (singularCochainMap ℚ ℚ 2 (translate hp g) φ.1) φ'.1 := fun g => by
      rw [← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_liftSum,
        linearCombination_liftSum _ (hK φ')]
      exact (Oriented.cupPairing_eq hpO isOpen_univ rfl (by
        rw [cocyclesOn_univ]
        exact (singularCocycleMap ℚ ℚ 2 (translate hp g) ⟨φ.1, hφ φ⟩).2) (hφ φ') (hK φ')
        (subset_univ _) (hφK φ') ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
        (isOrientedFundamentalChain_liftChain hp' hO isOpen_univ (hK φ')
          ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) hzL)).symm
    simp only [hcoef] at hfin h2
    exact ⟨hfin, h1.trans (congrArg (r • ·) h2)⟩
  · let ε : MonoidAlgebra ℂ Γ →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ Γ 1
    have hεT : singularCoboundary ℂ W ℂ 2 (fun σ => ε (T φ σ)) = 0 := by
      funext σ
      have h := congrArg ε (congrFun (hT φ) σ)
      simpa [equivariantCoboundary, singularCoboundary_apply, Fin.sum_univ_succ, ε] using h
    have hct : singularCoboundary ℂ W ℂ 2 (complexCochain (t φ)) = 0 := by
      rw [singularCoboundary_complexCochain, ht]
      exact funext fun _ => map_zero _
    have hcov : ⋃ V ∈ ({manifoldInterior 4 W, (coverProj hp '' K φ)ᶜ} : Set (Set W)),
        interior V = univ := by
      rw [biUnion_insert, biUnion_singleton, hU.interior_eq,
        ((hK φ).image (coverProj hp).continuous).isClosed.isOpen_compl.interior_eq,
        eq_univ_iff_forall]
      exact fun y => (em (y ∈ coverProj hp '' K φ)).imp (fun h => hKU φ h) id
    obtain ⟨-, -, hop⟩ := exists_small_cochain_operators (R := ℂ) (A := ℂ) hcov
    obtain ⟨η, hη, hηeq⟩ := hop 1 ((fun σ => ε (T φ σ)) - complexCochain (t φ))
      (fun σ ⟨V, hV, hσ⟩ => by
        rcases hV with rfl | rfl
        · have hσU : ∀ s, toMap σ s ∈ manifoldInterior 4 W := fun s => hσ ⟨s, rfl⟩
          rw [Pi.sub_apply, hTU φ σ hσU, lift_twistedLiftSum hp (hK φ)]
          simp [htU φ σ hσU]
        · have hσK : ∀ s, toMap σ s ∈ (coverProj hp '' K φ)ᶜ := fun s => hσ ⟨s, rfl⟩
          simp [mem_relativeCochains_iff_forall.1 (hTK φ) σ hσK, htK φ σ hσK])
      (by rw [map_sub, hεT, hct, sub_zero])
    exact ⟨η, fun σ hσ => hη σ ⟨_, Or.inr rfl, range_subset_iff.2 fun s => hKb φ (hσ s)⟩, hηeq⟩
  · refine cupPairing_transfer hp' hO isOpen_univ (hK φ) (hφK φ) (hφ φ) ?_ ?_ (fun σ _ => ?_)
      (j := 2) rfl hψ
    · rw [← singularCochainMap_singularCoboundary, ht, map_zero]
    · exact (IsVanishingOn.singularCochainMap ℚ ι (htK φ)).mono fun x hx ⟨e, he, hex⟩ =>
        hx ⟨e, he, Subtype.ext hex⟩
    · exact (htU φ (singularSimplexMap 2 ι σ) fun s => Subtype.mem (toMap σ s)).trans
        (congrFun (singularCochainMap_liftSum hp _ _) σ)

end Transfer

/-- **The twisted cocycles of classes of a covering.** -/
theorem exists_twistedCocycles {W E : Type} [TopologicalSpace W] [TopologicalSpace E]
    [CompactSpace W] [PathConnectedSpace W] [PathConnectedSpace E]
    (hW : IsTopologicalManifold (2 + 2) W) {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z) {p : C(E, W)} (hp : IsNormalCovering p)
    (hs : Function.Surjective p) {o : Orientation (2 + 2) E} {o' : Orientation (2 + 2) W}
    (ho : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) {Γ : Type} [Group Γ]
    {a : singularCochain W Γ 1} (ha : IsGroupCocycle a)
    (hloop : ∀ (e : E) (γ : Path e e), a (ofPath (γ.map p.continuous)) = 1)
    {κ : Type} {l : κ → integralH2 E} (hl : ∀ i, ∃ y m, IsIntersectionNumber o (l i) y m) :
    ∃ (x : κ → equivariantCocycles a (boundary 4 W)) (t : κ → singularCochain W ℚ 2)
      (w : deckTransformations p → Γ) (r : ℚ), r ≠ 0 ∧ w 1 = 1 ∧
      (∀ i j (f : deckTransformations p → ℤ), (∀ g : deckTransformations p,
        IsIntersectionNumber o (l i) (integralH2Map (g.1 : C(E, E)) (l j)) (f g)) →
          (Function.support f).Finite ∧ cupValue a 2 2 4 z (x i).1 (x j).1 =
            r • ∑ᶠ g, MonoidAlgebra.single (w g) (f g : ℂ)) ∧
      (∀ i, singularCoboundary ℚ W ℚ 2 (t i) = 0 ∧
        (∃ K, IsCompact K ∧ K ⊆ manifoldInterior 4 W ∧ IsVanishingOn (t i) Kᶜ) ∧
        ∃ η : singularCochain W ℂ 1, IsVanishingOn η (boundary 4 W) ∧
          singularCoboundary ℂ W ℂ 1 η =
            (fun σ => MonoidAlgebra.lift ℂ ℂ Γ 1 ((x i).1 σ)) - complexCochain (t i)) ∧
      ∀ i (c : singularChain W 2), singularChainBoundary W 2 c = 0 →
        c ∈ singularChainsIn W (manifoldInterior 4 W) 2 → ∀ m,
          IsIntersectionNumber o' (integralH2Map p (l i)) (chainClass c) m →
            linearCombination ℤ (t i) c = m := by
  have := hW.t2Space
  have hE := HalfSolvable.isTopologicalManifold_of_isCoveringMap hW hp.isCoveringMap
  have := hE.t2Space
  have hN : manifoldInterior (2 + 2) E = p ⁻¹' manifoldInterior (2 + 2) W :=
    HalfSolvable.manifoldInterior_eq_preimage hp.isCoveringMap.isLocalHomeomorph
  obtain ⟨O, π, hO, hOo, hπp, hπO, hπOo⟩ := FurtherNotions.Wall.exists_pullbackOrientation two_pos hE hW
    hp.isCoveringMap.isLocalHomeomorph ho
  obtain ⟨act, hq, hact⟩ := FurtherNotions.Wall.exists_isAddQuotientCoveringMap hp hs hN
  rw [show (fun e : ↥(manifoldInterior (2 + 2) E) =>
      (⟨p e, hN.le e.2⟩ : ↥(manifoldInterior (2 + 2) W))) = π from
    funext fun e => Subtype.ext (hπp e).symm] at hq
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have := HalfSolvable.pathConnectedSpace_manifoldInterior hE
  have := HalfSolvable.pathConnectedSpace_manifoldInterior hW
  obtain ⟨e₀⟩ := (inferInstance : Nonempty ↥(manifoldInterior (2 + 2) E))
  obtain ⟨u, v, hu, hv, -⟩ := exists_trivialisation hq ha e₀ fun γ => by
    refine (congrArg a (ext_toMap fun t => ?_)).trans (hloop e₀ (γ.map continuous_subtype_val))
    rw [toMap_ofPath, toMap_ofPath]
    exact hπp _
  obtain ⟨T, t, r, hr, hT, ht⟩ :=
    exists_twistedTransferMap hq hW.isOpen_manifoldInterior hO hz ha hu hv
  -- the dual cocycles of the classes
  choose c hc hcl using fun i => exists_interior_chainClass_eq hE (l i)
  choose y m hym using hl
  choose α hα hdual hval using fun i => IsIntersectionNumber.exists_dual_cochain hE two_pos hπO hπOo
    (hc i) (hcl i) (hym i)
  have hcE : ∀ {Y : Type} [TopologicalSpace Y] (f : C(↥(manifoldInterior (2 + 2) E), Y)) i,
      singularChainBoundary Y 2 (singularChainPush 2 f (c i)) = 0 := fun f i =>
    (singularChainBoundary_singularChainPush 2 f (c i)).trans (by rw [hc, map_zero])
  refine ⟨fun i => T ⟨α i, hα i⟩, fun i => t ⟨α i, hα i⟩, fun g => v (Additive.ofMul g), r, hr,
    (hv 0 e₀).symm.trans (by rw [zero_vadd, inv_mul_cancel]), fun i j f hf => ?_,
    fun i => ⟨(ht _).1, (ht _).2.1, (ht _).2.2.1⟩, fun i b hb hbU m hm => ?_⟩
  · obtain ⟨hfin, hcup⟩ := hT ⟨α i, hα i⟩ ⟨α j, hα j⟩
    have hcoef : ∀ g : deckTransformations p, Oriented.cupPairing (pullbackOrientation π O) univ
        (singularCochainMap ℚ ℚ 2 (translate hq (.ofMul g)) (α i)) (α j) = f g := fun g => by
      refine (hdual j (singularCochainMap ℚ ℚ 2 (translate hq (.ofMul g)) (α i))
        (singularCocycleMap ℚ ℚ 2 (translate hq (.ofMul g)) ⟨α i, (hα i).2⟩).2).symm.trans ?_
      rw [linearCombination_singularCochainMap_eq]
      refine hval i _ (hcE _ j) _ ?_
      have h := hf g
      rw [← hcl j, map_chainClass _ (hcE _ j), ← singularChainPush_comp,
        show (g.1 : C(E, E)).comp ⟨Subtype.val, continuous_subtype_val⟩ =
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior (2 + 2) E), E)).comp
            (translate hq (.ofMul g)) from ContinuousMap.ext fun e => (hact g e).symm,
        singularChainPush_comp] at h
      exact h
    refine ⟨(hfin.preimage Additive.ofMul.injective.injOn).subset fun g hg h => hg
      (Int.cast_eq_zero.1 ((hcoef g).symm.trans h)), hcup.trans (congrArg (r • ·)
        ((finsum_comp_equiv Additive.ofMul).symm.trans (finsum_congr fun g =>
          congrArg (MonoidAlgebra.single _)
            ((congrArg Rat.cast (hcoef g)).trans (Rat.cast_intCast _)))))⟩
  · let ι : C(↥(manifoldInterior (2 + 2) W), W) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨b', rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
      (hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isEmbedding : IsEmbedding ι)
      (by rwa [show range ι = manifoldInterior 4 W from Subtype.range_coe])
    have hb' : singularChainBoundary ↥(manifoldInterior (2 + 2) W) 2 b' = 0 :=
      singularChainPush_injective 1 (f := ι) Subtype.val_injective
        ((singularChainBoundary_singularChainPush 2 ι b').symm.trans (hb.trans (map_zero _).symm))
    have hcl' : chainClass (singularChainPush 2 ι (singularChainPush 2 π (c i))) =
        integralH2Map p (l i) := by
      rw [← singularChainPush_comp,
        show ι.comp π = p.comp ⟨Subtype.val, continuous_subtype_val⟩ from
          ContinuousMap.ext fun e => hπp e,
        singularChainPush_comp, ← hcl i, map_chainClass _ (hcE _ i)]
    obtain ⟨β, hβ, hβdual, hβval⟩ := IsIntersectionNumber.exists_dual_cochain hW two_pos hO hOo
      (hcE π i) hcl' hm
    obtain ⟨ht0, ⟨K, hK, hKU, htK⟩, -, htψ⟩ := ht ⟨α i, hα i⟩
    rw [← hβval b' hb' m hm]
    refine (linearCombination_singularCochainMap_eq (R := ℚ) 2 ι _ b').symm.trans
      (Oriented.linearCombination_eq_of_forall_cupPairing hO (by norm_num) (j := 2) rfl
        ⟨⟨ι ⁻¹' K, ?_, subset_univ _, ?_⟩, ?_⟩ hβ (fun ψ hψ => ?_) hb')
    · exact hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
        hK (hKU.trans Subtype.range_coe.ge)
    · exact IsVanishingOn.singularCochainMap ℚ ι htK
    · exact (singularCochainMap_singularCoboundary _ _ _ _ _).symm.trans (by rw [ht0, map_zero])
    · rw [← hβdual ψ hψ, ← linearCombination_singularCochainMap_eq (R := ℚ)]
      exact (htψ ψ hψ).trans (hdual i _ (singularCocycleMap ℚ ℚ 2 π ⟨ψ, hψ⟩).2).symm

end FarTopology.Rho
