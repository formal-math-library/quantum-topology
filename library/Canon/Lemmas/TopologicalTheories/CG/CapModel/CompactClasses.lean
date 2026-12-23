/-
The classes of degree two of the interior of a four-manifold which is rationally capped.
-/
import Canon.Lemmas.CassonGordon.Bordism.CharacterCocycle
import Canon.Lemmas.CassonGordon.Bordism.CoverValues
import Canon.Lemmas.CassonGordon.StarFilling.Transfer
import Canon.Lemmas.TopologicalTheories.CG.CapModel.Gram
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# Classes with compact support of a capped interior

Let `W` be a compact oriented topological 4-manifold whose boundary injects into it rationally in
first homology.
Then a cocycle with compact support in the interior `P` which is a coboundary is one of a cochain
with compact support: near the boundary the primitive is the restriction of a cocycle of `W`.  So
the classes with compact support inject into `H²(P; ℚ)`, and, as duality makes them as many as
`H²(P; ℚ)`, all classes of degree two of `P` have compact support.  This is the hypothesis of
`FarTopology.CG.exists_capGram`.

## Main results

* `FarTopology.CG.mem_compactSupportCoboundaries_of_mem_coboundaries`: primitives with compact
  support.
* `FarTopology.CG.classesIn_interior_eq_top`: all classes have compact support.
* `FarTopology.CG.exists_capGram_of_boundary`: the nonsingular Gram matrix of translates.
-/

open Function Set Topology CategoryTheory AlgebraicTopology TopManifold Module
open Knot.CassonGordon Knot.IsZeroSurgeryOfLift SingularHomology
open CassonGordon CyclicCovering
open scoped unitInterval

noncomputable section

namespace FarTopology.CG

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] {i : C(N, W)}

/-- A map with torsion kernel on first homology makes the restriction of rational cocycles of
degree one onto, up to coboundaries. -/
theorem exists_cocycle_restriction
    (hi : ∀ x, integralH1.map i x = 0 → IsOfFinAddOrder x) {y : singularCochain N ℚ 1}
    (hy : y ∈ singularCocyclesB ℚ N ℚ 1) :
    ∃ Y ∈ singularCocyclesB ℚ W ℚ 1,
      singularCochainMap ℚ ℚ 1 i Y - y ∈ singularCoboundariesB ℚ N ℚ 1 := by
  obtain ⟨ψ, hψ⟩ := exists_hom_chainClass (A := ℚ) (φ := y) hy
  obtain ⟨ψW, hψW⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift (integralH1.map i).toAddMonoidHom)
    (QuotientAddGroup.kerLift_injective _)
    (QuotientAddGroup.lift _ ψ fun x hx => by
      obtain ⟨m, hm, hmx⟩ := (hi x hx).exists_nsmul_eq_zero
      have h := congrArg ψ hmx
      rw [map_nsmul, map_zero, smul_eq_zero] at h
      exact h.resolve_left hm.ne')
  obtain ⟨Y, hY, hYv⟩ := exists_cocycle_chainClass ψW
  refine ⟨Y, hY, ?_⟩
  rw [← coboundariesOn_univ]
  refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z _ hz => ?_
  rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq, sub_eq_zero,
    ← hψ z hz, hYv _ (by rw [singularChainBoundary_singularChainPush, hz, map_zero])]
  refine (congrArg ψW (map_chainClass_eq i hz).symm).trans ?_
  exact DFunLike.congr_fun hψW
    (QuotientAddGroup.mk (chainClass z) : _ ⧸ (integralH1.map i).toAddMonoidHom.ker)

variable {n m : ℕ} [NeZero n] [CompactSpace W]

/-- **The end of the interior.**  Off a compact set of the interior there is a neighbourhood of
the end which deforms, without meeting the set, into a copy of the boundary, and onto the boundary
in the manifold. -/
theorem exists_end_avoiding (hW : IsTopologicalManifold n W) (he : IsEmbedding i)
    (hib : range i = boundary n W) {K : Set ↥(range i)ᶜ} (hK : IsCompact K) :
    ∃ (U : Set ↥(range i)ᶜ) (_ : IsCompact Uᶜ) (hUK : U ⊆ Kᶜ) (π : C(↥U, N)) (j : C(N, ↥Kᶜ)),
      (⟨inclusion hUK, continuous_inclusion hUK⟩ : C(↥U, ↥Kᶜ)).Homotopic (j.comp π) ∧
      ((subsetInclusion (range i)ᶜ).comp (subsetInclusion U)).Homotopic (i.comp π) := by
  have := hW.t2Space
  let v : C(↥(range i)ᶜ, W) := subsetInclusion _
  obtain ⟨c, hc, hc0, hcb, hcop⟩ := exists_boundaryCollar hW
  let ε : N ≃ₜ ↥(boundary n W) := he.toHomeomorph.trans (Homeomorph.setCongr hib)
  -- a height below the support
  have : CompactSpace ↥(boundary n W) := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x).isCompact
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > (0 : ℝ), ∀ q, c q ∈ v '' K → δ ≤ (q.2 : ℝ) := by
    refine ((hc.isClosed_range.inter (hK.image v.continuous).isClosed).preimage
      c.continuous).isCompact.exists_forall_le' (by fun_prop : ContinuousOn
        (fun q : ↥(boundary n W) × I => (q.2 : ℝ)) _) (a := (0 : ℝ)) (fun q hq => ?_) |>.imp
        fun δ h => ⟨h.1, fun q hq => h.2 q ⟨mem_range_self q, hq⟩⟩
    obtain ⟨x, -, hx⟩ := hq.2
    refine lt_of_le_of_ne q.2.2.1 fun h0 => x.2 ((Set.ext_iff.1 hib _).2 ?_)
    rw [show (x : W) = c q from hx, show q = (q.1, 0) from Prod.ext rfl (Subtype.ext h0.symm),
      hc0]
    exact q.1.2
  let a := min δ 1
  have ha0 : 0 < a := lt_min hδ0 one_pos
  let O : Set W := c '' {p | (p.2 : ℝ) < a}
  have hO : IsOpen O := isOpen_image_collar_lt hc hcop (min_le_right _ _)
  have hbO : range i ⊆ O := fun x hx => ⟨(⟨x, (Set.ext_iff.1 hib x).1 hx⟩, 0), ha0, hc0 _⟩
  have hUc : IsCompact (v ⁻¹' O)ᶜ := by
    rw [← preimage_compl]
    exact IsInducing.subtypeVal.isCompact_preimage' hO.isClosed_compl.isCompact
      fun x hx => ⟨⟨x, fun h => hx (hbO h)⟩, rfl⟩
  -- the maps of the neighbourhood of the end
  let U : Set ↥(range i)ᶜ := v ⁻¹' O
  let g : C(↥U, ↥(range i)ᶜ) := subsetInclusion U
  let co : C(↥U, ↥(boundary n W) × I) :=
    ⟨fun u => hc.isEmbedding.toHomeomorph.symm ⟨v u.1, image_subset_range _ _ u.2⟩,
      hc.isEmbedding.toHomeomorph.symm.continuous.comp
        ((v.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hco : ∀ u, c (co u) = v u.1 := fun u =>
    congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hcot : ∀ u, ((co u).2 : ℝ) < a := fun u => by
    obtain ⟨p, hp, he'⟩ := u.2
    rwa [show co u = p from hc.injective ((hco u).trans he'.symm)]
  have hcot0 : ∀ u, (0 : ℝ) < (co u).2 := fun u => lt_of_le_of_ne (co u).2.2.1 fun h0 => u.1.2
    ((Set.ext_iff.1 hib _).2 (by
      rw [show (u.1 : W) = c (co u) from (hco u).symm,
        show co u = ((co u).1, 0) from Prod.ext rfl (Subtype.ext h0.symm), hc0]
      exact (co u).1.2))
  let π : C(↥U, N) := ⟨fun u => ε.symm (co u).1, by fun_prop⟩
  -- points at positive heights below `a` are off the support
  have hlow : ∀ (q : ↥(boundary n W)) (t : I), (0 : ℝ) < t → (t : ℝ) < a →
      c (q, t) ∈ (range i)ᶜ ∧ c (q, t) ∉ v '' K := fun q t h0 h1 =>
    ⟨fun h => h0.ne' (congrArg Subtype.val (hcb q t ((Set.ext_iff.1 hib _).1 h))),
      fun h => absurd (hδ (q, t) h) (not_le.2 (h1.trans_le (min_le_left _ _)))⟩
  let mid : I := ⟨a / 2, by linarith, by linarith [min_le_right δ 1]⟩
  have hmid : (0 : ℝ) < mid ∧ (mid : ℝ) < a := ⟨half_pos ha0, half_lt_self ha0⟩
  let j : C(N, ↥(range i)ᶜ) := ⟨fun q => ⟨c (ε q, mid), (hlow _ _ hmid.1 hmid.2).1⟩,
    (c.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hKv : ∀ x : ↥(range i)ᶜ, v x ∉ v '' K → x ∈ Kᶜ := fun x hx h => hx ⟨x, h, rfl⟩
  let gQ : C(↥U, ↥Kᶜ) := ⟨fun u => ⟨u.1, hKv _ fun h => (hlow _ _ (hcot0 u) (hcot u)).2
    (by rwa [← hco u] at h)⟩, continuous_subtype_val.subtype_mk _⟩
  let jQ : C(N, ↥Kᶜ) := ⟨fun q => ⟨j q, hKv _ (hlow _ _ hmid.1 hmid.2).2⟩,
    j.continuous.subtype_mk _⟩
  -- the two homotopies
  have hmix : ∀ p : I × ↥U,
      (1 - (p.1 : ℝ)) * (co p.2).2 + p.1 * mid ∈ Ioo (0 : ℝ) a := fun p =>
    (convex_Ioo (0 : ℝ) a) ⟨hcot0 p.2, hcot p.2⟩ hmid (sub_nonneg.2 p.1.2.2) p.1.2.1
      (sub_add_cancel _ _)
  let mv : C(I × ↥U, I) := ⟨fun p => ⟨(1 - p.1) * (co p.2).2 + p.1 * mid,
    (hmix p).1.le, (hmix p).2.le.trans (min_le_right _ _)⟩, by fun_prop⟩
  have hmv : ∀ p, (0 : ℝ) < mv p ∧ (mv p : ℝ) < a := hmix
  let H : ContinuousMap.Homotopy gQ (jQ.comp π) :=
    { toFun := fun p => ⟨⟨c ((co p.2).1, mv p), (hlow _ _ (hmv p).1 (hmv p).2).1⟩,
        hKv _ (hlow _ _ (hmv p).1 (hmv p).2).2⟩
      continuous_toFun := ((c.continuous.comp (by fun_prop)).subtype_mk _).subtype_mk _
      map_zero_left := fun u => Subtype.ext (Subtype.ext (Eq.trans
        (congrArg (fun t => c ((co u).1, t)) (Subtype.ext (show
          (1 - ((0 : I) : ℝ)) * (co u).2 + ((0 : I) : ℝ) * mid = (co u).2 by simp))) (hco u)))
      map_one_left := fun u => Subtype.ext (Subtype.ext (by
        show c ((co u).1, mv (1, u)) = c (ε (π u), mid)
        rw [show ε (π u) = (co u).1 from ε.apply_symm_apply _,
          show mv (1, u) = mid from Subtype.ext (show
            (1 - ((1 : I) : ℝ)) * (co u).2 + ((1 : I) : ℝ) * mid = mid by simp)])) }
  let dn : C(I × ↥U, I) := ⟨fun p => ⟨(1 - p.1) * (co p.2).2,
    mul_nonneg (sub_nonneg.2 p.1.2.2) (co p.2).2.2.1,
    mul_le_one₀ (sub_le_self _ p.1.2.1) (co p.2).2.2.1 (co p.2).2.2.2⟩, by fun_prop⟩
  let H' : ContinuousMap.Homotopy (v.comp g) (i.comp π) :=
    { toFun := fun p => c ((co p.2).1, dn p)
      continuous_toFun := by fun_prop
      map_zero_left := fun u => Eq.trans
        (congrArg (fun t => c ((co u).1, t)) (Subtype.ext (show
          (1 - ((0 : I) : ℝ)) * (co u).2 = (co u).2 by simp))) (hco u)
      map_one_left := fun u => by
        rw [show dn (1, u) = 0 from Subtype.ext (show
          (1 - ((1 : I) : ℝ)) * (co u).2 = ((0 : I) : ℝ) by simp), hc0]
        exact (congrArg Subtype.val (ε.apply_symm_apply (co u).1)).symm }
  exact ⟨U, hUc, fun u hu => (gQ ⟨u, hu⟩).2, π, jQ, ⟨H⟩, ⟨H'⟩⟩

/-- **Primitives with compact support.**  If the cocycles of degree `m + 1` of the boundary extend
to the manifold, a coboundary with compact support in the interior is the coboundary of a cochain
with compact support. -/
theorem mem_compactSupportCoboundaries_of_mem_coboundaries (hW : IsTopologicalManifold n W)
    (he : IsEmbedding i) (hib : range i = boundary n W)
    (hext : ∀ y ∈ singularCocyclesB ℚ N ℚ (m + 1), ∃ Y ∈ singularCocyclesB ℚ W ℚ (m + 1),
      singularCochainMap ℚ ℚ (m + 1) i Y - y ∈ singularCoboundariesB ℚ N ℚ (m + 1))
    {φ : singularCochain ↥(range i)ᶜ ℚ (m + 2)}
    (hφ : φ ∈ compactSupportCochains (univ : Set ↥(range i)ᶜ) (m + 2))
    (hb : φ ∈ singularCoboundariesB ℚ ↥(range i)ᶜ ℚ (m + 2)) :
    φ ∈ compactSupportCoboundaries (univ : Set ↥(range i)ᶜ) (m + 2) := by
  classical
  obtain ⟨η, rfl⟩ := hb
  obtain ⟨K, hK, -, hφK⟩ := hφ
  obtain ⟨U, hUc, hUK, π, jQ, ⟨H⟩, ⟨H'⟩⟩ := exists_end_avoiding hW he hib hK
  let v : C(↥(range i)ᶜ, W) := subsetInclusion _
  let g : C(↥U, ↥(range i)ᶜ) := subsetInclusion U
  let incQ : C(↥Kᶜ, ↥(range i)ᶜ) := subsetInclusion Kᶜ
  have hηQ : singularCochainMap ℚ ℚ (m + 1) incQ η ∈ singularCocyclesB ℚ ↥Kᶜ ℚ (m + 1) := by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary]
    exact isVanishingOn_univ_iff.1 ((hφK.singularCochainMap ℚ incQ).mono fun x _ => x.2)
  let j : C(N, ↥(range i)ᶜ) := incQ.comp jQ
  have hy : singularCochainMap ℚ ℚ (m + 1) j η ∈ singularCocyclesB ℚ N ℚ (m + 1) := by
    rw [singularCochainMap_comp]
    exact (singularCocycleMap ℚ ℚ (m + 1) jQ ⟨_, hηQ⟩).2
  obtain ⟨Y, hY, hYy⟩ := hext _ hy
  -- near the boundary the primitive is the restriction of `Y`
  set η₁ := η - singularCochainMap ℚ ℚ (m + 1) v Y with hη₁
  have hgU : singularCochainMap ℚ ℚ (m + 1) g η₁ ∈ singularCoboundariesB ℚ ↥U ℚ (m + 1) := by
    have h1 := singularCochainMap_sub_mem_singularCoboundaries ℚ ℚ (m + 1) H ⟨_, hηQ⟩
    have h2 := singularCochainMap_sub_mem_singularCoboundaries ℚ ℚ (m + 1) H' ⟨Y, hY⟩
    have h3 : singularCochainMap ℚ ℚ (m + 1) π (singularCochainMap ℚ ℚ (m + 1) i Y -
        singularCochainMap ℚ ℚ (m + 1) j η) ∈ singularCoboundariesB ℚ ↥U ℚ (m + 1) := by
      obtain ⟨f₀, hf₀⟩ := hYy
      exact ⟨_, by rw [← hf₀, singularCochainMap_singularCoboundary]⟩
    convert neg_mem (sub_mem (sub_mem h2 h1) (neg_mem h3)) using 1
    simp only [hη₁, map_sub, ← LinearMap.comp_apply, ← singularCochainMap_comp]
    rw [show incQ.comp ⟨inclusion hUK, continuous_inclusion hUK⟩ = g from rfl,
      show incQ.comp (jQ.comp π) = j.comp π from rfl]
    abel
  rw [← coboundariesOn_univ] at hgU
  have hU : η₁ ∈ coboundariesOn U (m + 1) := by
    have h := _root_.CassonGordon.mem_coboundariesOn_image_of_isEmbedding g IsEmbedding.subtypeVal
      hgU
    rwa [image_univ, show range g = U from Subtype.range_coe] at h
  obtain ⟨f, hf⟩ := mem_coboundariesOn_succ.1 hU
  let f' : singularCochain ↥(range i)ᶜ ℚ m := fun τ =>
    if ∀ t, SingularSimplex.toMap τ t ∈ U then f τ else 0
  have hff : IsVanishingOn (f - f') U := fun τ hτ => by
    show f τ - f' τ = 0
    rw [show f' τ = f τ from if_pos hτ, sub_self]
  refine mem_compactSupportCoboundaries_succ.2
    ⟨η₁ - singularCoboundary ℚ _ ℚ m f', ⟨Uᶜ, hUc, subset_univ _, ?_⟩, ?_⟩
  · rw [compl_compl]
    have h := hf.add (hff.singularCoboundary ℚ)
    rwa [map_sub, sub_add_sub_cancel] at h
  · rw [map_sub, singularCoboundary_sq_apply, sub_zero, hη₁, map_sub,
      ← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 hY, map_zero, sub_zero]

variable {OP : singularChain ↥(range i)ᶜ 4 → ↥(range i)ᶜ → Prop}

/-- **All classes of degree two of the interior have compact support.** -/
theorem classesIn_interior_eq_top (hW : IsTopologicalManifold 4 W) (he : IsEmbedding i)
    (hib : range i = boundary 4 W) (hi : ∀ x, integralH1.map i x = 0 → IsOfFinAddOrder x)
        (hOP : IsOrientation OP)
    [FiniteDimensional ℚ (singularCohomologyB ℚ ↥(range i)ᶜ ℚ 2)] :
    classesIn (univ : Set ↥(range i)ᶜ) 2 = ⊤ := by
  have := hW.t2Space
  let F : compactSupportCocycles (univ : Set ↥(range i)ᶜ) 2 →ₗ[ℚ]
      Module.Dual ℚ (singularCohomologyB ℚ ↥(range i)ᶜ ℚ 2) :=
    { toFun := fun φ => pairingWith hOP φ.2
      map_add' := fun φ φ' => LinearMap.ext fun x => by
        obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq x
        simp only [LinearMap.add_apply, pairingWith_cocycleClass]
        exact Oriented.cupPairing_add_right hOP isOpen_univ rfl
          (by rw [cocyclesOn_univ]; exact hψ) φ.2 φ'.2
      map_smul' := fun r φ => LinearMap.ext fun x => by
        obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq x
        simp only [LinearMap.smul_apply, pairingWith_cocycleClass]
        exact Oriented.cupPairing_smul_right hOP isOpen_univ rfl r
          (by rw [cocyclesOn_univ]; exact hψ) φ.2 }
  have hker : LinearMap.ker (supportedClass 2) ≤ LinearMap.ker F := fun φ hφ => by
    have hc := mem_compactSupportCoboundaries_of_mem_coboundaries hW he hib
      (fun y hy => exists_cocycle_restriction hi hy) (m := 0) φ.2.1
      ((supportedClass_eq_zero_iff φ).1 hφ)
    refine LinearMap.ext fun x => ?_
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq x
    exact (pairingWith_cocycleClass hOP φ.2 hψ).trans
      (Oriented.cupPairing_eq_zero_of_mem_compactSupportCoboundaries hOP isOpen_univ rfl
        (by rw [cocyclesOn_univ]; exact hψ) hc)
  have hF : LinearMap.range F = ⊤ := by
    refine eq_top_iff.2 fun l _ => ?_
    rw [← Submodule.span_eq (LinearMap.range F)]
    refine mem_span_of_forall_eq_zero fun x hx => ?_
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq x
    suffices h0 : cocycleClass hψ = 0 by rw [h0, map_zero]
    rw [cocycleClass_eq_zero_iff, ← coboundariesOn_univ]
    refine (Oriented.isPoincareDualityOn_univ hOP (by norm_num)).mem_coboundariesOn
      (by rw [cocyclesOn_univ]; exact hψ) fun q hq φ hφ => ?_
    obtain rfl : q = 2 := by omega
    exact hx _ ⟨⟨φ, hφ⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := (supportedClass 2).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (supportedClass_surjective (M := ↥(range i)ᶜ) 2))
  have hs : Surjective (F.comp τ) := fun l => by
    obtain ⟨φ, rfl⟩ := LinearMap.range_eq_top.1 hF l
    refine ⟨supportedClass 2 φ, ?_⟩
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
    refine hker ?_
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hτ _
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [← Subspace.dual_finrank_eq]
  exact LinearMap.finrank_le_finrank_of_surjective hs

variable {E : Type} [TopologicalSpace E] [AddAction ℤ E] {p : E → ↥(range i)ᶜ}

/-- **The Gram matrix of a cap.**  Over the interior of a compact oriented 4-manifold into which
the boundary injects rationally in first homology, an infinite cyclic covering has as many cocycles
with compact
support as the rank of the second homology with nonsingular Gram matrix of translates at `1`. -/
theorem exists_capGram_of_boundary (hW : IsTopologicalManifold 4 W) (he : IsEmbedding i)
    (hib : range i = boundary 4 W) (hi : ∀ x, integralH1.map i x = 0 → IsOfFinAddOrder x)
        (hOP : IsOrientation OP)
    (hp : IsAddQuotientCoveringMap p ℤ)
    (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG
          (shiftHom (deck hp 1) k))
    (h₁ : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E), ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hp))).hom x = 0)
    {b : ℕ} (h₂ : ∀ y : Fin (b + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(range i)ᶜ),
      ∃ c : Fin (b + 1) → ℤ, c ≠ 0 ∧ ∑ l, c l • y l = 0) :
    ∃ d ≤ b, (∀ y : Fin (d + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(range i)ᶜ),
        ∃ c : Fin (d + 1) → ℤ, c ≠ 0 ∧ ∑ l, c l • y l = 0) ∧
      ∃ φ : Fin d → singularCochain E ℚ 2,
        (∀ l, φ l ∈ compactSupportCocycles (univ : Set E) 2) ∧
        ((Anchor.deckGram hp (pullbackOrientation ⟨p, hp.continuous⟩ OP) φ).map
          (Knot.CassonGordon.evalUnit 1)).det ≠ 0 := by
  have := hW.t2Space
  obtain ⟨_, -, L, hL⟩ := exists_injective_cycleValues h₂
  have : FiniteDimensional ℚ (singularCohomologyB ℚ ↥(range i)ᶜ ℚ 2) :=
    FiniteDimensional.of_injective L hL
  exact exists_capGram hp hOP (classesIn_interior_eq_top hW he hib hi hOP) hfg h₁ h₂

end FarTopology.CG

end
