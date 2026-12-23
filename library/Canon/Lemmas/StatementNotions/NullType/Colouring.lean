/-
Metabelian colourability of knot complements and of 3-manifolds under null moves.
-/
import Canon.Clasper.NullMove
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.StatementNotions.NullType.Metabelian
import Canon.Lemmas.StatementNotions.NullType.Restrict
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Colourability under null moves

A null move changes a knot and its 3-manifold by surgery on a Y-graph whose leaves are
null-homologous in the complement of the knot.  Such a move changes neither whether the complement
of the knot, nor whether the manifold has a homomorphism to a given metabelian group with
non-commutative image.

## Main results

* `StatementNotions.NullType.isColourable_iff_of_isSurgeryResult`: surgery on a Y-graph with null
  leaves.
* `StatementNotions.NullType.isColourable_iff_of_isNullSurgeryResult`: null moves and the manifold.
* `StatementNotions.NullType.exists_isColourable_complement_iff`: null moves and the complement of
  the knot.
* `StatementNotions.NullType.isColourable_complement_iff_of_isNullClasper`: null moves and the knots
  of the 3-sphere.
-/

open Set Metric Clasper FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

variable {G : Type*} [Group G] {B : Subgroup G} [B.Normal] {M N : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}

/-- **Surgery on a Y-graph with null leaves keeps metabelian colourability.** -/
theorem isColourable_iff_of_isSurgeryResult [PathConnectedSpace M] {γ : Set M}
    {C : GraphClasper o γ} (hC : C.IsYGraph)
    (hl : ∀ ends twist χ, IsAtlas o γ C.leaf C.diskLeaf C.node C.edge ends twist χ →
      HasNullLeaves χ)
    (hr : C.IsSurgeryResult oN) (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (hGB : ∀ a b : G ⧸ B, a * b = b * a) : IsColourable G M ↔ IsColourable G N := by
  obtain ⟨U, κ, ⟨ends, twist, χ, hat, -, hκ⟩, c, e, L, T, hTκ, hs⟩ := hr
  refine isColourable_iff hat (hat.connected_incidenceGraph hC.2.2.2) hC.2.2.1 hC.1 hC.2.1
    (hl _ _ _ hat) T e (fun j x t w hj hw => ?_) hB hGB hs
  rw [hTκ j, hj]
  exact hκ x t w hw

variable {K : Knot.Link (𝓡 3) M 1} {C : GraphClasper o K.carrier} {K' : Knot.Link (𝓡 3) N 1}

omit [T2Space M] in
/-- A null move is surgery along the solid tori of one clasper. -/
theorem exists_of_isNullSurgeryResult
    (h : IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ oN K') :
    ∃ (U : Set M) (κ : Fin C.numEdges × Bool → ℝ × ℂ → M) (f : M → N)
      (ν : Fin C.numEdges × Bool → ℝ × ℂ → N) (K₁ : Knot.Link (𝓡 3) N 1),
      C.IsSurgeryTube U κ ∧ (∀ t, K 0 t ∉ U) ∧ IsFramedSurgery o κ oN f ν ∧
        (∀ t, K₁ 0 t = f (K 0 t)) ∧ K₁.IsotopicB K' := by
  obtain ⟨U, κ, f, ν, K₁, hU, -, hF, hK₁, hiso⟩ := h
  let e : Fin C.numEdges × Bool ≃
      Σ _ : (Finset.univ : Finset (Fin 1)), Fin C.numEdges × Bool :=
    { toFun := fun x => ⟨⟨0, Finset.mem_univ _⟩, x⟩
      invFun := fun x => x.2
      left_inv := fun _ => rfl
      right_inv := fun x => by obtain ⟨⟨i, hi⟩, x⟩ := x; obtain rfl := Subsingleton.elim i 0; rfl }
  exact ⟨U 0, κ 0, f, _, K₁, (hU 0 (Finset.mem_univ 0)).1, (hU 0 (Finset.mem_univ 0)).2,
    hF.reindex e, hK₁, hiso⟩

/-- **Null moves keep metabelian colourability of the manifold.** -/
theorem isColourable_iff_of_isNullSurgeryResult [PathConnectedSpace M] (hC : C.IsYGraph)
    (hn : C.IsNullClasper K) (h : IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ oN K')
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hGB : ∀ a b : G ⧸ B, a * b = b * a) :
    IsColourable G M ↔ IsColourable G N := by
  obtain ⟨U, κ, f, ν, K₁, hU, -, hF, -⟩ := exists_of_isNullSurgeryResult h
  have := hF.t2Space
  exact isColourable_iff_of_isSurgeryResult hC (fun ends twist χ hχ l ℓ hℓ x g hg =>
    mem_commutator_of_isNullClasper hn hχ l ⟨Subtype.val, continuous_subtype_val⟩
      (fun t y hy => (hℓ t).trans hy.symm) hg) (hU.isSurgeryResult_of_isTubeRegluing hF.2) hB hGB

/-- **Null moves keep metabelian colourability of the knot.**  After a null move the complement of
the knot, up to isotopy of the knot, is colourable exactly when it was before. -/
theorem exists_isColourable_complement_iff [T2Space N] [PathConnectedSpace K.complement]
    (hC : C.IsYGraph) (hn : C.IsNullClasper K)
    (h : IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ oN K')
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hGB : ∀ a b : G ⧸ B, a * b = b * a) :
    ∃ K₁ : Knot.Link (𝓡 3) N 1, K₁.IsotopicB K' ∧
      (IsColourable G K.complement ↔ IsColourable G K₁.complement) := by
  obtain ⟨U, κ, f, ν, K₁, hU, hKU, hF, hK₁, hiso⟩ := exists_of_isNullSurgeryResult h
  refine ⟨K₁, hiso, ?_⟩
  have hUK : U ⊆ K.complement := fun x hx => (K.mem_complement x).2 fun i t e => by
    obtain rfl := Subsingleton.elim i 0
    exact hKU t (e ▸ hx)
  have hκK : ∀ x s t (w : ℂ), ‖w‖ ≤ 1 → κ x (s, w) ≠ K 0 t := fun x s t w hw e =>
    hKU t (e ▸ hU.apply_mem x s hw)
  let x₀ : Fin C.numEdges × Bool :=
    (⟨0, C.numEdges_pos_of_numNodes_pos (by rw [hC.1]; exact one_pos)⟩, false)
  have : Nonempty K₁.complement := by
    refine ⟨⟨f (κ x₀ (0, 1)), (K₁.mem_complement _).2 fun i t e => ?_⟩⟩
    obtain rfl := Subsingleton.elim i 0
    rw [hK₁] at e
    refine hκK x₀ 0 t 1 (by simp) (hF.2.2.1 (fun ht => ?_)
      (hF.1.notMem_tubeCores x₀ 0 one_ne_zero (by simp)) e).symm
    obtain ⟨x, s, hx⟩ := mem_iUnion.1 ht
    exact hκK x s t 0 (by simp) hx
  have hR := isFramedSurgery_complement hF hκK hK₁
  have hr := (hU.restrictOpens hUK).isSurgeryResult_of_isTubeRegluing hR.2
  have himage : ∀ s ⊆ C.carrier, Subtype.val '' (Subtype.val ⁻¹' s : Set K.complement) = s :=
    fun s hs => image_preimage_eq_of_subset fun y hy =>
      ⟨⟨y, hUK (hU.carrier_subset_tube (hs hy))⟩, rfl⟩
  refine isColourable_iff_of_isSurgeryResult ⟨hC.1, hC.2.1, hC.2.2.1, ?_⟩
    (fun ends twist χ hχ l ℓ hℓ x g hg => ?_) hr hB hGB
  · rw [GraphClasper.carrier_restrictOpens]
    have h1 := hC.2.2.2
    rw [← himage _ le_rfl] at h1
    exact ⟨h1.nonempty.of_image, Topology.IsInducing.subtypeVal.isPreconnected_image.1 h1.2⟩
  · have h1 := hχ.map (o' := o) (γ' := K.carrier) (contMDiff_subtype_val (n := ∞))
      Subtype.val_injective (o.restrictOpens_preserves K.complement)
      (fun _ => BoundarylessManifold.isInteriorPoint) fun _ => Iff.rfl
    have h2 : IsAtlas o K.carrier C.leaf C.diskLeaf C.node C.edge ends twist
        fun c => Subtype.val ∘ χ c := by
      rw [← funext fun l => himage _ (C.leaf_subset_carrier l),
        ← funext fun d => himage _ (C.diskLeaf_subset_carrier d),
        ← funext fun v => himage _ (C.node_subset_carrier v),
        ← funext fun e => himage _ (subset_union_of_subset_right (subset_iUnion C.edge e) _)]
      exact h1
    exact mem_commutator_of_isNullClasper hn h2 l (ContinuousMap.id _)
      (fun t y hy => Subtype.ext ((congrArg Subtype.val (hℓ t)).trans hy.symm)) hg

/-! ### Colourings under homeomorphisms and isotopies -/

/-- A homeomorphism carries colourings over. -/
theorem IsColourable.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : IsColourable G X) (e : X ≃ₜ Y) : IsColourable G Y := by
  obtain ⟨x, φ, g, g', hg⟩ := h
  obtain ⟨ψ, rfl⟩ := exists_monoidHom_comp_map_homeomorph e φ
  exact ⟨e x, ψ, _, _, hg⟩

/-- Surgery on no clasper carries the knot over by a homeomorphism, up to isotopy. -/
theorem exists_homeomorph_of_isNullSurgeryResult_empty {m : ℕ}
    {D : Fin m → GraphClasper o K.carrier} (h : IsNullSurgeryResult K D ∅ oN K') :
    ∃ (φ : M ≃ₜ N) (K₁ : Knot.Link (𝓡 3) N 1), (∀ t, K₁ 0 t = φ (K 0 t)) ∧ K₁.IsotopicB K' := by
  obtain ⟨U, κ, f, ν, K₁, -, -, hF, hK₁, hiso⟩ := h
  have : IsEmpty (Σ i : (∅ : Finset (Fin m)), Fin (D i).numEdges × Bool) :=
    ⟨fun x => (Finset.notMem_empty _ x.1.2).elim⟩
  have hc : GraphClasper.tubeCores (fun x : Σ i : (∅ : Finset (Fin m)),
      Fin (D i).numEdges × Bool => κ x.1 x.2) = ∅ := iUnion_of_empty _
  have hopen : IsOpenMap f := fun V hV => hF.isOpen_image hV (by simp [hc])
  obtain ⟨-, hsm, hinj, -, -, -, -, -, hcov, -⟩ := hF
  rw [hc, compl_empty] at hsm hinj hcov
  rw [iUnion_of_empty, union_empty, image_univ, range_eq_univ] at hcov
  exact ⟨(Equiv.ofBijective f ⟨injOn_univ.1 hinj, hcov⟩).toHomeomorphOfContinuousOpen
    (contMDiffOn_univ.1 hsm).continuous hopen, K₁, hK₁, hiso⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A homeomorphism that maps one knot to another preserves the colourability of the complement. -/
theorem isColourable_complement_iff_of_homeomorph [T2Space N] (φ : M ≃ₜ N)
    (h : ∀ t, K' 0 t = φ (K 0 t)) : IsColourable G K.complement ↔ IsColourable G K'.complement := by
  have hc : φ '' (K.complement : Set M) = K'.complement := by
    ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.injective.mem_set_image, SetLike.mem_coe, SetLike.mem_coe, K.mem_complement,
      K'.mem_complement]
    refine forall₂_congr fun i t => not_congr ?_
    obtain rfl := Subsingleton.elim i 0
    rw [h, φ.injective.eq_iff]
  let e : K.complement ≃ₜ K'.complement := (φ.image _).trans (Homeomorph.setCongr hc)
  exact ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩

open scoped EuclideanSpace in
/-- **Null moves keep metabelian colourability of the knots of the 3-sphere.** -/
theorem isColourable_complement_iff_of_isNullClasper
    {K K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : GraphClasper (Manifold.sphereOrientation 3) K.carrier} (hC : C.IsYGraph)
    (hn : C.IsNullClasper K)
    (h₀ : IsNullSurgeryResult K (fun _ : Fin 1 => C) ∅ (Manifold.sphereOrientation 3) K₀)
    (h₁ : IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ (Manifold.sphereOrientation 3) K₁)
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hGB : ∀ a b : G ⧸ B, a * b = b * a) :
    IsColourable G K₁.complement ↔ IsColourable G K₀.complement := by
  have hiso : ∀ {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      L.IsotopicB L' → (IsColourable G L.complement ↔ IsColourable G L'.complement) := fun h => by
    obtain ⟨φ, hφ⟩ := h.exists_homeomorph_sphere
    exact isColourable_complement_iff_of_homeomorph φ fun t => (hφ 0 t).symm
  have := Knot.Link.pathConnectedSpace_complement_knot K
  obtain ⟨φ, K₂, hK₂, h₂⟩ := exists_homeomorph_of_isNullSurgeryResult_empty h₀
  obtain ⟨K₃, h₃, h₄⟩ := exists_isColourable_complement_iff hC hn h₁ hB hGB
  rw [← hiso h₂, ← hiso h₃, ← h₄]
  exact isColourable_complement_iff_of_homeomorph φ hK₂

/-! ### Three colours -/

/-- The even permutations of three letters commute. -/
theorem alternatingGroup_three_mul_comm :
    ∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3), a * b = b * a := by
  have h : ∀ a b : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 →
    a * b = b * a := by decide
  exact fun a ha b hb => h a b ha hb

/-- The permutations of three letters commute modulo the even ones. -/
theorem quotient_alternatingGroup_three_mul_comm
    (a b : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) : a * b = b * a := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    Equiv.Perm.mem_alternatingGroup]
  simp [mul_comm, mul_left_comm]

end StatementNotions.NullType

end
