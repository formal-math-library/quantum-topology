/-
Splitting marked surfaces along open and closed parts.
-/
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.SumSplit
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.PushLagrangian

/-!
# Splitting marked surfaces

A Lagrangian subgroup of a disjoint union is the direct sum of Lagrangian subgroups of the two
summands.  So a marked surface is, up to a diffeomorphism which carries the Lagrangian subgroup
over, the disjoint union of the marked surfaces on two complementary open and closed parts.
Conversely, a diffeomorphism of disjoint unions of marked surfaces which respects the summands is
the disjoint union of diffeomorphisms of marked surfaces.

## Main results

* `FarTopology.ConformalBlocks.Comparison.exists_eq_comap_inf_comap_of_isCupLagrangian`:
  Lagrangian subgroups of disjoint unions split.
* `FarTopology.ConformalBlocks.Comparison.exists_union_markedDiffeo`: marked surfaces split.
* `FarTopology.ConformalBlocks.Comparison.exists_eq_markedDiffeo_sum`: diffeomorphisms split.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.Comparison

section Lagrangian

variable {M N : BordismB.ClosedOrientedManifold 2}
  {L : Submodule ℤ (singularCohomologyB ℤ (M.sum N).carrier ℤ 1)}

/-- The restriction of classes of a disjoint union to the first summand. -/
abbrev restrictFst (M N : BordismB.ClosedOrientedManifold 2) :
    singularCohomologyB ℤ (M.sum N).carrier ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ M.carrier ℤ 1 :=
  singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier))

/-- The restriction of classes of a disjoint union to the second summand. -/
abbrev restrictSnd (M N : BordismB.ClosedOrientedManifold 2) :
    singularCohomologyB ℤ (M.sum N).carrier ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ N.carrier ℤ 1 :=
  singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier))

/-- The summand of a component of the first surface in a disjoint union. -/
theorem componentClasses_inl (x : M.carrier) :
    (M.sum N).componentClasses (Sum.inl x) =
      (M.componentClasses x).comap (restrictFst M N) ⊓ LinearMap.ker (restrictSnd M N) :=
  singularCohomologyB.ker_map_val_compl_connectedComponent_inl_eq ℤ ℤ 1 x

/-- The summand of a component of the second surface in a disjoint union. -/
theorem componentClasses_inr (y : N.carrier) :
    (M.sum N).componentClasses (Sum.inr y) =
      (N.componentClasses y).comap (restrictSnd M N) ⊓ LinearMap.ker (restrictFst M N) :=
  singularCohomologyB.ker_map_val_compl_connectedComponent_inr_eq ℤ ℤ 1 y

/-- A class of a Lagrangian subgroup of a disjoint union is the sum of two of its classes, each
of which vanishes on one of the summands. -/
theorem exists_add_eq_of_isCupLagrangian (h : (M.sum N).IsCupLagrangian L)
    {a : singularCohomologyB ℤ (M.sum N).carrier ℤ 1} (ha : a ∈ L) :
    ∃ a₁ ∈ L, ∃ a₂ ∈ L, restrictSnd M N a₁ = 0 ∧ restrictFst M N a₂ = 0 ∧ a₁ + a₂ = a := by
  obtain ⟨β, -, hsup, -⟩ := h
  have hle : L ≤ L ⊓ LinearMap.ker (restrictSnd M N) ⊔ L ⊓ LinearMap.ker (restrictFst M N) := by
    refine hsup.trans_le (iSup_le fun p => ?_)
    rcases p with x | y
    · rw [componentClasses_inl]
      exact le_sup_of_le_left (inf_le_inf_left _ inf_le_right)
    · rw [componentClasses_inr]
      exact le_sup_of_le_right (inf_le_inf_left _ inf_le_right)
  obtain ⟨a₁, h₁, a₂, h₂, hsum⟩ := Submodule.mem_sup.1 (hle ha)
  exact ⟨a₁, h₁.1, a₂, h₂.1, h₁.2, h₂.2, hsum⟩

/-- **Lagrangian subgroups of disjoint unions split**: such a subgroup consists of the classes
whose restrictions to the two summands lie in two Lagrangian subgroups of the summands, its
images under the restrictions. -/
theorem exists_eq_comap_inf_comap_of_isCupLagrangian (h : (M.sum N).IsCupLagrangian L) :
    M.IsCupLagrangian (L.map (restrictFst M N)) ∧ N.IsCupLagrangian (L.map (restrictSnd M N)) ∧
      L = (L.map (restrictFst M N)).comap (restrictFst M N) ⊓
        (L.map (restrictSnd M N)).comap (restrictSnd M N) := by
  have hinj := fun a => singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
    (X := M.carrier) (Y := N.carrier) ℤ ℤ 1 a
  have hsurj := fun a b => singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    (X := M.carrier) (Y := N.carrier) ℤ ℤ 1 a b
  have hl : ∀ z, restrictSnd M N z = 0 → (z ∈ L ↔ restrictFst M N z ∈ L.map (restrictFst M N)) := by
    refine fun z hz => ⟨Submodule.mem_map_of_mem, ?_⟩
    rintro ⟨w, hw, hwz⟩
    obtain ⟨w₁, hw₁, w₂, -, hr, hl₂, rfl⟩ := exists_add_eq_of_isCupLagrangian h hw
    rw [map_add, hl₂, add_zero] at hwz
    exact (sub_eq_zero.1 (hinj (w₁ - z)
      ((map_sub (restrictFst M N) w₁ z).trans (sub_eq_zero.2 hwz))
      ((map_sub (restrictSnd M N) w₁ z).trans (by rw [hr, hz, sub_zero])))) ▸ hw₁
  have hr : ∀ z, restrictFst M N z = 0 → (z ∈ L ↔ restrictSnd M N z ∈ L.map (restrictSnd M N)) := by
    refine fun z hz => ⟨Submodule.mem_map_of_mem, ?_⟩
    rintro ⟨w, hw, hwz⟩
    obtain ⟨w₁, -, w₂, hw₂, hr₁, hl₂, rfl⟩ := exists_add_eq_of_isCupLagrangian h hw
    rw [map_add, hr₁, zero_add] at hwz
    exact (sub_eq_zero.1 (hinj (w₂ - z)
      ((map_sub (restrictFst M N) w₂ z).trans (by rw [hl₂, hz, sub_zero]))
      ((map_sub (restrictSnd M N) w₂ z).trans (sub_eq_zero.2 hwz)))) ▸ hw₂
  have hsum : ∀ a ∈ L, ∀ b ∈ L, ∀ z, restrictFst M N z = restrictFst M N a →
      restrictSnd M N z = restrictSnd M N b → z ∈ L := by
    intro a ha b hb z hza hzb
    obtain ⟨a₁, ha₁, a₂, -, ha₁r, ha₂l, rfl⟩ := exists_add_eq_of_isCupLagrangian h ha
    obtain ⟨b₁, -, b₂, hb₂, hb₁r, hb₂l, rfl⟩ := exists_add_eq_of_isCupLagrangian h hb
    refine (sub_eq_zero.1 (hinj (a₁ + b₂ - z) ?_ ?_)) ▸ add_mem ha₁ hb₂
    · refine (map_sub (restrictFst M N) _ _).trans ?_
      rw [hza, map_add, map_add, hb₂l, ha₂l, sub_self]
    · refine (map_sub (restrictSnd M N) _ _).trans ?_
      rw [hzb, map_add, map_add, hb₁r, ha₁r, sub_self]
  obtain ⟨β₁, hβ₁⟩ := CurveGlueing.exists_isCupPairing_one ℤ M
  obtain ⟨β₂, hβ₂⟩ := CurveGlueing.exists_isCupPairing_one ℤ N
  obtain ⟨β, hβ, hsup, hlag⟩ := h
  obtain rfl : β = singularCohomologyB.sumForm β₁ β₂ := hβ.eq (hβ₁.sumForm hβ₂)
  refine ⟨⟨β₁, hβ₁, ?_, fun x => ?_⟩, ⟨β₂, hβ₂, ?_, fun y => ?_⟩, ?_⟩
  · refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
    conv_lhs => rw [hsup]
    rw [Submodule.map_iSup, iSup_le_iff]
    rintro (x | y) _ ⟨z, ⟨hz, hzp⟩, rfl⟩
    · rw [componentClasses_inl] at hzp
      exact Submodule.mem_iSup_of_mem x ⟨Submodule.mem_map_of_mem hz, hzp.1⟩
    · rw [componentClasses_inr] at hzp
      rw [LinearMap.mem_ker.1 hzp.2]
      exact zero_mem _
  · have hx := (LinearMap.BilinForm.isLagrangianB_restrict_comap_congr _
      (componentClasses_inl (N := N) x) L).1 (hlag (Sum.inl x))
    refine (LinearMap.BilinForm.isLagrangianB_restrict_comap_inf_ker_iff (fun a => hsurj a 0)
      (fun a b ha => ?_) _ _ L hl).1 hx
    change β₁ (restrictFst M N a) (restrictFst M N b) +
      β₂ (restrictSnd M N a) (restrictSnd M N b) = _
    rw [show restrictSnd M N a = 0 from ha, map_zero, LinearMap.zero_apply, add_zero]
    rfl
  · refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
    conv_lhs => rw [hsup]
    rw [Submodule.map_iSup, iSup_le_iff]
    rintro (x | y) _ ⟨z, ⟨hz, hzp⟩, rfl⟩
    · rw [componentClasses_inl] at hzp
      rw [LinearMap.mem_ker.1 hzp.2]
      exact zero_mem _
    · rw [componentClasses_inr] at hzp
      exact Submodule.mem_iSup_of_mem y ⟨Submodule.mem_map_of_mem hz, hzp.1⟩
  · have hy := (LinearMap.BilinForm.isLagrangianB_restrict_comap_congr _
      (componentClasses_inr (M := M) y) L).1 (hlag (Sum.inr y))
    refine (LinearMap.BilinForm.isLagrangianB_restrict_comap_inf_ker_iff
      (fun b => (hsurj 0 b).imp fun _ h => ⟨h.2, h.1⟩) (fun a b ha => ?_) _ _ L hr).1 hy
    change β₁ (restrictFst M N a) (restrictFst M N b) +
      β₂ (restrictSnd M N a) (restrictSnd M N b) = _
    rw [show restrictFst M N a = 0 from ha, map_zero, LinearMap.zero_apply, zero_add]
    rfl
  · refine le_antisymm (fun z hz => ⟨Submodule.mem_map_of_mem hz, Submodule.mem_map_of_mem hz⟩) ?_
    rintro z ⟨⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩
    exact hsum a ha b hb z haz.symm hbz.symm

end Lagrangian

/-- A closed oriented surface is the disjoint union of two closed oriented surfaces, one of
which maps onto a given open and closed subset and the other onto its complement. -/
theorem exists_diffeomorph_sum_of_isClopen (Z : BordismB.ClosedOrientedManifold 2)
    (W : Set Z.carrier) (hW : IsClopen W) :
    ∃ (M N : BordismB.ClosedOrientedManifold 2)
      (φ : (M.sum N).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Z.carrier),
      (M.sum N).orientation.Preserves Z.orientation φ ∧
        range (φ ∘ Sum.inl) = W ∧ range (φ ∘ Sum.inr) = Wᶜ := by
  let U : TopologicalSpace.Opens Z.carrier := ⟨W, hW.2⟩
  let V : TopologicalSpace.Opens Z.carrier := ⟨Wᶜ, hW.1.isOpen_compl⟩
  let f : U ⊕ V → Z.carrier := Sum.elim Subtype.val Subtype.val
  have hbij : Bijective f := by
    refine ⟨Injective.sumElim Subtype.val_injective Subtype.val_injective fun a b h => ?_,
      fun z => ?_⟩
    · have hb : (b : Z.carrier) ∈ Wᶜ := b.2
      exact hb (h ▸ a.2)
    · by_cases hz : z ∈ W
      · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
      · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩
  have hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f :=
    ContMDiff.sumElim contMDiff_subtype_val contMDiff_subtype_val
  have hd : ∀ p, Bijective (mfderiv (𝓡 2) (𝓡 2) f p) := by
    rintro (a | a)
    · rw [← Manifold.mfderiv_comp_inl f a,
        show f ∘ Sum.inl = (Subtype.val : U → Z.carrier) from rfl,
        Manifold.mfderiv_opens_subtype_val]
      exact bijective_id
    · rw [← Manifold.mfderiv_comp_inr f a,
        show f ∘ Sum.inr = (Subtype.val : V → Z.carrier) from rfl,
        Manifold.mfderiv_opens_subtype_val]
      exact bijective_id
  have hpres : ((Z.orientation.restrictOpens U).sum (Z.orientation.restrictOpens V)).Preserves
      Z.orientation f :=
    (Manifold.Orientation.preserves_sum_iff _ _ _ f).2
      ⟨Z.orientation.restrictOpens_preserves U, Z.orientation.restrictOpens_preserves V⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ((Z.restrictOpens U hW.1).sum
      (Z.restrictOpens V hW.2.isClosed_compl)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Z.carrier, ⇑φ = f :=
    Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hf hbij hd
  refine ⟨_, _, φ, hφ ▸ hpres, ?_, ?_⟩
  · rw [hφ]
    exact Subtype.range_val
  · rw [hφ]
    exact Subtype.range_val

/-- **A marked surface splits** along every open and closed part: it is the image of a disjoint
union of two marked surfaces under a diffeomorphism of marked surfaces which carries the first
summand onto the part and the Lagrangian subgroup onto that of the surface. -/
theorem exists_union_markedDiffeo (Z : MarkedSurface) (U : Set Z.surface.carrier)
    (hU : IsClopen U) :
    ∃ (S T : MarkedSurface) (φ : Morphism.MarkedDiffeo (S.union T) Z),
      range (φ.1 ∘ Sum.inl) = U ∧ range (φ.1 ∘ Sum.inr) = Uᶜ ∧
        Morphism.push (Quot.mk _ φ) (S.union T).lagrangian = Z.lagrangian := by
  classical
  obtain ⟨M, N, φ, hφ, hfst, hsnd⟩ := exists_diffeomorph_sum_of_isClopen Z.surface U hU
  -- the Lagrangian subgroup, carried to the disjoint union
  obtain ⟨L₀, hL₀⟩ := CurveGlueing.exists_isCupLagrangian (M.sum N)
  let S₀ : MarkedSurface := ⟨M.sum N, ∅, fun p => absurd p.2 (Finset.notMem_empty _), L₀, hL₀⟩
  let Z₀ : MarkedSurface := ⟨Z.surface, ∅, fun p => absurd p.2 (Finset.notMem_empty _),
    Z.lagrangian, Z.isIntegralLagrangian⟩
  let ψ : Morphism.MarkedDiffeo Z₀ S₀ := ⟨φ.symm, hφ.diffeomorph_symm, by simp [S₀, Z₀],
    fun p => absurd p.2 (Finset.notMem_empty _)⟩
  obtain ⟨hM, hN, hsplit⟩ := exists_eq_comap_inf_comap_of_isCupLagrangian
    (M := M) (N := N) (isCupLagrangian_push (Quot.mk _ ψ) Z.isIntegralLagrangian)
  -- the marked surfaces on the two parts
  let i : M.carrier → (M.sum N).carrier := Sum.inl
  let j : N.carrier → (M.sum N).carrier := Sum.inr
  have hinl : Injective (φ ∘ i) := φ.injective.comp Sum.inl_injective
  have hinr : Injective (φ ∘ j) := φ.injective.comp Sum.inr_injective
  let D : ∀ x : (M.sum N).carrier,
      TangentSpace (𝓡 2) x ≃ₗ[ℝ] TangentSpace (𝓡 2) (φ x) := fun x =>
    (φ.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero x).toLinearEquiv
  let S : MarkedSurface :=
    { surface := M
      points := Z.points.preimage (φ ∘ i) hinl.injOn
      ray := fun a => Module.Ray.map (D (i a.1)).symm
        (Z.ray ⟨φ (i a.1), (Finset.mem_preimage (hf := hinl.injOn)).1 a.2⟩)
      lagrangian := _
      isIntegralLagrangian := hM }
  let T : MarkedSurface :=
    { surface := N
      points := Z.points.preimage (φ ∘ j) hinr.injOn
      ray := fun a => Module.Ray.map (D (j a.1)).symm
        (Z.ray ⟨φ (j a.1), (Finset.mem_preimage (hf := hinr.injOn)).1 a.2⟩)
      lagrangian := _
      isIntegralLagrangian := hN }
  have hmem : ∀ p, p ∈ (S.union T).points ↔ φ p ∈ Z.points := by
    rintro (a | b)
    · exact Finset.inl_mem_disjSum.trans (Finset.mem_preimage (hf := hinl.injOn))
    · exact Finset.inr_mem_disjSum.trans (Finset.mem_preimage (hf := hinr.injOn))
  have hφ' : Morphism.IsMarkedDiffeo (S.union T) Z φ := by
    refine ⟨hφ, Set.ext fun z => ⟨?_, fun hz => ?_⟩, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hmem p).1 hp
    · exact ⟨φ.symm z, (hmem _).2 (by rw [φ.apply_symm_apply]; exact hz), φ.apply_symm_apply z⟩
    · rintro ⟨(a | b), h⟩ hp <;>
        exact ((Module.Ray.map _).apply_symm_apply _).symm
  refine ⟨S, T, ⟨φ, hφ'⟩, hfst, hsnd, ?_⟩
  show (S.union T).lagrangian.comap _ = _
  rw [show (S.union T).lagrangian = Morphism.push (Quot.mk _ ψ) Z.lagrangian from hsplit.symm]
  refine Submodule.ext fun z => ?_
  show singularCohomologyB.map ℤ ℤ 1 ⟨φ.symm, φ.symm.continuous⟩
    (singularCohomologyB.map ℤ ℤ 1 ⟨φ, φ.continuous⟩ z) ∈ Z.lagrangian ↔ _
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    show (⟨φ, φ.continuous⟩ : C((M.sum N).carrier, Z.surface.carrier)).comp
      ⟨φ.symm, φ.symm.continuous⟩ = ContinuousMap.id _ from
      ContinuousMap.ext φ.apply_symm_apply,
    singularCohomologyB.map_id]
  rfl

/-- **Diffeomorphisms of disjoint unions split**: one which carries a point of a connected first
summand into the connected first summand of the target is the disjoint union of two. -/
theorem exists_eq_markedDiffeo_sum {S T S' T' : MarkedSurface} [ConnectedSpace S.surface.carrier]
    [ConnectedSpace S'.surface.carrier] (f : Morphism.MarkedDiffeo (S.union T) (S'.union T'))
    {x₀ : S.surface.carrier}
    (h₀ : f.1 (Sum.inl x₀) ∈ range (Sum.inl : S'.surface.carrier → _ ⊕ T'.surface.carrier)) :
    ∃ (f₁ : Morphism.MarkedDiffeo S S') (f₂ : Morphism.MarkedDiffeo T T'), f = f₁.sum f₂ := by
  obtain ⟨g₁, g₂, h₁, h₂, hf⟩ :=
    BordismB.ClosedOrientedManifold.exists_sumCongr_of_mem_range_inl f.1 f.2.1 h₀
  have hl : ∀ a, f.1 (Sum.inl a) = Sum.inl (g₁ a) := fun a => by rw [hf]; rfl
  have hr : ∀ b, f.1 (Sum.inr b) = Sum.inr (g₂ b) := fun b => by rw [hf]; rfl
  have m₁ : ∀ a, g₁ a ∈ S'.points ↔ a ∈ S.points := fun a => by
    have h := f.2.apply_mem_points_iff (Sum.inl a)
    rw [hl] at h
    exact Finset.inl_mem_disjSum.symm.trans (h.trans Finset.inl_mem_disjSum)
  have m₂ : ∀ b, g₂ b ∈ T'.points ↔ b ∈ T.points := fun b => by
    have h := f.2.apply_mem_points_iff (Sum.inr b)
    rw [hr] at h
    exact Finset.inr_mem_disjSum.symm.trans (h.trans Finset.inr_mem_disjSum)
  have e₁ : Morphism.IsMarkedDiffeo S S' g₁ := by
    refine ⟨h₁, Set.ext fun z => ⟨?_, fun hz => ?_⟩, fun p hp => ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact (m₁ a).2 ha
    · exact ⟨g₁.symm z, (m₁ _).1 (by rw [g₁.apply_symm_apply]; exact hz), g₁.apply_symm_apply z⟩
    · obtain ⟨hm, hray⟩ := f.2.ray_eq (sumInl S T p)
      refine ((Morphism.ray_congr (S'.union T') (hl p.1) hm
        (Finset.inl_mem_disjSum.2 hp)).symm.trans hray).trans ?_
      change Module.Ray.map _ (S.ray p) = _
      generalize S.ray p = V
      induction V using Module.Ray.ind with
      | h v hv =>
        erw [Module.Ray.map_apply, Module.Ray.map_apply]
        congr 1
        change mfderiv (𝓡 2) (𝓡 2) f.1 (Sum.inl p.1) v = mfderiv (𝓡 2) (𝓡 2) g₁ p.1 v
        erw [← Manifold.mfderiv_comp_inl]
        have e : mfderiv (𝓡 2) (𝓡 2) (f.1 ∘ Sum.inl) p.1 =
            mfderiv (𝓡 2) (𝓡 2)
              ((Sum.inl : _ → (S'.union T').surface.carrier) ∘ g₁) p.1 := by
          rw [show f.1 ∘ Sum.inl = Sum.inl ∘ g₁ from funext hl]
          rfl
        erw [e]
        erw [Manifold.mfderiv_inl_comp g₁ p.1]
        rfl
  have e₂ : Morphism.IsMarkedDiffeo T T' g₂ := by
    refine ⟨h₂, Set.ext fun z => ⟨?_, fun hz => ?_⟩, fun p hp => ?_⟩
    · rintro ⟨b, hb, rfl⟩
      exact (m₂ b).2 hb
    · exact ⟨g₂.symm z, (m₂ _).1 (by rw [g₂.apply_symm_apply]; exact hz), g₂.apply_symm_apply z⟩
    · obtain ⟨hm, hray⟩ := f.2.ray_eq (sumInr S T p)
      refine ((Morphism.ray_congr (S'.union T') (hr p.1) hm
        (Finset.inr_mem_disjSum.2 hp)).symm.trans hray).trans ?_
      change Module.Ray.map _ (T.ray p) = _
      generalize T.ray p = V
      induction V using Module.Ray.ind with
      | h v hv =>
        erw [Module.Ray.map_apply, Module.Ray.map_apply]
        congr 1
        change mfderiv (𝓡 2) (𝓡 2) f.1 (Sum.inr p.1) v = mfderiv (𝓡 2) (𝓡 2) g₂ p.1 v
        erw [← Manifold.mfderiv_comp_inr]
        have e : mfderiv (𝓡 2) (𝓡 2) (f.1 ∘ Sum.inr) p.1 =
            mfderiv (𝓡 2) (𝓡 2)
              ((Sum.inr : _ → (S'.union T').surface.carrier) ∘ g₂) p.1 := by
          rw [show f.1 ∘ Sum.inr = Sum.inr ∘ g₂ from funext hr]
          rfl
        erw [e]
        erw [Manifold.mfderiv_inr_comp g₂ p.1]
        rfl
  exact ⟨⟨g₁, e₁⟩, ⟨g₂, e₂⟩, Subtype.ext hf⟩

end FarTopology.ConformalBlocks.Comparison
