import Canon.Other.Proofs.CharacterVariety.AssociatedSurface
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.TreeAction
import Canon.Other.Proofs.Lemmas.CharacterVariety.PeripheralSlope
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Curve

/-!
# Boundary curves of associated surfaces

A loop in a surface associated to the action at a lift of an ideal point fixes an edge of the
tree, so its trace is regular at the point. On a torus boundary with an unbounded trace, an
essential simple closed curve of the surface therefore has the slope of regular trace, and so do
the boundary circles of a properly embedded surface, when none of them is null.
-/

open scoped MatrixGroups

namespace Canon.CharacterVariety

/-- On a space homeomorphic to the torus a simple closed curve of non-trivial class has primitive
class at every base point. -/
theorem isPrimitiveClass_curveClass {T : Type*} [TopologicalSpace T] (φ : T ≃ₜ Torus) {x₀ : T}
    (c : C(Circle, T)) (hc : Function.Injective c) (γ : Path x₀ (c 1)) (h1 : curveClass c ≠ 1) :
    IsPrimitiveClass
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (curveClass c)) := by
  let F : C(T, Torus) := φ
  have hcls : curveClass (F.comp c) = FundamentalGroup.map F (c 1) (curveClass c) :=
    fundamentalGroup_map_comp F c _
  have hne : curveClass (F.comp c) ≠ 1 := by
    intro h
    refine h1 ?_
    have hsymm :=
      congrArg (FundamentalGroup.map (φ.symm : C(Torus, T)) (F (c 1))) (hcls.symm.trans h)
    rw [← fundamentalGroup_map_comp] at hsymm
    replace hsymm := hsymm.trans (map_one (FundamentalGroup.map (φ.symm : C(Torus, T)) (F (c 1))))
    have hid : ((φ.symm : C(Torus, T)).comp F) = ContinuousMap.id T :=
      ContinuousMap.ext φ.symm_apply_apply
    have : ∀ G : C(T, T), G = ContinuousMap.id T →
        FundamentalGroup.map G (c 1) (curveClass c) = 1 → curveClass c = 1 := by
      rintro _ rfl h'
      rwa [fundamentalGroup_map_id] at h'
    exact this _ hid hsymm
  refine ⟨fun h => h1 ?_, fun b n hb => ?_⟩
  · exact ((MulEquiv.symm_apply_eq _).mp h).trans (map_one _)
  refine curveClass_torus_primitive (F.comp c) (φ.injective.comp hc) hne
    (FundamentalGroup.map F (c 1) (FundamentalGroup.fundamentalGroupMulEquivOfPath γ b)) n ?_
  have hbc : FundamentalGroup.fundamentalGroupMulEquivOfPath γ b ^ n = curveClass c := by
    rw [← map_zpow, hb, MulEquiv.apply_symm_apply]
  rw [hcls, ← hbc]
  exact (map_zpow _ _ _).symm

variable {N : Type*} [TopologicalSpace N] {x₀ : manifoldBoundary 3 N}
  {P : Ideal (coordinateRing (FundamentalGroup N (x₀ : N)))} [P.IsPrime]
  {x : ValuationSubring P.ResidueField}
  {Q : Ideal (representationRing (FundamentalGroup N (x₀ : N)))} [Q.IsPrime]
  {y : ValuationSubring Q.ResidueField} {S : Set N}

/-- The peripheral class of a boundary loop that lies in an associated surface has regular trace
at the ideal point. -/
theorem IsLift.isRegularAt_curveClass (h : IsLift P x Q y)
    (hS : PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S)
    (c : C(Circle, manifoldBoundary 3 N)) (hc : ∀ u, (c u : N) ∈ S) (γ : Path x₀ (c 1)) :
    IsRegularAt P x (regularTraceFunction _
      (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 N, N)) x₀
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (curveClass c)))) := by
  set incl : C(manifoldBoundary 3 N, N) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨v, w, -, hfix⟩ := hS.surface_fixesEdge (c 1 : N) (hc 1) (γ.map continuous_subtype_val)
  refine h.isRegularAt_of_fixed (v := v) (hfix _ ?_).1
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hmem : ∀ u, (c u : N) ∈ connectedComponentIn S (c 1 : N) := fun u =>
    (isPreconnected_range (continuous_subtype_val.comp c.continuous)).subset_connectedComponentIn
      (x := (c 1 : N)) ⟨1, rfl⟩ (by rintro _ ⟨u', rfl⟩; exact hc u') ⟨u, rfl⟩
  let c' : C(Circle, connectedComponentIn S (c 1 : N)) :=
    ⟨fun u => ⟨c u, hmem u⟩, (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
  refine MonoidHom.mem_range.mpr ⟨curveClass c', ?_⟩
  have hmap : FundamentalGroup.map incl (c 1) (curveClass c) =
      FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S (c 1 : N), N)) (c' 1)
        (curveClass c') := by
    rw [curveClass, curveClass, ← fundamentalGroup_map_comp, ← fundamentalGroup_map_comp]
    rfl
  rw [MonoidHom.comp_apply]
  refine (MulEquiv.symm_apply_eq _).mpr ?_
  refine hmap.symm.trans ?_
  rw [← map_equivOfPath incl γ, MulEquiv.apply_symm_apply]

/-- When an associated surface misses a connected boundary, all peripheral traces are regular at
the ideal point. -/
theorem IsLift.isRegularAt_of_disjoint (h : IsLift P x Q y)
    (hS : PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S)
    (hdisj : S ∩ manifoldBoundary 3 N = ∅) [ConnectedSpace (manifoldBoundary 3 N)]
    (a : FundamentalGroup (manifoldBoundary 3 N) x₀) :
    IsRegularAt P x (regularTraceFunction _ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 N, N)) x₀ a)) := by
  have hout : ∀ p : manifoldBoundary 3 N, (p : N) ∈ Sᶜ := fun p hp =>
    Set.eq_empty_iff_forall_notMem.mp hdisj p ⟨hp, p.2⟩
  obtain ⟨v, hfix⟩ := hS.complement_fixesVertex (x₀ : N) (hout x₀) (Path.refl _)
  refine h.isRegularAt_of_fixed (v := v) (hfix _ ?_)
  have hmem : ∀ p : manifoldBoundary 3 N, (p : N) ∈ connectedComponentIn Sᶜ (x₀ : N) := fun p =>
    (isPreconnected_range continuous_subtype_val).subset_connectedComponentIn
      (x := (x₀ : N)) ⟨x₀, rfl⟩ (by rintro _ ⟨q, rfl⟩; exact hout q) ⟨p, rfl⟩
  let f : C(manifoldBoundary 3 N, connectedComponentIn Sᶜ (x₀ : N)) :=
    ⟨fun p => ⟨p, hmem p⟩, continuous_subtype_val.subtype_mk _⟩
  refine MonoidHom.mem_range.mpr ⟨FundamentalGroup.map f x₀ a, ?_⟩
  rw [MonoidHom.comp_apply]
  refine (MulEquiv.symm_apply_eq _).mpr ?_
  exact (fundamentalGroup_map_comp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn Sᶜ (x₀ : N), N)) f a).symm.trans
    (equivOfPath_refl _).symm

/-- On a torus boundary, every essential simple closed curve lying in an associated surface has
the slope `a`, when the peripheral elements of regular trace are the powers of `a`. -/
theorem IsLift.hasClassUpToSign (h : IsLift P x Q y)
    (hT : Nonempty (manifoldBoundary 3 N ≃ₜ Torus))
    (hS : PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S)
    {a : FundamentalGroup (manifoldBoundary 3 N) x₀}
    (hgen : ∀ b, IsRegularAt P x (regularTraceFunction _ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 N, N)) x₀ b)) →
        ∃ n : ℤ, a ^ n = b)
    (c : C(Circle, manifoldBoundary 3 N)) (hc : Topology.IsEmbedding c)
    (hcS : ∀ u, (c u : N) ∈ S) (h1 : curveClass c ≠ 1) :
    HasClassUpToSign (Set.range c) a := by
  obtain ⟨φ⟩ := hT
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace (manifoldBoundary 3 N) :=
    φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  let γ := PathConnectedSpace.somePath x₀ (c 1)
  refine ⟨c, hc, rfl, γ, ?_⟩
  obtain ⟨n, hn⟩ := hgen _ (h.isRegularAt_curveClass hS c hcS γ)
  rcases (isPrimitiveClass_curveClass φ c hc.injective γ h1).2 a n hn with rfl | rfl
  · exact .inl (by rw [← hn, zpow_one])
  · exact .inr (by rw [← hn, zpow_neg_one])

/-- On a torus boundary, if no boundary circle of a properly embedded associated surface is null,
each component of its trace there has the slope `a`, when the peripheral elements of regular trace
are the powers of `a`. -/
theorem IsLift.hasClassUpToSign_component [T2Space N] [CompactSpace N] (h : IsLift P x Q y)
    (hT : Nonempty (manifoldBoundary 3 N ≃ₜ Torus))
    (hS : PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S)
    (hemb : IsProperlyEmbeddedSurface S)
    {a : FundamentalGroup (manifoldBoundary 3 N) x₀}
    (hgen : ∀ b, IsRegularAt P x (regularTraceFunction _ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 N, N)) x₀ b)) →
        ∃ n : ℤ, a ^ n = b)
    (hess : ∀ c : C(Circle, manifoldBoundary 3 N), Topology.IsEmbedding c →
      (∀ u, (c u : N) ∈ S) → curveClass c ≠ 1)
    {z : manifoldBoundary 3 N} (hz : (z : N) ∈ S) :
    HasClassUpToSign (connectedComponentIn (Subtype.val ⁻¹' S) z) a := by
  obtain ⟨c, hc, hrange⟩ := hemb.exists_boundary_circle hz
  have hcS : ∀ u, (c u : N) ∈ S := fun u =>
    connectedComponentIn_subset (Subtype.val ⁻¹' S) z (hrange.subset ⟨u, rfl⟩)
  rw [← hrange]
  exact h.hasClassUpToSign hT hS hgen c hc hcS (hess c hc hcS)

end Canon.CharacterVariety
