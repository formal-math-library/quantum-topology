import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.BoundaryClasses
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SidePart
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# The action on the tree of an incompressible surface has no fixed vertex

A connected π₁-injective surface in a closed 3-manifold gives a tree with one orbit of edges whose
stabilisers are the group of the surface. If a vertex were fixed, each edge would be the only one
at its other end; the side there would be a compact manifold bounded by the surface in which every
loop is homotopic to one in the surface, so all classes of the surface modulo two would extend,
and by half dies the surface would be a sphere.

## Main results

* `Canon.TwoSidedCut.exists_smul_ne`
* `Canon.TwoSidedCut.exists_smul_sym2_eq`
* `Canon.TwoSidedCut.nonempty_mulEquiv_stabilizer`
-/

noncomputable section

open Set Topology Filter MulAction
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

section Edges

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M}
  [PathConnectedSpace C.surface]

/-- The edges of a connected surface form one orbit. -/
theorem exists_smul_eq_of_connected (e e' : Piece x₀ C.surface) :
    ∃ g : FundamentalGroup M x₀, g • e = e' := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨y, hy, q, rfl⟩ := e'.exists_of
  let η := (PathConnectedSpace.somePath (⟨x, hx⟩ : C.surface) ⟨y, hy⟩).map continuous_subtype_val
  have hη : ∀ t, η t ∈ C.surface := fun t => Subtype.prop _
  refine ⟨(FundamentalGroup.fromPath (q.trans ((p.trans (qmk η)).symm)))⁻¹, ?_⟩
  rw [Piece.smul_of, inv_inv, ← Piece.of_trans hx hy _ η hη]
  refine congrArg (Piece.of hy) ?_
  show ((q.trans ((p.trans (qmk η)).symm)).trans p).trans (qmk η) = q
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
include hloc

/-- The adjacencies of the tree of a connected surface form one orbit. -/
theorem exists_smul_sym2_eq {u v u' v' : Piece x₀ C.surfaceᶜ} (h : (C.graph x₀).Adj u v)
    (h' : (C.graph x₀).Adj u' v') :
    ∃ g : FundamentalGroup M x₀, s(g • u, g • v) = s(u', v') := by
  have key : ∀ {u v}, (C.graph x₀).Adj u v → ∃ e, s(C.minus e, C.plus e) = s(u, v) := fun h => by
    rcases (C.graph_adj_iff hloc).1 h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact ⟨e, by rw [h1, h2]⟩
    · exact ⟨e, by rw [h1, h2, Sym2.eq_swap]⟩
  obtain ⟨e, he⟩ := key h
  obtain ⟨e', he'⟩ := key h'
  obtain ⟨g, rfl⟩ := C.exists_smul_eq_of_connected e e'
  refine ⟨g, ?_⟩
  rw [← he', C.minus_smul, C.plus_smul]
  simpa using congrArg (Sym2.map (g • ·)) he.symm

omit [PathConnectedSpace C.surface] in
/-- The stabiliser of an edge fixes just its two ends. -/
theorem stabilizer_ends (e : Piece x₀ C.surface) :
    stabilizer (FundamentalGroup M x₀) (C.minus e) ⊓ stabilizer _ (C.plus e) =
      stabilizer _ e :=
  Subgroup.ext fun g => ⟨fun h => C.ends_injective hloc (by rw [C.minus_smul, h.1])
    (by rw [C.plus_smul, h.2]), fun (h : g • e = e) =>
      ⟨show g • C.minus e = C.minus e by rw [← C.minus_smul, h],
        show g • C.plus e = C.plus e by rw [← C.plus_smul, h]⟩⟩

omit hloc [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- The stabiliser of an edge is the group of a π₁-injective connected surface. -/
theorem nonempty_mulEquiv_stabilizer (hinj : IsPi1Injective C.surface) (e : Piece x₀ C.surface)
    (s : C.surface) :
    Nonempty (stabilizer (FundamentalGroup M x₀) e ≃* FundamentalGroup C.surface s) := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have h : stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ)) =
      CharacterVariety.pi1Image C.surface ⟨x, hx⟩ γ :=
    Subgroup.ext fun g => Piece.smul_mk_eq_iff g hx γ
  exact ⟨(MulEquiv.subgroupCongr h).trans ((MonoidHom.ofInjective
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp
      (hinj ⟨x, hx⟩))).symm.trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath ⟨x, hx⟩ s)))⟩

end Edges

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] (C : TwoSidedCut M) [ConnectedSpace C.surface] {x₀ : M}

/-- A side of a connected π₁-injective surface on which every edge is the only one at its end
forces the surface to be a sphere. -/
private theorem nonempty_homeomorph_sphere_of_side (hM : manifoldInterior 3 M = univ)
    (hS : manifoldInterior 2 C.surface = univ) (hinj : IsPi1Injective C.surface) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b < 0) {v : Piece x₀ C.surfaceᶜ}
    (hva : ∀ e, C.side ha e = v) (hne : ∀ e, C.side hb e ≠ v)
    (hbi : Function.Injective (C.side (x₀ := x₀) hb)) :
    Nonempty (C.surface ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have hSm : IsTopologicalManifoldWithBoundary 2 C.surface :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hS
  have := hMm.locallyPathConnectedSpace
  have := hSm.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace C.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨s⟩ := (inferInstance : Nonempty C.surface)
  -- the side: the points off the surface in pieces at the end
  set O := range (C.side (x₀ := x₀) hb)
  have hO : ∀ (g : FundamentalGroup M x₀), ∀ w ∈ O, g • w ∈ O := by
    rintro g _ ⟨e, rfl⟩
    exact ⟨g • e, C.smul_side g hb e⟩
  have hbv : ∀ e : Piece x₀ C.surface, C.side (neg_ne_zero.2 hb) e = v := fun e => by
    refine Eq.trans ?_ (hva e)
    obtain ⟨x, hx, p, rfl⟩ := e.exists_of
    have ha' : 0 < -b * a := by linarith
    rw [C.side_of_out (neg_ne_zero.2 hb) ha ha' ⟨x, hx⟩ p,
      C.side_of_out ha ha (mul_self_pos.2 ha) ⟨x, hx⟩ p]
  have hin : ∀ (t : C.surface) (p : Quotient x₀ (t : M)), C.side hb (Piece.of t.2 p) ∈ O :=
    fun t p => ⟨_, rfl⟩
  have hout : ∀ (t : C.surface) (p : Quotient x₀ (t : M)),
      C.side (neg_ne_zero.2 hb) (Piece.of t.2 p) ∉ O := fun t p ⟨e, he⟩ =>
    hne e (he.trans (hbv _))
  set R := C.closedPart O
  obtain ⟨hRm, hRb⟩ := C.isTopologicalManifoldWithBoundary_closedPart hO (σ := fun _ => b)
    (fun _ => hb) hin hout hM hS (IsLocallyConstant.const b)
  have : CompactSpace R := isCompact_iff_compactSpace.1 (C.isClosed_closedPart hO).isCompact
  let f : C(C.surface, R) := ⟨inclusion subset_union_left, continuous_inclusion _⟩
  have hfr : range f = manifoldBoundary 3 R := Subtype.val_injective.image_injective <| by
    rw [hRb, ← range_comp, show Subtype.val ∘ f = (Subtype.val : C.surface → M) from rfl,
      Subtype.range_coe]
  -- and path connected
  obtain ⟨q₀⟩ := PathConnectedSpace.joined x₀ (s : M)
  have : PathConnectedSpace R := isPathConnected_iff_pathConnectedSpace.1 <|
    C.isPathConnected_closedPart hO (hin s (qmk q₀)) (by
      rintro _ ⟨e, rfl⟩
      obtain ⟨g, rfl⟩ := C.exists_smul_eq_of_connected (Piece.of s.2 (qmk q₀)) e
      exact ⟨g, (C.smul_side g hb _).symm⟩)
      fun t => ⟨b, hb, fun u hu => (C.collar_mem_closedPart_iff hO (fun _ => hb) hin hout t _).2
        (by nlinarith [mul_nonneg hu.1 (mul_self_nonneg b)])⟩
  -- loops in the side come from the surface
  let ιS : C(C.surface, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιR : C(R, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hrange : (FundamentalGroup.map ιR (f s)).range ≤ (FundamentalGroup.map ιS s).range := by
    rintro _ ⟨γ, rfl⟩
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    let l' : Path (s : M) s := l.map continuous_subtype_val
    have h := C.partVertex_trans hO (fun _ => hb) hin hout (IsLocallyConstant.const b)
      (.inl s.2) (.inl s.2) (qmk q₀) l' fun t => Subtype.prop _
    simp only [C.partVertex_of_mem _ s.2] at h
    obtain ⟨η, hη, hh⟩ := Piece.of_eq_of_iff.1 (hbi h).symm
    have hl : qmk l' = qmk η := by
      have h2 := congrArg (Path.Homotopic.Quotient.trans (qmk q₀).symm) hh
      simpa [← Path.Homotopic.Quotient.trans_assoc] using h2
    refine ⟨FundamentalGroup.fromPath (qmk
      ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
        Subtype.ext η.target⟩), ?_⟩
    exact congrArg FundamentalGroup.fromPath hl.symm
  -- so every class of the surface extends
  have hsub := subsingleton_hom_zmodTwo_of_forall_extends hRm f
    (IsEmbedding.inclusion subset_union_left) hfr s fun χ => by
      refine ⟨χ.comp ((MonoidHom.ofInjective (hinj s)).symm.toMonoidHom.comp
        ((FundamentalGroup.map ιR (f s)).codRestrict _ fun γ => hrange ⟨γ, rfl⟩)),
        MonoidHom.ext fun δ => congrArg χ ?_⟩
      refine (MonoidHom.ofInjective (hinj s)).injective ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
      rfl
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  refine nonempty_homeomorph_sphere_of_homTwoCard_eq_one hSm
    (manifoldBoundary_eq_empty_iff.2 hS) ?_
  rw [homTwoCard_eq s, Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨1⟩⟩

/-- No vertex of the tree of a connected π₁-injective surface that is no sphere in a closed
3-manifold is fixed by the whole group. -/
theorem exists_smul_ne (hM : manifoldInterior 3 M = univ)
    (hS : manifoldInterior 2 C.surface = univ) (hinj : IsPi1Injective C.surface)
    (hsph : IsEmpty (C.surface ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (v : Piece x₀ C.surfaceᶜ) : ∃ g : FundamentalGroup M x₀, g • v ≠ v := by
  by_contra! hv
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have := hMm.locallyPathConnectedSpace
  have := (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hS).locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace C.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hMm.atlas
    exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  obtain ⟨s⟩ := (inferInstance : Nonempty C.surface)
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ (s : M)
  set e₀ : Piece x₀ C.surface := Piece.of s.2 (qmk γ)
  have : Nontrivial (Piece x₀ C.surfaceᶜ) := ⟨_, _, C.minus_ne_plus_self hloc e₀⟩
  obtain ⟨u, hu⟩ := (C.isTree_graph hloc).1.preconnected.exists_adj_of_nontrivial v
  have hall : ∀ {a : ℝ} (ha : a ≠ 0) (e : Piece x₀ C.surface), C.side ha e = v →
      ∀ e', C.side ha e' = v := fun ha e he e' => by
    obtain ⟨g, rfl⟩ := C.exists_smul_eq_of_connected e e'
    rw [C.smul_side, he, hv]
  rcases (C.graph_adj_iff hloc).1 hu with ⟨e, h1, -⟩ | ⟨e, -, h2⟩
  · refine hsph.false (C.nonempty_homeomorph_sphere_of_side hM hS hinj
      (a := -1) (b := 1) (neg_ne_zero.2 one_ne_zero) one_ne_zero (by norm_num) (hall _ e h1)
      (fun e' h => C.minus_ne_plus_self hloc e' ((hall _ e h1 e').trans h.symm))
      fun e₁ e₂ h => C.ends_injective hloc ((hall _ e h1 e₁).trans (hall _ e h1 e₂).symm) h).some
  · refine hsph.false (C.nonempty_homeomorph_sphere_of_side hM hS hinj
      (a := 1) (b := -1) one_ne_zero (neg_ne_zero.2 one_ne_zero) (by norm_num) (hall _ e h2)
      (fun e' h => C.minus_ne_plus_self hloc e' (h.trans (hall _ e h2 e').symm))
      fun e₁ e₂ h => C.ends_injective hloc h ((hall _ e h2 e₁).trans (hall _ e h2 e₂).symm)).some

end Canon.TwoSidedCut

end
