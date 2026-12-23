/-
Coning the boundary components of a 3-manifold is the same as collapsing them.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# Cones on the boundary components

A compact 3-manifold gives a pseudo-manifold by attaching a cone to each component of its boundary.
Since the boundary has a collar, this is the space in which the components are collapsed to points.

## Main results

* `BoundaryCollapse.exists_homeomorph_cones`: the two spaces are homeomorphic, with the vertices of
  the cones as the collapsed components.
-/

open Set TopManifold Topology
open scoped Manifold unitInterval

namespace BoundaryCollapse

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Collapsing identifies only points of one boundary component. -/
private theorem eq_or_mem_of_mk_eq {a b : M}
    (h : (Quot.mk _ a : BoundaryCollapse M) = Quot.mk _ b) :
    a = b ∨ a ∈ (𝓡∂ 3).boundary M ∧ b ∈ connectedComponentIn ((𝓡∂ 3).boundary M) a := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b h => exact .inr h
  | refl => exact .inl rfl
  | symm a b _ ih =>
    obtain rfl | ⟨ha, hb⟩ := ih
    · exact .inl rfl
    · exact .inr ⟨connectedComponentIn_subset _ _ hb,
        connectedComponentIn_eq hb ▸ mem_connectedComponentIn ha⟩
  | trans a b c _ _ ih ih' =>
    obtain rfl | ⟨ha, hb⟩ := ih
    · exact ih'
    obtain rfl | ⟨hb', hc⟩ := ih'
    · exact .inr ⟨ha, hb⟩
    · exact .inr ⟨ha, connectedComponentIn_eq hb ▸ hc⟩

/-- **Coning each boundary component gives the same space.**  The manifold `M` with a cone attached
to each component of its boundary is the cylinder `∂M × [0, 1]` glued to `M` along `∂M × 0`, with
the components of `∂M × 1` collapsed to points.  It is homeomorphic to `M` with the components of
its boundary collapsed, and the vertex of each cone goes to the point of the component. -/
theorem exists_homeomorph_cones [CompactSpace M] [T2Space M] :
    ∃ e : Quot (fun p q : M ⊕ (𝓡∂ 3).boundary M × I =>
        (∃ x : (𝓡∂ 3).boundary M, p = .inl x.1 ∧ q = .inr (x, 0)) ∨
          ∃ x y, y ∈ connectedComponent x ∧ p = .inr (x, 1) ∧ q = .inr (y, 1)) ≃ₜ
        BoundaryCollapse M,
      ∀ x : (𝓡∂ 3).boundary M, e (Quot.mk _ (.inr (x, 1))) = Quot.mk _ x.1 := by
  have hb := boundary_eq_modelBoundary (n := 3) (X := M)
  have hM : IsTopologicalManifold 3 M :=
    isTopologicalManifold_of_compactSpace fun x => ⟨_, mem_chart_source _ x⟩
  have hY : IsClosed ((𝓡∂ 3).boundary M) :=
    hb ▸ isClosed_boundary_of_forall_exists_chart fun x => ⟨_, mem_chart_source _ x⟩
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1 hY.isCompact
  -- the cylinder is absorbed by a collar
  obtain ⟨h, hh⟩ : ∃ h : underGraph ((𝓡∂ 3).boundary M) (fun _ => -1) ≃ₜ M,
      ∀ z, z.1.1 ∈ (𝓡∂ 3).boundary M → z.1.2 = -1 → h z = z.1.1 :=
    hb ▸ exists_homeomorph_underGraph hM continuous_const fun _ => by norm_num
  let φ : M ⊕ (𝓡∂ 3).boundary M × I → underGraph ((𝓡∂ 3).boundary M) fun _ => -1 :=
    Sum.elim (fun x => ⟨(x, 0), .inl rfl⟩) fun p => ⟨(p.1.1, -p.2.1),
      .inr ⟨p.1.2, neg_le_neg p.2.2.2, neg_nonpos.2 p.2.2.1⟩⟩
  have hφ : Continuous φ := .sumElim (by fun_prop) (by fun_prop)
  have hφs : Function.Surjective φ := by
    rintro ⟨⟨x, t⟩, h0 | ⟨hx, h1, h0⟩⟩
    · exact ⟨.inl x, Subtype.ext (Prod.ext rfl h0.symm)⟩
    · exact ⟨.inr (⟨x, hx⟩, ⟨-t, neg_nonneg.2 h0, neg_le.1 h1⟩),
        Subtype.ext (Prod.ext rfl (neg_neg t))⟩
  have hone : ∀ x : (𝓡∂ 3).boundary M, h (φ (.inr (x, 1))) = x := fun x => hh _ x.2 rfl
  have hq : IsQuotientMap (Quot.mk _ ∘ h ∘ φ : _ → BoundaryCollapse M) :=
    isQuotientMap_quot_mk.comp (h.isQuotientMap.comp (hφ.isClosedMap.isQuotientMap hφ hφs))
  let r := fun p q : M ⊕ (𝓡∂ 3).boundary M × I =>
    (∃ x : (𝓡∂ 3).boundary M, p = .inl x.1 ∧ q = .inr (x, 0)) ∨
      ∃ x y, y ∈ connectedComponent x ∧ p = .inr (x, 1) ∧ q = .inr (y, 1)
  have hr : ∀ p q, φ p = φ q → Quot.mk r p = Quot.mk r q := by
    have hxp : ∀ x p, φ (.inl x) = φ (.inr p) → Quot.mk r (.inl x) = Quot.mk r (.inr p) := by
      rintro x ⟨y, t⟩ h
      obtain ⟨rfl, ht⟩ := Prod.mk_inj.1 (congrArg Subtype.val h)
      obtain rfl : t = 0 := Subtype.ext (neg_eq_zero.1 ht.symm)
      exact Quot.sound (.inl ⟨y, rfl, rfl⟩)
    rintro (x | ⟨x, t⟩) (y | ⟨y, u⟩) h
    · exact congrArg _ (congrArg _ (congrArg (fun z => z.1.1) h))
    · exact hxp _ _ h
    · exact (hxp _ _ h.symm).symm
    · obtain ⟨hx, ht⟩ := Prod.mk_inj.1 (congrArg Subtype.val h)
      exact congrArg _ (congrArg _ (Prod.ext (Subtype.ext hx) (Subtype.ext (neg_inj.1 ht))))
  let e : Quot r → BoundaryCollapse M := Quot.lift (Quot.mk _ ∘ h ∘ φ) (by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
    · exact congrArg (Quot.mk _ ∘ h) (Subtype.ext (Prod.ext rfl neg_zero.symm))
    · refine (congrArg (Quot.mk _) (hone x)).trans (.trans (Quot.sound ⟨x.2, ?_⟩)
        (congrArg (Quot.mk _) (hone y)).symm)
      rw [connectedComponentIn_eq_image x.2]
      exact mem_image_of_mem _ hxy)
  have he : IsQuotientMap e := hq.of_comp continuous_quot_mk
    (continuous_quot_lift _ hq.continuous)
  have hinj : Function.Injective e := by
    rintro ⟨p⟩ ⟨q⟩ hpq
    obtain hpq | ⟨hp, hpq⟩ := eq_or_mem_of_mk_eq hpq
    · exact hr p q (h.injective hpq)
    rw [connectedComponentIn_eq_image hp] at hpq
    obtain ⟨y, hy, hyq⟩ := hpq
    exact (hr p _ (h.injective (hone ⟨_, hp⟩).symm)).trans
      ((Quot.sound (.inr ⟨_, y, hy, rfl, rfl⟩)).trans (hr _ q (h.injective ((hone y).trans hyq))))
  exact ⟨(Equiv.ofBijective e ⟨hinj, he.surjective⟩).toHomeomorph fun s => he.isOpen_preimage,
    fun x => congrArg (Quot.mk _) (hone x)⟩

end BoundaryCollapse
