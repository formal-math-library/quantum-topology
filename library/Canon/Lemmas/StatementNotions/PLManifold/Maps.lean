import Canon.Lemmas.StatementNotions.PLBlobs.Summands
import Canon.StatementNotions.PLHomeoGluing

/-!
# Maps on disjoint unions and on glued manifolds

Continuous maps on the parts of a disjoint union or of a gluing give continuous maps on the whole.
An injective map between compact manifolds of the same dimension preserves boundary points where its
image is a neighbourhood.  The image of the boundary under a gluing is nowhere dense.
-/

open Set Topology

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- A disjoint union is homeomorphic to the topological one. -/
def Manifold.IsSum.homeomorph {X Y Z : Manifold k} {i : X → Z} {j : Y → Z}
    (h : Manifold.IsSum i j) : X ⊕ Y ≃ₜ Z :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (Sum.elim i j)
    ⟨h.injective_left.sumElim h.injective_right fun a b hab =>
      Set.disjoint_left.1 h.isCompl_range.disjoint ⟨a, rfl⟩ ⟨b, hab.symm⟩, fun z =>
      ((codisjoint_iff.1 h.isCompl_range.codisjoint).ge (mem_univ z)).elim
        (fun ⟨a, ha⟩ => ⟨.inl a, ha⟩) fun ⟨b, hb⟩ => ⟨.inr b, hb⟩⟩)
    (h.isPL_left.continuous.sumElim h.isPL_right.continuous)

theorem Manifold.IsSum.isOpenEmbedding_left {X Y Z : Manifold k} {i : X → Z} {j : Y → Z}
    (h : Manifold.IsSum i j) : IsOpenEmbedding i :=
  h.homeomorph.isOpenEmbedding.comp .inl

/-- Continuous maps on the parts of a disjoint union are continuous on the whole. -/
theorem Manifold.IsSum.exists_continuousMap {X Y Z : Manifold k} {i : X → Z} {j : Y → Z}
    (h : Manifold.IsSum i j) {T : Type*} [TopologicalSpace T] (x : C(X, T)) (y : C(Y, T)) :
    ∃ z : C(Z, T), (∀ p, z (i p) = x p) ∧ ∀ p, z (j p) = y p :=
  ⟨⟨Sum.elim x y ∘ h.homeomorph.symm, (x.continuous.sumElim y.continuous).comp
      h.homeomorph.symm.continuous⟩, fun p => congrArg (Sum.elim x y)
        (h.homeomorph.symm_apply_apply (Sum.inl p)), fun p => congrArg (Sum.elim x y)
        (h.homeomorph.symm_apply_apply (Sum.inr p))⟩

/-- A continuous map that agrees on the two copies of the seam is a map on the glued manifold. -/
theorem Gluing.exists_continuousMap {X W : Manifold (k + 1)} (g : Gluing X W) {T : Type*}
    [TopologicalSpace T] (x : C(X, T)) (h : ∀ p, x (X.incl (g.fst p)) = x (X.incl (g.snd p))) :
    ∃ w : C(W, T), ∀ p, w (g.proj p) = x p := by
  have hq : IsQuotientMap (⟨g.proj, g.isPL_proj.continuous⟩ : C(X, W)) := g.isQuotientMap_proj
  have hx : Function.FactorsThrough x (⟨g.proj, g.isPL_proj.continuous⟩ : C(X, W)) :=
    fun a b hab => by
      rcases (g.proj_eq_iff a b).1 hab with h' | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [congrArg x h', h p, (h p).symm]
  exact ⟨hq.lift x hx, fun p => DFunLike.congr_fun (hq.lift_comp x hx) p⟩

/-- An injective map preserves boundary points where its image is a neighbourhood. -/
theorem Manifold.mem_rim_iff {L X : Manifold k} {i : L → X} (hc : Continuous i)
    (hi : Function.Injective i) {l : L} (h : range i ∈ 𝓝 (i l)) : i l ∈ X.rim ↔ l ∈ L.rim := by
  cases k with
  | zero => exact Iff.rfl
  | succ k =>
    have h' := TopManifold.mem_boundary_iff_of_nhds_homeomorph (n := k + 1)
      ((Homeomorph.Set.univ L).trans (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph)
      ⟨l, mem_univ l⟩ Filter.univ_mem h
    exact (Manifold.mem_range_incl_iff.trans h'.symm).trans Manifold.mem_range_incl_iff.symm

theorem Manifold.mem_rim_homeo {X Y : Manifold k} (e : X.Homeo Y) {x : X} :
    e x ∈ Y.rim ↔ x ∈ X.rim :=
  mem_rim_iff (map_continuous e) (EquivLike.injective e)
    ((EquivLike.surjective e).range_eq ▸ Filter.univ_mem)

theorem Manifold.IsSum.mem_rim_left {X Y Z : Manifold k} {i : X → Z} {j : Y → Z}
    (h : Manifold.IsSum i j) {x : X} : i x ∈ Z.rim ↔ x ∈ X.rim :=
  mem_rim_iff h.isPL_left.continuous h.injective_left
    (h.isOpenEmbedding_left.isOpen_range.mem_nhds (mem_range_self x))

/-- The boundary of the glued manifold comes from the boundary. -/
theorem Gluing.range_incl_subset {X W : Manifold (k + 1)} (g : Gluing X W) :
    range W.incl ⊆ range (g.proj ∘ X.incl) := fun p hp => by
  obtain ⟨q, rfl⟩ := g.proj_surjective p
  obtain ⟨b, rfl⟩ := g.mem_range_incl_of_proj hp
  exact mem_range_self b

/-- The image of the boundary under a gluing is nowhere dense. -/
theorem Gluing.dense_compl_image {X W : Manifold (k + 1)} (g : Gluing X W) :
    Dense (g.proj '' range X.incl)ᶜ := by
  refine ((g.proj_surjective.denseRange.dense_image g.isPL_proj.continuous
    X.dense_compl_rim)).mono ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
  exact hx (g.eq_of_proj_eq hx h.symm ▸ hy)

end PLBlob

end
