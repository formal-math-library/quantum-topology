/-
The realisation of the parent given by planes of the halves of its faces.
-/
import Canon.Lemmas.Manifold3.Pattern.Step.Halves

/-!
# The parent realisation from the planes of the halves

Planes for the halves of the faces, in a faithful discrete representation of the reflection group
of a piece with discs along the tree of a cut, give a realisation of the piece: the plane of a
face is that of any of its halves, three mutually adjacent faces have halves at one vertex, and
the group of the realisation is the image of the representation.

## Main results

* `Manifold3.Pattern.TreeOfPieces.exists_common_vertex`: three mutually adjacent faces have halves
  at one vertex.
* `Manifold3.Pattern.TreeOfPieces.IsHalfPlaces.range_eq`: the group of the parent.
* `Manifold3.Pattern.TreeOfPieces.IsHalfPlaces.nonempty_realisation`: the realisation.
-/

open Set Hyperbolic CoxeterExtension
open scoped MatrixGroups

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N) {hD : IsInvariant G D}

/-- A path which ends in a set has a first vertex there. -/
private theorem exists_first_mem {S : Set V} {b a : V} (r : 𝒯.T.Walk b a) (hr : r.IsPath)
    (ha : a ∈ S) : ∃ (m : V) (r' : 𝒯.T.Walk b m), r'.IsPath ∧ m ∈ S ∧
      (∀ x ∈ r'.support, x ∈ r.support) ∧ ∀ x ∈ r'.support, x ∈ S → x = m := by
  classical
  induction r with
  | nil => exact ⟨_, .nil, hr, ha, fun _ h => h, fun x hx _ => by simpa using hx⟩
  | @cons b c a h r ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, .nil, SimpleGraph.Walk.IsPath.nil, hb,
        fun x hx => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; simp [hx],
        fun x hx _ => by simpa using hx⟩
    obtain ⟨m, r', hr', hm, hsub, honly⟩ := ih hr.of_cons ha
    refine ⟨m, r'.cons h, (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hr', fun hb' =>
      ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hr).2 (hsub b hb')⟩, hm, fun x hx => ?_,
      fun x hx hxS => ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
      exact hx.imp_right (hsub x)
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd hxS hb
      · exact honly x hx hxS

/-- Three mutually adjacent faces have halves at one vertex. -/
theorem exists_common_vertex {u v w : F} (huv : D.Adj u v) (hvw : D.Adj v w) (hwu : D.Adj w u) :
    ∃ x, u ∈ 𝒯.parentFaces x ∧ v ∈ 𝒯.parentFaces x ∧ w ∈ 𝒯.parentFaces x := by
  classical
  obtain ⟨a, a', ha, hau, hav⟩ := 𝒯.adj_lift huv
  obtain ⟨b, b', hb, hbv, hbw⟩ := 𝒯.adj_lift hvw
  obtain ⟨c, c', hc, hcw, hcu⟩ := 𝒯.adj_lift hwu
  have key : ∀ {z : F} {x y : V} (p : 𝒯.T.Walk x y), p.IsPath → z ∈ 𝒯.parentFaces x →
      z ∈ 𝒯.parentFaces y → ∀ t ∈ p.support, z ∈ 𝒯.parentFaces t := fun p hp h₁ h₂ t ht =>
    𝒯.isTreeDecomposition.mem_of_mem_path p hp h₁ h₂ t ht
  obtain ⟨r, hr⟩ := (𝒯.isTree.connected.preconnected (𝒯.kv b) (𝒯.kv a)).exists_isPath
  obtain ⟨m, r', hr', hmu, hsub, honly⟩ :=
    𝒯.exists_first_mem (S := {x | u ∈ 𝒯.parentFaces x}) r hr ⟨a, rfl, hau⟩
  obtain ⟨q, hq⟩ := (𝒯.isTree.connected.preconnected m (𝒯.kv c)).exists_isPath
  have hqu : ∀ x ∈ q.support, u ∈ 𝒯.parentFaces x := key q hq hmu ⟨c', hc.symm, hcu⟩
  have hpath : (r'.append q).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    refine List.nodup_append.2 ⟨hr'.support_nodup, hq.support_nodup.tail, fun x hx y hy => ?_⟩
    rintro rfl
    have hnd := hq.support_nodup
    rw [← SimpleGraph.Walk.cons_tail_support, List.nodup_cons] at hnd
    exact hnd.1 (honly x hx (hqu x (List.mem_of_mem_tail hy)) ▸ hy)
  refine ⟨m, hmu, key r hr ⟨b, rfl, hbv⟩ ⟨a', ha.symm, hav⟩ m (hsub m r'.end_mem_support), ?_⟩
  exact key _ hpath ⟨b', hb.symm, hbw⟩ ⟨c, rfl, hcw⟩ m
    ((SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inl r'.end_mem_support))

namespace IsHalfPlaces

variable {𝒯} {φ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {Δ : V → V → Set (OnePoint ℂ)} {w : K → Wall} (h : 𝒯.IsHalfPlaces hD φ Δ w)
include h

/-- The group of the planes and of the piece is the image of the representation. -/
theorem range_eq :
    (φ.comp (incl hD)).range ⊔ Subgroup.closure (range fun u => (𝒯.facePlane w u).refl) =
      φ.range := by
  refine le_antisymm (sup_le ?_ ((Subgroup.closure_le _).2 ?_)) ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨_, (h.refl_facePlane u).symm⟩
  · rintro _ ⟨z, rfl⟩
    rw [← SemidirectProduct.inl_left_mul_inr_right z, map_mul]
    refine mul_mem ?_ (le_sup_left (a := (φ.comp (incl hD)).range) ⟨z.right, rfl⟩)
    refine le_sup_right (a := (φ.comp (incl hD)).range) ?_
    induction z.left using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
    | one => simp
    | mul_simple_left c x ih =>
      rw [map_mul, map_mul]
      exact mul_mem (Subgroup.subset_closure ⟨x, h.refl_facePlane x⟩) ih

/-- **The parent realisation.** -/
theorem nonempty_realisation (hφ : Function.Injective φ)
    (hP : letI := sphereAction
      KleinMaskitCombination.IsTreePairing 𝒯.T (φ.comp (incl hD)) Δ)
    (hfin : ∀ p r, {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ φ.range ∧ dist (g p) p ≤ r}.Finite)
    (hor : ∀ g : G, φ (incl hD g) ∈ orientationPreserving)
    (hsign : ∀ {k l m}, 𝒯.D'.Adj (.inl k) (.inl l) → 𝒯.D'.Adj (.inl l) (.inl m) →
      𝒯.D'.Adj (.inl m) (.inl k) →
      tripleSign (w k) (w l) (w m) = σ (𝒯.old k) (𝒯.old l) (𝒯.old m))
    (hcusp : ∀ z : OnePoint ℂ, Kleinian.IsRadialPoint (φ.range.comap moebius) z ∨
      Kleinian.IsBoundedParabolicPoint (φ.range.comap moebius) univ z) :
    Nonempty (Realisation G D σ) := by
  have hrefl : Function.Injective fun u => (𝒯.facePlane w u).refl := fun u v e => by
    simp only [h.refl_facePlane] at e
    exact gen_injective hD (hφ e)
  have hcap : ∀ u v, u ≠ v → ¬ D.Adj u v →
      Disjoint (𝒯.facePlane w u).cap (𝒯.facePlane w v).cap :=
    fun u v hne huv => h.disjoint_cap_facePlane hφ hP hne huv
  have hnear : ∀ p R, {u | |(𝒯.facePlane w u).value p| ≤ R}.Finite :=
    Wall.finite_near_of_finite_dist _ hrefl (Γ := φ.range)
      (fun u => ⟨_, (h.refl_facePlane u).symm⟩) hfin
  have hpair : ∀ u v, u ≠ v → (𝒯.facePlane w u).inner (𝒯.facePlane w v) = 0 ∨
      ((𝒯.facePlane w u).inner (𝒯.facePlane w v) ≤ -1 ∧
        ∀ p, 0 < (𝒯.facePlane w u).value p + (𝒯.facePlane w v).value p) := fun u v hne => by
    by_cases huv : D.Adj u v
    · exact Or.inl (h.inner_eq_zero hφ huv)
    refine Or.inr ⟨Wall.inner_le_of_disjoint_cap (hcap u v hne huv),
      Wall.value_add_pos_of_disjoint_cap (hcap u v hne huv) fun e => hne (hrefl ?_)⟩
    simp only [e, Wall.refl_neg]
  obtain ⟨o, ho⟩ := Wall.exists_base_of_pairwise (fun u => 𝒯.facePlane w u) hpair hnear
  exact ⟨{
    φ := φ.comp (incl hD)
    wall := fun u => 𝒯.facePlane w u
    injective := hφ.comp (incl_injective hD)
    orientation := by rintro _ ⟨g, rfl⟩; exact hor g
    value_smul := h.value_facePlane_smul hφ
    inner_eq_zero := fun u v huv => h.inner_eq_zero hφ huv
    inner_le := fun u v hne huv => Wall.inner_le_of_disjoint_cap (hcap u v hne huv)
    base := o
    value_base_pos := ho
    finite_near := hnear
    finite_dist := fun p r => ((hfin p r).preimage
      (hφ.comp (incl_injective hD)).injOn).subset fun g hg => ⟨⟨_, rfl⟩, hg⟩
    tripleSign_eq := fun u v x huv hvx hxu => by
      obtain ⟨y, ⟨k, hk, rfl⟩, ⟨l, hl, rfl⟩, m, hm, rfl⟩ :=
        𝒯.exists_common_vertex huv hvx hxu
      rw [h.facePlane_old hφ, h.facePlane_old hφ, h.facePlane_old hφ]
      exact hsign ((𝒯.adj_old (hk.trans hl.symm)).2 huv) ((𝒯.adj_old (hl.trans hm.symm)).2 hvx)
        ((𝒯.adj_old (hm.trans hk.symm)).2 hxu)
    conical_or_cusp := by
      simp only [matrixGroup, h.range_eq]
      exact hcusp }⟩

end IsHalfPlaces

end Manifold3.Pattern.TreeOfPieces

end
