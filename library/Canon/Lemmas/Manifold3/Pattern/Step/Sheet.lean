/-
The representation of the parent group that a solution of the gluing step gives, on the tree of
pieces.
-/
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.Kleinian.Gluing.TreeOrientation
import Canon.Lemmas.Manifold3.Pattern.Step.Model

/-!
# The sheet of a solution

A solution of the gluing data of a tree of pieces represents the reflection group of the parent
on its tree.  Seen on the tree of pieces itself, one sheet of that tree, it is a faithful
representation with finite displacements, with orientation the parity of the reflections,
conjugate by orientation-preserving isometries to the deformed groups at the representative
vertices, and with a disc at each oriented edge, the two discs of an edge being exteriors of each
other.

## Main results

* `Manifold3.Pattern.TreeOfPieces.Representatives.exists_sheet`: the representation.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Set Hyperbolic Kleinian.Gluing
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N} (hD : IsInvariant G D)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

/-- A group whose orientation-preserving part is discrete moves each point a bounded amount by
finitely many elements only. -/
theorem finite_dist_of_discreteTopology {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hd : DiscreteTopology (Γ.comap moebius)) (p : UpperHalfSpace) (d : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ Γ ∧ dist (g p) p ≤ d}.Finite := by
  have hop : ∀ d, {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      (g ∈ Γ ∧ g ∈ orientationPreserving) ∧ dist (g p) p ≤ d}.Finite := fun d => by
    refine ((discreteTopology_iff_finite_closedBall_inter _).1 hd p d).subset ?_
    rintro g ⟨⟨hg, A, rfl⟩, hd'⟩
    exact ⟨⟨A, hg, rfl⟩, moebius A p,
      ⟨p, Metric.mem_closedBall_self (dist_nonneg.trans hd'), rfl⟩, hd'⟩
  by_cases h : ∃ g₀ ∈ Γ, dist (g₀ p) p ≤ d ∧ g₀ ∉ orientationPreserving
  · obtain ⟨g₀, hg₀, hd₀, ho₀⟩ := h
    refine ((hop d).union ((hop (2 * d)).image (g₀ * ·))).subset fun g hg => ?_
    by_cases ho : g ∈ orientationPreserving
    · exact Or.inl ⟨⟨hg.1, ho⟩, hg.2⟩
    refine Or.inr ⟨g₀⁻¹ * g, ⟨⟨mul_mem (inv_mem hg₀) hg.1,
      mul_mem_orientationPreserving_iff.2 ?_⟩, ?_⟩, mul_inv_cancel_left g₀ g⟩
    · rw [inv_mem_iff]
      exact iff_of_false ho₀ ho
    · rw [IsometryEquiv.mul_apply, ← g₀.isometry.dist_eq, IsometryEquiv.apply_inv_self]
      linarith [dist_triangle (g p) p (g₀ p), dist_comm p (g₀ p), hg.2]
  · exact (hop d).subset fun g hg =>
      ⟨⟨hg.1, by_contra fun ho => h ⟨g, hg.1, hg.2, ho⟩⟩, hg.2⟩

namespace Representatives

variable {I J : Type} (r : 𝒯.Representatives I J)
  (U : J → Set (OnePoint ℂ)) (f : J → OnePoint ℂ → OnePoint ℂ)

/-- A function on the representative vertices with equal values across every edge is constant. -/
theorem eq_of_forall_piece {α : Type*} (e : I → α) (he : ∀ j, e (r.piece j) = e (r.piece (r.τ j)))
    (i i' : I) : e i = e i' := by
  obtain ⟨p⟩ := 𝒯.isTree.connected.preconnected (r.vert i) (r.vert i')
  suffices ∀ {x y : V} (_ : 𝒯.T.Walk x y) (a b : I) (g g' : G), g • r.vert a = x →
      g' • r.vert b = y → e a = e b from this p i i' 1 1 (one_smul ..) (one_smul ..)
  intro x y q
  induction q with
  | nil => exact fun a b g g' ha hb => congrArg e (r.eq_of_smul_vert a b (g'⁻¹ * g)
      (by rw [mul_smul, ha, ← hb, inv_smul_smul]))
  | @cons x z y h q ih =>
    intro a b g g' ha hb
    obtain ⟨j, k, hk⟩ := r.exists_edge x z h
    have hx : k • r.vert (r.piece j) = x := by
      rw [← r.edge_fst]
      exact congrArg Prod.fst hk
    obtain rfl := r.eq_of_smul_vert a (r.piece j) (k⁻¹ * g)
      (by rw [mul_smul, ha, ← hx, inv_smul_smul])
    refine (he j).trans (ih _ b (k * r.move j) g' ?_ hb)
    rw [mul_smul, ← r.edge_fst]
    have := congrArg Prod.fst (r.move_edge j)
    rw [Prod.smul_fst] at this
    rw [this]
    exact congrArg Prod.snd hk

attribute [local instance] developmentAction

variable (hU : ∀ j k (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j)))),
  r.piece k = r.piece j →
    (𝒯.treeHom hD (𝒯.keptToParent hD _ z) (Development.cell 1 (r.edge k).2) =
        Development.cell 1 (r.edge j).2 ↔
      sphereMap (𝒯.keptHom R _ z) '' U k = U j))
  (hf : ∀ j (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j))))
  (z' : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece (r.τ j))))),
  𝒯.treeHom hD (𝒯.keptToParent hD _ z) (Development.cell 1 (r.edge j).2) =
      Development.cell 1 (r.edge j).2 →
    𝒯.keptToParent hD _ z' =
      (incl hD (r.move j))⁻¹ * 𝒯.keptToParent hD _ z * incl hD (r.move j) →
    (r.gluingData R U f).Carries j (𝒯.keptHom R _ z) (𝒯.keptHom R _ z'))
include hU hf

/-- **The sheet of a solution.** -/
theorem exists_sheet (hv : (r.gluingData R U f).IsValid)
    (hat : (r.gluingData R U f).IsAtoroidal) (sol : (r.gluingData R U f).Solution) :
    letI := sphereAction
    ∃ (φ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
      (cj : I → UpperHalfSpace ≃ᵢ UpperHalfSpace) (Δ : V → V → Set (OnePoint ℂ)),
      Function.Injective φ ∧
      (∀ p d, {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ φ.range ∧ dist (g p) p ≤ d}.Finite) ∧
      (∀ z, φ z ∈ orientationPreserving ↔ reflectionSign hD z = 1) ∧
      (∀ i, cj i ∈ orientationPreserving) ∧
      (∀ i (z : Ext (𝒯.isInvariant_keptGraph (r.vert i))),
        φ (𝒯.keptToParent hD _ z) =
          cj i * sol.ρ i ⟨𝒯.keptHom R _ z, ⟨z, rfl⟩⟩ * (cj i)⁻¹) ∧
      (∀ j, φ (incl hD (r.move j)) =
        cj (r.piece j) * sol.s (r.τ j) * (cj (r.piece (r.τ j)))⁻¹) ∧
      KleinMaskitCombination.IsTreePairing 𝒯.T (φ.comp (incl hD)) Δ ∧
      (∀ j (h : G), Δ (h • (r.edge j).1) (h • (r.edge j).2) =
        sphereMap (φ (incl hD h) * cj (r.piece j)) '' (sol.ψ (r.piece j) '' U j)) ∧
      (∀ x y, 𝒯.T.Adj x y → Δ y x = (closure (Δ x y))ᶜ) ∧
      ∃ Δ' : Development D 𝒯.parentFaces → Development D 𝒯.parentFaces → Set (OnePoint ℂ),
        KleinMaskitCombination.IsTreePairing (development D 𝒯.parentFaces 𝒯.T) φ Δ' ∧
        ∀ j, Δ' (r.cellVert (r.piece j))
            ((r.crossing hD j)⁻¹ • r.cellVert (r.piece (r.τ j))) =
          sphereMap (cj (r.piece j)) '' (sol.ψ (r.piece j) '' U j) := by
  let := sphereAction
  obtain ⟨M, hM⟩ := r.exists_isTreeModel hD R U f hU hf hv
  have hC := r.isComplete hD R U f hU
  obtain ⟨φ, cj, Δ, hinj, hdisc, hst, hmv, -, hP, hΔ⟩ := hM.exists_representation hC sol hv hat
  have hmv' : ∀ j, φ (incl hD (r.move j)) =
      cj (r.piece j) * sol.s (r.τ j) * (cj (r.piece (r.τ j)))⁻¹ := fun j => by
    have h := hmv j
    rwa [crossing, map_inv, map_inv, map_inv, inv_inv] at h
  have hχ : ∀ z, φ z ∈ orientationPreserving ↔ reflectionSign hD z = 1 :=
    hM.mem_orientationPreserving_iff hC sol hst hmv _
      (fun i g => 𝒯.mem_orientationPreserving_iff_reflectionSign hD R _ g) (fun j => by
        simp [crossing])
  -- the parity of the conjugating isometries
  have hsame : ∀ i i', orientationSign (cj i) = orientationSign (cj i') :=
    r.eq_of_forall_piece (fun i => orientationSign (cj i)) fun j => by
      have h := congrArg orientationSign (hmv' j)
      rw [orientationSign_eq_one_iff.2 ((hχ _).2 (reflectionSign_incl hD _)), map_mul, map_mul,
        map_inv, orientationSign_eq_one_iff.2 (sol.s_orientation _), mul_one] at h
      exact mul_inv_eq_one.1 h.symm
  obtain ⟨c, hc, hcc⟩ : ∃ c : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (∀ i, c * cj i ∈ orientationPreserving) ∧ c * c = 1 := by
    by_cases h : ∀ i, cj i ∈ orientationPreserving
    · exact ⟨1, fun i => by rw [one_mul]; exact h i, one_mul 1⟩
    obtain ⟨i₀, h₀⟩ := not_forall.1 h
    refine ⟨reflection, fun i => mul_mem_orientationPreserving_iff.2
      (iff_of_false reflection_notMem_orientationPreserving fun hi => h₀ ?_),
      reflection_mul_reflection⟩
    rwa [← orientationSign_eq_one_iff, hsame i₀ i, orientationSign_eq_one_iff]
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have hval : ∀ z, (MulAut.conj c).toMonoidHom.comp φ z = c * φ z * c := fun z => by
    simp [hcinv]
  -- edges in the sheet
  have hcell : ∀ {x y}, x ≠ y →
      (Development.cell 1 x : Development D 𝒯.parentFaces) ≠ Development.cell 1 y :=
    fun h e => h (Development.cell_eq_cell.1 e).1
  have hadj : ∀ {x y}, 𝒯.T.Adj x y → (development D 𝒯.parentFaces 𝒯.T).Adj
      (Development.cell 1 x) (Development.cell 1 y) := fun h => ⟨1, _, _, h, rfl, rfl⟩
  have hsm : ∀ (g : G) {x y}, 𝒯.T.Adj x y →
      Δ (Development.cell 1 (g • x)) (Development.cell 1 (g • y)) =
        sphereMap (φ (incl hD g)) '' Δ (Development.cell 1 x) (Development.cell 1 y) := by
    intro g x y h
    ext a
    have := hP.smul_mem_iff (incl hD g) (hadj h) (sphereMap (φ (incl hD g))⁻¹ a)
    rw [𝒯.incl_smul_cell hD, 𝒯.incl_smul_cell hD, show φ (incl hD g) •
      sphereMap (φ (incl hD g))⁻¹ a = a from sphereMap_apply_inv _ _] at this
    rw [this]
    constructor
    · exact fun ha => ⟨_, ha, sphereMap_apply_inv _ _⟩
    · rintro ⟨b, hb, rfl⟩
      rwa [sphereMap_inv_apply]
  have hbase : ∀ j, Δ (Development.cell 1 (r.edge j).1) (Development.cell 1 (r.edge j).2) =
      sphereMap (cj (r.piece j)) '' (sol.ψ (r.piece j) '' U j) := fun j => by
    rw [r.edge_fst, ← r.inv_crossing_smul hD]
    exact hΔ j
  have hrev : ∀ j, Δ (Development.cell 1 (r.edge j).2) (Development.cell 1 (r.edge j).1) =
      (closure (Δ (Development.cell 1 (r.edge j).1) (Development.cell 1 (r.edge j).2)))ᶜ := by
    intro j
    have h := hsm (r.move j) (r.adj (r.τ j))
    rw [← Prod.smul_fst, ← Prod.smul_snd, r.move_edge, Prod.fst_swap, Prod.snd_swap] at h
    rw [h, hbase, hbase, ← image_sphereMap_mul, hmv', inv_mul_cancel_right, image_sphereMap_mul,
      sol.s_image, hv.τ_τ, ← coe_sphereHomeomorph, Homeomorph.image_compl,
      Homeomorph.image_closure]
  refine ⟨(MulAut.conj c).toMonoidHom.comp φ, fun i => c * cj i,
    fun x y => sphereMap c '' Δ (Development.cell 1 x) (Development.cell 1 y),
    (MulAut.conj c).injective.comp hinj, fun p d => ?_, fun z => ?_, hc, fun i z => ?_,
    fun j => ?_, ?_, fun j h => ?_, fun x y hxy => ?_,
    fun a b => sphereMap c '' Δ a b, ?_, fun j => ?_⟩
  · refine ((finite_dist_of_discreteTopology hdisc (c p) d).image (c * · * c)).subset ?_
    rintro _ ⟨⟨z, rfl⟩, hd⟩
    rw [hval, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply] at hd
    refine ⟨φ z, ⟨⟨z, rfl⟩, ?_⟩, (hval z).symm⟩
    rw [← c.isometry.dist_eq]
    rwa [show c (c p) = p by rw [← IsometryEquiv.mul_apply, hcc]; rfl]
  · rw [hval, ← hχ, ← orientationSign_eq_one_iff, map_mul, map_mul, mul_right_comm,
      ← map_mul, hcc, map_one, one_mul, orientationSign_eq_one_iff]
  · rw [hval, ← 𝒯.toParent_keptHom hD R _ z, mul_inv_rev, hcinv]
    show c * φ (r.vertexHom hD R U f i _) * c = _
    rw [hst]
    simp only [mul_assoc]
  · rw [hval, hmv', mul_inv_rev, hcinv]
    simp only [mul_assoc]
  · refine
      { isTree := 𝒯.isTree
        adj_smul := fun g _ _ h => 𝒯.adj_smul g h
        smul_mem_iff := fun g {x y} h a => ?_
        isOpen := fun h => (sphereHomeomorph c).isOpenMap _ (hP.isOpen (hadj h))
        nonempty := fun h => (hP.nonempty (hadj h)).image _
        disjoint := fun h => disjoint_image_of_injective (sphereHomeomorph c).injective
          (hP.disjoint (hadj h))
        subset := fun h h' hne => image_mono (hP.subset (hadj h) (hadj h') (hcell hne))
        not_subset_closure := fun h h' hne hs => hP.not_subset_closure (hadj h) (hadj h')
          (hcell hne) ?_ }
    · show sphereMap ((MulAut.conj c).toMonoidHom.comp φ (incl hD g)) a ∈ _ ↔ _
      have hinjS : ∀ k : UpperHalfSpace ≃ᵢ UpperHalfSpace, Function.Injective (sphereMap k) :=
        fun k => (sphereHomeomorph k).injective
      rw [hval, sphereMap_mul, sphereMap_mul, hsm g h, (hinjS c).mem_set_image,
        (hinjS (φ (incl hD g))).mem_set_image]
      exact ⟨fun ha => ⟨_, ha, by rw [← sphereMap_mul, hcc, sphereMap_one]⟩, by
        rintro ⟨b, hb, rfl⟩
        rwa [← sphereMap_mul, hcc, sphereMap_one]⟩
    · rwa [← coe_sphereHomeomorph, ← Homeomorph.image_closure,
        image_subset_image_iff (sphereHomeomorph c).injective] at hs
  · show sphereMap c '' _ = _
    rw [hsm h (r.adj j), hbase, hval, ← image_sphereMap_mul, ← image_sphereMap_mul]
    congr 2
    rw [mul_assoc (c * φ (incl hD h)) c, ← mul_assoc c c, hcc, one_mul, mul_assoc]
  · obtain ⟨j, g, hg⟩ := r.exists_edge x y hxy
    obtain rfl : g • (r.edge j).1 = x := congrArg Prod.fst hg
    obtain rfl : g • (r.edge j).2 = y := congrArg Prod.snd hg
    show sphereMap c '' _ = (closure (sphereMap c '' _))ᶜ
    rw [hsm g (r.adj j), hsm g (r.adj j).symm, hrev]
    simp only [← coe_sphereHomeomorph, Homeomorph.image_compl, Homeomorph.image_closure]
  · refine
      { isTree := hP.isTree
        adj_smul := hP.adj_smul
        smul_mem_iff := fun w {a b} h x => ?_
        isOpen := fun h => (sphereHomeomorph c).isOpenMap _ (hP.isOpen h)
        nonempty := fun h => (hP.nonempty h).image _
        disjoint := fun h => disjoint_image_of_injective (sphereHomeomorph c).injective
          (hP.disjoint h)
        subset := fun h h' hne => image_mono (hP.subset h h' hne)
        not_subset_closure := fun h h' hne hs => hP.not_subset_closure h h' hne ?_ }
    · have hinjS : ∀ k : UpperHalfSpace ≃ᵢ UpperHalfSpace, Function.Injective (sphereMap k) :=
        fun k => (sphereHomeomorph k).injective
      show sphereMap ((MulAut.conj c).toMonoidHom.comp φ w) x ∈ _ ↔ _
      rw [hval, sphereMap_mul, sphereMap_mul, (hinjS c).mem_set_image]
      refine (hP.smul_mem_iff w h (sphereMap c x)).trans
        ⟨fun ha => ⟨_, ha, by rw [← sphereMap_mul, hcc, sphereMap_one]⟩, ?_⟩
      rintro ⟨b, hb, rfl⟩
      rwa [← sphereMap_mul, hcc, sphereMap_one]
    · rwa [← coe_sphereHomeomorph, ← Homeomorph.image_closure,
        image_subset_image_iff (sphereHomeomorph c).injective] at hs
  · show sphereMap c '' _ = _
    rw [image_sphereMap_mul]
    exact congrArg _ (hΔ j)

end Representatives

end Manifold3.Pattern.TreeOfPieces

end
