import Canon.Bridge.Proofs.Export.Manifold.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.BorderedRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface

/-!
# The two ends of a manifold with the groups of two surfaces correspond

Two surfaces that both carry the fundamental group of a manifold, whose boundaries are joined in
the manifold along a product side, are homeomorphic by a map that extends the matching of the
boundaries and is joined to the first inclusion by natural classes of paths, those of the side
over the boundary.

## Main results

* `Canon.bijective_map_pathClasses`: bijective on loops gives bijective on path classes.
* `Canon.exists_natural_classes_conjugating`: natural classes from a conjugating one.
* `Canon.exists_end_homeomorph`: the homeomorphism of the ends and its natural classes.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Manifold
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map that is bijective on the fundamental group at each point of a path connected space is
bijective on the classes of paths between any two points. -/
theorem bijective_map_pathClasses [PathConnectedSpace X] (f : C(X, Y))
    (h : ∀ x, Bijective (FundamentalGroup.map f x)) (x y : X) :
    Bijective fun γ : Quotient x y => γ.map f := by
  let v : Quotient y x := .mk (PathConnectedSpace.somePath y x)
  have hl : ∀ γ : Quotient x y, γ = (γ.trans v).trans v.symm := fun γ => by
    rw [trans_assoc, trans_symm, trans_refl]
  refine ⟨fun γ δ hγδ => ?_, fun η => ?_⟩
  · have h1 : γ.trans v = δ.trans v := (h x).1 (by
      show (γ.trans v).map f = (δ.trans v).map f
      rw [quotient_map_trans, quotient_map_trans, show γ.map f = δ.map f from hγδ])
    rw [hl γ, hl δ, h1]
  · obtain ⟨α, hα⟩ := (h x).2 (FundamentalGroup.fromPath (η.trans (v.map f)))
    refine ⟨Path.Homotopic.Quotient.trans α v.symm, ?_⟩
    show (Path.Homotopic.Quotient.trans α v.symm).map f = η
    rw [quotient_map_trans, show Path.Homotopic.Quotient.map α f = η.trans (v.map f) from hα,
      quotient_map_symm,
      trans_assoc, trans_symm, trans_refl]

/-- Maps of a path connected space that carry the loops at a point alike along a class are joined
by natural classes. -/
theorem exists_natural_classes_conjugating [PathConnectedSpace X] {f g : C(X, Y)} {a : X}
    (w : Quotient (f a) (g a))
    (h : ∀ α : Quotient a a, (α.map f).trans w = w.trans (α.map g)) :
    ∃ κ : ∀ y, Quotient (f y) (g y),
      (∀ y z (α : Quotient y z), (α.map f).trans (κ z) = (κ y).trans (α.map g)) ∧
      ∀ y (ρ : Quotient a y), (ρ.map f).trans (κ y) = w.trans (ρ.map g) := by
  let ρ : ∀ y, Quotient a y := fun y => .mk (PathConnectedSpace.somePath a y)
  let κ : ∀ y, Quotient (f y) (g y) := fun y =>
    ((ρ y).map f).symm.trans (w.trans ((ρ y).map g))
  have key : ∀ y (τ : Quotient a y), (τ.map f).trans (κ y) = w.trans (τ.map g) := fun y τ => by
    obtain ⟨α, rfl⟩ : ∃ α : Quotient a a, τ = α.trans (ρ y) :=
      ⟨τ.trans (ρ y).symm, by rw [trans_assoc, symm_trans, trans_refl]⟩
    simp only [κ, quotient_map_trans, trans_assoc]
    rw [← trans_assoc ((ρ y).map f), trans_symm, refl_trans, ← trans_assoc, h, trans_assoc]
  refine ⟨κ, fun y z α => ?_, key⟩
  have hz := key z ((ρ y).trans α)
  rw [quotient_map_trans, quotient_map_trans, trans_assoc, ← trans_assoc w, ← key y (ρ y),
    trans_assoc] at hz
  have := congrArg (fun r => ((ρ y).map f).symm.trans r) hz
  simpa only [← trans_assoc ((ρ y).map f).symm, symm_trans, refl_trans] using this

/-- The class that a side draws over a boundary point. -/
def wallClass {B : Type*} [TopologicalSpace B] (side : C(B × I, Y)) (p : B) :
    Quotient (side (p, 0)) (side (p, 1)) :=
  .mk ⟨⟨fun t => side (p, t), by fun_prop⟩, rfl, rfl⟩

/-- A naturality along a class of paths carried over by a homeomorphism. -/
private theorem natural_cast {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {i₀ : C(P, Y)} {i₁ : C(Q, Y)} (g : P ≃ₜ Q) {x y : P} {q q' : Q} (hx : g x = q) (hy : g y = q')
    (γ : Quotient x y) (u : Quotient (i₀ x) (i₁ q)) (v : Quotient (i₀ y) (i₁ q'))
    (h : (γ.map i₀).trans v = u.trans ((quotientHomeomorphEquiv g hx hy γ).map i₁)) :
    (γ.map i₀).trans (v.cast rfl (congrArg i₁ hy)) =
      (u.cast rfl (congrArg i₁ hx)).trans (γ.map (i₁.comp (g : C(P, Q)))) := by
  subst hx hy
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl, h,
    Path.Homotopic.Quotient.map_comp]
  simp [quotientHomeomorphEquiv]

/-- An end of a compact orientable 3-manifold that meets no side is a closed orientable surface. -/
private theorem isClosed_orientable_end {W S : Type} [TopologicalSpace W] [CompactSpace W]
    [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S] (hWo : IsOrientableManifold 3 W)
    {i : C(S, W)} (hi : IsEmbedding i) {C : Set W} (hC : IsClosed C)
    (hd : Disjoint (range i) C) (hbd : manifoldBoundary 3 W = range i ∪ C) :
    IsClosedTopologicalManifold 2 S ∧ IsOrientableManifold 2 S := by
  have := hWo.1.t2Space
  have hmem : ∀ s, i s ∈ manifoldBoundary 3 W := fun s => hbd ▸ .inl (mem_range_self s)
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  let j : S → manifoldBoundary 3 W := fun s => ⟨i s, hmem s⟩
  have hj : Continuous j := i.continuous.subtype_mk hmem
  have hje : IsEmbedding j := .of_comp hj continuous_subtype_val hi
  have hcl : IsClopen (range j) := by
    refine ⟨(isCompact_range hj).isClosed, ?_⟩
    rw [show range j = (Subtype.val ⁻¹' C)ᶜ from ext fun z => ⟨?_, fun hz => ?_⟩]
    · exact (hC.preimage continuous_subtype_val).isOpen_compl
    · rintro ⟨s, rfl⟩ h
      exact hd.ne_of_mem (mem_range_self s) h rfl
    · obtain ⟨s, hs⟩ := ((hbd ▸ z.2 : (z : W) ∈ range i ∪ C)).resolve_right hz
      exact ⟨s, Subtype.ext hs⟩
  have hK : connectedComponent (j s₀) = range j :=
    (hcl.connectedComponent_subset (mem_range_self s₀)).antisymm
      ((isConnected_range hj).subset_connectedComponent (mem_range_self s₀))
  let e : S ≃ₜ connectedComponent (j s₀) := hje.toHomeomorph.trans (Homeomorph.setCongr hK.symm)
  have hc := hWo.isClosedTopologicalManifold_boundaryComponent (j s₀)
  have ho := (hWo.isOrientableManifold_boundaryComponent (j s₀)).of_homeomorph e.symm
  refine ⟨⟨inferInstance, ho.1.t2Space, ho.1.secondCountable, ?_⟩, ho⟩
  rw [← manifoldBoundary_eq_empty_iff, ← e.preimage_image (manifoldBoundary 2 S),
    image_manifoldBoundary, manifoldBoundary_eq_empty_iff.2 hc.interior_eq_univ, preimage_empty]

/-- Closed surfaces that both carry the group of a space are homeomorphic by a map under which, along
some class of paths, loops have the same image in the space. -/
private theorem exists_homeomorph_loops {P Q W : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace W] [ConnectedSpace P] [ConnectedSpace Q]
    (hP : IsClosedTopologicalManifold 2 P) (hQ : IsClosedTopologicalManifold 2 Q)
    (hPo : IsOrientableManifold 2 P) (hQo : IsOrientableManifold 2 Q) {a : P} {c : Q}
    [Nontrivial (FundamentalGroup P a)] {i : C(P, W)} {j : C(Q, W)}
    (hi : Bijective (FundamentalGroup.map i a)) (hj : Bijective (FundamentalGroup.map j c))
    (γ : Path (i a) (j c)) :
    ∃ (g : P ≃ₜ Q) (w : Quotient (i a) (j (g a))), ∀ α : Quotient a a,
      (α.map i).trans w = w.trans (α.map (j.comp (g : C(P, Q)))) := by
  let eJ := MulEquiv.ofBijective _ hj
  obtain ⟨g, q, hq⟩ := exists_homeomorph_inducing hP hQ hPo hQo <|
    (MulEquiv.ofBijective _ hi).trans <|
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).trans eJ.symm
  let u : Quotient (j (g a)) (j c) := (Path.Homotopic.Quotient.mk q).map j
  refine ⟨g, (Path.Homotopic.Quotient.mk γ).trans u.symm, fun α => ?_⟩
  have hα : u.symm.trans ((α.map (j.comp (g : C(P, Q)))).trans u) =
      (Path.Homotopic.Quotient.mk γ).symm.trans ((α.map i).trans (.mk γ)) := by
    refine Eq.trans ?_ ((congrArg eJ (hq α)).trans (eJ.apply_symm_apply _))
    show _ = ((Path.Homotopic.Quotient.mk q).symm.trans
      ((α.map (g : C(P, Q))).trans (.mk q))).map j
    rw [quotient_map_trans, quotient_map_trans, quotient_map_symm, Path.Homotopic.Quotient.map_comp]
  have h := congrArg (fun r => (Path.Homotopic.Quotient.mk γ).trans (r.trans u.symm)) hα
  simp only [trans_assoc, trans_symm, trans_refl] at h
  rw [← trans_assoc (.mk γ) (Path.Homotopic.Quotient.mk γ).symm, trans_symm, refl_trans] at h
  rw [trans_assoc, h]

/-- **The ends correspond.** Two surfaces that carry the group of a manifold and have their
boundaries joined along a product side are homeomorphic along the side, by a map joined to the
inclusions by natural classes of paths, over the boundary those of the side. -/
theorem exists_end_homeomorph {W : Type} [TopologicalSpace W] [CompactSpace W] [ConnectedSpace W]
    (hWo : IsOrientableManifold 3 W) {P Q : MarkedSurface} [ConnectedSpace P.carrier]
    [ConnectedSpace Q.carrier] (hP : ∀ x : P.carrier, Nontrivial (FundamentalGroup P.carrier x))
    (i₀ : C(P.carrier, W)) (i₁ : C(Q.carrier, W)) (β : P.boundary ≃ₜ Q.boundary)
    (side : C(P.boundary × I, W)) (hi₀ : IsEmbedding i₀) (hi₁ : IsEmbedding i₁)
    (h0 : ∀ p, side (p, 0) = i₀ p.1) (h1 : ∀ p, side (p, 1) = i₁ (β p).1)
    (hdisj : Disjoint (range i₀) (range i₁))
    (hbd : manifoldBoundary 3 W = range i₀ ∪ range side ∪ range i₁)
    (hπ₀ : ∀ x, Bijective (FundamentalGroup.map i₀ x))
    (hπ₁ : ∀ x, Bijective (FundamentalGroup.map i₁ x)) :
    ∃ (g : P.carrier ≃ₜ Q.carrier) (hg : ∀ p : P.boundary, g p.1 = (β p).1)
      (κ : ∀ y, Quotient (i₀ y) (i₁.comp (g : C(P.carrier, Q.carrier)) y)),
      (∀ x y (α : Quotient x y),
        (α.map i₀).trans (κ y) =
          (κ x).trans (α.map (i₁.comp (g : C(P.carrier, Q.carrier))))) ∧
      ∀ p, κ p.1 = (wallClass side p).cast (h0 p).symm
        ((congrArg i₁ (hg p)).trans (h1 p).symm) := by
  have := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) (N := P.carrier)
  have : PathConnectedSpace P.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) (N := Q.carrier)
  have : PathConnectedSpace Q.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rcases isEmpty_or_nonempty P.boundary with hB | ⟨⟨a⟩⟩
  · have hr : range side = ∅ := range_eq_empty _
    have hbd' : manifoldBoundary 3 W = range i₀ ∪ range i₁ := by
      rw [hbd, hr, union_empty]
    have hW2 := hWo.1.t2Space
    obtain ⟨hPc, hPo⟩ := isClosed_orientable_end hWo hi₀ (isCompact_range i₁.continuous).isClosed
      hdisj hbd'
    obtain ⟨hQc, hQo⟩ := isClosed_orientable_end hWo hi₁ (isCompact_range i₀.continuous).isClosed
      hdisj.symm (hbd'.trans (union_comm _ _))
    have := hWo.1.locallyPathConnectedSpace
    have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨a⟩ := (inferInstance : Nonempty P.carrier)
    obtain ⟨c⟩ := (inferInstance : Nonempty Q.carrier)
    have := hP a
    obtain ⟨g, w, hw⟩ := exists_homeomorph_loops hPc hQc hPo hQo (hπ₀ a) (hπ₁ c)
      (PathConnectedSpace.somePath _ _)
    obtain ⟨κ, hκ, -⟩ := exists_natural_classes_conjugating (f := i₀)
      (g := i₁.comp (g : C(P.carrier, Q.carrier))) w hw
    exact ⟨g, fun p => hB.elim p, κ, hκ, fun p => hB.elim p⟩
  · let iP : C(P.boundary, P.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
    let iQ : C(Q.boundary, Q.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
    let F : (i₀.comp iP).Homotopy (i₁.comp (iQ.comp (β : C(P.boundary, Q.boundary)))) :=
      { toFun := fun q => side (q.2, q.1)
        continuous_toFun := by fun_prop
        map_zero_left := h0
        map_one_left := h1 }
    let w : ∀ p : P.boundary, Quotient (i₀ (iP p)) (i₁ (iQ (β p))) := fun p => .mk (F.evalAt p)
    have hwall : ∀ p, w p = (wallClass side p).cast (h0 p).symm (h1 p).symm := fun p =>
      congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
    let e : ∀ x y : P.boundary, Quotient (i₁ (iQ (β x))) (i₁ (iQ (β y))) → Quotient (iQ (β x))
        (iQ (β y)) := fun x y =>
      (Equiv.ofBijective _ (bijective_map_pathClasses i₁ hπ₁ (iQ (β x)) (iQ (β y)))).symm
    have he : ∀ x y η, (e x y η).map i₁ = η := fun x y η =>
      (Equiv.ofBijective _ (bijective_map_pathClasses i₁ hπ₁ _ _)).apply_symm_apply η
    let T : ∀ x y : P.boundary, Quotient (iP x) (iP y) → Quotient (iQ (β x)) (iQ (β y)) :=
      fun x y γ => e x y ((w x).symm.trans ((γ.map i₀).trans (w y)))
    have hT : ∀ x y γ, (γ.map i₀).trans (w y) = (w x).trans ((T x y γ).map i₁) := fun x y γ => by
      simp only [T]
      rw [he, ← trans_assoc, trans_symm, refl_trans]
    have hTb : ∀ x y, Bijective (T x y) := fun x y => by
      refine ⟨fun γ δ hγδ => (bijective_map_pathClasses i₀ hπ₀ (iP x) (iP y)).1 ?_, fun η => ?_⟩
      · have h := (hT x y γ).trans ((congrArg (fun r : Quotient (iQ (β x)) (iQ (β y)) =>
          (w x).trans (r.map i₁)) hγδ).trans (hT x y δ).symm)
        simpa [trans_assoc] using congrArg (fun r => Path.Homotopic.Quotient.trans r (w y).symm) h
      · obtain ⟨γ, hγ⟩ := (bijective_map_pathClasses i₀ hπ₀ (iP x) (iP y)).2
          ((w x).trans ((η.map i₁).trans (w y).symm))
        refine ⟨γ, (bijective_map_pathClasses i₁ hπ₁ _ _).1 ?_⟩
        show (T x y γ).map i₁ = η.map i₁
        simp only [T]
        rw [he, show γ.map i₀ = _ from hγ]
        simp [trans_assoc, ← trans_assoc (w x).symm]
    let Θ : BoundaryPathIso iP iQ (β : C(P.boundary, Q.boundary)) :=
      { toEquiv := fun x y => Equiv.ofBijective _ (hTb x y)
        map_trans := fun x y z γ δ => (bijective_map_pathClasses i₁ hπ₁ _ _).1 (by
          show (T x z (γ.trans δ)).map i₁ = ((T x y γ).trans (T y z δ)).map i₁
          simp only [T, quotient_map_trans, he, trans_assoc]
          rw [← trans_assoc (w y) (w y).symm, trans_symm, refl_trans])
        map_boundary := fun x y α => (bijective_map_pathClasses i₁ hπ₁ _ _).1 (by
          show (T x y (α.map iP)).map i₁ = ((α.map (β : C(P.boundary, Q.boundary))).map iQ).map i₁
          simp only [T]
          rw [he]
          induction α using Path.Homotopic.Quotient.ind with | mk l => ?_
          have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F l)
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map] at h
          simp only [← Path.Homotopic.Quotient.map_comp]
          rw [h, ← trans_assoc, symm_trans, refl_trans]) }
    have : Nonempty P.boundary := ⟨a⟩
    obtain ⟨g, hg, hΘ⟩ := MarkedSurface.exists_homeomorph_of_boundaryPathIso
      (IsEmbedding.subtypeVal : IsEmbedding iP) (IsEmbedding.subtypeVal : IsEmbedding iQ)
      Subtype.range_coe Subtype.range_coe Θ
    let wc : ∀ p : P.boundary,
        Quotient (i₀ (iP p)) (i₁.comp (g : C(P.carrier, Q.carrier)) (iP p)) :=
      fun p => (w p).cast rfl (congrArg i₁ (hg p))
    have hnat : ∀ x y (γ : Quotient (iP x) (iP y)), (γ.map i₀).trans (wc y) =
        (wc x).trans (γ.map (i₁.comp (g : C(P.carrier, Q.carrier)))) := fun x y γ =>
      natural_cast g (hg x) (hg y) γ (w x) (w y) (by
        rw [← hΘ x y γ]
        exact hT x y γ)
    obtain ⟨κ, hκ, hκa⟩ := exists_natural_classes_conjugating (wc a) (hnat a a)
    refine ⟨g, hg, κ, hκ, fun p => ?_⟩
    let ρ : Quotient (iP a) (iP p) := .mk (PathConnectedSpace.somePath _ _)
    have h := congrArg (fun r => (ρ.map i₀).symm.trans r)
      ((hκa _ ρ).trans (hnat a p ρ).symm)
    simp only [← trans_assoc (ρ.map i₀).symm, symm_trans, refl_trans] at h
    refine h.trans ?_
    simp only [wc, hwall]
    exact Path.Homotopic.Quotient.cast_cast ..

end Canon

end
