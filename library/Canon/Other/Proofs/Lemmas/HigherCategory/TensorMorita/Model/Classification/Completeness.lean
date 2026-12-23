import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Classifications relative to the core are complete

For the core as objects, the invertible morphisms of the classification are the pinned arrows
which are equivalences, and their source is a trivial fibration onto the objects. So the
classification is a complete Segal space.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {S C : SSet.{u}} {T : S.Subcomplex}

/-- A degenerate edge is the constant one. -/
theorem σ_eq_map_const (c : C _⦋0⦌) :
    C.σ 0 c = C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c :=
  congrArg (fun f ↦ C.map f c) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The ends of an edge are the values at the ends of the interval. -/
theorem yonedaEquiv_symm_app_vertex (x : C _⦋1⦌) :
    (SSet.yonedaEquiv.symm x).app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = C.δ 1 x ∧
      (SSet.yonedaEquiv.symm x).app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = C.δ 0 x := by
  refine ⟨(SSet.yonedaEquiv_symm_app_objEquiv_symm x (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans ?_,
    (SSet.yonedaEquiv_symm_app_objEquiv_symm x (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans ?_⟩
  all_goals
    refine congrArg (fun f ↦ C.map f x) (Quiver.Hom.unop_inj ?_)
    ext i
    fin_cases i
    rfl

/-- A family of pinned arrows at an end of the interval is its evaluation there. -/
theorem atTime_pinnedUncurry (t : Fin 2) (u : C ⟶ (pinnedDiagram T).obj (op ⦋1⦌)) :
    SSet.atTime t C ≫ pinnedUncurry u =
      u ≫ evalPinned T (SSet.stdSimplex.obj₀Equiv.symm t) ≫ T.ι :=
  (comp_evalVertex _ _).symm.trans (Category.assoc _ _ _)

/-- The simplex of the quasicategory underlying a point of a classification. -/
noncomputable def pinnedSimplex {a : SimplexCategory}
    (f : ((pinnedDiagram T).obj (op a)) _⦋0⦌) : S.obj (op a) :=
  (pinnedUncurry (SSet.yonedaEquiv.symm f)).app (op a)
    (SSet.stdSimplex.objEquiv.symm (𝟙 a),
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const a ⦋0⦌ 0))

/-- Reindexing points of a classification reindexes their simplices. -/
theorem pinnedSimplex_map {a b : SimplexCategory} (θ : a ⟶ b)
    (f : ((pinnedDiagram T).obj (op b)) _⦋0⦌) :
    pinnedSimplex (((pinnedDiagram T).map θ.op).app _ f) = S.map θ.op (pinnedSimplex f) := by
  rw [pinnedSimplex, ← SSet.yonedaEquiv_symm_comp, pinnedUncurry_map]
  refine Eq.trans ?_ (NatTrans.naturality_apply (pinnedUncurry (SSet.yonedaEquiv.symm f)) θ.op _)
  refine congrArg ((pinnedUncurry (SSet.yonedaEquiv.symm f)).app (op a))
    (Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) (SSet.stdSimplex.objEquiv.injective ?_))
  · exact (Category.id_comp θ).trans (Category.comp_id θ).symm
  · exact Subsingleton.elim _ _

/-- The edge traced by a vertex of a family of pinned arrows is the edge of the arrow there. -/
theorem cylinderEdge_pinnedUncurry (u : C ⟶ (pinnedDiagram T).obj (op ⦋1⦌)) (c : C _⦋0⦌) :
    SSet.cylinderEdge (pinnedUncurry u) c = pinnedSimplex (u.app _ c) := by
  rw [pinnedSimplex, ← SSet.yonedaEquiv_symm_comp, pinnedUncurry_comp]
  refine congrArg ((pinnedUncurry u).app _) (Prod.ext rfl ?_)
  refine Eq.trans ?_ (NatTrans.naturality_apply (SSet.yonedaEquiv.symm c)
    (SimplexCategory.σ (0 : Fin 1)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).symm |>.trans ?_
  · exact congrArg (C.σ 0) (by simp)
  · exact congrArg ((SSet.yonedaEquiv.symm c).app _)
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

/-- An edge of a space of pinned maps deforms the images of an edge into one another. -/
theorem isEquivalenceEdge_pinnedSimplex_of_edge [SSet.Quasicategory S] (hT : T ≤ S.core)
    (H : (Δ[1] : SSet.{u}) ⟶ (pinnedDiagram T).obj (op ⦋1⦌))
    (h : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (pinnedSimplex (H.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))))) :
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (pinnedSimplex (H.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)))) := by
  let G : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ S := lift (snd _ _) (fst _ _) ≫ pinnedUncurry H
  have hG : SSet.IsPointwiseInvertible G := fun c ↦ by
    have := hT _ (pinnedUncurry_vertex_mem H c _
      ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), rfl⟩) (𝟙 _)
    rw [op_id, S.map_id_apply] at this
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ this
    exact congrArg ((pinnedUncurry H).app _) (Prod.ext (σ_eq_map_const c).symm rfl)
  have key : ∀ t : Fin 2, (SSet.atTime t (Δ[1] : SSet.{u}) ≫ G).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        pinnedSimplex (H.app _ (SSet.stdSimplex.obj₀Equiv.symm t)) := fun t ↦ by
    rw [← cylinderEdge_pinnedUncurry]
    rfl
  rw [← key] at h ⊢
  exact hG.isEquivalenceEdge_atTime_one _ h

variable [SSet.Quasicategory S] (hS : S.HasEquivalenceHornFillers) (hT : T ≤ S.core)
  [SSet.KanComplex (T : SSet.{u})]

include hS hT

/-- Arrows in one path component are equivalences together. -/
theorem isEquivalenceEdge_pinnedSimplex_of_π₀_eq {f g : ((pinnedDiagram T).obj (op ⦋1⦌)) _⦋0⦌}
    (h : SSet.π₀.mk f = SSet.π₀.mk g)
    (hf : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (pinnedSimplex f))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (pinnedSimplex g)) := by
  have : SSet.KanComplex ((pinnedDiagram T).obj (op ⦋1⦌)) := kanComplex_pinnedMaps hS hT _
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq h
  have h₀ := (yonedaEquiv_symm_app_vertex e.edge).1.trans e.src_eq
  have h₁ := (yonedaEquiv_symm_app_vertex e.edge).2.trans e.tgt_eq
  have := isEquivalenceEdge_pinnedSimplex_of_edge hT (SSet.yonedaEquiv.symm e.edge)
    (by rw [h₀]; exact hf)
  rwa [h₁] at this

/-- An invertible morphism of a classification is an equivalence. -/
theorem isEquivalenceEdge_of_isInvertibleEdge {f : ((pinnedDiagram T).obj (op ⦋1⦌)) _⦋0⦌}
    (h : (pinnedDiagram T).IsInvertibleEdge f) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (pinnedSimplex f)) := by
  obtain ⟨⟨s, z, hs, hsz⟩, t, y, ht, hty⟩ := h
  have deg : ∀ (x : ((pinnedDiagram T).obj (op ⦋2⦌)) _⦋0⦌)
      (z : ((pinnedDiagram T).obj (op ⦋0⦌)) _⦋0⦌),
      SSet.π₀.mk (((pinnedDiagram T).δ 1).app _ x) =
        SSet.π₀.mk (((pinnedDiagram T).σ 0).app _ z) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (S.δ 1 (pinnedSimplex x))) := fun x z hxz ↦ by
    have := isEquivalenceEdge_pinnedSimplex_of_π₀_eq hS hT hxz.symm (by
      rw [show pinnedSimplex (((pinnedDiagram T).σ 0).app _ z) = S.σ 0 (pinnedSimplex z) from
        pinnedSimplex_map (SimplexCategory.σ 0) z]
      exact SSet.isEquivalenceEdge_σ _)
    rwa [show pinnedSimplex (((pinnedDiagram T).δ 1).app _ x) = S.δ 1 (pinnedSimplex x) from
      pinnedSimplex_map (SimplexCategory.δ 1) x] at this
  refine isEquivalenceEdge_pinnedSimplex_of_π₀_eq hS hT hs ?_
  rw [show pinnedSimplex (((pinnedDiagram T).δ 2).app _ s) = S.δ 2 (pinnedSimplex s) from
    pinnedSimplex_map (SimplexCategory.δ 2) s]
  -- deform the second triangle so that its last edge becomes the first edge of the first
  have : SSet.KanComplex ((pinnedDiagram T).obj (op ⦋1⦌)) := kanComplex_pinnedMaps hS hT _
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (ht.trans hs.symm)
  let H := SSet.yonedaEquiv.symm e.edge
  let δ : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.map (SimplexCategory.δ 0)
  have := mono_stdSimplexMap (SimplexCategory.δ (0 : Fin 3))
  let ι := SSet.Subcomplex.toRange δ
  have : IsIso ι := inferInstance
  let τ : (Δ[2] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm (pinnedSimplex t)
  let h₀ : (Δ[1] : SSet.{u}) ⊗ (SSet.Subcomplex.range δ : SSet.{u}) ⟶ S :=
    lift (snd _ _ ≫ inv ι) (fst _ _) ≫ pinnedUncurry H
  have hh : SSet.IsPointwiseInvertible h₀ := fun c ↦ by
    have := hT _ (pinnedUncurry_vertex_mem H ((inv ι).app _ c) _
      ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), rfl⟩) (𝟙 _)
    rw [op_id, S.map_id_apply] at this
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ this
    refine congrArg ((pinnedUncurry H).app _) (Prod.ext ?_ rfl)
    exact (σ_eq_map_const ((inv ι).app _ c)).symm.trans
      (NatTrans.naturality_apply (inv ι) (SimplexCategory.σ (0 : Fin 1)).op c).symm
  have ends : ∀ (i : Fin 2) (g : ((pinnedDiagram T).obj (op ⦋1⦌)) _⦋0⦌),
      H.app _ (SSet.stdSimplex.obj₀Equiv.symm i) = g →
      ι ≫ SSet.atTime i _ ≫ h₀ = SSet.yonedaEquiv.symm (pinnedSimplex g) := fun i g hg ↦ by
    subst hg
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← cylinderEdge_pinnedUncurry]
    refine congrArg ((pinnedUncurry H).app _) (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id ι) _) _
  have hτ : SSet.atTime 0 _ ≫ h₀ = (SSet.Subcomplex.range δ).ι ≫ τ := by
    rw [← cancel_epi ι, ends 0 _ ((yonedaEquiv_symm_app_vertex e.edge).1.trans e.src_eq),
        SSet.Subcomplex.toRange_ι_assoc]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (pinnedSimplex_map (SimplexCategory.δ 0) t).trans
      (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm
  obtain ⟨G, hG, hGe⟩ := SSet.exists_extension_of_homotopy_o hS _ _ τ h₀ hh hτ rfl
  let t' : S _⦋2⦌ := SSet.yonedaEquiv G
  have face : ∀ i : Fin 3, S.δ i t' =
      G.app _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i)) := fun i ↦
    (SSet.yonedaEquiv_symm_app_objEquiv_symm t' (SimplexCategory.δ i)).symm.trans
      (congrArg (fun φ : (Δ[2] : SSet.{u}) ⟶ S ↦ φ.app _ _) (SSet.yonedaEquiv.symm_apply_apply G))
  refine SSet.isEquivalenceEdge_of_triangles _ t' ?_ (deg s z hsz) ?_
  · have h₁ := ends 1 _ ((yonedaEquiv_symm_app_vertex e.edge).2.trans e.tgt_eq)
    rw [← hG, SSet.Subcomplex.toRange_ι_assoc] at h₁
    rw [face]
    refine (pinnedSimplex_map (SimplexCategory.δ 2) s).symm.trans (Eq.trans ?_ (congrArg
      (fun φ ↦ (δ ≫ φ).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))) rfl))
    exact ((Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans
        (congrArg SSet.yonedaEquiv h₁.symm))
  · rw [face]
    refine hGe _ ?_
    exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
      (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm (deg t y hty)

omit hT [SSet.KanComplex (T : SSet.{u})]

/-- The pinned arrows which are equivalences. -/
noncomputable def pinnedEquivalences (S : SSet.{u}) :
    ((pinnedDiagram S.core).obj (op ⦋1⦌)).Subcomplex :=
  (SSet.invertibleArrows S).preimage (pinnedMaps S.core (SSet.stdSimplex.obj ⦋1⦌)).ι

omit hS [SSet.Quasicategory S] in
/-- Families of pinned equivalences are the pointwise invertible ones. -/
theorem range_le_pinnedEquivalences_iff (u : C ⟶ (pinnedDiagram S.core).obj (op ⦋1⦌)) :
    SSet.Subcomplex.range u ≤ pinnedEquivalences S ↔
      SSet.IsPointwiseInvertible (pinnedUncurry u) := by
  rw [pinnedUncurry, ← SSet.range_le_invertibleArrows_iff]
  constructor
  · rintro h m _ ⟨x, rfl⟩
    exact h _ ⟨x, rfl⟩
  · rintro h m _ ⟨x, rfl⟩
    exact h _ ⟨x, rfl⟩

/-- The source of pinned equivalences, as an object. -/
noncomputable def pinnedEquivalencesSource (S : SSet.{u}) :
    (pinnedEquivalences S : SSet.{u}) ⟶ (S.core : SSet.{u}) :=
  (pinnedEquivalences S).ι ≫ evalPinned S.core (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))

/-- The source of pinned equivalences is a trivial fibration. -/
theorem rlp_pinnedEquivalencesSource :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pinnedEquivalencesSource S) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  obtain ⟨U, hU⟩ : ∃ U, U = pinnedUncurry (u ≫ (pinnedEquivalences S).ι) := ⟨_, rfl⟩
  have hUi : SSet.IsPointwiseInvertible U := hU ▸ (range_le_pinnedEquivalences_iff _).1 (by
    rintro m _ ⟨x, rfl⟩
    exact (u.app m x).2)
  have hU₀ : SSet.atTime 0 _ ≫ U =
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ v ≫ S.core.ι := by
    rw [hU, atTime_pinnedUncurry, ← reassoc_of% sq.w]
    simp only [pinnedEquivalencesSource, Category.assoc]
    rfl
  obtain ⟨G, hG₀, hGU, hG⟩ :=
    SSet.exists_cylinder_extension hS _ (v ≫ S.core.ι) U hUi hU₀
  obtain ⟨L, hL⟩ := exists_pinnedUncurry_eq (T := S.core) G fun q ↦ by
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective q
    rintro m _ ⟨x, rfl⟩ g
    have hg₀ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((SSet.atTime 0 _ ≫ G).app _ ((Δ[n] : SSet.{u}).map g.op x))) := by
      have := (v.app _ ((Δ[n] : SSet.{u}).map g.op x)).2 (𝟙 _)
      rw [op_id, S.map_id_apply] at this
      rwa [hG₀]
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
      (NatTrans.naturality_apply (SSet.atTime j _ ≫ G) g.op x) ?_
    fin_cases j
    · exact hg₀
    · exact hG.isEquivalenceEdge_atTime_one _ hg₀
  refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift L
    ((range_le_pinnedEquivalences_iff L).2 (hL.symm ▸ hG)), ?_, ?_⟩
  · rw [← cancel_mono (pinnedEquivalences S).ι, Category.assoc, SSet.Subcomplex.lift_ι]
    apply pinnedUncurry_injective
    rw [pinnedUncurry_comp, hL, ← hU]
    exact hGU
  · refine (cancel_mono S.core.ι).1 (Eq.trans ?_ hG₀)
    refine Eq.trans ?_ (congrArg (SSet.atTime 0 _ ≫ ·) hL)
    refine Eq.trans ?_ (atTime_pinnedUncurry 0 L).symm
    rfl

/-- The degeneracy of the objects, into the pinned equivalences. -/
noncomputable def toPinnedEquivalences (S : SSet.{u}) [SSet.Quasicategory S] :
    (pinnedDiagram S.core).obj (op ⦋0⦌) ⟶ (pinnedEquivalences S : SSet.{u}) :=
  SSet.Subcomplex.lift ((pinnedDiagram S.core).σ 0)
      ((range_le_pinnedEquivalences_iff _).2 fun c ↦ by
    rw [cylinderEdge_pinnedUncurry,
      show pinnedSimplex (((pinnedDiagram S.core).σ 0).app _ c) = S.σ 0 (pinnedSimplex c) from
        pinnedSimplex_map (SimplexCategory.σ 0) c]
    exact SSet.isEquivalenceEdge_σ _)

omit hS in
/-- Degenerate equivalences have their object as source. -/
theorem toPinnedEquivalences_source :
    toPinnedEquivalences S ≫ pinnedEquivalencesSource S =
      evalPinned S.core (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := by
  refine (Category.assoc _ _ _).symm.trans ((pinnedDiagram_map_evalPinned _ _).trans ?_)
  exact congrArg (evalPinned S.core) (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

/-- The invertible morphisms of the classification relative to the core are the pinned
equivalences. -/
theorem invertibleEdges_pinnedDiagram_core :
    (pinnedDiagram S.core).invertibleEdges = pinnedEquivalences S := by
  have := SSet.kanComplex_core hS
  refine le_antisymm (fun m x hx ↦ ?_) (fun m x hx i ↦ ?_)
  · have h : SSet.Subcomplex.range (SSet.yonedaEquiv.symm x) ≤ pinnedEquivalences S := by
      refine (range_le_pinnedEquivalences_iff _).2 fun c ↦ ?_
      obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective c
      obtain ⟨f, hf, hf'⟩ := hx j
      rw [cylinderEdge_pinnedUncurry]
      refine isEquivalenceEdge_pinnedSimplex_of_π₀_eq hS le_rfl ?_
        (isEquivalenceEdge_of_isInvertibleEdge hS le_rfl hf')
      exact hf.trans (congrArg SSet.π₀.mk
        (SSet.yonedaEquiv_symm_app_objEquiv_symm x _).symm)
    exact h _ ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.yonedaEquiv.apply_symm_apply x⟩
  · let c : (pinnedEquivalences S : SSet.{u}) _⦋0⦌ :=
      ⟨_, (pinnedEquivalences S).map (SimplexCategory.const ⦋0⦌ m.unop i).op hx⟩
    obtain ⟨z, hz⟩ : ∃ z, (toPinnedEquivalences S ≫ pinnedEquivalencesSource S).app _ z =
        (pinnedEquivalencesSource S).app _ c := by
      have : IsIso (toPinnedEquivalences S ≫ pinnedEquivalencesSource S) :=
        toPinnedEquivalences_source (S := S) ▸ isIso_evalPinned_point _
      exact ((isIso_iff_bijective _).1 inferInstance).2 _
    refine ⟨_, ?_, SimplicialSpace.isInvertibleEdge_σ _ z⟩
    exact congrArg (SSet.mapπ₀ (pinnedEquivalences S).ι)
      ((mapπ₀_bijective_of_rlp _ (rlp_pinnedEquivalencesSource hS)).1
        (a₁ := SSet.π₀.mk ((toPinnedEquivalences S).app _ z)) (a₂ := SSet.π₀.mk c)
        (congrArg SSet.π₀.mk hz))

/-- The classification relative to the core is a complete Segal space. -/
theorem isCompleteSegalSpace_pinnedDiagram_core :
    (pinnedDiagram S.core).IsCompleteSegalSpace := by
  have := SSet.kanComplex_core hS
  refine { isSegalSpace_pinnedDiagram hS le_rfl with complete := ?_ }
  have hs : IsWeakEquivalence (toPinnedEquivalences S) := by
    refine (IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_rlp (rlp_pinnedEquivalencesSource hS))).1 ?_
    have : IsIso (toPinnedEquivalences S ≫ pinnedEquivalencesSource S) :=
      toPinnedEquivalences_source (S := S) ▸ isIso_evalPinned_point _
    exact IsWeakEquivalence.of_isIso _
  have hE := invertibleEdges_pinnedDiagram_core hS
  have e : (pinnedDiagram S.core).toInvertibleEdges =
      toPinnedEquivalences S ≫ SSet.Subcomplex.homOfLE hE.ge :=
    (cancel_mono (pinnedDiagram S.core).invertibleEdges.ι).1 rfl
  have : IsIso (SSet.Subcomplex.homOfLE hE.ge) :=
    ⟨SSet.Subcomplex.homOfLE hE.le, rfl, rfl⟩
  rw [e]
  exact (IsWeakEquivalence.comp_iff_right hs).2 (IsWeakEquivalence.of_isIso _)

end Canon
