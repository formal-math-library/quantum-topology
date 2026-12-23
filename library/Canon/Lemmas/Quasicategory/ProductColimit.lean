import Canon.AlgebraicTopology.Quasicategory.Limit.ConeSpaceMap
import Canon.AlgebraicTopology.Quasicategory.NCategory.Axioms
import Canon.Lemmas.Quasicategory.NerveLimit
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.SSet.MapsToColimitNerve

/-!
# Products that preserve colimits in nerves of semilattices and in their slices

In the nerve of a meet semilattice the product with `x` preserves small colimits exactly when
`x ⊓ ·` preserves least upper bounds. The property is invariant under isomorphisms, and the
slice of the nerve over an element `a` is isomorphic to the nerve of the elements below `a`, so
internal homs over given elements amount to distributivity below each of them.

## Main results

* `SSet.productPreservesColimits_iff_of_iso`: invariance under isomorphisms.
* `SSet.productPreservesColimits_nerve_iff`: the criterion in the nerve of a semilattice.
* `SSet.hasInternalHomsOverCells_nerve_iff`: the criterion for internal homs over elements.
-/

universe w u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial
  Opposite

namespace SSet

open InitialVertex NerveLimit

section Iso

variable {S T : SSet.{u}}

/-- An isomorphism carries a limit cone to a limit cone. -/
theorem isLimitCone_coneSpaceMap (F : S ⟶ T) [IsIso F] {K : SSet.{u}} {p : K ⟶ S}
    {c : (coneSpace p) _⦋0⦌} (hc : IsLimitCone c) :
    IsLimitCone ((coneSpaceMap F p).app _ c) := by
  have : IsIso (coneSpaceMap F p) := by
    unfold coneSpaceMap
    have h₁ : IsIso (eHomWhiskerLeft SSet Δ[1] F) := (inferInstance : IsIso ((ihom Δ[1]).map F))
    have h₀ : IsIso (eHomWhiskerLeft SSet Δ[0] F) := (inferInstance : IsIso ((ihom Δ[0]).map F))
    have : IsIso ((ihom K).map (eHomWhiskerLeft SSet Δ[0] F) ⊗ₘ
        (ihom K).map (eHomWhiskerLeft SSet Δ[0] F)) := inferInstance
    apply pullback.map_isIso
  exact (isHomTerminal_iff_of_iso (asIso (coneSpaceMap F p)) c).2 hc

/-- The product with an object preserves colimits as soon as it does so in an isomorphic
simplicial set. -/
theorem productPreservesColimits_of_iso (e : S ≅ T) {x : S _⦋0⦌}
    (h : ProductPreservesColimits.{w} S x) :
    ProductPreservesColimits.{w} T (e.hom.app _ x) := by
  obtain ⟨obj, pr₁, pr₂, h₁s, h₁t, h₂s, h₂t, hc, hp⟩ := h
  have hv : ∀ (pr : S ⟶ sHom Δ[1] S) (g : S ⟶ S) (i : Fin 2),
      pr ≫ S.evVertex i = g ≫ S.toEHomStdSimplexZero →
        (e.inv ≫ pr ≫ eHomWhiskerLeft SSet Δ[1] e.hom) ≫ T.evVertex i =
          (e.inv ≫ g ≫ e.hom) ≫ T.toEHomStdSimplexZero := by
    intro pr g i hg
    simp only [Category.assoc, coneSpaceMap_evVertex_naturality, coneSpaceMap_toEHom_naturality]
    rw [reassoc_of% hg]
  refine ⟨e.inv ≫ obj ≫ e.hom, e.inv ≫ pr₁ ≫ eHomWhiskerLeft SSet Δ[1] e.hom,
    e.inv ≫ pr₂ ≫ eHomWhiskerLeft SSet Δ[1] e.hom, hv _ _ _ h₁s, ?_, hv _ _ _ h₂s, ?_,
    fun y ↦ ?_, fun K hK p c hc ↦ ?_⟩
  · refine (hv _ _ _ h₁t).trans ?_
    rw [const_comp, comp_const]
  · refine (hv _ (𝟙 S) 1 (h₂t.trans (Category.id_comp _).symm)).trans ?_
    rw [Category.id_comp, e.inv_hom_id, Category.id_comp]
  · obtain ⟨c, ha, hl, hlim⟩ := hc (e.inv.app _ y)
    have hd : pairDiagram x (e.inv.app _ y) ≫ e.hom = pairDiagram (e.hom.app _ x) y := by
      unfold pairDiagram
      refine coprod.hom_ext ?_ ?_
      · rw [coprod.inl_desc_assoc, coprod.inl_desc, yonedaEquiv_symm_comp]
      · rw [coprod.inr_desc_assoc, coprod.inr_desc, yonedaEquiv_symm_comp]
        exact congrArg yonedaEquiv.symm (congrArg (fun φ : T ⟶ T ↦ φ.app _ y) e.inv_hom_id)
    have main : ∀ q, pairDiagram x (e.inv.app _ y) ≫ e.hom = q →
        ∃ c' : (coneSpace q) _⦋0⦌, coneApex c' = (e.inv ≫ obj ≫ e.hom).app _ y ∧
          (pullback.fst _ _ : coneSpace q ⟶ _).app _ c' =
            ((ihom _).map (eHomWhiskerLeft SSet Δ[1] e.hom)).app _
              ((pullback.fst _ _ : coneSpace (pairDiagram x (e.inv.app _ y)) ⟶ _).app _ c) ∧
          IsLimitCone c' := by
      rintro q rfl
      exact ⟨(coneSpaceMap e.hom _).app _ c,
        (coneApex_coneSpaceMap e.hom _ c).trans (congrArg (fun z ↦ e.hom.app _ z) ha),
        coneLegs_coneSpaceMap e.hom _ c, isLimitCone_coneSpaceMap e.hom hlim⟩
    obtain ⟨c', ha', hl', hlim'⟩ := main _ hd
    refine ⟨c', ha', hl'.trans ?_, hlim'⟩
    rw [hl, coneSpaceMap_diagramVertex]
    congr 1
    refine coprod.hom_ext ?_ ?_ <;>
      simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_desc, coprod.inr_desc,
        yonedaEquiv_symm_comp] <;> rfl
  · exact MapsToColimit.comp (mapsToColimit_of_isIso e.inv hc) fun c' hc' ↦
      MapsToColimit.comp (hp K hK _ c' hc') fun c'' hc'' ↦ mapsToColimit_of_isIso e.hom hc''

/-- The product with an object preserves colimits exactly when it does so in an isomorphic
simplicial set. -/
theorem productPreservesColimits_iff_of_iso (e : S ≅ T) (x : S _⦋0⦌) :
    ProductPreservesColimits.{w} S x ↔ ProductPreservesColimits.{w} T (e.hom.app _ x) := by
  refine ⟨productPreservesColimits_of_iso e, fun h ↦ ?_⟩
  have h' := productPreservesColimits_of_iso e.symm h
  have hx : e.symm.hom.app _ (e.hom.app _ x) = x :=
    congrArg (fun φ : S ⟶ S ↦ φ.app _ x) e.hom_inv_id
  rwa [hx] at h'

end Iso

section Semilattice

/-- A vertex of the disjoint union of two points lies on one of them. -/
theorem exists_vertex_two_points (k : (Δ[0] ⨿ Δ[0] : SSet.{u}) _⦋0⦌) :
    (∃ r, k = (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app _ r) ∨
      ∃ r, k = (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app _ r := by
  obtain ⟨⟨_ | _⟩, r, hr⟩ := Types.jointly_surjective _
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌))
      (colimit.isColimit (pair (Δ[0] : SSet.{u}) Δ[0]))) k
  exacts [.inl ⟨r, hr.symm⟩, .inr ⟨r, hr.symm⟩]

variable {P : Type u} [SemilatticeInf P]

/-- The vertices of the diagram of two points are the two points. -/
theorem range_pairDiagram (a b : P) :
    (Set.range fun k ↦ nerveEquiv
      ((pairDiagram (S := nerve P) (nerveEquiv.symm a) (nerveEquiv.symm b)).app (op ⦋0⦌) k)) =
      {a, b} := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    rcases exists_vertex_two_points k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · left
      exact congrArg nerveEquiv ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ nerve P ↦ φ.app _ t)
        (coprod.inl_desc _ _)).trans (InitialVertex.yonedaEquiv_symm_app _ _))
    · right
      exact congrArg nerveEquiv ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ nerve P ↦ φ.app _ t)
        (coprod.inr_desc _ _)).trans (InitialVertex.yonedaEquiv_symm_app _ _))
  · rintro (rfl | rfl)
    · exact ⟨(coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0),
        (congrArg nerveEquiv ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ nerve P ↦ φ.app _ _)
          (coprod.inl_desc _ _)).trans (InitialVertex.yonedaEquiv_symm_app _ _))).trans
            (Equiv.apply_symm_apply _ _)⟩
    · exact ⟨(coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0),
        (congrArg nerveEquiv ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ nerve P ↦ φ.app _ _)
          (coprod.inr_desc _ _)).trans (InitialVertex.yonedaEquiv_symm_app _ _))).trans
            (Equiv.apply_symm_apply _ _)⟩

/-- The simplices of the nerve of a discrete category on a small type are small. -/
theorem small_nerve_discrete (I : Type u) [Small.{w} I] (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((nerve (Discrete I)).obj n) := by
  refine small_of_injective
    (f := fun (k : ComposableArrows (Discrete I) n.unop.len) i ↦ (k.obj i).as) ?_
  intro k k' h
  exact CategoryTheory.Functor.ext (fun i ↦ Discrete.ext (congrFun h i))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- In the nerve of a small meet semilattice the product with `x` preserves small colimits exactly
when `x ⊓ ·` preserves least upper bounds. -/
theorem productPreservesColimits_nerve_iff [Small.{w} P] (x : P) :
    ProductPreservesColimits.{w} (nerve P) (nerveEquiv.symm x) ↔
      ∀ (s : Set P) (a : P), IsLUB s a → IsLUB ((x ⊓ ·) '' s) (x ⊓ a) := by
  constructor
  · rintro ⟨obj, pr₁, pr₂, -, -, -, -, hc, hp⟩ s a hs
    have hobj : ∀ y : P, nerveEquiv (obj.app (op ⦋0⦌) (nerveEquiv.symm y)) = x ⊓ y := by
      intro y
      obtain ⟨c, ha, -, hlim⟩ := hc (nerveEquiv.symm y)
      have h := (isLimitCone_iff_isGLB _ c).1 hlim
      rw [range_pairDiagram, ha] at h
      exact h.unique isGLB_pair
    let q : nerve (Discrete s) ⟶ nerve P := nerveMap (Discrete.functor fun i : s ↦ (i : P))
    have hq : Set.range (fun k ↦ nerveEquiv (q.app (op ⦋0⦌) k)) = s := by
      ext z
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (k.obj 0).as.2, fun hz ↦ ⟨nerveEquiv.symm ⟨⟨z, hz⟩⟩, rfl⟩⟩
    obtain ⟨c, hca⟩ := (exists_coconeApex_eq_iff q (nerveEquiv.symm a)).2 fun k ↦ by
      rw [Equiv.apply_symm_apply]
      exact hs.1 (hq.le ⟨k, rfl⟩)
    have hcc : IsColimitCocone c := (isColimitCocone_iff_isLUB q c).2 (by
      rw [hq, hca, Equiv.apply_symm_apply]; exact hs)
    have h := (mapsToColimit_nerve_iff_isLUB obj q c).1
      (hp _ (fun n ↦ small_nerve_discrete _ n) q c hcc)
    rw [hca, hobj] at h
    have hr : (Set.range fun k ↦ nerveEquiv ((q ≫ obj).app (op ⦋0⦌) k)) = (x ⊓ ·) '' s := by
      ext z
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨nerveEquiv (q.app _ k), hq.le ⟨k, rfl⟩, (hobj _).symm.trans
          (congrArg (fun v ↦ nerveEquiv (obj.app (op ⦋0⦌) v)) (Equiv.symm_apply_apply _ _))⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨nerveEquiv.symm ⟨⟨y, hy⟩⟩,
          (congrArg (fun v ↦ nerveEquiv (obj.app (op ⦋0⦌) v))
            (nerveEquiv.injective (show nerveEquiv (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨⟨y, hy⟩⟩)) =
              nerveEquiv (nerveEquiv.symm y) from rfl))).trans (hobj y)⟩
    rwa [hr] at h
  · intro hx
    let f : nerve P ⟶ nerve P :=
      nerveMap (Monotone.functor (f := fun y ↦ x ⊓ y) fun _ _ h ↦ inf_le_inf_left x h)
    have hf : ∀ y, nerveEquiv (f.app (op ⦋0⦌) y) = x ⊓ nerveEquiv y := fun _ ↦ rfl
    have h₁ : ∀ z, nerveEquiv (f.app (op ⦋0⦌) z) ≤
        nerveEquiv ((const (nerveEquiv.symm x) : nerve P ⟶ nerve P).app _ z) := fun z ↦ by
      exact ((hf z).trans_le inf_le_left).trans_eq
        ((congrArg nerveEquiv (const_app_zero (X := nerve P) _ z)).trans
          (Equiv.apply_symm_apply _ x)).symm
    have h₂ : ∀ z, nerveEquiv (f.app (op ⦋0⦌) z) ≤
        nerveEquiv ((𝟙 (nerve P) : nerve P ⟶ nerve P).app _ z) := fun z ↦ by
      rw [hf]
      exact inf_le_right
    refine ⟨f, curry (switch f (const _) h₁), curry (switch f (𝟙 _) h₂),
      (CommaNerve.curry_switch_comp_evVertex _ _ h₁).1,
      (CommaNerve.curry_switch_comp_evVertex _ _ h₁).2,
      (CommaNerve.curry_switch_comp_evVertex _ _ h₂).1,
      (CommaNerve.curry_switch_comp_evVertex _ _ h₂).2.trans (Category.id_comp _),
      fun y ↦ ?_, fun K _ p c hc ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
      obtain ⟨c, hca⟩ := (exists_coneApex_eq_iff
        (pairDiagram (nerveEquiv.symm x) (nerveEquiv.symm y))
          (f.app _ (nerveEquiv.symm y))).2 fun k ↦ by
        have hk := (range_pairDiagram x y).le ⟨k, rfl⟩
        have e := (hf (nerveEquiv.symm y)).trans (congrArg (x ⊓ ·) (Equiv.apply_symm_apply _ y))
        rcases hk with hk | hk
        exacts [(e.trans_le inf_le_left).trans_eq hk.symm,
          (e.trans_le inf_le_right).trans_eq hk.symm]
      refine ⟨c, hca, ?_, (isLimitCone_iff_isGLB _ c).2 ?_⟩
      · refine yonedaEquiv.symm.injective
          ((vertexSeparated_nerve P).hom_ext_ihom_ihom fun t k z ↦ ?_)
        let E := fun v : ((ihom (Δ[0] ⨿ Δ[0] : SSet.{u})).obj ((ihom Δ[1]).obj (nerve P))) _⦋0⦌ ↦
          ((ihom.ev Δ[1]).app (nerve P)).app (op ⦋0⦌)
            (t, ((ihom.ev (Δ[0] ⨿ Δ[0] : SSet.{u})).app ((ihom Δ[1]).obj (nerve P))).app (op ⦋0⦌)
              (k, v))
        refine (congrArg E
            (InitialVertex.yonedaEquiv_symm_app _ z)).trans (Eq.trans ?_ (congrArg E
              (InitialVertex.yonedaEquiv_symm_app _ z)).symm)
        refine Eq.trans ?_ (congrArg (fun v ↦ ((ihom.ev Δ[1]).app (nerve P)).app (op ⦋0⦌) (t, v))
          (ev_diagramVertex _ k)).symm
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
        rcases exists_vertex_two_points k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        all_goals first
          | rw [← NatTrans.comp_app_apply _ (coprod.desc _ _), coprod.inl_desc]
          | rw [← NatTrans.comp_app_apply _ (coprod.desc _ _), coprod.inr_desc]
        all_goals rw [InitialVertex.yonedaEquiv_symm_app]
        all_goals fin_cases i
        · refine ((ev₂_coneLegs_zero _ c _).trans hca).trans
            ((ev_curry (switch f (const _) h₁) _ _).trans (switch_zero _ _ h₁ _)).symm
        · refine (ev₂_coneLegs_one _ c _).trans (Eq.trans ?_
            ((ev_curry (switch f (const _) h₁) _ _).trans (switch_one _ _ h₁ _)).symm)
          exact ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ nerve P ↦ φ.app _ r)
            (coprod.inl_desc _ _)).trans (InitialVertex.yonedaEquiv_symm_app _ _)).trans
              (const_app_zero (X := nerve P) (Y := nerve P) (nerveEquiv.symm x) _).symm
        · refine ((ev₂_coneLegs_zero _ c _).trans hca).trans
            ((ev_curry (switch f (𝟙 _) h₂) _ _).trans (switch_zero _ _ h₂ _)).symm
        · refine (ev₂_coneLegs_one _ c _).trans (Eq.trans ?_
            ((ev_curry (switch f (𝟙 _) h₂) _ _).trans (switch_one _ _ h₂ _)).symm)
          exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ nerve P ↦ φ.app _ r)
            (coprod.inr_desc _ _)).trans (InitialVertex.yonedaEquiv_symm_app _ _)
      · rw [range_pairDiagram, hca]
        exact isGLB_pair
    · rw [mapsToColimit_nerve_iff_isLUB]
      have hs := hx _ _ ((isColimitCocone_iff_isLUB p c).1 hc)
      rw [← Set.range_comp] at hs
      exact hs

end Semilattice

section Slice

variable {P : Type u} [SemilatticeInf P] (a : P)

/-- The slice of the nerve of a semilattice over an element `a`. -/
noncomputable abbrev nerveSlice : SSet.{u} :=
  comma (𝟙 (nerve P)) (yonedaEquiv.symm (nerveEquiv.symm a : (nerve P) _⦋0⦌))

/-- The source of an arrow of the slice, as a map to the nerve of the semilattice. -/
noncomputable abbrev nerveSliceSrc : nerveSlice a ⟶ nerve P :=
  comma.toProd _ _ ≫ fst (nerve P) Δ[0]

instance : Mono (nerveSliceSrc a) := by
  have := CommaNerve.mono_lift_evVertex (vertexSeparated_nerve P)
  have : Mono (comma.toProd (𝟙 (nerve P))
      (yonedaEquiv.symm (nerveEquiv.symm a : (nerve P) _⦋0⦌))) := pullback.snd_of_mono
  have : IsIso (fst (nerve P) (Δ[0] : SSet.{u})) :=
    ⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _), CartesianMonoidalCategory.hom_ext _ _
      (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩
  infer_instance

/-- The sources of the arrows of the slice over `a` lie below `a`. -/
theorem nerveSliceSrc_le (w : (nerveSlice a) _⦋0⦌) :
    nerveEquiv ((nerveSliceSrc a).app _ w) ≤ a :=
  (CommaNerve.le_of_comma_vertex _ _ w).trans_eq
    ((congrArg nerveEquiv (InitialVertex.yonedaEquiv_symm_app _ _)).trans
      (Equiv.apply_symm_apply _ a))

/-- The map from the slice over `a` to the nerve of the elements below `a`. -/
noncomputable def nerveSliceTo : nerveSlice a ⟶ nerve (Set.Iic a) where
  app m := TypeCat.ofHom fun σ ↦ Monotone.functor
    (f := fun j ↦ (⟨((nerveSliceSrc a).app m σ).obj j,
      (nerve_app_obj (nerveSliceSrc a) σ j).trans_le (nerveSliceSrc_le a _)⟩ : Set.Iic a))
    fun _ _ h ↦ ((nerveSliceSrc a).app m σ).monotone h
  naturality m l φ := by
    ext σ j
    exact congrArg (fun F : ComposableArrows P l.unop.len ↦ F.obj j)
      (ConcreteCategory.congr_hom ((nerveSliceSrc a).naturality φ) σ)

/-- The map to the slice over `a` from the nerve of the elements below `a`. -/
noncomputable def nerveSliceFrom : nerve (Set.Iic a) ⟶ nerveSlice a :=
  CommaNerve.commaLift _ _ (lift (nerveMap (Monotone.functor
    (f := fun y : Set.Iic a ↦ (y : P)) fun _ _ h ↦ h)) (stdSimplex.isTerminalObj₀.from _))
    fun t ↦ le_of_le_of_eq (nerveEquiv (C := Set.Iic a) t).2
      ((congrArg nerveEquiv (InitialVertex.yonedaEquiv_symm_app (Y := nerve P)
          (nerveEquiv.symm a) ((stdSimplex.isTerminalObj₀.from _).app _ t))).trans
            (Equiv.apply_symm_apply _ a)).symm

/-- Reading the source of an arrow of the slice undoes the inclusion of the elements below
`a`. -/
theorem nerveSliceFrom_src : nerveSliceFrom a ≫ nerveSliceSrc a =
    nerveMap (Monotone.functor (f := fun y : Set.Iic a ↦ (y : P)) fun _ _ h ↦ h) := by
  unfold nerveSliceFrom
  rw [← Category.assoc, CommaNerve.commaLift_toProd, lift_fst]

/-- The slice of the nerve of a semilattice over `a` is the nerve of the elements below `a`. -/
noncomputable def nerveSliceIso : nerveSlice a ≅ nerve (Set.Iic a) where
  hom := nerveSliceTo a
  inv := nerveSliceFrom a
  hom_inv_id := by
    rw [← cancel_mono (nerveSliceSrc a), Category.assoc, nerveSliceFrom_src, Category.id_comp]
    exact nerve_hom_ext_of_vertices fun w ↦ nerveEquiv.injective rfl
  inv_hom_id := nerve_hom_ext_of_vertices fun w ↦ nerveEquiv.injective (Subtype.ext
    (congrArg (fun φ : nerve (Set.Iic a) ⟶ nerve P ↦ nerveEquiv (φ.app (op ⦋0⦌) w))
      (nerveSliceFrom_src a)))

/-- In the nerve of a meet semilattice `P`, with `f` a map to it from the nerve of the category
of cells, the slices over the cells have internal homs exactly when, below each of their images,
meeting with an element preserves least upper bounds. -/
theorem hasInternalHomsOverCells_nerve_iff {P : Type (u + 1)} [SemilatticeInf P] [Small.{u} P]
    {n : ℕ} (f : nerve (CellCategory.{u} n) ⟶ nerve P) :
    HasInternalHomsOverCells (nerve P) f ↔
      ∀ (k : Fin (n + 1))
        (x : Set.Iic (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k)))))
        (s : Set (Set.Iic (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))))
        (b : Set.Iic (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))),
        IsLUB s b → IsLUB ((x ⊓ ·) '' s) (x ⊓ b) := by
  have hf : ∀ k, f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k)) = nerveEquiv.symm (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k)))) :=
    fun k ↦ (nerveEquiv.symm_apply_apply _).symm
  refine forall_congr' fun k ↦ ?_
  rw [hf k, Equiv.apply_symm_apply]
  constructor
  · intro h x
    obtain ⟨w, hw⟩ : ∃ w, (nerveSliceIso (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))).hom.app (op ⦋0⦌) w = nerveEquiv.symm x :=
      ⟨(nerveSliceIso (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))).inv.app _ (nerveEquiv.symm x),
        congrArg (fun φ : _ ⟶ nerve (Set.Iic (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))) ↦ φ.app (op ⦋0⦌) (nerveEquiv.symm x))
          (nerveSliceIso (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))).inv_hom_id⟩
    exact (productPreservesColimits_nerve_iff x).1
      (hw ▸ (productPreservesColimits_iff_of_iso (nerveSliceIso (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))) w).1 (h w))
  · intro h w
    obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective ((nerveSliceIso (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))).hom.app (op ⦋0⦌) w)
    exact (productPreservesColimits_iff_of_iso (nerveSliceIso (nerveEquiv (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))) w).2
      (hx ▸ (productPreservesColimits_nerve_iff x).2 (h x))

end Slice

end SSet
