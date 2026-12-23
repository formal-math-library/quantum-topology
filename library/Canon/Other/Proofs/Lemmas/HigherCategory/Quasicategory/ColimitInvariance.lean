import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts

/-!
# Invariance of colimit cocones

Two families of cocones, in the source and in the target of a map, are joined when an invertible
homotopy of their diagrams extends to one of their cylinders which at the cone points is that of
an invertible homotopy. If the map lifts up to invertible homotopy, joined families extend
together, so a cocone joined to another is a colimit exactly when that one is.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {K W W' X Y : SSet.{u}} {f : X ⟶ Y} {F : K ⟶ X} {F' : K ⟶ Y}
  (μ : Homotopy (F ≫ f) F')

namespace coconeSpace_o

/-- Two families of cocones joined over a homotopy of their diagrams. -/
def IsJoinedBy (φ : W ⟶ coconeSpace_o F) (ψ : W ⟶ coconeSpace_o F') : Prop :=
  ∃ (L : Homotopy (φ ≫ apex F ≫ f) (ψ ≫ apex F'))
    (M : Homotopy (cylinderOf φ ≫ f) (cylinderOf ψ)),
    L.IsInvertible ∧ ι₀ ▷ Δ[1] ≫ M.h = fst K W ▷ Δ[1] ≫ μ.h ∧
      ι₁ ▷ Δ[1] ≫ M.h = snd K W ▷ Δ[1] ≫ L.h

variable {μ}

/-- The homotopy of the frame put together from those of the parts. -/
theorem exists_frame_homotopy (hμ : μ.IsInvertible) {i : W ⟶ W'} [Mono i] {a : W' ⟶ X}
    {a' : W' ⟶ Y} {k : (K ⊗ W) ⊗ Δ[1] ⟶ X} {k' : (K ⊗ W) ⊗ Δ[1] ⟶ Y}
    (L : Homotopy (a ≫ f) a') (hL : L.IsInvertible) (M : Homotopy (k ≫ f) k')
    (hM₀ : ι₀ ▷ Δ[1] ≫ M.h = fst K W ▷ Δ[1] ≫ μ.h)
    (hM₁ : ι₁ ▷ Δ[1] ≫ M.h = snd K W ▷ Δ[1] ≫ i ▷ Δ[1] ≫ L.h)
    {t : (frame K i : SSet.{u}) ⟶ X} (t₀ : frame.start K i ≫ t = fst _ _ ≫ F)
    (t₁ : frame.finish K i ≫ t = snd _ _ ≫ a) (tk : frame.side K i ≫ t = k)
    {t' : (frame K i : SSet.{u}) ⟶ Y} (t₀' : frame.start K i ≫ t' = fst _ _ ≫ F')
    (t₁' : frame.finish K i ≫ t' = snd _ _ ≫ a') (tk' : frame.side K i ≫ t' = k') :
    ∃ T : Homotopy (t ≫ f) t', T.IsInvertible ∧
      frame.start K i ▷ Δ[1] ≫ T.h = fst _ _ ▷ Δ[1] ≫ μ.h ∧
      frame.finish K i ▷ Δ[1] ≫ T.h = snd _ _ ▷ Δ[1] ≫ L.h ∧
      frame.side K i ▷ Δ[1] ≫ T.h = M.h := by
  obtain ⟨T, h₀, h₁, h⟩ := frame.exists_desc_cylinder (i := i) μ.h L.h M.h hM₀ hM₁
  have e₀ : ι₀ ≫ T = t ≫ f := frame.hom_ext
    (by rw [← ι₀_comp_assoc, h₀, ι₀_comp_assoc, μ.h₀, reassoc_of% t₀])
    (by rw [← ι₀_comp_assoc, h₁, ι₀_comp_assoc, L.h₀, reassoc_of% t₁])
    (by rw [← ι₀_comp_assoc, h, M.h₀, reassoc_of% tk])
  have e₁ : ι₁ ≫ T = t' := frame.hom_ext
    (by rw [← ι₁_comp_assoc, h₀, ι₁_comp_assoc, μ.h₁, t₀'])
    (by rw [← ι₁_comp_assoc, h₁, ι₁_comp_assoc, L.h₁, t₁'])
    (by rw [← ι₁_comp_assoc, h, M.h₁, tk'])
  refine ⟨Homotopy.ofCylinder T e₀ e₁, fun z ↦ ?_, h₀, h₁, h⟩
  obtain ⟨d, hd⟩ | ⟨d, hd⟩ :
      (∃ d, (frame.start K i).app _ d = z) ∨ ∃ d, (frame.finish K i).app _ d = z := by
    obtain ⟨⟨d, e⟩, hz⟩ := z
    have he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 1]; trivial
    rcases eq_or_eq_of_mem_boundary_one he with he | he
    · refine Or.inl ⟨d, Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))⟩
      ext k
      exact congrArg Fin.val (he k).symm
    · refine Or.inr ⟨d, Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))⟩
      ext k
      exact congrArg Fin.val (he k).symm
  · subst hd
    refine isEquivalenceEdge_of_edge_eq ?_ (hμ.precomp (fst K W') d)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) _).symm.trans ?_
    exact congrArg (fun p ↦ T.app (op ⦋1⦌) p)
      (Prod.ext (congrArg Edge.edge (Edge.map_id d (frame.start K i))) rfl)
  · subst hd
    refine isEquivalenceEdge_of_edge_eq ?_ (hL.precomp (snd K W') d)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) _).symm.trans ?_
    exact congrArg (fun p ↦ T.app (op ⦋1⦌) p)
      (Prod.ext (congrArg Edge.edge (Edge.map_id d (frame.finish K i))) rfl)

/-- A family joined to the restriction of one in the target extends to one joined to that. -/
theorem IsJoinedBy.exists_lift (hμ : μ.IsInvertible) (hf : HasHomotopyLifts f) (i : W ⟶ W')
    [Mono i] {φ : W ⟶ coconeSpace_o F} {ψ : W' ⟶ coconeSpace_o F'}
    (h : IsJoinedBy μ φ (i ≫ ψ)) :
    ∃ φ' : W' ⟶ coconeSpace_o F, i ≫ φ' = φ ∧ IsJoinedBy μ φ' ψ := by
  obtain ⟨L, M, hL, hM₀, hM₁⟩ := h
  obtain ⟨a, L', hL', ha, hLa⟩ := hf i (φ ≫ apex F) (ψ ≫ apex F')
    (Homotopy.ofCylinder L.h (L.h₀.trans (Category.assoc _ _ _).symm)
      (L.h₁.trans (Category.assoc _ _ _))) fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hL x)
  have k₁ : ι₁ ≫ cylinderOf φ = snd _ _ ≫ i ≫ a := by rw [ι₁_cylinderOf, ha]
  obtain ⟨t, t₀, t₁, tk⟩ := frame.exists_desc (i := i) F a (cylinderOf φ) (ι₀_cylinderOf φ) k₁
  obtain ⟨T, hT, T₀, T₁, -⟩ := exists_frame_homotopy hμ L' hL' M hM₀
    (by rw [hM₁, hLa]; rfl) t₀ t₁ tk (t' := (frame K i).ι ≫ cylinderOf ψ)
    (by rw [← Category.assoc, frame.start_ι, ι₀_cylinderOf])
    (by rw [← Category.assoc, frame.finish_ι, ι₁_cylinderOf])
    (by rw [← Category.assoc, frame.side_ι, cylinderOf_comp])
  obtain ⟨z, M', -, hz, hzT⟩ := hf (frame K i).ι t (cylinderOf ψ) T hT
  have z₀ : ι₀ ≫ z = fst _ _ ≫ F := by rw [← frame.start_ι K i, Category.assoc, hz, t₀]
  have z₁ : ι₁ ≫ z = snd _ _ ≫ a := by rw [← frame.finish_ι K i, Category.assoc, hz, t₁]
  refine ⟨ofCylinder a z z₀ z₁, hom_ext_cylinderOf ha ?_, L',
    Homotopy.ofCylinder M'.h (by rw [M'.h₀, cylinderOf_ofCylinder]) M'.h₁,
    fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hL' x), ?_, ?_⟩
  · rw [cylinderOf_comp, cylinderOf_ofCylinder, ← frame.side_ι, Category.assoc, hz, tk]
  · show ι₀ ▷ Δ[1] ≫ M'.h = _
    rw [← frame.start_ι K i, comp_whiskerRight_assoc, hzT, T₀]
  · show ι₁ ▷ Δ[1] ≫ M'.h = _
    rw [← frame.finish_ι K i, comp_whiskerRight_assoc, hzT, T₁]

/-- A family in the target joined to the restriction of one in the source extends to one joined
to that. -/
theorem IsJoinedBy.exists_push [Quasicategory Y] (hμ : μ.IsInvertible) (i : W ⟶ W') [Mono i]
    {φ : W' ⟶ coconeSpace_o F} {ψ : W ⟶ coconeSpace_o F'} (h : IsJoinedBy μ (i ≫ φ) ψ) :
    ∃ ψ' : W' ⟶ coconeSpace_o F', i ≫ ψ' = ψ ∧ IsJoinedBy μ φ ψ' := by
  obtain ⟨L, M, hL, hM₀, hM₁⟩ := h
  obtain ⟨a, L', hL', ha, hLa⟩ := exists_homotopy_extension_forward i (φ ≫ apex F ≫ f)
    (Homotopy.ofCylinder L.h (L.h₀.trans (Category.assoc _ _ _)) L.h₁)
    fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hL x)
  let L'' : Homotopy ((φ ≫ apex F) ≫ f) a :=
    Homotopy.ofCylinder L'.h (L'.h₀.trans (Category.assoc _ _ _).symm) L'.h₁
  have k₁ : ι₁ ≫ cylinderOf ψ = snd _ _ ≫ i ≫ a := by rw [ι₁_cylinderOf, ha]
  obtain ⟨t, t₀, t₁, tk⟩ := frame.exists_desc (i := i) F' a (cylinderOf ψ) (ι₀_cylinderOf ψ) k₁
  obtain ⟨T, hT, T₀, T₁, -⟩ := exists_frame_homotopy hμ L''
    (fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hL' x)) M hM₀
    (by rw [hM₁]; exact congrArg (snd K W ▷ Δ[1] ≫ ·) hLa.symm)
    (t := (frame K i).ι ≫ cylinderOf φ)
    (by rw [← Category.assoc, frame.start_ι, ι₀_cylinderOf])
    (by rw [← Category.assoc, frame.finish_ι, ι₁_cylinderOf])
    (by rw [← Category.assoc, frame.side_ι, cylinderOf_comp]) t₀ t₁ tk
  obtain ⟨z, M', -, hz, hzT⟩ := exists_homotopy_extension_forward (frame K i).ι (cylinderOf φ ≫ f)
    (Homotopy.ofCylinder T.h (T.h₀.trans (Category.assoc _ _ _)) T.h₁)
    fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hT x)
  have z₀ : ι₀ ≫ z = fst _ _ ≫ F' := by rw [← frame.start_ι K i, Category.assoc, hz, t₀]
  have z₁ : ι₁ ≫ z = snd _ _ ≫ a := by rw [← frame.finish_ι K i, Category.assoc, hz, t₁]
  refine ⟨ofCylinder a z z₀ z₁, hom_ext_cylinderOf ha ?_, L',
    Homotopy.ofCylinder M'.h M'.h₀ (by rw [M'.h₁, cylinderOf_ofCylinder]),
    fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hL' x), ?_, ?_⟩
  · rw [cylinderOf_comp, cylinderOf_ofCylinder, ← frame.side_ι, Category.assoc, hz, tk]
  · show ι₀ ▷ Δ[1] ≫ M'.h = _
    rw [← frame.start_ι K i, comp_whiskerRight_assoc, hzT]
    exact T₀
  · show ι₁ ▷ Δ[1] ≫ M'.h = _
    rw [← frame.finish_ι K i, comp_whiskerRight_assoc, hzT]
    exact T₁

end coconeSpace_o

open coconeSpace_o in
/-- A cocone is a colimit exactly when one joined to it along a map lifting up to invertible
homotopy is. -/
theorem isColimitCocone_iff_of_isJoinedBy [Quasicategory Y] {μ : Homotopy (F ≫ f) F'}
    (hμ : μ.IsInvertible) (hf : HasHomotopyLifts f) {η : (coconeSpace_o F) _⦋0⦌}
    {η' : (coconeSpace_o F') _⦋0⦌}
    (h : IsJoinedBy μ (yonedaEquiv.symm η) (yonedaEquiv.symm η')) :
    IsColimitCocone_o η ↔ IsColimitCocone_o η' := by
  have mono : ∀ m, Mono (yonedaEquiv.symm (boundaryVertexZero.{u} m)) := fun m ↦
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  constructor
  · intro hη m ψ hψ
    have := mono m
    obtain ⟨φ, hφ, hj⟩ := IsJoinedBy.exists_lift hμ hf (yonedaEquiv.symm (boundaryVertexZero m))
      (ψ := ψ) (by rwa [yonedaEquiv_symm_comp, hψ])
    have hφ₀ : φ.app _ (boundaryVertexZero m) = η :=
      yonedaEquiv.symm.injective ((yonedaEquiv_symm_comp _ _).symm.trans hφ)
    obtain ⟨σ, rfl⟩ := hη m φ hφ₀
    obtain ⟨σ', hσ', -⟩ := IsJoinedBy.exists_push hμ
      (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι hj
    exact ⟨σ', hσ'⟩
  · intro hη' m φ hφ
    have := mono m
    obtain ⟨ψ, hψ, hj⟩ := IsJoinedBy.exists_push hμ (yonedaEquiv.symm (boundaryVertexZero m))
      (φ := φ) (by rwa [yonedaEquiv_symm_comp, hφ])
    have hψ₀ : ψ.app _ (boundaryVertexZero m) = η' :=
      yonedaEquiv.symm.injective ((yonedaEquiv_symm_comp _ _).symm.trans hψ)
    obtain ⟨σ, rfl⟩ := hη' m ψ hψ₀
    obtain ⟨σ', hσ', -⟩ := IsJoinedBy.exists_lift hμ hf
      (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι hj
    exact ⟨σ', hσ'⟩

section

variable [Quasicategory X] [Quasicategory Y]

/-- A categorical equivalence of quasicategories preserves and reflects colimit cocones. -/
theorem isColimitCocone_map_iff (hf : IsCategoricalEquivalence_o f) (η : (coconeSpace_o F) _⦋0⦌) :
    IsColimitCocone_o ((coconeSpace_o.map F f).app _ η) ↔ IsColimitCocone_o η := by
  refine (isColimitCocone_iff_of_isJoinedBy (Homotopy.isInvertible_constant (F ≫ f))
    hf.hasHomotopyLifts ⟨Homotopy.ofCylinder
      (fst _ _ ≫ yonedaEquiv.symm η ≫ coconeSpace_o.apex F ≫ f) (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans ?_), Homotopy.ofCylinder
      (fst _ _ ≫ coconeSpace_o.cylinderOf (yonedaEquiv.symm η) ≫ f) (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans ?_), ?_, ?_, ?_⟩).symm
  · rw [← yonedaEquiv_symm_comp, Category.assoc]
    rfl
  · rw [← yonedaEquiv_symm_comp η (coconeSpace_o.map F f)]
    rfl
  · exact fun x ↦ isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant _).track x) rfl
      (Homotopy.isInvertible_constant (yonedaEquiv.symm η ≫ coconeSpace_o.apex F ≫ f) x)
  · show ι₀ ▷ Δ[1] ≫ fst _ _ ≫ coconeSpace_o.cylinderOf _ ≫ f = fst K _ ▷ Δ[1] ≫ fst _ _ ≫ F ≫ f
    rw [whiskerRight_fst_assoc, reassoc_of% coconeSpace_o.ι₀_cylinderOf, whiskerRight_fst_assoc]
  · show ι₁ ▷ Δ[1] ≫ fst _ _ ≫ coconeSpace_o.cylinderOf _ ≫ f =
      snd K _ ▷ Δ[1] ≫ fst _ _ ≫ yonedaEquiv.symm η ≫ coconeSpace_o.apex F ≫ f
    rw [whiskerRight_fst_assoc, reassoc_of% coconeSpace_o.ι₁_cylinderOf, whiskerRight_fst_assoc]

variable {k k' : K ⊗ Δ[1] ⟶ X} {z z' : X _⦋0⦌}

/-- An invertible homotopy of cylinders which at the end moves the cone point along an equivalence
keeps colimit cylinders. -/
theorem IsColimitCylinder.iff_of_homotopy (L : Homotopy k k') (hL : L.IsInvertible) (e : Edge z z')
    (he : IsEquivalenceEdge_o e) (hLe : ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm e.edge) :
    IsColimitCylinder k z ↔ IsColimitCylinder k' z' := by
  have c₀ : ∀ (P : SSet.{u}), ι₀ ≫ snd P Δ[1] =
      stdSimplex.isTerminalObj₀.from P ≫ stdSimplex.δ (1 : Fin 2) := fun P ↦
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      stdSimplex.objEquiv.injective (by ext i; rfl)
  have c₁ : ∀ (P : SSet.{u}), ι₁ ≫ snd P Δ[1] =
      stdSimplex.isTerminalObj₀.from P ≫ stdSimplex.δ (0 : Fin 2) := fun P ↦
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      stdSimplex.objEquiv.injective (by ext i; rfl)
  have k₁ : ι₁ ≫ k = const z := by
    rw [← L.h₀, ← ι₀_comp_assoc, hLe, reassoc_of% c₀, stdSimplex.δ_comp_yonedaEquiv_symm,
      e.src_eq, yonedaEquiv_symm_zero, comp_const]
  have k₁' : ι₁ ≫ k' = const z' := by
    rw [← L.h₁, ← ι₁_comp_assoc, hLe, reassoc_of% c₁, stdSimplex.δ_comp_yonedaEquiv_symm,
      e.tgt_eq, yonedaEquiv_symm_zero, comp_const]
  let H := Homotopy.ofCylinder k rfl k₁
  let H' := Homotopy.ofCylinder k' rfl k₁'
  let μ : Homotopy ((ι₀ ≫ k) ≫ 𝟙 X) (ι₀ ≫ k') :=
    Homotopy.ofCylinder (L.precomp ι₀).h ((L.precomp ι₀).h₀.trans (Category.comp_id _).symm)
      (L.precomp ι₀).h₁
  refine (isColimitCylinder_iff H).trans (Iff.trans ?_ (isColimitCylinder_iff H').symm)
  let lam := snd Δ[0] Δ[1] ≫ yonedaEquiv.symm e.edge
  refine isColimitCocone_iff_of_isJoinedBy (μ := μ)
    (fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hL.precomp ι₀ x))
    (isCategoricalEquivalence_of_isIso (𝟙 X)).hasHomotopyLifts
    ⟨Homotopy.ofCylinder lam ?_ ?_, Homotopy.ofCylinder (fst K Δ[0] ▷ Δ[1] ▷ Δ[1] ≫ L.h) ?_ ?_,
      ?_, ?_, ?_⟩
  · rw [reassoc_of% c₀, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, Category.comp_id,
      yonedaEquiv_symm_comp, yonedaEquiv_symm_zero, comp_const]
    exact (yonedaEquiv_symm_zero _).symm
  · rw [reassoc_of% c₁, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      yonedaEquiv_symm_comp, yonedaEquiv_symm_zero, comp_const]
    exact (yonedaEquiv_symm_zero _).symm
  · rw [Category.comp_id]
    refine Eq.trans ?_ (coconeSpace_o.cylinderOf_yonedaEquiv_symm _).symm
    rw [ι₀_comp_assoc, L.h₀]
    rfl
  · refine Eq.trans ?_ (coconeSpace_o.cylinderOf_yonedaEquiv_symm _).symm
    rw [ι₁_comp_assoc, L.h₁]
    rfl
  · intro x
    refine isEquivalenceEdge_of_edge_eq (e := e) ?_ he
    show _ = (yonedaEquiv.symm e.edge).app _ (stdSimplex.objMk₁ 1)
    rw [show (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = stdSimplex.objEquiv.symm (𝟙 _) from
      stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl, yonedaEquiv_symm_app_objEquiv_symm]
    exact (X.map_id_apply _ _).symm
  · show ι₀ ▷ Δ[1] ≫ fst K Δ[0] ▷ Δ[1] ▷ Δ[1] ≫ L.h = fst K Δ[0] ▷ Δ[1] ≫ ι₀ ▷ Δ[1] ≫ L.h
    rw [← comp_whiskerRight_assoc, ι₀_comp, comp_whiskerRight_assoc]
  · show ι₁ ▷ Δ[1] ≫ fst K Δ[0] ▷ Δ[1] ▷ Δ[1] ≫ L.h = snd K Δ[0] ▷ Δ[1] ≫ lam
    rw [← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc, hLe, whiskerRight_snd_assoc,
      whiskerRight_snd_assoc]

omit [Quasicategory X] in
/-- Invertibly homotopic maps send a cocone to colimit cocones at the same time. -/
theorem isColimitCocone_map_iff_of_homotopy {g g' : X ⟶ Y} (H : Homotopy g g')
    (hH : H.IsInvertible) (η : (coconeSpace_o F) _⦋0⦌) :
    IsColimitCocone_o ((coconeSpace_o.map F g).app _ η) ↔
      IsColimitCocone_o ((coconeSpace_o.map F g').app _ η) := by
  refine isColimitCocone_iff_of_isJoinedBy (f := 𝟙 Y)
    (μ := Homotopy.ofCylinder (H.precomp F).h
      ((H.precomp F).h₀.trans (Category.comp_id _).symm) (H.precomp F).h₁)
    (fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hH.precomp F x))
    (isCategoricalEquivalence_of_isIso (𝟙 Y)).hasHomotopyLifts
    ⟨Homotopy.ofCylinder (H.precomp (yonedaEquiv.symm η ≫ coconeSpace_o.apex F)).h ?_ ?_,
      Homotopy.ofCylinder (H.precomp (coconeSpace_o.cylinderOf (yonedaEquiv.symm η))).h ?_ ?_,
      ?_, ?_, ?_⟩
  · refine (H.precomp _).h₀.trans ?_
    rw [Category.comp_id, ← yonedaEquiv_symm_comp η (coconeSpace_o.map F g)]
    rfl
  · refine (H.precomp _).h₁.trans ?_
    rw [← yonedaEquiv_symm_comp η (coconeSpace_o.map F g')]
    rfl
  · refine (H.precomp _).h₀.trans ?_
    rw [Category.comp_id, ← yonedaEquiv_symm_comp η (coconeSpace_o.map F g)]
    rfl
  · refine (H.precomp _).h₁.trans ?_
    rw [← yonedaEquiv_symm_comp η (coconeSpace_o.map F g')]
    rfl
  · exact fun x ↦ isEquivalenceEdge_of_edge_eq
      (e := (H.precomp (yonedaEquiv.symm η ≫ coconeSpace_o.apex F)).track x) rfl
      (hH.precomp (yonedaEquiv.symm η ≫ coconeSpace_o.apex F) x)
  · show ι₀ ▷ Δ[1] ≫ coconeSpace_o.cylinderOf _ ▷ Δ[1] ≫ H.h = fst K _ ▷ Δ[1] ≫ F ▷ Δ[1] ≫ H.h
    rw [← comp_whiskerRight_assoc, coconeSpace_o.ι₀_cylinderOf, comp_whiskerRight_assoc]
  · show ι₁ ▷ Δ[1] ≫ coconeSpace_o.cylinderOf _ ▷ Δ[1] ≫ H.h =
      snd K _ ▷ Δ[1] ≫ (yonedaEquiv.symm η ≫ coconeSpace_o.apex F) ▷ Δ[1] ≫ H.h
    rw [← comp_whiskerRight_assoc, coconeSpace_o.ι₁_cylinderOf, comp_whiskerRight_assoc]

end

section Product

open Limits

variable {ι : Type*} {P : ι → SSet.{u}} [HasProduct P]

/-- A product of quasicategories is a quasicategory. -/
theorem quasicategory_pi [∀ i, Quasicategory (P i)] : Quasicategory (∏ᶜ P) := by
  refine ⟨fun {n} i σ h₀ hn ↦ ?_⟩
  choose τ hτ using fun j ↦ Quasicategory.hornFilling h₀ hn (σ ≫ Pi.π P j)
  exact ⟨Pi.lift τ, Pi.hom_ext _ _ fun j ↦ by rw [Category.assoc, Pi.lift_π, ← hτ]⟩

/-- A cocone in a product is a colimit cocone if its projections are. -/
theorem IsColimitCocone_o.of_pi {F : K ⟶ ∏ᶜ P} {η : (coconeSpace_o F) _⦋0⦌}
    (h : ∀ i, IsColimitCocone_o ((coconeSpace_o.map F (Pi.π P i)).app _ η)) : IsColimitCocone_o η := by
  intro m φ hφ
  choose σ hσ using fun i ↦ h i m (φ ≫ coconeSpace_o.map F (Pi.π P i))
    (congrArg ((coconeSpace_o.map F (Pi.π P i)).app _) hφ)
  let a := Pi.lift fun i ↦ σ i ≫ coconeSpace_o.apex _
  let G := Pi.lift fun i ↦ coconeSpace_o.cylinderOf (σ i)
  have G₀ : ι₀ ≫ G = fst _ _ ≫ F := Pi.hom_ext _ _ fun i ↦ by
    simp only [G, Category.assoc, Pi.lift_π, coconeSpace_o.ι₀_cylinderOf]
  have G₁ : ι₁ ≫ G = snd _ _ ≫ a := Pi.hom_ext _ _ fun i ↦ by
    simp only [G, a, Category.assoc, Pi.lift_π, coconeSpace_o.ι₁_cylinderOf]
  refine ⟨coconeSpace_o.ofCylinder a G G₀ G₁, coconeSpace_o.hom_ext_cylinderOf
    (Pi.hom_ext _ _ fun i ↦ ?_) (Pi.hom_ext _ _ fun i ↦ ?_)⟩
  · show ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ a) ≫ Pi.π P i =
      (φ ≫ coconeSpace_o.apex F) ≫ Pi.π P i
    rw [Category.assoc, Pi.lift_π, ← Category.assoc, hσ i]
    rfl
  · rw [coconeSpace_o.cylinderOf_comp, coconeSpace_o.cylinderOf_ofCylinder, Category.assoc,
      Pi.lift_π, ← coconeSpace_o.cylinderOf_comp, hσ i]
    rfl

variable [Quasicategory X] [∀ i, Quasicategory (P i)]

/-- A cylinder is a colimit if its composites with the factors of a categorical equivalence to a
product are. -/
theorem IsColimitCylinder.of_pi {e : X ⟶ ∏ᶜ P} (he : IsCategoricalEquivalence_o e)
    {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = const z)
    (h : ∀ i, IsColimitCylinder (k ≫ e ≫ Pi.π P i) ((e ≫ Pi.π P i).app _ z)) :
    IsColimitCylinder k z := by
  have := quasicategory_pi (P := P)
  let H := Homotopy.ofCylinder k rfl hk
  refine (isColimitCylinder_iff H).2 ((isColimitCocone_map_iff he _).1
    (IsColimitCocone_o.of_pi fun i ↦ ?_))
  have := (isColimitCylinder_comp_iff H (e ≫ Pi.π P i)).1 (h i)
  refine (isColimitCocone_congr (Category.assoc (ι₀ ≫ k) e (Pi.π P i)).symm rfl ?_).1 this
  show (fst K Δ[0] ▷ Δ[1] ≫ k) ≫ e ≫ Pi.π P i = ((fst K Δ[0] ▷ Δ[1] ≫ k) ≫ e) ≫ Pi.π P i
  simp only [Category.assoc]

end Product

end SSet
