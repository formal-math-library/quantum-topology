import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn

/-!
# Cores of simplicial sets of maps into a quasicategory

In the quasicategory of maps into a quasicategory an edge is an equivalence as soon as its values at vertices are. So an
invertible homotopy is an equivalence there, and restriction along an inclusion is a Kan fibration
of cores.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Corollary 3.5.12.
See more: Lurie, Higher topos theory, Proposition 1.2.7.3; Lurie, Kerodon, Theorem 4.4.4.4,
Corollary 4.4.5.4 (tags 01DK, 01F4).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen
open SSet.Truncated (HomotopyCategory₂)

universe u

namespace SSet

variable {K C X : SSet.{u}}

/-- The value at a vertex of an edge of maps. -/
theorem evalVertex_yonedaEquiv_curry {n : ℕ} (G : K ⊗ Δ[n] ⟶ X) (k : K _⦋0⦌) :
    (Canon.evalVertex k X).app _ (yonedaEquiv (curry G)) =
      G.app _ (K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op k, stdSimplex.objEquiv.symm (𝟙 _)) := by
  rw [← yonedaEquiv_comp, Canon.comp_evalVertex, uncurry_curry]
  rfl

/-- Under a map out of a cylinder a vertex traces the value of the adjoint edge of maps. -/
theorem evalVertex_app_edge (e : ((ihom K).obj X) _⦋1⦌) (k : K _⦋0⦌) :
    cylinderEdge (lift (snd _ _) (fst _ _) ≫ uncurry (yonedaEquiv.symm e)) k =
      (Canon.evalVertex k X).app _ e := by
  conv_rhs => rw [← yonedaEquiv.apply_symm_apply e, ← curry_uncurry (yonedaEquiv.symm e),
    evalVertex_yonedaEquiv_curry]
  refine congrArg ((uncurry (yonedaEquiv.symm e)).app _) (Prod.ext ?_ rfl)
  exact congrArg (fun g ↦ K.map (Quiver.Hom.op g) k) (Subsingleton.elim _ _)

/-- An edge of maps with equivalences as values has a right inverse with equivalences as values. -/
theorem exists_right_inverse_of_evalVertex [Quasicategory X]
    {f g : ((ihom K).obj X) _⦋0⦌} (e : Edge f g)
    (he : ∀ k, IsEquivalenceEdge_o (Edge.mk' ((Canon.evalVertex k X).app _ e.edge))) :
    ∃ r : Edge g f, (∀ k, IsEquivalenceEdge_o (Edge.mk' ((Canon.evalVertex k X).app _ r.edge))) ∧
      Nonempty (Edge.CompStruct e r (Edge.id f)) := by
  let U := uncurry (yonedaEquiv.symm e.edge)
  let h : (Δ[1] : SSet.{u}) ⊗ K ⟶ X := lift (snd _ _) (fst _ _) ≫ U
  have hh : IsPointwiseInvertible h := fun k ↦ evalVertex_app_edge e.edge k ▸ he k
  obtain ⟨G, hG, -, hr⟩ := hh.exists_inverse_lift hasEquivalenceHornFillers.lifts_from (Limits.terminal.from _)
    (Limits.terminal.hom_ext _ _)
  have hU : yonedaEquiv (curry U) = e.edge := by
    rw [show curry U = _ from curry_uncurry _, Equiv.apply_symm_apply]
  have side : ∀ (i : Fin 3) (φ : ⦋1⦌ ⟶ ⦋1⦌), i ≠ 0 →
      (∀ j : Fin 2, (φ.toOrderHom j : ℕ) =
        if ((SimplexCategory.δ i).toOrderHom j : ℕ) = 1 then 1 else 0) →
      K ◁ stdSimplex.map (SimplexCategory.δ i) ≫ G = K ◁ stdSimplex.map φ ≫ U := fun i φ hi hφ ↦ by
    ext m ⟨k, t⟩
    let z : ((⊥ : K.Subcomplex).unionProd (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex) :
        SSet.{u}).obj m :=
      ⟨(k, (stdSimplex.map (SimplexCategory.δ i)).app m t), Or.inl ⟨trivial,
        mem_horn_of_missing _ i hi fun _ ↦ Fin.succAbove_ne i _⟩⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG m) z).trans ?_
    refine congrArg (U.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext j
    refine Eq.trans ?_ (hφ _).symm
    exact apply_ite Fin.val _ _ _
  let t : ((ihom K).obj X) _⦋2⦌ := yonedaEquiv (curry G)
  have h₂ : ((ihom K).obj X).δ 2 t = e.edge := by
    rw [δ_yonedaEquiv_curry, side 2 (𝟙 _) (by decide) (by decide)]
    erw [stdSimplex.map_id]
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact hU
  have h₁ : ((ihom K).obj X).δ 1 t = (Edge.id f).edge := by
    rw [δ_yonedaEquiv_curry, side 1 (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) (by decide)
      (by decide), stdSimplex.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [Edge.id_edge, ← e.src_eq, ← hU, δ_yonedaEquiv_curry, ← stdSimplex.yonedaEquiv_σ_comp,
      ← curry_natural_left]
    rfl
  refine ⟨Edge.mk (((ihom K).obj X).δ 0 t)
    (((Canon.δ_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm.trans
      (congrArg _ h₂)).trans e.tgt_eq)
    (((Canon.δ_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm.trans
      (congrArg _ h₁)).trans (Edge.id f).tgt_eq),
    fun k ↦ isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hr k),
    ⟨Edge.CompStruct.mk t h₂ rfl h₁⟩⟩
  show cylinderEdge (inverseSide G) k =
    (Canon.evalVertex k X).app _ (((ihom K).obj X).δ 0 (yonedaEquiv (curry G)))
  rw [δ_yonedaEquiv_curry, evalVertex_yonedaEquiv_curry]
  refine congrArg (G.app _) (Prod.ext ?_ rfl)
  exact congrArg (fun g ↦ K.map (Quiver.Hom.op g) k) (Subsingleton.elim _ _)

/-- An edge of maps into a quasicategory is an equivalence exactly when its values at vertices
are. -/
theorem isEquivalenceEdge_iff_evalVertex [Quasicategory X]
    (e : ((ihom K).obj X) _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' e) ↔
      ∀ k, IsEquivalenceEdge_o (Edge.mk' ((Canon.evalVertex k X).app _ e)) := by
  refine ⟨fun he k ↦ isEquivalenceEdge_mk'_app he _, fun he ↦ ?_⟩
  obtain ⟨r, hr, ⟨s⟩⟩ := exists_right_inverse_of_evalVertex (Edge.mk' e) he
  obtain ⟨r', -, ⟨s'⟩⟩ := exists_right_inverse_of_evalVertex r hr
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk]
  have h₁ := s.toTruncated.homotopyCategory₂_fac
  have h₂ := s'.toTruncated.homotopyCategory₂_fac
  refine ⟨HomotopyCategory₂.homMk r.toTruncated, h₁, ?_⟩
  calc _ = HomotopyCategory₂.homMk r.toTruncated ≫ HomotopyCategory₂.homMk (Edge.mk' e).toTruncated ≫
        HomotopyCategory₂.homMk r.toTruncated ≫ HomotopyCategory₂.homMk r'.toTruncated := by
          rw [h₂]; exact (congrArg _ (Category.comp_id _)).symm
    _ = _ := by
      rw [← Category.assoc (HomotopyCategory₂.homMk (Edge.mk' e).toTruncated), h₁]
      exact (congrArg _ (Category.id_comp _)).trans h₂

/-- A map of simplicial sets into the maps lands in their core as soon as the values at vertices
of its edges are equivalences. -/
theorem range_le_core_ihom [Quasicategory X]
    (G : K ⊗ C ⟶ X) (hG : ∀ k c, IsEquivalenceEdge_o (Edge.mk' (G.app _ (K.σ 0 k, c)))) :
    Subcomplex.range (curry G) ≤ core ((ihom K).obj X) := by
  rintro m _ ⟨c, rfl⟩ φ
  refine (isEquivalenceEdge_iff_evalVertex _).2 fun k ↦
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hG k (C.map φ.op c))
  show G.app _ (K.σ 0 k, C.map φ.op c) =
    (Canon.evalVertex k X).app _ (((ihom K).obj X).map φ.op ((curry G).app m c))
  rw [← NatTrans.naturality_apply (curry G), ← NatTrans.comp_app_apply, Canon.comp_evalVertex,
    uncurry_curry]
  refine congrArg (G.app _) (Prod.ext ?_ rfl)
  exact congrArg (fun g ↦ K.map (Quiver.Hom.op g) k) (Subsingleton.elim _ _)

/-- An invertible homotopy is an equivalence in the quasicategory of maps. -/
theorem Homotopy.IsInvertible.isEquivalenceEdge_funEdge [Quasicategory X] {f g : K ⟶ X}
    {H : Homotopy f g} (hH : H.IsInvertible) :
    IsEquivalenceEdge_o (funEdge H.h H.h₀ H.h₁) := by
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
    (isEquivalenceEdge_iff_evalVertex _ |>.2 fun k ↦ isEquivalenceEdge_of_edge_eq ?_ (hH k))
  show H.h.app _ ((Edge.id k).edge, stdSimplex.objMk₁ 1) =
    (Canon.evalVertex k X).app _ (yonedaEquiv (curry H.h))
  rw [evalVertex_yonedaEquiv_curry]
  refine congrArg (H.h.app _) (Prod.ext ?_ (stdSimplex.objEquiv.injective ?_))
  · rw [Edge.id_edge]
    exact congrArg (fun g ↦ K.map (Quiver.Hom.op g) k) (Subsingleton.elim _ _)
  · ext j
    fin_cases j <;> rfl

/-- Invertibly homotopic maps are equivalent in the quasicategory of maps. -/
theorem exists_invStruct_of_isInvertible [Quasicategory X] {f g : K ⟶ X} {H : Homotopy f g}
    (hH : H.IsInvertible) : ∃ e : Edge (homVertex_o f) (homVertex_o g), IsEquivalenceEdge_o e :=
  ⟨_, hH.isEquivalenceEdge_funEdge⟩

/-- Restriction to a subcomplex of maps into a quasicategory is a Kan fibration of cores. -/
theorem fibration_coreMap_pre_ι {S : SSet.{u}} [Quasicategory S] 
    {B : SSet.{u}} (A : B.Subcomplex) :
    Fibration (coreMap ((MonoidalClosed.pre A.ι).app S)) := by
  rw [fibration_iff]
  intro _ _ j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  let k₁ : B ⊗ (Λ[n + 1, i] : SSet.{u}) ⟶ S := uncurry (u ≫ (core ((ihom B).obj S)).ι)
  let k₂ : (A : SSet.{u}) ⊗ Δ[n + 1] ⟶ S :=
    uncurry (v ≫ (core ((ihom (A : SSet.{u})).obj S)).ι)
  have w : A.ι ▷ (Λ[n + 1, i] : SSet.{u}) ≫ k₁ = (A : SSet.{u}) ◁ Λ[n + 1, i].ι ≫ k₂ := by
    rw [← uncurry_pre_app, ← uncurry_natural_left]
    exact congrArg uncurry (sq.w =≫ (core _).ι)
  have po := Subcomplex.unionProd.isPushout A (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let f := po.desc k₁ k₂ w
  have key : ∀ {B' C' : SSet.{u}} (φ : C' ⟶ (core ((ihom B').obj S) : SSet.{u})) (b : B' _⦋0⦌)
      (c : C' _⦋1⦌),
      IsEquivalenceEdge_o (Edge.mk' ((uncurry (φ ≫ (core _).ι)).app _ (B'.σ 0 b, c))) :=
    fun {B' C'} φ b c ↦ by
      have h := (φ.app _ c).2 (𝟙 _)
      rw [op_id, Functor.map_id_apply] at h
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
        (isEquivalenceEdge_mk'_app h (Canon.evalVertex b S))
      show ((φ ≫ (core _).ι) ≫ Canon.evalVertex b S).app _ c = _
      rw [Canon.comp_evalVertex]
      exact congrArg ((uncurry (φ ≫ (core _).ι)).app _) (Prod.ext
        (congrArg (fun g ↦ B'.map (Quiver.Hom.op g) b) (Subsingleton.elim _ _)) rfl)
  have hf : IsVerticallyInvertible f := by
    rintro b e (h | h)
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (po.inl_desc k₁ k₂ w) _)
          ((B.σ 0 b, ⟨e, h.2⟩) : (B ⊗ (Λ[n + 1, i] : SSet.{u})) _⦋1⦌)).symm
        (key u b ⟨e, h.2⟩)
    · have hb : b ∈ A.obj _ := by
        have := A.map (SimplexCategory.δ (0 : Fin 2)).op h.1
        exact Set.mem_of_eq_of_mem (B.δ_comp_σ_self_apply (i := 0) b).symm this
      exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (po.inr_desc k₁ k₂ w) _)
          (((A : SSet.{u}).σ 0 ⟨b, hb⟩, e) : ((A : SSet.{u}) ⊗ Δ[n + 1]) _⦋1⦌)).symm (key v ⟨b, hb⟩ e)
  obtain ⟨G, hG, hGe⟩ := exists_extension_horn hasEquivalenceHornFillers A i f hf
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift (curry G) (range_le_core_ihom G hGe), ?_, ?_⟩
  · rw [← cancel_mono (core _).ι, Category.assoc, Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Subcomplex.unionProd.ι₁_ι_assoc, hG, po.inl_desc]
  · rw [← cancel_mono (core _).ι, Category.assoc]
    show Subcomplex.lift (curry G) _ ≫ (core _).ι ≫ (MonoidalClosed.pre A.ι).app S = _
    rw [Subcomplex.lift_ι_assoc]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, ← Subcomplex.unionProd.ι₂_ι_assoc, hG, po.inr_desc]

/-- The core of a quasicategory is a Kan complex. -/
instance kanComplex_core_of_quasicategory (X : SSet.{u}) [Quasicategory X] :
    KanComplex (X.core : SSet.{u}) :=
  kanComplex_core hasEquivalenceHornFillers

end SSet
