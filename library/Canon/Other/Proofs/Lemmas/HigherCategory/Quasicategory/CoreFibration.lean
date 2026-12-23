import Canon.Other.Proofs.HigherCategory.Quasicategory.HigherMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreKan

/-!
# Maps of cores

An inner fibration of quasicategories which lifts horns of index `0` with invertible first edge
and invertible edges at points is a Kan fibration of cores, and a trivial fibration onto a fibre
product along such a map is a trivial fibration of cores.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace SSet

variable {S S' S₁ S₂ S₀ : SSet.{u}}

/-- Every edge of a Kan complex is the first edge of a triangle and the second of another, both
with degenerate composite, so an equivalence. -/
private theorem isEquivalenceEdge_of_horns [KanComplex S] (e : S _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' e) := by
  let f : ∀ (j : Fin 3), j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ S) := fun j _ ↦
    if j = 1 then yonedaEquiv.symm (Edge.id (S.δ 1 e)).edge else yonedaEquiv.symm e
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [f] at hj hk hjk ⊢
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, ← Edge.id_edge,
      (Edge.id (S.δ 1 e)).src_eq]
  let g : ∀ (j : Fin 3), j ≠ 2 → ((Δ[1] : SSet.{u}) ⟶ S) := fun j _ ↦
    if j = 1 then yonedaEquiv.symm (Edge.id (S.δ 0 e)).edge else yonedaEquiv.symm e
  have hg : horn.IsCompatible g := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [g] at hj hk hjk ⊢
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, ← Edge.id_edge,
      (Edge.id (S.δ 0 e)).tgt_eq]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  obtain ⟨ψ, hψ⟩ := hg.exists_lift_of_kanComplex
  have hs : ∀ j hj, S.δ j (yonedaEquiv φ) = yonedaEquiv (f j hj) := fun j hj ↦ by
    rw [← hφ j hj, stdSimplex.yonedaEquiv_δ_comp]
  have ht : ∀ j hj, S.δ j (yonedaEquiv ψ) = yonedaEquiv (g j hj) := fun j hj ↦ by
    rw [← hψ j hj, stdSimplex.yonedaEquiv_δ_comp]
  have hs₂ : S.δ 2 (yonedaEquiv φ) = e := by simpa [f] using hs 2 (by decide)
  have ht₀ : S.δ 0 (yonedaEquiv ψ) = e := by simpa [g] using ht 0 (by decide)
  rw [← hs₂]
  refine isEquivalenceEdge_of_triangles _ (yonedaEquiv ψ) (hs₂.trans ht₀.symm) ?_ ?_
  · rw [show S.δ 1 (yonedaEquiv φ) = S.σ 0 (S.δ 1 e) by simpa [f] using hs 1 (by decide)]
    exact isEquivalenceEdge_σ _
  · rw [show S.δ 1 (yonedaEquiv ψ) = S.σ 0 (S.δ 0 e) by simpa [g] using ht 1 (by decide)]
    exact isEquivalenceEdge_σ _

/-- A subcomplex which is a Kan complex lies in the core. -/
theorem le_core_of_isKan (A : S.Subcomplex) [KanComplex (A : SSet.{u})] : A ≤ S.core :=
  fun _ s hs f ↦ isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
    (isEquivalenceEdge_mk'_app (isEquivalenceEdge_of_horns (S := (A : SSet.{u}))
      ⟨S.map f.op s, A.map f.op hs⟩) A.ι)

/-- The restriction of a map to subcomplexes it respects. -/
abbrev restrictMap (F : S ⟶ S') {T : S.Subcomplex} {T' : S'.Subcomplex} (h : T ≤ T'.preimage F) :
    (T : SSet.{u}) ⟶ (T' : SSet.{u}) :=
  Subcomplex.lift (T.ι ≫ F) (by rintro m _ ⟨x, rfl⟩; exact h m x.2)

/-- An inner fibration of quasicategories which lifts horns of index `0` with invertible first
edge, and invertible edges at points, restricts to a Kan fibration of cores. -/
theorem fibration_coreMap [Quasicategory S] [Quasicategory S'] (hS' : HasEquivalenceHornFillers S')
    {F : S ⟶ S'} [InnerFibration F] (hF : HasEquivalenceHornLifts F)
    (h₀ : HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (invertibleArrowsOver F)) :
    Fibration (coreMap F) := by
  rw [fibration_iff]
  intro _ _ f hf'
  simp only [J, MorphismProperty.iSup_iff] at hf'
  obtain ⟨n, ⟨i⟩⟩ := hf'
  refine ⟨fun {u v} sq ↦ ?_⟩
  let D := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).unionProd
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let π : (D : SSet.{u}) ⟶ (Λ[n + 1, i] : SSet.{u}) :=
    Subcomplex.lift (D.ι ≫ snd _ _) (by
      rintro m _ ⟨⟨⟨x, y⟩, ⟨-, hy⟩ | ⟨hx, -⟩⟩, rfl⟩
      · exact hy
      · exact hx.elim)
  have w : (π ≫ u ≫ S.core.ι) ≫ F = D.ι ≫ snd _ _ ≫ v ≫ S'.core.ι := by
    rw [Category.assoc, Category.assoc]
    exact (congrArg (π ≫ ·) ((Category.assoc _ _ _).symm.trans ((sq.w =≫ S'.core.ι).trans
      (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm
  obtain ⟨G, hG, hGF, hGe⟩ := exists_lift_horn hF hS' (⊥ : (Δ[0] : SSet.{u}).Subcomplex) i
    (fun _ _ ↦ h₀) (π ≫ u ≫ S.core.ι) (fun b e h ↦ by
      have := ((π ≫ u).app _ ⟨_, h⟩).2 (𝟙 _)
      rw [op_id, S.map_id_apply] at this
      exact this) (snd _ _ ≫ v ≫ S'.core.ι) (fun b e ↦ by
      have := (v.app _ e).2 (𝟙 _)
      rw [op_id, S'.map_id_apply] at this
      exact this) w
  let p : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let φ : (Δ[n + 1] : SSet.{u}) ⟶ S := lift (const p) (𝟙 _) ≫ G
  have hφ : Subcomplex.range φ ≤ S.core := by
    rintro m _ ⟨y, rfl⟩ g
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (hGe p ((Δ[n + 1] : SSet.{u}).map g.op y))
    refine Eq.trans (congrArg (G.app _) (Prod.ext ?_ rfl)) (NatTrans.naturality_apply φ g.op y)
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift φ hφ, ?_, ?_⟩
  · rw [← cancel_mono S.core.ι, Category.assoc, Subcomplex.lift_ι]
    refine SSet.hom_ext fun m ↦ ?_
    ext x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hG m) ⟨(_, x.1), Or.inl ⟨trivial, x.2⟩⟩
  · rw [← cancel_mono S'.core.ι, Category.assoc]
    refine (congrArg (Subcomplex.lift φ hφ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    show φ ≫ F = _
    simp only [φ, Category.assoc, hGF, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

/-- Restriction of a map to a preimage is a base change of it. -/
theorem isPullback_fromPreimage (F : S ⟶ S') (T : S'.Subcomplex) :
    IsPullback (T.preimage F).ι (T.fromPreimage F) F T.ι := by
  refine IsPullback.mk' (Subcomplex.fromPreimage_ι _ _).symm
    (fun C u u' h _ ↦ (cancel_mono (T.preimage F).ι).1 h) fun C u v h ↦ ?_
  have hu : Subcomplex.range u ≤ T.preimage F := by
    rintro m _ ⟨x, rfl⟩
    show F.app m (u.app m x) ∈ T.obj m
    exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x) (v.app m x).2
  refine ⟨Subcomplex.lift u hu, Subcomplex.lift_ι _ _, (cancel_mono T.ι).1 ?_⟩
  rw [Category.assoc, Subcomplex.fromPreimage_ι, ← Category.assoc, Subcomplex.lift_ι, h]

variable {g₁ : S₁ ⟶ S₀} {g₂ : S₂ ⟶ S₀}

/-- The pairs of compatible points of cores project to the first core by a base change of the
second map of cores. -/
theorem isPullback_coreMap (h₁ : S₁.core.preimage (pullback.fst g₁ g₂) ⊓
      S₂.core.preimage (pullback.snd g₁ g₂) ≤ S₁.core.preimage (pullback.fst g₁ g₂))
    (h₂ : S₁.core.preimage (pullback.fst g₁ g₂) ⊓
      S₂.core.preimage (pullback.snd g₁ g₂) ≤ S₂.core.preimage (pullback.snd g₁ g₂)) :
    IsPullback (restrictMap _ h₁) (restrictMap _ h₂) (coreMap g₁) (coreMap g₂) := by
  let T := S₁.core.preimage (pullback.fst g₁ g₂) ⊓ S₂.core.preimage (pullback.snd g₁ g₂)
  refine IsPullback.mk' ((cancel_mono S₀.core.ι).1 ?_) (fun C u u' e₁ e₂ ↦ ?_) fun C u v e ↦ ?_
  · show (T.ι ≫ pullback.fst g₁ g₂) ≫ g₁ = (T.ι ≫ pullback.snd g₁ g₂) ≫ g₂
    rw [Category.assoc, Category.assoc, pullback.condition]
  · refine (cancel_mono T.ι).1 (pullback.hom_ext ?_ ?_)
    · exact e₁ =≫ S₁.core.ι
    · exact e₂ =≫ S₂.core.ι
  · have e' : (u ≫ S₁.core.ι) ≫ g₁ = (v ≫ S₂.core.ι) ≫ g₂ := e =≫ S₀.core.ι
    let l := pullback.lift (u ≫ S₁.core.ι) (v ≫ S₂.core.ι) e'
    have hl : Subcomplex.range l ≤ T := by
      rintro m _ ⟨x, rfl⟩
      refine ⟨?_, ?_⟩
      · show (pullback.fst g₁ g₂).app m (l.app m x) ∈ S₁.core.obj m
        exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.lift_fst _ _ e') m) x) (u.app m x).2
      · show (pullback.snd g₁ g₂).app m (l.app m x) ∈ S₂.core.obj m
        exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.lift_snd _ _ e') m) x) (v.app m x).2
    exact ⟨Subcomplex.lift l hl, (cancel_mono S₁.core.ι).1 (pullback.lift_fst _ _ e'),
      (cancel_mono S₂.core.ι).1 (pullback.lift_snd _ _ e')⟩

/-- A trivial fibration onto a fibre product along a map which is a Kan fibration of Kan cores
restricts to a trivial fibration of cores. -/
theorem rlp_restrictMap_core [KanComplex (S₁.core : SSet.{u})] [Fibration (coreMap g₂)]
    (F : S ⟶ pullback g₁ g₂) (hF : (MorphismProperty.monomorphisms SSet.{u}).rlp F)
    (h : S.core ≤ (S₁.core.preimage (pullback.fst g₁ g₂) ⊓
      S₂.core.preimage (pullback.snd g₁ g₂)).preimage F) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictMap F h) := by
  let T := S₁.core.preimage (pullback.fst g₁ g₂) ⊓ S₂.core.preimage (pullback.snd g₁ g₂)
  have pb := isPullback_coreMap (g₁ := g₁) (g₂ := g₂) inf_le_left inf_le_right
  have hq := MorphismProperty.of_isPullback (isPullback_fromPreimage F T) hF
  have : Fibration (restrictMap (pullback.fst g₁ g₂) (T := T) inf_le_left) := by
    rw [fibration_iff]
    exact MorphismProperty.of_isPullback pb.flip ((fibration_iff _).1 inferInstance)
  have : Fibration (T.fromPreimage F) := by
    rw [fibration_iff]
    exact fun _ _ i hi ↦ hq i (J_le_monomorphisms _ hi)
  have : KanComplex (T : SSet.{u}) :=
    isFibrant_of_fibration (restrictMap (pullback.fst g₁ g₂) (T := T) inf_le_left)
  have : KanComplex (T.preimage F : SSet.{u}) := isFibrant_of_fibration (T.fromPreimage F)
  have le : T.preimage F ≤ S.core := le_core_of_isKan _
  have : IsIso (Subcomplex.homOfLE h) := ⟨Subcomplex.homOfLE le, rfl, rfl⟩
  rw [show restrictMap F h = Subcomplex.homOfLE h ≫ T.fromPreimage F from rfl]
  exact (MorphismProperty.cancel_left_of_respectsIso _ (Subcomplex.homOfLE h) _).2 hq

end SSet

namespace Canon

/-- An isomorphism restricts to an isomorphism of cores. -/
theorem isIso_coreMap {S S' : SSet.{u}} (F : S ⟶ S') [IsIso F] : IsIso (SSet.coreMap F) :=
  ⟨SSet.coreMap (inv F), by rw [← SSet.coreMap_comp, IsIso.hom_inv_id, SSet.coreMap_id],
    by rw [← SSet.coreMap_comp, IsIso.inv_hom_id, SSet.coreMap_id]⟩

end Canon
