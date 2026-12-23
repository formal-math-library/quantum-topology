import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeExtensionBackward
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.Cone
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InitialVertexExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointCocone
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible

/-!
# Cocones under a colimit cone

A map on the cone of `L` which is a colimit cocone on `L` loses nothing by restriction to `L`:
restriction of the cocones under it to the base of the cone is a trivial fibration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet.cone

variable {L X : SSet.{u}} [Quasicategory X]

/-- The tip is a point. -/
noncomputable def isTerminalTipPart (L : SSet.{u}) : IsTerminal (tipPart L : SSet.{u}) :=
  IsTerminal.ofUniqueHom
    (fun Y ↦ Subcomplex.lift (const (tip L)) (by
      rintro m - ⟨y, rfl⟩
      exact fun i ↦ rfl))
    fun Y f ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦
      Subtype.ext ((eq_tip_of_mem (f.app m y).2).trans rfl)

/-- The cocone swept out by a map on the cone. -/
noncomputable def pushHomotopy (g : cone L ⟶ X) : Homotopy g (const (g.app _ (tip L))) where
  h := push L ≫ g
  rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
  h₀ := (Category.assoc _ _ _).symm.trans (by rw [ι₀_push, Category.id_comp]; rfl)
  h₁ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Eq.trans (congrArg (g.app m) (eq_tip_of_mem (x := (push L).app m (ι₁.app m x))
      fun i ↦ sup_top_eq _)) ?_
    exact NatTrans.naturality_apply g _ _

/-- The cocone swept out by a map on the cone is initial. -/
theorem isInitialVertex_pushHomotopy (g : cone L ⟶ X) :
    IsInitialVertex_o (coconeSpace_o.ofHomotopy (pushHomotopy g)) := by
  refine (isInitialVertex_map_iff_of_rlp (coconeSpace_o.rlp_reindex_of_deformation (tipPart L)
    (push L) (ι₀_push L) (tipPart_unionProd_le L) g) _).1 ?_
  let H : Homotopy ((tipPart L).ι ≫ g) (const (g.app _ (tip L))) :=
    { h := (tipPart L).ι ▷ Δ[1] ≫ push L ≫ g
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := by rw [ι₀_comp_assoc]; exact congrArg ((tipPart L).ι ≫ ·) (pushHomotopy g).h₀
      h₁ := by rw [ι₁_comp_assoc]; exact congrArg ((tipPart L).ι ≫ ·) (pushHomotopy g).h₁ }
  have e : (coconeSpace_o.reindex (tipPart L).ι g).app _ (coconeSpace_o.ofHomotopy (pushHomotopy g)) =
      coconeSpace_o.ofHomotopy H :=
    CoconeSimplex.ext rfl (SSet.hom_ext fun _ ↦ rfl)
  rw [e]
  refine isColimitCocone_ofHomotopy_of_isTerminal (isTerminalTipPart L) H ⟨tip L, fun _ ↦ rfl⟩ ?_
  refine isEquivalenceEdge_of_edge_eq (e := Edge.id (g.app _ (tip L))) ?_
    ⟨Edge.InvStruct.invStructId _⟩
  refine (Edge.id_edge _).trans (Eq.trans ?_
    (congrArg (g.app _) (eq_tip_of_mem (x := (push L).app _ _) fun i ↦ top_sup_eq _).symm))
  refine (NatTrans.naturality_apply g (SimplexCategory.σ 0).op (tip L)).symm.trans
    (congrArg (g.app _) ?_)
  exact congrArg (fun a ↦ (cone L).map a (tip L)) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- Restriction of cocones to the base of a cone is a trivial fibration if the cylinder of the
cone is a colimit cocone. -/
theorem rlp_reindex_base (g : cone L ⟶ X)
    (hg : IsColimitCylinder (body L ≫ g) (g.app _ (tip L))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coconeSpace_o.reindex (base L) g) := by
  let r := coconeSpace_o.reindex (base L) g
  let θ := coconeSpace_o.ofHomotopy (pushHomotopy g)
  have hθ : IsInitialVertex_o θ := isInitialVertex_pushHomotopy g
  obtain ⟨H, eH, hH⟩ := hg.exists_homotopy
  have hη : IsInitialVertex_o (r.app _ θ) := by
    refine (isColimitCocone_congr (η := r.app _ θ) (η' := coconeSpace_o.ofHomotopy H)
      (Category.assoc _ _ _) rfl ?_).2 hH
    change (base L ▷ _) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ push L ≫ g = fst _ _ ▷ Δ[1] ≫ H.h
    rw [eH, ← comp_whiskerRight_assoc, CartesianMonoidalCategory.whiskerRight_fst,
      comp_whiskerRight_assoc]
    exact congrArg (fst _ _ ▷ Δ[1] ≫ ·) ((Category.assoc _ _ _).symm.trans
      (by rw [base_push]))
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f ψ} sq ↦ ?_⟩
  let W' : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  -- the prism on the boundary
  obtain ⟨Φ, hΦ₀, hΦ₁, -⟩ := exists_homotopy_of_isInitialVertex hθ
    (⊥ : (W' : SSet.{u}).Subcomplex) (fst _ _ ≫ Subcomplex.isInitialBot.to _) f
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  -- the prism below
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩ := exists_homotopy_of_isInitialVertex hη W' (Φ ≫ r) ψ
    (by rw [← Category.assoc, hΦ₀, const_comp]) (by rw [← Category.assoc, hΦ₁, sq.w])
  -- lifting the prism
  let P : ((Δ[n] : SSet.{u}) ⊗ Δ[1]).Subcomplex := W'.unionProd Λ[1, 0]
  have hP := Subcomplex.unionProd.isPushout W' (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)
  have hmem : ∀ {m} (e : (Λ[1, 0] : SSet.{u}).obj m), e.1 =
      stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋1⦌ 0) := fun {m} e ↦ by
    refine stdSimplex.objEquiv.injective ?_
    ext i
    exact congrArg Fin.val ((mem_horn_one_iff 0 1 (by decide) e.1).1 e.2 i)
  let φ : (P : SSet.{u}) ⟶ coconeSpace_o g := hP.desc (const θ) Φ (by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e⟩ ↦ ?_
    refine Eq.trans ?_ ((congrArg (fun t ↦ Φ.app m (z, t)) (hmem e)).symm.trans rfl)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀ m) z).symm)
  have sq' : CommSq φ P.ι r Ψ := ⟨hP.hom_ext
    (by
      rw [IsPushout.inl_desc_assoc, const_comp, Subcomplex.unionProd.ι₁_ι_assoc]
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e⟩ ↦ ?_
      refine Eq.trans ?_ ((congrArg (fun t ↦ Ψ.app m (z, t)) (hmem e)).symm.trans rfl)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₀ m) z).symm)
    (by rw [IsPushout.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, hΨ])⟩
  let h : ((Δ[n] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) ⊗ Δ[1] :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ Canon.intervalMin)
  have h₁ : ι₁ ≫ h = 𝟙 _ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Prod.ext rfl ?_
    apply stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val (inf_top_eq (stdSimplex.asOrderHom x.2 i))
  have hh : P.unionProd Λ[1, 0] ≤ P.preimage h := by
    rintro m ⟨⟨w, s⟩, t⟩ hz
    rcases hz with ⟨-, ht⟩ | ⟨⟨-, hs⟩ | ⟨hw, -⟩, -⟩
    · refine Or.inl ⟨trivial, (mem_horn_one_iff 0 1 (by decide) _).2 fun i ↦ ?_⟩
      change stdSimplex.asOrderHom s i ⊓ stdSimplex.asOrderHom t i = 0
      rw [(mem_horn_one_iff 0 1 (by decide) _).1 ht i]
      exact inf_bot_eq _
    · refine Or.inl ⟨trivial, (mem_horn_one_iff 0 1 (by decide) _).2 fun i ↦ ?_⟩
      change stdSimplex.asOrderHom s i ⊓ stdSimplex.asOrderHom t i = 0
      rw [(mem_horn_one_iff 0 1 (by decide) _).1 hs i]
      exact bot_inf_eq _
    · exact Or.inr ⟨hw, trivial⟩
  have : HasLiftingProperty P.ι r :=
    coconeSpace_o.hasLiftingProperty_reindex_of_extension (base L) g P fun a ↦
      exists_coconeExtension_of_deformation_from h _ P h₁ hh g a
  refine ⟨⟨⟨ι₁ ≫ sq'.lift, ?_, ?_⟩⟩⟩
  · rw [← ι₁_comp_assoc]
    refine Eq.trans ?_ hΦ₁
    have e : W'.ι ▷ Δ[1] = Subcomplex.unionProd.ι₂ W' Λ[1, 0] ≫ P.ι :=
      (Subcomplex.unionProd.ι₂_ι _ _).symm
    rw [e, Category.assoc, sq'.fac_left, IsPushout.inr_desc]
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) sq'.fac_right).trans hΨ₁)

end SSet.cone
