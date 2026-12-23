import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn

/-!
# Horns of cocones

In a quasicategory cocones under a diagram lift horns over simplices of cone points, for inner
horns and for all horns over simplices of equivalences. So they form a quasicategory in which an
edge is an equivalence as soon as the edge of its cone points is one.

See more: Lurie, *Higher topos theory*, Corollary 2.1.2.2.

## Main results

* `SSet.coconeSpace_o.exists_lift_horn`
* `SSet.coconeSpace_o.isEquivalenceEdge_of_apex`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet.coconeSpace_o

variable {K X : SSet.{u}} {F : K ⟶ X} [Quasicategory X]

/-- A horn of cocones lifts over a simplex of cone points, if it is inner or the edges of that
simplex are equivalences. -/
theorem exists_lift_horn {n : ℕ} (i : Fin (n + 2))
    (φ : (Λ[n + 1, i] : SSet.{u}) ⟶ coconeSpace_o F) (a : (Δ[n + 1] : SSet.{u}) ⟶ X)
    (ha : φ ≫ apex F = (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ a)
    (hi : (0 < i ∧ i < Fin.last (n + 1)) ∨ ∀ e, IsEquivalenceEdge_o (Edge.mk' (a.app _ e))) :
    ∃ ψ : (Δ[n + 1] : SSet.{u}) ⟶ coconeSpace_o F,
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ ψ = φ ∧ ψ ≫ apex F = a := by
  let j := (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  obtain ⟨t, t₀, t₁, tk⟩ := frame.exists_desc (i := j) F a (cylinderOf φ) (ι₀_cylinderOf φ)
    (by rw [ι₁_cylinderOf, ha])
  let A : (K ⊗ (Δ[1] : SSet.{u})).Subcomplex := (⊥ : K.Subcomplex).unionProd ∂Δ[1]
  let D := A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let σ : (K ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[n + 1] : SSet.{u}) ⟶
      (K ⊗ (Δ[n + 1] : SSet.{u})) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let g : (D : SSet.{u}) ⟶ (frame K j : SSet.{u}) := Subcomplex.lift (D.ι ≫ σ) (by
    rintro m - ⟨⟨⟨⟨k, e⟩, x⟩, hz⟩, rfl⟩
    rcases hz with ⟨-, hx⟩ | ⟨he, -⟩
    · exact Or.inr ⟨⟨(k, ⟨x, hx⟩), rfl⟩, trivial⟩
    · rcases he with ⟨-, he⟩ | ⟨h, -⟩
      exacts [Or.inl ⟨trivial, he⟩, h.elim])
  obtain ⟨G, hG⟩ : ∃ G : (K ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ X,
      D.ι ≫ G = g ≫ t := by
    rcases hi with ⟨h₀, h₁⟩ | he
    · have hD : innerAnodyneExtensions.{u} D.ι :=
        innerAnodyneExtensions_unionProd_ι _ _ (innerAnodyneExtensions.horn_ι h₀ h₁)
      have sq : CommSq (g ≫ t) D.ι (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
      have := hD (terminal.from X) (by rw [← innerFibration_iff]; infer_instance)
      exact ⟨sq.lift, sq.fac_left⟩
    · obtain ⟨G, hG, -⟩ := exists_extension_horn hasEquivalenceHornFillers A i (g ≫ t)
        fun ⟨k, c⟩ e h ↦ by
          let z : (K ⊗ (Δ[n + 1] : SSet.{u})) _⦋1⦌ := (K.σ 0 k, e)
          have hc : c ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
            rw [boundary_obj_eq_univ 0 1]; trivial
          rcases eq_or_eq_of_mem_boundary_one hc with hc | hc
          · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
              (isEquivalenceEdge_σ (F.app _ k))
            refine (NatTrans.naturality_apply F (SimplexCategory.σ 0).op k).symm.trans
              ((ConcreteCategory.congr_hom (NatTrans.congr_app t₀ _) z).symm.trans ?_)
            exact congrArg (t.app _) (Subtype.ext (Prod.ext rfl
              (stdSimplex.ext _ _ fun l ↦ (hc _).symm)))
          · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (he e)
            refine (ConcreteCategory.congr_hom (NatTrans.congr_app t₁ _) z).symm.trans ?_
            exact congrArg (t.app _) (Subtype.ext (Prod.ext rfl
              (stdSimplex.ext _ _ fun l ↦ (hc _).symm)))
      exact ⟨G, hG⟩
  let z : (K ⊗ (Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ X :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫ G
  have hz : (frame K j).ι ≫ z = t := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨k, x⟩, e⟩, h⟩ ↦ ?_
    have h' : (((k, e), x) : ((K ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[n + 1] : SSet.{u})).obj m) ∈
        D.obj m := by
      rcases h with ⟨-, he⟩ | ⟨⟨⟨k', x'⟩, hd⟩, -⟩
      · exact Or.inr ⟨Or.inl ⟨trivial, he⟩, trivial⟩
      · exact Or.inl ⟨trivial,
          (congrArg (fun q : (K ⊗ (Δ[n + 1] : SSet.{u})).obj m ↦ q.2) hd :) ▸ x'.2⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hG m) ⟨_, h'⟩
  have z₀ : ι₀ ≫ z = fst _ _ ≫ F := by rw [← frame.start_ι K j, Category.assoc, hz, t₀]
  have z₁ : ι₁ ≫ z = snd _ _ ≫ a := by rw [← frame.finish_ι K j, Category.assoc, hz, t₁]
  refine ⟨ofCylinder a z z₀ z₁, hom_ext_cylinderOf ?_ ?_, ofCylinder_apex _ _ _ _⟩
  · rw [Category.assoc, ofCylinder_apex, ha]
  · rw [cylinderOf_comp, cylinderOf_ofCylinder, ← frame.side_ι, Category.assoc, hz, tk]

variable (F) in
/-- Cocones in a quasicategory form a quasicategory. -/
theorem quasicategory : Quasicategory (coconeSpace_o F) :=
  ⟨fun {_ i} φ h₀ h₁ ↦ by
    obtain ⟨a, ha⟩ := Quasicategory.hornFilling h₀ h₁ (φ ≫ apex F)
    obtain ⟨ψ, hψ, -⟩ := exists_lift_horn i φ a ha (Or.inl ⟨h₀, h₁⟩)
    exact ⟨ψ, hψ.symm⟩⟩

/-- An edge of a triangle is one of its sides or degenerate. -/
theorem edge_triangle_cases : ∀ g : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌,
    g = SimplexCategory.δ 0 ∨ g = SimplexCategory.δ 1 ∨ g = SimplexCategory.δ 2 ∨
      ∃ b, g = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ b := by
  intro g
  have e : ∀ h : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌, g.toOrderHom 0 = h.toOrderHom 0 →
      g.toOrderHom 1 = h.toOrderHom 1 → g = h := fun h h₀ h₁ ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by
      fin_cases k
      exacts [h₀, h₁]))
  have hg : g.toOrderHom 0 ≤ g.toOrderHom 1 := g.toOrderHom.monotone (by decide)
  revert e hg
  generalize g.toOrderHom 0 = a
  generalize g.toOrderHom 1 = b
  intro e hg
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hg (by decide)
    | exact Or.inl (e _ rfl rfl)
    | exact Or.inr (Or.inl (e _ rfl rfl))
    | exact Or.inr (Or.inr (Or.inl (e _ rfl rfl)))
    | exact Or.inr (Or.inr (Or.inr ⟨0, e _ rfl rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨1, e _ rfl rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨2, e _ rfl rfl⟩))

/-- An edge over an equivalence has a left inverse over an inverse of it. -/
theorem exists_compStruct {p q : (coconeSpace_o F) _⦋0⦌} (w : Edge p q)
    (hw : IsEquivalenceEdge_o (w.map (apex F))) :
    ∃ v : Edge q p, Nonempty (Edge.CompStruct w v (Edge.id p)) ∧
      IsEquivalenceEdge_o (v.map (apex F)) := by
  obtain ⟨I⟩ := hw
  let f : ∀ (j : Fin 3) (_ : j ≠ 0), (Δ[1] : SSet.{u}) ⟶ coconeSpace_o F :=
    fun j _ ↦ if j = 1 then yonedaEquiv.symm (Edge.id p).edge else yonedaEquiv.symm w.edge
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
    refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      (Eq.trans (congrArg yonedaEquiv.symm ?_) (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
    exact (Edge.id p).src_eq.trans w.src_eq.symm
  let a : (Δ[2] : SSet.{u}) ⟶ X := yonedaEquiv.symm I.homInvId.simplex
  have face : ∀ j, stdSimplex.δ j ≫ a = yonedaEquiv.symm (X.δ j I.homInvId.simplex) := fun j ↦
    stdSimplex.δ_comp_yonedaEquiv_symm _ _
  obtain ⟨ψ, hψ, hψa⟩ := exists_lift_horn (0 : Fin 3) hf.desc a (by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [hf.ι_desc_assoc, horn.ι_ι_assoc, face]
    obtain rfl | rfl : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
    · refine Eq.trans (yonedaEquiv_symm_comp _ _) (congrArg yonedaEquiv.symm ?_)
      exact (congrArg Edge.edge (Edge.map_id p (apex F))).trans I.homInvId.d₁.symm
    · exact Eq.trans (yonedaEquiv_symm_comp _ _)
        (congrArg yonedaEquiv.symm I.homInvId.d₂.symm))
    (Or.inr fun e ↦ by
      obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective e
      rw [yonedaEquiv_symm_app_objEquiv_symm]
      have hδ : ∀ j : Fin 3, IsEquivalenceEdge_o (Edge.mk' (X.δ j I.homInvId.simplex)) := fun j ↦ by
        fin_cases j
        exacts [isEquivalenceEdge_of_edge_eq I.homInvId.d₀.symm ⟨I.invStructInv⟩,
          isEquivalenceEdge_of_edge_eq I.homInvId.d₁.symm ⟨Edge.InvStruct.invStructId _⟩,
          isEquivalenceEdge_of_edge_eq I.homInvId.d₂.symm ⟨I⟩]
      have hσ : ∀ b : Fin 3, g = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ b →
          IsEquivalenceEdge_o (Edge.mk' (X.map g.op I.homInvId.simplex)) := fun b hb ↦ by
        refine isEquivalenceEdge_of_edge_eq ?_
          (isEquivalenceEdge_σ (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ b).op I.homInvId.simplex))
        rw [hb, op_comp]
        exact (X.map_comp_apply _ _ _).symm
      rcases edge_triangle_cases g with h | h | h | ⟨b, h⟩
      exacts [h ▸ hδ 0, h ▸ hδ 1, h ▸ hδ 2, hσ b h])
  have fψ : ∀ j (hj : j ≠ 0), (coconeSpace_o F).δ j (yonedaEquiv ψ) = yonedaEquiv (f j hj) :=
    fun j hj ↦ by rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 0 j hj, hψ, hf.ι_desc]
  have h₂ : (coconeSpace_o F).δ 2 (yonedaEquiv ψ) = w.edge :=
    (fψ 2 (by decide)).trans (Equiv.apply_symm_apply _ _)
  have h₁ : (coconeSpace_o F).δ 1 (yonedaEquiv ψ) = (Edge.id p).edge :=
    (fψ 1 (by decide)).trans (Equiv.apply_symm_apply _ _)
  let v : Edge q p := Edge.mk ((coconeSpace_o F).δ 0 (yonedaEquiv ψ))
    (((coconeSpace_o F).δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) _).symm.trans
      ((congrArg ((coconeSpace_o F).δ 0) h₂).trans w.tgt_eq))
    (((coconeSpace_o F).δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).symm.trans
      ((congrArg ((coconeSpace_o F).δ 0) h₁).trans (Edge.id p).tgt_eq))
  refine ⟨v, ⟨Edge.CompStruct.mk (yonedaEquiv ψ) h₂ rfl h₁⟩,
    isEquivalenceEdge_of_edge_eq (e := I.inv) ?_ ⟨I.invStructInv⟩⟩
  have ha : (apex F).app _ (yonedaEquiv ψ) = I.homInvId.simplex :=
    (yonedaEquiv_comp ψ (apex F)).symm.trans
      ((congrArg yonedaEquiv hψa).trans (Equiv.apply_symm_apply _ _))
  exact I.homInvId.d₀.symm.trans ((congrArg (X.δ 0) ha.symm).trans
    (NatTrans.naturality_apply (apex F) (SimplexCategory.δ 0).op _).symm)

/-- An edge of cocones is an equivalence if the edge of its cone points is one. -/
theorem isEquivalenceEdge_of_apex (e : (coconeSpace_o F) _⦋1⦌)
    (he : IsEquivalenceEdge_o (Edge.mk' ((apex F).app _ e))) :
    IsEquivalenceEdge_o (Edge.mk' e) := by
  have := quasicategory F
  obtain ⟨v, ⟨h⟩, hv⟩ := exists_compStruct (Edge.mk' e)
    (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl he)
  obtain ⟨v', ⟨h'⟩, -⟩ := exists_compStruct v hv
  have e₁ := HoCat.cls_comp h
  have e₂ := HoCat.cls_comp h'
  rw [HoCat.cls_id] at e₁ e₂
  have e₃ : HoCat.cls v' = HoCat.cls (Edge.mk' e) := by
    rw [← Category.id_comp (HoCat.cls v'), ← e₁, Category.assoc, e₂, Category.comp_id]
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk]
  exact ⟨HoCat.cls v, e₁, (congrArg (HoCat.cls v ≫ ·) e₃).symm.trans e₂⟩

end SSet.coconeSpace_o
