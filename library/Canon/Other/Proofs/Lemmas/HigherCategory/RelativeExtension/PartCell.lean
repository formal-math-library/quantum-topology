import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FullSubcomplexFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Cell

/-!
# Cells prescribed on a part

Over a nondegenerate simplex the values on a part of the slice along which cocones restrict by
trivial fibrations extend to a cell. A part which is a lift of a right anodyne part of the slice
over the first vertex is such a part, and cylinders in a nerve are determined on such a part.

## Main results

* `Canon.RelativeExtension.nonempty_cell_of_part`
* `Canon.RelativeExtension.rlp_reindex_of_comp_toFirst`
* `Canon.cylinder_nerve_ext`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

namespace RelativeExtension

open RelativeJoin

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}
  {P : X _⦋0⦌ → Prop} {n : ℕ}

/-- Over a nondegenerate simplex the cell fills from values on a part along which cocones
restrict by trivial fibrations, and keeps them. -/
theorem nonempty_cell_of_part [∀ c, SSet.Quasicategory (F.obj c)]
    (Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ) {ρ : X _⦋n⦌}
    (hD : ∀ j, X.map (collapseAt j).op ρ ≠ ρ) {A : SSet.{u}} (i : A ⟶ overSimplex P ρ) [Mono i]
    (hi : ∀ D : (overSimplex P ρ : SSet.{u}) ⟶ F.obj (lastObj p ρ),
      (MorphismProperty.monomorphisms SSet.{u}).rlp (SSet.coconeSpace_o.reindex i D))
    (h : A ⟶ joinShift n (F.obj (lastObj p ρ))) (z : (F.obj (lastObj p ρ)) _⦋n⦌)
    (hbd : ∀ {a b : SimplexCategory} (κ : A.obj (op a)) (y : b ⟶ joinObj n a) (hy : MissesRight y),
      (F.obj (lastObj p ρ)).map y.op (h.app (op a) κ) =
        (cellBoundary Φ ρ).val (i.app (op a) κ) y hy)
    (hright : ∀ {a : SimplexCategory} (κ : A.obj (op a)),
      (F.obj (lastObj p ρ)).map (rightIncl n a).op (h.app (op a) κ) = z)
    (hz : ∀ {b : SimplexCategory} (s : b ⟶ ⦋n⦌) (hs : ∃ i, ∀ l, s.toOrderHom l ≠ i),
      (F.obj (lastObj p ρ)).map s.op z = topValue Φ ρ s hs) :
    ∃ C : Cell Φ ρ, C.apex = z ∧ i ≫ C.fill = h := by
  let Y := F.obj (lastObj p ρ)
  let bd := cellBoundary Φ ρ
  let A' := SSet.Subcomplex.range i
  have : IsIso (Subfunctor.toRange i) := by infer_instance
  let e : A ⟶ (A' : SSet.{u}) := Subfunctor.toRange i
  have : IsIso e := ‹_›
  have he : inv e ≫ i = A'.ι := by
    rw [IsIso.inv_comp_eq]; exact (Subfunctor.toRange_ι i).symm
  have hf : ∀ {a b : SimplexCategory} (κ : (A' : SSet.{u}).obj (op a)) (y : b ⟶ joinObj n a)
      (hy : MissesRight y), bd.val κ.1 y hy = Y.map y.op ((inv e ≫ h).app (op a) κ) :=
    fun {a b} κ y hy ↦ by
    have e₁ : i.app (op a) ((inv e).app (op a) κ) = κ.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app he (op a)) κ
    exact (congrArg (fun w ↦ bd.val w y hy) e₁).symm.trans (hbd _ y hy).symm
  obtain ⟨k, hk, hk'⟩ := exists_cellPrescribed Φ ρ A' (inv e ≫ h) hf
  let apex : Δ[n] ⟶ Y := SSet.yonedaEquiv.symm z
  have happ : ∀ {b : SimplexCategory} (s : (Δ[n] : SSet.{u}).obj (op b)),
      apex.app (op b) s = Y.map (SSet.stdSimplex.objEquiv s).op z := fun s ↦ by
    obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    rw [Equiv.apply_symm_apply]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm _ _
  have k₀ : SSet.ι₀ ≫ k = (A'.unionProd ∂Δ[n]).ι ≫ fst _ _ ≫ bd.diagram := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    let x₀ := (SSet.ι₀ : (A'.unionProd ∂Δ[n] : SSet.{u}) ⟶ _).app a x
    have hc : collapse (SSet.stdSimplex.objEquiv x.1.2) (SSet.stdSimplex.objEquiv x₀.2) =
        leftIncl n a.unop := collapse_zero (a := a.unop) _
    by_cases hx : x.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj a
    · exact (hk (a := a.unop) x₀ hx).trans (bd.val_congr _ hc _ (missesRight_leftIncl _))
    · have hA := ((SSet.Subcomplex.mem_unionProd_iff _ _ x.1).1 x.2).resolve_left hx
      refine (hk' (a := a.unop) x₀ hA).trans ?_
      refine (congrArg (fun θ ↦ Y.map θ _) (congrArg Quiver.Hom.op hc)).trans ?_
      exact (hf (a := a.unop) ⟨x.1.1, hA⟩ _ (missesRight_leftIncl _)).symm
  have k₁ : SSet.ι₁ ≫ k = (A'.unionProd ∂Δ[n]).ι ≫ snd _ _ ≫ apex := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    let x₁ := (SSet.ι₁ : (A'.unionProd ∂Δ[n] : SSet.{u}) ⟶ _).app a x
    let s := SSet.stdSimplex.objEquiv x.1.2
    have hc : collapse (SSet.stdSimplex.objEquiv x₁.1.1.2) (SSet.stdSimplex.objEquiv x₁.2) =
        s ≫ rightIncl n a.unop := collapse_one (a := a.unop) _
    refine Eq.trans ?_ (happ (b := a.unop) x.1.2).symm
    by_cases hx : x.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj a
    · have hs := exists_notMem_of_mem_boundary hx
      have hm : MissesRight (s ≫ rightIncl n a.unop) := hc ▸ missesRight_collapse _ hs
      refine ((hk (a := a.unop) x₁ hx).trans (bd.val_congr _ hc _ hm)).trans ?_
      exact (cellBoundary_rightIncl Φ ρ x.1.1 s hs hm).trans (hz s hs).symm
    · have hA := ((SSet.Subcomplex.mem_unionProd_iff _ _ x.1).1 x.2).resolve_left hx
      refine (hk' (a := a.unop) x₁ hA).trans ((congrArg (fun θ ↦ Y.map θ _)
        (congrArg Quiver.Hom.op hc)).trans ?_)
      refine (map_op_map_op s (rightIncl n a.unop) _).symm.trans ?_
      exact congrArg (Y.map s.op) (hright _)
  have := hi bd.diagram _
    (MorphismProperty.monomorphisms.infer_property (∂Δ[n] : SSet.Subcomplex.{u} _).ι)
  obtain ⟨G, hG₀, hG₁, hGk⟩ :=
    SSet.coconeSpace_o.exists_coconeExtension_of_hasLiftingProperty i bd.diagram ∂Δ[n] apex k k₀ k₁
  let d : Datum (overSimplex P ρ : SSet.{u}) Y n A' :=
    { boundary := bd
      onPart := inv e ≫ h
      onPart_boundary := hf
      apex := apex
      cylinder := G
      ι₀_cylinder := hG₀
      ι₁_cylinder := hG₁
      cylinder_boundary := fun {a} κ s t hm hs ↦ by
        have hs' : SSet.stdSimplex.objEquiv.symm s ∈
            (∂Δ[n] : SSet.Subcomplex.{u} _).obj (op a) := fun hsurj ↦
          hs.elim fun i hi ↦ (hsurj i).elim fun l e ↦ hi l e
        let x : ((A'.unionProd ∂Δ[n] : SSet.{u}) ⊗ Δ[1]).obj (op a) :=
          (⟨(κ, SSet.stdSimplex.objEquiv.symm s),
            (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hs')⟩,
              SSet.stdSimplex.objEquiv.symm t)
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hGk (op a)) x).trans
          ((hk x hs').trans (bd.val_congr _ ?_ _ _))
        exact congrArg₂ collapse (Equiv.apply_symm_apply _ s) (Equiv.apply_symm_apply _ t)
      cylinder_part := fun {a} κ s t ↦ by
        let x : ((A'.unionProd ∂Δ[n] : SSet.{u}) ⊗ Δ[1]).obj (op a) :=
          (⟨(κ.1, SSet.stdSimplex.objEquiv.symm s),
            (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr κ.2)⟩,
              SSet.stdSimplex.objEquiv.symm t)
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hGk (op a)) x).trans
          ((hk' x κ.2).trans ?_)
        exact congrArg (fun θ ↦ Y.map θ ((inv e ≫ h).app (op a) κ)) (congrArg Quiver.Hom.op
          (congrArg₂ collapse (Equiv.apply_symm_apply _ s) (Equiv.apply_symm_apply _ t))) }
  obtain ⟨g₁, g₂, f, -, -, -, -, hfA, hfbd, hfright⟩ := d.exists_join
  have hpt : d.point (𝟙 ⦋n⦌) = z :=
    (SSet.yonedaEquiv_symm_app_objEquiv_symm z (𝟙 _)).trans (Y.map_id_apply _ z)
  refine ⟨
    { fill := f
      apex := z
      fill_right := fun κ ↦ (hfright κ).trans hpt
      fill_boundary := hfbd
      fill_fixed := fun {a} κ {j} hj ↦ absurd (map_collapseAt_of_fixed ρ κ j hj) (hD j)
      apex_boundary := hz
      apex_fixed := fun {j} hj ↦ absurd hj (hD j) }, rfl, ?_⟩
  calc i ≫ f = (e ≫ A'.ι) ≫ f := by rw [show e ≫ A'.ι = i from Subfunctor.toRange_ι i]
    _ = h := by rw [Category.assoc, show A'.ι ≫ f = inv e ≫ h from hfA, IsIso.hom_inv_id_assoc]

/-- A lift of a part of the slice over the first vertex restricts cocones as well as the part. -/
theorem rlp_reindex_of_comp_toFirst [SSet.Quasicategory X] {ρ : X _⦋n⦌} {A Y : SSet.{u}}
    [SSet.Quasicategory Y] (i : A ⟶ overSimplex P ρ) [Mono i] [Mono (i ≫ toFirst P ρ)]
    (hi : SSet.rightAnodyne (i ≫ toFirst P ρ)) (D : (overSimplex P ρ : SSet.{u}) ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (SSet.coconeSpace_o.reindex i D) := by
  have := rlp_toFirst P ρ _ (MorphismProperty.monomorphisms.infer_property (i ≫ toFirst P ρ))
  have sq : CommSq i (i ≫ toFirst P ρ) (toFirst P ρ) (𝟙 _) := ⟨(Category.comp_id _).symm⟩
  refine SSet.coconeSpace_o.rlp_reindex i ?_ D
  rw [← sq.fac_left]
  exact MorphismProperty.comp_mem _ _ _ hi
    (SSet.rightAnodyne_of_section (rlp_toFirst P ρ) sq.fac_right)

end RelativeExtension

/-- Maps into a nerve which agree on the edges are equal. -/
theorem hom_ext_nerve_of_edges {C : Type} [SmallCategory C] {X : SSet.{u}}
    {f g : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve C)}
    (h : ∀ e : X _⦋1⦌, f.app (op ⦋1⦌) e = g.app (op ⦋1⦌) e) : f = g := by
  refine SSet.hom_ext fun l ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun (s : X.obj l) ↦ ?_
  refine ULift.ext _ _ ?_
  have key : ∀ (a b : Fin (l.unop.len + 1)) (hab : a ≤ b),
      (SSet.uliftFunctor.{u, 0}.obj (nerve C)).map (SimplexCategory.mkOfLe a b hab).op (f.app l s) =
        (SSet.uliftFunctor.{u, 0}.obj (nerve C)).map (SimplexCategory.mkOfLe a b hab).op
          (g.app l s) := fun a b hab ↦ by
    rw [← NatTrans.naturality_apply, h, NatTrans.naturality_apply]
  refine Functor.hext (fun a ↦ ?_) fun a b v ↦ ?_
  · exact congrArg (fun e : (SSet.uliftFunctor.{u, 0}.obj (nerve C)) _⦋1⦌ ↦ e.down.obj 0)
      (key a a le_rfl)
  · exact congr_arg_heq
      (fun e : (SSet.uliftFunctor.{u, 0}.obj (nerve C)) _⦋1⦌ ↦ e.down.map' 0 1)
      (key a b (leOfHom v))

/-- In a nerve a triangle is known by its first and its last side. -/
theorem nerve_triangle_ext {C : Type} [SmallCategory C]
    {y y' : (SSet.uliftFunctor.{u, 0}.obj (nerve C)) _⦋2⦌}
    (h₀ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).δ 0 y =
      (SSet.uliftFunctor.{u, 0}.obj (nerve C)).δ 0 y')
    (h₂ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).δ 2 y =
      (SSet.uliftFunctor.{u, 0}.obj (nerve C)).δ 2 y') : y = y' := by
  refine ULift.ext _ _ ((Nerve.strictSegal C).spineInjective (SSet.Path.ext' fun i ↦ ?_))
  fin_cases i
  · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl]
    show (nerve C).map (SimplexCategory.mkOfSucc 0).op y.down =
      (nerve C).map (SimplexCategory.mkOfSucc 0).op y'.down
    rw [show SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 by
      ext j; fin_cases j <;> rfl]
    exact congrArg ULift.down h₂
  · show (nerve C).map (SimplexCategory.mkOfSucc 1).op y.down =
      (nerve C).map (SimplexCategory.mkOfSucc 1).op y'.down
    rw [show SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 by
      ext j; fin_cases j <;> rfl]
    exact congrArg ULift.down h₀

/-- A triangle in a nerve whose last side is degenerate has its other two sides equal. -/
theorem nerve_δ_one_eq_δ_two {C : Type} [SmallCategory C]
    {y : (SSet.uliftFunctor.{u, 0}.obj (nerve C)) _⦋2⦌}
    {w : (SSet.uliftFunctor.{u, 0}.obj (nerve C)) _⦋0⦌}
    (h : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).δ 0 y =
      (SSet.uliftFunctor.{u, 0}.obj (nerve C)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w) :
    (SSet.uliftFunctor.{u, 0}.obj (nerve C)).δ 1 y =
      (SSet.uliftFunctor.{u, 0}.obj (nerve C)).δ 2 y := by
  let N := SSet.uliftFunctor.{u, 0}.obj (nerve C)
  have key : y = N.σ 1 (N.δ 2 y) := by
    refine nerve_triangle_ext ?_ ?_
    · show _ = N.map (SimplexCategory.δ 0).op (N.map (SimplexCategory.σ 1).op
        (N.map (SimplexCategory.δ 2).op y))
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      rw [show (SimplexCategory.δ (n := 1) 2).op ≫ (SimplexCategory.σ (n := 1) 1).op ≫
          (SimplexCategory.δ (n := 1) 0).op = (SimplexCategory.δ (n := 1) 0).op ≫
            (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op from Quiver.Hom.unop_inj
          (by ext j; fin_cases j <;> rfl)]
      rw [Functor.map_comp_apply]
      show _ = N.map _ (N.δ 0 y)
      rw [h, ← Functor.map_comp_apply]
      exact congrArg (fun φ ↦ N.map (Quiver.Hom.op φ) w) (Subsingleton.elim _ _)
    · show _ = N.map (SimplexCategory.δ 2).op (N.map (SimplexCategory.σ 1).op
        (N.map (SimplexCategory.δ 2).op y))
      rw [← Functor.map_comp_apply (f := (SimplexCategory.σ 1).op), ← op_comp,
        show SimplexCategory.δ (n := 1) 2 ≫ SimplexCategory.σ 1 = 𝟙 _ by
          ext j; fin_cases j <;> rfl, op_id, Functor.map_id_apply]
      rfl
  conv_lhs => rw [key]
  show N.map (SimplexCategory.δ 1).op (N.map (SimplexCategory.σ 1).op (N.δ 2 y)) = _
  rw [← Functor.map_comp_apply, ← op_comp,
    show SimplexCategory.δ (n := 1) 1 ≫ SimplexCategory.σ 1 = 𝟙 _ by
      ext j; fin_cases j <;> rfl, op_id, Functor.map_id_apply]

/-- Cylinders in a nerve onto a point with the same start which agree on a right anodyne part are
equal. -/
theorem cylinder_nerve_ext {C : Type} [SmallCategory C] {A K : SSet.{u}} (i : A ⟶ K)
    (hi : SSet.rightAnodyne i) (G G' : K ⊗ Δ[1] ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve C))
    (z : (SSet.uliftFunctor.{u, 0}.obj (nerve C)) _⦋0⦌)
    (h₀ : SSet.ι₀ ≫ G = SSet.ι₀ ≫ G') (h₁ : SSet.ι₁ ≫ G = SSet.const z)
    (h₁' : SSet.ι₁ ≫ G' = SSet.const z) (h : i ▷ Δ[1] ≫ G = i ▷ Δ[1] ≫ G') : G = G' := by
  let N := SSet.uliftFunctor.{u, 0}.obj (nerve C)
  let v (H : K ⊗ Δ[1] ⟶ N) (k : K _⦋1⦌) (t : ⦋1⦌ ⟶ ⦋1⦌) : N _⦋1⦌ :=
    H.app (op ⦋1⦌) (k, SSet.stdSimplex.objEquiv.symm t)
  let dg (a : K _⦋0⦌) : K _⦋1⦌ := K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a
  let P (a : K _⦋0⦌) : Prop := v G (dg a) (𝟙 _) = v G' (dg a) (𝟙 _)
  have face : ∀ (H : K ⊗ Δ[1] ⟶ N) (k : K _⦋1⦌) (σ τ : ⦋2⦌ ⟶ ⦋1⦌) (j : Fin 3),
      N.δ j (H.app (op ⦋2⦌) (K.map σ.op k, SSet.stdSimplex.objEquiv.symm τ)) =
        v H (K.map (SimplexCategory.δ j ≫ σ).op k) (SimplexCategory.δ j ≫ τ) := fun H k σ τ j ↦ by
    refine ((NatTrans.naturality_apply H (SimplexCategory.δ j).op
      ((K.map σ.op k, SSet.stdSimplex.objEquiv.symm τ) : (K ⊗ Δ[1]).obj (op ⦋2⦌))).symm).trans ?_
    have e : K.map (SimplexCategory.δ j).op (K.map σ.op k) =
        K.map (SimplexCategory.δ j ≫ σ).op k := by rw [op_comp, Functor.map_comp_apply]
    exact congrArg (H.app (op ⦋1⦌)) (Prod.ext e rfl)
  have hv₀ : ∀ k, v G k (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) =
      v G' k (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := fun k ↦ by
    have e : (SSet.ι₀ : K ⟶ K ⊗ Δ[1]).app (op ⦋1⦌) k =
        (k, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) :=
      Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j <;> rfl))
    exact (congrArg (G.app _) e).symm.trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app h₀ (op ⦋1⦌)) k).trans (congrArg (G'.app _) e))
  have hv₁ : ∀ H : K ⊗ Δ[1] ⟶ N, SSet.ι₁ ≫ H = SSet.const z → ∀ k,
      v H k (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) = N.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z :=
    fun H hH k ↦ by
    have e : (SSet.ι₁ : K ⟶ K ⊗ Δ[1]).app (op ⦋1⦌) k =
        (k, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) :=
      Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j <;> rfl))
    exact (congrArg (H.app _) e).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH (op ⦋1⦌)) k)
  -- the cylinders agree over an edge if they do over its end, and then over its start
  have hend : ∀ k : K _⦋1⦌, P (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op k) →
      v G k (𝟙 _) = v G' k (𝟙 _) := fun k hk ↦ by
    let y (H : K ⊗ Δ[1] ⟶ N) : N _⦋2⦌ := H.app (op ⦋2⦌)
      (K.map (SimplexCategory.σ 1).op k, SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
    have hy : y G = y G' := by
      refine nerve_triangle_ext ?_ ?_
      · rw [face, face, show SimplexCategory.δ (n := 1) 0 ≫ SimplexCategory.σ 1 =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by
            ext j; fin_cases j <;> rfl, show SimplexCategory.δ (n := 1) 0 ≫ SimplexCategory.σ 0 =
          𝟙 _ by ext j; fin_cases j <;> rfl, op_comp, Functor.map_comp_apply]
        exact hk
      · rw [face, face, show SimplexCategory.δ (n := 1) 2 ≫ SimplexCategory.σ 0 =
          SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 by ext j; fin_cases j <;> rfl]
        exact hv₀ _
    have e := congrArg (N.δ 1) hy
    rwa [face, face, show SimplexCategory.δ (n := 1) 1 ≫ SimplexCategory.σ 1 = 𝟙 _ by
      ext j; fin_cases j <;> rfl, show SimplexCategory.δ (n := 1) 1 ≫ SimplexCategory.σ 0 = 𝟙 _ by
      ext j; fin_cases j <;> rfl, op_id, Functor.map_id_apply] at e
  have hstart : ∀ k : K _⦋1⦌, v G k (𝟙 _) = v G' k (𝟙 _) →
      P (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op k) := fun k hk ↦ by
    have key : ∀ H : K ⊗ Δ[1] ⟶ N, SSet.ι₁ ≫ H = SSet.const z →
        v H (dg (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op k)) (𝟙 _) = v H k (𝟙 _) := by
      intro H hH
      have e := nerve_δ_one_eq_δ_two (w := z)
        (y := H.app (op ⦋2⦌) (K.map (SimplexCategory.σ 0).op k,
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1)))
        (by
          rw [face, show SimplexCategory.δ (n := 1) 0 ≫ SimplexCategory.σ 1 =
            SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 by ext j; fin_cases j <;> rfl]
          exact hv₁ H hH _)
      rw [face, face, show SimplexCategory.δ (n := 1) 2 ≫ SimplexCategory.σ 0 =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by
          ext j; fin_cases j <;> rfl, show SimplexCategory.δ (n := 1) 2 ≫ SimplexCategory.σ 1 =
        𝟙 _ by ext j; fin_cases j <;> rfl, show SimplexCategory.δ (n := 1) 1 ≫
        SimplexCategory.σ 0 = 𝟙 _ by ext j; fin_cases j <;> rfl,
        show SimplexCategory.δ (n := 1) 1 ≫ SimplexCategory.σ 1 = 𝟙 _ by
          ext j; fin_cases j <;> rfl, op_id, Functor.map_id_apply, op_comp,
        Functor.map_comp_apply] at e
      exact e.symm
    exact (key G h₁).trans (hk.trans (key G' h₁').symm)
  let E : K.Subcomplex := K.fullSubcomplex_o P
  have hE : SSet.IsRightFibration_o E.ι := SSet.isRightFibration_ι E fun n x hx j ↦ by
    have hl : P (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x) :=
      SSet.prop_of_mem_fullSubcomplex hx
    let k := K.map (SimplexCategory.mkOfLe j (Fin.last n) (Fin.le_last j)).op x
    have h1 : K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op k =
        K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x := by
      rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
      rfl
    have h2 : K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op k =
        K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x := by
      rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
      rfl
    exact h2 ▸ hstart k (hend k (h1 ▸ hl))
  have hA : ∀ m (x : A.obj m), i.app m x ∈ E.obj m := fun m x j ↦ by
    let a := A.map (SimplexCategory.const ⦋0⦌ m.unop j).op x
    rw [← NatTrans.naturality_apply]
    show P (i.app (op ⦋0⦌) a)
    have e : i.app (op ⦋1⦌) (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) = dg (i.app _ a) :=
      NatTrans.naturality_apply i _ _
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
      ((A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, SSet.stdSimplex.objEquiv.symm (𝟙 _)) :
        (A ⊗ Δ[1]).obj (op ⦋1⦌))
    show v G _ _ = v G' _ _
    rw [← e]
    exact e'
  have := hi E.ι hE
  have sq : CommSq (SSet.Subcomplex.lift i (by rintro m - ⟨x, rfl⟩; exact hA m x) : A ⟶ _) i E.ι
      (𝟙 K) := ⟨(Category.comp_id i).symm⟩
  have hP : ∀ a, P a := fun a ↦ by
    have e : (sq.lift.app (op ⦋0⦌) a).1 = a :=
      congrArg (fun f : K ⟶ K ↦ f.app (op ⦋0⦌) a) sq.fac_right
    exact e ▸ SSet.prop_of_mem_fullSubcomplex (sq.lift.app (op ⦋0⦌) a).2
  refine hom_ext_nerve_of_edges fun ⟨k, t⟩ ↦ ?_
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  have ht : t = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ∨ t = 𝟙 _ ∨
      t = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
    have h01 := t.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
    rcases Fin.exists_fin_two.1 ⟨t.toOrderHom 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.1 ⟨t.toOrderHom 1, rfl⟩ with h1 | h1
    · exact Or.inl (by ext j; fin_cases j <;> simp_all)
    · exact Or.inr (Or.inl (by ext j; fin_cases j <;> simp_all))
    · simp_all
    · exact Or.inr (Or.inr (by ext j; fin_cases j <;> simp_all))
  obtain rfl | rfl | rfl := ht
  · exact hv₀ k
  · exact hend k (hP _)
  · exact (hv₁ G h₁ k).trans (hv₁ G' h₁' k).symm

end Canon
