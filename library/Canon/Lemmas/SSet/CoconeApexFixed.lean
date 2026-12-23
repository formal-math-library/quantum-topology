import Canon.Lemmas.SSet.CoconeApexNatTrans
import Mathlib.CategoryTheory.SingleObj

/-!
# Natural endomorphisms of the identity that fix the cocones at the apex of a colimit cocone

Let `F : J ⥤ C` be a functor and `c` a colimit cocone of its nerve, in the sense of
`SSet.IsColimitCocone`, with apex `a`.  If a natural endomorphism `α` of the identity functor of
`C` fixes every natural transformation from `F` to the constant functor at `a`, then `α` is the
identity at `a`: moving `c` along `α` at its apex only gives an edge from `c` to `c` in the cocone
space, over the edge of `α` at the apex, and `c` is initial for mapping spaces.

For the nerve of a commutative monoid, seen as a category with one object, multiplication by any
element fixes every cocone under the identity diagram; so the identity diagram has a colimit
cocone only if the monoid is trivial.  For the monoid `{1, z}` with `z * z = z` this says that the
idempotent `z` does not split.

## Main results

* `SSet.coconeCylinder`: the legs of a cocone, as a map `K ⊗ Δ[1] ⟶ X`.
* `SSet.lift_nerveHomotopy_snd_comp_nerveHomotopy`: the homotopy of a natural transformation
  fixed by `α` is fixed by the homotopy of `α`.
* `SSet.app_coconeApex_eq_id_of_forall_natTrans`: `α` is the identity at the apex.
* `SSet.not_isColimitCocone_nerveMap_id_singleObj`: the identity diagram of the nerve of a
  non-trivial commutative monoid has no colimit cocone.
-/

universe v u

namespace SSet

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite InitialVertex

section Min

variable {Y : SSet.{u}} (g : Y ⟶ Δ[1])

/-- `min 0 x = 0` on `Δ[1]`, for maps. -/
theorem lift_const_zero_comp_minMap : lift (const (V 0)) g ≫ minMap = const (V 0) :=
  hom_ext_stdSimplex fun y => by
    change minMap.app _ ((const (V 0) : Y ⟶ Δ[1]).app _ y, g.app _ y) =
      (const (V 0) : Y ⟶ Δ[1]).app _ y
    rw [const_app_zero, minMap_zero]

/-- `min 1 x = x` on `Δ[1]`, for maps. -/
theorem lift_const_one_comp_minMap : lift (const (V 1)) g ≫ minMap = g :=
  hom_ext_stdSimplex fun y => by
    change minMap.app _ ((const (V 1) : Y ⟶ Δ[1]).app _ y, g.app _ y) = g.app _ y
    rw [const_app_zero, minMap_one]

/-- `min x 0 = 0` on `Δ[1]`, for maps. -/
theorem lift_comp_minMap_const_zero : lift g (const (V 0)) ≫ minMap = const (V 0) :=
  hom_ext_stdSimplex fun y => by
    change minMap.app _ (g.app _ y, (const (V 0) : Y ⟶ Δ[1]).app _ y) =
      (const (V 0) : Y ⟶ Δ[1]).app _ y
    rw [const_app_zero]
    ext i
    fin_cases i
    exact min_eq_right (Fin.zero_le _)

/-- `min x 1 = x` on `Δ[1]`, for maps. -/
theorem lift_comp_minMap_const_one : lift g (const (V 1)) ≫ minMap = g :=
  hom_ext_stdSimplex fun y => by
    change minMap.app _ (g.app _ y, (const (V 1) : Y ⟶ Δ[1]).app _ y) = g.app _ y
    rw [const_app_zero]
    ext i
    fin_cases i
    exact min_eq_left (Fin.le_last _)

end Min


section Diagonal

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- Pairing a map with the constant map at the vertex `0` of `Δ[1]` is the inclusion at `0`. -/
theorem lift_const_zero_eq_comp_ι₀ {Y X : SSet.{u}} (f : Y ⟶ X) :
    lift f (const (V 0)) = f ≫ ι₀ :=
  CartesianMonoidalCategory.hom_ext _ _
    (by rw [lift_fst, Category.assoc, ι₀_fst, Category.comp_id])
    (by rw [lift_snd, Category.assoc, ι₀_snd, comp_const])

/-- Pairing a map with the constant map at the vertex `1` of `Δ[1]` is the inclusion at `1`. -/
theorem lift_const_one_eq_comp_ι₁ {Y X : SSet.{u}} (f : Y ⟶ X) :
    lift f (const (V 1)) = f ≫ ι₁ :=
  CartesianMonoidalCategory.hom_ext _ _
    (by rw [lift_fst, Category.assoc, ι₁_fst, Category.comp_id])
    (by rw [lift_snd, Category.assoc, ι₁_snd, comp_const])

/-- The homotopy of a natural endomorphism `α` of the identity functor sends the pair of an edge
`f : a ⟶ b` of the nerve and the edge of `Δ[1]` to the edge `α.app a ≫ f`. -/
theorem nerveHomotopy_app_mk₁ (α : 𝟭 D ⟶ 𝟭 D) {a b : D} (f : a ⟶ b) :
    (InfinityCat.nerveHomotopy α).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) =
        ComposableArrows.mk₁ (α.app a ≫ f) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (InfinityCat.transformationFunctor α).map (X := ((0 : Fin 2), a))
    (Y := ((1 : Fin 2), b)) (homOfLE (show (0 : Fin 2) ≤ 1 by decide), f) =
      𝟙 _ ≫ (α.app a ≫ f) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  simp only [InfinityCat.transformationFunctor, Functor.uncurry_obj_map, ComposableArrows.mk₁_map,
    ComposableArrows.Mk₁.map]
  rfl

/-- If a natural endomorphism `α` of the identity functor fixes the components of a natural
transformation `τ`, then moving the homotopy of `τ` along the homotopy of `α`, diagonally,
gives the homotopy of `τ` back. -/
theorem lift_nerveHomotopy_snd_comp_nerveHomotopy {F F' : J ⥤ D} (τ : F ⟶ F')
    (α : 𝟭 D ⟶ 𝟭 D) (h : ∀ j, α.app (F.obj j) ≫ τ.app j = τ.app j) :
    lift (InfinityCat.nerveHomotopy τ) (snd _ _) ≫ InfinityCat.nerveHomotopy α =
      InfinityCat.nerveHomotopy τ := by
  refine InfinityCat.cylinder_hom_ext ?_ ?_ fun x => ?_
  · rw [← Category.assoc, comp_lift, ι₀_snd, lift_const_zero_eq_comp_ι₀, Category.assoc,
      Category.assoc, InfinityCat.ι₀_nerveHomotopy]
    exact congrArg (ι₀ ≫ ·) (Category.comp_id (InfinityCat.nerveHomotopy τ))
  · rw [← Category.assoc, comp_lift, ι₁_snd, lift_const_one_eq_comp_ι₁, Category.assoc,
      Category.assoc, InfinityCat.ι₁_nerveHomotopy]
    exact congrArg (ι₁ ≫ ·) (Category.comp_id (InfinityCat.nerveHomotopy τ))
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
    have e : (InfinityCat.nerveHomotopy τ).app _ (((nerve J).σ 0 (nerveEquiv.symm j),
        yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) : (nerve J ⊗ Δ[1]) _⦋1⦌) =
          ComposableArrows.mk₁ (τ.app j) :=
      (InfinityCat.component_eq_app_σ _ _).symm.trans (InfinityCat.component_nerveHomotopy τ j)
    change (InfinityCat.nerveHomotopy α).app _
      ((InfinityCat.nerveHomotopy τ).app _ (((nerve J).σ 0 (nerveEquiv.symm j),
        yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) : (nerve J ⊗ Δ[1]) _⦋1⦌),
          yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) = _
    rw [e, nerveHomotopy_app_mk₁, h]

end Diagonal


section Cylinder

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- The legs of a cocone under `p : K ⟶ X`, as a map `K ⊗ Δ[1] ⟶ X` from `p` to the constant
map at the apex. -/
noncomputable def coconeCylinder (c : (coconeSpace p) _⦋0⦌) : K ⊗ Δ[1] ⟶ X :=
  lift (snd K Δ[1]) (lift (fst K Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0))) ≫
    uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _))

/-- The cylinder of a cocone starts at the diagram `p`. -/
theorem ι₀_coconeCylinder (c : (coconeSpace p) _⦋0⦌) : ι₀ ≫ coconeCylinder c = p := by
  have e : ι₀ ≫ lift (snd K Δ[1]) (lift (fst K Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0) : K ⊗ Δ[1] ⟶ Δ[0])) =
      lift (const (stdSimplex.obj₀Equiv.symm 0))
        (lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0))) ≫
          (const (V 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0]) := by
    ext n x <;> rfl
  rw [coconeCylinder, ← Category.assoc, e, Category.assoc,
    (uncurry_uncurry_fst_ends p (yonedaEquiv.symm c)).1, lift_snd_assoc, lift_fst_assoc,
    Category.id_comp]

/-- The cylinder of a cocone ends at the constant map at its apex. -/
theorem ι₁_coconeCylinder (c : (coconeSpace p) _⦋0⦌) :
    ι₁ ≫ coconeCylinder c = const (coconeApex c) := by
  have e : ι₁ ≫ lift (snd K Δ[1]) (lift (fst K Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0) : K ⊗ Δ[1] ⟶ Δ[0])) =
      lift (const (stdSimplex.obj₀Equiv.symm 0))
        (lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0))) ≫
          (const (V 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0]) := by
    ext n x <;> rfl
  have hsnd : yonedaEquiv.symm c ≫ pullback.snd _ _ =
      (const (coconeApex c) : (Δ[0] : SSet.{u}) ⟶ X) := by
    rw [yonedaEquiv_symm_zero, const_comp]
    rfl
  rw [coconeCylinder, ← Category.assoc, e, Category.assoc,
    (uncurry_uncurry_fst_ends p (yonedaEquiv.symm c)).2, lift_snd_assoc, lift_snd_assoc, hsnd,
    comp_const]

/-- The cylinder of a cocone, with the two factors exchanged, is the uncurried form of the
cocone. -/
theorem swap_comp_coconeCylinder (c : (coconeSpace p) _⦋0⦌) :
    lift (snd Δ[1] (K ⊗ Δ[0]) ≫ fst K Δ[0]) (fst Δ[1] (K ⊗ Δ[0])) ≫ coconeCylinder c =
      uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _)) := by
  have e : lift (snd Δ[1] (K ⊗ Δ[0]) ≫ fst K Δ[0]) (fst Δ[1] (K ⊗ Δ[0])) ≫
      lift (snd K Δ[1]) (lift (fst K Δ[1])
        (const (stdSimplex.obj₀Equiv.symm 0) : K ⊗ Δ[1] ⟶ Δ[0])) = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
    · simp
    · simp
  rw [coconeCylinder, ← Category.assoc, e, Category.id_comp]

end Cylinder


section Apex

variable {J C : Type u} [Category.{v} J] [Category.{v} C]

/-- **A natural endomorphism of the identity that fixes every cocone with the apex of a colimit
cocone is the identity at that apex.**  Here the diagram is the nerve of a functor `F : J ⥤ C`,
and a cocone with apex `a` is a natural transformation from `F` to the constant functor at `a`. -/
theorem app_coconeApex_eq_id_of_forall_natTrans (F : J ⥤ C) (α : 𝟭 C ⟶ 𝟭 C)
    (c : (coconeSpace (nerveMap F)) _⦋0⦌) (hc : IsColimitCocone c)
    (hα : ∀ (τ : F ⟶ (Functor.const J).obj (nerveEquiv (coconeApex c))) (j : J),
      α.app (F.obj j) ≫ τ.app j = τ.app j) :
    α.app (nerveEquiv (coconeApex c)) = 𝟙 _ := by
  have h₀ : ι₀ ≫ coconeCylinder c = nerveMap F := ι₀_coconeCylinder c
  have h₁ : ι₁ ≫ coconeCylinder c =
      nerveMap ((Functor.const J).obj (nerveEquiv (coconeApex c))) :=
    (ι₁_coconeCylinder c).trans ((congrArg (fun v => (const v : nerve J ⟶ nerve C))
      (Equiv.symm_apply_apply nerveEquiv (coconeApex c)).symm).trans
        (InfinityCat.nerveMap_const _).symm)
  have h₁' : ι₁ ≫ coconeCylinder c = const (coconeApex c) := ι₁_coconeCylinder c
  have habs : lift (coconeCylinder c) (snd _ _) ≫ InfinityCat.nerveHomotopy α =
      coconeCylinder c := by
    have hH := InfinityCat.eq_nerveHomotopy (coconeCylinder c) h₀ h₁
    have key := lift_nerveHomotopy_snd_comp_nerveHomotopy
      (InfinityCat.homotopyTransformation (coconeCylinder c) h₀ h₁) α (hα _)
    rwa [← hH] at key
  have hι₀ : ι₀ ≫ InfinityCat.nerveHomotopy α = 𝟙 (nerve C) :=
    InfinityCat.ι₀_nerveHomotopy α
  have hι₁ : ι₁ ≫ InfinityCat.nerveHomotopy α = 𝟙 (nerve C) :=
    InfinityCat.ι₁_nerveHomotopy α
  -- the cocone `c` moved along `α` at its apex only
  let Γ : (Δ[1] : SSet.{max u v}) ⊗ (nerve J ⊗ Δ[1]) ⟶ nerve C :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ coconeCylinder c)
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ minMap) ≫ InfinityCat.nerveHomotopy α
  have c0 : (const (V 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ (nerve J ⊗ Δ[1]) ≫ Γ =
      snd Δ[0] (nerve J ⊗ Δ[1]) ≫ fst (nerve J) Δ[1] ≫ nerveMap F := by
    have a1 : (const (V 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ (nerve J ⊗ Δ[1]) ≫
        lift (snd _ _ ≫ fst _ _) (fst _ _) = (snd _ _ ≫ fst _ _) ≫ ι₀ := by
      ext n x <;> rfl
    have a2 : (const (V 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ (nerve J ⊗ Δ[1]) ≫
        lift (fst _ _) (snd _ _ ≫ snd _ _) =
          lift (const (V 0)) (snd _ _ ≫ snd _ _) := by
      ext n x <;> rfl
    change _ ≫ lift _ _ ≫ _ = _
    rw [← Category.assoc, comp_lift, ← Category.assoc, a1, ← Category.assoc, a2,
      lift_const_zero_comp_minMap, lift_const_zero_eq_comp_ι₀, Category.assoc, Category.assoc,
      Category.assoc, hι₀, Category.comp_id, h₀, Category.assoc]
  have c1 : (const (V 1) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ (nerve J ⊗ Δ[1]) ≫ Γ =
      snd Δ[0] (nerve J ⊗ Δ[1]) ≫ snd (nerve J) Δ[1] ≫
        lift (const (coconeApex c)) (𝟙 Δ[1]) ≫ InfinityCat.nerveHomotopy α := by
    have a1 : (const (V 1) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ (nerve J ⊗ Δ[1]) ≫
        lift (snd _ _ ≫ fst _ _) (fst _ _) = (snd _ _ ≫ fst _ _) ≫ ι₁ := by
      ext n x <;> rfl
    have a2 : (const (V 1) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ (nerve J ⊗ Δ[1]) ≫
        lift (fst _ _) (snd _ _ ≫ snd _ _) =
          lift (const (V 1)) (snd _ _ ≫ snd _ _) := by
      ext n x <;> rfl
    change _ ≫ lift _ _ ≫ _ = _
    rw [← Category.assoc, comp_lift, ← Category.assoc, a1, ← Category.assoc, a2,
      lift_const_one_comp_minMap, Category.assoc, h₁', comp_const]
    rw [← Category.assoc, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  -- the edge of the cocone space from `c` to `c` over the edge of `α` at the apex
  obtain ⟨E, hEfst, hEsnd⟩ : ∃ E : (Δ[1] : SSet.{max u v}) ⟶ coconeSpace (nerveMap F),
      E ≫ pullback.fst _ _ = curry (curry Γ) ∧
      E ≫ pullback.snd _ _ =
        lift (const (coconeApex c)) (𝟙 Δ[1]) ≫ InfinityCat.nerveHomotopy α :=
    ⟨pullback.lift _ _ ((coconeSpace_condition_iff (nerveMap F) _ _).2 ⟨c0, c1⟩),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hsnd : yonedaEquiv.symm c ≫ pullback.snd _ _ =
      (const (coconeApex c) : (Δ[0] : SSet.{max u v}) ⟶ nerve C) := by
    rw [yonedaEquiv_symm_zero, const_comp]
    rfl
  have hE : ∀ i : Fin 2, (const (V i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ≫ E =
      yonedaEquiv.symm c := fun i => by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hEfst]
      apply uncurry_injective
      apply uncurry_injective
      refine ((uncurry_uncurry_comp_curry_curry _ _).trans ?_).trans (swap_comp_coconeCylinder c)
      have b1 : (Δ[1] : SSet.{max u v}) ◁
          (nerve J ◁ (const (V i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1])) ≫
            lift (snd _ _ ≫ fst _ _) (fst _ _) = lift (snd _ _ ≫ fst _ _) (fst _ _) := by
        ext n x <;> rfl
      have b2 : (Δ[1] : SSet.{max u v}) ◁
          (nerve J ◁ (const (V i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1])) ≫
            lift (fst _ _) (snd _ _ ≫ snd _ _) = lift (fst _ _) (const (V i)) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, lift_fst, whiskerLeft_fst]
        · rw [Category.assoc, lift_snd, lift_snd, whiskerLeft_snd_assoc, whiskerLeft_snd,
            comp_const, comp_const]
      change _ ≫ lift _ _ ≫ _ = _
      rw [← Category.assoc, comp_lift, ← Category.assoc, b1, ← Category.assoc, b2]
      fin_cases i
      · exact (congrArg (fun m => lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ coconeCylinder c)
          m ≫ InfinityCat.nerveHomotopy α) (lift_comp_minMap_const_zero _)).trans (by
            rw [lift_const_zero_eq_comp_ι₀, Category.assoc, hι₀, Category.comp_id])
      · refine (congrArg (fun m => lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ coconeCylinder c)
          m ≫ InfinityCat.nerveHomotopy α) (lift_comp_minMap_const_one _)).trans ?_
        have b3 : lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ coconeCylinder c)
            (fst Δ[1] (nerve J ⊗ Δ[0])) = lift (snd _ _ ≫ fst _ _) (fst _ _) ≫
              lift (coconeCylinder c) (snd _ _) := by
          rw [comp_lift, lift_snd]
        rw [b3, Category.assoc, habs]
    · rw [Category.assoc, hEsnd, hsnd]
      have h2 : (const (V i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ≫
          lift (const (coconeApex c)) (𝟙 Δ[1]) =
            (const (coconeApex c) : (Δ[0] : SSet.{max u v}) ⟶ nerve C) ≫
              lift (𝟙 _) (const (V i)) := by
        ext n x <;> rfl
      rw [← Category.assoc, h2, Category.assoc]
      fin_cases i
      · exact (congrArg (const (coconeApex c) ≫ ·) hι₀).trans (Category.comp_id _)
      · exact (congrArg (const (coconeApex c) ≫ ·) hι₁).trans (Category.comp_id _)
  have hv : ∀ i : Fin 2, E.app _ (V i) = c := fun i =>
    ((congrArg (E.app _) (InfinityCat.const_app_vertex _ _)).symm.trans
      (congrArg (fun G : (Δ[0] : SSet.{max u v}) ⟶ coconeSpace (nerveMap F) =>
        G.app _ (stdSimplex.obj₀Equiv.symm 0)) (hE i))).trans (by
          rw [yonedaEquiv_symm_zero]
          exact InfinityCat.const_app_vertex _ _)
  let Ed : Edge c c := Edge.mk (E.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))))
    ((δ_naturality_apply E _ _).symm.trans
      ((congrArg (E.app _) InfinityCat.stdSimplex_δ_one_id).trans (hv 0)))
    ((δ_naturality_apply E _ _).symm.trans
      ((congrArg (E.app _) InfinityCat.stdSimplex_δ_zero_id).trans (hv 1)))
  have key := map_edge_eq_of_trivialFibrations_toUnit_homSpace (hc c) (pullback.snd _ _) Ed
    (Edge.id c)
  have hid : nerve.homEquiv ((Edge.id c).map
      (pullback.snd _ _ : coconeSpace (nerveMap F) ⟶ nerve C)) = 𝟙 _ :=
    (congrArg nerve.homEquiv (Edge.map_id c _)).trans (nerve.homEquiv_id _)
  have hedge : (Ed.map (pullback.snd _ _ : coconeSpace (nerveMap F) ⟶ nerve C)).edge =
      ComposableArrows.mk₁ (α.app (nerveEquiv (coconeApex c))) := by
    have h3 : yonedaEquiv (lift (const (coconeApex c)) (𝟙 Δ[1]) ≫
        InfinityCat.nerveHomotopy α) =
          ComposableArrows.mk₁ (α.app (nerveEquiv (coconeApex c))) :=
      (congrArg (fun v : (nerve C) _⦋0⦌ =>
        yonedaEquiv (lift (const v) (𝟙 (Δ[1] : SSet.{max u v})) ≫ InfinityCat.nerveHomotopy α))
          (Equiv.symm_apply_apply nerveEquiv (coconeApex c)).symm).trans
            (InfinityCat.component_nerveHomotopy α _)
    exact (congrArg (fun G : (Δ[1] : SSet.{max u v}) ⟶ nerve C =>
      G.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})))) hEsnd).trans h3
  exact (InfinityCat.mk₁_injective
    (((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans hedge)).symm.trans
      (key.trans hid)

end Apex

section Monoid

variable {M : Type u} [CommMonoid M]

/-- Multiplication by an element `z` of a commutative monoid `M`, as a natural endomorphism of
the identity functor of `M` seen as a category with one object. -/
def mulNatTrans (z : M) : 𝟭 (SingleObj M) ⟶ 𝟭 (SingleObj M) where
  app _ := z
  naturality _ _ m := mul_comm z m

/-- **The identity diagram of the nerve of a non-trivial commutative monoid has no colimit.**
Let `M` be a commutative monoid with an element `z ≠ 1`, seen as a category with one object.
Every cocone under the identity diagram of its nerve is fixed by multiplication by `z`, so a
colimit cocone would force `z = 1`: a colimit of the identity diagram is a terminal object.  For
the monoid `{1, z}` with `z * z = z` this says that the idempotent `z` does not split. -/
theorem not_isColimitCocone_nerveMap_id_singleObj (z : M) (hz : z ≠ 1)
    (c : (coconeSpace (nerveMap (𝟭 (SingleObj M)))) _⦋0⦌) : ¬ IsColimitCocone c := fun hc =>
  hz (app_coconeApex_eq_id_of_forall_natTrans (𝟭 (SingleObj M)) (mulNatTrans z) c hc
    fun τ j => (τ.naturality (X := j) (Y := j) z).trans (Category.comp_id _))

end Monoid

end SSet
