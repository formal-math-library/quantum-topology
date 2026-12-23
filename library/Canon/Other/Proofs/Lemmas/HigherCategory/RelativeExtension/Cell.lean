import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeJoin.Point
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.CellData

/-!
# Filling a cell

The values prescribed on a cell extend over it: over a vertex by a chosen cocone, over a
nondegenerate simplex since the cocone of its first vertex is a colimit, and over a degenerate one
since its slice deforms into the degenerate part.

## Main results

* `Canon.RelativeExtension.exists_cell`
* `Canon.RelativeExtension.exists_pointCell`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.RelativeExtension

open RelativeJoin

/-- Precomposition with a trivial fibration keeps colimit cylinders. -/
theorem isColimitCylinder_precomp_of_rlp {K B Y : SSet.{u}} [SSet.Quasicategory Y] {q : K ⟶ B}
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) {k : B ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : SSet.IsColimitCylinder k z) : SSet.IsColimitCylinder (q ▷ Δ[1] ≫ k) z := by
  obtain ⟨s, hs⟩ := SSet.exists_hom_of_rlp hq (𝟙 B)
  have : Mono s := mono_of_mono_fac hs
  have hk₁ : SSet.ι₁ ≫ k = SSet.const z := by
    obtain ⟨F, H, rfl, -⟩ := hk
    exact H.h₁
  let A := SSet.Subcomplex.range s
  obtain ⟨G, hG₀, hG₁, -, hGA⟩ := exists_homotopy_extend hq A (f := 𝟙 K) (g := q ≫ s)
    (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id]) (fst _ _ ≫ A.ι)
    (by rw [Category.comp_id]; rfl) (by
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦ ?_)
      obtain ⟨b, rfl⟩ := hx
      exact (congrArg (s.app m)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs m) b)).symm)
    (by rw [Category.id_comp, Category.assoc])
  have hA : A.unionProd Λ[1, Fin.last 1] ≤ A.preimage G := fun m x hx ↦ by
    show G.app m x ∈ A.obj m
    obtain hx | hx := (SSet.Subcomplex.mem_unionProd_iff _ _ x).1 hx
    · obtain ⟨x, e⟩ := x
      obtain rfl := eq_of_mem_horn_last hx
      exact ⟨q.app m x, (ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ m) x).symm⟩
    · let y : ((A : SSet.{u}) ⊗ Δ[1]).obj m := (⟨x.1, hx⟩, x.2)
      rw [show G.app m x = x.1 from ConcreteCategory.congr_hom (NatTrans.congr_app hGA m) y]
      exact hx
  refine (SSet.IsColimitCylinder.precomp_iff_of_rlp ?_ s
    (SSet.coconeSpace_o.rlp_reindex_of_extension s _ fun m a ↦
      SSet.exists_coconeExtension_of_deformation G A ∂Δ[m] hG₀ hA _ a)).1 ?_
  · rw [SSet.ι₁_comp_assoc, hk₁, SSet.comp_const]
  · rwa [← comp_whiskerRight_assoc, hs, id_whiskerRight, Category.id_comp]

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}
  {P : X _⦋0⦌ → Prop} {n : ℕ} (Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ)

/-- The values of a section on the joins of a slice with a vertex. -/
def pointFamily (hn : 1 ≤ n) (x : X _⦋0⦌) :
    (overSimplex P x : SSet.{u}) ⟶ joinShift 0 (F.obj (lastObj p x)) where
  app a := ↾fun κ ↦ Φ.val _ (joinEl p P x κ) ((short_join κ).mono hn)
  naturality a b g := ConcreteCategory.hom_ext _ _ fun κ ↦ by
    let κ' := (overSimplex P x : SSet.{u}).map g κ
    have h' : Short P n (X.map (joinMap 0 g.unop).op (under (joinEl p P x κ))) :=
      (short_join κ').mono hn
    exact (Φ.val_congr (map_joinEl x g κ).symm ((short_join κ').mono hn) h').trans
      (Φ.val_map (joinMap 0 g.unop).op (joinEl p P x κ) ((short_join κ).mono hn) h')

/-- The value of a section at a vertex. -/
def pointValue (hn : 1 ≤ n) (x : X _⦋0⦌) : (F.obj (lastObj p x)) _⦋0⦌ :=
  Φ.val _ (topEl p x) ((short_top x).mono hn)

/-- At every vertex without the property, the cocone of a section is a colimit after every map of
the diagram. -/
def HasPointColimits (hn : 1 ≤ n) : Prop :=
  ∀ x : X _⦋0⦌, ¬ P x → ∀ (c : I) (g : lastObj p x ⟶ c),
    SSet.IsColimitCylinder (pointCollapse (pointFamily Φ hn x) ≫ F.map g)
      ((F.map g).app _ (pointValue Φ hn x))

theorem exists_notMem_of_mem_boundary {k : SimplexCategoryᵒᵖ} {s : (Δ[n] : SSet.{u}).obj k}
    (h : s ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj k) :
    ∃ i, ∀ l, (SSet.stdSimplex.objEquiv s).toOrderHom l ≠ i := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  exact ⟨i, fun l e ↦ hi ⟨l, e⟩⟩

theorem missesRight_collapse {a : SimplexCategory} {s : a ⟶ ⦋n⦌} (t : a ⟶ ⦋1⦌)
    (h : ∃ i, ∀ l, s.toOrderHom l ≠ i) : MissesRight (collapse s t) :=
  h.imp fun i hi l ↦ by
    show (if t.toOrderHom l = 0 then left l else right (s.toOrderHom l)) ≠ right i
    split_ifs
    exacts [left_ne_right _ _, fun e ↦ hi l (right_injective e)]

theorem topValue_congr {ρ : X _⦋n⦌} {b : SimplexCategory} {s s' : b ⟶ ⦋n⦌} (e : s = s')
    (h : ∃ i, ∀ l, s.toOrderHom l ≠ i) (h' : ∃ i, ∀ l, s'.toOrderHom l ≠ i) :
    topValue Φ ρ s h = topValue Φ ρ s' h' := by
  subst e
  rfl

/-- A cell is filled from a cylinder on it. -/
theorem exists_cell_of_cylinder [∀ c, SSet.Quasicategory (F.obj c)] (ρ : X _⦋n⦌)
    (apex : Δ[n] ⟶ F.obj (lastObj p ρ))
    (G : ((overSimplex P ρ : SSet.{u}) ⊗ Δ[n]) ⊗ Δ[1] ⟶ F.obj (lastObj p ρ))
    (hG₀ : SSet.ι₀ ≫ G = fst _ _ ≫ (cellBoundary Φ ρ).diagram)
    (hG₁ : SSet.ι₁ ≫ G = snd _ _ ≫ apex)
    (hbd : ∀ {a : SimplexCategory} (κ : (overSimplex P ρ : SSet.{u}).obj (op a)) (s : a ⟶ ⦋n⦌)
      (t : a ⟶ ⦋1⦌) (h : ∃ i, ∀ l, s.toOrderHom l ≠ i),
        G.app (op a) ((κ, SSet.stdSimplex.objEquiv.symm s), SSet.stdSimplex.objEquiv.symm t) =
          (cellBoundary Φ ρ).val κ (collapse s t) (missesRight_collapse t h))
    (hpart : ∀ {a : SimplexCategory}
      (κ : (degeneratePart P ρ (degenerateSteps ρ) : SSet.{u}).obj (op a)) (s : a ⟶ ⦋n⦌)
      (t : a ⟶ ⦋1⦌),
        G.app (op a) ((κ.1, SSet.stdSimplex.objEquiv.symm s), SSet.stdSimplex.objEquiv.symm t) =
          (F.obj (lastObj p ρ)).map (collapse s t).op ((cellPart Φ ρ).app (op a) κ))
    (hapex : ∀ {b : SimplexCategory} (s : b ⟶ ⦋n⦌) (h : ∃ i, ∀ l, s.toOrderHom l ≠ i),
      apex.app (op b) (SSet.stdSimplex.objEquiv.symm s) = topValue Φ ρ s h)
    (hfix : ∀ {j : Fin n}, X.map (collapseAt j).op ρ = ρ →
      SSet.yonedaEquiv apex = topValue Φ ρ (collapseAt j) (collapseAt_ne_succ j)) :
    ∃ d : Datum (overSimplex P ρ : SSet.{u}) (F.obj (lastObj p ρ)) n
        (degeneratePart P ρ (degenerateSteps ρ)), d.apex = apex ∧ d.cylinder = G ∧
      ∀ h : (overSimplex P ρ : SSet.{u}) ⟶ joinShift n (F.obj (lastObj p ρ)),
        (degeneratePart P ρ (degenerateSteps ρ)).ι ≫ h = d.onPart →
        (∀ {a b : SimplexCategory} (κ : (overSimplex P ρ : SSet.{u}).obj (op a))
          (y : b ⟶ joinObj n a) (hy : MissesRight y),
            (F.obj (lastObj p ρ)).map y.op (h.app (op a) κ) = d.boundary.val κ y hy) →
        (∀ {a : SimplexCategory} (κ : (overSimplex P ρ : SSet.{u}).obj (op a)),
          (F.obj (lastObj p ρ)).map (rightIncl n a).op (h.app (op a) κ) = d.point (𝟙 ⦋n⦌)) →
        ∃ C : Cell Φ ρ, C.fill = h ∧ C.apex = d.point (𝟙 ⦋n⦌) := by
  let d : Datum (overSimplex P ρ : SSet.{u}) (F.obj (lastObj p ρ)) n
      (degeneratePart P ρ (degenerateSteps ρ)) :=
    { boundary := cellBoundary Φ ρ
      onPart := cellPart Φ ρ
      onPart_boundary := cellPart_boundary Φ ρ
      apex := apex
      cylinder := G
      ι₀_cylinder := hG₀
      ι₁_cylinder := hG₁
      cylinder_boundary := fun κ s t _ h ↦ hbd κ s t h
      cylinder_part := hpart }
  refine ⟨d, rfl, rfl, fun h hA hbd' hright ↦ ⟨{
    fill := h
    apex := d.point (𝟙 ⦋n⦌)
    fill_right := hright
    fill_boundary := hbd'
    fill_fixed := fun {a} κ {j} hj ↦ ?_
    apex_boundary := fun {b} s hs ↦ ?_
    apex_fixed := fun {j} hj ↦ hfix hj }, rfl, rfl⟩⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hA (op a))
      ⟨κ, mem_degeneratePart_of_fixed ρ hj⟩).trans (cellPart_app Φ ρ _ hj)
  · refine (d.point_map s (𝟙 _)).symm.trans ?_
    rw [Category.comp_id]
    exact hapex s hs

/-- The union on which the cylinder of a cell is prescribed. -/
noncomputable abbrev cellDomain (P : X _⦋0⦌ → Prop) (ρ : X _⦋n⦌) :
    ((overSimplex P ρ : SSet.{u}) ⊗ Δ[n]).Subcomplex :=
  (degeneratePart P ρ (degenerateSteps ρ)).unionProd ∂Δ[n]

/-- The values prescribed on the boundary and on a part give a cylinder on their union. -/
theorem exists_cellPrescribed (ρ : X _⦋n⦌) (A : (overSimplex P ρ : SSet.{u}).Subcomplex)
    (f : (A : SSet.{u}) ⟶ joinShift n (F.obj (lastObj p ρ)))
    (hf : ∀ {a b : SimplexCategory} (κ : (A : SSet.{u}).obj (op a)) (y : b ⟶ joinObj n a)
      (h : MissesRight y), (cellBoundary Φ ρ).val κ.1 y h =
        (F.obj (lastObj p ρ)).map y.op (f.app (op a) κ)) :
    ∃ k : (A.unionProd ∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ F.obj (lastObj p ρ),
      (∀ {a : SimplexCategory} (x : ((A.unionProd ∂Δ[n] : SSet.{u}) ⊗ Δ[1]).obj (op a))
        (h : x.1.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj (op a)), k.app (op a) x =
          (cellBoundary Φ ρ).val x.1.1.1 (collapse (SSet.stdSimplex.objEquiv x.1.1.2)
            (SSet.stdSimplex.objEquiv x.2))
            (missesRight_collapse _ (exists_notMem_of_mem_boundary h))) ∧
      ∀ {a : SimplexCategory} (x : ((A.unionProd ∂Δ[n] : SSet.{u}) ⊗ Δ[1]).obj (op a))
        (h : x.1.1.1 ∈ A.obj (op a)), k.app (op a) x =
          (F.obj (lastObj p ρ)).map (collapse (SSet.stdSimplex.objEquiv x.1.1.2)
            (SSet.stdSimplex.objEquiv x.2)).op (f.app (op a) ⟨x.1.1.1, h⟩) := by
  classical
  let Y := F.obj (lastObj p ρ)
  let U := A.unionProd ∂Δ[n]
  let w : ∀ a (x : ((U : SSet.{u}) ⊗ Δ[1]).obj a), Y.obj a := fun a x ↦
    if h : x.1.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj a then
      (cellBoundary Φ ρ).val (a := a.unop) x.1.1.1 (collapse (SSet.stdSimplex.objEquiv x.1.1.2)
        (SSet.stdSimplex.objEquiv x.2)) (missesRight_collapse _ (exists_notMem_of_mem_boundary h))
    else Y.map (collapse (SSet.stdSimplex.objEquiv x.1.1.2) (SSet.stdSimplex.objEquiv x.2)).op
      (f.app a ⟨x.1.1.1,
        ((SSet.Subcomplex.mem_unionProd_iff _ _ x.1.1).1 x.1.2).resolve_left h⟩)
  have hbd : ∀ a x (h : x.1.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj a), w a x =
      (cellBoundary Φ ρ).val (a := a.unop) x.1.1.1 (collapse (SSet.stdSimplex.objEquiv x.1.1.2)
        (SSet.stdSimplex.objEquiv x.2))
        (missesRight_collapse _ (exists_notMem_of_mem_boundary h)) := fun a x h ↦ dif_pos h
  have hpart : ∀ a x (h : x.1.1.1 ∈ A.obj a), w a x =
      Y.map (collapse (SSet.stdSimplex.objEquiv x.1.1.2) (SSet.stdSimplex.objEquiv x.2)).op
        (f.app a ⟨x.1.1.1, h⟩) := fun a x h ↦ by
    by_cases hb : x.1.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj a
    · exact (hbd a x hb).trans (hf (a := a.unop) ⟨x.1.1.1, h⟩ _ _)
    · exact dif_neg hb
  refine ⟨{ app := fun a ↦ ↾w a
            naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_ },
    fun x h ↦ hbd _ x h, fun x h ↦ hpart _ x h⟩
  show w b (((U : SSet.{u}) ⊗ Δ[1]).map g x) = Y.map g (w a x)
  let x' := ((U : SSet.{u}) ⊗ Δ[1]).map g x
  have hc : collapse (SSet.stdSimplex.objEquiv x'.1.1.2) (SSet.stdSimplex.objEquiv x'.2) ≫
      joinMap n g.unop = g.unop ≫ collapse (SSet.stdSimplex.objEquiv x.1.1.2)
        (SSet.stdSimplex.objEquiv x.2) :=
    collapse_naturality g.unop _ _
  by_cases h : x.1.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj a
  · have h' : x'.1.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj b :=
      (∂Δ[n] : SSet.Subcomplex.{u} _).map g h
    rw [hbd a x h, hbd b x' h']
    refine ((cellBoundary Φ ρ).val_map g.unop x.1.1.1 _ _).trans ?_
    refine ((cellBoundary Φ ρ).val_congr _ hc _ ?_).trans
      ((cellBoundary Φ ρ).val_comp (a := a.unop) x.1.1.1 _ _ g.unop)
    exact (missesRight_collapse _ (exists_notMem_of_mem_boundary h)).comp _
  · have hA := ((SSet.Subcomplex.mem_unionProd_iff _ _ x.1.1).1 x.1.2).resolve_left h
    have hA' : x'.1.1.1 ∈ A.obj b := A.map g hA
    rw [hpart a x hA, hpart b x' hA']
    let y : Y.obj (op (joinObj n a.unop)) := f.app a ⟨x.1.1.1, hA⟩
    let c₀ := collapse (SSet.stdSimplex.objEquiv x.1.1.2) (SSet.stdSimplex.objEquiv x.2)
    let c₁ := collapse (SSet.stdSimplex.objEquiv x'.1.1.2) (SSet.stdSimplex.objEquiv x'.2)
    let κ' := (A : SSet.{u}).map g ⟨x.1.1.1, hA⟩
    have hκ : (⟨x'.1.1.1, hA'⟩ : (A : SSet.{u}).obj b) = κ' := Subtype.ext rfl
    have e : f.app b κ' = Y.map (joinMap n g.unop).op y := NatTrans.naturality_apply f g _
    have e₁ : Y.map (c₁ ≫ joinMap n g.unop).op y = Y.map (g.unop ≫ c₀).op y :=
      congrArg (fun θ : b.unop ⟶ joinObj n a.unop ↦ Y.map θ.op y) hc
    rw [hκ]
    exact (congrArg (Y.map c₁.op) e).trans ((map_op_map_op c₁ (joinMap n g.unop) y).trans
      (e₁.trans (map_op_map_op g.unop c₀ y).symm))

variable {ρ : X _⦋n⦌}

/-- An extension of the prescribed cylinder gives a cell. -/
theorem nonempty_cell_of_extension [∀ c, SSet.Quasicategory (F.obj c)]
    (k : (cellDomain P ρ : SSet.{u}) ⊗ Δ[1] ⟶ F.obj (lastObj p ρ))
    (hk : ∀ {a : SimplexCategory} (x : ((cellDomain P ρ : SSet.{u}) ⊗ Δ[1]).obj (op a))
      (h : x.1.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj (op a)), k.app (op a) x =
        (cellBoundary Φ ρ).val x.1.1.1 (collapse (SSet.stdSimplex.objEquiv x.1.1.2)
          (SSet.stdSimplex.objEquiv x.2))
          (missesRight_collapse _ (exists_notMem_of_mem_boundary h)))
    (hk' : ∀ {a : SimplexCategory} (x : ((cellDomain P ρ : SSet.{u}) ⊗ Δ[1]).obj (op a))
      (h : x.1.1.1 ∈ (degeneratePart P ρ (degenerateSteps ρ)).obj (op a)), k.app (op a) x =
        (F.obj (lastObj p ρ)).map (collapse (SSet.stdSimplex.objEquiv x.1.1.2)
          (SSet.stdSimplex.objEquiv x.2)).op ((cellPart Φ ρ).app (op a) ⟨x.1.1.1, h⟩))
    (apex : Δ[n] ⟶ F.obj (lastObj p ρ))
    (G : ((overSimplex P ρ : SSet.{u}) ⊗ Δ[n]) ⊗ Δ[1] ⟶ F.obj (lastObj p ρ))
    (hG₀ : SSet.ι₀ ≫ G = fst _ _ ≫ (cellBoundary Φ ρ).diagram)
    (hG₁ : SSet.ι₁ ≫ G = snd _ _ ≫ apex) (hGk : (cellDomain P ρ).ι ▷ Δ[1] ≫ G = k)
    (ha : ∀ {b : SimplexCategory} (s : b ⟶ ⦋n⦌) (h : ∃ i, ∀ l, s.toOrderHom l ≠ i),
      apex.app (op b) (SSet.stdSimplex.objEquiv.symm s) = topValue Φ ρ s h)
    (hfix : ∀ {j : Fin n}, X.map (collapseAt j).op ρ = ρ →
      SSet.yonedaEquiv apex = topValue Φ ρ (collapseAt j) (collapseAt_ne_succ j)) :
    Nonempty (Cell Φ ρ) := by
  obtain ⟨d, -, -, hd⟩ := exists_cell_of_cylinder Φ ρ apex G hG₀ hG₁
    (fun {a} κ s t h ↦ by
      have hs : SSet.stdSimplex.objEquiv.symm s ∈
          (∂Δ[n] : SSet.Subcomplex.{u} _).obj (op a) := fun hsurj ↦
        h.elim fun i hi ↦ (hsurj i).elim fun l e ↦ hi l e
      let x : ((cellDomain P ρ : SSet.{u}) ⊗ Δ[1]).obj (op a) :=
        (⟨(κ, SSet.stdSimplex.objEquiv.symm s),
          (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hs)⟩,
            SSet.stdSimplex.objEquiv.symm t)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hGk (op a)) x).trans
        ((hk x hs).trans ((cellBoundary Φ ρ).val_congr _ ?_ _ _))
      exact congrArg₂ collapse (Equiv.apply_symm_apply _ s) (Equiv.apply_symm_apply _ t))
    (fun {a} κ s t ↦ by
      let x : ((cellDomain P ρ : SSet.{u}) ⊗ Δ[1]).obj (op a) :=
        (⟨(κ.1, SSet.stdSimplex.objEquiv.symm s),
          (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr κ.2)⟩,
            SSet.stdSimplex.objEquiv.symm t)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hGk (op a)) x).trans
        ((hk' x κ.2).trans ?_)
      exact congrArg (fun θ ↦ (F.obj (lastObj p ρ)).map θ ((cellPart Φ ρ).app (op a) κ))
        (congrArg Quiver.Hom.op
          (congrArg₂ collapse (Equiv.apply_symm_apply _ s) (Equiv.apply_symm_apply _ t))))
    ha hfix
  obtain ⟨g₁, g₂, f, -, -, -, -, hA, hbd, hright⟩ := d.exists_join
  exact ⟨(hd f hA hbd hright).choose⟩

/-- The boundary of the simplex under a cell. -/
noncomputable def boundaryApex (ρ : X _⦋n⦌) : (∂Δ[n] : SSet.{u}) ⟶ F.obj (lastObj p ρ) where
  app _ := ↾fun s ↦ topValue Φ ρ (SSet.stdSimplex.objEquiv s.1) (exists_notMem_of_mem_boundary s.2)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun s ↦
    topValue_comp Φ ρ g.unop (SSet.stdSimplex.objEquiv s.1) (exists_notMem_of_mem_boundary s.2)

variable [SSet.Quasicategory X] [∀ c, SSet.Quasicategory (F.obj c)]

/-- Over a degenerate simplex the cell fills by deforming into its degenerate part. -/
theorem nonempty_cell_of_degenerate {j₀ : Fin n} (hj₀ : X.map (collapseAt j₀).op ρ = ρ) :
    Nonempty (Cell Φ ρ) := by
  obtain ⟨k, hk, hk'⟩ := exists_cellPrescribed Φ ρ _ (cellPart Φ ρ) (cellPart_boundary Φ ρ)
  let Y := F.obj (lastObj p ρ)
  let A := degeneratePart P ρ (degenerateSteps ρ)
  let bd := cellBoundary Φ ρ
  let z := topValue Φ ρ (collapseAt j₀) (collapseAt_ne_succ j₀)
  let apex : Δ[n] ⟶ Y := SSet.yonedaEquiv.symm z
  have happ : ∀ {b : SimplexCategory} (s : (Δ[n] : SSet.{u}).obj (op b)),
      apex.app (op b) s = Y.map (SSet.stdSimplex.objEquiv s).op z := fun s ↦ by
    obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    rw [Equiv.apply_symm_apply]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm _ _
  have hfix : ∀ {j : Fin n}, X.map (collapseAt j).op ρ = ρ →
      SSet.yonedaEquiv apex = topValue Φ ρ (collapseAt j) (collapseAt_ne_succ j) :=
    fun hj ↦ (Equiv.apply_symm_apply _ _).trans (topValue_eq_of_fixed Φ ρ hj₀ hj)
  have ha : ∀ {b : SimplexCategory} (s : b ⟶ ⦋n⦌) (h : ∃ i, ∀ l, s.toOrderHom l ≠ i),
      apex.app (op b) (SSet.stdSimplex.objEquiv.symm s) = topValue Φ ρ s h := fun s h ↦ by
    rw [happ, Equiv.apply_symm_apply]
    exact (topValue_eq_map Φ ρ hj₀ s h).symm
  have k₀ : SSet.ι₀ ≫ k = (cellDomain P ρ).ι ≫ fst _ _ ≫ bd.diagram := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    let x₀ := (SSet.ι₀ : (cellDomain P ρ : SSet.{u}) ⟶ _).app a x
    have hc : collapse (SSet.stdSimplex.objEquiv x.1.2) (SSet.stdSimplex.objEquiv x₀.2) =
        leftIncl n a.unop := collapse_zero (a := a.unop) _
    by_cases h : x.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj a
    · exact (hk (a := a.unop) x₀ h).trans (bd.val_congr _ hc _ (missesRight_leftIncl _))
    · have hA := ((SSet.Subcomplex.mem_unionProd_iff _ _ x.1).1 x.2).resolve_left h
      refine (hk' (a := a.unop) x₀ hA).trans ?_
      refine (congrArg (fun θ ↦ Y.map θ _) (congrArg Quiver.Hom.op hc)).trans ?_
      exact (cellPart_boundary Φ ρ (a := a.unop) ⟨x.1.1, hA⟩ _ (missesRight_leftIncl _)).symm
  have k₁ : SSet.ι₁ ≫ k = (cellDomain P ρ).ι ≫ snd _ _ ≫ apex := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    let x₁ := (SSet.ι₁ : (cellDomain P ρ : SSet.{u}) ⟶ _).app a x
    let s := SSet.stdSimplex.objEquiv x.1.2
    have hc : collapse (SSet.stdSimplex.objEquiv x₁.1.1.2) (SSet.stdSimplex.objEquiv x₁.2) =
        s ≫ rightIncl n a.unop := collapse_one (a := a.unop) _
    refine Eq.trans ?_ (happ (b := a.unop) x.1.2).symm
    by_cases h : x.1.2 ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj a
    · have hs := exists_notMem_of_mem_boundary h
      have hm : MissesRight (s ≫ rightIncl n a.unop) := hc ▸ missesRight_collapse _ hs
      refine ((hk (a := a.unop) x₁ h).trans (bd.val_congr _ hc _ hm)).trans ?_
      exact (cellBoundary_rightIncl Φ ρ x.1.1 s hs hm).trans (topValue_eq_map Φ ρ hj₀ s hs)
    · have hA := ((SSet.Subcomplex.mem_unionProd_iff _ _ x.1).1 x.2).resolve_left h
      obtain ⟨j, hj, hfixed⟩ := mem_degeneratePart.1 hA
      have hm : MissesRight (collapseAt j ≫ rightIncl n a.unop) :=
        rightIncl_rightMap (collapseAt j) a.unop ▸ (missesRight_rightMap j).comp _
      refine (hk' (a := a.unop) x₁ hA).trans ((congrArg (fun θ ↦ Y.map θ _)
        (congrArg Quiver.Hom.op hc)).trans ?_)
      refine (congrArg (Y.map _) (cellPart_app Φ ρ (a := a.unop) ⟨x.1.1, hA⟩ hfixed)).trans ?_
      refine (map_op_map_op s (rightIncl n a.unop) _).symm.trans ?_
      refine congrArg (Y.map s.op) ?_
      refine (bd.val_comp (a := a.unop) x.1.1 _ (missesRight_rightMap j) _).symm.trans ?_
      refine (bd.val_congr _ (rightIncl_rightMap (collapseAt j) a.unop) _ hm).trans ?_
      exact (cellBoundary_rightIncl Φ ρ x.1.1 _ (collapseAt_ne_succ j) hm).trans
        (topValue_eq_of_fixed Φ ρ ((mem_degenerateSteps ρ).1 hj) hj₀)
  obtain ⟨h, h₀, hhA⟩ := exists_deformation (P := P)
    (fun j hj ↦ (mem_degenerateSteps ρ).1 hj) ⟨j₀, (mem_degenerateSteps ρ).2 hj₀⟩
  have := SSet.coconeSpace_o.rlp_reindex_of_deformation A h h₀ hhA bd.diagram _
    (MorphismProperty.monomorphisms.infer_property (∂Δ[n] : SSet.Subcomplex.{u} _).ι)
  have key := SSet.coconeSpace_o.exists_coconeExtension_of_hasLiftingProperty A.ι bd.diagram
    ∂Δ[n] apex
  rw [show SSet.Subcomplex.range A.ι = A by simp] at key
  obtain ⟨G, hG₀, hG₁, hGk⟩ := key k k₀ k₁
  exact nonempty_cell_of_extension Φ k hk hk' apex G hG₀ hG₁ hGk ha hfix

/-- The vertex `0` of a positive-dimensional simplex. -/
abbrev zeroVertex (m : ℕ) : ⦋0⦌ ⟶ ⦋m + 1⦌ := vertexMap (0 : Fin (m + 1 + 1))

theorem missesRight_rightMap_zeroVertex (m : ℕ) (a : SimplexCategory) :
    MissesRight (rightMap (zeroVertex m) a) :=
  ⟨Fin.last (m + 1), fun z ↦ by
    show rightFun (zeroVertex m) z ≠ _
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := 0) z
    · rw [rightFun_left]; exact left_ne_right _ _
    · rw [rightFun_right]
      exact fun e ↦ absurd (congrArg Fin.val (right_injective e))
        (show (0 : ℕ) ≠ m + 1 by omega)⟩

theorem collapse_rightMap_zeroVertex (m : ℕ) {a : SimplexCategory} (t : a ⟶ ⦋1⦌) :
    collapse (n := 0) (SimplexCategory.const a ⦋0⦌ 0) t ≫ rightMap (zeroVertex m) a =
      collapse (SimplexCategory.const a ⦋0⦌ 0 ≫ zeroVertex m) t :=
  hom_ext fun l ↦ by
    show rightFun (a := a) (k := 0) (zeroVertex m)
        (if t.toOrderHom l = 0 then left (n := 0) l else right (m := a.len) (n := 0) 0) =
      if t.toOrderHom l = 0 then left (n := m + 1) l else right ((zeroVertex m).toOrderHom 0)
    split_ifs
    exacts [rightFun_left (zeroVertex m) l, rightFun_right (zeroVertex m) 0]

omit [SSet.Quasicategory X] [∀ c, SSet.Quasicategory (F.obj c)] in
theorem zeroVertex_topEl {m : ℕ} (ρ : X _⦋m + 1⦌) :
    (over p (lastObj p ρ) : SSet.{u}).map (zeroVertex m).op (topEl p ρ) =
      (overMap p (restrictHom p (zeroVertex m).op ρ)).app _ (topEl p (firstVertex ρ)) := by
  refine (map_mk _ _ _).trans (Eq.trans ?_ (overMap_mk _ _ _).symm)
  exact congrArg (mk p _) ((Category.comp_id _).trans (Category.id_comp _).symm)

omit [SSet.Quasicategory X] [∀ c, SSet.Quasicategory (F.obj c)] in
/-- The values at the first vertex of a simplex are the pushed values of the section there. -/
theorem cellBoundary_zeroVertex {m : ℕ}
    (Φ : PartialSection p F fun {l} σ ↦ Short P (m + 1) (m := l) σ) (hn : 1 ≤ m + 1)
    (ρ : X _⦋m + 1⦌) {a : SimplexCategory} (κ : (overSimplex P ρ : SSet.{u}).obj (op a)) :
    (cellBoundary Φ ρ).val κ (rightMap (zeroVertex m) a) (missesRight_rightMap_zeroVertex m a) =
      (F.map (restrictHom p (zeroVertex m).op ρ)).app _
        ((pointFamily Φ hn (firstVertex ρ)).app (op a) ((toFirst P ρ).app (op a) κ)) := by
  let κ₀ := (toFirst P ρ).app (op a) κ
  have he : (over p (lastObj p ρ) : SSet.{u}).map (rightMap (zeroVertex m) a).op
      (joinEl p P ρ κ) = (overMap p (restrictHom p (zeroVertex m).op ρ)).app _
        (joinEl p P (firstVertex ρ) κ₀) := by
    refine ext_of_last p (rightIncl 0 a) (right_last a) rfl ?_
    refine ((over p (lastObj p ρ) : SSet.{u}).map_comp_apply _ _ _).symm.trans ?_
    rw [← op_comp, rightIncl_rightMap, op_comp,
      (over p (lastObj p ρ) : SSet.{u}).map_comp_apply, rightIncl_joinEl, zeroVertex_topEl]
    exact ((congrArg _ (rightIncl_joinEl (firstVertex ρ) κ₀)).symm).trans
      (NatTrans.naturality_apply (overMap p _) _ _)
  have hs : Short P (m + 1) (X.map (rightMap (zeroVertex m) a).op (under (joinEl p P ρ κ))) :=
    (short_join κ₀).mono hn
  exact (missValue_of_short (hx := short_join κ)
      (missed_of_missesRight (missesRight_rightMap_zeroVertex m a)) hs).trans
    ((Φ.val_congr he hs ((short_join κ₀).mono hn)).trans (Φ.val_push _ _ _))

omit [SSet.Quasicategory X] [∀ c, SSet.Quasicategory (F.obj c)] in
theorem topValue_zeroVertex {m : ℕ}
    (Φ : PartialSection p F fun {l} σ ↦ Short P (m + 1) (m := l) σ) (hn : 1 ≤ m + 1)
    (ρ : X _⦋m + 1⦌) (h : ∃ i, ∀ l, (zeroVertex m).toOrderHom l ≠ i) :
    topValue Φ ρ (zeroVertex m) h = (F.map (restrictHom p (zeroVertex m).op ρ)).app _
      (pointValue Φ hn (firstVertex ρ)) := by
  have hs : Short P (m + 1) (X.map (zeroVertex m).op (under (topEl p ρ))) :=
    (short_top (firstVertex ρ)).mono hn
  exact (missValue_of_short (missed_of_notSurjective h) hs).trans
    ((Φ.val_congr (zeroVertex_topEl ρ) hs ((short_top (firstVertex ρ)).mono hn)).trans
      (Φ.val_push _ _ _))

/-- Over a nondegenerate simplex the cell fills when the cocone of its first vertex is a
colimit. -/
theorem nonempty_cell_of_nondegenerate {m : ℕ}
    (Φ : PartialSection p F fun {l} σ ↦ Short P (m + 1) (m := l) σ) (hn : 1 ≤ m + 1)
    (hcol : HasPointColimits Φ hn) (ρ : X _⦋m + 1⦌) (hρ : ¬ P (firstVertex ρ))
    (hD : ∀ j, X.map (collapseAt j).op ρ ≠ ρ) : Nonempty (Cell Φ ρ) := by
  obtain ⟨k, hk, hk'⟩ := exists_cellPrescribed Φ ρ _ (cellPart Φ ρ) (cellPart_boundary Φ ρ)
  let K : SSet.{u} := overSimplex P ρ
  let bd := cellBoundary Φ ρ
  let A := degeneratePart P ρ (degenerateSteps ρ)
  have hk₁ : SSet.ι₁ ≫ SSet.Subcomplex.unionProd.ι₁ A ∂Δ[m + 1] ▷ Δ[1] ≫ k =
      snd _ _ ≫ boundaryApex Φ ρ := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, y⟩ ↦ ?_)
    let s := SSet.stdSimplex.objEquiv y.1
    have hs := exists_notMem_of_mem_boundary y.2
    have hm : MissesRight (s ≫ rightIncl (m + 1) a.unop) :=
      collapse_one (a := a.unop) s ▸ missesRight_collapse _ hs
    refine (hk (a := a.unop) ((SSet.ι₁ : (cellDomain P ρ : SSet.{u}) ⟶ _).app a
      ((SSet.Subcomplex.unionProd.ι₁ A ∂Δ[m + 1]).app a (κ, y))) y.2).trans ?_
    exact (bd.val_congr _ (collapse_one (a := a.unop) s) _ hm).trans
      (cellBoundary_rightIncl Φ ρ κ s hs hm)
  have hk₀ : SSet.ι₀ ≫ SSet.Subcomplex.unionProd.ι₁ A ∂Δ[m + 1] ▷ Δ[1] ≫ k =
      fst _ _ ≫ bd.diagram := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, y⟩ ↦ ?_)
    refine (hk (a := a.unop) ((SSet.ι₀ : (cellDomain P ρ : SSet.{u}) ⟶ _).app a
      ((SSet.Subcomplex.unionProd.ι₁ A ∂Δ[m + 1]).app a (κ, y))) y.2).trans ?_
    exact bd.val_congr _ (collapse_zero (a := a.unop) _) _ (missesRight_leftIncl _)
  let φ : (∂Δ[m + 1] : SSet.{u}) ⟶ SSet.coconeSpace_o bd.diagram :=
    SSet.coconeSpace_o.ofCylinder (boundaryApex Φ ρ)
      (SSet.Subcomplex.unionProd.ι₁ A ∂Δ[m + 1] ▷ Δ[1] ≫ k) hk₀ hk₁
  let r := restrictHom p (zeroVertex m).op ρ
  let C := toFirst P ρ ▷ Δ[1] ≫ pointCollapse (pointFamily Φ hn (firstVertex ρ)) ≫ F.map r
  let z := (F.map r).app (op ⦋0⦌) (pointValue Φ hn (firstVertex ρ))
  have hC : SSet.IsColimitCylinder C z :=
    isColimitCylinder_precomp_of_rlp (rlp_toFirst P ρ) (hcol _ hρ _ r)
  have happ : ∀ {a : SimplexCategory} (κ : K.obj (op a)) (t : a ⟶ ⦋1⦌)
      (h : MissesRight (collapse (SimplexCategory.const a ⦋0⦌ 0 ≫ zeroVertex m) t)),
      C.app (op a) (κ, SSet.stdSimplex.objEquiv.symm t) =
        bd.val κ (collapse (SimplexCategory.const a ⦋0⦌ 0 ≫ zeroVertex m) t) h := fun {a} κ t h ↦ by
    refine Eq.trans ?_ (bd.val_congr κ (collapse_rightMap_zeroVertex m t)
      ((missesRight_rightMap_zeroVertex m a).comp _) h)
    rw [bd.val_comp κ _ (missesRight_rightMap_zeroVertex m a), cellBoundary_zeroVertex Φ hn ρ κ]
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map r) _ _)
    refine congrArg ((F.map r).app (op a)) ?_
    show (F.obj _).map (collapse (n := 0) _ (SSet.stdSimplex.objEquiv.{u}
      (SSet.stdSimplex.objEquiv.{u}.symm t))).op _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨D₀, H, hH, hinit⟩ := hC
  obtain rfl : D₀ = bd.diagram := by
    rw [← H.h₀, hH]
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ ?_)
    have h : collapse (SimplexCategory.const a.unop ⦋0⦌ 0 ≫ zeroVertex m)
        (SimplexCategory.const a.unop ⦋1⦌ 0) = leftIncl (m + 1) a.unop :=
      collapse_zero (a := a.unop) _
    refine Eq.trans (congrArg (fun q ↦ C.app a (κ, q)) ?_)
      ((happ (a := a.unop) κ _ (h ▸ missesRight_leftIncl _)).trans
        (bd.val_congr _ h _ (missesRight_leftIncl _)))
    exact SSet.stdSimplex.objEquiv.injective (hom_ext fun _ ↦ rfl)
  have hzero : ∃ i, ∀ l, (zeroVertex m).toOrderHom l ≠ i :=
    ⟨Fin.last (m + 1), fun _ e ↦ absurd (congrArg Fin.val e) (show (0 : ℕ) ≠ m + 1 by omega)⟩
  have hv : φ.app _ (SSet.boundaryVertexZero m) = SSet.coconeSpace_o.ofHomotopy H := by
    let v : (∂Δ[m + 1] : SSet.{u}).obj (op ⦋0⦌) := SSet.boundaryVertexZero m
    have hv : SSet.stdSimplex.objEquiv v.1 = zeroVertex m := hom_ext fun l ↦ by
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    refine SSet.CoconeSimplex.ext
      ((topValue_congr Φ hv (exists_notMem_of_mem_boundary v.2) hzero).trans
        (topValue_zeroVertex Φ hn ρ hzero)) ?_
    show (K ◁ SSet.yonedaEquiv.symm v) ▷ Δ[1] ≫
      SSet.Subcomplex.unionProd.ι₁ A ∂Δ[m + 1] ▷ Δ[1] ≫ k = fst _ _ ▷ Δ[1] ≫ H.h
    rw [hH]
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨κ, u⟩, t⟩ ↦ ?_)
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    let y := (SSet.yonedaEquiv.symm v).app a u
    have hy : SSet.stdSimplex.objEquiv y.1 = SimplexCategory.const a.unop ⦋0⦌ 0 ≫ zeroVertex m := by
      obtain ⟨u, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective u
      rw [show y = (∂Δ[m + 1] : SSet.{u}).map u.op v from
        SSet.yonedaEquiv_symm_app_objEquiv_symm _ _]
      refine hom_ext fun l ↦ ?_
      show (SSet.stdSimplex.objEquiv v.1).toOrderHom (u.toOrderHom l) = _
      rw [hv]
      rfl
    have hc := congrArg₂ (collapse (n := m + 1)) hy (Equiv.apply_symm_apply
      (SSet.stdSimplex.objEquiv.{u} (n := ⦋1⦌) (m := a)) t)
    have hm := missesRight_collapse
      (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm t))
      (exists_notMem_of_mem_boundary y.2)
    refine (hk (a := a.unop) ((((SSet.Subcomplex.unionProd.ι₁ A ∂Δ[m + 1]).app a (κ, y)),
      SSet.stdSimplex.objEquiv.symm t) : ((cellDomain P ρ : SSet.{u}) ⊗ Δ[1]).obj a) y.2).trans ?_
    exact (bd.val_congr κ hc hm (hc ▸ hm)).trans (happ (a := a.unop) κ t _).symm
  obtain ⟨σ, hσ⟩ := hinit m φ hv
  have hσap : ∂Δ[m + 1].ι ≫ σ ≫ SSet.coconeSpace_o.apex _ = boundaryApex Φ ρ := by
    rw [← Category.assoc, hσ]
    rfl
  refine nonempty_cell_of_extension Φ k hk hk' (σ ≫ SSet.coconeSpace_o.apex _)
    (SSet.coconeSpace_o.cylinderOf σ) (SSet.coconeSpace_o.ι₀_cylinderOf σ)
    (SSet.coconeSpace_o.ι₁_cylinderOf σ) ?_ (fun {b} s hs ↦ ?_) fun {j} hj ↦ absurd hj (hD j)
  · refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨κ, s⟩, hx⟩, t⟩ ↦ ?_)
    have hs : s ∈ (∂Δ[m + 1] : SSet.Subcomplex.{u} _).obj a :=
      ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_right fun hκ ↦
        (mem_degeneratePart.1 hκ).elim fun j hj ↦ hD j ((mem_degenerateSteps ρ).1 hj.1)
    have h := congrArg SSet.coconeSpace_o.cylinderOf hσ
    rw [SSet.coconeSpace_o.cylinderOf_comp, SSet.coconeSpace_o.cylinderOf_ofCylinder] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h a)
      (((κ, ⟨s, hs⟩), t) : ((K ⊗ (∂Δ[m + 1] : SSet.{u})) ⊗ Δ[1]).obj a)
  · let y : (∂Δ[m + 1] : SSet.{u}).obj (op b) := ⟨SSet.stdSimplex.objEquiv.symm s,
      fun hsurj ↦ hs.elim fun i hi ↦ (hsurj i).elim fun l e ↦ hi l e⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσap (op b)) y).trans
      (topValue_congr Φ (Equiv.apply_symm_apply _ s) (exists_notMem_of_mem_boundary y.2) hs)

/-- A cell fills when the cocones at the vertices without the property are colimits. -/
theorem exists_cell (hn : 1 ≤ n) (hcol : HasPointColimits Φ hn) (ρ : X _⦋n⦌)
    (hρ : ¬ P (firstVertex ρ)) : Nonempty (Cell Φ ρ) := by
  by_cases hD : ∃ j, X.map (collapseAt j).op ρ = ρ
  · obtain ⟨j, hj⟩ := hD
    exact nonempty_cell_of_degenerate Φ hj
  obtain _ | m := n
  · omega
  exact nonempty_cell_of_nondegenerate Φ hn hcol ρ hρ fun j hj ↦ hD ⟨j, hj⟩

omit [SSet.Quasicategory X] in
/-- Over a vertex the cell fills from a cocone, and collapses to a colimit after every map after
which the cocone is one. -/
theorem exists_pointCell (Φ : PartialSection p F fun {l} σ ↦ Short P 0 (m := l) σ) (x : X _⦋0⦌)
    (k : (overSimplex P x : SSet.{u}) ⊗ Δ[1] ⟶ F.obj (lastObj p x))
    (z : (F.obj (lastObj p x)) _⦋0⦌) (hk₀ : SSet.ι₀ ≫ k = (cellBoundary Φ x).diagram)
    (hk₁ : SSet.ι₁ ≫ k = SSet.const z)
    (hk : ∀ (c : I) (g : lastObj p x ⟶ c),
      SSet.IsColimitCylinder (k ≫ F.map g) ((F.map g).app _ z)) :
    ∃ C : Cell Φ x, ∀ (c : I) (g : lastObj p x ⟶ c),
      SSet.IsColimitCylinder (pointCollapse C.fill ≫ F.map g) ((F.map g).app _ C.apex) := by
  have miss : ∀ {a : SimplexCategory} {s : a ⟶ ⦋0⦌}, ¬ ∃ i, ∀ l, s.toOrderHom l ≠ i :=
    fun ⟨i, hi⟩ ↦ hi 0 (Subsingleton.elim (α := Fin 1) _ _)
  obtain ⟨d, hda, hdc, hd⟩ := exists_cell_of_cylinder Φ x (SSet.yonedaEquiv.symm z)
    (fst _ _ ▷ Δ[1] ≫ k) (by rw [SSet.ι₀_comp_assoc, hk₀]) (by
      rw [SSet.ι₁_comp_assoc, hk₁]
      refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, u⟩ ↦ ?_)
      obtain ⟨u, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective u
      refine Eq.trans ?_ (SSet.yonedaEquiv_symm_app_objEquiv_symm z u).symm
      exact congrArg (fun θ ↦ (F.obj _).map (Quiver.Hom.op θ) z)
        (hom_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
    (fun _ _ _ h ↦ absurd h miss) (fun κ ↦ (mem_degeneratePart.1 κ.2).choose.elim0)
    (fun _ h ↦ absurd h miss) (fun {j} ↦ j.elim0)
  obtain ⟨h, hA, hbd, hright, hcol⟩ := d.exists_join_point
  obtain ⟨C, rfl, hC⟩ := hd h hA hbd hright
  refine ⟨C, fun c g ↦ ?_⟩
  have hz : d.point (𝟙 ⦋0⦌) = z := by
    rw [Datum.point, hda]
    exact (SSet.yonedaEquiv_symm_app_objEquiv_symm z (𝟙 _)).trans ((F.obj _).map_id_apply _ z)
  rw [hC, hz]
  rw [hz] at hcol
  refine hcol (F.map g) ?_
  rw [hdc]
  exact hk c g

end Canon.RelativeExtension
