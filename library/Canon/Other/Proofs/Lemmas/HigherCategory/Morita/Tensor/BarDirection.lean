import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.Stable
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMapsInvertible

/-!
# Bar colimits in one direction and tensoring on one side

When the bar colimits in a direction are preserved by tensoring, they are preserved by every
tensor product with a constant map, on either side of the identity, in that direction.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ}

/-- Transports along equalities of multi-simplices keep the values on vertices. -/
theorem eqToHom_apply_val {k k' : MultiSimplex n} (h : k = k') (i : Fin n)
    (x : Fin ((k i).len + 1)) :
    (((eqToHom h) i).toOrderHom x : ℕ) = x := by
  subst h; rfl

/-- The entries on a line are those of the ordinal in its direction and `[1]` elsewhere. -/
theorem lineThrough_obj (i : Fin n) (k : MultiSimplex 1) :
    (lineThrough i).obj k = box (Function.update (fun _ ↦ 1) i (k 0).len) := funext fun j ↦ by
  by_cases e : j = i
  · subst e
    show _ = ⦋Function.update (fun _ ↦ 1) j (k 0).len j⦌
    rw [Function.update_self]
    simp [lineThrough, Functor.pi']
  · simp [lineThrough, Functor.pi', e]

/-- A map on a line is the given one in its direction and trivial elsewhere. -/
theorem lineThrough_map_apply (i : Fin n) {k k' : MultiSimplex 1} (f : k ⟶ k') (j : Fin n)
    (x : Fin ((((lineThrough i).obj k) j).len + 1)) :
    ((((lineThrough i).map f) j).toOrderHom x : ℕ) =
      if h : j = i then
        ((f 0).toOrderHom ⟨x, x.2.trans_eq (congrArg (· + 1) (by
          rw [lineThrough_obj]; subst h; simp))⟩ : ℕ)
      else (x : ℕ) := by
  have key : ∀ (G H : SimplexCategory ⥤ SimplexCategory) (e : G = H) {a b : SimplexCategory}
      (φ : a ⟶ b) (y : Fin ((G.obj a).len + 1)),
      ((G.map φ).toOrderHom y : ℕ) =
        ((H.map φ).toOrderHom ⟨y, y.2.trans_eq (by rw [e])⟩ : ℕ) := by
    rintro G H rfl a b φ y; rfl
  split_ifs with h
  · exact key _ (𝟭 SimplexCategory) (if_pos h) (f 0) x
  · exact key _ ((Functor.const SimplexCategory).obj ⦋1⦌) (if_neg h) (f 0) x

end MultiSimplex

namespace EnMonoidalQuasicategory

open MultiSimplex SSet

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n}

/-- The end value of a line is the underlying quasicategory. -/
theorem line_one_eq (C : EnMonoidalQuasicategory.{u} n) (i : Fin n) :
    ((lineThrough i).op ⋙ C.diagram).obj (op (MultiSimplex.one 1)) = C.underlying :=
  congrArg (fun k ↦ C.diagram.obj (op k)) ((lineThrough_obj i _).trans (by simp))

/-- Transports of a cylinder keep colimits. -/
theorem isColimitCylinder_eqToHom {K X Y : SSet.{u}} (h : X = Y) {k : K ⊗ Δ[1] ⟶ X}
    {z : X _⦋0⦌} (hk : IsColimitCylinder k z) :
    IsColimitCylinder (k ≫ eqToHom h) ((eqToHom h).app _ z) := by
  subst h; simpa using hk

/-- Bar colimits in the direction `i`, of diagrams equivalent to bar constructions, are kept by
tensoring on one side in that direction. -/
theorem isColimitCylinder_bar_comp_of_hasBarColimits {i : Fin n}
    (hbar : HasBarColimits ((lineThrough i).op ⋙ C.diagram))
    {s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
      CellularOver two ⥤ MultiSimplex 1).op) ((lineThrough i).op ⋙ C.diagram)}
    (hs : s.PreservesCocartesian (MultiSimplex.inert 1))
    {b : SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex longEdge)ᵒᵖ) ⟶
      ((lineThrough i).op ⋙ C.diagram).obj (op (MultiSimplex.one 1))}
    (hb : AreEquivalentMaps (barDiagram s) b) {z} (H : Homotopy b (SSet.const z))
    (hH : IsColimitCocone_o (coconeSpace_o.ofHomotopy H)) {r : ℕ} (hr : r ≤ 1)
    {x : C.underlying _⦋0⦌} {g : C.underlying ⟶ C.underlying}
    (hg : C.IsBinaryTensor i (if r = 0 then SSet.const x else 𝟙 _)
      (if r = 0 then 𝟙 _ else SSet.const x) g) :
    IsColimitCylinder ((H.h ≫ eqToHom (line_one_eq C i)) ≫ g)
      (g.app _ ((eqToHom (line_one_eq C i)).app _ z)) := by
  obtain ⟨Φ, hΦ, hΦg⟩ := hg
  let L := (lineThrough i).op ⋙ C.diagram
  let e := eqToHom (line_one_eq C i)
  let e' := eqToHom (line_one_eq C i).symm
  have htwo : (lineThrough i).obj two = box (twoIn i) := lineThrough_obj i two
  let Ψ : L.obj (op (MultiSimplex.one 1)) ⟶ L.obj (op two) :=
    e ≫ Φ ≫ C.diagram.map (eqToHom htwo).op
  have hone : (lineThrough i).obj (MultiSimplex.one 1) = MultiSimplex.one n :=
    (lineThrough_obj i _).trans (by simp)
  let cell : Cell two → Cell (box (twoIn i)) := fun c j ↦ ⟨if j = i then c 0 else 0, by
    show _ < twoIn i j
    by_cases h : j = i
    · subst h; simpa using (c 0).2
    · simp [h]⟩
  have push : ∀ (f : MultiSimplex.one 1 ⟶ two) (d : MultiSimplex.one n ⟶ box (twoIn i)),
      (lineThrough i).map f ≫ eqToHom htwo = eqToHom hone ≫ d →
      Ψ ≫ L.map f.op = e ≫ (Φ ≫ C.diagram.map d.op) ≫ e' := by
    intro f d hfd
    show (e ≫ Φ ≫ C.diagram.map (eqToHom htwo).op) ≫
      C.diagram.map ((lineThrough i).map f).op = _
    rw [Category.assoc, Category.assoc, Category.assoc, ← C.diagram.map_comp, ← op_comp, hfd,
      op_comp, C.diagram.map_comp, eqToHom_op, eqToHom_map]
  have hcell : ∀ c : Cell two, (lineThrough i).map (cellMap c) ≫ eqToHom htwo =
      eqToHom hone ≫ cellMap (cell c) := fun c ↦ box_hom_ext fun j y ↦ by
    show ((eqToHom htwo j).toOrderHom (((lineThrough i).map (cellMap c) j).toOrderHom y) : ℕ) =
      ((cellMap (cell c) j).toOrderHom ((eqToHom hone j).toOrderHom y) : ℕ)
    rw [eqToHom_apply_val, lineThrough_map_apply, cellMap_apply, eqToHom_apply_val]
    by_cases h : j = i
    · subst h; rw [dif_pos rfl, cellMap_apply]; simp [cell]
    · simp [cell, h]
  have hlong : (lineThrough i).map longEdge ≫ eqToHom htwo =
      eqToHom hone ≫ endsMap (box (twoIn i)) := box_hom_ext fun j y ↦ by
    show ((eqToHom htwo j).toOrderHom (((lineThrough i).map longEdge j).toOrderHom y) : ℕ) =
      ((endsMap (box (twoIn i)) j).toOrderHom ((eqToHom hone j).toOrderHom y) : ℕ)
    rw [eqToHom_apply_val, lineThrough_map_apply, endsMap_apply, eqToHom_apply_val]
    by_cases h : j = i
    · subst h; rw [dif_pos rfl, endsMap_apply]; simp
    · simp [h]
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  have qL : ∀ k, SSet.Quasicategory (L.obj k) := fun k ↦ C.isQuasicategory _
  let c : Cell two := fun _ ↦ ⟨r, by show r < 2; omega⟩
  let c' : Cell two := fun _ ↦ ⟨1 - r, by show 1 - r < 2; omega⟩
  have hc : AreEquivalentMaps (Ψ ≫ L.map (cellMap c).op)
      (SSet.const (e'.app _ x)) := by
    rw [push _ _ (hcell c)]
    refine (((hΦ (cell c)).postcomp e').precomp e).trans (.of_eq ?_)
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    all_goals simp [cell, c, SSet.const_comp]
  have hc' : AreEquivalentMaps (Ψ ≫ L.map (cellMap c').op) (𝟙 _) := by
    rw [push _ _ (hcell c')]
    refine (((hΦ (cell c')).postcomp e').precomp e).trans (.of_eq ?_)
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    all_goals simp [cell, c', e, e']
    all_goals rfl
  obtain ⟨-, hpres⟩ := hbar s hs
  have h₁ : IsColimitCylinder (H.h ≫ Ψ ≫ L.map (cellMap c').op)
      ((Ψ ≫ L.map (cellMap c').op).app _ z) := by
    refine (IsColimitCylinder.comp_iff_of_areEquivalentMaps ?_ ⟨_, H, rfl⟩ hc').2 ?_
    · intro f g H' hH' F η
      exact isColimitCocone_map_iff_of_homotopy H' hH' η
    · convert (isColimitCylinder_iff H).2 hH using 1
      · exact Category.comp_id H.h
      · rfl
  have key := hpres c c' (fun h ↦ by
      have := congrArg Fin.val (congrFun h 0); simp [c, c'] at this; omega)
    (b ≫ Ψ) (Ψ.app _ z) (H.toConstPostcomp Ψ) ?_ ?_ ?_
  · have h₂ : IsColimitCylinder ((H.h ≫ Ψ) ≫ L.map longEdge.op)
        ((L.map longEdge.op).app _ (Ψ.app _ z)) :=
      (isColimitCylinder_comp_iff (H.toConstPostcomp Ψ) _).2 key
    have h₃ : IsColimitCylinder (((H.h ≫ e) ≫
        Φ ≫ C.diagram.map (endsMap (box (twoIn i))).op))
        ((Φ ≫ C.diagram.map (endsMap (box (twoIn i))).op).app _ (e.app _ z)) := by
      have h₄ := isColimitCylinder_eqToHom (line_one_eq C i) h₂
      rw [Category.assoc H.h Ψ, push _ _ hlong] at h₄
      simp only [Category.assoc, e', e, eqToHom_trans, eqToHom_refl, Category.comp_id] at h₄ ⊢
      convert h₄ using 1
      have := ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t (op ⦋0⦌))
        (congrArg (· ≫ e) (push _ _ hlong))) z
      simpa [e, e'] using this.symm
    exact (IsColimitCylinder.comp_iff_of_areEquivalentMaps
      (fun H' hH' _ η ↦ isColimitCocone_map_iff_of_homotopy H' hH' η)
      ⟨_, H.toConstPostcomp e, rfl⟩ hΦg).1 h₃
  · show SSet.Subcomplex.range ((H.h ≫ Ψ) ≫ L.map (cellMap c).op) ≤ _
    have := qL (op (MultiSimplex.one 1))
    exact AreEquivalentMaps.range_le_core (x := e'.app _ x) (by simpa using hc.precomp H.h)
  · have := qL (op (MultiSimplex.one 1))
    refine (hb.trans ((AreEquivalentMaps.of_eq (Category.comp_id b).symm).trans
      ((hc'.symm.precomp b).trans (.of_eq (Category.assoc _ _ _).symm)))).exists_homotopy
  · exact (isColimitCylinder_comp_iff (H.toConstPostcomp Ψ) _).1 (by
      show IsColimitCylinder ((H.h ≫ Ψ) ≫ L.map (cellMap c').op) _
      rw [Category.assoc]; exact h₁)

/-- With a second direction, bar colimits in a direction in which tensoring preserves them are
tensor stable. -/
theorem isTensorStable_bar_of_hasBarColimits {i j : Fin n} (hij : i ≠ j)
    (hbar : HasBarColimits ((lineThrough i).op ⋙ C.diagram))
    {s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
      CellularOver two ⥤ MultiSimplex 1).op) ((lineThrough i).op ⋙ C.diagram)}
    (hs : s.PreservesCocartesian (MultiSimplex.inert 1)) {z}
    (H : Homotopy (barDiagram s) (SSet.const z))
    (hH : IsColimitCocone_o (coconeSpace_o.ofHomotopy H)) :
    C.IsTensorStable (H.h ≫ eqToHom (line_one_eq C i)) ((eqToHom (line_one_eq C i)).app _ z) := by
  refine ⟨isColimitCylinder_eqToHom _ ((isColimitCylinder_iff H).2 hH), fun l x y g hg ↦ ?_⟩
  obtain ⟨w, hw⟩ := (hg.change_direction i).exists_left hij
  exact isColimitCylinder_bar_comp_of_hasBarColimits hbar hs (.refl _) H hH
    (r := 0) zero_le_one (by simpa using hw)

end EnMonoidalQuasicategory

end Canon
