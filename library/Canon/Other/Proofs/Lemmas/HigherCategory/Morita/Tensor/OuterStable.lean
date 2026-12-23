import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.DiagonalFinality
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.StableFamilies

/-!
# Composite algebras stay composite along outer maps

The value of an `E_{m+n}`-monoidal quasicategory at an outer index is a product of copies of the one
at the unit index, so a family there is one of composite algebras when its components are. A map of
outer indices forms tensor products of components, and these keep tensor stable colimits.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {m n : ℕ}

/-- On the outer indices a map of concatenated multi-simplices is the outer map. -/
theorem joinIndex_map_left {a a' : MultiSimplex m} {k k' : MultiSimplex n} (f : a ⟶ a')
    (g : k ⟶ k') (i : Fin m)
    (x : Fin (((joinIndex m n).obj (a, k) (Fin.castAdd n i)).len + 1)) :
    ((((joinIndex m n).map (CategoryTheory.Prod.mkHom f g : (a, k) ⟶ (a', k'))) _).toOrderHom x :
      ℕ) = (f i).toOrderHom ⟨x, x.2.trans_eq (by rw [joinIndex_left])⟩ := by
  have key : ∀ (G H : MultiSimplex m × MultiSimplex n ⥤ SimplexCategory) (e : G = H)
      {p q : MultiSimplex m × MultiSimplex n} (φ : p ⟶ q) (y : Fin ((G.obj p).len + 1)),
      ((G.map φ).toOrderHom y : ℕ) =
        ((H.map φ).toOrderHom ⟨y, y.2.trans_eq (by rw [e])⟩ : ℕ) := by
    rintro G H rfl p q φ y; rfl
  exact key _ _ (Fin.addCases_left i) _ x

/-- On the inner indices a map of concatenated multi-simplices is the inner map. -/
theorem joinIndex_map_right {a a' : MultiSimplex m} {k k' : MultiSimplex n} (f : a ⟶ a')
    (g : k ⟶ k') (j : Fin n)
    (x : Fin (((joinIndex m n).obj (a, k) (Fin.natAdd m j)).len + 1)) :
    ((((joinIndex m n).map (CategoryTheory.Prod.mkHom f g : (a, k) ⟶ (a', k'))) _).toOrderHom x :
      ℕ) = (g j).toOrderHom ⟨x, x.2.trans_eq (by rw [joinIndex_right])⟩ := by
  have key : ∀ (G H : MultiSimplex m × MultiSimplex n ⥤ SimplexCategory) (e : G = H)
      {p q : MultiSimplex m × MultiSimplex n} (φ : p ⟶ q) (y : Fin ((G.obj p).len + 1)),
      ((G.map φ).toOrderHom y : ℕ) =
        ((H.map φ).toOrderHom ⟨y, y.2.trans_eq (by rw [e])⟩ : ℕ) := by
    rintro G H rfl p q φ y; rfl
  exact key _ _ (Fin.addCases_right j) _ x

/-- Transports at both ends of a map keep its values. -/
theorem eqToHom_comp_comp_apply {a a' b b' : MultiSimplex n} (h : a' = a) (f : a ⟶ b) (h' : b = b')
    (i : Fin n) (x : Fin ((a' i).len + 1)) :
    (((eqToHom h ≫ f ≫ eqToHom h') i).toOrderHom x : ℕ) =
      (f i).toOrderHom ⟨x, x.2.trans_eq (by rw [h])⟩ := by
  subst h; subst h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The only cell of the unit multi-simplex is the identity. -/
theorem cellMap_one (c : Cell (one n)) : cellMap c = 𝟙 (one n) :=
  funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (by
    rw [cellMap_apply, show (c i : ℕ) = 0 from Nat.lt_one_iff.1 (c i).2]
    exact Nat.zero_add _)))

/-- An inert map out of the unit cell is the inclusion of a cell. -/
theorem exists_eq_cellMap {k : MultiSimplex n} {f : one n ⟶ k} (hf : IsInert f) :
    ∃ c : Cell k, f = cellMap c := by
  have h : ∀ i, ((f i).toOrderHom 1 : ℕ) = ((f i).toOrderHom 0 : ℕ) + 1 := fun i ↦
    hf i ⟨0, Nat.one_pos⟩
  refine ⟨fun i ↦ ⟨(f i).toOrderHom 0, by have := h i; have := ((f i).toOrderHom 1).2; omega⟩,
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_))⟩
  rw [cellMap_apply]
  match x with
  | 0 => rfl
  | 1 => exact h i

end MultiSimplex

/-- Transporting forth and back is the identity. -/
theorem _root_.SSet.eqToHom_app_eqToHom_app {X Y : SSet.{u}} (h : X = Y) (h' : Y = X)
    {m : SimplexCategoryᵒᵖ} (z : X.obj m) : (eqToHom h').app m ((eqToHom h).app m z) = z := by
  subst h; rfl

open MultiSimplex

namespace EnMonoidalQuasicategory

variable {m n : ℕ} {A : SSet.{u}} (C : EnMonoidalQuasicategory.{u} (m + n))

/-- The value at the unit outer and inner indices is the underlying quasicategory. -/
theorem outerDiagram_one_eq :
    (C.outerDiagram.obj (op (one m))).obj (op (one n)) = C.underlying :=
  congrArg (fun x ↦ C.diagram.obj (op x)) joinIndex_one

variable {C}

/-- A binary tensor product in an inner direction is one in the `E_n`-monoidal quasicategory at
the unit outer index. -/
theorem IsBinaryTensor.outer {D : EnMonoidalQuasicategory.{u} n}
    (hD : D.diagram = C.outerDiagram.obj (op (one m))) {j : Fin n} {x y g : A ⟶ C.underlying}
    (h : C.IsBinaryTensor (Fin.natAdd m j) x y g) (e : C.underlying ⟶ D.underlying)
    (he : e = eqToHom ((C.outerDiagram_one_eq).symm.trans
      (congrArg (fun G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} ↦ G.obj (op (one n))) hD).symm)) :
    D.IsBinaryTensor j (x ≫ e) (y ≫ e) (g ≫ e) := by
  obtain ⟨Dd, _, _⟩ := D
  obtain rfl : Dd = _ := hD
  obtain ⟨Φ, hΦ, hg⟩ := h
  have hbox : box (twoIn (Fin.natAdd m j)) = (joinIndex m n).obj (one m, box (twoIn j)) :=
    funext fun i ↦ by
      induction i using Fin.addCases with
      | left i => simp [joinIndex_left, Function.update_apply, Fin.ext_iff]; omega
      | right l => simp [joinIndex_right, Function.update_apply, Fin.ext_iff]
  have hmap : ∀ {f : one n ⟶ box (twoIn j)} {d : one (m + n) ⟶ box (twoIn (Fin.natAdd m j))},
      (∀ l x, ((d (Fin.natAdd m l)).toOrderHom x : ℕ) = (f l).toOrderHom ⟨x, x.2⟩) →
      (∀ i x, ((d (Fin.castAdd n i)).toOrderHom x : ℕ) = x) →
      eqToHom joinIndex_one.symm ≫ (joinIndex m n).map
        (CategoryTheory.Prod.mkHom (𝟙 _) f : (one m, one n) ⟶ (one m, box (twoIn j))) ≫
          eqToHom hbox.symm = d := fun {f d} h₁ h₂ ↦ box_hom_ext fun i x ↦ by
    rw [eqToHom_comp_comp_apply]
    induction i using Fin.addCases with
    | left i => rw [joinIndex_map_left, h₂]; rfl
    | right l => rw [joinIndex_map_right, h₁]
  subst he
  have hcomp : ∀ {f : one n ⟶ box (twoIn j)} {d : one (m + n) ⟶ box (twoIn (Fin.natAdd m j))},
      eqToHom joinIndex_one.symm ≫ (joinIndex m n).map
        (CategoryTheory.Prod.mkHom (𝟙 _) f : (one m, one n) ⟶ (one m, box (twoIn j))) ≫
          eqToHom hbox.symm = d →
      (Φ ≫ C.diagram.map (eqToHom hbox.symm).op) ≫ (C.outerDiagram.obj (op (one m))).map f.op =
        (Φ ≫ C.diagram.map d.op) ≫ eqToHom (C.outerDiagram_one_eq).symm := fun {f d} e ↦ by
    subst e
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (Φ ≫ ·) ?_
    have he : eqToHom (C.outerDiagram_one_eq (m := m) (n := n)).symm =
        C.diagram.map (eqToHom (joinIndex_one (m := m) (n := n))).op := by
      rw [eqToHom_op, eqToHom_map]; rfl
    rw [he]
    refine (C.diagram.map_comp _ _).symm.trans
      ((congrArg C.diagram.map (Quiver.Hom.unop_inj ?_)).trans (C.diagram.map_comp _ _))
    show (joinIndex m n).map _ ≫ eqToHom hbox.symm = eqToHom joinIndex_one ≫
      eqToHom joinIndex_one.symm ≫ (joinIndex m n).map _ ≫ eqToHom hbox.symm
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  refine ⟨Φ ≫ C.diagram.map (eqToHom hbox.symm).op, fun c ↦ ?_, ?_⟩
  · let c' : Cell (box (twoIn (Fin.natAdd m j))) := fun i ↦ Fin.addCases
      (motive := fun i ↦ Fin (twoIn (Fin.natAdd m j) i))
      (fun i ↦ ⟨0, by simp [Function.update_apply]; split_ifs <;> omega⟩)
      (fun l ↦ ⟨c l, (c l).2.trans_eq (by simp [Function.update_apply, Fin.ext_iff])⟩) i
    have e := hmap (f := cellMap c) (d := cellMap c')
      (fun l x ↦ by rw [cellMap_apply, cellMap_apply]; simp [c'])
      (fun i x ↦ by rw [cellMap_apply]; simp [c'])
    refine ((SSet.AreEquivalentMaps.of_eq ?_).trans ((hΦ c').postcomp (eqToHom
        (C.outerDiagram_one_eq).symm))).trans (.of_eq ?_)
    · exact hcomp e
    · have hc : (c' (Fin.natAdd m j) : ℕ) = c j := by simp [c']
      simp only [hc]
      split_ifs <;> rfl
  · refine (SSet.AreEquivalentMaps.of_eq (hcomp (hmap (f := endsMap _) (d := endsMap _)
      (fun l x ↦ ?_) (fun i x ↦ ?_)))).trans (hg.postcomp (eqToHom (C.outerDiagram_one_eq).symm))
    all_goals rw [endsMap_apply]
    · rw [endsMap_apply]; simp [Function.update_apply, Fin.ext_iff]
    · have hne : Fin.castAdd n i ≠ Fin.natAdd m j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]

variable (C) in
/-- Tensor stable colimits in the `E_n`-monoidal quasicategory at the unit outer index are tensor
stable. -/
theorem isTensorStable_outer (hn : 1 ≤ n) {D : EnMonoidalQuasicategory.{u} n}
    (hD : D.diagram = C.outerDiagram.obj (op (one m))) {K : SSet.{u}} {k : K ⊗ Δ[1] ⟶ D.underlying}
    {z : D.underlying _⦋0⦌} (h : D.IsTensorStable k z) (e : D.underlying ⟶ C.underlying)
    (he : e = eqToHom ((congrArg (fun G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} ↦
        G.obj (op (one n))) hD).trans
      (C.outerDiagram_one_eq))) :
    C.IsTensorStable (k ≫ e) (e.app _ z) := by
  obtain ⟨Dd, hDq, hDs⟩ := D
  obtain rfl : Dd = _ := hD
  subst he
  let e := eqToHom (C.outerDiagram_one_eq (m := m) (n := n))
  let e' := eqToHom (C.outerDiagram_one_eq (m := m) (n := n)).symm
  refine ⟨isColimitCylinder_eqToHom _ h.1, fun i x y g hg ↦ ?_⟩
  obtain ⟨g₁, h₁, h₂⟩ := hg.change_direction (Fin.natAdd m ⟨0, hn⟩)
  have h₁' := (IsBinaryTensor.outer (D := ⟨C.outerDiagram.obj (op (one m)), hDq, hDs⟩) rfl h₁ e'
    rfl).precomp e
  have h₂' := (IsBinaryTensor.outer (D := ⟨C.outerDiagram.obj (op (one m)), hDq, hDs⟩) rfl h₂ e'
    rfl).precomp e
  have key := h.2 ⟨0, hn⟩ (e'.app _ x) (e'.app _ y) (e ≫ g ≫ e')
    ⟨e ≫ g₁ ≫ e', ?_, ?_⟩
  · have h₃ := isColimitCylinder_eqToHom (C.outerDiagram_one_eq (m := m) (n := n)) key
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h₃
    rw [SSet.eqToHom_app_eqToHom_app] at h₃
    simpa [e, e', Category.assoc] using h₃
  · exact h₁'.congr (.of_eq (by simp [e, e', SSet.const_comp]; try rfl))
      (.of_eq (by simp [e, e']; try rfl)) (.refl _)
  · exact h₂'.congr (.refl _) (.of_eq (by simp [e, e', SSet.const_comp]; try rfl)) (.refl _)

variable (C) in
/-- Pushed along an outer map from the unit index, the bar constructions of a composite algebra
are colimits, if those of composite algebras at the unit outer index are tensor stable. -/
theorem isColimitCylinder_barMap_outer
    (hstab : ∀ {k : MultiSimplex n}
      (t : NerveSection (nerveMap (Over.forget k).op) (C.outerDiagram.obj (op (one m)))),
      t.PreservesCocartesian (MultiSimplex.inert n) → IsCompositeAlgebra t → ∀ φ, ∃ z,
        C.IsTensorStable (barMap t φ ≫ eqToHom C.outerDiagram_one_eq) z)
    {k : MultiSimplex n} (φ : one n ⟶ k)
    {a : MultiSimplex m} {t : NerveSection (nerveMap (Over.forget k).op) (C.outerDiagram.obj (op
        a))}
    (hcell : ∀ c : Cell a, IsCompositeAlgebra (t.push (C.outerDiagram.map (cellMap c).op)))
    (halg : t.PreservesCocartesian (MultiSimplex.inert n)) {x : _ _⦋0⦌}
    (hx : SSet.ι₁ ≫ barMap t φ = SSet.const x) (g : one m ⟶ a) :
    SSet.IsColimitCylinder (barMap t φ ≫ (C.outerDiagram.map g.op).app (op (one n)))
      (((C.outerDiagram.map g.op).app (op (one n))).app _ x) := by
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  let l := (joinIndex m n).obj (span g, one n)
  let p : (C.outerDiagram.obj (op a)).obj (op (one n)) ⟶ C.diagram.obj (op l) :=
    (C.outerDiagram.map (spanIncl g).op).app (op (one n))
  let H := SSet.Homotopy.ofCylinder (barMap t φ) rfl hx
  let e := eqToHom (C.outerDiagram_one_eq (m := m) (n := n))
  have hconv : ∀ (f : one m ⟶ span g) (d : one (m + n) ⟶ l),
      eqToHom joinIndex_one.symm ≫ (joinIndex m n).map
        (CategoryTheory.Prod.mkHom f (𝟙 _) : (one m, one n) ⟶ (span g, one n)) = d →
      p ≫ C.diagram.map d.op = (C.outerDiagram.map (f ≫ spanIncl g).op).app (op (one n)) ≫ e := by
    intro f d hd
    subst hd
    rw [op_comp, C.diagram.map_comp, op_comp, C.outerDiagram.map_comp, NatTrans.comp_app,
      Category.assoc, eqToHom_op, eqToHom_map]
    rfl
  have hstable : C.IsTensorStable ((H.toConstPostcomp p).h ≫ C.diagram.map (endsMap l).op)
      ((C.diagram.map (endsMap l).op).app _ (p.app _ x)) := by
    refine IsTensorStable.endsMap (isWeakEquivalence_terminalFrom_nerve_barIndex φ)
      (isWeakEquivalence_nerve_diag_barIndex φ)
      ⟨_, H.toConstPostcomp p, rfl⟩ fun d ↦ ?_
    obtain ⟨⟨c, c₂⟩, rfl⟩ := (cellEquiv (span g) (one n)).surjective d
    obtain ⟨c', hc'⟩ := exists_eq_cellMap (f := cellMap c ≫ spanIncl g) fun i q ↦ by
      show ((g i).toOrderHom 0 : ℕ) + ((cellMap c i).toOrderHom q.succ : ℕ) =
        ((g i).toOrderHom 0 : ℕ) + ((cellMap c i).toOrderHom q.castSucc : ℕ) + 1
      rw [cellMap_apply, cellMap_apply]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    have e₁ := hconv (cellMap c) (cellMap (cellEquiv (span g) (one n) (c, c₂)))
      (by rw [cellMap_cellEquiv, cellMap_one c₂])
    obtain ⟨z, hz⟩ := hstab (t.push (C.outerDiagram.map (cellMap c').op))
      (fun v hv hW ↦ SSet.isEquivalenceEdge_mk'_app (halg v hv hW) _) (hcell c') φ
    rw [barMap_push, ← hc', Category.assoc, ← e₁, ← Category.assoc] at hz
    obtain rfl := const_barIndex_injective (hz.1.ι₁_eq_const.symm.trans (by
      rw [Category.assoc, reassoc_of% hx, SSet.const_comp]))
    exact hz
  have e₂ := hconv (toSpan g) (endsMap l) (box_hom_ext (k := one (m + n)) (a := fun i ↦ (l i).len)
    fun i q ↦ by
    refine Eq.trans ?_ ((eqToHom_comp_comp_apply joinIndex_one.symm ((joinIndex m n).map
      (CategoryTheory.Prod.mkHom (toSpan g) (𝟙 _) : (one m, one n) ⟶ (span g, one n))) rfl i
          q).trans
      ?_)
    · rw [eqToHom_refl, Category.comp_id]
    rw [endsMap_apply, eq_endsMap (isActive_toSpan g)]
    induction i using Fin.addCases with
    | left i =>
      rw [joinIndex_map_left, endsMap_apply]
      simp [l, joinIndex_left]
    | right j =>
      rw [joinIndex_map_right]
      simp [l, joinIndex_right])
  rw [toSpan_comp] at e₂
  have h := hstable.1
  rw [show (H.toConstPostcomp p).h = barMap t φ ≫ p from rfl, Category.assoc, e₂] at h
  have h' := isColimitCylinder_eqToHom (C.outerDiagram_one_eq (m := m) (n := n)).symm h
  rw [show (C.diagram.map (endsMap l).op).app _ (p.app _ x) =
    ((C.outerDiagram.map g.op).app (op (one n)) ≫ e).app _ x by rw [← e₂]; rfl] at h'
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, e] at h'
  rw [SSet.eqToHom_app_eqToHom_app] at h'
  simpa [e, Category.assoc] using h'

end EnMonoidalQuasicategory

open EnMonoidalQuasicategory

variable {m n : ℕ}

/-- Families of composite algebras at an outer index are families along all outer maps. -/
theorem hasStableFamilies_outerDiagram (C : EnMonoidalQuasicategory.{u} (m + n))
    (hpush : ∀ {a : MultiSimplex m} {k : MultiSimplex n}
      (t : NerveSection (nerveMap (Over.forget k).op) (C.outerDiagram.obj (op a))),
      t.PreservesCocartesian (MultiSimplex.inert n) →
      (∀ c : Cell a, IsCompositeAlgebra (t.push (C.outerDiagram.map (cellMap c).op))) →
      ∀ (φ : one n ⟶ k) {x}, SSet.ι₁ ≫ barMap t φ = SSet.const x → ∀ g : one m ⟶ a,
      SSet.IsColimitCylinder (barMap t φ ≫ (C.outerDiagram.map g.op).app (op (one n)))
        (((C.outerDiagram.map g.op).app (op (one n))).app _ x))
    (a : (MultiSimplex m)ᵒᵖ) : HasStableFamilies C.outerDiagram a :=
  hasStableFamilies_of_segal (F := C.outerDiagram) (I := fun a ↦ Cell a.unop) (b := op (one m))
    (fun _ c ↦ (cellMap c).op) (fun _ ↦ C.isQuasicategory _)
    (fun a ↦ C.segal_outerDiagram a.unop _)
    (fun {a _} t halg hcell φ _ hx g ↦ hpush (a := a.unop) t halg hcell φ hx g.unop) a

/-- If the bar constructions of composite algebras at the unit outer index are tensor stable,
composite algebras stay composite along outer maps. -/
theorem hasStableFamilies_outerDiagram_of_isTensorStable (hn : 1 ≤ n)
    (C : EnMonoidalQuasicategory.{u} (m + n)) (D : EnMonoidalQuasicategory.{u} n)
    (hD : D.diagram = C.outerDiagram.obj (op (one m)))
    (hstab : ∀ {k : MultiSimplex n} (t : NerveSection (nerveMap (Over.forget k).op) D.diagram),
      t.PreservesCocartesian (MultiSimplex.inert n) → IsCompositeAlgebra t →
        ∀ φ, ∃ z, D.IsTensorStable (barMap t φ) z)
    (a : (MultiSimplex m)ᵒᵖ) : HasStableFamilies C.outerDiagram a := by
  refine hasStableFamilies_outerDiagram C (fun t halg hcell φ _ hx g ↦ ?_) a
  refine C.isColimitCylinder_barMap_outer (fun t' ht' hc ψ ↦ ?_) φ hcell halg hx g
  obtain ⟨Dd, hDq, hDs⟩ := D
  obtain rfl : Dd = _ := hD
  obtain ⟨z, hz⟩ := hstab t' ht' hc ψ
  exact ⟨_, C.isTensorStable_outer hn rfl hz _ rfl⟩

end Canon
