/-
The pieces of a single cut in the tensor product over an A∞ category.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CutCocone
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.Labels
import Canon.Lemmas.StatementNotions.ChainPairing.DegreeZero
import Canon.Lemmas.StatementNotions.HomotopyColimit.Vertex

/-!
# The pieces of a single cut

The values of two modules on the two parts of the unit interval below and above a labelled cut map
to the tensor product.  A piece between two cuts may be glued to either side, up to homotopy.

## Main definitions

* `PLBlob.AInfinityCategory.cut M N u`: the pieces of the labelled cut `u`.

## Main results

* `PLBlob.AInfinityCategory.cut_desc`: maps that are given on the pieces of single cuts.
* `PLBlob.AInfinityCategory.nonempty_homotopy_cut`: a piece between two cuts.
* `PLBlob.AInfinityCategory.hom_ext_of_isZero`: maps to complexes in degree zero.
-/

open CategoryTheory Limits MonoidalCategory

universe w v u

noncomputable section

namespace PLBlob.CutDiagram

variable {C Obj : Type} [LinearOrder C] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E S : C × Obj → V}
  (c : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    H u v h ⊗ H v w h' ⟶ H u w (h.trans h'))
  (e : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u)
  (s : ∀ (u v : C × Obj) (h : u.1 < v.1), S u ⊗ H u v h ⟶ S v)

open FurtherProofs.BlobGluing in
theorem total_singleton {T : V} (t : ∀ u : C × Obj, S u ⊗ E u ⟶ T) (u : C × Obj) (h) (hne) :
    total c e t [u] h hne = t u :=
  (congrArg (· ≫ t u) ((congrArg (S u ◁ ·) (upperMap_refl c e u [] h)).trans
    (MonoidalCategory.whiskerLeft_id _ _))).trans (Category.id_comp _)

/-- Forgetting the first of two cuts. -/
theorem glue_left {u v : C × Obj} (h : u.1 < v.1) (hp) (hl : [v].Sublist [u, v]) :
    glue c e s [u, v] [v] hp hl (List.cons_ne_nil _ _) = (α_ _ _ _).inv ≫ s u v h ▷ E v := by
  refine (glue_drop c e s u v [v] [] hp (List.Sublist.refl _)).trans ?_
  rw [upperMap_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- Forgetting the second of two cuts. -/
theorem glue_right {u v : C × Obj} (h : u.1 < v.1) (hp) (hl : [u].Sublist [u, v]) :
    glue c e s [u, v] [u] hp hl (List.cons_ne_nil _ _) = S u ◁ e u v h := by
  refine (glue_keep c e s u [v] [] hp (List.nil_sublist _)).trans ?_
  rw [upperMap_drop c e u v [] [] _ (List.nil_sublist []), upperMap_refl,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

variable [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V] {x y : Finset C} {β : x → Obj}
  {l l' : List (C × Obj)}

variable (H E S) in
/-- The inclusion of the pieces of the labelled cuts `l`, if these are the cuts `x` with the labels
`β`. -/
def incl (hl : labelled x β = l) (h : l.Pairwise (·.1 < ·.1)) :
    pieces H E S l h ⟶ ∐ summand H E S x :=
  eqToHom (pieces_congr hl.symm _ _) ≫ Sigma.ι (summand H E S x) β

theorem incl_sumGlue (hl : labelled x β = l) (h : l.Pairwise (·.1 < ·.1)) (hyx : y ⊆ x)
    (hy : y.Nonempty) {β' : y → Obj} (hβ : ∀ t : y, β' t = β ⟨t, hyx t.2⟩)
    (hl' : labelled y β' = l') (hll : l'.Sublist l) (hne : l' ≠ []) :
    incl H E S hl h ≫ sumGlue c e s hyx hy =
      glue c e s l l' h hll hne ≫ incl H E S hl' (h.sublist hll) := by
  obtain rfl : β' = fun t : y => β ⟨t, hyx t.2⟩ := funext hβ
  subst hl hl'
  rw [incl, incl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  exact ι_sumGlue c e s hyx hy β

open FurtherProofs.BlobGluing in
theorem incl_totalSum {T : V} (t : ∀ u : C × Obj, S u ⊗ E u ⟶ T) (hl : labelled x β = l)
    (h : l.Pairwise (·.1 < ·.1)) (hx : x.Nonempty) (hne : l ≠ []) :
    incl H E S hl h ≫ totalSum c e t x hx = total c e t l h hne := by
  subst hl
  rw [incl, eqToHom_refl, Category.id_comp]
  exact ι_totalSum c e t x hx β

end PLBlob.CutDiagram

namespace PLBlob.AInfinityCategory

open Set CutDiagram ChainFactorization FurtherProofs.BlobGluing

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : AInfinityCategory hom}
  {right left : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (M : A.RightModule right)
  (N : A.LeftModule left)

/-- The inclusion of the pieces of labelled cuts in the tensor product. -/
def cuts {x : Finset (Ioo (0 : ℝ) 1)} (hx : x.Nonempty) {β : x → Obj}
    {l : List (Ioo (0 : ℝ) 1 × Obj)} (hl : labelled x β = l) (h : l.Pairwise (·.1 < ·.1)) :
    pieces (C := Ioo (0 : ℝ) 1) (Obj := Obj)
      (fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (fun u => (left u.2).obj (.mk u.1.2.2)) (fun u => (right u.2).obj (.mk u.1.2.1)) l h ⟶
        tensorProduct M N :=
  incl _ _ _ hl h ≫ hocolim.vertex (decompositionDiagram M N) (.toDual ⟨x, hx⟩)

/-- The inclusion of **the pieces of the labelled cut** `u` in the tensor product. -/
def cut (u : Ioo (0 : ℝ) 1 × Obj) :
    (right u.2).obj (.mk u.1.2.1) ⊗ (left u.2).obj (.mk u.1.2.2) ⟶ tensorProduct M N :=
  cuts M N (Finset.singleton_nonempty u.1) (labelled_singleton u.1 fun _ => u.2)
    (List.pairwise_singleton _ _)

open FieldTheoryResults.BlobGluing in
/-- Maps on the tensor product that are **given on the pieces of single cuts**. -/
theorem cut_desc {T : ChainComplex (ModuleCat.{w} K) ℕ} (t : ∀ u : Ioo (0 : ℝ) 1 × Obj,
    (right u.2).obj (.mk u.1.2.1) ⊗ (left u.2).obj (.mk u.1.2.2) ⟶ T) (ht) (u) :
    cut M N u ≫ hocolimDesc (decompositionCocone M N t ht) = t u := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hocolim.vertex_desc _ _)).trans ?_)
  refine (incl_totalSum (C := Ioo (0 : ℝ) 1) (Obj := Obj)
    (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1))
    (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => N.act u.2 v.2 h v.1.2.2) t
    (labelled_singleton u.1 fun _ => u.2) (List.pairwise_singleton _ _)
    (Finset.singleton_nonempty u.1) (List.cons_ne_nil _ _)).trans (total_singleton _ _ _ _ _ _)

/-- Forgetting cuts before the inclusion in the tensor product does not matter up to homotopy. -/
theorem nonempty_homotopy_cuts {x y : Finset (Ioo (0 : ℝ) 1)} (hx : x.Nonempty) {β : x → Obj}
    {l l' : List (Ioo (0 : ℝ) 1 × Obj)} (hl : labelled x β = l) (h : l.Pairwise (·.1 < ·.1))
    (hyx : y ⊆ x) (hy : y.Nonempty) {β' : y → Obj} (hβ : ∀ t : y, β' t = β ⟨t, hyx t.2⟩)
    (hl' : labelled y β' = l') (hll : l'.Sublist l) (hne : l' ≠ []) :
    Nonempty (Homotopy (glue (C := Ioo (0 : ℝ) 1) (Obj := Obj)
      (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => N.act u.2 v.2 h v.1.2.2)
      (fun u v h => M.act u.2 v.2 u.1.2.1 h) l l' h hll hne ≫ cuts M N hy hl' (h.sublist hll))
        (cuts M N hx hl h)) := by
  refine ⟨(Homotopy.ofEq ?_).trans ((hocolim.vertexHomotopy (decompositionDiagram M N)
    (x := .toDual ⟨x, hx⟩) (y := .toDual ⟨y, hy⟩) hyx).compLeft (incl _ _ _ hl h))⟩
  refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ _) (incl_sumGlue _ _ _ hl h hyx hy hβ hl' hll hne).symm

/-- **A piece between two cuts** may be glued to either side, up to homotopy. -/
theorem nonempty_homotopy_cut {u v : Ioo (0 : ℝ) 1 × Obj} (h : u.1 < v.1) :
    Nonempty (Homotopy (M.act u.2 v.2 u.1.2.1 h ▷ _ ≫ cut M N v)
      ((α_ _ _ _).hom ≫ _ ◁ N.act u.2 v.2 h v.1.2.2 ≫ cut M N u)) := by
  let x : Finset (Ioo (0 : ℝ) 1) := {u.1, v.1}
  let β (t : x) : Obj := if t.1 = u.1 then u.2 else v.2
  have hl : labelled x β = [u, v] := (labelled_pair h β).trans (by simp [β, h.ne'])
  have hx : x.Nonempty := ⟨u.1, by simp [x]⟩
  have hp : [u, v].Pairwise (·.1 < ·.1) := List.pairwise_pair.2 h
  obtain ⟨h₁⟩ := nonempty_homotopy_cuts M N hx hl hp (y := {v.1}) (by simp [x])
    (Finset.singleton_nonempty _) (β' := fun _ => v.2)
    (fun t => (if_neg ((Finset.mem_singleton.1 t.2).symm ▸ h.ne')).symm)
    (labelled_singleton v.1 _) (by simp) (List.cons_ne_nil _ _)
  obtain ⟨h₂⟩ := nonempty_homotopy_cuts M N hx hl hp (y := {u.1}) (by simp [x])
    (Finset.singleton_nonempty _) (β' := fun _ => u.2)
    (fun t => (if_pos (Finset.mem_singleton.1 t.2)).symm) (labelled_singleton u.1 _) (by simp)
    (List.cons_ne_nil _ _)
  have g₁ := glue_left (C := Ioo (0 : ℝ) 1) (Obj := Obj)
    (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1))
    (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => N.act u.2 v.2 h v.1.2.2)
    (fun u v h => M.act u.2 v.2 u.1.2.1 h) h hp (by simp)
  have g₂ := glue_right (C := Ioo (0 : ℝ) 1) (Obj := Obj)
    (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1))
    (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => N.act u.2 v.2 h v.1.2.2)
    (fun u v h => M.act u.2 v.2 u.1.2.1 h) h hp (by simp)
  refine ⟨(Homotopy.ofEq ?_).trans (((h₁.trans h₂.symm).compLeft (α_ _ _ _).hom).trans
    (Homotopy.ofEq ?_))⟩
  · refine .trans ?_ (congrArg (fun f => (α_ _ _ _).hom ≫ f ≫ cut M N v) g₁).symm
    refine .trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm
    exact (Iso.hom_inv_id_assoc _ _).symm
  · exact congrArg (fun f => (α_ _ _ _).hom ≫ f ≫ cut M N u) g₂

open StatementNotions.ChainPairing in
/-- A piece between two cuts may be glued to either side before maps to complexes in degree zero. -/
theorem act_cut_comp {T : ChainComplex (ModuleCat.{w} K) ℕ} (hT : ∀ n, n ≠ 0 → IsZero (T.X n))
    (f : tensorProduct M N ⟶ T) {u v : Ioo (0 : ℝ) 1 × Obj} (h : u.1 < v.1) :
    M.act u.2 v.2 u.1.2.1 h ▷ _ ≫ cut M N v ≫ f =
      (α_ _ _ _).hom ≫ _ ◁ N.act u.2 v.2 h v.1.2.2 ≫ cut M N u ≫ f := by
  obtain ⟨k⟩ := nonempty_homotopy_cut M N h
  simpa only [Category.assoc] using eq_of_homotopy hT (k.compRight f)

theorem eq_of_eqToHom_comp {C : Type*} [Category* C] {X Y Z V T : C} {e : X = Y} {s : Y ⟶ Z}
    {v : Z ⟶ V} {f g : V ⟶ T} (h : ((eqToHom e ≫ s) ≫ v) ≫ f = ((eqToHom e ≫ s) ≫ v) ≫ g) :
    s ≫ v ≫ f = s ≫ v ≫ g := by
  subst e
  simpa using h

open StatementNotions.ChainPairing in
/-- A chain map to a complex in degree zero is **determined on the pieces of single cuts**. -/
theorem hom_ext_of_isZero {T : ChainComplex (ModuleCat.{w} K) ℕ}
    (hT : ∀ n, n ≠ 0 → IsZero (T.X n)) {f g : tensorProduct M N ⟶ T}
    (h : ∀ u, cut M N u ≫ f = cut M N u ≫ g) : f = g := by
  let i (t : Ioo (0 : ℝ) 1) :=
    hocolim.vertex (decompositionDiagram M N) (.toDual ⟨{t}, Finset.singleton_nonempty t⟩)
  have hi (t) : i t ≫ f = i t ≫ g := Sigma.hom_ext _ _ fun β => by
    obtain ⟨b, rfl⟩ : ∃ b, β = fun _ => b := ⟨β ⟨t, Finset.mem_singleton_self t⟩,
      funext fun s => congrArg β (Subtype.ext (Finset.mem_singleton.1 s.2))⟩
    exact eq_of_eqToHom_comp (h (t, b))
  refine hocolim.hom_ext_of_isZero hT fun x => ?_
  obtain ⟨t, ht⟩ := x.ofDual.2
  have k := hocolim.vertexHomotopy (decompositionDiagram M N)
    (x := x) (y := .toDual ⟨{t}, Finset.singleton_nonempty t⟩) (Finset.singleton_subset_iff.2 ht)
  rw [← eq_of_homotopy hT (k.compRight f), ← eq_of_homotopy hT (k.compRight g)]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hi t)).trans (Category.assoc _ _ _).symm)

end PLBlob.AInfinityCategory

end
