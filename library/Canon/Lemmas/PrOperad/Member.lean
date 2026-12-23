/-
CoCartesian edges from a family of locally presentable linear categories to a member.
-/
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.PrOperad.ThreeSimplices
import Canon.Lemmas.PrOperad.Tuple

/-!
# CoCartesian edges to a member

* `PrTensor.PrOp.Fam.exists_isEquiv_of_isCoCartesianEdge`: a morphism from a family to a one-member
  family that is coCartesian over the projection to an index, and has a section, is the projection
  to the member followed by an equivalence.
* `PrTensor.PrOp.Fam.isEquiv_of_proj`: a morphism of families that is an equivalence on each member
  is an equivalence.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

noncomputable section

namespace PrTensor.PrOp

variable {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k}

/-- An edge between the vertices of two families is the edge of a morphism. -/
theorem exists_eq_edge {E : (PrOp.{w} k) _⦋1⦌} (h₁ : (PrOp.{w} k).δ 1 E = vertex X)
    (h₀ : (PrOp.{w} k).δ 0 E = vertex Y) : ∃ f : X ⟶ Y, E = edge f := by
  obtain ⟨X', Y', f, rfl⟩ : ∃ (X' Y' : PrOp.Fam.{w} k) (f : X' ⟶ Y'), edge f = E :=
    ⟨_, _, hom E, edge_hom E⟩
  obtain rfl := vertex_injective ((δ_one_edge f).symm.trans h₁)
  obtain rfl := vertex_injective ((δ_zero_edge f).symm.trans h₀)
  exact ⟨f, rfl⟩

namespace Fam

/-- The projection to a member may be cancelled. -/
theorem nonempty_hom_of_proj {j : Fin X.1} {f g : single (X.2 j) ⟶ Z}
    (a : Hom.proj X j ≫ f ⟶ Hom.proj X j ≫ g) : Nonempty (f ⟶ g) := by
  have hne : ∀ j, Nonempty (X.cat j) := fun j => nonempty_carrier (X.2 j)
  let x₀ : X.total := fun j => (hne j).some
  let G : (single (X.2 j)).total ⥤ X.total :=
    Pi.eval (fun i => (single (X.2 j)).cat i) (0 : Fin 1) ⋙ PrTensor.single x₀ j
  have hG : G ⋙ Hom.functor (Hom.proj X j) = 𝟭 _ := Functor.pi_ext _ _ fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrArg (Pi.eval (fun i => (single (X.2 j)).cat i) (0 : Fin 1) ⋙ ·)
      (single_comp_eval_self x₀ j)
  have key : ∀ f : single (X.2 j) ⟶ Z, G ⋙ Hom.functor (Hom.proj X j ≫ f) = Hom.functor f :=
    fun f => congrArg (· ⋙ Hom.functor f) hG
  refine ⟨Hom.homMk ?_ (eqToIso (key f).symm ≪≫ Functor.isoWhiskerLeft G a.1 ≪≫ eqToIso (key g))⟩
  funext o
  cases o with
  | none => exact f.2.1.trans g.2.1.symm
  | some i =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h := congrFun a.2 (some j)
    have hf : ∀ f : single (X.2 j) ⟶ Z, (Hom.proj X j ≫ f).1.1 (some j) = f.1.1 (some 0) :=
      fun f => congrArg f.1.1 (Hom.index_proj_self X j)
    exact (hf f).symm.trans (h.trans (hf g))

/-- A morphism to a one-member family that is coCartesian over the projection to an index and has
a section is the projection to the member followed by an equivalence. -/
theorem exists_isEquiv_of_isCoCartesianEdge (hY : Y.1 = 1) {e : X ⟶ Y}
    (he : IsCoCartesianEdge (PrOp.proj k) (PrOp.edge e)) {j : Fin X.1}
    (hi : ∀ i, Hom.index e i = none ↔ i ≠ j) {q : Y ⟶ X} (hq : q ≫ e ⟶ 𝟙 Y) :
    ∃ h : single (X.2 j) ⟶ Y, Hom.proj X j ≫ h = e ∧ IsEquiv h := by
  obtain ⟨D, rfl⟩ : ∃ D, Y = single D := by
    obtain ⟨m, E⟩ := Y
    obtain rfl : m = 1 := hY
    exact ⟨E 0, congrArg (Sigma.mk 1) (funext fun i => congrArg E (Subsingleton.elim i 0))⟩
  have hi : ∀ i, Hom.index e i = if i = j then some 0 else none := fun i => by
    split_ifs with hij
    · cases h : Hom.index e i with
      | none => exact absurd hij ((hi i).1 h)
      | some l => exact congrArg some (Subsingleton.elim _ _)
    · exact (hi i).2 hij
  obtain ⟨h, ⟨-, rfl⟩, -⟩ := Hom.existsUnique_proj_comp_eq X j e hi
  have hidx : Hom.index (Hom.proj X j ≫ h) = Hom.index (Hom.proj X j) :=
    funext fun i => (hi i).trans (Hom.index_proj X j i).symm
  let α : FinPtd.of.{w + 2} X.1 ⟶ FinPtd.of 1 := Hom.index (Hom.proj X j)
  obtain ⟨σ, h₂, h₁, -⟩ := he.exists_two_simplex (PrOp.edge (Hom.proj X j))
    ((PrOp.δ_one_edge _).trans (PrOp.δ_one_edge _).symm) (ComposableArrows.mk₂ α (𝟙 _))
    ((nerve.δ₂_mk₂_eq _ _).trans (((PrOp.proj_app_edge _).trans
      (congrArg ComposableArrows.mk₁ hidx)).symm))
    ((nerve.δ₁_mk₂_eq _ _).trans (((PrOp.proj_app_edge _).trans
      (congrArg ComposableArrows.mk₁ (Category.comp_id α).symm)).symm))
  obtain ⟨u, hu⟩ := PrOp.exists_eq_edge (X := single D) (Y := single (X.2 j))
    ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm.trans
      ((congrArg _ h₂).trans (PrOp.δ_zero_edge _)))
    ((SSet.δ_comp_δ_apply (i := 0) (j := 0) (by decide) σ).symm.trans
      ((congrArg _ h₁).trans (PrOp.δ_zero_edge _)))
  obtain ⟨a, -⟩ := PrOp.exists_eq_triangle h₂ hu h₁
  obtain ⟨b⟩ : Nonempty (𝟙 _ ⟶ h ≫ u) := nonempty_hom_of_proj (j := j)
    (eqToHom (Category.comp_id _) ≫ a)
  refine ⟨h, rfl, u, ⟨Groupoid.inv b⟩, ⟨?_⟩⟩
  have c : (q ≫ Hom.proj X j) ⟶ u := whiskerLeft (q ≫ Hom.proj X j) b ≫ whiskerRight hq u
  exact whiskerRight (Groupoid.inv c) h ≫ hq

/-- A composite of equivalences is an equivalence. -/
theorem IsEquiv.comp {L : X ⟶ Y} {L' : Y ⟶ Z} (h : IsEquiv L) (h' : IsEquiv L') :
    IsEquiv (L ≫ L') := by
  obtain ⟨M, ⟨a⟩, ⟨b⟩⟩ := h
  obtain ⟨M', ⟨a'⟩, ⟨b'⟩⟩ := h'
  exact ⟨M' ≫ M, ⟨whiskerLeft L (whiskerRight a' M) ≫ a⟩, ⟨whiskerLeft M' (whiskerRight b L') ≫ b'⟩⟩

theorem eq_of_index_proj_comp {j : Fin X.1} {m : single (X.2 j) ⟶ Z} {i : Fin X.1} {l : Fin Z.1}
    (h : Hom.index (Hom.proj X j ≫ m) i = some l) : i = j := by
  by_contra hij
  rw [Hom.index_comp, Hom.index_proj_of_ne X hij] at h
  exact (Option.some_ne_none _ h.symm).elim

theorem isEquiv_of_proj_of {n : ℕ} {C D : Fin n → Pr.{w, w, w+1} k} {L : of C ⟶ of D}
    (h : ∀ j, ∃ h : single (C j) ⟶ single (D j),
      L ≫ Hom.proj (of D) j = Hom.proj (of C) j ≫ h ∧ IsEquiv h) : IsEquiv L := by
  choose h hL m hm using h
  let M : of D ⟶ of C := Hom.tuple (fun j => Hom.proj (of D) j ≫ m j)
    fun i j j' h h' => (eq_of_index_proj_comp h).symm.trans (eq_of_index_proj_comp h')
  have hM : ∀ j, M ≫ Hom.proj (of C) j = Hom.proj (of D) j ≫ m j := Hom.tuple_comp_proj _
  refine ⟨M, ⟨cellOfProj fun j => ?_⟩, ⟨cellOfProj fun j => ?_⟩⟩
  · have e : (L ≫ M) ≫ Hom.proj (of C) j = Hom.proj (of C) j ≫ h j ≫ m j := by
      rw [Category.assoc, hM, ← Category.assoc, hL, Category.assoc]
    exact eqToHom e ≫ whiskerLeft _ (hm j).1.some ≫
      eqToHom ((Category.comp_id _).trans (Category.id_comp _).symm)
  · have e : (M ≫ L) ≫ Hom.proj (of D) j = Hom.proj (of D) j ≫ m j ≫ h j := by
      rw [Category.assoc, hL, ← Category.assoc, hM, Category.assoc]
    exact eqToHom e ≫ whiskerLeft _ (hm j).2.some ≫
      eqToHom ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A morphism of families that is an equivalence on each member is an equivalence. -/
theorem isEquiv_of_proj {L : X ⟶ Y} (hXY : X.1 = Y.1)
    (h : ∀ j, ∃ h : single (X.2 (Fin.cast hXY.symm j)) ⟶ single (Y.2 j),
      L ≫ Hom.proj Y j = Hom.proj X (Fin.cast hXY.symm j) ≫ h ∧ IsEquiv h) : IsEquiv L := by
  obtain ⟨n, C⟩ := X
  obtain ⟨n', D⟩ := Y
  obtain rfl : n = n' := hXY
  exact isEquiv_of_proj_of h

end Fam

end PrTensor.PrOp

end
