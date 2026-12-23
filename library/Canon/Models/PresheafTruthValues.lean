/-
Maps to the ∞-category of spaces with values a truth value.
-/
import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.Quasicategory.PointComma
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Models.FinalPoint.Empty
import Canon.Models.FinalPoint.LastExtend

/-!
# Truth values in the ∞-category of spaces

The point and the empty space are the truth values of `S`: there is at most one map into either.
Hence a map `f : A ⟶ S` and a predicate `φ` on the vertices of `A`, monotone along edges and true
where `f` is not empty, give a homotopy from `f` to the map with value the point where `φ` holds
and the empty space elsewhere (`SSet.TruthValues.exists_tail`). Applied to cocones, a colimit of
presheaves has an empty value wherever such a `φ` fails for all the presheaves of the diagram
(`SSet.TruthValues.isEmpty_valueAt_coconeApex`).
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  SimplicialCategory EnrichedCategory EnrichedOrdinaryCategory Opposite

noncomputable section

namespace SSet.TruthValues

open Classical in
/-- The Kan complex of a truth value: the point or the empty space. -/
def truthKan (φ : Prop) : Kan.{u} := if φ then ptK.{u} else emptyK.{u}

/-- The Kan complex of a true value is the point. -/
theorem truthKan_of {φ : Prop} (h : φ) : truthKan.{u} φ = ptK.{u} := by
  classical exact if_pos h

/-- The Kan complex of a false value is empty. -/
theorem truthKan_of_not {φ : Prop} (h : ¬ φ) : truthKan.{u} φ = emptyK.{u} := by
  classical exact if_neg h

/-- Two maps into the maps to a truth value agree. -/
theorem hom_ext_of_eq_truthKan {A : SSet.{u}} {X Y : Kan.{u}} {φ : Prop}
    (hY : Y = truthKan.{u} φ) (f g : A ⟶ sHom X Y) : f = g := by
  by_cases h : φ
  · exact hom_ext_of_eq_ptK (hY.trans (truthKan_of h)) f g
  · obtain rfl : Y = emptyK.{u} := hY.trans (truthKan_of_not h)
    ext n a
    refine Functor.functorHom_ext fun _ _ => ?_
    ext y
    exact Subsingleton.elim (α := PEmpty.{u + 1}) _ _

/-- The map out of a Kan complex without vertices. -/
def emptyElimHom (X Y : Kan.{u}) (h : IsEmpty (X.obj _⦋0⦌)) : X ⟶ Y :=
  ObjectProperty.homMk
    { app := fun n => ↾fun x =>
        h.elim (X.obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)
      naturality := fun _ _ _ => by
        ext x
        exact h.elim (X.obj.map (SimplexCategory.const ⦋0⦌ _ 0).op x) }

/-- There is a map to a truth value that is false only when the source is empty. -/
theorem exists_hom_truthKan (X Y : Kan.{u}) {φ : Prop} (hY : Y = truthKan.{u} φ)
    (h : ¬ φ → IsEmpty (X.obj _⦋0⦌)) : Nonempty (𝟙_ SSet.{u} ⟶ (X ⟶[SSet.{u}] Y)) := by
  by_cases hφ : φ
  · exact ⟨toPtVertex X Y (hY.trans (truthKan_of hφ))⟩
  · exact ⟨eHomEquiv SSet (emptyElimHom X Y (h hφ))⟩

variable {A : SSet.{u + 1}}

/-- The `i`-th vertex of a simplex. -/
abbrev vtx {n : ℕ} (x : A _⦋n⦌) (i : Fin (n + 1)) : A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x

/-- The `i`-th coordinate of a simplex of `Δ¹`. -/
def tVal {n : ℕ} (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌) (i : Fin (n + 1)) : Fin 2 :=
  (stdSimplex.objEquiv t).toOrderHom i

/-- The coordinates of a simplex of `Δ¹` increase. -/
theorem tVal_mono {n : ℕ} (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j)
    (hj : tVal t j = 0) : tVal t i = 0 :=
  le_antisymm (((stdSimplex.objEquiv t).toOrderHom.monotone h).trans_eq hj) (Fin.zero_le _)

/-- The vertices of a simplex increase along its edges. -/
theorem pred_vtx_mono {φ : A _⦋0⦌ → Prop}
    (hφ : ∀ e : A _⦋1⦌, φ (A.δ 1 e) → φ (A.δ 0 e)) {n : ℕ} (x : A _⦋n⦌) {i j : Fin (n + 1)}
    (h : i ≤ j) (hi : φ (vtx x i)) : φ (vtx x j) := by
  let e : A _⦋1⦌ := A.map (SimplexCategory.mkOfLe i j h).op x
  have h1 : A.δ 1 e = vtx x i := by
    rw [SimplicialObject.δ_def]
    exact (Functor.map_comp_apply A (SimplexCategory.mkOfLe i j h).op
      (SimplexCategory.δ 1).op x).symm.trans
      (congrArg (fun g : ⦋0⦌ ⟶ ⦋n⦌ => A.map g.op x)
        (SimplexCategory.Hom.ext_zero_left
          (SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe i j h)
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) rfl))
  have h0 : A.δ 0 e = vtx x j := by
    rw [SimplicialObject.δ_def]
    exact (Functor.map_comp_apply A (SimplexCategory.mkOfLe i j h).op
      (SimplexCategory.δ 0).op x).symm.trans
      (congrArg (fun g : ⦋0⦌ ⟶ ⦋n⦌ => A.map g.op x)
        (SimplexCategory.Hom.ext_zero_left
          (SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe i j h)
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) rfl))
  exact h0 ▸ hφ e (h1.symm ▸ hi)

/-- Two ways to correct the target of an arrow along equalities agree. -/
theorem comp_eqToHom_eqToHom {W X Y Y' Z : SSet.{u}} (a : W ⟶ X) (p : X = Y) (q : Y = Z)
    (r : X = Y') (s : Y' = Z) : (a ≫ eqToHom p) ≫ eqToHom q = (a ≫ eqToHom r) ≫ eqToHom s := by
  subst p q r
  simp

/-- Correcting the target of an arrow forth and back changes nothing. -/
theorem comp_eqToHom_eqToHom_self {W X Y : SSet.{u}} (a : W ⟶ X) (p : X = Y) (q : Y = X) :
    (a ≫ eqToHom p) ≫ eqToHom q = a := by
  subst p
  simp

variable (f : A ⟶ Spc.{u}) (φ : A _⦋0⦌ → Prop)

/-- The objects of the tail extension: `f` at the end `0`, the truth value of `φ` at the end
`1`. -/
def tailObj {n : ℕ} (x : A _⦋n⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌)
    (i : SimplicialThickening (ULift.{u} (Fin (n + 1)))) : Kan.{u} :=
  if tVal t i.as.down = 0 then (f.app _ x).obj i else truthKan.{u} (φ (vtx x i.as.down))

/-- The tail extension at the end `0`. -/
theorem tailObj_of_zero {n : ℕ} (x : A _⦋n⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌)
    {i : SimplicialThickening (ULift.{u} (Fin (n + 1)))} (hi : tVal t i.as.down = 0) :
    tailObj f φ x t i = (f.app _ x).obj i :=
  if_pos hi

/-- The tail extension at the end `1`. -/
theorem tailObj_of_ne {n : ℕ} (x : A _⦋n⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌)
    {i : SimplicialThickening (ULift.{u} (Fin (n + 1)))} (hi : ¬ tVal t i.as.down = 0) :
    tailObj f φ x t i = truthKan.{u} (φ (vtx x i.as.down)) :=
  if_neg hi

variable (hφ : ∀ e : A _⦋1⦌, φ (A.δ 1 e) → φ (A.δ 0 e))
  (hf : ∀ a : A _⦋0⦌, ¬ φ a → IsEmpty (((f.app _ a).obj ⟨⟨0⟩⟩).obj _⦋0⦌))

include hφ hf in
/-- The vertex of maps from an earlier object of the tail extension to a later one at the end
`1`. -/
theorem exists_tailVertex {n : ℕ} (x : A _⦋n⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌)
    {i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))} (hij : i.as.down ≤ j.as.down)
    (hj : ¬ tVal t j.as.down = 0) :
    Nonempty (𝟙_ SSet.{u} ⟶ (tailObj f φ x t i ⟶[SSet.{u}] tailObj f φ x t j)) := by
  refine exists_hom_truthKan _ _ (tailObj_of_ne f φ x t hj) fun hn => ?_
  have hni : ¬ φ (vtx x i.as.down) := fun h => hn (pred_vtx_mono hφ x hij h)
  by_cases hi : tVal t i.as.down = 0
  · rw [tailObj_of_zero f φ x t hi]
    have hv : (f.app _ (vtx x i.as.down)).obj ⟨⟨0⟩⟩ = (f.app _ x).obj i := by
      rw [NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down).op x]
      rfl
    exact hv ▸ hf _ hni
  · rw [tailObj_of_ne f φ x t hi, truthKan_of_not hni]
    exact inferInstanceAs (IsEmpty PEmpty)

/-- The hom components of the tail extension. -/
def tailMap {n : ℕ} (x : A _⦋n⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌)
    (i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
    (i ⟶[SSet.{u}] j) ⟶ (tailObj f φ x t i ⟶[SSet.{u}] tailObj f φ x t j) :=
  if hij : i.as.down ≤ j.as.down then
    if hj : tVal t j.as.down = 0 then
      (f.app _ x).map i j ≫ eqToHom (by
        rw [tailObj_of_zero f φ x t (tVal_mono t hij hj), tailObj_of_zero f φ x t hj])
    else toUnit _ ≫ (exists_tailVertex f φ hφ hf x t hij hj).some
  else emptyMap i j (show j.as.down < i.as.down from not_le.1 hij) _

/-- The tail extension of a simplex. -/
def tail {n : ℕ} (x : A _⦋n⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌) : Spc.{u} _⦋n⦌ where
  obj := tailObj f φ x t
  map := tailMap f φ hφ hf x t
  map_id i := by
    by_cases hi : tVal t i.as.down = 0
    · rw [tailMap, dif_pos le_rfl, dif_pos hi, ← Category.assoc, (f.app _ x).map_id]
      exact eId_eqToHom (tailObj_of_zero f φ x t hi).symm
    · exact hom_ext_of_eq_truthKan (tailObj_of_ne f φ x t hi) _ _
  map_comp i j l := by
    by_cases hl : tVal t l.as.down = 0
    · by_cases hjl : j.as.down ≤ l.as.down
      · by_cases hij : i.as.down ≤ j.as.down
        · have hj := tVal_mono t hjl hl
          have hi := tVal_mono t hij hj
          rw [tailMap, dif_pos (hij.trans hjl), dif_pos hl, tailMap, dif_pos hij, dif_pos hj,
            tailMap, dif_pos hjl, dif_pos hl, ← tensorHom_comp_tensorHom, Category.assoc,
            eComp_eqToHom (tailObj_of_zero f φ x t hi).symm (tailObj_of_zero f φ x t hj).symm
              (tailObj_of_zero f φ x t hl).symm, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ eqToHom _) ((f.app _ x).map_comp i j l)
        · ext k ⟨a, b⟩
          exact absurd (SimplicialThickening.Path.le
            ((show ComposableArrows (i ⟶ j) _ from a).obj 0)) hij
      · ext k ⟨a, b⟩
        exact absurd (SimplicialThickening.Path.le
          ((show ComposableArrows (j ⟶ l) _ from b).obj 0)) hjl
    · exact hom_ext_of_eq_truthKan (tailObj_of_ne f φ x t hl) _ _

/-- The hom components of the tail extension at the end `0`. -/
theorem tailMap_of_zero {n : ℕ} (x : A _⦋n⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋n⦌)
    {i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))} (hij : i.as.down ≤ j.as.down)
    (hj : tVal t j.as.down = 0) : tailMap f φ hφ hf x t i j =
      (f.app _ x).map i j ≫ eqToHom (by
        rw [tailObj_of_zero f φ x t (tVal_mono t hij hj), tailObj_of_zero f φ x t hj]) := by
  rw [tailMap, dif_pos hij, dif_pos hj]

/-- The homotopy of the tail extension. -/
def tailHomotopy : A ⊗ Δ[1] ⟶ Spc.{u} where
  app n := ↾fun z => tail f φ hφ hf (n := n.unop.len) z.1 z.2
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ ⟨θ⟩
    ext ⟨x, t⟩
    have hx : f.app (op ⦋m⦌) (A.map θ.op x) = Spc.{u}.map θ.op (f.app (op ⦋n⦌) x) :=
      NatTrans.naturality_apply f θ.op x
    have hvtx : ∀ i : Fin (m + 1), vtx (A.map θ.op x) i = vtx x (θ.toOrderHom i) := fun i =>
      (Functor.map_comp_apply A _ _ x).symm.trans
        (congrArg (fun g : ⦋0⦌ ⟶ ⦋n⦌ => A.map g.op x)
          (SimplexCategory.Hom.ext_zero_left _ _ rfl))
    refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
    · change tailObj f φ (A.map θ.op x) ((Δ[1] : SSet.{u + 1}).map θ.op t) i =
        tailObj f φ x t ((SimplicialThickening.functor θ.toOrderHom.uliftMap).obj i)
      by_cases hi : tVal t (θ.toOrderHom i.as.down) = 0
      · rw [tailObj_of_zero f φ _ _ (show tVal ((Δ[1] : SSet.{u + 1}).map θ.op t) i.as.down = 0
          from hi), tailObj_of_zero f φ _ _ hi, hx]
        rfl
      · rw [tailObj_of_ne f φ _ _
          (show ¬ tVal ((Δ[1] : SSet.{u + 1}).map θ.op t) i.as.down = 0 from hi),
          tailObj_of_ne f φ _ _ hi, hvtx]
        rfl
    · change tailMap f φ hφ hf (A.map θ.op x) ((Δ[1] : SSet.{u + 1}).map θ.op t) i j ≫ _ =
        (SimplicialThickening.functor θ.toOrderHom.uliftMap).map i j ≫
          tailMap f φ hφ hf x t _ _
      by_cases hij : i.as.down ≤ j.as.down
      · have hij' : θ.toOrderHom i.as.down ≤ θ.toOrderHom j.as.down :=
          θ.toOrderHom.monotone hij
        by_cases hj : tVal t (θ.toOrderHom j.as.down) = 0
        · rw [tailMap, dif_pos hij,
            dif_pos (show tVal ((Δ[1] : SSet.{u + 1}).map θ.op t) j.as.down = 0 from hj)]
          conv_rhs =>
            rw [tailMap, dif_pos (show ((SimplicialThickening.functor
                θ.toOrderHom.uliftMap).obj i).as.down ≤ ((SimplicialThickening.functor
                θ.toOrderHom.uliftMap).obj j).as.down from hij'),
              dif_pos (show tVal t ((SimplicialThickening.functor
                θ.toOrderHom.uliftMap).obj j).as.down = 0 from hj)]
          have h := EnrichedFunctor.map_eqToHom_of_eq hx i j
          change _ = (SimplicialThickening.functor θ.toOrderHom.uliftMap).map i j ≫
            (f.app (op ⦋n⦌) x).map _ _ at h
          rw [← Category.assoc, ← h]
          exact comp_eqToHom_eqToHom _ _ _ _ _
        · exact hom_ext_of_eq_truthKan (tailObj_of_ne f φ x t hj) _ _
      · exact hom_ext_of_lt i j (show j.as < i.as from not_le.1 hij) _ _

/-- The tail extension starts at `f`. -/
theorem ι₀_tailHomotopy : ι₀ ≫ tailHomotopy f φ hφ hf = f := by
  ext ⟨⟨n⟩⟩ x
  refine EnrichedFunctor.ext _ (fun i =>
    tailObj_of_zero f φ x ((ι₀ : A ⟶ A ⊗ Δ[1]).app (op ⦋n⦌) x).2 rfl) fun i j => ?_
  by_cases hij : i.as.down ≤ j.as.down
  · refine (congrArg (· ≫ _)
      (tailMap_of_zero f φ hφ hf x ((ι₀ : A ⟶ A ⊗ Δ[1]).app (op ⦋n⦌) x).2 hij rfl)).trans ?_
    exact comp_eqToHom_eqToHom_self _ _ _
  · exact hom_ext_of_lt i j (show j.as < i.as from not_le.1 hij) _ _

/-- The tail extension ends at the truth values of `φ`. -/
theorem ι₁_tailHomotopy_obj (a : A _⦋0⦌) :
    ((ι₁ ≫ tailHomotopy f φ hφ hf).app _ a).obj ⟨⟨0⟩⟩ = truthKan.{u} (φ a) :=
  (tailObj_of_ne f φ (n := 0) a
    ((ι₁ : A ⟶ A ⊗ Δ[1]).app (op ⦋0⦌) a).2 (i := ⟨⟨0⟩⟩)
    (by decide : ¬ (1 : Fin 2) = 0)).trans
    (congrArg (fun b => truthKan.{u} (φ b)) (by
      rw [vtx, show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from
        SimplexCategory.Hom.ext_zero_left _ _ rfl, op_id, A.map_id]
      rfl))

include hφ hf in
/-- **Tail extension**: a homotopy from `f` to a map with the truth values of `φ`. -/
theorem exists_tail : ∃ H : A ⊗ Δ[1] ⟶ Spc.{u}, ι₀ ≫ H = f ∧
    ∀ a : A _⦋0⦌, ((ι₁ ≫ H).app _ a).obj ⟨⟨0⟩⟩ = truthKan.{u} (φ a) :=
  ⟨tailHomotopy f φ hφ hf, ι₀_tailHomotopy f φ hφ hf, ι₁_tailHomotopy_obj f φ hφ hf⟩

/-- A map to `S` with truth values on the vertices is determined by them. -/
theorem hom_eq_of_truthKan {B : SSet.{u + 1}} {g g' : B ⟶ Spc.{u}} (ψ : B _⦋0⦌ → Prop)
    (hg : ∀ b : B _⦋0⦌, (g.app _ b).obj ⟨⟨0⟩⟩ = truthKan.{u} (ψ b))
    (hg' : ∀ b : B _⦋0⦌, (g'.app _ b).obj ⟨⟨0⟩⟩ = truthKan.{u} (ψ b)) : g = g' := by
  ext ⟨⟨n⟩⟩ x
  have hobj : ∀ g : B ⟶ Spc.{u}, (∀ b : B _⦋0⦌, (g.app _ b).obj ⟨⟨0⟩⟩ = truthKan.{u} (ψ b)) →
      ∀ i : SimplicialThickening (ULift.{u} (Fin (n + 1))),
        (g.app (op ⦋n⦌) x).obj i = truthKan.{u} (ψ (vtx x i.as.down)) := fun g hg i => by
    rw [← hg (vtx x i.as.down),
      NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down).op x]
    rfl
  exact EnrichedFunctor.ext _ (fun i => (hobj g hg i).trans (hobj g' hg' i).symm)
    fun i j => hom_ext_of_eq_truthKan (hobj g' hg' j) _ _

/-- A colimit of presheaves has empty values where a predicate, monotone along the edges of
`Cᵒᵖ`, fails at which all presheaves of the diagram have empty values. -/
theorem isEmpty_valueAt_coconeApex {C K : SSet.{u + 1}} {p : K ⟶ presheaves.{u} C}
    {c : (coconeSpace p) _⦋0⦌} (hc : IsColimitCocone c) (ψ : C.op _⦋0⦌ → Prop)
    (hψ : ∀ e : C.op _⦋1⦌, ψ (C.op.δ 1 e) → ψ (C.op.δ 0 e))
    (hp : ∀ (k : K _⦋0⦌) (a : C.op _⦋0⦌), ¬ ψ a →
      IsEmpty ((kanValueAt (p.app _ k) a) _⦋0⦌))
    (a : C.op _⦋0⦌) (ha : ¬ ψ a) : IsEmpty ((kanValueAt (coconeApex c) a) _⦋0⦌) := by
  obtain ⟨H₀, -, hH₀⟩ := exists_tail (const emptyV.{u} : C.op ⟶ Spc.{u}) ψ hψ fun b _ => by
    rw [const_app_vertex]
    exact inferInstanceAs (IsEmpty PEmpty)
  obtain ⟨H, hH0, hH1⟩ := exists_tail (uncurry p) (fun z : (C.op ⊗ K) _⦋0⦌ => ψ z.1)
    (fun e h => hψ e.1 h) fun z hz => by
      have := hp z.2 z.1 hz
      rw [kanValueAt_eq, PointComma.homOfVertex_app_eq_evalPair] at this
      exact this
  have hχ : ι₁ ≫ H = fst C.op K ≫ (ι₁ ≫ H₀) :=
    hom_eq_of_truthKan (fun z => ψ z.1) hH1 fun z => hH₀ z.1
  let h : K ⊗ Δ[1] ⟶ presheaves.{u} C := curry ((α_ C.op K Δ[1]).inv ≫ H)
  have h0 : ι₀ ≫ h = p := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H)
      (show C.op ◁ (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (α_ C.op K Δ[1]).inv = ι₀ by ext n x <;> rfl))).trans
      hH0
  have h1 : ι₁ ≫ h = const (diagramVertex (ι₁ ≫ H₀)) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have e : C.op ◁ (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ (α_ C.op K Δ[1]).inv = ι₁ := by
      ext n x <;> rfl
    refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H) e))).trans (hχ.trans ?_)
    refine hom_eq_of_truthKan (fun z => ψ z.1) (fun z => hH₀ z.1) fun z => ?_
    refine Eq.trans ?_ (hH₀ z.1)
    exact congrArg (fun Y : Spc.{u} _⦋0⦌ => Y.obj ⟨⟨0⟩⟩)
      ((PointComma.uncurry_app_pair _ z.1 z.2).trans
        ((congrArg (PointComma.evalPair z.1) (const_app_vertex _ z.2)).trans
          ((PointComma.homOfVertex_app_eq_evalPair _ _).symm.trans
            (congrArg (fun f : C.op ⟶ Spc.{u} => f.app (op ⦋0⦌) z.1)
              (homOfVertex_diagramVertex_eq _)))))
  obtain ⟨c', -, hc'⟩ := exists_coconeCylinder_eq h _ h0 h1
  obtain ⟨e⟩ := IsHomInitial.nonempty_edge hc c'
  have e' := (e.map (pullback.snd _ _ : coconeSpace p ⟶ presheaves.{u} C)).map
    (evalAt kanComplexNerve.{u} a)
  obtain ⟨g⟩ := nonempty_hom_of_arrow (yonedaEquiv.symm e'.edge)
  rw [yonedaEquiv_symm_app_vertex_zero, yonedaEquiv_symm_app_vertex_one, e'.src_eq,
    e'.tgt_eq] at g
  refine ⟨fun x => ?_⟩
  have y := g.app _ x
  change ((kanValueAt (coconeApex c') a) _⦋0⦌) at y
  exact PEmpty.elim (cast (congrArg (fun Y : SSet.{u} => Y _⦋0⦌)
    (((congrArg (fun G => kanValueAt G a) hc').trans (kanValueAt_diagramVertex _ _)).trans
      (congrArg (fun Y : Kan.{u} => Y.obj) ((hH₀ a).trans (truthKan_of_not ha))))) y)

end SSet.TruthValues
