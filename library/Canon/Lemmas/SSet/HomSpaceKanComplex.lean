import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.SSet.EdgeExtension.Basic
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Mapping spaces of quasicategories are Kan complexes

A map `Z ⟶ Map(x, y)` is a map `Δ¹ ⊗ Z ⟶ X` with constant ends, so extending it along `B ⊆ Z` is
extending a map on `(∂Δ¹ ⊗ Z) ∪ (Δ¹ ⊗ B)`. For an inner horn the inclusion is inner anodyne, so
`Map(x, y)` is a quasicategory. For the square `Δ¹ ⊗ Δ¹` with the side at the end `1` and the two
adjacent sides given, the extension exists because the ends are degenerate, hence invertible,
edges: every edge of `Map(x, y)` has a right inverse up to homotopy, so it is invertible, and
horns of first and last index have fillers.

## Main results

* `SSet.quasicategory_homSpace`: mapping spaces of a quasicategory are quasicategories.
* `SSet.kanComplex_homSpace_of_quasicategory`: they are Kan complexes.
-/

universe u

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra modelCategoryQuillen

namespace HomSpaceKan

variable {X : SSet.{u}} {x y : X _⦋0⦌}

/-- The map on `∂Δ[1] ⊗ Z` that is `f₀` over the vertex `0` and `f₁` over the vertex `1`. -/
def ends {Z : SSet.{u}} (f₀ f₁ : Z ⟶ X) : (∂Δ[1] : SSet.{u}) ⊗ Z ⟶ X where
  app m := ↾fun w => if stdSimplex.asOrderHom w.1.1 0 = 0 then f₀.app m w.2 else f₁.app m w.2
  naturality m m' θ := by
    ext ⟨t, z⟩
    have hconst : ∀ l, stdSimplex.asOrderHom t.1 l = stdSimplex.asOrderHom t.1 0 := fun l => by
      by_contra h
      exact t.2 fun i => by
        rcases (show i = stdSimplex.asOrderHom t.1 l ∨ i = stdSimplex.asOrderHom t.1 0 by omega)
          with h' | h'
        exacts [⟨l, h'.symm⟩, ⟨0, h'.symm⟩]
    change (if stdSimplex.asOrderHom t.1 (θ.unop.toOrderHom 0) = 0 then
      f₀.app m' (Z.map θ z) else f₁.app m' (Z.map θ z)) =
        X.map θ (if stdSimplex.asOrderHom t.1 0 = 0 then f₀.app m z else f₁.app m z)
    rw [hconst, NatTrans.naturality_apply, NatTrans.naturality_apply]
    split_ifs <;> rfl

/-- A vertex of `∂Δ[1]` as a subcomplex is one of the two ends. -/
theorem exists_boundary_eq {m : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{u}).obj m) :
    ∃ i : Fin 2, ∀ l, stdSimplex.asOrderHom t.1 l = i := by
  refine ⟨stdSimplex.asOrderHom t.1 0, fun l => ?_⟩
  by_contra h
  exact t.2 fun i => by
    rcases (show i = stdSimplex.asOrderHom t.1 l ∨ i = stdSimplex.asOrderHom t.1 0 by omega)
      with h' | h'
    exacts [⟨l, h'.symm⟩, ⟨0, h'.symm⟩]

/-- A simplex of `Δ[1]` whose vertices are all `i` is the value of the constant map at `i`. -/
theorem eq_const_app {W : SSet.{u}} {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m)
    (i : Fin 2) (h : ∀ l, stdSimplex.asOrderHom t l = i) (w : W.obj m) :
    t = (const (stdSimplex.obj₀Equiv.symm i) : W ⟶ Δ[1]).app m w :=
  stdSimplex.ext _ _ fun l => h l

variable {Z : SSet.{u}} (B : Z.Subcomplex)

/-- A map `B ⟶ Map(x, y)` as a map on `(∂Δ[1] ⊗ Z) ∪ (Δ[1] ⊗ B)`. -/
noncomputable def withEnds (k : (B : SSet.{u}) ⟶ homSpace X x y) :
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd B : SSet.{u}) ⟶ X :=
  (Subcomplex.unionProd.isPushout _ B).desc (homSpaceCylinder k) (ends (const x) (const y)) (by
    ext m ⟨t, b⟩
    obtain ⟨i, hi⟩ := exists_boundary_eq t
    change (homSpaceCylinder k).app m (t.1, b) =
      if stdSimplex.asOrderHom t.1 0 = 0 then (const x : Z ⟶ X).app m b.1
      else (const y : Z ⟶ X).app m b.1
    fin_cases i
    · refine Eq.trans ?_ (if_pos (hi 0)).symm
      exact (congrArg (fun z => (homSpaceCylinder k).app m (z, b)) (eq_const_app t.1 0 hi b)).trans
        (congrArg (fun φ => φ.app m b) (lift_const_zero_homSpaceCylinder k))
    · refine Eq.trans ?_ (if_neg fun h => absurd ((hi 0).symm.trans h) (by decide)).symm
      exact (congrArg (fun z => (homSpaceCylinder k).app m (z, b)) (eq_const_app t.1 1 hi b)).trans
        (congrArg (fun φ => φ.app m b) (lift_const_one_homSpaceCylinder k)))

/-- An extension of `withEnds B k` over `Δ[1] ⊗ Z` gives an extension of `k` over `Z`. -/
theorem exists_extension_of_extension (k : (B : SSet.{u}) ⟶ homSpace X x y) (Φ : Δ[1] ⊗ Z ⟶ X)
    (hΦ : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd B).ι ≫ Φ = withEnds B k) :
    ∃ l : Z ⟶ homSpace X x y, B.ι ≫ l = k := by
  have hι : Δ[1] ◁ B.ι ≫ Φ = homSpaceCylinder k := by
    rw [← Subcomplex.unionProd.ι₁_ι_assoc, hΦ]
    exact IsPushout.inl_desc _ _ _ _
  have hend : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Z ≫ Φ = ends (const x) (const y) := by
    rw [← Subcomplex.unionProd.ι₂_ι_assoc, hΦ]
    exact IsPushout.inr_desc _ _ _ _
  have he : ∀ i : Fin 2, ∀ (m : SimplexCategoryᵒᵖ) (z : Z.obj m),
      Φ.app m ((const (stdSimplex.obj₀Equiv.symm i) : Z ⟶ Δ[1]).app m z, z) =
        if i = 0 then (const x : Z ⟶ X).app m z else (const y : Z ⟶ X).app m z := fun i m z =>
    congrArg (fun φ => φ.app m ((⟨(const (stdSimplex.obj₀Equiv.symm i) : Z ⟶ Δ[1]).app m z,
      fun h => by
        obtain ⟨l, hl⟩ := h (1 - i)
        exact absurd (show i = 1 - i from hl) (by omega)⟩ : (∂Δ[1] : SSet.{u}).obj m), z)) hend
  obtain ⟨l, hl⟩ := exists_homSpaceCylinder_eq (x := x) (y := y) Φ
    (by ext m z; exact (he 0 m z).trans (if_pos rfl))
    (by ext m z; exact (he 1 m z).trans (if_neg (by decide)))
  exact ⟨l, homSpaceCylinder_injective (by rw [homSpaceCylinder_comp, hl, hι])⟩

end HomSpaceKan

open HomSpaceKan

variable {X : SSet.{u}}

/-- The mapping spaces of a quasicategory are quasicategories. -/
theorem quasicategory_homSpace [Quasicategory X] (x y : X _⦋0⦌) :
    Quasicategory (homSpace X x y) where
  hornFilling' n i σ h₀ hn := by
    have hq := (innerFibration_iff _).1 ((quasicategory_iff_innerFibration X).1 inferInstance)
    have := innerAnodyneExtensions_unionProd_ι (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) Λ[n + 2, i]
      (innerAnodyneExtensions.horn_ι h₀ hn) _ hq
    have sq : CommSq (withEnds Λ[n + 2, i] σ)
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd Λ[n + 2, i]).ι (terminal.from X)
        (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    obtain ⟨l, hl⟩ := exists_extension_of_extension _ σ sq.lift sq.fac_left
    exact ⟨l, hl.symm⟩

namespace HomSpaceKan

variable [Quasicategory X] {x y : X _⦋0⦌}

/-- The coordinates `(r, (s, t)) ↦ (s, (r, t))` of a cube. -/
noncomputable def swap : (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}) ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- In `Map(x, y)` a square is filled when its side at the end `1` of the first coordinate and
the two sides at the ends of the second coordinate are given. -/
theorem exists_square (k : (Subcomplex.unionProd Λ[1, 1]
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ homSpace X x y) :
    ∃ l : Δ[1] ⊗ Δ[1] ⟶ homSpace X x y,
      (Subcomplex.unionProd Λ[1, 1] (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι ≫ l = k := by
  let bd : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let B := Subcomplex.unionProd Λ[1, 1] bd
  let A := bd.unionProd bd
  let V := Subcomplex.unionProd Λ[1, 1] A
  let U := bd.unionProd B
  have hVU : ∀ {m} (w : (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}).obj m), w ∈ V.obj m →
      swap.app m w ∈ U.obj m := by
    rintro m ⟨s, r, t⟩ h
    rcases (Subcomplex.mem_unionProd_iff Λ[1, 1] A _).1 h with h | h
    · rcases (Subcomplex.mem_unionProd_iff bd bd _).1 h with h | h
      · exact (Subcomplex.mem_unionProd_iff bd B _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ bd _).2 (Or.inl h)))
      · exact (Subcomplex.mem_unionProd_iff bd B _).2 (Or.inr h)
    · exact (Subcomplex.mem_unionProd_iff bd B _).2
        (Or.inl ((Subcomplex.mem_unionProd_iff _ bd _).2 (Or.inr h)))
  let p : (V : SSet.{u}) ⟶ U := Subcomplex.lift (V.ι ≫ swap) (by
    rintro m _ ⟨w, rfl⟩
    exact hVU _ w.2)
  obtain ⟨Φ, hΦ⟩ := EdgeExtension.exists_extension (A := A) (fun w =>
      (Subcomplex.mem_unionProd_iff _ _ w).2 (Or.inl fun h => by
        obtain ⟨l, hl⟩ := h 0
        obtain ⟨l', hl'⟩ := h 1
        rw [Subsingleton.elim (α := Fin 1) l l', hl'] at hl
        exact absurd hl (by decide)))
    (p ≫ withEnds B k) (fun n b _ hb w hw₀ hw₁ hw₂ => by
      have hlast : stdSimplex.asOrderHom b.1 (Fin.last (n + 1)) = 1 := by
        by_contra h
        refine hb ((Subcomplex.mem_unionProd_iff _ _ b).2 (Or.inr fun hs => ?_))
        obtain ⟨l, hl⟩ := hs 1
        exact h (le_antisymm (Fin.le_last _)
          (hl ▸ (stdSimplex.asOrderHom b.1).monotone (Fin.le_last l)))
      have hr : ∀ l, stdSimplex.asOrderHom w.1.2.1 l = 1 := fun l => by
        rw [hw₂]
        exact hlast
      have hrb : w.1.2.1 ∈ bd.obj (op ⦋1⦌) := fun hs => by
        obtain ⟨l, hl⟩ := hs 0
        exact absurd ((hr l).symm.trans hl) (by decide)
      have hval : (p ≫ withEnds B k).app (op ⦋1⦌) w = (Edge.id y).edge := by
        have e : p.app (op ⦋1⦌) w = (Subcomplex.unionProd.ι₂ bd B).app (op ⦋1⦌)
            (⟨w.1.2.1, hrb⟩, (w.1.1, w.1.2.2)) := Subtype.ext rfl
        change (withEnds B k).app _ (p.app _ w) = _
        rw [e]
        change (Subcomplex.unionProd.ι₂ bd B ≫ withEnds B k).app (op ⦋1⦌) _ = _
        rw [withEnds, IsPushout.inr_desc]
        refine (if_neg ?_).trans ?_
        · rw [hr 0]
          decide
        · exact const_app_edge y _
      generalize (p ≫ withEnds B k).app (op ⦋1⦌) w = u at hval ⊢
      subst hval
      exact ⟨(Edge.InvStruct.invStructId y).ofEq rfl⟩)
  refine exists_extension_of_extension B k (swap ≫ Φ) ?_
  ext m ⟨⟨r, s, t⟩, hw⟩
  have hV : (s, (r, t)) ∈ V.obj m := by
    rcases (Subcomplex.mem_unionProd_iff bd B _).1 hw with h | h
    · rcases (Subcomplex.mem_unionProd_iff Λ[1, 1] bd _).1 h with h | h
      · exact (Subcomplex.mem_unionProd_iff Λ[1, 1] A _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff bd bd _).2 (Or.inl h)))
      · exact (Subcomplex.mem_unionProd_iff Λ[1, 1] A _).2 (Or.inr h)
    · exact (Subcomplex.mem_unionProd_iff Λ[1, 1] A _).2
        (Or.inl ((Subcomplex.mem_unionProd_iff bd bd _).2 (Or.inr h)))
  exact (congrArg (fun φ => φ.app m ⟨(s, (r, t)), hV⟩) hΦ).trans
    (congrArg ((withEnds B k).app m) (Subtype.ext rfl))

/-- An edge of the product of two intervals, given by its two coordinates. -/
def squareEdge (a₀ a₁ b₀ b₁ : Fin 2) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
  (stdSimplex.edge 1 a₀ a₁ ha, stdSimplex.edge 1 b₀ b₁ hb)

/-- Every edge of `Map(x, y)` has a right inverse up to homotopy. -/
theorem exists_homMk_comp_eq_id {a b : (homSpace X x y) _⦋0⦌} (e : Edge a b) :
    ∃ g : Edge b a, Truncated.HomotopyCategory.homMk g.toTruncated ≫
      Truncated.HomotopyCategory.homMk e.toTruncated = 𝟙 _ := by
  let bd : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let side : (Δ[1] : SSet.{u}) ⊗ (bd : SSet.{u}) ⟶ homSpace X x y :=
    (β_ _ _).hom ≫ ends (const b) (yonedaEquiv.symm e.edge)
  obtain ⟨l, hl⟩ := exists_square ((Subcomplex.unionProd.isPushout Λ[1, 1] bd).desc side
    (const b) (by
      ext m ⟨s, t⟩
      obtain ⟨i, hi⟩ := exists_boundary_eq t
      change (if stdSimplex.asOrderHom t.1 0 = 0 then (const b : Δ[1] ⟶ _).app m s.1
        else (yonedaEquiv.symm e.edge).app m s.1) =
          (const b : ((Λ[1, 1] : SSet.{u}) ⊗ Δ[1]) ⟶ _).app m (s, t.1)
      split_ifs
      · rfl
      · have hs : s.1 = (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app m
            s.1 := congrArg Subtype.val (InfinityCat.horn_one_one_eq s)
        rw [hs, show (const b : ((Λ[1, 1] : SSet.{u}) ⊗ Δ[1]) ⟶ _).app m (s, t.1) =
          (const b : (Δ[1] : SSet.{u}) ⟶ _).app m s.1 from rfl]
        exact congrArg (fun φ => φ.app m s.1) ((const_comp _ _).trans
          (congrArg const (Edge.yonedaEquiv_symm_app_one e)))))
  have h₁ : Subcomplex.unionProd.ι₁ Λ[1, 1] bd ≫ (Subcomplex.unionProd Λ[1, 1] bd).ι ≫ l = side := by
    rw [hl]
    exact IsPushout.inl_desc _ _ _ _
  have h₂ : Subcomplex.unionProd.ι₂ Λ[1, 1] bd ≫ (Subcomplex.unionProd Λ[1, 1] bd).ι ≫ l = const b := by
    rw [hl]
    exact IsPushout.inr_desc _ _ _ _
  let v : Fin 2 → Fin 2 → (homSpace X x y) _⦋0⦌ := fun i j =>
    l.app _ (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
  have hL : l.app _ (squareEdge 0 1 0 0 (by decide) le_rfl) = (Edge.id b).edge :=
    (congrArg (fun φ => φ.app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (by decide),
      (⟨stdSimplex.edge 1 0 0 le_rfl, fun h => by
        obtain ⟨l, hl⟩ := h 1
        fin_cases l <;> exact absurd hl (by decide)⟩ : (bd : SSet.{u}) _⦋1⦌))) h₁).trans
      (const_app_edge b (stdSimplex.edge 1 0 1 (by decide)))
  have hR : l.app _ (squareEdge 0 1 1 1 (by decide) le_rfl) = e.edge := by
    refine (congrArg (fun φ => φ.app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (by decide),
      (⟨stdSimplex.edge 1 1 1 le_rfl, fun h => by
        obtain ⟨l, hl⟩ := h 0
        fin_cases l <;> exact absurd hl (by decide)⟩ : (bd : SSet.{u}) _⦋1⦌))) h₁).trans ?_
    change (yonedaEquiv.symm e.edge).app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (by decide)) = e.edge
    rw [show stdSimplex.edge 1 0 1 (by decide) = yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) from
      stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl]
    exact yonedaEquiv_symm_app_id _
  have hT : l.app _ (squareEdge 1 1 0 1 le_rfl (by decide)) = (Edge.id b).edge :=
    (congrArg (fun φ => φ.app (op ⦋1⦌) ((⟨stdSimplex.edge 1 1 1 le_rfl, by
      rw [mem_horn_iff]
      intro h
      rcases (h ▸ Set.mem_univ 0 : (0 : Fin 2) ∈ _ ∪ ({1} : Set (Fin 2))) with ⟨l, hl⟩ | h'
      · fin_cases l <;> exact absurd hl (by decide)
      · exact absurd h' (by decide)⟩ : (Λ[1, 1] : SSet.{u}) _⦋1⦌),
      stdSimplex.edge 1 0 1 (by decide))) h₂).trans (const_app_edge b _)
  let E := fun a₀ a₁ b₀ b₁ ha hb => l.app (op ⦋1⦌) (squareEdge a₀ a₁ b₀ b₁ ha hb)
  have hsrc : ∀ a₀ a₁ b₀ b₁ ha hb,
      (homSpace X x y).δ 1 (E a₀ a₁ b₀ b₁ ha hb) = v a₀ b₀ := fun a₀ a₁ b₀ b₁ ha hb => by
    rw [← δ_naturality_apply]
    exact congrArg (l.app _) (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
  have htgt : ∀ a₀ a₁ b₀ b₁ ha hb,
      (homSpace X x y).δ 0 (E a₀ a₁ b₀ b₁ ha hb) = v a₁ b₁ := fun a₀ a₁ b₀ b₁ ha hb => by
    rw [← δ_naturality_apply]
    exact congrArg (l.app _) (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
  have v₀₀ : v 0 0 = b := (hsrc 0 1 0 0 (by decide) le_rfl).symm.trans
    ((congrArg _ hL).trans (Edge.id b).src_eq)
  have v₀₁ : v 0 1 = a := (hsrc 0 1 1 1 (by decide) le_rfl).symm.trans
    ((congrArg _ hR).trans e.src_eq)
  have v₁₁ : v 1 1 = b := (htgt 0 1 1 1 (by decide) le_rfl).symm.trans
    ((congrArg _ hR).trans e.tgt_eq)
  let g : Edge b a := Edge.mk (E 0 0 0 1 le_rfl (by decide))
    ((hsrc _ _ _ _ _ _).trans v₀₀) ((htgt _ _ _ _ _ _).trans v₀₁)
  let D : Edge b b := Edge.mk (E 0 1 0 1 (by decide) (by decide))
    ((hsrc _ _ _ _ _ _).trans v₀₀) ((htgt _ _ _ _ _ _).trans v₁₁)
  have face : ∀ (i : Fin 3) (p q : (Δ[1] : SSet.{u}) _⦋2⦌) (w : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌),
      ((Δ[1] : SSet.{u}).δ i p, (Δ[1] : SSet.{u}).δ i q) = w →
        (homSpace X x y).δ i (l.app _ (p, q)) = l.app _ w := fun i p q w h =>
    (δ_naturality_apply l i ((p, q) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌)).symm.trans
      (congrArg (l.app _) h)
  have P : Edge.CompStruct g e D := Edge.CompStruct.mk
    (l.app _ (stdSimplex.triangle (n := 1) 0 0 1 le_rfl (by decide),
      stdSimplex.triangle (n := 1) 0 1 1 (by decide) le_rfl))
    (face 2 _ _ _ (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
    ((face 0 _ _ _ (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))).trans hR)
    (face 1 _ _ _ (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
  have Q : Edge.CompStruct (Edge.id b) (Edge.id b) D := Edge.CompStruct.mk
    (l.app _ (stdSimplex.triangle (n := 1) 0 1 1 (by decide) le_rfl,
      stdSimplex.triangle (n := 1) 0 0 1 le_rfl (by decide)))
    ((face 2 _ _ _ (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))).trans hL)
    ((face 0 _ _ _ (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))).trans hT)
    (face 1 _ _ _ (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
  refine ⟨g, ?_⟩
  rw [Truncated.HomotopyCategory.homMk_comp_homMk P.toTruncated,
    ← Truncated.HomotopyCategory.homMk_comp_homMk Q.toTruncated]
  exact (congrArg₂ (· ≫ ·) (Truncated.HomotopyCategory.homMk_id _)
    (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- Every edge of `Map(x, y)` is invertible. -/
theorem nonempty_invStruct {a b : (homSpace X x y) _⦋0⦌} (e : Edge a b) :
    Nonempty e.InvStruct := by
  have := quasicategory_homSpace x y
  refine nonempty_invStruct_of_isIso_homMk e ?_
  obtain ⟨g, hg⟩ := exists_homMk_comp_eq_id e
  obtain ⟨h, hh⟩ := exists_homMk_comp_eq_id g
  refine ⟨⟨Truncated.HomotopyCategory.homMk g.toTruncated, ?_, hg⟩⟩
  have e' : Truncated.HomotopyCategory.homMk h.toTruncated =
      Truncated.HomotopyCategory.homMk e.toTruncated :=
    (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hg.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hh).trans (Category.id_comp _))))
  exact (congrArg (· ≫ _) e'.symm).trans hh

/-- Every `1`-simplex of `Map(x, y)` is invertible as an edge between its ends. -/
theorem nonempty_invStruct_mk' (u : (homSpace X x y) _⦋1⦌) :
    Nonempty (Edge.mk' u).InvStruct :=
  nonempty_invStruct _

end HomSpaceKan

/-- Every horn in a mapping space of a quasicategory has a filler. -/
theorem exists_filler_homSpace [Quasicategory X] (x y : X _⦋0⦌) (n : ℕ) (i : Fin (n + 2))
    (t : (Λ[n + 1, i] : SSet.{u}) ⟶ homSpace X x y) :
    ∃ φ : Δ[n + 1] ⟶ homSpace X x y, Λ[n + 1, i].ι ≫ φ = t := by
  have := quasicategory_homSpace x y
  cases n with
  | zero =>
    have h : 1 - i ≠ i := by fin_cases i <;> decide
    refine ⟨const (yonedaEquiv (horn.ι i (1 - i) h ≫ t)), horn.hom_ext' fun j hj => ?_⟩
    obtain rfl : j = 1 - i := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hj
    rw [← Category.assoc, horn.ι_ι, comp_const]
    exact (yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
  | succ k =>
    by_cases h₀ : i = 0
    · subst h₀
      have : Quasicategory (⊤_ SSet.{u}) := by
        rw [quasicategory_iff_innerFibration, innerFibration_iff,
          Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
        exact innerFibrations.id_mem _
      have : InnerFibration (terminal.from (homSpace X x y)) :=
        (quasicategory_iff_innerFibration _).1 inferInstance
      obtain ⟨φ, hφ, -⟩ := JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge
        (F := terminal.from (homSpace X x y)) t (terminal.from _) (terminal.hom_ext _ _)
        (horn.edge (k + 2) 0 0 1 (Fin.zero_le _) (by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
          exact Finset.card_le_two.trans (by omega))) rfl rfl (HomSpaceKan.nonempty_invStruct_mk' _)
      exact ⟨φ, hφ⟩
    · by_cases hl : i = Fin.last (k + 2)
      · subst hl
        exact JoyalHorn.exists_filler_horn_last_of_isEquivalenceEdge t
          (horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
            (Fin.le_last _) (by
              rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
              exact Finset.card_le_two.trans (by omega))) rfl rfl
          (HomSpaceKan.nonempty_invStruct_mk' _)
      · obtain ⟨φ, hφ⟩ := Quasicategory.hornFilling (Fin.pos_of_ne_zero h₀)
          (lt_of_le_of_ne (Fin.le_last i) hl) t
        exact ⟨φ, hφ.symm⟩

/-- The mapping spaces of a quasicategory are Kan complexes. -/
theorem kanComplex_homSpace_of_quasicategory [Quasicategory X] (x y : X _⦋0⦌) :
    KanComplex (homSpace X x y) := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_filler_homSpace _ _ n i t
  exact ⟨⟨{ l := φ, fac_left := hφ, fac_right := by subsingleton }⟩⟩

end SSet
