import Canon.AlgebraicTopology.Quasicategory.ConeOpDuality
import Canon.Lemmas.Quasicategory.ChainColimit
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Cocone spaces of diagrams in the nerve of a preorder

For a diagram `p : K ⟶ X` of simplicial sets, `SSet.coconeSpace p` is the simplicial set of
cocones under `p`: a map `Z ⟶ coconeSpace p` is a map `a : Z ⟶ X`, the apex, with a map
`H : Δ¹ ⊗ (K ⊗ Z) ⟶ X` that restricts to `p` over the vertex `0` of `Δ¹` and to `a` over the
vertex `1` (`SSet.coconeSpace_condition_iff`).

When `X` is the nerve of a preorder `P`, such an `H` exists exactly when `a` lies above `p` at
all vertices, and it is unique.  Hence the vertices of `coconeSpace p` are the upper bounds of
the elements `p k`, there is an edge between two of them exactly when the apices are
comparable, and a cocone is a colimit cocone, in the sense of `SSet.IsColimitCocone`, exactly
when its apex is a least upper bound of the diagram.

## Main results

* `SSet.coconeSpace_condition_iff`: maps to the cocone space, by the two ends of a map
  `Δ¹ ⊗ (K ⊗ Z) ⟶ X`.
* `SSet.exists_coconeApex_eq_nerve_iff`: the cocones of a diagram in the nerve of a preorder
  correspond to the upper bounds of the diagram.
* `SSet.coconeApex_injective_nerve`: such a cocone is determined by its apex.
* `SSet.isColimitCocone_nerve_iff_isLUB`: colimits in the nerve of a preorder are least upper
  bounds.
-/

universe u

namespace SSet

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

variable {K X Z : SSet.{u}}

/-- Currying commutes with restriction along a map of the exponent. -/
theorem curry_comp_eHomWhiskerRight {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- The map `X ⟶ X^{Δ⁰}` is the curried projection. -/
theorem toEHomStdSimplexZero_eq_curry_snd (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

/-- A map to `X`, read in `X^{Δ⁰}`. -/
theorem comp_toEHomStdSimplexZero {W : SSet.{u}} (q : W ⟶ X) :
    q ≫ X.toEHomStdSimplexZero = curry (snd Δ[0] W ≫ q) := by
  rw [toEHomStdSimplexZero_eq_curry_snd]
  erw [← curry_natural_left]
  rw [whiskerLeft_snd]

/-- The two ends of a doubly curried map `Δ¹ ⊗ (K ⊗ Z) ⟶ X`. -/
theorem curry_curry_comp_evVertex (H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ X) (i : Fin 2) :
    curry (curry H) ≫ (ihom K).map (X.evVertex i) =
      curry (curry ((const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z)
        ≫ H)) := by
  erw [← curry_natural_right]
  exact congrArg curry (curry_comp_eHomWhiskerRight _ _)

/-- The condition for a pair `(curry (curry H), a)` to define a map `Z ⟶ coconeSpace p`, in terms
of the two ends of `H : Δ¹ ⊗ (K ⊗ Z) ⟶ X`: the end at `0` is `p` and the end at `1` is `a`. -/
theorem coconeSpace_condition_iff (p : K ⟶ X) (H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ X) (a : Z ⟶ X) :
    curry (curry H) ≫ lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
        a ≫ lift (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))
          (curry (snd K X ≫ X.toEHomStdSimplexZero)) ↔
      ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫ H =
          snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p) ∧
        ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫ H =
          snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ a) := by
  have e0 : (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) :
      Z ⟶ (ihom K).obj (sHom Δ[0] X)) = curry (curry (snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p)) := by
    rw [const_diagramVertex, comp_toEHomStdSimplexZero]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd_assoc]
    rfl
  have e1 : a ≫ curry (snd K X ≫ X.toEHomStdSimplexZero) =
      curry (curry (snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ a)) := by
    rw [← curry_natural_left, whiskerLeft_snd_assoc, comp_toEHomStdSimplexZero]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd_assoc]
    rfl
  constructor
  · intro h
    have h0 := congrArg (· ≫ fst _ _) h
    have h1 := congrArg (· ≫ snd _ _) h
    simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
    rw [curry_curry_comp_evVertex, e0] at h0
    rw [curry_curry_comp_evVertex, e1] at h1
    exact ⟨curry_injective (curry_injective h0), curry_injective (curry_injective h1)⟩
  · rintro ⟨h0, h1⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, comp_const]
      rw [curry_curry_comp_evVertex, e0, h0]
    · simp only [Category.assoc, lift_snd]
      rw [curry_curry_comp_evVertex, e1, h1]

/-- The two ends of the map `Δ¹ ⊗ (K ⊗ Z) ⟶ X` of a map `f : Z ⟶ coconeSpace p`: the end at `0`
is `p` and the end at `1` is the apex map of `f`. -/
theorem uncurry_uncurry_fst_ends (p : K ⟶ X) (f : Z ⟶ coconeSpace p) :
    ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫
        uncurry (uncurry (f ≫ pullback.fst _ _)) = snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p) ∧
      ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫
        uncurry (uncurry (f ≫ pullback.fst _ _)) =
          snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ f ≫ pullback.snd _ _) := by
  refine (coconeSpace_condition_iff p _ (f ≫ pullback.snd _ _)).1 ?_
  rw [curry_uncurry, curry_uncurry]
  exact (Category.assoc _ _ _).trans
    ((f ≫= pullback.condition).trans (Category.assoc _ _ _).symm)

section Empty

/-- **The colimit of the empty diagram is the initial object**: under a diagram of initial
shape, a cocone is a colimit cocone exactly when its apex is an initial vertex. -/
theorem isColimitCocone_iff_isHomInitial_of_isInitial (hK : IsInitial K) (p : K ⟶ X)
    (c : (coconeSpace p) _⦋0⦌) : IsColimitCocone c ↔ IsHomInitial X (coconeApex c) := by
  have := ChainColimit.isIso_coconeSpace_snd_of_isInitial hK p
  exact (isHomInitial_iff_of_iso (asIso (pullback.snd _ _ : coconeSpace p ⟶ X)) c).symm

/-- Under a diagram of initial shape, every vertex is the apex of exactly one cocone. -/
theorem coconeApex_bijective_of_isInitial (hK : IsInitial K) (p : K ⟶ X) :
    Function.Bijective (coconeApex : (coconeSpace p) _⦋0⦌ → X _⦋0⦌) := by
  have := ChainColimit.isIso_coconeSpace_snd_of_isInitial hK p
  refine ⟨fun c c' h => ?_, fun x => ⟨(inv (pullback.snd _ _ : coconeSpace p ⟶ X)).app _ x,
    congrArg (fun F : X ⟶ X => F.app _ x)
      (IsIso.inv_hom_id (pullback.snd _ _ : coconeSpace p ⟶ X))⟩⟩
  have h' := congrArg ((inv (pullback.snd _ _ : coconeSpace p ⟶ X)).app _) h
  have e (d : (coconeSpace p) _⦋0⦌) :
      (inv (pullback.snd _ _ : coconeSpace p ⟶ X)).app _ (coconeApex d) = d :=
    congrArg (fun F : coconeSpace p ⟶ coconeSpace p => F.app _ d)
      (IsIso.hom_inv_id (pullback.snd _ _ : coconeSpace p ⟶ X))
  rwa [e, e] at h'

end Empty

section Nerve

variable {P : Type u} [Preorder P]

/-- The `j`-th element of the chain `f σ`, for a map `f` to the nerve of a preorder, is the
image of the `j`-th vertex of the simplex `σ`. -/
theorem nerve_app_obj {W : SSet.{u}} (f : W ⟶ nerve P) {n : ℕ} (σ : W _⦋n⦌) (j : Fin (n + 1)) :
    (f.app _ σ).obj j =
      nerveEquiv (f.app _ (W.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op σ)) := by
  have e := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op) σ
  simp only [ConcreteCategory.comp_apply] at e
  rw [e]
  rfl

/-- A map `Δ¹ ⟶ N(P)` runs from a smaller to a larger element. -/
theorem nerve_app_zero_le_app_one (g : (Δ[1] : SSet.{u}) ⟶ nerve P) :
    nerveEquiv (g.app _ (stdSimplex.obj₀Equiv.symm 0)) ≤
      nerveEquiv (g.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  have h := leOfHom ((g.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).map
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  rw [nerve_app_obj, nerve_app_obj] at h
  convert h using 3 <;> rfl

/-- For maps `p : K ⟶ N(P)` and `b : Z ⟶ N(P)` with `p k ≤ b z` at all vertices, the map
`Δ¹ ⊗ (K ⊗ Z) ⟶ N(P)` that is `p` over the vertex `0` of `Δ¹` and `b` over the vertex `1`. -/
def nerveHomotopy {K Z : SSet.{u}} (p : K ⟶ nerve P) (b : Z ⟶ nerve P)
    (h : ∀ (k : K _⦋0⦌) (z : Z _⦋0⦌), nerveEquiv (p.app _ k) ≤ nerveEquiv (b.app _ z)) :
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ nerve P where
  app n := TypeCat.ofHom fun x ↦ Monotone.functor
    (f := fun j ↦ if stdSimplex.asOrderHom x.1 j = 0 then (p.app n x.2.1).obj j
      else (b.app n x.2.2).obj j)
    (fun i j hij ↦ by
      obtain ⟨⟨m⟩⟩ := n
      have ht := (stdSimplex.asOrderHom x.1).monotone hij
      by_cases hi : stdSimplex.asOrderHom x.1 i = 0
      · by_cases hj : stdSimplex.asOrderHom x.1 j = 0
        · simp only [hi, hj, if_true]
          exact (p.app _ x.2.1).monotone hij
        · simp only [hi, hj, if_true, if_false]
          refine le_trans ?_ ((b.app _ x.2.2).monotone hij)
          rw [nerve_app_obj, nerve_app_obj]
          exact h _ _
      · have hj : stdSimplex.asOrderHom x.1 j ≠ 0 := fun hj =>
          hi (le_antisymm (hj ▸ ht) (Fin.zero_le _))
        simp only [hi, hj, if_false]
        exact (b.app _ x.2.2).monotone hij)
  naturality n m φ := by
    ext x j
    have hp := ConcreteCategory.congr_hom (p.naturality φ) x.2.1
    have hb := ConcreteCategory.congr_hom (b.naturality φ) x.2.2
    simp only [ConcreteCategory.comp_apply] at hp hb
    change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map φ x.1) j = 0
        then (p.app m (K.map φ x.2.1)).obj j else (b.app m (Z.map φ x.2.2)).obj j) =
      (if stdSimplex.asOrderHom x.1 (φ.unop.toOrderHom j) = 0
        then (p.app n x.2.1).obj (φ.unop.toOrderHom j)
        else (b.app n x.2.2).obj (φ.unop.toOrderHom j))
    rw [hp, hb]
    rfl

/-- Over the vertex `0` of `Δ¹` the map `nerveHomotopy p b h` is `p`. -/
theorem nerveHomotopy_app_zero {K Z : SSet.{u}} (p : K ⟶ nerve P) (b : Z ⟶ nerve P)
    (h : ∀ (k : K _⦋0⦌) (z : Z _⦋0⦌), nerveEquiv (p.app _ k) ≤ nerveEquiv (b.app _ z))
    (k : K _⦋0⦌) (z : Z _⦋0⦌) :
    (nerveHomotopy p b h).app _ (stdSimplex.obj₀Equiv.symm 0, (k, z)) = p.app _ k :=
  nerveEquiv.injective rfl

/-- Over the vertex `1` of `Δ¹` the map `nerveHomotopy p b h` is `b`. -/
theorem nerveHomotopy_app_one {K Z : SSet.{u}} (p : K ⟶ nerve P) (b : Z ⟶ nerve P)
    (h : ∀ (k : K _⦋0⦌) (z : Z _⦋0⦌), nerveEquiv (p.app _ k) ≤ nerveEquiv (b.app _ z))
    (k : K _⦋0⦌) (z : Z _⦋0⦌) :
    (nerveHomotopy p b h).app _ (stdSimplex.obj₀Equiv.symm 1, (k, z)) = b.app _ z :=
  nerveEquiv.injective rfl

/-- The end at `0` of `nerveHomotopy p b h` is `p`. -/
theorem nerveHomotopy_zero {K Z : SSet.{u}} (p : K ⟶ nerve P) (b : Z ⟶ nerve P)
    (h : ∀ (k : K _⦋0⦌) (z : Z _⦋0⦌), nerveEquiv (p.app _ k) ≤ nerveEquiv (b.app _ z)) :
    (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫
      nerveHomotopy p b h = snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p :=
  nerve_hom_ext_of_vertices (by
    rintro ⟨t, k, z⟩
    change (nerveHomotopy p b h).app _
      ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ t, (k, z)) =
        p.app _ k
    rw [const_app_vertex, nerveHomotopy_app_zero])

/-- The end at `1` of `nerveHomotopy p b h` is `b`. -/
theorem nerveHomotopy_one {K Z : SSet.{u}} (p : K ⟶ nerve P) (b : Z ⟶ nerve P)
    (h : ∀ (k : K _⦋0⦌) (z : Z _⦋0⦌), nerveEquiv (p.app _ k) ≤ nerveEquiv (b.app _ z)) :
    (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫
      nerveHomotopy p b h = snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ b :=
  nerve_hom_ext_of_vertices (by
    rintro ⟨t, k, z⟩
    change (nerveHomotopy p b h).app _
      ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ t, (k, z)) =
        b.app _ z
    rw [const_app_vertex, nerveHomotopy_app_one])

/-- The map `Z ⟶ coconeSpace p` with apex map `b`, for a diagram `p` in the nerve of a preorder
and a map `b` that lies above `p` at all vertices. -/
noncomputable def coconeSpaceNerveLift {K Z : SSet.{u}} (p : K ⟶ nerve P) (b : Z ⟶ nerve P)
    (h : ∀ (k : K _⦋0⦌) (z : Z _⦋0⦌), nerveEquiv (p.app _ k) ≤ nerveEquiv (b.app _ z)) :
    Z ⟶ coconeSpace p :=
  pullback.lift (curry (curry (nerveHomotopy p b h))) b
    ((coconeSpace_condition_iff p _ b).2 ⟨nerveHomotopy_zero p b h, nerveHomotopy_one p b h⟩)

/-- The apex map of `coconeSpaceNerveLift p b h` is `b`. -/
theorem coconeSpaceNerveLift_snd {K Z : SSet.{u}} (p : K ⟶ nerve P) (b : Z ⟶ nerve P)
    (h : ∀ (k : K _⦋0⦌) (z : Z _⦋0⦌), nerveEquiv (p.app _ k) ≤ nerveEquiv (b.app _ z)) :
    coconeSpaceNerveLift p b h ≫ pullback.snd _ _ = b :=
  pullback.lift_snd _ _ _

/-- The values at the vertices of the map `Δ¹ ⊗ (K ⊗ Z) ⟶ X` of a map `f : Z ⟶ coconeSpace p`. -/
theorem uncurry_uncurry_fst_app {K X Z : SSet.{u}} (p : K ⟶ X) (f : Z ⟶ coconeSpace p)
    (k : K _⦋0⦌) (z : Z _⦋0⦌) :
    (uncurry (uncurry (f ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm 0, (k, z)) =
        p.app _ k ∧
      (uncurry (uncurry (f ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm 1, (k, z)) =
        (f ≫ pullback.snd _ _).app _ z := by
  obtain ⟨h0, h1⟩ := uncurry_uncurry_fst_ends p f
  have e0 := congrArg (fun F : (Δ[0] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ X =>
    F.app _ (stdSimplex.obj₀Equiv.symm 0, (k, z))) h0
  have e1 := congrArg (fun F : (Δ[0] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ X =>
    F.app _ (stdSimplex.obj₀Equiv.symm 0, (k, z))) h1
  constructor
  · refine Eq.trans ?_ e0
    change _ = (uncurry (uncurry (f ≫ pullback.fst _ _))).app _
      ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _
        (stdSimplex.obj₀Equiv.symm 0), (k, z))
    rw [const_app_vertex]
  · refine Eq.trans ?_ e1
    change _ = (uncurry (uncurry (f ≫ pullback.fst _ _))).app _
      ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _
        (stdSimplex.obj₀Equiv.symm 0), (k, z))
    rw [const_app_vertex]

/-- In the nerve of a preorder, the apex map of a map to the cocone space lies above the
diagram at all vertices. -/
theorem nerve_app_le_snd_app {K Z : SSet.{u}} (p : K ⟶ nerve P) (f : Z ⟶ coconeSpace p)
    (k : K _⦋0⦌) (z : Z _⦋0⦌) :
    nerveEquiv (p.app _ k) ≤ nerveEquiv ((f ≫ pullback.snd _ _).app _ z) := by
  obtain ⟨h0, h1⟩ := uncurry_uncurry_fst_app p f k z
  obtain ⟨w, hw⟩ : ∃ w : (K ⊗ Z) _⦋0⦌, w = (k, z) := ⟨_, rfl⟩
  have h := nerve_app_zero_le_app_one
    (lift (𝟙 _) (const w) ≫ uncurry (uncurry (f ≫ pullback.fst _ _)))
  have e (i : Fin 2) : (lift (𝟙 _) (const w) ≫
      uncurry (uncurry (f ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm i) =
      (uncurry (uncurry (f ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm i, w) := by
    change (uncurry (uncurry (f ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm i,
      (const w : (Δ[1] : SSet.{u}) ⟶ K ⊗ Z).app _ (stdSimplex.obj₀Equiv.symm i)) = _
    rw [const_app_vertex]
  rw [e 0, e 1, hw] at h
  rwa [h0, h1] at h

/-- In the nerve of a preorder, a map to the cocone space is determined by its apex map. -/
theorem coconeSpace_nerve_hom_ext {K Z : SSet.{u}} (p : K ⟶ nerve P) {f f' : Z ⟶ coconeSpace p}
    (h : f ≫ pullback.snd _ _ = f' ≫ pullback.snd _ _) : f = f' := by
  refine pullback.hom_ext ?_ h
  apply uncurry_injective
  apply uncurry_injective
  apply nerve_hom_ext_of_vertices
  rintro ⟨t, k, z⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have e := uncurry_uncurry_fst_app p f k z
  have e' := uncurry_uncurry_fst_app p f' k z
  fin_cases i
  · exact e.1.trans e'.1.symm
  · exact e.2.trans ((congrArg (fun F : Z ⟶ nerve P => F.app _ z) h).trans e'.2.symm)

/-- In the nerve of a preorder, maps into a cocone space are determined by their vertices. -/
theorem coconeSpace_nerve_hom_ext_of_vertices {K A : SSet.{u}} (p : K ⟶ nerve P)
    (F G : A ⟶ coconeSpace p) (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) : F = G :=
  coconeSpace_nerve_hom_ext p (nerve_hom_ext_of_vertices fun a =>
    congrArg ((pullback.snd _ _ : coconeSpace p ⟶ nerve P).app _) (h a))

/-- The apex of a vertex of the cocone space, as the value of the apex map. -/
theorem coconeApex_eq_app {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    coconeApex c = (yonedaEquiv.symm c ≫ pullback.snd _ _).app _ (stdSimplex.obj₀Equiv.symm 0) := by
  rw [yonedaEquiv_symm_zero, const_comp, const_app_vertex]
  rfl

/-- In the nerve of a preorder, a cocone is determined by its apex. -/
theorem coconeApex_injective_nerve {K : SSet.{u}} (p : K ⟶ nerve P) :
    Function.Injective (coconeApex : (coconeSpace p) _⦋0⦌ → (nerve P) _⦋0⦌) := by
  intro c c' h
  apply yonedaEquiv.symm.injective
  apply coconeSpace_nerve_hom_ext
  rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, const_comp, const_comp]
  exact congrArg const h

/-- In the nerve of a preorder, the apex of a cocone is an upper bound of the diagram. -/
theorem nerve_app_le_coconeApex {K : SSet.{u}} (p : K ⟶ nerve P) (c : (coconeSpace p) _⦋0⦌)
    (k : K _⦋0⦌) : nerveEquiv (p.app _ k) ≤ nerveEquiv (coconeApex c) := by
  rw [coconeApex_eq_app]
  exact nerve_app_le_snd_app p _ k _

/-- In the nerve of a preorder, every upper bound of the diagram is the apex of a cocone. -/
theorem exists_coconeApex_eq_of_upperBound {K : SSet.{u}} (p : K ⟶ nerve P) (b : P)
    (hb : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ≤ b) :
    ∃ c : (coconeSpace p) _⦋0⦌, nerveEquiv (coconeApex c) = b := by
  have h : ∀ (k : K _⦋0⦌) (z : (Δ[0] : SSet.{u}) _⦋0⦌), nerveEquiv (p.app _ k) ≤
      nerveEquiv ((const (nerveEquiv.symm b) : (Δ[0] : SSet.{u}) ⟶ nerve P).app _ z) := by
    intro k z
    exact (hb k).trans_eq
      ((congrArg nerveEquiv (const_app_vertex _ _)).trans (Equiv.apply_symm_apply _ _)).symm
  refine ⟨yonedaEquiv (coconeSpaceNerveLift p (const (nerveEquiv.symm b)) h), ?_⟩
  rw [coconeApex_eq_app, Equiv.symm_apply_apply, coconeSpaceNerveLift_snd]
  exact (congrArg nerveEquiv (const_app_vertex _ _)).trans (Equiv.apply_symm_apply _ _)

/-- In the nerve of a preorder, the cocones of a diagram correspond to its upper bounds. -/
theorem exists_coconeApex_eq_nerve_iff {K : SSet.{u}} (p : K ⟶ nerve P) (b : P) :
    (∃ c : (coconeSpace p) _⦋0⦌, nerveEquiv (coconeApex c) = b) ↔
      b ∈ upperBounds (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) := by
  constructor
  · rintro ⟨c, rfl⟩ _ ⟨k, rfl⟩
    exact nerve_app_le_coconeApex p c k
  · intro hb
    exact exists_coconeApex_eq_of_upperBound p b fun k => hb ⟨k, rfl⟩

/-- In the nerve of a preorder, there is an edge of the cocone space from `c` to `c'` as soon
as the apex of `c` lies below that of `c'`. -/
theorem exists_edge_coconeSpace_nerve {K : SSet.{u}} (p : K ⟶ nerve P) (c c' : (coconeSpace p) _⦋0⦌)
    (hle : nerveEquiv (coconeApex c) ≤ nerveEquiv (coconeApex c')) :
    ∃ E : (Δ[1] : SSet.{u}) ⟶ coconeSpace p, E.app _ (stdSimplex.obj₀Equiv.symm 0) = c ∧
      E.app _ (stdSimplex.obj₀Equiv.symm 1) = c' := by
  let B : (Δ[1] : SSet.{u}) ⟶ nerve P := yonedaEquiv.symm (nerve.edgeMk (homOfLE hle)).edge
  have hB0 : B.app _ (stdSimplex.obj₀Equiv.symm 0) = coconeApex c :=
    (Edge.yonedaEquiv_symm_app_zero _).trans (Equiv.symm_apply_apply _ _)
  have hB1 : B.app _ (stdSimplex.obj₀Equiv.symm 1) = coconeApex c' :=
    (Edge.yonedaEquiv_symm_app_one _).trans (Equiv.symm_apply_apply _ _)
  have h : ∀ (k : K _⦋0⦌) (z : (Δ[1] : SSet.{u}) _⦋0⦌), nerveEquiv (p.app _ k) ≤
      nerveEquiv (B.app _ z) := by
    intro k z
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    fin_cases i
    · exact (nerve_app_le_coconeApex p c k).trans_eq (congrArg nerveEquiv hB0.symm)
    · exact (nerve_app_le_coconeApex p c' k).trans_eq (congrArg nerveEquiv hB1.symm)
  have hE : coconeSpaceNerveLift p B h ≫ pullback.snd _ _ = B := coconeSpaceNerveLift_snd p B h
  refine ⟨coconeSpaceNerveLift p B h, coconeApex_injective_nerve p ?_,
    coconeApex_injective_nerve p ?_⟩
  · exact (congrArg (fun F : (Δ[1] : SSet.{u}) ⟶ nerve P =>
      F.app _ (stdSimplex.obj₀Equiv.symm 0)) hE).trans hB0
  · exact (congrArg (fun F : (Δ[1] : SSet.{u}) ⟶ nerve P =>
      F.app _ (stdSimplex.obj₀Equiv.symm 1)) hE).trans hB1

/-- **Colimits in the nerve of a preorder are least upper bounds**: a cocone of a diagram
`p : K ⟶ N(P)` is a colimit cocone exactly when its apex is a least upper bound of the elements
`p k`, for `k` a vertex of `K`. -/
theorem isColimitCocone_nerve_iff_isLUB {K : SSet.{u}} (p : K ⟶ nerve P)
    (c : (coconeSpace p) _⦋0⦌) :
    IsColimitCocone c ↔
      IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) (nerveEquiv (coconeApex c)) := by
  constructor
  · intro h
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact nerve_app_le_coconeApex p c k
    · obtain ⟨c', rfl⟩ := exists_coconeApex_eq_of_upperBound p b fun k => hb ⟨k, rfl⟩
      obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (h c')
      obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
      exact leOfHom (nerve.homEquiv (e.map (pullback.snd _ _)))
  · intro h c'
    obtain ⟨E, h0, h1⟩ := exists_edge_coconeSpace_nerve p c c'
      (h.2 fun _ ⟨k, hk⟩ => hk ▸ nerve_app_le_coconeApex p c' k)
    exact trivialFibrations_toUnit_of_isTerminal_obj
      (isTerminalHomSpaceOfVertexSeparated (coconeSpace_nerve_hom_ext_of_vertices p) E h0 h1)

end Nerve

end SSet
