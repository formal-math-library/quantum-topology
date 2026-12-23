/-
The values of the spheres of the nerve at a vertex, and their relations on simplices.
-/
import Canon.Lemmas.TensorCat.GradedExtension.PentagonCocycle
import Canon.Lemmas.TensorCat.Picard.Nerve.CastComposite
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereClasses
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The values of spheres

Let `v` be a vertex of the nerve of a closed class `S`. A sphere of dimension `n` at `v` is an
`n`-simplex whose faces are degenerate at `v`.

* `Simplex.const`, `Simplex.IsSphere`: the degenerate simplices at `v` and the spheres.
* `edgeValue`, `triangleValue`, `tetrahedronValue`: the class of the edge of a loop, the
  automorphism of the unit of the triangle of a 2-sphere, the scalar of the tetrahedron of a
  3-sphere.
* `edgeValue_mul`, `triangleValue_mul`, `tetrahedronValue_mul`: their relations on simplices
  whose remaining faces are degenerate at `v`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory IsCategoricalGroup

universe w t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

namespace BimodClass

open FinBimodCat

variable {S : BimodClass.{w, w, w + 1, t} k C}

namespace Simplex

/-- The degenerate simplex at a vertex. -/
def const (v : S.Simplex (Fin 1)) (ι : Type) [Preorder ι] : S.Simplex ι :=
  v.pullback S ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- The face opposite to a vertex. -/
def face {n : ℕ} (x : S.Simplex (Fin (n + 2))) (i : Fin (n + 2)) : S.Simplex (Fin (n + 1)) :=
  x.pullback S (SimplexCategory.δ i).toOrderHom

/-- All faces are degenerate at `v`. -/
def IsSphere {n : ℕ} (x : S.Simplex (Fin (n + 2))) (v : S.Simplex (Fin 1)) : Prop :=
  ∀ i, x.face i = const v _

variable {ι : Type} [Preorder ι] {x y : S.Simplex ι}

theorem heq_triangle (h : x = y) {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    HEq (x.triangle p q) (y.triangle p q) := by
  subst h; rfl

theorem heq_tetrahedron (h : x = y) {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    HEq (x.tetrahedron p q r) (y.tetrahedron p q r) := by
  subst h; rfl

theorem edge_congr (h : x = y) {i j : ι} (p : i ≤ j) : x.edge i j p = y.edge i j p := by
  subst h; rfl

end Simplex

variable {E : S.Obj}

variable {L₀ : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)}

/-- An associativity isomorphism between composites equal to `L₀`, as one of `L₀`. -/
def castAssocIso {M₁ M₂ M₃ MP MQ T : S.Obj}
    {cP : Composite (S.toBimod M₁) (S.toBimod M₂) (S.toBimod MP)}
    {cX : Composite (S.toBimod MP) (S.toBimod M₃) (S.toBimod T)}
    {cQ : Composite (S.toBimod M₂) (S.toBimod M₃) (S.toBimod MQ)}
    {cY : Composite (S.toBimod M₁) (S.toBimod MQ) (S.toBimod T)}
    (e₁ : M₁ = E) (e₂ : M₂ = E) (e₃ : M₃ = E) (e₄ : MP = E) (e₅ : MQ = E) (e₆ : T = E)
    (hP : HEq cP L₀) (hX : HEq cX L₀) (hQ : HEq cQ L₀) (hY : HEq cY L₀)
    (a : AssocIso cP cX cQ cY) : AssocIso L₀ L₀ L₀ L₀ := by
  subst e₁ e₂ e₃ e₄ e₅ e₆
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hY
  exact a

section Scalar

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]

/-- The scalar of an associativity isomorphism of `L₀` against `a₀`. -/
def assocScalar (hE : (S.toBimod E).IsInvertible) (a₀ a : AssocIso L₀ L₀ L₀ L₀) : kˣ :=
  (AssocIso.exists_eq_smul hE a₀ a).choose

theorem assocScalar_spec (hE : (S.toBimod E).IsInvertible) (a₀ a : AssocIso L₀ L₀ L₀ L₀) (m n x) :
    (a.iso m n x).hom = (assocScalar hE a₀ a : k) • (a₀.iso m n x).hom :=
  (AssocIso.exists_eq_smul hE a₀ a).choose_spec m n x

omit [IsAlgClosed k] in
/-- Some threefold pure object of `L₀` is nonzero. -/
theorem exists_not_isZero_pure (hE : (S.toBimod E).IsInvertible) :
    ∃ m n x, ¬ IsZero ((L₀.functor.functor.obj ((L₀.functor.functor.obj m).obj n)).obj x) := by
  obtain ⟨p, hp⟩ := hE.exists_not_isZero
  obtain ⟨q, x, π, hπ⟩ := L₀.exists_epi_pure p
  obtain ⟨m, n, π', hπ'⟩ := L₀.exists_epi_pure q
  have := L₀.epi_map_app π' x
  exact ⟨m, n, x, fun h => hp (IsZero.of_epi ((L₀.functor.functor.map π').app x ≫ π) h)⟩

theorem assocScalar_eq (hE : (S.toBimod E).IsInvertible) {a₀ a : AssocIso L₀ L₀ L₀ L₀} {β : kˣ}
    (h : ∀ m n x, (a.iso m n x).hom = (β : k) • (a₀.iso m n x).hom) :
    assocScalar hE a₀ a = β := by
  obtain ⟨m, n, x, hne⟩ := exists_not_isZero_pure (L₀ := L₀) hE
  exact Units.ext (smul_iso_hom_injective hne (a₀.iso m n x)
    ((assocScalar_spec hE a₀ a m n x).symm.trans (h m n x)))

/-- **The pentagon makes the scalars multiplicative.** -/
theorem assocScalar_pentagon (hE : (S.toBimod E).IsInvertible) (a₀ a b c : AssocIso L₀ L₀ L₀ L₀)
    (h₀ : ∀ u v r s, (a₀.iso ((L₀.functor.functor.obj u).obj v) r s).hom ≫
        (a₀.iso u v ((L₀.functor.functor.obj r).obj s)).hom =
      (L₀.functor.functor.map (a₀.iso u v r).hom).app s ≫
        (a₀.iso u ((L₀.functor.functor.obj v).obj r) s).hom ≫
          (L₀.functor.functor.obj u).map (a₀.iso v r s).hom)
    (h : ∀ u v r s, (a₀.iso ((L₀.functor.functor.obj u).obj v) r s).hom ≫
        (c.iso u v ((L₀.functor.functor.obj r).obj s)).hom =
      (L₀.functor.functor.map (a.iso u v r).hom).app s ≫
        (b.iso u ((L₀.functor.functor.obj v).obj r) s).hom ≫
          (L₀.functor.functor.obj u).map (a₀.iso v r s).hom) :
    assocScalar hE a₀ a * assocScalar hE a₀ b = assocScalar hE a₀ c := by
  obtain ⟨p, hp⟩ := hE.exists_not_isZero
  obtain ⟨q, s, π, hπ⟩ := L₀.exists_epi_pure p
  obtain ⟨q', r, π', hπ'⟩ := L₀.exists_epi_pure q
  obtain ⟨u, v, π'', hπ''⟩ := L₀.exists_epi_pure q'
  have hne : ¬ IsZero ((L₀.functor.functor.obj ((L₀.functor.functor.obj
      ((L₀.functor.functor.obj u).obj v)).obj r)).obj s) := by
    have := L₀.epi_map_app π'' r
    have := L₀.epi_map_app ((L₀.functor.functor.map π'').app r ≫ π') s
    exact fun hz => hp (IsZero.of_epi
      ((L₀.functor.functor.map ((L₀.functor.functor.map π'').app r ≫ π')).app s ≫ π) hz)
  have e := h u v r s
  rw [assocScalar_spec hE a₀ a, assocScalar_spec hE a₀ b, assocScalar_spec hE a₀ c,
    Composite.map_smul_left] at e
  simp only [Linear.comp_smul, Linear.smul_comp, smul_smul] at e
  rw [← h₀ u v r s] at e
  exact Units.ext (smul_iso_hom_injective hne
    (a₀.iso ((L₀.functor.functor.obj u).obj v) r s ≪≫
      a₀.iso u v ((L₀.functor.functor.obj r).obj s))
    (by rw [Units.val_mul, mul_comm]; simpa [mul_comm] using e.symm))

end Scalar

/-- The automorphisms of composites equal to composites around `L₀` multiply. -/
theorem sphereAut_castComposite_mul {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
    [IsCategoricalGroup P] (pres : S.GroupPresentation P)
    (hL : S.IsComposite L₀) (a₀ : AssocIso L₀ L₀ L₀ L₀) {M₁ M₂ M₃ MP MQ T : S.Obj}
    {cP : Composite (S.toBimod M₁) (S.toBimod M₂) (S.toBimod MP)}
    {cX : Composite (S.toBimod MP) (S.toBimod M₃) (S.toBimod T)}
    {cQ : Composite (S.toBimod M₂) (S.toBimod M₃) (S.toBimod MQ)}
    {cY : Composite (S.toBimod M₁) (S.toBimod MQ) (S.toBimod T)}
    (e₁ : M₁ = E) (e₂ : M₂ = E) (e₃ : M₃ = E) (e₄ : MP = E) (e₅ : MQ = E) (e₆ : T = E)
    (hP : S.IsComposite cP) (hX : S.IsComposite cX) (hY : S.IsComposite cY) (hQ : HEq cQ L₀)
    (a : AssocIso cP cX cQ cY) :
    pres.sphereAut hL (isComposite_castComposite e₁ e₂ e₄ hP) *
        pres.sphereAut hL (isComposite_castComposite e₄ e₃ e₆ hX) =
      pres.sphereAut hL (isComposite_castComposite e₁ e₅ e₆ hY) := by
  subst e₁ e₂ e₃ e₄ e₅ e₆
  obtain rfl := eq_of_heq hQ
  exact GroupPresentation.sphereAut_mul hL hP hX hY a₀ a

/-- The pentagon of associativity isomorphisms between composites equal to `L₀` makes their
scalars multiplicative. -/
theorem assocScalar_castAssocIso_mul [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (hE : (S.toBimod E).IsInvertible) (a₀ : AssocIso L₀ L₀ L₀ L₀)
    (h₀ : ∀ u v r s, (a₀.iso ((L₀.functor.functor.obj u).obj v) r s).hom ≫
        (a₀.iso u v ((L₀.functor.functor.obj r).obj s)).hom =
      (L₀.functor.functor.map (a₀.iso u v r).hom).app s ≫
        (a₀.iso u ((L₀.functor.functor.obj v).obj r) s).hom ≫
          (L₀.functor.functor.obj u).map (a₀.iso v r s).hom)
    {M₁ M₂ M₃ M₄ M₁₂ M₂₃ M₃₄ L R Z : S.Obj}
    {c₁ : Composite (S.toBimod M₁) (S.toBimod M₂) (S.toBimod M₁₂)}
    {c₂ : Composite (S.toBimod M₂) (S.toBimod M₃) (S.toBimod M₂₃)}
    {c₃ : Composite (S.toBimod M₃) (S.toBimod M₄) (S.toBimod M₃₄)}
    {c₄ : Composite (S.toBimod M₁₂) (S.toBimod M₃) (S.toBimod L)}
    {c₅ : Composite (S.toBimod M₁) (S.toBimod M₂₃) (S.toBimod L)}
    {c₆ : Composite (S.toBimod M₂₃) (S.toBimod M₄) (S.toBimod R)}
    {c₇ : Composite (S.toBimod M₂) (S.toBimod M₃₄) (S.toBimod R)}
    {c₈ : Composite (S.toBimod L) (S.toBimod M₄) (S.toBimod Z)}
    {c₉ : Composite (S.toBimod M₁₂) (S.toBimod M₃₄) (S.toBimod Z)}
    {c₁₀ : Composite (S.toBimod M₁) (S.toBimod R) (S.toBimod Z)}
    (e₁ : M₁ = E) (e₂ : M₂ = E) (e₃ : M₃ = E) (e₄ : M₄ = E) (e₅ : M₁₂ = E) (e₆ : M₂₃ = E)
    (e₇ : M₃₄ = E) (e₈ : L = E) (e₉ : R = E) (e₁₀ : Z = E)
    (d₁ : HEq c₁ L₀) (d₂ : HEq c₂ L₀) (d₃ : HEq c₃ L₀) (d₄ : HEq c₄ L₀) (d₅ : HEq c₅ L₀)
    (d₆ : HEq c₆ L₀) (d₇ : HEq c₇ L₀) (d₈ : HEq c₈ L₀) (d₉ : HEq c₉ L₀) (d₁₀ : HEq c₁₀ L₀)
    {aA : AssocIso c₄ c₈ c₃ c₉} {aC : AssocIso c₁ c₉ c₇ c₁₀} {a : AssocIso c₁ c₄ c₂ c₅}
    {b : AssocIso c₅ c₈ c₆ c₁₀} {aE : AssocIso c₂ c₆ c₃ c₇}
    (hA : HEq aA a₀) (hE' : HEq aE a₀)
    (h : ∀ u v r s, (aA.iso ((c₁.functor.functor.obj u).obj v) r s).hom ≫
        (aC.iso u v ((c₃.functor.functor.obj r).obj s)).hom =
      (c₈.functor.functor.map (a.iso u v r).hom).app s ≫
        (b.iso u ((c₂.functor.functor.obj v).obj r) s).hom ≫
          (c₁₀.functor.functor.obj u).map (aE.iso v r s).hom) :
    assocScalar hE a₀ (castAssocIso e₁ e₂ e₃ e₅ e₆ e₈ d₁ d₄ d₂ d₅ a) *
        assocScalar hE a₀ (castAssocIso e₁ e₆ e₄ e₈ e₉ e₁₀ d₅ d₈ d₆ d₁₀ b) =
      assocScalar hE a₀ (castAssocIso e₁ e₂ e₇ e₅ e₉ e₁₀ d₁ d₉ d₇ d₁₀ aC) := by
  subst e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
  obtain rfl := eq_of_heq d₁
  obtain rfl := eq_of_heq d₂
  obtain rfl := eq_of_heq d₃
  obtain rfl := eq_of_heq d₄
  obtain rfl := eq_of_heq d₅
  obtain rfl := eq_of_heq d₆
  obtain rfl := eq_of_heq d₇
  obtain rfl := eq_of_heq d₈
  obtain rfl := eq_of_heq d₉
  obtain rfl := eq_of_heq d₁₀
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hE'
  exact assocScalar_pentagon hE _ a b aC h₀ h

section Values

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]
variable (pres : S.GroupPresentation P) {v : S.Simplex (Fin 1)}

/-- The edge of a sphere in dimension two or more is the edge of the vertex. -/
theorem edge_of_face {n : ℕ} {x : S.Simplex (Fin (n + 2))} {i : Fin (n + 2)}
    (h : x.face i = Simplex.const v _) (a b : Fin (n + 1)) (p : a ≤ b) :
    x.edge ((SimplexCategory.δ i).toOrderHom a) ((SimplexCategory.δ i).toOrderHom b)
      ((SimplexCategory.δ i).toOrderHom.monotone p) = v.edge 0 0 le_rfl :=
  Simplex.edge_congr h p

/-- The class of the edge of a 1-simplex. -/
def edgeValue (x : S.Simplex (Fin 2)) : Skeleton P :=
  pres.classOf (x.edge 0 1 (by decide))

/-- On a 2-simplex the classes of the edges multiply. -/
theorem edgeValue_mul (y : S.Simplex (Fin 3)) :
    edgeValue pres (y.face 2) * edgeValue pres (y.face 0) = edgeValue pres (y.face 1) :=
  GroupPresentation.classOf_mul
    (y.triangle_isComposite (i := 0) (j := 1) (l := 2) (by decide) (by decide))

/-- The automorphism of the unit of a 2-sphere. -/
def triangleValue {x : S.Simplex (Fin 3)} (hx : x.IsSphere v) : Aut (𝟙_ P) :=
  pres.sphereAut (v.triangle_isComposite (le_refl 0) (le_refl 0))
    (isComposite_castComposite (edge_of_face (hx 2) 0 1 (by decide))
      (edge_of_face (hx 0) 0 1 (by decide)) (edge_of_face (hx 1) 0 1 (by decide))
      (x.triangle_isComposite (i := 0) (j := 1) (l := 2) (by decide) (by decide)))

/-- On a 3-simplex with degenerate first face the automorphisms multiply. -/
theorem triangleValue_mul {y : S.Simplex (Fin 4)}
    (h₀ : y.face 0 = Simplex.const v _) (h₁ : (y.face 1).IsSphere v)
    (h₂ : (y.face 2).IsSphere v) (h₃ : (y.face 3).IsSphere v) :
    triangleValue pres h₃ * triangleValue pres h₁ = triangleValue pres h₂ :=
  sphereAut_castComposite_mul pres _ (v.tetrahedron (le_refl 0) (le_refl 0) (le_refl 0))
    (cQ := y.triangle (i := 1) (j := 2) (l := 3) (by decide) (by decide))
    (edge_of_face (h₃ 2) 0 1 (by decide)) (edge_of_face (h₃ 0) 0 1 (by decide))
    (edge_of_face (h₁ 0) 0 1 (by decide)) (edge_of_face (h₃ 1) 0 1 (by decide))
    (edge_of_face h₀ 0 2 (by decide)) (edge_of_face (h₁ 1) 0 1 (by decide))
    (y.triangle_isComposite (by decide) (by decide))
    (y.triangle_isComposite (by decide) (by decide))
    (y.triangle_isComposite (by decide) (by decide))
    (Simplex.heq_triangle h₀ (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (y.tetrahedron (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide))

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]

/-- The scalar of a 3-sphere. -/
def tetrahedronValue {x : S.Simplex (Fin 4)} (hx : x.IsSphere v) : kˣ :=
  assocScalar (S.isInvertible _) (v.tetrahedron (le_refl 0) (le_refl 0) (le_refl 0))
    (castAssocIso (edge_of_face (hx 3) 0 1 (by decide)) (edge_of_face (hx 0) 0 1 (by decide))
      (edge_of_face (hx 0) 1 2 (by decide)) (edge_of_face (hx 3) 0 2 (by decide))
      (edge_of_face (hx 0) 0 2 (by decide)) (edge_of_face (hx 1) 0 2 (by decide))
      (Simplex.heq_triangle (hx 3) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
      (Simplex.heq_triangle (hx 1) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
      (Simplex.heq_triangle (hx 0) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
      (Simplex.heq_triangle (hx 2) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
      (x.tetrahedron (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide)))

/-- On a 4-simplex with degenerate first two faces the scalars multiply. -/
theorem tetrahedronValue_mul {y : S.Simplex (Fin 5)}
    (h₀ : y.face 0 = Simplex.const v _) (h₁ : y.face 1 = Simplex.const v _)
    (h₂ : (y.face 2).IsSphere v) (h₃ : (y.face 3).IsSphere v) (h₄ : (y.face 4).IsSphere v) :
    tetrahedronValue h₄ * tetrahedronValue h₂ = tetrahedronValue h₃ :=
  assocScalar_castAssocIso_mul (S.isInvertible _) _
    (v.pentagon (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0))
    (edge_of_face (h₄ 3) 0 1 (by decide)) (edge_of_face h₀ 0 1 (by decide))
    (edge_of_face h₀ 1 2 (by decide)) (edge_of_face h₀ 2 3 (by decide))
    (edge_of_face (h₄ 3) 0 2 (by decide)) (edge_of_face h₀ 0 2 (by decide))
    (edge_of_face h₀ 1 3 (by decide)) (edge_of_face (h₄ 1) 0 2 (by decide))
    (edge_of_face h₀ 0 3 (by decide)) (edge_of_face (h₂ 1) 0 2 (by decide))
    (Simplex.heq_triangle (h₄ 3) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (Simplex.heq_triangle h₀ (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (Simplex.heq_triangle h₀ (i := 1) (j := 2) (l := 3) (by decide) (by decide))
    (Simplex.heq_triangle (h₄ 1) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (Simplex.heq_triangle (h₄ 2) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (Simplex.heq_triangle h₀ (i := 0) (j := 2) (l := 3) (by decide) (by decide))
    (Simplex.heq_triangle h₀ (i := 0) (j := 1) (l := 3) (by decide) (by decide))
    (Simplex.heq_triangle h₁ (i := 0) (j := 2) (l := 3) (by decide) (by decide))
    (Simplex.heq_triangle h₁ (i := 0) (j := 1) (l := 3) (by decide) (by decide))
    (Simplex.heq_triangle (h₂ 2) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (aA := y.tetrahedron (i := 0) (j := 2) (l := 3) (m := 4) (by decide) (by decide) (by decide))
    (aE := y.tetrahedron (i := 1) (j := 2) (l := 3) (m := 4) (by decide) (by decide) (by decide))
    (Simplex.heq_tetrahedron h₁ (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide)
      (by decide))
    (Simplex.heq_tetrahedron h₀ (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide)
      (by decide))
    (y.pentagon (i := 0) (j := 1) (l := 2) (m := 3) (n := 4) (by decide) (by decide) (by decide)
      (by decide))

end Values

end BimodClass

end TensorCat

end
