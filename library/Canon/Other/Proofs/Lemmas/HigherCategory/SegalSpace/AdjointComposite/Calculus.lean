import Canon.Other.Proofs.Lemmas.Category.TriangleCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Associativity
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomNFold

/-!
# The calculus of triangles of an `n`-fold Segal space

The triangles exhibiting composites of 1-morphisms in an injectively fibrant `n`-fold Segal space,
with the categories of components of 2-morphisms, form a calculus of triangles: horizontal
composites are the long edges of cells over the chains of two morphisms.

## Main definitions

* `Canon.MultiSimplicialSpace.triangleCalculus`.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.MultiSimplicialSpace

section Parts

variable {m : ℕ} {S : MultiSimplicialSpace.{0} (m + 1)}

/-- A part of a part is a part. -/
theorem subsimplex_of_part {a b c : ℕ} {θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌}
    {η : (⦋c⦌ : SimplexCategory) ⟶ ⦋b⦌} {κ : (⦋c⦌ : SimplexCategory) ⟶ ⦋a⦌} {Q : S.Simplices a}
    {σ : S.Simplices b} (e : subsimplex θ Q = σ) (h : η ≫ θ = κ) :
    subsimplex κ Q = subsimplex η σ := by
  rw [← h, ← e]
  exact (subsimplex_subsimplex θ η Q).symm

/-- A vertex of a part is a vertex. -/
theorem simplexVertex_of_part {a b : ℕ} {θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌} {Q : S.Simplices a}
    {σ : S.Simplices b} (e : subsimplex θ Q = σ) (i : Fin (b + 1)) {s : S.Simplices 0}
    (h : simplexVertex i σ = s) : simplexVertex (θ.toOrderHom i) Q = s := by
  rw [← simplexVertex_subsimplex, e, h]

/-- A triangle in a simplex exhibits a composite when its edges are the given ones. -/
theorem isComposite_subsimplex {a : ℕ} (Q : S.Simplices a)
    (θ : (⦋2⦌ : SimplexCategory) ⟶ ⦋a⦌) {x y z : S.Object} {p : (Hom x y).Object}
    {q : (Hom y z).Object} {r : (Hom x z).Object}
    (h₂ : subsimplex (SimplexCategory.δ (2 : Fin 3) ≫ θ) Q = p.1)
    (h₀ : subsimplex (SimplexCategory.δ (0 : Fin 3) ≫ θ) Q = q.1)
    (h₁ : subsimplex (SimplexCategory.δ (1 : Fin 3) ≫ θ) Q = r.1) :
    IsComposite p q r (subsimplex θ Q) :=
  ⟨(subsimplex_subsimplex θ _ Q).trans h₂, (subsimplex_subsimplex θ _ Q).trans h₀,
    (subsimplex_subsimplex θ _ Q).trans h₁⟩

end Parts

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)} {x y z w : X.Object}

/-- The edge between two vertices of a simplex, as a morphism between them. -/
def polygonEdge {a : ℕ} {v : Fin (a + 1) → X.Object} {Q : X.Simplices a}
    (hQ : ∀ i, simplexVertex i Q = objectSimplex (v i) (MultiSimplex.zero (n + 1)))
    (i j : Fin (a + 1)) (h : i ≤ j) : (Hom (v i) (v j)).Object :=
  Object.map (chainArrow (a := ⦋a⦌) (SimplexCategory.mkOfLe i j h) v)
    (show (chainSpace (a := ⦋a⦌) v).Object from ⟨Q, mem_chainSubcomplex_of_simplexVertex hQ⟩)

theorem IsNFoldSegalSpace.isSegalSpace_direction_zero (hN : X.IsNFoldSegalSpace) :
    ∀ l, (X.direction 0 l).IsSegalSpace :=
  fun l ↦ hN.isSegal 0 l

variable (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)

/-- The category of 1-morphisms between two objects and components of 2-morphisms. -/
@[reducible]
noncomputable def homCategory (x y : X.Object) : Category.{0} (Hom x y).Object :=
  componentCategory (isInjectivelyFibrant_hom x y hX)
    fun l ↦ (hN.hom hX x y).isSegal 0 l

variable {p p' p'' : (Hom x y).Object} {q q' q'' : (Hom y z).Object}
  {r r' r'' : (Hom x z).Object} {σ σ' σ'' : X.Simplices 2}

include hX hN in
private theorem existsUnique_hcomp (hσ : IsComposite p q r σ) (hσ' : IsComposite p' q' r' σ')
    (φ : SSet.π₀ ((Hom p p').obj (op (MultiSimplex.zero n))))
    (ψ : SSet.π₀ ((Hom q q').obj (op (MultiSimplex.zero n)))) :
    ∃! χ : SSet.π₀ ((Hom r r').obj (op (MultiSimplex.zero n))), ∀ (f : (Hom p p').Object)
      (g : (Hom q q').Object) (h : (Hom r r').Object), IsHComp hσ hσ' f g h →
        SSet.π₀.mk f = φ → SSet.π₀.mk g = ψ → SSet.π₀.mk h = χ := by
  obtain ⟨f, rfl⟩ := φ.mk_surjective
  obtain ⟨g, rfl⟩ := ψ.mk_surjective
  obtain ⟨h, H⟩ := exists_isHComp hX hN.isSegalSpace_direction_zero hσ hσ' f g
  exact ⟨SSet.π₀.mk h,
    fun _ _ _ H' hf hg ↦ H'.π₀_mk_eq hX hN.isSegalSpace_direction_zero H hf hg,
    fun χ hχ ↦ (hχ f g h H rfl rfl).symm⟩

/-- The horizontal composite of components of 2-morphisms along two triangles. -/
noncomputable def hcompClass (hσ : IsComposite p q r σ) (hσ' : IsComposite p' q' r' σ')
    (φ : SSet.π₀ ((Hom p p').obj (op (MultiSimplex.zero n))))
    (ψ : SSet.π₀ ((Hom q q').obj (op (MultiSimplex.zero n)))) :
    SSet.π₀ ((Hom r r').obj (op (MultiSimplex.zero n))) :=
  (existsUnique_hcomp hX hN hσ hσ' φ ψ).choose

/-- A cell over two triangles exhibits the horizontal composite. -/
theorem hcompClass_eq {hσ : IsComposite p q r σ} {hσ' : IsComposite p' q' r' σ'}
    {f : (Hom p p').Object} {g : (Hom q q').Object} {h : (Hom r r').Object}
    (H : IsHComp hσ hσ' f g h) :
    hcompClass hX hN hσ hσ' (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk h :=
  ((existsUnique_hcomp hX hN hσ hσ' _ _).choose_spec.1 f g h H rfl rfl).symm

/-- The triangles exhibiting a composite. -/
abbrev Triangle (p : (Hom x y).Object) (q : (Hom y z).Object) (r : (Hom x z).Object) : Type :=
  {σ : X.Simplices 2 // IsComposite p q r σ}

/-- The degenerate triangle on the left of a morphism. -/
def leftTriangle (q : (Hom x y).Object) : Triangle (identity x) q q :=
  ⟨degeneracy 0 q.1, by
    have e : subsimplex (SimplexCategory.δ (2 : Fin 3))
        (subsimplex (SimplexCategory.σ (0 : Fin 2)) q.1) = (identity x).1 := by
      refine (subsimplex_subsimplex _ _ q.1).trans ((congrArg (subsimplex · q.1)
        (show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)).trans ?_)
      refine (subsimplex_subsimplex _ _ q.1).symm.trans ?_
      exact (congrArg (subsimplex (SimplexCategory.σ (0 : Fin 1))) (simplexVertex_hom q 0)).trans
        (map_degenerate_self x _)
    refine ⟨e, ?_, ?_⟩ <;>
    · refine (subsimplex_subsimplex _ _ q.1).trans
        ((congrArg (subsimplex · q.1) (show _ = 𝟙 _ by decide)).trans ?_)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (X.slice.map_id _) _) _) q.1⟩

/-- The degenerate triangle on the right of a morphism. -/
def rightTriangle (p : (Hom x y).Object) : Triangle p (identity y) p :=
  ⟨degeneracy 1 p.1, by
    have e : subsimplex (SimplexCategory.δ (0 : Fin 3))
        (subsimplex (SimplexCategory.σ (1 : Fin 2)) p.1) = (identity y).1 := by
      refine (subsimplex_subsimplex _ _ p.1).trans ((congrArg (subsimplex · p.1)
        (show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)).trans ?_)
      refine (subsimplex_subsimplex _ _ p.1).symm.trans ?_
      exact (congrArg (subsimplex (SimplexCategory.σ (0 : Fin 1))) (simplexVertex_hom p 1)).trans
        (map_degenerate_self y _)
    refine ⟨?_, e, ?_⟩ <;>
    · refine (subsimplex_subsimplex _ _ p.1).trans
        ((congrArg (subsimplex · p.1) (show _ = 𝟙 _ by decide)).trans ?_)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (X.slice.map_id _) _) _) p.1⟩

/-- The calculus of triangles of an injectively fibrant `n`-fold Segal space. -/
noncomputable def triangleCalculus : TriangleCalculus where
  Obj := X.Object
  Arr x y := (Hom x y).Object
  cat x y := homCategory hX hN x y
  unit := identity
  Tri p q r := Triangle p q r
  hcomp t t' φ ψ := hcompClass hX hN t.2 t'.2 φ ψ
  hcomp_id t := hcompClass_eq hX hN (isHComp_identity t.2)
  hcomp_comp {x y z p p' p'' q q' q'' r r' r''} t t' t'' φ ψ φ' ψ' := by
    obtain ⟨f, rfl⟩ := φ.mk_surjective
    obtain ⟨g, rfl⟩ := ψ.mk_surjective
    obtain ⟨f', rfl⟩ := φ'.mk_surjective
    obtain ⟨g', rfl⟩ := ψ'.mk_surjective
    have hS : ∀ x y : X.Object, ∀ l, ((Hom x y).direction 0 l).IsSegalSpace :=
      fun x y l ↦ (hN.hom hX x y).isSegal 0 l
    have hY := fun x y : X.Object ↦ isInjectivelyFibrant_hom x y hX
    obtain ⟨f'', A, hA⟩ := exists_isComposite_of_isSegalSpace (hY x y) (hS x y) f f'
    obtain ⟨g'', B, hB⟩ := exists_isComposite_of_isSegalSpace (hY y z) (hS y z) g g'
    obtain ⟨h, H⟩ := exists_isHComp hX hN.isSegalSpace_direction_zero t.2 t'.2 f g
    obtain ⟨h', H'⟩ := exists_isHComp hX hN.isSegalSpace_direction_zero t'.2 t''.2 f' g'
    obtain ⟨h₂, h₀, h₁, P, hP, H₁, e₂, e₀⟩ :=
      H.exists_comp hX hN.isSegalSpace_direction_zero H' hA hB
    change componentComp (hY x z) (hS x z) _ _ =
      hcompClass hX hN t.2 t''.2 (componentComp (hY x y) (hS x y) _ _)
        (componentComp (hY y z) (hS y z) _ _)
    rw [hcompClass_eq hX hN H, hcompClass_eq hX hN H', componentComp_eq _ _ hA,
      componentComp_eq _ _ hB, hcompClass_eq hX hN H₁, ← e₂, ← e₀, componentComp_eq _ _ hP]
  left := leftTriangle
  right := rightTriangle
  left_unit x := Subtype.ext
    ((degeneracy_degenerate x 0).trans (degeneracy_degenerate x 1).symm)
  hcomp_left ψ := by
    obtain ⟨g, rfl⟩ := ψ.mk_surjective
    exact hcompClass_eq hX hN (isHComp_degeneracy_zero g _ _)
  hcomp_right φ := by
    obtain ⟨f, rfl⟩ := φ.mk_surjective
    exact hcompClass_eq hX hN (isHComp_degeneracy_one f _ _)
  IsTetra t₀ t₁ t₂ t₃ := ∃ T : X.Simplices 3,
    face 0 T = t₀.1 ∧ face 1 T = t₁.1 ∧ face 2 T = t₂.1 ∧ face 3 T = t₃.1
  assoc {x y z w p p' q q' s s' pq pq' qs qs' r r' t₀ t₁ t₂ t₃ t₀' t₁' t₂' t₃'} H H' φ ψ χ := by
    obtain ⟨f, rfl⟩ := φ.mk_surjective
    obtain ⟨g, rfl⟩ := ψ.mk_surjective
    obtain ⟨k, rfl⟩ := χ.mk_surjective
    obtain ⟨T, hT⟩ := H
    obtain ⟨T', hT'⟩ := H'
    obtain ⟨a, b, c, Ha, Hc, Hb, Hc'⟩ := exists_isHComp_assoc hX hN.isSegalSpace_direction_zero
      t₀.2 t₁.2 t₂.2 t₃.2 t₀'.2 t₁'.2 t₂'.2 t₃'.2 hT hT' f g k
    rw [hcompClass_eq hX hN Ha, hcompClass_eq hX hN Hc, hcompClass_eq hX hN Hb,
      hcompClass_eq hX hN Hc']
  isTetra_left t := by
    refine ⟨degeneracy 0 t.1, ?_, ?_, ?_, ?_⟩
    · exact (subsimplex_subsimplex _ _ t.1).trans
        ((congrArg (subsimplex · t.1) (show _ = 𝟙 _ by decide)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (X.slice.map_id _) _) _) t.1))
    · exact (subsimplex_subsimplex _ _ t.1).trans
        ((congrArg (subsimplex · t.1) (show _ = 𝟙 _ by decide)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (X.slice.map_id _) _) _) t.1))
    · exact (subsimplex_subsimplex _ _ t.1).trans ((congrArg (subsimplex · t.1)
        (show _ = SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) by decide)).trans
          ((subsimplex_subsimplex _ _ t.1).symm.trans (congrArg (degeneracy 0) t.2.2.2)))
    · exact (subsimplex_subsimplex _ _ t.1).trans ((congrArg (subsimplex · t.1)
        (show _ = SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide)).trans
          ((subsimplex_subsimplex _ _ t.1).symm.trans (congrArg (degeneracy 0) t.2.1)))
  isTetra_middle t := by
    refine ⟨degeneracy 1 t.1, ?_, ?_, ?_, ?_⟩
    · exact (subsimplex_subsimplex _ _ t.1).trans ((congrArg (subsimplex · t.1)
        (show _ = SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) by decide)).trans
          ((subsimplex_subsimplex _ _ t.1).symm.trans (congrArg (degeneracy 0) t.2.2.1)))
    · exact (subsimplex_subsimplex _ _ t.1).trans
        ((congrArg (subsimplex · t.1) (show _ = 𝟙 _ by decide)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (X.slice.map_id _) _) _) t.1))
    · exact (subsimplex_subsimplex _ _ t.1).trans
        ((congrArg (subsimplex · t.1) (show _ = 𝟙 _ by decide)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (X.slice.map_id _) _) _) t.1))
    · exact (subsimplex_subsimplex _ _ t.1).trans ((congrArg (subsimplex · t.1)
        (show _ = SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide)).trans
          ((subsimplex_subsimplex _ _ t.1).symm.trans (congrArg (degeneracy 1) t.2.1)))
  isTetra_right t := by
    refine ⟨degeneracy 2 t.1, ?_, ?_, ?_, ?_⟩
    · exact (subsimplex_subsimplex _ _ t.1).trans ((congrArg (subsimplex · t.1)
        (show _ = SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) by decide)).trans
          ((subsimplex_subsimplex _ _ t.1).symm.trans (congrArg (degeneracy 1) t.2.2.1)))
    · exact (subsimplex_subsimplex _ _ t.1).trans ((congrArg (subsimplex · t.1)
        (show _ = SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) by decide)).trans
          ((subsimplex_subsimplex _ _ t.1).symm.trans (congrArg (degeneracy 1) t.2.2.2)))
    · exact (subsimplex_subsimplex _ _ t.1).trans
        ((congrArg (subsimplex · t.1) (show _ = 𝟙 _ by decide)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (X.slice.map_id _) _) _) t.1))
    · exact (subsimplex_subsimplex _ _ t.1).trans
        ((congrArg (subsimplex · t.1) (show _ = 𝟙 _ by decide)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (X.slice.map_id _) _) _) t.1))
  exists_isTetra {x y z w p q s pq qs} t₀ t₃ := by
    obtain ⟨Q, e₁, e₂⟩ := exists_glue hX hN.isSegalSpace_direction_zero 1 1 1 t₃.1 t₀.1
      ((congrArg (subsimplex · t₃.1) (show frontOverlap 1 1 = SimplexCategory.δ (0 : Fin 3) by
        decide)).trans (t₃.2.2.1.trans (((congrArg (subsimplex · t₀.1)
          (show backOverlap 1 1 = SimplexCategory.δ (2 : Fin 3) by decide)).trans t₀.2.1).symm)))
    have hQ : ∀ i, simplexVertex i Q =
        objectSimplex (![x, y, z, w] i) (MultiSimplex.zero (n + 1)) := fun i ↦ by
      fin_cases i
      · exact simplexVertex_of_part e₁ 0 (t₃.2.simplexVertex_eq 0)
      · exact simplexVertex_of_part e₁ 1 (t₃.2.simplexVertex_eq 1)
      · exact simplexVertex_of_part e₁ 2 (t₃.2.simplexVertex_eq 2)
      · exact simplexVertex_of_part e₂ 2 (t₀.2.simplexVertex_eq 2)
    refine ⟨polygonEdge hQ 0 3 (by decide),
      ⟨subsimplex (SimplexCategory.δ (1 : Fin 4)) Q, isComposite_subsimplex Q _
        ((subsimplex_of_part e₁ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t₃.2.2.2)
        ((subsimplex_of_part e₂ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans t₀.2.2.1)
        (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 4) 3 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.δ (2 : Fin 4)) Q, isComposite_subsimplex Q _
        ((subsimplex_of_part e₁ (η := SimplexCategory.δ (2 : Fin 3)) (by decide)).trans t₃.2.1)
        ((subsimplex_of_part e₂ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t₀.2.2.2)
        (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 4) 3 _ by decide))⟩,
      Q, (congrArg (subsimplex · Q) (show _ = backPart 1 1 1 by decide)).trans e₂, rfl, rfl,
      (congrArg (subsimplex · Q) (show _ = frontPart 1 1 1 by decide)).trans e₁⟩
  exists_extend_left {x₀ x₁ x₂ x₃ x₄ a₀₁ a₁₂ a₂₃ a₃₄ a₀₂ a₁₃ a₂₄ a₁₄ t₂₃₄ t₁₃₄ t₁₂₄ t₁₂₃} t H := by
    obtain ⟨T, hT₀, hT₁, hT₂, hT₃⟩ := H
    obtain ⟨Q, e₁, e₂⟩ := exists_glue hX hN.isSegalSpace_direction_zero 1 1 2 t.1 T
      ((congrArg (subsimplex · t.1) (show frontOverlap 1 1 = SimplexCategory.δ (0 : Fin 3) by
        decide)).trans (t.2.2.1.trans (((subsimplex_of_part (Q := T) hT₃
          (η := SimplexCategory.δ (2 : Fin 3)) (by decide)).trans t₁₂₃.2.1).symm)))
    have hQ : ∀ i, simplexVertex i Q =
        objectSimplex (![x₀, x₁, x₂, x₃, x₄] i) (MultiSimplex.zero (n + 1)) := fun i ↦ by
      fin_cases i
      · exact simplexVertex_of_part e₁ 0 (t.2.simplexVertex_eq 0)
      · exact simplexVertex_of_part e₁ 1 (t.2.simplexVertex_eq 1)
      · exact simplexVertex_of_part e₁ 2 (t.2.simplexVertex_eq 2)
      · exact simplexVertex_of_part e₂ 2
          (simplexVertex_of_part hT₃ 2 (t₁₂₃.2.simplexVertex_eq 2))
      · exact simplexVertex_of_part e₂ 3
          (simplexVertex_of_part hT₀ 2 (t₂₃₄.2.simplexVertex_eq 2))
    have back : ∀ (i : Fin 4) {b : ℕ} {η : (⦋b⦌ : SimplexCategory) ⟶ ⦋2⦌}
        {κ : (⦋b⦌ : SimplexCategory) ⟶ ⦋4⦌} {τ : X.Simplices 2}, face i T = τ →
        η ≫ SimplexCategory.δ i ≫ SimplexCategory.δ (0 : Fin 5) = κ →
        subsimplex κ Q = subsimplex η τ := fun i _ η κ τ hτ hκ ↦
      subsimplex_of_part ((subsimplex_of_part ((congrArg (subsimplex · Q)
        (show SimplexCategory.δ (0 : Fin 5) = backPart 1 1 2 by decide)).trans e₂) rfl).trans hτ) hκ
    refine ⟨polygonEdge hQ 0 3 (by decide), polygonEdge hQ 0 4 (by decide),
      ⟨subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 1 3 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _ ((subsimplex_of_part e₁ (η := SimplexCategory.δ (2 : Fin 3))
          (by decide)).trans t.2.1)
          ((back 3 hT₃ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t₁₂₃.2.2.2)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 5) 3 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 2 3 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _ ((subsimplex_of_part e₁ (η := SimplexCategory.δ (1 : Fin 3))
          (by decide)).trans t.2.2.2)
          ((back 3 hT₃ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans t₁₂₃.2.2.1)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 5) 3 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 1 4 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _ ((subsimplex_of_part e₁ (η := SimplexCategory.δ (2 : Fin 3))
          (by decide)).trans t.2.1)
          ((back 1 hT₁ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t₁₃₄.2.2.2)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 5) 4 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 2 4 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _ ((subsimplex_of_part e₁ (η := SimplexCategory.δ (1 : Fin 3))
          (by decide)).trans t.2.2.2)
          ((back 0 hT₀ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t₂₃₄.2.2.2)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 5) 4 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 3 4 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 5) 3 _ by decide))
          ((back 0 hT₀ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans t₂₃₄.2.2.1)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 5) 4 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.δ (2 : Fin 5)) Q, ?_, ?_, ?_, ?_⟩,
      ⟨subsimplex (SimplexCategory.δ (3 : Fin 5)) Q, ?_, ?_, ?_, ?_⟩,
      ⟨subsimplex (SimplexCategory.δ (1 : Fin 5)) Q, ?_, ?_, ?_, ?_⟩,
      ⟨subsimplex (SimplexCategory.δ (4 : Fin 5)) Q, ?_, ?_, ?_, ?_⟩⟩
    all_goals refine (subsimplex_subsimplex _ _ Q).trans ?_
    all_goals first
      | exact congrArg (subsimplex · Q) (by decide)
      | exact (subsimplex_of_part e₁ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t.1)
      | exact (back 0 hT₀ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t₂₃₄.1)
      | exact (back 1 hT₁ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t₁₃₄.1)
      | exact (back 2 hT₂ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t₁₂₄.1)
      | exact (back 3 hT₃ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t₁₂₃.1)
  exists_extend_right {x₀ x₁ x₂ x₃ x₄ a₀₁ a₁₂ a₂₃ a₃₄ a₀₂ a₁₃ a₂₄ a₀₃ t₁₂₃ t₀₂₃ t₀₁₃ t₀₁₂} t H := by
    obtain ⟨T, hT₀, hT₁, hT₂, hT₃⟩ := H
    obtain ⟨Q, e₁, e₂⟩ := exists_glue hX hN.isSegalSpace_direction_zero 2 1 1 T t.1
      (((subsimplex_of_part (Q := T) hT₀ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans
        t₁₂₃.2.2.1).trans ((congrArg (subsimplex · t.1)
          (show backOverlap 1 1 = SimplexCategory.δ (2 : Fin 3) by decide)).trans t.2.1).symm)
    have hQ : ∀ i, simplexVertex i Q =
        objectSimplex (![x₀, x₁, x₂, x₃, x₄] i) (MultiSimplex.zero (n + 1)) := fun i ↦ by
      fin_cases i
      · exact simplexVertex_of_part e₁ 0
          (simplexVertex_of_part hT₃ 0 (t₀₁₂.2.simplexVertex_eq 0))
      · exact simplexVertex_of_part e₁ 1
          (simplexVertex_of_part hT₃ 1 (t₀₁₂.2.simplexVertex_eq 1))
      · exact simplexVertex_of_part e₂ 0 (t.2.simplexVertex_eq 0)
      · exact simplexVertex_of_part e₂ 1 (t.2.simplexVertex_eq 1)
      · exact simplexVertex_of_part e₂ 2 (t.2.simplexVertex_eq 2)
    have front : ∀ (i : Fin 4) {b : ℕ} {η : (⦋b⦌ : SimplexCategory) ⟶ ⦋2⦌}
        {κ : (⦋b⦌ : SimplexCategory) ⟶ ⦋4⦌} {τ : X.Simplices 2}, face i T = τ →
        η ≫ SimplexCategory.δ i ≫ SimplexCategory.δ (4 : Fin 5) = κ →
        subsimplex κ Q = subsimplex η τ := fun i _ η κ τ hτ hκ ↦
      subsimplex_of_part ((subsimplex_of_part ((congrArg (subsimplex · Q)
        (show SimplexCategory.δ (4 : Fin 5) = frontPart 2 1 1 by decide)).trans e₁) rfl).trans hτ)
          hκ
    refine ⟨polygonEdge hQ 1 4 (by decide), polygonEdge hQ 0 4 (by decide),
      ⟨subsimplex (SimplexCategory.mkOfLeComp (1 : Fin 5) 3 4 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _
          ((front 0 hT₀ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t₁₂₃.2.2.2)
          ((subsimplex_of_part e₂ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans t.2.2.1)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (1 : Fin 5) 4 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.mkOfLeComp (1 : Fin 5) 2 4 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _
          ((front 0 hT₀ (η := SimplexCategory.δ (2 : Fin 3)) (by decide)).trans t₁₂₃.2.1)
          ((subsimplex_of_part e₂ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t.2.2.2)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (1 : Fin 5) 4 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 3 4 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _
          ((front 1 hT₁ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t₀₂₃.2.2.2)
          ((subsimplex_of_part e₂ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans t.2.2.1)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 5) 4 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 2 4 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _
          ((front 3 hT₃ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t₀₁₂.2.2.2)
          ((subsimplex_of_part e₂ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans t.2.2.2)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 5) 4 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 1 4 (by decide) (by decide)) Q,
        isComposite_subsimplex Q _
          ((front 3 hT₃ (η := SimplexCategory.δ (2 : Fin 3)) (by decide)).trans t₀₁₂.2.1)
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (1 : Fin 5) 4 _ by decide))
          (congrArg (subsimplex · Q) (show _ = SimplexCategory.mkOfLe (0 : Fin 5) 4 _ by decide))⟩,
      ⟨subsimplex (SimplexCategory.δ (2 : Fin 5)) Q, ?_, ?_, ?_, ?_⟩,
      ⟨subsimplex (SimplexCategory.δ (3 : Fin 5)) Q, ?_, ?_, ?_, ?_⟩,
      ⟨subsimplex (SimplexCategory.δ (1 : Fin 5)) Q, ?_, ?_, ?_, ?_⟩,
      ⟨subsimplex (SimplexCategory.δ (0 : Fin 5)) Q, ?_, ?_, ?_, ?_⟩⟩
    all_goals refine (subsimplex_subsimplex _ _ Q).trans ?_
    all_goals first
      | exact congrArg (subsimplex · Q) (by decide)
      | exact (subsimplex_of_part e₂ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t.1)
      | exact (front 0 hT₀ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t₁₂₃.1)
      | exact (front 1 hT₁ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t₀₂₃.1)
      | exact (front 2 hT₂ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t₀₁₃.1)
      | exact (front 3 hT₃ (η := 𝟙 _) (by decide)).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (X.slice.map_id _) _) _) t₀₁₂.1)

end Canon.MultiSimplicialSpace
