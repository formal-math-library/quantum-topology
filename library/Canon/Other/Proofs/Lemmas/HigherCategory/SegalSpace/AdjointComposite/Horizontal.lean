import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPairMap
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ChainPair
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ComponentCategory

/-!
# Horizontal composites of 2-morphisms along triangles

A cell over chains of two morphisms with given ends, two triangles, has two short edges and a
long one; the components of the short edges determine that of the long one, compatibly with
vertical composites, degeneracies and tetrahedra.

## Main results

* `Canon.MultiSimplicialSpace.exists_isHComp`, `IsHComp.π₀_mk_eq`, `IsHComp.exists_comp`,
  `exists_isHComp_assoc`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (lift fst snd lift_fst lift_snd)

namespace Canon.MultiSimplicialSpace

/-- The vertices of a triangle exhibiting a composite. -/
theorem IsComposite.simplexVertex_eq {m : ℕ} {S : MultiSimplicialSpace.{0} (m + 1)}
    {x y z : S.Object} {f : (Hom x y).Object} {g : (Hom y z).Object} {h : (Hom x z).Object}
    {σ : S.Simplices 2} (hσ : IsComposite f g h σ) (e : Fin 3) :
    simplexVertex e σ = objectSimplex (![x, y, z] e) (MultiSimplex.zero m) := by
  have key : ∀ (j : Fin 3) (i : Fin 2) {a b : S.Object} (u : (Hom a b).Object), face j σ = u.1 →
      simplexVertex ((SimplexCategory.δ j).toOrderHom i) σ =
        objectSimplex (![a, b] i) (MultiSimplex.zero m) := fun j i a b u hu ↦
    (simplexVertex_subsimplex (SimplexCategory.δ j) i σ).symm.trans
      ((congrArg (simplexVertex i) hu).trans (simplexVertex_hom u i))
  have h₀ := key 2 0 f hσ.1
  have h₁ := key 0 0 g hσ.2.1
  have h₂ := key 0 1 g hσ.2.1
  rw [show (SimplexCategory.δ (2 : Fin 3)).toOrderHom 0 = (0 : Fin 3) by decide] at h₀
  rw [show (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 = (1 : Fin 3) by decide] at h₁
  rw [show (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1 = (2 : Fin 3) by decide] at h₂
  fin_cases e
  · exact h₀
  · exact h₁
  · exact h₂

/-- The vertices of the image of a simplex with given vertices. -/
theorem simplexVertex_map_eq {m : ℕ} {S T : MultiSimplicialSpace.{0} (m + 1)} (F : S ⟶ T) {a : ℕ}
    {e : Fin (a + 1)} {σ : S.Simplices a} {s : S.Object}
    (h : simplexVertex e σ = objectSimplex s (MultiSimplex.zero m)) :
    simplexVertex e (Object.map (sliceMap F _) σ) =
      objectSimplex (s.map F) (MultiSimplex.zero m) :=
  (subsimplex_map F _ σ).trans ((congrArg _ h).trans (map_degenerate F s _))

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)} {x y z w : X.Object}

/-- Simplices with prescribed vertices are chains. -/
theorem mem_chainSubcomplex_of_simplexVertex {a : ℕ} {v : Fin (a + 1) → X.Object}
    {σ : X.Simplices a}
    (h : ∀ i, simplexVertex i σ = objectSimplex (v i) (MultiSimplex.zero (n + 1))) :
    σ ∈ (chainSubcomplex (a := ⦋a⦌) v (MultiSimplex.zero (n + 1))).obj _ := by
  refine (mem_chainSubcomplex_iff _ _ _).2 fun i ↦ (h i).trans ?_
  exact (Functor.map_id_apply _ _ _).symm.trans
    (congrArg (fun θ ↦ ((X.slice.obj (op ⦋0⦌)).obj _).map θ _) (Subsingleton.elim _ _))

/-- A triangle exhibiting a composite, as an object of the chains through its vertices. -/
def triangleObject {f : (Hom x y).Object} {g : (Hom y z).Object} {h : (Hom x z).Object}
    {σ : X.Simplices 2} (hσ : IsComposite f g h σ) :
    (chainSpace (a := ⦋2⦌) ![x, y, z]).Object :=
  ⟨σ, mem_chainSubcomplex_of_simplexVertex hσ.simplexVertex_eq⟩

/-- The first edge of a chain of two morphisms. -/
def firstEdge (x y z : X.Object) : chainSpace (a := ⦋2⦌) ![x, y, z] ⟶ Hom x y :=
  chainArrow (a := ⦋2⦌) (SimplexCategory.δ (2 : Fin 3)) ![x, y, z]

/-- The second edge of a chain of two morphisms. -/
def secondEdge (x y z : X.Object) : chainSpace (a := ⦋2⦌) ![x, y, z] ⟶ Hom y z :=
  chainArrow (a := ⦋2⦌) (SimplexCategory.δ (0 : Fin 3)) ![x, y, z]

/-- The long edge of a chain of two morphisms. -/
def longEdge (x y z : X.Object) : chainSpace (a := ⦋2⦌) ![x, y, z] ⟶ Hom x z :=
  chainArrow (a := ⦋2⦌) (SimplexCategory.δ (1 : Fin 3)) ![x, y, z]

variable {p p' p'' : (Hom x y).Object} {q q' q'' : (Hom y z).Object}
  {r r' r'' : (Hom x z).Object} {σ σ' σ'' : X.Simplices 2}

/-- Some cell over the chains between two triangles has edges `f`, `g` and long edge `h`. -/
def IsHComp (hσ : IsComposite p q r σ) (hσ' : IsComposite p' q' r' σ') (f : (Hom p p').Object)
    (g : (Hom q q').Object) (h : (Hom r r').Object) : Prop :=
  ∃ W : Simplices (chainSpace (a := ⦋2⦌) ![x, y, z]) 1,
    simplexVertex 0 W = objectSimplex (triangleObject hσ) (MultiSimplex.zero n) ∧
    simplexVertex 1 W = objectSimplex (triangleObject hσ') (MultiSimplex.zero n) ∧
    Object.map (sliceMap (firstEdge x y z) _) W = f.1 ∧
    Object.map (sliceMap (secondEdge x y z) _) W = g.1 ∧
    Object.map (sliceMap (longEdge x y z) _) W = h.1

theorem triangleObject_firstEdge (hσ : IsComposite p q r σ) :
    (triangleObject hσ).map (firstEdge x y z) = p :=
  Subtype.ext hσ.1

theorem triangleObject_secondEdge (hσ : IsComposite p q r σ) :
    (triangleObject hσ).map (secondEdge x y z) = q :=
  Subtype.ext hσ.2.1

theorem triangleObject_longEdge (hσ : IsComposite p q r σ) :
    (triangleObject hσ).map (longEdge x y z) = r :=
  Subtype.ext hσ.2.2

/-- Horizontal composites exist. -/
theorem exists_isHComp (hX : IsInjectivelyFibrant X) (hS : ∀ l, (X.direction 0 l).IsSegalSpace)
    (hσ : IsComposite p q r σ) (hσ' : IsComposite p' q' r' σ') (f : (Hom p p').Object)
    (g : (Hom q q').Object) : ∃ h, IsHComp hσ hσ' f g h := by
  obtain ⟨W, hv, hW⟩ := exists_lift_vertices (hasLiftingProperty_pairEdges hX hS ![x, y, z])
    ![triangleObject hσ, triangleObject hσ'] (a := 1)
    (show Simplices (Hom x y ⊗ Hom y z) 1 from (f.1, g.1)) fun e ↦ by
      apply Prod.ext
      · refine (simplexVertex_hom f e).trans ?_
        fin_cases e
        · exact (congrArg (objectSimplex · _) (triangleObject_firstEdge hσ)).symm
        · exact (congrArg (objectSimplex · _) (triangleObject_firstEdge hσ')).symm
      · refine (simplexVertex_hom g e).trans ?_
        fin_cases e
        · exact (congrArg (objectSimplex · _) (triangleObject_secondEdge hσ)).symm
        · exact (congrArg (objectSimplex · _) (triangleObject_secondEdge hσ')).symm
  obtain ⟨h, hh⟩ := exists_hom_of_vertices (x := r) (y := r')
    (Object.map (sliceMap (longEdge x y z) _) W)
    ((simplexVertex_map_eq _ (hv 0)).trans
      (congrArg (objectSimplex · _) (triangleObject_longEdge hσ)))
    ((simplexVertex_map_eq _ (hv 1)).trans
      (congrArg (objectSimplex · _) (triangleObject_longEdge hσ')))
  exact ⟨h, W, hv 0, hv 1, congrArg Prod.fst hW, congrArg Prod.snd hW, hh.symm⟩

/-- The components of the short edges determine that of the long one. -/
theorem IsHComp.π₀_mk_eq (hX : IsInjectivelyFibrant X)
    (hS : ∀ l, (X.direction 0 l).IsSegalSpace) {hσ : IsComposite p q r σ}
    {hσ' : IsComposite p' q' r' σ'} {f f₁ : (Hom p p').Object} {g g₁ : (Hom q q').Object}
    {h h₁ : (Hom r r').Object} (H : IsHComp hσ hσ' f g h) (H₁ : IsHComp hσ hσ' f₁ g₁ h₁)
    (hf : SSet.π₀.mk f = SSet.π₀.mk f₁) (hg : SSet.π₀.mk g = SSet.π₀.mk g₁) :
    SSet.π₀.mk h = SSet.π₀.mk h₁ := by
  obtain ⟨W, hW₀, hW₁, hWf, hWg, hWh⟩ := H
  obtain ⟨V, hV₀, hV₁, hVf, hVg, hVh⟩ := H₁
  obtain ⟨a, ha⟩ := exists_hom_of_vertices W hW₀ hW₁
  obtain ⟨b, hb⟩ := exists_hom_of_vertices V hV₀ hV₁
  subst ha hb
  have key : ∀ {s s' : (chainSpace (a := ⦋2⦌) ![x, y, z]).Object} {p p' : (Hom x y).Object}
      {q q' : (Hom y z).Object} {r r' : (Hom x z).Object}, s.map (firstEdge x y z) = p →
      s'.map (firstEdge x y z) = p' → s.map (secondEdge x y z) = q →
      s'.map (secondEdge x y z) = q' → s.map (longEdge x y z) = r →
      s'.map (longEdge x y z) = r' → ∀ (a b : (Hom s s').Object) {f f₁ : (Hom p p').Object}
      {g g₁ : (Hom q q').Object} {h h₁ : (Hom r r').Object},
      Object.map (sliceMap (firstEdge x y z) _) a.1 = f.1 →
      Object.map (sliceMap (firstEdge x y z) _) b.1 = f₁.1 →
      Object.map (sliceMap (secondEdge x y z) _) a.1 = g.1 →
      Object.map (sliceMap (secondEdge x y z) _) b.1 = g₁.1 →
      Object.map (sliceMap (longEdge x y z) _) a.1 = h.1 →
      Object.map (sliceMap (longEdge x y z) _) b.1 = h₁.1 →
      SSet.π₀.mk f = SSet.π₀.mk f₁ → SSet.π₀.mk g = SSet.π₀.mk g₁ →
      SSet.π₀.mk h = SSet.π₀.mk h₁ := by
    rintro s s' _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl a b f f₁ g g₁ h h₁ ef ef' eg eg' eh eh' hf hg
    let C := chainSpace (a := ⦋2⦌) ![x, y, z]
    have hC : IsInjectivelyFibrant C := isInjectivelyFibrant_chainSpace hX hS _
    have hY : IsInjectivelyFibrant (Hom x y ⊗ Hom y z) :=
      isInjectivelyFibrant_tensor (isInjectivelyFibrant_hom x y hX)
        (isInjectivelyFibrant_hom y z hX)
    have hp : IsLevelwiseWeakEquivalence (mapHom (pairEdges ![x, y, z]) s s') :=
      isLevelwiseWeakEquivalence_mapHom (isLevelwiseWeakEquivalence_pairEdges hX hS _)
        hC.kanComplex_obj hY.kanComplex_obj (fun k ↦ fibration_source_target hC k.unop)
        (fun k ↦ fibration_source_target hY k.unop) s s'
    have e : SSet.π₀.mk a = SSet.π₀.mk b := by
      refine (π₀_mk_map_iff hp).1 ?_
      refine Eq.trans ?_ ((π₀_mk_map (pairHom _ _ _ _) (x := (f, g)) (y := (f₁, g₁))
        (π₀_mk_pair hf hg)).trans ?_)
      · exact congrArg SSet.π₀.mk (Subtype.ext (Prod.ext ef eg))
      · exact congrArg SSet.π₀.mk (Subtype.ext (Prod.ext ef' eg')).symm
    have eh₂ : Object.map (mapHom (longEdge x y z) s s') a = h := Subtype.ext eh
    have eh₂' : Object.map (mapHom (longEdge x y z) s s') b = h₁ := Subtype.ext eh'
    rw [← eh₂, ← eh₂']
    exact π₀_mk_map _ e
  exact key (triangleObject_firstEdge hσ) (triangleObject_firstEdge hσ')
    (triangleObject_secondEdge hσ) (triangleObject_secondEdge hσ') (triangleObject_longEdge hσ)
    (triangleObject_longEdge hσ') a b hWf hVf hWg hVg hWh hVh hf hg

/-- Horizontal composites respect vertical composites. -/
theorem IsHComp.exists_comp (hX : IsInjectivelyFibrant X)
    (hS : ∀ l, (X.direction 0 l).IsSegalSpace) {hσ : IsComposite p q r σ}
    {hσ' : IsComposite p' q' r' σ'} {hσ'' : IsComposite p'' q'' r'' σ''}
    {f : (Hom p p').Object} {f' : (Hom p' p'').Object} {f'' : (Hom p p'').Object}
    {g : (Hom q q').Object} {g' : (Hom q' q'').Object} {g'' : (Hom q q'').Object}
    {h : (Hom r r').Object} {h' : (Hom r' r'').Object} (H : IsHComp hσ hσ' f g h)
    (H' : IsHComp hσ' hσ'' f' g' h') {A : (Hom x y).Simplices 2} {B : (Hom y z).Simplices 2}
    (hA : IsComposite f f' f'' A) (hB : IsComposite g g' g'' B) :
    ∃ (h₂ : (Hom r r').Object) (h₀ : (Hom r' r'').Object) (h₁ : (Hom r r'').Object)
      (P : (Hom x z).Simplices 2), IsComposite h₂ h₀ h₁ P ∧ IsHComp hσ hσ'' f'' g'' h₁ ∧
        SSet.π₀.mk h₂ = SSet.π₀.mk h ∧ SSet.π₀.mk h₀ = SSet.π₀.mk h' := by
  obtain ⟨P, hv, hP⟩ := exists_lift_vertices (hasLiftingProperty_pairEdges hX hS ![x, y, z])
    ![triangleObject hσ, triangleObject hσ', triangleObject hσ''] (a := 2)
    (show Simplices (Hom x y ⊗ Hom y z) 2 from (A, B)) fun e ↦ by
      apply Prod.ext
      · refine (hA.simplexVertex_eq e).trans ?_
        fin_cases e
        · exact (congrArg (objectSimplex · _) (triangleObject_firstEdge hσ)).symm
        · exact (congrArg (objectSimplex · _) (triangleObject_firstEdge hσ')).symm
        · exact (congrArg (objectSimplex · _) (triangleObject_firstEdge hσ'')).symm
      · refine (hB.simplexVertex_eq e).trans ?_
        fin_cases e
        · exact (congrArg (objectSimplex · _) (triangleObject_secondEdge hσ)).symm
        · exact (congrArg (objectSimplex · _) (triangleObject_secondEdge hσ')).symm
        · exact (congrArg (objectSimplex · _) (triangleObject_secondEdge hσ'')).symm
  have hPf : Object.map (sliceMap (firstEdge x y z) _) P = A := congrArg Prod.fst hP
  have hPg : Object.map (sliceMap (secondEdge x y z) _) P = B := congrArg Prod.snd hP
  have side : ∀ (i : Fin 3) {p₁ p₂ : (Hom x y).Object} {q₁ q₂ : (Hom y z).Object}
      {r₁ r₂ : (Hom x z).Object} {τ₁ τ₂ : X.Simplices 2} (h₁ : IsComposite p₁ q₁ r₁ τ₁)
      (h₂ : IsComposite p₂ q₂ r₂ τ₂) {u : (Hom p₁ p₂).Object} {v : (Hom q₁ q₂).Object},
      ![triangleObject hσ, triangleObject hσ', triangleObject hσ'']
        ((SimplexCategory.δ i).toOrderHom 0) = triangleObject h₁ →
      ![triangleObject hσ, triangleObject hσ', triangleObject hσ'']
        ((SimplexCategory.δ i).toOrderHom 1) = triangleObject h₂ →
      face i A = u.1 → face i B = v.1 →
      ∃ k, IsHComp h₁ h₂ u v k ∧
        k.1 = face i (Object.map (sliceMap (longEdge x y z) _) P) := by
    intro i p₁ p₂ q₁ q₂ r₁ r₂ τ₁ τ₂ h₁ h₂ u v e₀ e₁ eA eB
    have v₀ := (simplexVertex_subsimplex (SimplexCategory.δ i) 0 P).trans (hv _)
    have v₁ := (simplexVertex_subsimplex (SimplexCategory.δ i) 1 P).trans (hv _)
    rw [e₀] at v₀
    rw [e₁] at v₁
    obtain ⟨k, hk⟩ := exists_hom_of_vertices (x := r₁) (y := r₂)
      (Object.map (sliceMap (longEdge x y z) _) (face i P))
      ((simplexVertex_map_eq _ v₀).trans
        (congrArg (objectSimplex · _) (triangleObject_longEdge h₁)))
      ((simplexVertex_map_eq _ v₁).trans
        (congrArg (objectSimplex · _) (triangleObject_longEdge h₂)))
    refine ⟨k, ⟨face i P, v₀, v₁, ?_, ?_, hk.symm⟩, hk.trans (face_map _ i P).symm⟩
    · exact (face_map _ i P).symm.trans ((congrArg (face i) hPf).trans eA)
    · exact (face_map _ i P).symm.trans ((congrArg (face i) hPg).trans eB)
  obtain ⟨h₂, H₂, e₂⟩ := side 2 hσ hσ' (u := f) (v := g) rfl rfl hA.1 hB.1
  obtain ⟨h₀, H₀, e₀⟩ := side 0 hσ' hσ'' (u := f') (v := g') rfl rfl hA.2.1 hB.2.1
  obtain ⟨h₁, H₁, e₁⟩ := side 1 hσ hσ'' (u := f'') (v := g'') rfl rfl hA.2.2 hB.2.2
  exact ⟨h₂, h₀, h₁, Object.map (sliceMap (longEdge x y z) _) P, ⟨e₂.symm, e₀.symm, e₁.symm⟩,
    H₁, H₂.π₀_mk_eq hX hS H rfl rfl, H₀.π₀_mk_eq hX hS H' rfl rfl⟩

end Canon.MultiSimplicialSpace
