import Canon.Lemmas.MainEquivalence.StackBundles.LineQuadrics

/-!
# Dual pairs over a dual pair

Over a dual pair of a vector bundle the bundle is the sum of the kernel of the linear form and the
multiples of the vector.  In terms of this sum a second dual pair is a number `x` with a point of
the quadric of the kernel at `x`.

## Main definitions and results

* `LanglandsStatement.StackBundle.pairsQuadricMap`: the second dual pairs as points of the quadric,
  with `LanglandsStatement.StackBundle.bijective_pairsQuadricMap_map` and
  `LanglandsStatement.StackBundle.exists_pairsQuadricMap_obj_eq`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace LanglandsStatement.StackBundle

section Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : M} {ξ : Module.Dual R M}

/-- The linear form with a given restriction to the kernel of `ξ` and a given value on `v`. -/
def extendForm (h : ξ v = 1) (ζ : Module.Dual R (LinearMap.ker ξ)) (y : R) : Module.Dual R M :=
  ζ.comp ((LinearMap.fst R _ R).comp (kernelEquiv h).toLinearMap) + y • ξ

theorem extendForm_symm (h : ξ v = 1) (ζ : Module.Dual R (LinearMap.ker ξ)) (y : R)
    (w : LinearMap.ker ξ × R) : extendForm h ζ y ((kernelEquiv h).symm w) = ζ w.1 + w.2 * y := by
  have h₁ : (kernelEquiv h ((kernelEquiv h).symm w)).2 = w.2 := by rw [LinearEquiv.apply_symm_apply]
  have h₂ : ξ ((kernelEquiv h).symm w) = w.2 := h₁
  simp [extendForm, h₂, mul_comm y]

theorem extendForm_inj (h : ξ v = 1) {ζ ζ' : Module.Dual R (LinearMap.ker ξ)} {y y' : R}
    (e : extendForm h ζ y = extendForm h ζ' y') : ζ = ζ' ∧ y = y' := by
  have key (w : LinearMap.ker ξ × R) : ζ w.1 + w.2 * y = ζ' w.1 + w.2 * y' := by
    rw [← extendForm_symm h, e, extendForm_symm]
  exact ⟨LinearMap.ext fun u => by simpa using key (u, 0), by simpa using key (0, 1)⟩

theorem extendForm_restrict (h : ξ v = 1) (ζ : Module.Dual R M) :
    extendForm h (ζ.comp (LinearMap.ker ξ).subtype) (ζ v) = ζ := LinearMap.ext fun u => by
  obtain ⟨w, rfl⟩ := (kernelEquiv h).symm.surjective u
  rw [extendForm_symm]
  simp [kernelEquiv]

end Module

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {r : ℕ} (V : StackBundle X (r + 1))

/-- The splittings of the modules by dual pairs are natural. -/
theorem map_kernelEquiv_symm {P Q : (elementsPrestack X V.dualPairs).obj} (φ : P ⟶ Q)
    (w : V.kernel.module P × X.p.obj P.1) :
    V.map φ.val ((kernelEquiv P.2.2).symm w) =
      (kernelEquiv Q.2.2).symm (V.kernel.map φ w.1, (X.p.map φ.val).hom w.2) := by
  refine ((V.map φ.val).map_add _ _).trans (congrArg (V.map φ.val w.1.1 + ·) ?_)
  exact ((V.map φ.val).map_smulₛₗ _ _).trans (congrArg (_ • ·) (V.dualPairs_vector φ))

/-- The extensions of linear forms are natural. -/
theorem dualMap_extendForm {P Q : (elementsPrestack X V.dualPairs).obj} (φ : P ⟶ Q)
    (ζ : Module.Dual ((elementsPrestack X V.dualPairs).p.obj P) (V.kernel.module P))
    (y : X.p.obj P.1) : V.dualMap φ.val (extendForm P.2.2 ζ y) =
      extendForm Q.2.2 (V.kernel.dualMap φ ζ) ((X.p.map φ.val).hom y) := by
  refine V.linearMap_ext φ.val fun u => (V.dualMap_map _ _ _).trans ?_
  obtain ⟨w, rfl⟩ := (kernelEquiv P.2.2).symm.surjective u
  refine (congrArg (X.p.map φ.val).hom (extendForm_symm P.2.2 ζ y w)).trans (Eq.trans ?_
    ((congrArg (extendForm Q.2.2 _ _) (V.map_kernelEquiv_symm φ w)).trans
      (extendForm_symm Q.2.2 _ _ _)).symm)
  exact (map_add _ _ _).trans
    (congrArg₂ (· + ·) (V.kernel.dualMap_map φ ζ w.1).symm (map_mul _ _ _))

/-- **The dual pairs over a dual pair** are the points of the quadric of its kernel over the affine
line. -/
def pairsQuadricMap : (elementsPrestack (elementsPrestack (elementsPrestack X V.dualPairs)
      ((elementsPrestack X V.dualPairs).p ⋙ forget (CommAlgCat.{u} k)))
        V.kernel.lineQuadric).toBasedCategory ⥤ᵇ
    (elementsPrestack (elementsPrestack X V.dualPairs)
      ((elementsProj X V.dualPairs).toFunctor ⋙ V.dualPairs)).toBasedCategory where
  obj a := ⟨a.1.1, ⟨((kernelEquiv a.1.1.2.2).symm (a.2.1.1, a.1.2),
    extendForm a.1.1.2.2 a.2.1.2.1 (a.2.1.2.2 ())), (extendForm_symm _ _ _ _).trans
      ((congrArg (_ + ·) (Fintype.sum_unique _).symm).trans a.2.2)⟩⟩
  map {a b} φ := ⟨φ.1.1, Subtype.ext (Prod.ext
    ((V.map_kernelEquiv_symm φ.1.1 (a.2.1.1, a.1.2)).trans
      (congrArg (kernelEquiv b.1.1.2.2).symm (Prod.ext (congrArg (fun p => p.1.1) φ.2) φ.1.2)))
    ((V.dualMap_extendForm φ.1.1 a.2.1.2.1 (a.2.1.2.2 ())).trans
      (congrArg₂ (extendForm b.1.1.2.2) (congrArg (fun p => p.1.2.1) φ.2)
        (congrArg (fun p => p.1.2.2 ()) φ.2))))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

theorem bijective_pairsQuadricMap_map (a b) :
    Function.Bijective (V.pairsQuadricMap.map : (a ⟶ b) → _) := by
  refine ⟨fun φ ψ h => CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ ?_), fun ψ => ?_⟩
  · exact congrArg (fun t => t.val) h
  · have h₁ := (kernelEquiv b.1.1.2.2).symm.injective ((V.map_kernelEquiv_symm ψ.1
      (a.2.1.1, a.1.2)).symm.trans (congrArg (fun p => p.1.1) ψ.2))
    have h₂ := extendForm_inj b.1.1.2.2 ((V.dualMap_extendForm ψ.1 a.2.1.2.1
      (a.2.1.2.2 ())).symm.trans (congrArg (fun p => p.1.2) ψ.2))
    have h₃ : V.kernel.map ψ.1 a.2.1.1 = b.2.1.1 := congrArg Prod.fst h₁
    exact ⟨⟨⟨ψ.1, congrArg Prod.snd h₁⟩, Subtype.ext (Prod.ext h₃
      (Prod.ext h₂.1 (funext fun _ => h₂.2)))⟩, rfl⟩

theorem exists_pairsQuadricMap_obj_eq (b) : ∃ a, V.pairsQuadricMap.obj a = b := by
  obtain ⟨P, p⟩ := b
  let w : V.module P.1 := p.1.1
  let ζ : Module.Dual (X.p.obj P.1) (V.module P.1) := p.1.2
  let ζ' : Module.Dual (X.p.obj P.1) (LinearMap.ker P.2.1.2) := ζ.comp (LinearMap.ker _).subtype
  have hζ : extendForm P.2.2 ζ' (ζ P.2.1.1) = ζ := extendForm_restrict P.2.2 ζ
  have h : ζ' (kernelEquiv P.2.2 w).1 + (kernelEquiv P.2.2 w).2 * ζ P.2.1.1 = 1 := by
    rw [← extendForm_symm P.2.2, hζ, LinearEquiv.symm_apply_apply]
    exact p.2
  let q : V.kernel.lineQuadric.obj ⟨P, (kernelEquiv P.2.2 w).2⟩ :=
    ⟨((kernelEquiv P.2.2 w).1, ζ', fun _ => ζ P.2.1.1),
      (congrArg (_ + ·) (Fintype.sum_unique _)).trans h⟩
  refine ⟨⟨⟨P, (kernelEquiv P.2.2 w).2⟩, q⟩, congrArg (Sigma.mk P) (Subtype.ext ?_)⟩
  exact Prod.ext ((kernelEquiv P.2.2).symm_apply_apply w) hζ

end LanglandsStatement.StackBundle

end
