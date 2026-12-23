import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.Basic

/-!
# Trivial torsors

The product of an affine scheme with an affine algebraic group is a torsor over the scheme. The
maps from it to another torsor are the sections of that torsor.

## Main definitions

* `WebsterWilliamson.QuotientStack.groupRing S`: the functions on the group.
* `WebsterWilliamson.QuotientStack.Torsor.trivial x`: the trivial torsor with the map to the
  quotient stack that the point `x` of the space gives.
* `WebsterWilliamson.QuotientStack.Torsor.ofSection`: the map of torsors that a section gives.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] (S : QuotientStack k) [S.IsAlgebraic]

/-- The functions on an affine algebraic group. -/
def groupRing : CommAlgCat.{0} k := (exists_universal_point S).choose

/-- The universal point of an affine algebraic group. -/
def universalPoint : S.Group (groupRing S) := (exists_universal_point S).choose_spec.choose

variable {S} {D E : Type} [CommRing D] [Algebra k D] [CommRing E] [Algebra k E]

theorem existsUnique_mapGroup_universalPoint (g : S.Group D) :
    ∃! f : groupRing S →ₐ[k] D, mapGroup f (universalPoint S) = g :=
  (exists_universal_point S).choose_spec.choose_spec.2 D g

/-- The map of functions that a point of the group gives. -/
def ofGroup (g : S.Group D) : groupRing S →ₐ[k] D :=
  (existsUnique_mapGroup_universalPoint g).choose

@[simp]
theorem mapGroup_ofGroup (g : S.Group D) : mapGroup (ofGroup g) (universalPoint S) = g :=
  (existsUnique_mapGroup_universalPoint g).choose_spec.1

@[simp]
theorem ofGroup_mapGroup (f : groupRing S →ₐ[k] D) :
    ofGroup (mapGroup f (universalPoint S)) = f :=
  (existsUnique_mapGroup_universalPoint _).unique (mapGroup_ofGroup _) rfl

theorem comp_ofGroup (f : D →ₐ[k] E) (g : S.Group D) :
    f.comp (ofGroup g) = ofGroup (mapGroup f g) :=
  (existsUnique_mapGroup_universalPoint _).unique (by rw [mapGroup_comp, mapGroup_ofGroup])
    (mapGroup_ofGroup _)

variable {A : Type} [CommRing A] [Algebra k A]

/-- The points of the product of an affine scheme with the group are pairs. -/
def pointsEquiv : (A ⊗[k] groupRing S →ₐ[k] D) ≃ (A →ₐ[k] D) × S.Group D where
  toFun b := ⟨b.comp Algebra.TensorProduct.includeLeft,
    mapGroup (b.comp Algebra.TensorProduct.includeRight) (universalPoint S)⟩
  invFun x := Algebra.TensorProduct.productMap x.1 (ofGroup x.2)
  left_inv b := by
    ext <;> simp [← Algebra.TensorProduct.one_def]
  right_inv x := by simp

theorem comp_pointsEquiv_symm (f : D →ₐ[k] E) (a : A →ₐ[k] D) (g : S.Group D) :
    f.comp (pointsEquiv.symm (a, g)) = pointsEquiv.symm (f.comp a, mapGroup f g) := by
  refine Algebra.TensorProduct.ext (AlgHom.ext fun c ↦ ?_) (AlgHom.ext fun c ↦ ?_) <;>
    simp [pointsEquiv, ← comp_ofGroup]

theorem pointsEquiv_comp (f : D →ₐ[k] E) (b : A ⊗[k] groupRing S →ₐ[k] D) :
    pointsEquiv (f.comp b) = (f.comp (pointsEquiv b).1, mapGroup f (pointsEquiv b).2) := by
  rw [← Equiv.eq_symm_apply, ← comp_pointsEquiv_symm, Prod.mk.eta, Equiv.symm_apply_apply]

/-- The map from the trivial torsor to the space that a point of the space gives. -/
def trivialPoint (x : S.Points A) : S.Points (A ⊗[k] groupRing S) :=
  let u := pointsEquiv (AlgHom.id k (A ⊗[k] groupRing S))
  u.2 • mapPoint u.1 x

theorem mapPoint_trivialPoint (b : A ⊗[k] groupRing S →ₐ[k] D) (x : S.Points A) :
    mapPoint b (trivialPoint x) = (pointsEquiv b).2 • mapPoint (pointsEquiv b).1 x := by
  conv_rhs => rw [← b.comp_id, pointsEquiv_comp]
  rw [trivialPoint, mapPoint_smul, mapPoint_comp]

namespace Torsor

/-- The action of the group on the points of the trivial torsor. -/
abbrev trivialAction : MulAction (S.Group D) (A ⊗[k] groupRing S →ₐ[k] D) where
  smul g b := pointsEquiv.symm ((pointsEquiv b).1, g * (pointsEquiv b).2)
  one_smul b := by
    change pointsEquiv.symm _ = b
    rw [one_mul, Prod.mk.eta, Equiv.symm_apply_apply]
  mul_smul g h b := by
    change pointsEquiv.symm _ = pointsEquiv.symm
      ((pointsEquiv (pointsEquiv.symm _)).1, g * (pointsEquiv (pointsEquiv.symm _)).2)
    rw [Equiv.apply_symm_apply, mul_assoc]

attribute [local instance] trivialAction in
theorem pointsEquiv_smul (g : S.Group D) (b : A ⊗[k] groupRing S →ₐ[k] D) :
    pointsEquiv (g • b) = ((pointsEquiv b).1, g * (pointsEquiv b).2) :=
  Equiv.apply_symm_apply _ _

attribute [local instance] trivialAction in
/-- Every point of the trivial torsor is a translate of a point of the section of the unit. -/
theorem smul_comp_unitSection (b : A ⊗[k] groupRing S →ₐ[k] D) :
    (pointsEquiv b).2 • (pointsEquiv b).1.comp (pointsEquiv.symm (AlgHom.id k A, 1)) = b := by
  refine pointsEquiv.injective ?_
  rw [pointsEquiv_smul, comp_pointsEquiv_symm, Equiv.apply_symm_apply, map_one, mul_one,
    AlgHom.comp_id]

/-- The trivial torsor, with the map to the quotient stack that a point of the space gives. -/
def trivial (x : S.Points A) : Torsor S A where
  ring := A ⊗[k] groupRing S
  base := Algebra.TensorProduct.includeLeft
  faithfullyFlat := by
    have : Nontrivial (groupRing S) :=
      (ofGroup (D := k) (1 : S.Group k)).toRingHom.domain_nontrivial
    exact RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  mulAction D _ _ := trivialAction
  comp_smul f g b := pointsEquiv.injective <| by
    rw [pointsEquiv_comp, pointsEquiv_smul, pointsEquiv_smul, pointsEquiv_comp, map_mul]
  smul_comp_base g b := congrArg Prod.fst (pointsEquiv_smul g b)
  existsUnique_smul b b' h := by
    refine ⟨(pointsEquiv b').2 * (pointsEquiv b).2⁻¹, pointsEquiv.injective ?_, fun g hg ↦ ?_⟩
    · rw [pointsEquiv_smul, inv_mul_cancel_right]
      exact Prod.ext h rfl
    · rw [← hg, pointsEquiv_smul, mul_inv_cancel_right]
  point := trivialPoint x
  mapPoint_smul g b := by
    rw [mapPoint_trivialPoint, mapPoint_trivialPoint, pointsEquiv_smul, mul_smul]

/-- The map from the base of the trivial torsor to the quotient stack is smooth, if the point is. -/
theorem isSmooth_trivial_iff {x : S.Points A} :
    (trivial x).IsSmooth ↔ QuotientStack.IsSmooth x := by
  refine ⟨fun h D _ _ I hI y f g hg ↦ ?_, fun h D _ _ I hI y b hb ↦ ?_⟩
  · obtain ⟨b, hb, hb'⟩ := h D I hI y (pointsEquiv.symm (f, g)) (by
      rw [← hg]
      exact (mapPoint_trivialPoint _ _).trans (by rw [Equiv.apply_symm_apply]))
    have h' : (_, _) = (f, g) := (pointsEquiv_comp (Ideal.Quotient.mkₐ k I) b).symm.trans
      ((congrArg pointsEquiv hb).trans (pointsEquiv.apply_symm_apply _))
    exact ⟨(pointsEquiv b).1, (pointsEquiv b).2, congrArg Prod.fst h', congrArg Prod.snd h',
      (mapPoint_trivialPoint _ _).symm.trans hb'⟩
  · obtain ⟨f, g, hf, hg, h'⟩ := h D I hI y (pointsEquiv b).1 (pointsEquiv b).2
      ((mapPoint_trivialPoint _ _).symm.trans hb)
    refine ⟨pointsEquiv.symm (f, g), ?_, ?_⟩
    · exact (comp_pointsEquiv_symm ..).trans ((congrArg pointsEquiv.symm (Prod.ext hf hg)).trans
        (pointsEquiv.symm_apply_apply b))
    · exact (mapPoint_trivialPoint _ _).trans (by rwa [Equiv.apply_symm_apply])

section Section

attribute [local instance] mulAction

variable {B : Type} [CommRing B] [Algebra k B] (t : Torsor S A) (s : t.ring →ₐ[k] B)

/-- The map of the trivial torsor to a torsor that a section gives. -/
def ofSection : t.ring →ₐ[k] B ⊗[k] groupRing S :=
  let u := pointsEquiv (AlgHom.id k (B ⊗[k] groupRing S))
  u.2 • u.1.comp s

theorem comp_ofSection (b : B ⊗[k] groupRing S →ₐ[k] D) :
    b.comp (t.ofSection s) = (pointsEquiv b).2 • (pointsEquiv b).1.comp s := by
  conv_rhs => rw [← b.comp_id, pointsEquiv_comp]
  rw [ofSection, t.comp_smul, AlgHom.comp_assoc]

theorem ofSection_comp_base :
    (t.ofSection s).comp t.base = Algebra.TensorProduct.includeLeft.comp (s.comp t.base) :=
  (t.smul_comp_base _ _).trans (AlgHom.comp_assoc ..)

theorem mapPoint_ofSection :
    mapPoint (t.ofSection s) t.point = trivialPoint (mapPoint s t.point) := by
  rw [ofSection, t.mapPoint_smul, mapPoint_comp]
  rfl

end Section

end Torsor

end WebsterWilliamson.QuotientStack
