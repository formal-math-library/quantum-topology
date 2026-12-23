import Canon.AlgebraicGeometry.Group.Linear.Reductive

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace UnitGroupSubgroup

variable (k : Type u) [Field k]

/-- The trivial group functor `R ↦ 1` over a field `k`.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
def unitGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of PUnit.{u + 1})

/-- `Spec k` corepresents the trivial group: `Hom_k(k, R)` is a point.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
def unitGroupCorep :
    (unitGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k k) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{u + 1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

/-- The trivial group is affine, corepresented by `k`.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
instance : (unitGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (unitGroupCorep k).isCorepresentable

/-- The unit morphism `1 → G`.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
def unitGroupHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : unitGroup k ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp [unitGroup]

/-- Every `k`-algebra map into the ring of functions `O(1) ≅ k` is surjective.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
theorem surjective_hom_ringOfFunctions_unitGroup {A : CommAlgCat.{u} k}
    (f : A ⟶ AlgebraicGeometry.FunctorOfPoints.ringOfFunctions (unitGroup k ⋙ forget GrpCat)) :
    Function.Surjective f.hom := by
  intro b
  let e := (unitGroupCorep k).isoCoreprX
  refine ⟨algebraMap k A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

/-- The unit `1 → G` is a closed embedding.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
theorem isClosedEmbedding_unitGroupHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (unitGroupHom k G) :=
  surjective_hom_ringOfFunctions_unitGroup k _

/-- The trivial group `Spec k` is smooth.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
theorem isSmooth_unitGroup : IsSmooth (unitGroup k) := by
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType k k))
    (CommAlgCat.algEquivOfIso (unitGroupCorep k).isoCoreprX), ?_⟩
  have : Algebra.IsGeometricallyReduced k k := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.rid k k (AlgebraicClosure k))
      (Algebra.TensorProduct.rid k k (AlgebraicClosure k)).injective
  let e := CommAlgCat.algEquivOfIso (unitGroupCorep k).isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- The trivial group `Spec k` is connected: `Spec k` is a point.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
theorem isConnected_unitGroup : IsConnected (unitGroup k) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (unitGroupCorep k).isoCoreprX).toRingEquiv
  have : ConnectedSpace (PrimeSpectrum k) := by
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s _ => ?_⟩
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  exact e.connectedSpace_iff.mp this

/-- The unit subgroup `1 → G`, a smooth connected normal subgroup of `G`.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
def unitSubgroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    SmoothConnectedNormalSubgroup G where
  group := unitGroup k
  ι := unitGroupHom k G
  isClosedEmbedding := isClosedEmbedding_unitGroupHom k G
  isSmooth := isSmooth_unitGroup k
  isConnected := isConnected_unitGroup k
  normal R := by
    have : ((unitGroupHom k G).app R).hom.range = ⊥ := MonoidHom.range_one
    rw [this]
    infer_instance

/-- The unit subgroup has only the identity among its points.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §2.3–2.4 and §3.1.
-/
theorem range_unitSubgroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (R : CommAlgCat.{u} k) :
    ((unitSubgroup k G).ι.app R).hom.range = ⊥ :=
  MonoidHom.range_one

end UnitGroupSubgroup
