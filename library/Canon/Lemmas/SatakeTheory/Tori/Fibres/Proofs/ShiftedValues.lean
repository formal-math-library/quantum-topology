import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleTransform

/-!
# Values of a transform at shifted bundles

Let the class of the kernel of a transform have the eigen property for two maps `a` and `b` to the
target.  Then restrictions along `a` and `b` of values of the transform differ by the eigenvalue.
With a tuple of points, let `a` and `b` be the first and the last bundle of a family of
modifications, which the last bundle and the tuple of points determine.  Then a half-twisted crystal
whose restriction along `b` is that of a value along `a` is a value, too.

## Main definitions and results

* `SatakeTheory.Tori.IsTransform.pullbackClass_app`: values of a transform at two maps.
* `SatakeTheory.Tori.untwistedClass`: the class of a half-twisted crystal after untwisting.
* `SatakeTheory.Tori.IsTupleTransform.areNaturallyEquivalent_of_shift`: the eigen property determines
  a value.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory
  LanglandsStatement

namespace SatakeTheory.Tori

/-- The class of the value of a functor depends on the class of the sheaf. -/
theorem sheafClass_app_congr {k : Type u} [Field k] [CharZero k] {E C : Prestack k}
    (F : (QCoh E : SSet.{u + 1}) ⟶ (QCoh C : SSet.{u + 1})) {x y : (QCoh E : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass x = sheafClass y) : sheafClass (F.app _ x) = sheafClass (F.app _ y) :=
  sheafClass_eq_iff.2 (ZeroOnPoint.map_iso F (sheafClass_eq_iff.1 h))

/-- Objects whose images under an equivalence have one class are equivalent. -/
theorem areNaturallyEquivalent_const_of_sheafClass {k : Type u} [Field k] [CharZero k]
    {A : SSet.{u + 1}} {C : Prestack k} {F : A ⟶ (QCoh C : SSet.{u + 1})} (hF : IsEquivalence F)
    {x y : A _⦋0⦌} (h : sheafClass (F.app _ x) = sheafClass (F.app _ y)) :
    AreNaturallyEquivalent (SSet.const x : Δ[0] ⟶ A) (SSet.const y) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨f, hf⟩ := LanglandsSpectral.RK1.exists_edge_of_sheafClass_eq
    (isCoCartesianFamily_moduleFamilyProj k) h
  obtain ⟨_, -, R, hR, -⟩ := hF
  have h₁ := (areNaturallyEquivalent_const_of_edge (P := Δ[0]) f hf).comp_right R
  have h₂ := fun x => hR.comp_left (SSet.const x : Δ[0] ⟶ _)
  simp only [SSet.const_comp] at h₁ h₂
  exact (h₂ x).trans (h₁.trans (h₂ y).symm)

section Lift

variable {k : Type u} [Field k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {B V : ClassicalPrestack k} {ι : Type u} (f : V.toBasedCategory ⥤ᵇ B.toBasedCategory)
  (t : V.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- The point of `B` of a pair. -/
theorem prodLift_bundlePart : ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift f t) ≫
    bundlePart X B ι = ClassicalPrestack.deRhamMap f :=
  deRhamMap_comp_eq (ClassicalPrestack.prodLift f t) (ClassicalPrestack.fiberProductFst _ _)

/-- The tuple of a pair. -/
theorem prodLift_tuplePart : ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift f t) ≫
    tuplePart B ι = ClassicalPrestack.deRhamMap t ≫ stackTuples X ι :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ stackTuples X ι)
    (deRhamMap_comp_eq (ClassicalPrestack.prodLift f t) (ClassicalPrestack.fiberProductSnd _ _)))

end Lift

section Untwisted

variable {k : Type u} [Field k] [CharZero k] {B Y V : ClassicalPrestack k} {L : StackLine B}
  (e : StackLine.Iso (StackLine.trivial B) L) (N : (halfTwistedProd L Y : SSet.{u + 1}) _⦋0⦌)

/-- The class of a half-twisted crystal after untwisting. -/
def untwistedClass : SheafClasses (B.prod Y).deRham :=
  pullbackClass (ClassicalPrestack.deRhamMap (prodSection Y e)) (sheafClass N.1)

/-- It is the class of the untwisted crystal. -/
theorem untwistedClass_eq : untwistedClass e N =
    sheafClass (((halfTwistedProd L Y).ι ≫
      ClassicalPrestack.dmodPullback (prodSection Y e)).app _ N) :=
  pullbackClass_sheafClass _ N.1

/-- Its pullback is the class of the restricted crystal. -/
theorem pullbackClass_untwistedClass (g : V.toBasedCategory ⥤ᵇ (B.prod Y).toBasedCategory) :
    pullbackClass (ClassicalPrestack.deRhamMap g) (untwistedClass e N) =
      sheafClass ((((halfTwistedProd L Y).ι ≫ ClassicalPrestack.dmodPullback (prodSection Y e)) ≫
        ClassicalPrestack.dmodPullback g).app _ N) :=
  (congrArg _ (untwistedClass_eq e N)).trans (pullbackClass_sheafClass _ _)

end Untwisted

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {W : Prestack k}

/-- The class of the tensor product with a fixed sheaf. -/
theorem sheafClass_tensorConst {E : Prestack k}
    {T : (QCoh E : SSet.{u + 1}) ⊗ (QCoh E : SSet.{u + 1}) ⟶ (QCoh E : SSet.{u + 1})}
    (hT : (qcohMonoidal hq E).IsTensorProduct T) (x y : (QCoh E : SSet.{u + 1}) _⦋0⦌) :
    sheafClass ((lift (𝟙 _) (SSet.const x) ≫ T).app _ y) = sheafClass y * sheafClass x :=
  (congrArg (fun z => sheafClass (T.app _ (y, z))) (const_app_zero x y)).trans
    (sheafClass_tensorProduct hq hT y x)

/-- **Values of a transform at two maps**: if the classes of the kernel along `a` and `b` differ by
`τ` and by the class `ν` on the source, then the value at a sheaf times `ν` along `b` is the value
at the sheaf along `a`, times `τ`. -/
theorem IsTransform.pullbackClass_app {C E A : Prestack k} (hW : IsPerfectArtinStack W)
    {q : prod W C ⟶ E} {c : SheafClasses (prod W C)}
    {Φ : (QCoh E : SSet.{u + 1}) ⟶ (QCoh C : SSet.{u + 1})} (h : IsTransform hq q c Φ)
    {a b : A ⟶ C} {p : prod W A ⟶ E} (ha : prod.map (𝟙 W) a ≫ q = p)
    (hb : prod.map (𝟙 W) b ≫ q = p) {ν : SheafClasses E} {τ : SheafClasses A} (hτ : IsUnit τ)
    (hc : pullbackClass (prod.map (𝟙 W) a) c * pullbackClass (prod.snd W A) τ =
      pullbackClass (prod.map (𝟙 W) b) c * pullbackClass p ν)
    {M M' : (QCoh E : SSet.{u + 1}) _⦋0⦌} (hM : sheafClass M' = sheafClass M * ν) :
    pullbackClass b (sheafClass (Φ.app _ M')) = pullbackClass a (sheafClass (Φ.app _ M)) * τ := by
  have : Quasicategory (QCoh A : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq A)).property
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hq E)
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct (qcohMonoidal hq A)
  obtain ⟨P, rfl⟩ := exists_sheafClass_eq ν
  obtain ⟨Q, rfl⟩ := exists_sheafClass_eq τ
  have h₁ := (IsTransform.twist h hT₀ P).restrict hW b
  have h₂ := (IsTransform.restrict hW h a).tensor hT₁ (isDualisable_of_isUnit_sheafClass hτ)
  rw [ha, hc] at h₂
  rw [map_mul, pullbackClass_pullbackClass, hb, mul_comm] at h₁
  have e₁ := sheafClass_eq_iff.2
    (nonempty_hoObj_iso_of_areNaturallyEquivalent (h₁.areNaturallyEquivalent h₂) M)
  have e₂ := sheafClass_app_congr (Φ ≫ underlyingPullback b)
    (hM.trans (sheafClass_tensorConst hT₀ P M).symm)
  have e₃ := sheafClass_tensorConst hT₁ Q ((Φ ≫ underlyingPullback a).app _ M)
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass]
  exact e₂.trans (e₁.trans e₃)

variable {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {B V : ClassicalPrestack k}
  {ι : Type u} {L : StackLine B} {e : StackLine.Iso (StackLine.trivial B) L}
  {c : SheafClasses (prod W B.deRham)}

/-- **The eigen property determines a value**: let `a` and `b` be the first and the last bundle of a
family of modifications and `t` its tuple, such that the last bundle and the tuple determine the
modification.  Let the class of the kernel at both bundles differ by `ν` and `τ` at the tuple.  If a
crystal at the last bundle is the transform of `M` at the first one, times `τ`, then it is the
transform of `M` times `ν`. -/
theorem IsTupleTransform.areNaturallyEquivalent_of_shift (hW : IsPerfectArtinStack W)
    {D : (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1})} (h : IsTupleTransform ι hq e c D)
    {a b : V.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {t : V.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory}
    (hb : IsEquivalence (ClassicalPrestack.dmodPullback (ClassicalPrestack.prodLift b t)))
    {ν : SheafClasses (prod W (tuplesDeRham X ι))} {τ : SheafClasses (tuplesDeRham X ι)}
    (hτ : IsUnit τ)
    (hc : pullbackClass (prod.map (𝟙 W) (ClassicalPrestack.deRhamMap a)) c *
        pullbackClass (prod.snd W V.deRham ≫ ClassicalPrestack.deRhamMap t ≫ stackTuples X ι) τ =
      pullbackClass (prod.map (𝟙 W) (ClassicalPrestack.deRhamMap b)) c *
        pullbackClass (prod.map (𝟙 W) (ClassicalPrestack.deRhamMap t ≫ stackTuples X ι)) ν)
    {M M' : (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M' = sheafClass M * ν)
    {N : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) _⦋0⦌}
    (hN : pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift b t))
        (untwistedClass e N) =
      pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift a t))
        (untwistedClass e (D.app _ M)) *
          pullbackClass (ClassicalPrestack.deRhamMap t ≫ stackTuples X ι) τ) :
    AreNaturallyEquivalent (SSet.const N : Δ[0] ⟶ _) (SSet.const (D.app _ M')) := by
  have hv (x) : untwistedClass e (D.app _ x) = sheafClass ((D ≫ (halfTwistedProd L _).ι ≫
      ClassicalPrestack.dmodPullback (prodSection _ e)).app _ x) := untwistedClass_eq e _
  have hf (f : V.toBasedCategory ⥤ᵇ B.toBasedCategory) :
      prod.map (𝟙 W) (ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift f t)) ≫
        prod.map (𝟙 W) (tuplePart B ι) =
          prod.map (𝟙 W) (ClassicalPrestack.deRhamMap t ≫ stackTuples X ι) := by
    rw [prod.map_id_comp, prodLift_tuplePart]
  have key := IsTransform.pullbackClass_app hW h (hf a) (hf b)
    (hτ.map (pullbackClass (ClassicalPrestack.deRhamMap t ≫ stackTuples X ι))) (by
      rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
        prod.map_id_comp, prod.map_id_comp, prodLift_bundlePart, prodLift_bundlePart, hc]) hM
  rw [← hv, ← hv, ← hN, pullbackClass_untwistedClass, pullbackClass_untwistedClass] at key
  exact areNaturallyEquivalent_const_of_sheafClass
    ((isEquivalence_halfTwistedProd_prodSection _ e).comp hb) key.symm

end SatakeTheory.Tori

end
