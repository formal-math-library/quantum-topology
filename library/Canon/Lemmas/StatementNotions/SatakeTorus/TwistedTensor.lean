import Canon.Lemmas.StatementNotions.SatakeTorus.FibreEquivalence

/-!
# The twisted external product of two crystals on the affine Grassmannian of a torus

A point of the convolution Grassmannian of a torus lies over a point `x` of the affine Grassmannian
and has the image `z` under the convolution map.  The tensor products of the value of a crystal at
`x` with that of another at the point of degree `deg z - deg x` form a twisted external product of
the two.

## Main definitions

* `StatementNotions.SatakeTorus.fibrePoint`: the point of degree `deg z - deg x`.
* `StatementNotions.SatakeTorus.twistedTensor`: the twisted external product.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement
open scoped TensorProduct

namespace StatementNotions.SatakeTorus

section Extension

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {X X' Y Y' : Type u}
  [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module S X'] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Y'] [Module S Y']

/-- A semilinear map makes its target the extension of scalars of its source. -/
def IsExtension (t : X →ₛₗ[σ] X') : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [Module S P] (g : X →ₛₗ[σ] P),
    ∃! L : X' →ₗ[S] P, ∀ x, L (t x) = g x

/-- The tensor product of two extensions of scalars is one. -/
theorem IsExtension.tensor {t : X →ₛₗ[σ] X'} {t' : Y →ₛₗ[σ] Y'} (ht : IsExtension t)
    (ht' : IsExtension t') : IsExtension (TensorProduct.map t t') := by
  intro P _ _ g
  have ext' : ∀ {L L' : Y' →ₗ[S] P}, (∀ y, L (t' y) = L' (t' y)) → L = L' := fun {L L'} h =>
    (ht' P (L'.comp t')).unique h fun _ => rfl
  choose D hD _ using fun x : X => ht' P (g.comp (TensorProduct.mk R X Y x))
  let Φ : X →ₛₗ[σ] Y' →ₗ[S] P :=
    { toFun := D
      map_add' := fun x x' => ext' fun y => by
        rw [LinearMap.add_apply, hD, hD, hD]
        simp
      map_smul' := fun r x => ext' fun y => by
        rw [LinearMap.smul_apply, hD, hD]
        simp }
  obtain ⟨L, hL, hu⟩ := ht _ Φ
  refine ⟨TensorProduct.lift L, fun v => ?_, fun L' hL' => ?_⟩
  · induction v with
    | zero => simp
    | add v v' hv hv' => rw [map_add, map_add, map_add, hv, hv']
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, hL]
      exact hD x y
  · have h : TensorProduct.curry L' = L :=
      hu _ fun x => ext' fun y => (hL' (x ⊗ₜ y)).trans (hD x y).symm
    exact TensorProduct.ext' fun x y => LinearMap.congr_fun₂ h x y

end Extension

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- The points of the convolution Grassmannian of the torus with values in the reduced quotient. -/
abbrev TwistedDRPoint (R : CommAlgCat.{u} k) := (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)

variable {k M} {R S T : CommAlgCat.{u} k}

/-- The map of these points of a map of algebras. -/
abbrev pullTwisted (f : R ⟶ S) (p : TwistedDRPoint k M R) : TwistedDRPoint k M S :=
  (twistedSquare k (AddMonoidAlgebra k M)).map (redMap f) p

/-- The point of the affine Grassmannian over which a point of the convolution Grassmannian lies. -/
abbrev basePoint (p : TwistedDRPoint k M R) : DRPoint k M R :=
  (twistedFst k (AddMonoidAlgebra k M)).app _ p

/-- The image of a point under the convolution map. -/
abbrev totalPoint (p : TwistedDRPoint k M R) : DRPoint k M R :=
  (convolutionMul k (AddMonoidAlgebra k M)).app _ p

theorem pullPoint_basePoint (f : R ⟶ S) (p : TwistedDRPoint k M R) :
    pullPoint f (basePoint p) = basePoint (pullTwisted f p) :=
  (NatTrans.naturality_apply (twistedFst k (AddMonoidAlgebra k M)) (redMap f) p).symm

theorem pullPoint_totalPoint (f : R ⟶ S) (p : TwistedDRPoint k M R) :
    pullPoint f (totalPoint p) = totalPoint (pullTwisted f p) :=
  (NatTrans.naturality_apply (convolutionMul k (AddMonoidAlgebra k M)) (redMap f) p).symm

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Every locally constant map to the rational points is the degree of a point. -/
theorem exists_degree_eq (l : LocallyConstant (PrimeSpectrum R) (TorusGrassmannianPoints k M)) :
    ∃ z : DRPoint k M R, degree z = l := by
  refine ⟨(torusQuotientEquiv k M (Red R)).symm ((l.comap
    ⟨specHomeo R, (specHomeo R).continuous⟩).map (cocharacterEquiv k M).symm),
    LocallyConstant.ext fun p => ?_⟩
  obtain ⟨q, rfl⟩ := (specHomeo R).surjective p
  rw [degree_specHomeo, Equiv.apply_symm_apply]
  exact (cocharacterEquiv k M).apply_symm_apply _

/-- **The second component of a point of the convolution Grassmannian**: for the class of a loop `g`
and a point `y` it is `y`. -/
def fibrePoint (p : TwistedDRPoint k M R) : DRPoint k M R :=
  (exists_degree_eq (degree (totalPoint p) - degree (basePoint p))).choose

theorem degree_fibrePoint (p : TwistedDRPoint k M R) (q : PrimeSpectrum R) :
    degree (fibrePoint p) q = degree (totalPoint p) q - degree (basePoint p) q :=
  LocallyConstant.congr_fun
    (exists_degree_eq (degree (totalPoint p) - degree (basePoint p))).choose_spec q

theorem pullPoint_fibrePoint (f : R ⟶ S) (p : TwistedDRPoint k M R) :
    pullPoint f (fibrePoint p) = fibrePoint (pullTwisted f p) :=
  degree_injective (LocallyConstant.ext fun q => by
    rw [degree_pullPoint, degree_fibrePoint, degree_fibrePoint, ← pullPoint_totalPoint,
      ← pullPoint_basePoint, degree_pullPoint, degree_pullPoint])

theorem IsTwistedClass.eq_fibrePoint {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y z : DRPoint k M R} {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) :
    y = fibrePoint p :=
  degree_injective (LocallyConstant.ext fun q => by
    obtain ⟨rfl, h₂, h₃, h₄⟩ := h
    rw [degree_fibrePoint, totalPoint, basePoint, h₃, h₄, isTranslate_iff_degree.1 h₂]
    exact (add_sub_cancel_left (G := TorusGrassmannianPoints k M) _ _).symm)

variable (A B : Crystal (loopQuotient k (AddMonoidAlgebra k M)))

/-- The value at a point of the convolution Grassmannian. -/
abbrev TwistedValue (p : TwistedDRPoint k M R) : Type u :=
  A.value R (basePoint p) ⊗[R] B.value R (fibrePoint p)

/-- The map between two values. -/
def twistedTransition (f : R ⟶ S) {p : TwistedDRPoint k M R} {q : TwistedDRPoint k M S}
    (h : pullTwisted f p = q) : TwistedValue A B p →ₛₗ[f.hom.toRingHom] TwistedValue A B q :=
  TensorProduct.map
    (A.transition f ((pullPoint_basePoint f p).trans (congrArg basePoint h)))
    (B.transition f ((pullPoint_fibrePoint f p).trans (congrArg fibrePoint h)))

theorem twistedTransition_tmul (f : R ⟶ S) {p : TwistedDRPoint k M R} {q : TwistedDRPoint k M S}
    (h : pullTwisted f p = q) (a : A.value R (basePoint p)) (b : B.value R (fibrePoint p)) :
    twistedTransition A B f h (a ⊗ₜ b) =
      A.transition f ((pullPoint_basePoint f p).trans (congrArg basePoint h)) a ⊗ₜ
        B.transition f ((pullPoint_fibrePoint f p).trans (congrArg fibrePoint h)) b :=
  rfl

theorem twistedTransition_id {p : TwistedDRPoint k M R} (h : pullTwisted (𝟙 R) p = p)
    (v : TwistedValue A B p) : twistedTransition A B (𝟙 R) h v = v := by
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | add v v' hv hv' => rw [map_add, hv, hv']
  | tmul a b => rw [twistedTransition_tmul, A.transition_id, B.transition_id]

theorem twistedTransition_comp (f : R ⟶ S) (f' : S ⟶ T) {p : TwistedDRPoint k M R}
    {q : TwistedDRPoint k M S} {r : TwistedDRPoint k M T} (h : pullTwisted f p = q)
    (h' : pullTwisted f' q = r) (hh' : pullTwisted (f ≫ f') p = r) (v : TwistedValue A B p) :
    twistedTransition A B (f ≫ f') hh' v =
      twistedTransition A B f' h' (twistedTransition A B f h v) := by
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add v v' hv hv' => rw [map_add, map_add, map_add, hv, hv']
  | tmul a b =>
    rw [twistedTransition_tmul, twistedTransition_tmul, twistedTransition_tmul,
      A.transition_comp f f', B.transition_comp f f']

/-- The map of modules along a map of points. -/
def twistedRestrict (f : R ⟶ S) {p : TwistedDRPoint k M R} {q : TwistedDRPoint k M S}
    (h : pullTwisted f p = q) : ModuleCat.of R (TwistedValue A B p) ⟶
      (ModuleCat.restrictScalars f.hom.toRingHom).obj (ModuleCat.of S (TwistedValue A B q)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f.hom.toRingHom).obj
      (ModuleCat.of S (TwistedValue A B q)))
    { toFun := twistedTransition A B f h
      map_add' := map_add (twistedTransition A B f h)
      map_smul' := (twistedTransition A B f h).map_smulₛₗ }

/-- The modules of the twisted external product. -/
def twistedModules : PointModules (twistedSquare k (AddMonoidAlgebra k M)) where
  obj X := ModuleCat.of X.unop.unop.1 (TwistedValue A B (R := X.unop.unop.1) X.unop.unop.2)
  map i := twistedRestrict A B i.unop.unop.1 i.unop.unop.2
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun v =>
    twistedTransition_id A B (R := X.unop.unop.1) (p := X.unop.unop.2) (𝟙 X : X ⟶ X).unop.unop.2 v
  map_comp i j := ModuleCat.hom_ext <| LinearMap.ext fun v =>
    twistedTransition_comp A B i.unop.unop.1 j.unop.unop.1 i.unop.unop.2 j.unop.unop.2
      (i ≫ j).unop.unop.2 v

theorem isExtension_twistedTransition (f : R ⟶ S) {p : TwistedDRPoint k M R}
    {q : TwistedDRPoint k M S} (h : pullTwisted f p = q) :
    IsExtension (twistedTransition A B f h) :=
  IsExtension.tensor (fun P _ _ g => A.existsUnique_desc f _ P g)
    fun P _ _ g => B.existsUnique_desc f _ P g

/-- The crystal of the twisted external product. -/
def twistedCrystal : Crystal (twistedSquare k (AddMonoidAlgebra k M)) :=
  ⟨twistedModules A B, isCartesian_of_existsUnique _ fun X Y i P hP hM g =>
    @isExtension_twistedTransition k _ M _ X.unop.unop.1 Y.unop.unop.1 _ _ A B i.unop.unop.1
      X.unop.unop.2 Y.unop.unop.2 i.unop.unop.2 P hP hM g⟩

variable {A B}

/-- The comparison of the tensor product of the values at the classes of a loop and a point. -/
def twistedIso {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) :
    A.value R x ⊗[R] B.value R y ≃ₗ[R] TwistedValue A B p :=
  TensorProduct.congr (A.congr h.2.2.1.symm) (B.congr h.eq_fibrePoint)

theorem twistedIso_tmul {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (a : A.value R x) (b : B.value R y) :
    twistedIso h (a ⊗ₜ b) = A.congr h.2.2.1.symm a ⊗ₜ B.congr h.eq_fibrePoint b :=
  rfl

variable (A) [CharZero k]

/-- **The twisted external product.** -/
def twistedTensor (θ : Equivariance B) : TwistedProduct A θ where
  crystal := twistedCrystal A B
  iso h := twistedIso h
  natural {R S} f g x y z p g' x' y' z' p' h h' _ hx hy hp a b := by
    change twistedIso h' _ = twistedTransition A B f hp (twistedIso h (a ⊗ₜ b))
    rw [twistedIso_tmul, twistedIso_tmul, twistedTransition_tmul]
    exact congrArg₂ (· ⊗ₜ ·) (A.congr_transition f _ _ hx _ a) (B.congr_transition f _ _ hy _ b)
  balanced {R g u x y y' z p} hu h h' a b := by
    obtain rfl := isTranslate_arc_iff.1 hu
    rw [θ.act_apply]
    rfl

end StatementNotions.SatakeTorus

end
