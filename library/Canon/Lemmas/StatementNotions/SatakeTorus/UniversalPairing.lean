import Canon.Lemmas.StatementNotions.SatakeTorus.RationalPairing
import Canon.Lemmas.StatementNotions.SatakeTorus.TwistedTensor

/-!
# The direct image of a twisted external product on the Grassmannian of a torus

Maps from the twisted external product of two crystals to an inverse image along the convolution map
are families of bilinear maps between the values at the rational points `a`, `b` and `a + b`.  So a
crystal out of whose rational values all such families factor uniquely is the direct image.

## Main results

* `StatementNotions.SatakeTorus.mapAt_part_tmul`: a map is given by its rational values.
* `StatementNotions.SatakeTorus.directImageOfRational`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement
open scoped TensorProduct

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {A B C : Crystal (loopQuotient k (AddMonoidAlgebra k M))} {R S : CommAlgCat.{u} k}

/-- The inverse image along the convolution map. -/
abbrev convolutionPullback (C : Crystal (loopQuotient k (AddMonoidAlgebra k M))) :
    Crystal (twistedSquare k (AddMonoidAlgebra k M)) :=
  (Crystal.inverseImage (convolutionMul k (AddMonoidAlgebra k M))).obj C

/-- The map at one point given by bilinear maps at the rational points. -/
def rationalUnitAt (q : RationalBilinear A B C) (p : TwistedDRPoint k M R) :
    TwistedValue A B p →ₗ[R] C.value R (totalPoint p) :=
  TensorProduct.lift (pairAt q (basePoint p) (fibrePoint p) (totalPoint p))

theorem rationalUnitAt_transition (q : RationalBilinear A B C) (f : R ⟶ S)
    {p : TwistedDRPoint k M R} {p' : TwistedDRPoint k M S} (h : pullTwisted f p = p')
    (v : TwistedValue A B p) :
    rationalUnitAt q p' (twistedTransition A B f h v) =
      C.transition f ((pullPoint_totalPoint f p).trans (congrArg totalPoint h))
        (rationalUnitAt q p v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v v' hv hv' => simp only [map_add, hv, hv']
  | tmul a b => exact pairAt_transition q f _ _ _ a b

/-- The same as a map of modules. -/
def rationalUnitHom (q : RationalBilinear A B C) (p : TwistedDRPoint k M R) :
    ModuleCat.of R (TwistedValue A B p) ⟶ C.value R (totalPoint p) :=
  ModuleCat.ofHom (X := TwistedValue A B p) (Y := C.value R (totalPoint p)) (rationalUnitAt q p)

/-- **The map from the twisted external product given by bilinear maps at the rational points.** -/
def rationalUnit (q : RationalBilinear A B C) : twistedCrystal A B ⟶ convolutionPullback C :=
  ObjectProperty.homMk
    { app := fun X => rationalUnitHom q (R := X.unop.unop.1) X.unop.unop.2
      naturality := fun i => ModuleCat.hom_ext <| LinearMap.ext fun v =>
        rationalUnitAt_transition q i.unop.unop.1 i.unop.unop.2 v }

theorem valueMap_rationalUnit (q : RationalBilinear A B C) (p : TwistedDRPoint k M R)
    (a : A.value R (basePoint p)) (b : B.value R (fibrePoint p)) :
    Crystal.valueMap (rationalUnit q) R p (a ⊗ₜ b) =
      pairAt q (basePoint p) (fibrePoint p) (totalPoint p) a b :=
  rfl

variable (k M) in
omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- There is a point of the convolution Grassmannian with given images. -/
theorem exists_rationalTwisted (a b : TorusGrassmannianPoints k M) :
    ∃ p : TwistedDRPoint k M (CommAlgCat.of k k),
      basePoint p = constPoint _ a ∧ totalPoint p = constPoint _ (a + b) := by
  obtain ⟨p, hp⟩ := (bijective_twistedFst_convolutionMul (k := k) (H := AddMonoidAlgebra k M)
    (Red (CommAlgCat.of k k))).2 (constPoint _ a, constPoint _ (a + b))
  exact ⟨p, (Prod.ext_iff.1 hp).1, (Prod.ext_iff.1 hp).2⟩

/-- The rational point of the convolution Grassmannian over `a` with image `a + b`. -/
def rationalTwisted (a b : TorusGrassmannianPoints k M) : TwistedDRPoint k M (CommAlgCat.of k k) :=
  (exists_rationalTwisted k M a b).choose

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
theorem basePoint_rationalTwisted (a b : TorusGrassmannianPoints k M) :
    basePoint (rationalTwisted a b) = constPoint _ a :=
  (exists_rationalTwisted k M a b).choose_spec.1

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
theorem totalPoint_rationalTwisted (a b : TorusGrassmannianPoints k M) :
    totalPoint (rationalTwisted a b) = constPoint _ (a + b) :=
  (exists_rationalTwisted k M a b).choose_spec.2

theorem fibrePoint_rationalTwisted (a b : TorusGrassmannianPoints k M) :
    fibrePoint (rationalTwisted a b) = constPoint _ b :=
  eq_constPoint fun p => by
    rw [degree_fibrePoint, basePoint_rationalTwisted, totalPoint_rationalTwisted,
      degree_constPoint, degree_constPoint]
    exact add_sub_cancel_left (G := TorusGrassmannianPoints k M) _ _

/-- The value at a point of a map to an inverse image. -/
def mapAt (η : twistedCrystal A B ⟶ convolutionPullback C) (p : TwistedDRPoint k M R) :
    TwistedValue A B p →ₗ[R] C.value R (totalPoint p) :=
  (Crystal.valueMap η R p).hom

theorem mapAt_transition (η : twistedCrystal A B ⟶ convolutionPullback C) (f : R ⟶ S)
    {p : TwistedDRPoint k M R} {p' : TwistedDRPoint k M S} (h : pullTwisted f p = p')
    (v : TwistedValue A B p) :
    mapAt η p' (twistedTransition A B f h v) =
      C.transition f ((pullPoint_totalPoint f p).trans (congrArg totalPoint h)) (mapAt η p v) :=
  (twistedCrystal A B).valueMap_transition η f h v

/-- The values at the rational points of a map to an inverse image. -/
def rationalOfMap (η : twistedCrystal A B ⟶ convolutionPullback C) : RationalBilinear A B C :=
  fun a b => ((TensorProduct.mk k _ _).compr₂ ((C.congr (totalPoint_rationalTwisted a b)).toLinearMap ∘ₗ
    mapAt η (rationalTwisted a b))).compl₁₂
      (A.congr (basePoint_rationalTwisted a b).symm).toLinearMap
      (B.congr (fibrePoint_rationalTwisted a b).symm).toLinearMap

/-- At a point that comes from a rational point the elements are the parts of the rational value. -/
theorem transition_eq_part (X : Crystal (loopQuotient k (AddMonoidAlgebra k M)))
    {s : DRPoint k M (CommAlgCat.of k k)} {z : DRPoint k M R} {y : TorusGrassmannianPoints k M}
    (hs : s = constPoint _ y) (h : pullPoint (scalarMap R) s = z) (u : X.value (CommAlgCat.of k k) s) :
    X.transition (scalarMap R) h u = part X z y (X.congr hs u) := by
  subst hs
  obtain rfl : constPoint R y = z := (pullPoint_constPoint _ y).symm.trans h
  exact part_constPoint X y u

/-- The rational value read at an equal point. -/
theorem transition_congr_eq_part (X : Crystal (loopQuotient k (AddMonoidAlgebra k M)))
    {s : DRPoint k M (CommAlgCat.of k k)} {z : DRPoint k M R} {y : TorusGrassmannianPoints k M}
    (hs : constPoint _ y = s) (h : pullPoint (scalarMap R) s = z) (v : rationalValue X y) :
    X.transition (scalarMap R) h (X.congr hs v) = part X z y v := by
  subst hs
  exact transition_eq_part X rfl h v

/-- **A map to an inverse image is given by its values at the rational points.** -/
theorem mapAt_part_tmul (η : twistedCrystal A B ⟶ convolutionPullback C) (p : TwistedDRPoint k M R)
    (a : TorusGrassmannianPoints k M) (v : rationalValue A a) (b : TorusGrassmannianPoints k M)
    (w : rationalValue B b) :
    mapAt η p (part A (basePoint p) a v ⊗ₜ part B (fibrePoint p) b w) =
      (degreeIdempotent (basePoint p) a * degreeIdempotent (fibrePoint p) b) •
        part C (totalPoint p) (a + b) (rationalOfMap η a b v w) := by
  set e := degreeIdempotent (basePoint p) a * degreeIdempotent (fibrePoint p) b with hedef
  have he : IsIdempotentElem e := (isIdempotentElem_degreeIdempotent _ a).mul
    (isIdempotentElem_degreeIdempotent _ b)
  let P := piece R e
  let p' : TwistedDRPoint k M P := pullTwisted (pieceMap R e) p
  have hdeg : ∀ q, degree (basePoint p') q = a ∧ degree (fibrePoint p') q = b := fun q => by
    have hq : e ∉ (PrimeSpectrum.comap (pieceMap R e).hom.toRingHom q).asIdeal := fun hq =>
      q.2.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [← pieceMap_idempotent R e]; exact hq))
    obtain ⟨h1, h2⟩ := not_or.1 fun h =>
      hq ((PrimeSpectrum.comap (pieceMap R e).hom.toRingHom q).2.mul_mem_iff_mem_or_mem.2 h)
    rw [degreeIdempotent_notMem_iff] at h1 h2
    rw [← pullPoint_basePoint, ← pullPoint_fibrePoint, degree_pullPoint, degree_pullPoint]
    exact ⟨h1, h2⟩
  have hp' : pullTwisted (scalarMap P) (rationalTwisted a b) = p' := twistedSquare_ext
    (((pullPoint_basePoint _ _).symm.trans ((congrArg (pullPoint _) (basePoint_rationalTwisted a b)).trans
      (pullPoint_constPoint _ a))).trans (eq_constPoint fun q => (hdeg q).1).symm)
    (((pullPoint_totalPoint _ _).symm.trans ((congrArg (pullPoint _)
      (totalPoint_rationalTwisted a b)).trans (pullPoint_constPoint _ _))).trans
        (eq_constPoint fun q => by
          rw [← (hdeg q).1, ← (hdeg q).2, degree_fibrePoint]
          exact (add_sub_cancel (G := TorusGrassmannianPoints k M) _ _).symm).symm)
  refine eq_of_piece C he (pullPoint_totalPoint (pieceMap R e) p) ?_ ?_ ?_
  · rw [← map_smul, hedef, ← TensorProduct.smul_tmul_smul, smul_part, smul_part]
  · rw [← mul_smul, he.eq]
  rw [← mapAt_transition η (pieceMap R e) rfl, twistedTransition_tmul, transition_part_map,
    transition_part_map, LinearMap.map_smulₛₗ, transition_part_map]
  refine Eq.trans ?_ (Eq.symm ((congrArg (· • _) (pieceMap_idempotent R e)).trans (one_smul _ _)))
  rw [← transition_congr_eq_part A (basePoint_rationalTwisted a b).symm
      ((pullPoint_basePoint _ _).trans (congrArg basePoint hp')),
    ← transition_congr_eq_part B (fibrePoint_rationalTwisted a b).symm
      ((pullPoint_fibrePoint _ _).trans (congrArg fibrePoint hp'))]
  exact (mapAt_transition η (scalarMap P) hp' (A.congr _ v ⊗ₜ B.congr _ w)).trans
    (transition_eq_part C (totalPoint_rationalTwisted a b) _ _)

/-- **Maps to an inverse image agree when their values at the rational points do.** -/
theorem map_ext_rational {η η' : twistedCrystal A B ⟶ convolutionPullback C}
    (h : ∀ a b v w, rationalOfMap η a b v w = rationalOfMap η' a b v w) : η = η' := by
  refine ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext ?_)
  obtain ⟨⟨⟨R, p⟩⟩⟩ := X
  have key : TensorProduct.curry (mapAt η p) = TensorProduct.curry (mapAt η' p) :=
    part_ext₂ fun a v b w => (mapAt_part_tmul η p a v b w).trans
      ((congrArg _ (congrArg _ (h a b v w))).trans (mapAt_part_tmul η' p a v b w).symm)
  exact TensorProduct.ext' fun x y => LinearMap.congr_fun₂ key x y

/-- Over the field the part at the only value is the whole value. -/
theorem part_constPoint_apply (X : Crystal (loopQuotient k (AddMonoidAlgebra k M)))
    (y : TorusGrassmannianPoints k M) (v : rationalValue X y) :
    part X (constPoint (CommAlgCat.of k k) y) y v = v :=
  (part_constPoint X y v).symm.trans
    ((X.transition_congr (CommAlgCat.hom_ext (Subsingleton.elim _ _)) _ (pullPoint_id _) v).trans
      (X.transition_id _ v))

/-- At rational points the bilinear maps are the given ones. -/
theorem pairAt_congr (q : RationalBilinear A B C) {a b : TorusGrassmannianPoints k M}
    {x y z : DRPoint k M (CommAlgCat.of k k)} (hx : constPoint _ a = x) (hy : constPoint _ b = y)
    (hz : constPoint _ (a + b) = z) (v : rationalValue A a) (w : rationalValue B b) :
    pairAt q x y z (A.congr hx v) (B.congr hy w) = C.congr hz (q a b v w) := by
  subst hx hy hz
  have h := pairAt_part (R := CommAlgCat.of k k) (z₁ := constPoint _ a) (z₂ := constPoint _ b)
    (z₃ := constPoint _ (a + b)) q a v b w
  rw [part_constPoint_apply, part_constPoint_apply, part_constPoint_apply,
    degreeIdempotent_constPoint, degreeIdempotent_constPoint, one_mul] at h
  exact h.trans (one_smul _ _)

/-- The rational values of the map given by bilinear maps, followed by a map of crystals. -/
theorem rationalOfMap_rationalUnit {Y : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
    (q : RationalBilinear A B C) (f : C ⟶ Y) (a b : TorusGrassmannianPoints k M)
    (v : rationalValue A a) (w : rationalValue B b) :
    rationalOfMap (rationalUnit q ≫ (Crystal.inverseImage (convolutionMul k _)).map f) a b v w =
      Crystal.valueMap f (CommAlgCat.of k k) (constPoint _ (a + b)) (q a b v w) := by
  have h := pairAt_congr q (basePoint_rationalTwisted a b).symm (fibrePoint_rationalTwisted a b).symm
    (totalPoint_rationalTwisted a b).symm v w
  have key : ∀ {z : DRPoint k M (CommAlgCat.of k k)} (hz : z = constPoint _ (a + b))
      (c : rationalValue C (a + b)), Y.congr hz (Crystal.valueMap f (CommAlgCat.of k k) z
        (C.congr hz.symm c)) = Crystal.valueMap f (CommAlgCat.of k k) (constPoint _ (a + b)) c := by
    rintro z rfl c
    rfl
  exact (congrArg (fun c => Y.congr (totalPoint_rationalTwisted a b)
    (Crystal.valueMap f (CommAlgCat.of k k) _ c)) h).trans (key _ _)

/-- **A crystal through whose rational values all families of bilinear maps factor uniquely is the
direct image of the twisted external product.** -/
def directImageOfRational (q : RationalBilinear A B C)
    (hq : ∀ (W : TorusGrassmannianPoints k M → ModuleCat.{u} k)
      (q' : ∀ a b, rationalValue A a →ₗ[k] rationalValue B b →ₗ[k] W (a + b)),
      ∃! f : ∀ y, rationalValue C y ⟶ W y, ∀ a b v w,
        (f (a + b)).hom (q a b v w) = q' a b v w) :
    (Crystal.inverseImage (convolutionMul k (AddMonoidAlgebra k M)) ⋙
      coyoneda.obj (op (twistedCrystal A B))).CorepresentableBy C where
  homEquiv {Y} := Equiv.ofBijective
    (fun f => rationalUnit q ≫ (Crystal.inverseImage (convolutionMul k _)).map f)
    ⟨fun f f' h => crystalHom_ext C fun y => by
      let q' : RationalBilinear A B Y := fun a b =>
        (q a b).compr₂ (Crystal.valueMap f' (CommAlgCat.of k k) (constPoint _ (a + b))).hom
      exact congrFun ((hq (fun y => rationalValue Y y) q').unique
        (y₁ := fun y => Crystal.valueMap f _ (constPoint _ y))
        (y₂ := fun y => Crystal.valueMap f' _ (constPoint _ y))
        (fun a b v w => (rationalOfMap_rationalUnit q f a b v w).symm.trans
          ((congrArg (fun η => rationalOfMap η a b v w) h).trans
            (rationalOfMap_rationalUnit q f' a b v w)))
        fun _ _ _ _ => rfl) y, fun η => by
      obtain ⟨f, hf, -⟩ := hq (fun y => rationalValue Y y) (rationalOfMap η)
      refine ⟨crystalMap f, map_ext_rational fun a b v w => ?_⟩
      rw [rationalOfMap_rationalUnit, valueMap_crystalMap]
      exact hf a b v w⟩
  homEquiv_comp g f := (congrArg (rationalUnit q ≫ ·) (Functor.map_comp _ f g)).trans
    (Category.assoc _ _ _).symm

/-- The bilinear maps depend on the points alone. -/
theorem congr_pairAt (q : RationalBilinear A B C) {x x' y y' z z' : DRPoint k M R} (hx : x = x')
    (hy : y = y') (hz : z' = z) (a : A.value R x) (b : B.value R y) :
    C.congr hz (pairAt q x' y' z' (A.congr hx a) (B.congr hy b)) = pairAt q x y z a b := by
  subst hx hy hz
  rfl

section Product

variable [IsAlgClosed k] [CharZero k] {A B C : TorusDModule k M}
  (q : RationalBilinear A.crystal B.crystal C.crystal)
  (hq : ∀ (W : TorusGrassmannianPoints k M → ModuleCat.{u} k)
    (q' : ∀ a b, rationalValue A.crystal a →ₗ[k] rationalValue B.crystal b →ₗ[k] W (a + b)),
    ∃! f : ∀ y, rationalValue C.crystal y ⟶ W y, ∀ a b v w,
      (f (a + b)).hom (q a b v w) = q' a b v w)

/-- **The convolution product given by universal bilinear maps at the rational points.** -/
def productOfRational : ConvolutionProduct A B C where
  twisted := twistedTensor A.crystal B.equivariance
  directImage := directImageOfRational q hq

/-- The convolution of two elements is given by the bilinear maps. -/
theorem productOfRational_mul {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y z : DRPoint k M R} {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
    (a : A.crystal.value R x) (b : B.crystal.value R y) :
    (productOfRational q hq).mul h a b = pairAt q x y z a b :=
  congr_pairAt q h.2.2.1.symm h.eq_fibrePoint h.2.2.2 a b

end Product

end StatementNotions.SatakeTorus

end
