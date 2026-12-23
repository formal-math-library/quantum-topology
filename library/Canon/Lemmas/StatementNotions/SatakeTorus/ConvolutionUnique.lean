import Canon.Lemmas.StatementNotions.SatakeTorus.UniversalPairing

/-!
# Convolution products on the Grassmannian of a torus are unique

Two twisted external products of the same crystals are isomorphic by exactly one isomorphism that
respects the tensor products of values, so a map out of a convolution product is determined by its
values at the convolutions of elements, and any two convolution products are canonically isomorphic.

## Main results

* `StatementNotions.SatakeTorus.TwistedProduct.comparison`: two twisted external products agree.
* `StatementNotions.SatakeTorus.ConvolutionProduct.comparison`: two convolution products agree.
-/

noncomputable section

universe u w

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory LanglandsStatement
open scoped TensorProduct

namespace StatementNotions.SatakeTorus

section Maps

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type w} {A B : Crystal F}
  (L : ∀ (R : CommAlgCat.{u} k) (y : F.obj (Red R)), A.value R y ⟶ B.value R y)
  (hL : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {y : F.obj (Red R)} {z : F.obj (Red S)}
    (h : F.map (redMap f) y = z) (v : A.value R y),
    L S z (A.transition f h v) = B.transition f h (L R y v))

/-- A family of linear maps between the values that commutes with the maps of points is a map of
crystals. -/
def Crystal.homMk : A ⟶ B :=
  ObjectProperty.homMk
    { app := fun X => L X.unop.unop.1 X.unop.unop.2
      naturality := fun i => ModuleCat.hom_ext <| LinearMap.ext fun v =>
        hL i.unop.unop.1 i.unop.unop.2 v }

theorem Crystal.valueMap_homMk (R : CommAlgCat.{u} k) (y : F.obj (Red R)) :
    Crystal.valueMap (Crystal.homMk L hL) R y = L R y :=
  rfl

/-- Maps of crystals agree when they do on all values. -/
theorem Crystal.hom_ext {φ ψ : A ⟶ B}
    (h : ∀ (R : CommAlgCat.{u} k) (y : F.obj (Red R)),
      Crystal.valueMap φ R y = Crystal.valueMap ψ R y) : φ = ψ :=
  ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun X => h X.unop.unop.1 X.unop.unop.2)

end Maps

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {R S : CommAlgCat.{u} k}

/-- Two loops of a torus with one class differ by an arc. -/
theorem exists_arc_of_loopQuotientPoint_eq {g g' : LoopGroup k (AddMonoidAlgebra k M) R}
    (h : loopQuotientPoint k (AddMonoidAlgebra k M) R g = loopQuotientPoint k _ R g') :
    ∃ u : ArcGroup k (AddMonoidAlgebra k M) R,
      g' = g * ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) R u := by
  have h' : AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) R g =
      AffineGrassmannian.ofLoop k _ R g' := (bijective_torusCosetPoint k M R).1 h
  obtain ⟨u, hu⟩ := QuotientGroup.eq.1 h'
  exact ⟨u, by rw [hu, mul_inv_cancel_left]⟩

/-- The class of a loop and a point is carried to such a class by maps of algebras. -/
theorem IsTwistedClass.map {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (f : R ⟶ S) :
    IsTwistedClass (R := Red S) ((loopGroupPresheaf k (AddMonoidAlgebra k M)).map (redMap f) g)
      (pullPoint f x) (pullPoint f y) (pullPoint f z) (pullTwisted f p) := by
  obtain ⟨rfl, h₂, h₃, rfl⟩ := h
  refine ⟨(loopQuotientPoint_map (redMap f) g).symm, h₂.map (redMap f), ?_, ?_⟩
  · exact (pullPoint_basePoint f p).symm.trans (congrArg (pullPoint f) h₃)
  · exact (pullPoint_totalPoint f p).symm

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **Every point of the convolution Grassmannian of a torus is the class of a loop and a point.** -/
theorem exists_isTwistedClass (p : TwistedDRPoint k M R) :
    ∃ g, IsTwistedClass g (basePoint p) (fibrePoint p) (totalPoint p) p := by
  obtain ⟨g, hg⟩ := loopQuotientPoint_torus_surjective k M (Red R) (basePoint p)
  refine ⟨g, hg, isTranslate_iff_degree.2 fun q => ?_, rfl, rfl⟩
  rw [hg, degree_fibrePoint]
  exact (add_sub_cancel (G := TorusGrassmannianPoints k M) _ _).symm

section Comparison

variable {A B : Crystal (loopQuotient k (AddMonoidAlgebra k M))} {θ : Equivariance B}

/-- The comparison of two twisted external products at one point. -/
def TwistedProduct.compareAt (T T' : TwistedProduct A θ) (p : TwistedDRPoint k M R) :
    T.crystal.value R p ⟶ T'.crystal.value R p :=
  ModuleCat.ofHom ((T'.iso (exists_isTwistedClass p).choose_spec).toLinearMap ∘ₗ
    (T.iso (exists_isTwistedClass p).choose_spec).symm.toLinearMap)

/-- It respects the tensor products of values at all loops and points with that class. -/
theorem TwistedProduct.compareAt_iso (T T' : TwistedProduct A θ) {p : TwistedDRPoint k M R}
    {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    (h : IsTwistedClass g x y z p) (v : A.value R x ⊗[R] B.value R y) :
    T.compareAt T' p (T.iso h v) = T'.iso h v := by
  have h₀ := (exists_isTwistedClass p).choose_spec
  obtain rfl := h.eq_fibrePoint
  obtain ⟨h₁, h₂, rfl, rfl⟩ := id h
  obtain ⟨u, rfl⟩ := exists_arc_of_loopQuotientPoint_eq (h₀.1.trans h₁.symm)
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v v' hv hv' => simp only [map_add, hv, hv']
  | tmul a b =>
    have hu : IsTranslate (ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) _ u) (fibrePoint p)
      (fibrePoint p) := isTranslate_arc_iff.2 rfl
    rw [← T.balanced hu h₀ h, ← T'.balanced hu h₀ h]
    exact congrArg (T'.iso h₀) ((T.iso h₀).symm_apply_apply _)

/-- The comparison commutes with the maps of points. -/
theorem TwistedProduct.compareAt_transition (T T' : TwistedProduct A θ) (f : R ⟶ S)
    {p : TwistedDRPoint k M R} {q : TwistedDRPoint k M S} (h : pullTwisted f p = q)
    (v : T.crystal.value R p) :
    T.compareAt T' q (T.crystal.transition f h v) =
      T'.crystal.transition f h (T.compareAt T' p v) := by
  subst h
  have h₀ := (exists_isTwistedClass p).choose_spec
  obtain ⟨v, rfl⟩ := (T.iso h₀).surjective v
  rw [T.compareAt_iso T' h₀]
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v v' hv hv' => simp only [map_add, hv, hv']
  | tmul a b =>
    rw [← T.natural f h₀ (h₀.map f) rfl rfl rfl rfl, ← T'.natural f h₀ (h₀.map f) rfl rfl rfl rfl]
    exact T.compareAt_iso T' (h₀.map f) _

/-- The map between two twisted external products. -/
def TwistedProduct.compare (T T' : TwistedProduct A θ) : T.crystal ⟶ T'.crystal :=
  Crystal.homMk (fun _ p => T.compareAt T' p) fun f _ _ h v => T.compareAt_transition T' f h v

/-- A map out of a twisted external product is given on the tensor products of values. -/
theorem TwistedProduct.hom_ext (T : TwistedProduct A θ)
    {D : Crystal (twistedSquare k (AddMonoidAlgebra k M))} {φ ψ : T.crystal ⟶ D}
    (H : ∀ {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (a : A.value R x) (b : B.value R y), Crystal.valueMap φ R p (T.iso h (a ⊗ₜ b)) =
        Crystal.valueMap ψ R p (T.iso h (a ⊗ₜ b))) : φ = ψ := by
  refine Crystal.hom_ext fun R p => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  obtain ⟨g, h⟩ := exists_isTwistedClass p
  obtain ⟨v, rfl⟩ := (T.iso h).surjective v
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v v' hv hv' => simp only [map_add, hv, hv']
  | tmul a b => exact H h a b

/-- **Two twisted external products are isomorphic**, by the isomorphism that respects the tensor
products of values. -/
def TwistedProduct.comparison (T T' : TwistedProduct A θ) : T.crystal ≅ T'.crystal where
  hom := T.compare T'
  inv := T'.compare T
  hom_inv_id := T.hom_ext fun h _ _ =>
    (congrArg (T'.compareAt T _) (T.compareAt_iso T' h _)).trans (T'.compareAt_iso T h _)
  inv_hom_id := T'.hom_ext fun h _ _ =>
    (congrArg (T.compareAt T' _) (T'.compareAt_iso T h _)).trans (T.compareAt_iso T' h _)

end Comparison

section Product

variable [IsAlgClosed k] [CharZero k] {A B C C' D : TorusDModule k M}

/-- A map of crystals out of a convolution product is determined by its values at the convolutions
of elements. -/
theorem ConvolutionProduct.crystalHom_ext (c : ConvolutionProduct A B C)
    {Y : Crystal (loopQuotient k (AddMonoidAlgebra k M))} {φ ψ : C.crystal ⟶ Y}
    (H : ∀ {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap φ R z (c.mul h a b) = Crystal.valueMap ψ R z (c.mul h a b)) :
    φ = ψ := by
  refine c.directImage.homEquiv.injective ?_
  rw [c.directImage.homEquiv_eq, c.directImage.homEquiv_eq ψ]
  refine c.twisted.hom_ext fun {R g x y z p} h a b => ?_
  obtain ⟨h₁, h₂, h₃, rfl⟩ := id h
  exact H h a b

/-- **A map out of a convolution product is determined by its values at the convolutions of
elements.** -/
theorem ConvolutionProduct.hom_ext (c : ConvolutionProduct A B C) {φ ψ : C ⟶ D}
    (H : ∀ {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap φ.1 R z (c.mul h a b) = Crystal.valueMap ψ.1 R z (c.mul h a b)) :
    φ = ψ :=
  Subtype.ext (c.crystalHom_ext H)

/-- The map between two convolution products. -/
def ConvolutionProduct.compare (c : ConvolutionProduct A B C) (c' : ConvolutionProduct A B C') :
    C ⟶ C' :=
  ⟨c.directImage.homEquiv.symm
      (c.twisted.compare c'.twisted ≫ c'.directImage.homEquiv (𝟙 C'.crystal)),
    C.equivariance.valueMap_comm C'.equivariance _⟩

/-- It carries the convolution of two elements to their convolution. -/
theorem ConvolutionProduct.compare_mul (c : ConvolutionProduct A B C)
    (c' : ConvolutionProduct A B C') {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y z : DRPoint k M R} {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
    (a : A.crystal.value R x) (b : B.crystal.value R y) :
    Crystal.valueMap (c.compare c').1 R z (c.mul h a b) = c'.mul h a b := by
  have key := c.directImage.homEquiv.apply_symm_apply
    (c.twisted.compare c'.twisted ≫ c'.directImage.homEquiv (𝟙 C'.crystal))
  rw [c.directImage.homEquiv_eq] at key
  obtain ⟨h₁, h₂, h₃, rfl⟩ := id h
  refine (congrArg (fun φ => Crystal.valueMap φ R p (c.twisted.iso h (a ⊗ₜ b))) key).trans ?_
  exact congrArg (Crystal.valueMap (c'.directImage.homEquiv (𝟙 C'.crystal)) R p)
    (c.twisted.compareAt_iso c'.twisted h _)

/-- **Two convolution products are isomorphic**, by the isomorphism that carries convolutions of
elements to one another. -/
def ConvolutionProduct.comparison (c : ConvolutionProduct A B C) (c' : ConvolutionProduct A B C') :
    C ≅ C' where
  hom := c.compare c'
  inv := c'.compare c
  hom_inv_id := c.hom_ext fun h a b =>
    (congrArg (Crystal.valueMap (c'.compare c).1 _ _) (c.compare_mul c' h a b)).trans
      (c'.compare_mul c h a b)
  inv_hom_id := c'.hom_ext fun h a b =>
    (congrArg (Crystal.valueMap (c.compare c').1 _ _) (c'.compare_mul c h a b)).trans
      (c.compare_mul c' h a b)

/-! ### Convolutions of elements generate -/

/-- The bilinear maps of a convolution product at the rational points. -/
def ConvolutionProduct.rational (c : ConvolutionProduct A B C) :
    RationalBilinear A.crystal B.crystal C.crystal :=
  rationalOfMap ((twistedTensor A.crystal B.equivariance).compare c.twisted ≫
    c.directImage.homEquiv (𝟙 C.crystal))

/-- **The convolution of two elements is given by bilinear maps at the rational points.** -/
theorem ConvolutionProduct.mul_eq (c : ConvolutionProduct A B C)
    {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (a : A.crystal.value R x)
    (b : B.crystal.value R y) : c.mul h a b = pairAt c.rational x y z a b := by
  obtain rfl := h.eq_fibrePoint
  obtain ⟨h₁, h₂, rfl, rfl⟩ := id h
  let η := (twistedTensor A.crystal B.equivariance).compare c.twisted ≫
    c.directImage.homEquiv (𝟙 C.crystal)
  have h₃ : c.mul h a b = mapAt η p (a ⊗ₜ b) :=
    (congrArg (Crystal.valueMap (c.directImage.homEquiv (𝟙 C.crystal)) R p)
      ((twistedTensor A.crystal B.equivariance).compareAt_iso c.twisted h (a ⊗ₜ b))).symm
  refine h₃.trans (LinearMap.congr_fun₂ (f := TensorProduct.curry (mapAt η p))
    (part_ext₂ fun a v b w => ?_) a b)
  exact (mapAt_part_tmul η p a v b w).trans (pairAt_part c.rational a v b w).symm

/-- The map to a quotient. -/
def quotientMap {V : ModuleCat.{u} k} (N : Submodule k V) : V ⟶ ModuleCat.of k (V ⧸ N) :=
  ModuleCat.ofHom N.mkQ

/-- The convolutions of rational values generate the rational values. -/
theorem ConvolutionProduct.eq_top_of_rational_mem (c : ConvolutionProduct A B C)
    (N : ∀ y : TorusGrassmannianPoints k M, Submodule k (rationalValue C.crystal y))
    (hN : ∀ a b v w, c.rational a b v w ∈ N (a + b)) (y : TorusGrassmannianPoints k M) :
    N y = ⊤ := by
  let W (y : TorusGrassmannianPoints k M) : ModuleCat.{u} k :=
    ModuleCat.of k (rationalValue C.crystal y ⧸ N y)
  let f (y : TorusGrassmannianPoints k M) :
      rationalValue C.crystal y ⟶ rationalValue (crystalOfFamily W) y :=
    quotientMap (N y) ≫ (familyValueEquiv W y).toModuleIso.hom
  have h : crystalMap f = crystalMap fun _ => 0 := c.crystalHom_ext fun {R g x y z p} h a b => by
    rw [c.mul_eq]
    refine LinearMap.congr_fun₂ (f := (pairAt c.rational x y z).compr₂
      (Crystal.valueMap (crystalMap f) R z).hom) (g := (pairAt c.rational x y z).compr₂
      (Crystal.valueMap (crystalMap fun _ => 0) R z).hom) (part_ext₂ fun a v b w => ?_) a b
    rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, pairAt_part, map_smul, map_smul,
      valueMap_part, valueMap_part, valueMap_crystalMap, valueMap_crystalMap]
    refine congrArg (_ • ·) (congrArg (part (crystalOfFamily W) z (a + b)) ?_)
    exact (congrArg (familyValueEquiv W (a + b))
      ((Submodule.Quotient.mk_eq_zero (N (a + b))).2 (hN a b v w))).trans (map_zero _)
  refine (Submodule.eq_top_iff'.2 fun v => ?_)
  have hv := congrArg (fun φ => (Crystal.valueMap φ (CommAlgCat.of k k) (constPoint _ y)).hom v) h
  simp only [valueMap_crystalMap] at hv
  exact (Submodule.Quotient.mk_eq_zero (N y)).1
    ((familyValueEquiv W y).injective (hv.trans (map_zero (familyValueEquiv W y)).symm))

/-- **Linear maps out of a value of a convolution product agree when they do on the convolutions of
elements.** -/
theorem ConvolutionProduct.linearMap_ext (c : ConvolutionProduct A B C) {P : Type u}
    [AddCommGroup P] [Module R P] {z : DRPoint k M R} {L L' : C.crystal.value R z →ₗ[R] P}
    (H : ∀ {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y : DRPoint k M R}
      {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (a : A.crystal.value R x)
      (b : B.crystal.value R y), L (c.mul h a b) = L' (c.mul h a b)) : L = L' := by
  refine part_ext C.crystal fun y v => ?_
  refine Submodule.eq_top_iff'.1 (c.eq_top_of_rational_mem (fun y => LinearMap.eqLocus
    (L.comp (part C.crystal z y)) (L'.comp (part C.crystal z y))) (fun a b v w => ?_) y) v
  obtain ⟨p, hp⟩ := (bijective_twistedFst_convolutionMul (k := k) (H := AddMonoidAlgebra k M)
    (Red R)).2 (constPoint R a, z)
  obtain ⟨hx, rfl⟩ : basePoint p = constPoint R a ∧ totalPoint p = z := Prod.ext_iff.1 hp
  obtain ⟨g, h⟩ := exists_isTwistedClass p
  have hi : degreeIdempotent (fibrePoint p) b = degreeIdempotent (totalPoint p) (a + b) :=
    idempotent_ext (isIdempotentElem_degreeIdempotent _ _) (isIdempotentElem_degreeIdempotent _ _)
      fun q => by
        rw [degreeIdempotent_notMem_iff, degreeIdempotent_notMem_iff, degree_fibrePoint, hx,
          degree_constPoint]
        exact sub_eq_iff_eq_add' (G := TorusGrassmannianPoints k M)
  have key := H h (part A.crystal (basePoint p) a v) (part B.crystal (fibrePoint p) b w)
  rw [c.mul_eq, pairAt_part, hi, hx, degreeIdempotent_constPoint, one_mul, smul_part] at key
  exact key

omit [IsAlgClosed k] [CharZero k] in
/-- Three elements can be convolved in both orders. -/
theorem exists_threefold {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y w xy xyw : DRPoint k M R} {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y xy p)
    (h' : IsTwistedClass g' xy w xyw p') :
    ∃ (g'' : LoopGroup k (AddMonoidAlgebra k M) (Red R)) (yw : DRPoint k M R)
      (q q' : TwistedDRPoint k M R), IsTwistedClass (g * g'') xy w xyw p' ∧
        IsTwistedClass g'' y w yw q ∧ IsTwistedClass g x yw xyw q' := by
  obtain ⟨g'', rfl⟩ := loopQuotientPoint_torus_surjective k M (Red R) y
  have hxy : loopQuotientPoint k _ _ (g * g'') = xy := by
    rw [isTranslate_iff.1 h.2.1, loopSMul_point]
  let yw : DRPoint k M R := loopSMul g'' w
  have hw : IsTranslate (g * g'') w xyw := isTranslate_iff_degree.2 fun r => by
    rw [hxy, isTranslate_iff_degree.1 h'.2.1, h'.1]
  have hyw : IsTranslate g yw xyw := isTranslate_iff.2 <| by
    rw [isTranslate_iff.1 hw]
    exact (loopSMul_mul g g'' w).symm
  obtain ⟨q, hq⟩ := (bijective_twistedFst_convolutionMul (k := k) (H := AddMonoidAlgebra k M)
    (Red R)).2 (loopQuotientPoint k _ _ g'', yw)
  obtain ⟨q', hq'⟩ := (bijective_twistedFst_convolutionMul (k := k) (H := AddMonoidAlgebra k M)
    (Red R)).2 (x, xyw)
  exact ⟨g'', yw, q, q', ⟨hxy, hw, h'.2.2⟩, ⟨rfl, isTranslate_iff.2 rfl, Prod.ext_iff.1 hq⟩,
    ⟨h.1, hyw, Prod.ext_iff.1 hq'⟩⟩

/-- **A map out of a threefold convolution is determined by its values at the convolutions of three
elements.** -/
theorem ConvolutionProduct.hom_ext₃ {A B C D E F : TorusDModule k M} (c : ConvolutionProduct A B D)
    (d : ConvolutionProduct D C E) {φ ψ : E ⟶ F}
    (H : ∀ {R : CommAlgCat.{u} k} {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y w xy yw xyw : DRPoint k M R} {p p' q q' : TwistedDRPoint k M R}
      (h : IsTwistedClass g x y xy p) (h' : IsTwistedClass (g * g') xy w xyw p')
      (_ : IsTwistedClass g' y w yw q) (_ : IsTwistedClass g x yw xyw q')
      (a : A.crystal.value R x) (b : B.crystal.value R y) (t : C.crystal.value R w),
      Crystal.valueMap φ.1 R xyw (d.mul h' (c.mul h a b) t) =
        Crystal.valueMap ψ.1 R xyw (d.mul h' (c.mul h a b) t)) : φ = ψ := by
  refine d.hom_ext fun {R g' xy w xyw p'} h' v t => ?_
  rw [d.mul_eq]
  refine LinearMap.congr_fun (f := (Crystal.valueMap φ.1 R xyw).hom ∘ₗ
    (pairAt d.rational xy w xyw).flip t) (g := (Crystal.valueMap ψ.1 R xyw).hom ∘ₗ
    (pairAt d.rational xy w xyw).flip t) (c.linearMap_ext fun {g x y p} h a b => ?_) v
  obtain ⟨g'', yw, q, q', i, j, j'⟩ := exists_threefold h h'
  have key := H h i j j' a b t
  rwa [d.mul_eq] at key

end Product

end StatementNotions.SatakeTorus

end
