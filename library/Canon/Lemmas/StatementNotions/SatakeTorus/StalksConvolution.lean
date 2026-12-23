import Canon.Lemmas.StatementNotions.SatakeTorus.StalksBilinear
import Canon.Lemmas.StatementNotions.SatakeTorus.UniversalPairing

/-!
# A comparison with stalks respects convolution

An equivalence of the Satake category on the affine Grassmannian of a torus with that of stalks
whose images have the values at the rational points as stalks, naturally, respects convolution:
the tensor product of stalks gives universal bilinear maps between values at rational points, and
so convolution products.

## Main results

* `StatementNotions.SatakeTorus.isConvolution_of_stalks`: it respects convolution.
* `StatementNotions.SatakeTorus.isConvolution_dModuleEquivalence`: so does the equivalence by values.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement
open LanglandsSatake.Torus
open scoped Classical

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

section Bilinear

variable {A A' B B' C P P' P₂₃ P₁₂₃ : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
  {R : CommAlgCat.{u} k}

/-- The bilinear maps commute with maps of crystals when their rational values do. -/
theorem valueMap_pairAt (φ : A ⟶ A') (ψ : B ⟶ B') (χ : P ⟶ P') (q : RationalBilinear A B P)
    (q' : RationalBilinear A' B' P')
    (h : ∀ a b v w, (Crystal.valueMap χ (CommAlgCat.of k k) _).hom (q a b v w) =
      q' a b ((Crystal.valueMap φ (CommAlgCat.of k k) _).hom v)
        ((Crystal.valueMap ψ (CommAlgCat.of k k) _).hom w))
    (x y z : DRPoint k M R) (a : A.value R x) (b : B.value R y) :
    Crystal.valueMap χ R z (pairAt q x y z a b) =
      pairAt q' x y z (Crystal.valueMap φ R x a) (Crystal.valueMap ψ R y b) := by
  have key : (pairAt q x y z).compr₂ (Crystal.valueMap χ R z).hom =
      (pairAt q' x y z).compl₁₂ (Crystal.valueMap φ R x).hom (Crystal.valueMap ψ R y).hom :=
    part_ext₂ fun a v b w => by
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, pairAt_part, map_smul,
        valueMap_part, valueMap_part, valueMap_part, pairAt_part, h]
  exact LinearMap.congr_fun₂ key a b

/-- The bilinear maps are associative when their rational values are. -/
theorem pairAt_assoc (q₁₂ : RationalBilinear A B P) (q₃ : RationalBilinear P C P₁₂₃)
    (q₂₃ : RationalBilinear B C P₂₃) (q₁ : RationalBilinear A P₂₃ P') (Φ : P₁₂₃ ⟶ P')
    {x y w xy yw xyw : DRPoint k M R} (hxy : ∀ p, degree xy p = degree x p + degree y p)
    (hyw : ∀ p, degree yw p = degree y p + degree w p)
    (hq : ∀ a b c v w x, part P' xyw (a + b + c)
          ((Crystal.valueMap Φ (CommAlgCat.of k k) _).hom (q₃ (a + b) c (q₁₂ a b v w) x)) =
        part P' xyw (a + (b + c)) (q₁ a (b + c) v (q₂₃ b c w x)))
    (a : A.value R x) (b : B.value R y) (c : C.value R w) :
    Crystal.valueMap Φ R xyw (pairAt q₃ xy w xyw (pairAt q₁₂ x y xy a b) c) =
      pairAt q₁ x yw xyw a (pairAt q₂₃ y w yw b c) := by
  have key : (pairAt q₁₂ x y xy).compr₂
        ((pairAt q₃ xy w xyw).compr₂ (Crystal.valueMap Φ R xyw).hom) =
      (LinearMap.llcomp R (C.value R w) (P₂₃.value R yw) (P'.value R xyw)).compl₁₂
        (pairAt q₁ x yw xyw) (pairAt q₂₃ y w yw) :=
    part_ext₂ fun a v b u => part_ext C fun c t => by
      change Crystal.valueMap Φ R xyw (pairAt q₃ xy w xyw (pairAt q₁₂ x y xy (part A x a v)
          (part B y b u)) (part C w c t)) =
        pairAt q₁ x yw xyw (part A x a v) (pairAt q₂₃ y w yw (part B y b u) (part C w c t))
      simp only [pairAt_part, map_smul, LinearMap.smul_apply, smul_smul]
      rw [valueMap_part, hq]
      refine congrArg (· • _) ?_
      calc degreeIdempotent x a * degreeIdempotent y b *
            (degreeIdempotent xy (a + b) * degreeIdempotent w c)
          = degreeIdempotent xy (a + b) * (degreeIdempotent x a * degreeIdempotent y b) *
              degreeIdempotent w c := by ring
        _ = degreeIdempotent x a * degreeIdempotent y b * degreeIdempotent w c := by
              rw [degreeIdempotent_add hxy a b]
        _ = degreeIdempotent x a * (degreeIdempotent yw (b + c) *
              (degreeIdempotent y b * degreeIdempotent w c)) := by
              rw [degreeIdempotent_add hyw b c]; ring
        _ = degreeIdempotent y b * degreeIdempotent w c *
              (degreeIdempotent x a * degreeIdempotent yw (b + c)) := by ring
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ key a b) c

end Bilinear

variable [IsAlgClosed k] [CharZero k]

variable (e : TorusDModule k M ≌ TorusSatakeCat k M)
  (s : ∀ A : TorusDModule k M,
    (stalks k M).obj (e.functor.obj A) ≅ fun y => rationalValue A.crystal y)

/-- The convolution of the images, brought back. -/
abbrev convolveBack (A B : TorusDModule k M) : TorusDModule k M :=
  e.inverse.obj (convolve (e.functor.obj A) (e.functor.obj B))

/-- The stalks of the convolution of the images. -/
def tensorStalksIso (A B : TorusDModule k M) :
    ((stalks k M).obj (e.functor.obj A) ⊗ (stalks k M).obj (e.functor.obj B) : Stalks k M) ≅
      (stalks k M).obj (e.functor.obj (convolveBack e A B)) :=
  stalksTensorConvolveIso (e.functor.obj A) (e.functor.obj B) ≪≫
    (stalks k M).mapIso (e.counitIso.app (convolve (e.functor.obj A) (e.functor.obj B))).symm

/-- The values of the convolution, as a tensor product of stalks. -/
def tensorValueIso (A B : TorusDModule k M) :
    ((stalks k M).obj (e.functor.obj A) ⊗ (stalks k M).obj (e.functor.obj B) : Stalks k M) ≅
      fun y => rationalValue (convolveBack e A B).crystal y :=
  tensorStalksIso e A B ≪≫ s (convolveBack e A B)

/-- The bilinear maps at the rational points given by the tensor product of stalks. -/
def tensorValueBilinear (A B : TorusDModule k M) :
    RationalBilinear A.crystal B.crystal (convolveBack e A B).crystal :=
  fun a b => summandBilinear (s A) (s B) (tensorValueIso e s A B).hom a b (a + b) rfl

/-- The values of a map at the rational points, as a map of families. -/
abbrev valueFamilyMap {A B : TorusDModule k M} (φ : A ⟶ B) :
    ((fun y => rationalValue A.crystal y : Stalks k M)) ⟶ fun y => rationalValue B.crystal y :=
  fun y => Crystal.valueMap φ.1 (CommAlgCat.of k k) (constPoint _ y)

variable (hs : ∀ {A B : TorusDModule k M} (φ : A ⟶ B),
  (stalks k M).map (e.functor.map φ) ≫ (s B).hom = (s A).hom ≫ valueFamilyMap φ)

/-- A map out of a convolution is brought back through the counit. -/
theorem tensorStalksIso_map {A B : TorusDModule k M} {X : TorusSatakeCat k M}
    (f : convolve (e.functor.obj A) (e.functor.obj B) ⟶ X) :
    (tensorStalksIso e A B).hom ≫ (stalks k M).map (e.functor.map (e.inverse.map f)) =
      (stalksTensorConvolveIso (e.functor.obj A) (e.functor.obj B)).hom ≫ (stalks k M).map f ≫
        (stalks k M).map (e.counitIso.inv.app X) := by
  rw [tensorStalksIso, Iso.trans_hom, Category.assoc]
  refine congrArg ((stalksTensorConvolveIso (e.functor.obj A) (e.functor.obj B)).hom ≫ ·) ?_
  exact (((stalks k M).map_comp _ _).symm.trans
    (congrArg (stalks k M).map (e.counitIso.inv.naturality f).symm)).trans
      ((stalks k M).map_comp _ _)

include hs in
/-- A map out of a convolution brought back, on the values. -/
theorem tensorValueIso_map {A B : TorusDModule k M} {X : TorusSatakeCat k M}
    (f : convolve (e.functor.obj A) (e.functor.obj B) ⟶ X) :
    (tensorValueIso e s A B).hom ≫ valueFamilyMap (e.inverse.map f) =
      (stalksTensorConvolveIso (e.functor.obj A) (e.functor.obj B)).hom ≫ (stalks k M).map f ≫
        (stalks k M).map (e.counitIso.inv.app X) ≫ (s (e.inverse.obj X)).hom := by
  rw [tensorValueIso, Iso.trans_hom, Category.assoc, ← hs (e.inverse.map f), ← Category.assoc,
    tensorStalksIso_map, Category.assoc, Category.assoc]

/-- The associativity isomorphism of convolution between the images, with the counits. -/
abbrev convolveBackAssociator (A B C : TorusDModule k M) :
    convolve (e.functor.obj (convolveBack e A B)) (e.functor.obj C) ⟶
      convolve (e.functor.obj A) (e.functor.obj (convolveBack e B C)) :=
  convolveHom (e.counitIso.hom.app (convolve (e.functor.obj A) (e.functor.obj B)))
      (𝟙 (e.functor.obj C)) ≫
    (convolveAssociator (e.functor.obj A) (e.functor.obj B) (e.functor.obj C)).hom ≫
      convolveHom (𝟙 (e.functor.obj A))
        (e.counitIso.inv.app (convolve (e.functor.obj B) (e.functor.obj C)))

/-- An isomorphism cancels inside a composite. -/
theorem hom_inv_comp {C : Type*} [Category C] {a b c d e f : C} (T : a ≅ b) (g : a ⟶ c)
    (T' : c ⟶ d) (i : d ⟶ e) (j : e ⟶ f) :
    T.hom ≫ (T.inv ≫ g ≫ T') ≫ i ≫ j = g ≫ (T' ≫ i) ≫ j := by
  simp

/-- An equality of composites persists after composing on the right. -/
theorem comp_comp_congr {C : Type*} [Category C] {a b c d a' b' e f : C} (f₁ : a ⟶ b)
    (f₂ : b ⟶ c) (f₃ : c ⟶ d) (g₁ : a ⟶ a') (g₂ : a' ⟶ b') (g₃ : b' ⟶ d) (i : d ⟶ e) (j : e ⟶ f)
    (h : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ ≫ g₃) :
    f₁ ≫ f₂ ≫ f₃ ≫ i ≫ j = g₁ ≫ g₂ ≫ (g₃ ≫ i) ≫ j := by
  simpa using congrArg (· ≫ i ≫ j) h

/-- The associativity isomorphism carried along isomorphisms. -/
theorem associator_transport {C : Type*} [Category C] [MonoidalCategory C]
    {a b c x u y u' p q q' p' : C} (Tab : a ⊗ b ≅ x) (i : x ≅ u) (Tbc : b ⊗ c ≅ y) (i' : y ≅ u')
    (Tuc : u ⊗ c ≅ p) (Txc : x ⊗ c ≅ q) (Tay : a ⊗ y ≅ q') (Tau : a ⊗ u' ≅ p')
    {l : p ⟶ q} {m : q ⟶ q'} {r : q' ⟶ p'} (hl : l = Tuc.inv ≫ i.inv ▷ c ≫ Txc.hom)
    (hm : m = ((Txc.symm ≪≫ (Tab.symm ⊗ᵢ Iso.refl c)) ≪≫ α_ a b c ≪≫
      ((Iso.refl a ⊗ᵢ Tbc) ≪≫ Tay)).hom)
    (hr : r = Tay.inv ≫ a ◁ i'.hom ≫ Tau.hom) :
    ((Tab ≪≫ i).hom ⊗ₘ 𝟙 c) ≫ Tuc.hom ≫ l ≫ m ≫ r =
      (α_ a b c).hom ≫ (𝟙 a ⊗ₘ (Tbc ≪≫ i').hom) ≫ Tau.hom := by
  subst hl hm hr
  simp [MonoidalCategory.comp_whiskerRight]

/-- The associativity isomorphism on the stalks of the images. -/
theorem tensor_convolveBackAssociator (A B C : TorusDModule k M) :
    ((tensorStalksIso e A B).hom ⊗ₘ 𝟙 ((stalks k M).obj (e.functor.obj C))) ≫
        (stalksTensorConvolveIso (e.functor.obj (convolveBack e A B)) (e.functor.obj C)).hom ≫
          (stalks k M).map (convolveBackAssociator e A B C) =
      (α_ ((stalks k M).obj (e.functor.obj A)) ((stalks k M).obj (e.functor.obj B))
          ((stalks k M).obj (e.functor.obj C))).hom ≫
        (𝟙 ((stalks k M).obj (e.functor.obj A)) ⊗ₘ (tensorStalksIso e B C).hom) ≫
          (stalksTensorConvolveIso (e.functor.obj A)
            (e.functor.obj (convolveBack e B C))).hom := by
  let X := e.functor.obj A
  let Y := e.functor.obj B
  let Z := e.functor.obj C
  let l := convolveHom (e.counitIso.hom.app (convolve X Y)) (𝟙 Z)
  let m := (convolveAssociator X Y Z).hom
  let r := convolveHom (𝟙 X) (e.counitIso.inv.app (convolve Y Z))
  have h2 : (stalks k M).map (convolveBackAssociator e A B C) =
      (stalks k M).map l ≫ (stalks k M).map m ≫ (stalks k M).map r :=
    ((stalks k M).map_comp l (m ≫ r)).trans
      (congrArg ((stalks k M).map l ≫ ·) ((stalks k M).map_comp m r))
  exact (congrArg (fun t => ((tensorStalksIso e A B).hom ⊗ₘ 𝟙 ((stalks k M).obj Z)) ≫
      (stalksTensorConvolveIso (e.functor.obj (convolveBack e A B)) Z).hom ≫ t) h2).trans <|
    associator_transport (stalksTensorConvolveIso X Y)
    ((stalks k M).mapIso (e.counitIso.app (convolve X Y)).symm) (stalksTensorConvolveIso Y Z)
    ((stalks k M).mapIso (e.counitIso.app (convolve Y Z)).symm)
    (stalksTensorConvolveIso (e.functor.obj (convolveBack e A B)) Z)
    (stalksTensorConvolveIso (convolve X Y) Z) (stalksTensorConvolveIso X (convolve Y Z))
    (stalksTensorConvolveIso X (e.functor.obj (convolveBack e B C)))
    (stalks_map_convolveHom_id_right (e.counitIso.hom.app (convolve X Y)) Z)
    (stalks_map_convolveAssociator X Y Z)
    (stalks_map_convolveHom_id_left X (e.counitIso.inv.app (convolve Y Z)))

include hs in
/-- A convolution of maps on the values. -/
theorem tensorValueIso_convolveHom {A A' B B' : TorusDModule k M} (φ : A ⟶ A') (ψ : B ⟶ B') :
    (tensorValueIso e s A B).hom ≫
        valueFamilyMap (e.inverse.map (convolveHom (e.functor.map φ) (e.functor.map ψ))) =
      ((stalks k M).map (e.functor.map φ) ⊗ₘ (stalks k M).map (e.functor.map ψ)) ≫
        (tensorValueIso e s A' B').hom :=
  (tensorValueIso_map e s hs _).trans <|
    (congrArg (fun t => (stalksTensorConvolveIso (e.functor.obj A) (e.functor.obj B)).hom ≫ t ≫
        (stalks k M).map (e.counitIso.inv.app (convolve (e.functor.obj A') (e.functor.obj B'))) ≫
          (s (convolveBack e A' B')).hom)
      (stalks_map_convolveHom (e.functor.map φ) (e.functor.map ψ))).trans (hom_inv_comp _ _ _ _ _)

include hs in
/-- The associativity isomorphism on the values. -/
theorem tensorValueIso_associator (A B C : TorusDModule k M) :
    ((tensorStalksIso e A B).hom ⊗ₘ 𝟙 ((stalks k M).obj (e.functor.obj C))) ≫
        (tensorValueIso e s (convolveBack e A B) C).hom ≫
          valueFamilyMap (e.inverse.map (convolveBackAssociator e A B C)) =
      (α_ ((stalks k M).obj (e.functor.obj A)) ((stalks k M).obj (e.functor.obj B))
          ((stalks k M).obj (e.functor.obj C))).hom ≫
        (𝟙 ((stalks k M).obj (e.functor.obj A)) ⊗ₘ (tensorStalksIso e B C).hom) ≫
          (tensorValueIso e s A (convolveBack e B C)).hom :=
  (congrArg (((tensorStalksIso e A B).hom ⊗ₘ 𝟙 ((stalks k M).obj (e.functor.obj C))) ≫ ·)
    (tensorValueIso_map e s hs (convolveBackAssociator e A B C))).trans
      (comp_comp_congr _ _ _ _ _ _ _ _ (tensor_convolveBackAssociator e A B C))

/-- The convolution product of two objects, with the stalks of the images. -/
abbrev stalksProduct (A B : TorusDModule k M) : ConvolutionProduct A B (convolveBack e A B) :=
  productOfRational (tensorValueBilinear e s A B) fun W q' =>
    existsUnique_summandBilinear_factor (s A) (s B) (tensorValueIso e s A B) W q'

include hs in
/-- Convolution of maps on the elements. -/
theorem stalksProduct_natural {A A' B B' : TorusDModule k M} (φ : A ⟶ A') (ψ : B ⟶ B')
    {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (a : A.crystal.value R x)
    (b : B.crystal.value R y) :
    Crystal.valueMap (e.inverse.map (convolveHom (e.functor.map φ) (e.functor.map ψ))).1 R z
        ((stalksProduct e s A B).mul h a b) =
      (stalksProduct e s A' B').mul h (Crystal.valueMap φ.1 R x a) (Crystal.valueMap ψ.1 R y b) := by
  rw [productOfRational_mul, productOfRational_mul]
  refine valueMap_pairAt φ.1 ψ.1 _ _ _ (fun a b v w => ?_) x y z a b
  exact map_summandBilinear ((stalks k M).map (e.functor.map φ))
    ((stalks k M).map (e.functor.map ψ)) _ (tensorValueIso_convolveHom e s hs φ ψ)
    (hs φ) (hs ψ) a b (a + b) rfl v w

omit [IsAlgClosed k] [CharZero k] in
/-- Over the class of a loop and a point the degrees add up. -/
theorem IsTwistedClass.degree_eq {R : CommAlgCat.{u} k}
    {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (q : PrimeSpectrum R) :
    degree z q = degree x q + degree y q := by
  rw [← h.1]
  exact isTranslate_iff_degree.1 h.2.1 q

include hs in
/-- Convolution of three elements. -/
theorem stalksProduct_assoc (A B C : TorusDModule k M) {R : CommAlgCat.{u} k}
    {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y w xy yw xyw : DRPoint k M R}
    {p p' q q' : TwistedDRPoint k M R} (h : IsTwistedClass g x y xy p)
    (h' : IsTwistedClass (g * g') xy w xyw p') (j : IsTwistedClass g' y w yw q)
    (j' : IsTwistedClass g x yw xyw q') (a : A.crystal.value R x) (b : B.crystal.value R y)
    (c : C.crystal.value R w) :
    Crystal.valueMap (e.inverse.map (convolveBackAssociator e A B C)).1 R xyw
        ((stalksProduct e s (convolveBack e A B) C).mul h' ((stalksProduct e s A B).mul h a b) c) =
      (stalksProduct e s A (convolveBack e B C)).mul j' a ((stalksProduct e s B C).mul j b c) := by
  rw [productOfRational_mul, productOfRational_mul, productOfRational_mul, productOfRational_mul]
  refine pairAt_assoc (tensorValueBilinear e s A B) (tensorValueBilinear e s (convolveBack e A B) C)
    (tensorValueBilinear e s B C) (tensorValueBilinear e s A (convolveBack e B C))
    (e.inverse.map (convolveBackAssociator e A B C)).1 h.degree_eq j.degree_eq
    (fun a b c v w t => ?_) a b c
  have hcongr : ∀ (j : TorusGrassmannianPoints k M) (hj : a + b + c = j),
      part (convolveBack e A (convolveBack e B C)).crystal xyw (a + b + c)
          ((valueFamilyMap (e.inverse.map (convolveBackAssociator e A B C)) (a + b + c)).hom
            (tensorValueBilinear e s (convolveBack e A B) C (a + b) c
              (tensorValueBilinear e s A B a b v w) t)) =
        part (convolveBack e A (convolveBack e B C)).crystal xyw j
          ((valueFamilyMap (e.inverse.map (convolveBackAssociator e A B C)) j).hom
            (summandBilinear (s _) (s C) (tensorValueIso e s (convolveBack e A B) C).hom
              (a + b) c j hj (tensorValueBilinear e s A B a b v w) t)) := by
    intro j hj
    subst hj
    rfl
  refine (hcongr (a + (b + c)) (add_assoc a b c)).trans
    (congrArg (part _ xyw (a + (b + c))) ?_)
  exact summandBilinear_assoc (τ := (tensorStalksIso e A B).hom)
    (τ' := (tensorStalksIso e B C).hom) _ (tensorValueIso_associator e s hs A B C)
    a b c (a + (b + c)) (add_assoc a b c) rfl v w t

/-- **Convolution on the Satake category, given by the convolution of stalks.** -/
def convolutionOfStalks : ConvolutionStructure k M where
  toMonoidalCategory := letI := convolutionMonoidal k M; Monoidal.transport e.symm
  product A B := stalksProduct e s A B
  natural φ ψ := stalksProduct_natural e s hs φ ψ
  mul_assoc A B C := stalksProduct_assoc e s hs A B C

include hs in
/-- **An equivalence with values as stalks respects convolution.** -/
theorem isConvolution_of_stalks : IsConvolution e :=
  letI := convolutionMonoidal k M
  ⟨convolutionOfStalks e s hs,
    ⟨(inferInstance : (Monoidal.equivalenceTransported e.symm).inverse.Monoidal)⟩⟩

/-- **The equivalence by the values at the rational points respects convolution.** -/
theorem isConvolution_dModuleEquivalence :
    IsConvolution (dModuleEquivalence k M) :=
  isConvolution_of_stalks (dModuleEquivalence k M) stalksDModuleIso
    fun φ => funext fun y => stalksDModuleIso_naturality φ y

end StatementNotions.SatakeTorus

end
