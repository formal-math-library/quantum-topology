import Canon.HigherCat.Gamma.Witnesses.IsoNerveHoCat
import Canon.HigherCat.Gamma.Witnesses.VectGamma
import Canon.Lemmas.CategoryTheory.BraidedTensorator
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.PrTensor.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Vector spaces: the dualizable objects are the finite-dimensional ones

The homotopy category of the symmetric monoidal Segal space `vectGamma K` of vector spaces is
sent fully faithfully to the category of `K`-modules by taking underlying spaces, and for every
structure read off `vectGamma K` this functor is braided monoidal: the comparison of tensor
products is the multiplication of the ambient algebra. So an object has a dual exactly when its
space is finite-dimensional.

## Main results

* `CobordismLow.nonempty_braided_vectSpace`
* `CobordismLow.nonempty_hasRightDual_vectGamma_iff`
-/

namespace CobordismLow

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat NUpleSimplicialSpace


section IsoNerve

variable (C : Type u) [Category.{v} C]

/-- The point of the object underlying an object of the homotopy category of a classification
diagram is that object. -/
theorem isoNerveHo_obj_as (p : hoCat (ofSimplicial.obj (isoNerve C))) :
    (isoNerveHo C).obj (isoNerveObj (C := C) p.as) = p :=
  congrArg (fun x => hoCat.mk (X := ofSimplicial.obj (isoNerve C)) x)
    (isoNervePoint_isoNerveObj (C := C) p.as)

/-- The functor from the homotopy category of a classification diagram back to the category:
an object goes to its underlying object. -/
noncomputable def isoNerveHoInv : hoCat (ofSimplicial.obj (isoNerve C)) ⥤ C where
  obj p := isoNerveObj (C := C) p.as
  map {p q} f := (isoNerveHo C).preimage
    (eqToHom (isoNerveHo_obj_as C p) ≫ f ≫ eqToHom (isoNerveHo_obj_as C q).symm)
  map_id p := (isoNerveHo C).map_injective (by simp)
  map_comp f g := (isoNerveHo C).map_injective (by simp)

/-- The functor back to the category is full. -/
instance full_isoNerveHoInv : (isoNerveHoInv C).Full := ⟨fun {p q} g =>
  ⟨eqToHom (isoNerveHo_obj_as C p).symm ≫ (isoNerveHo C).map g ≫
    eqToHom (isoNerveHo_obj_as C q),
    (isoNerveHo C).map_injective (by simp [isoNerveHoInv])⟩⟩

/-- The functor back to the category is faithful. -/
instance faithful_isoNerveHoInv : (isoNerveHoInv C).Faithful := ⟨fun {p q} f g h => by
  have h' := congrArg (isoNerveHo C).map h
  simp only [isoNerveHoInv, Functor.map_preimage] at h'
  exact (cancel_mono _).1 ((cancel_epi _).1 h')⟩

variable {C} {D : Type u} [Category.{v} D]

/-- Back in the categories, the functor of homotopy categories induced by a functor is that
functor. -/
theorem isoNerveHoInv_map_map (F : C ⥤ D) {p q : hoCat (ofSimplicial.obj (isoNerve C))}
    (f : p ⟶ q) :
    (isoNerveHoInv D).map ((hoCat.map (ofSimplicial.map (isoNerveMap F))).map f) =
      F.map ((isoNerveHoInv C).map f) := by
  apply (isoNerveHo D).map_injective
  refine ((isoNerveHo D).map_preimage _).trans ?_
  have h := Functor.congr_hom (isoNerveHo_comp_map F).symm ((isoNerveHoInv C).map f)
  refine Eq.trans ?_ h.symm
  simp only [isoNerveHoInv, Functor.comp_map, Functor.map_preimage, Functor.map_comp,
    eqToHom_map, Category.assoc]
  have key : ∀ {a b c d e g : hoCat (ofSimplicial.obj (isoNerve D))} (k : c ⟶ d) (p : a = c)
      (q : d = e) (p₁ : a = b) (p₂ : b = c) (q₁ : d = g) (q₂ : g = e),
      eqToHom p ≫ k ≫ eqToHom q =
        eqToHom p₁ ≫ eqToHom p₂ ≫ k ≫ eqToHom q₁ ≫ eqToHom q₂ := by
    intro a b c d e g k p q p₁ p₂ q₁ q₂
    subst p₁ p₂ q₁ q₂
    simp
  exact key _ _ _ _ _ _ _

end IsoNerve

variable (K : Type u) [Field K]

/-- The tuple of vector spaces underlying an object of the homotopy category of `vectGamma K`
at `⟨m⟩`, functorially. -/
noncomputable def vectTuple (m : SegalGamma) :
    hoCat ((vectGamma K).obj m) ⥤ TensorFamily K (m : ℕ) :=
  isoNerveHoInv (TensorFamily K (m : ℕ))

/-- The tuple functors are full. -/
instance full_vectTuple (m : SegalGamma) : (vectTuple K m).Full :=
  full_isoNerveHoInv (TensorFamily K (m : ℕ))

/-- The tuple functors are faithful. -/
instance faithful_vectTuple (m : SegalGamma) : (vectTuple K m).Faithful :=
  faithful_isoNerveHoInv (TensorFamily K (m : ℕ))

/-- The tensor product over a set of labels, as a functor to modules. -/
def tensorFamilySpace {m : ℕ} (S : Set (Fin (m + 1))) : TensorFamily K m ⥤ ModuleCat.{u} K where
  obj X := ModuleCat.of K (X.V S)
  map f := ModuleCat.ofHom (f.app S)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor from the homotopy category of `vectGamma K` to modules taking the underlying
space. -/
noncomputable def vectSpace : hoCat ((vectGamma K).obj (1 : ℕ)) ⥤ ModuleCat.{u} K :=
  vectTuple K (1 : ℕ) ⋙ tensorFamilySpace K {1}

/-- The underlying space of an object is its `vectGamma.space`. -/
theorem vectSpace_obj_mk (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    (vectSpace K).obj (hoCat.mk x) = ModuleCat.of K (vectGamma.space K x) :=
  rfl

/-- The functor taking the underlying space is faithful. -/
instance faithful_vectSpace : (vectSpace K).Faithful := ⟨fun {_ _} _ _ h =>
  (vectTuple K (1 : ℕ)).map_injective (TensorFamily.Hom.ext_of_atoms (fun _ => {1})
    TensorFamily.singleton_one_eq fun _ => congrArg ModuleCat.Hom.hom h)⟩

/-- The functor taking the underlying space is full. -/
instance full_vectSpace : (vectSpace K).Full := ⟨fun {p q} g => by
  obtain ⟨f, hf⟩ := TensorFamily.exists_hom_app_atoms (X := (vectTuple K (1 : ℕ)).obj p)
    (Y := (vectTuple K (1 : ℕ)).obj q) (fun _ => {1}) TensorFamily.singleton_one_eq
    fun _ => g.hom
  obtain ⟨f', rfl⟩ := (vectTuple K (1 : ℕ)).map_surjective f
  exact ⟨f', ModuleCat.hom_ext (hf 0)⟩⟩

variable {K}

/-- The underlying linear map of the image of a morphism under a morphism of `Γ` is the
component over the labels sent to `1`. -/
theorem vectSpace_map_map {m : ℕ} (a : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    {T T' : hoCat ((vectGamma K).obj m)} (g : T ⟶ T') :
    (vectSpace K).map ((hoCat.map ((vectGamma K).map a)).map g) =
      ModuleCat.ofHom (((vectTuple K m).map g).app (a.hom.toFun ⁻¹' {1})) := by
  have h := isoNerveHoInv_map_map (TensorFamily.push (K := K) a.hom.toFun a.hom.map_point) g
  exact congrArg (fun k => (tensorFamilySpace K ({1} : Set (Fin 2))).map k) h

section Split

variable {m : ℕ} {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- The base point is not sent to `1`. -/
theorem zero_notMem_preimage_one (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    (0 : Fin (m + 1)) ∉ a.hom.toFun ⁻¹' {(1 : Fin 2)} := fun h => by
  have h' : a.hom.toFun (0 : Fin (m + 1)) = 1 := h
  rw [show a.hom.toFun (0 : Fin (m + 1)) = 0 from a.hom.map_point] at h'
  exact absurd h' (show (0 : Fin 2) ≠ 1 by decide)

/-- The two parts of a decomposition have disjoint labels. -/
theorem disjoint_preimage_one (s : GammaSplit a b c) :
    Disjoint (a.hom.toFun ⁻¹' {(1 : Fin 2)}) (b.hom.toFun ⁻¹' {(1 : Fin 2)}) := by
  rw [Set.disjoint_left]
  intro j (hj : a.hom.toFun j = 1) (hj' : b.hom.toFun j = 1)
  rcases s.values j with ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd (hj.symm.trans h) (show (1 : Fin 2) ≠ 0 by decide)
  · exact absurd (hj'.symm.trans h) (show (1 : Fin 2) ≠ 0 by decide)

/-- The labels of the whole are those of the two parts. -/
theorem union_preimage_one (s : GammaSplit a b c) :
    a.hom.toFun ⁻¹' {(1 : Fin 2)} ∪ b.hom.toFun ⁻¹' {(1 : Fin 2)} =
      c.hom.toFun ⁻¹' {(1 : Fin 2)} := by
  have key : ∀ x y z : Fin 2, x = 0 ∧ z = y ∨ y = 0 ∧ z = x → (x = 1 ∨ y = 1 ↔ z = 1) := by decide
  exact Set.ext fun j => key _ _ _ (s.values j)

/-- The multiplication of the ambient algebra identifies the tensor product of the two parts of
a decomposition with the whole. -/
noncomputable def vectMul (s : GammaSplit a b c) (T : hoCat ((vectGamma K).obj m)) :
    (vectSpace K).obj ((hoCat.map ((vectGamma K).map a)).obj T) ⊗
        (vectSpace K).obj ((hoCat.map ((vectGamma K).map b)).obj T) ≅
      (vectSpace K).obj ((hoCat.map ((vectGamma K).map c)).obj T) :=
  ((((vectTuple K m).obj T).mulEquiv _ _ (zero_notMem_preimage_one a) (zero_notMem_preimage_one b)
    (disjoint_preimage_one s)).trans
      (LinearEquiv.ofEq _ _ (congrArg ((vectTuple K m).obj T).V
        (union_preimage_one s)))).toModuleIso

/-- The multiplication sends a pure tensor to the product. -/
theorem coe_vectMul_tmul (s : GammaSplit a b c) (T : hoCat ((vectGamma K).obj m))
    (x : ((vectTuple K m).obj T).V (a.hom.toFun ⁻¹' {1}))
    (y : ((vectTuple K m).obj T).V (b.hom.toFun ⁻¹' {1})) :
    Subtype.val (p := fun z => z ∈ ((vectTuple K m).obj T).V (c.hom.toFun ⁻¹' {1}))
        ((vectMul s T).hom.hom (TensorProduct.tmul K x y)) = (x : ((vectTuple K m).obj T).R) * y :=
  rfl

/-- Composable maps of `Γ` act one after the other. -/
theorem map_comp_obj {k l : ℕ} (f : @Quiver.Hom SegalGamma _ k l)
    (g : @Quiver.Hom SegalGamma _ l (1 : ℕ)) (T : hoCat ((vectGamma K).obj k)) :
    (hoCat.map ((vectGamma K).map (f ≫ g))).obj T =
      (hoCat.map ((vectGamma K).map g)).obj ((hoCat.map ((vectGamma K).map f)).obj T) :=
  rfl

/-- The identification of the two ways to act by a composite keeps every vector. -/
theorem map_eqToHom_map_comp_obj {k l : ℕ} (f : @Quiver.Hom SegalGamma _ k l)
    (g : @Quiver.Hom SegalGamma _ l (1 : ℕ)) (T : hoCat ((vectGamma K).obj k)) :
    (vectSpace K).map (eqToHom (map_comp_obj f g T)) = 𝟙 _ ∧
      (vectSpace K).map (eqToHom (map_comp_obj f g T).symm) = 𝟙 _ :=
  ⟨(vectSpace K).map_id _, (vectSpace K).map_id _⟩

/-- The multiplication at the image of an object under a map `f` to `⟨2⟩` is the multiplication
of the decomposition given by `f`. -/
theorem vectMul_pullback {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
    (T : hoCat ((vectGamma K).obj k)) :
    ((vectSpace K).map (eqToHom (map_comp_obj f (SegalGamma.segalMorphism 2 0) T)) ⊗ₘ
        (vectSpace K).map (eqToHom (map_comp_obj f (SegalGamma.segalMorphism 2 1) T))) ≫
      (vectMul (a := SegalGamma.segalMorphism 2 0) (b := SegalGamma.segalMorphism 2 1)
        (c := gammaFold) ⟨𝟙 _, Category.id_comp _, Category.id_comp _, Category.id_comp _⟩
        ((hoCat.map ((vectGamma K).map f)).obj T)).hom ≫
      (vectSpace K).map (eqToHom (map_comp_obj f gammaFold T).symm) =
      (vectMul ⟨f, rfl, rfl, rfl⟩ T).hom := by
  rw [(map_eqToHom_map_comp_obj f (SegalGamma.segalMorphism 2 0) T).1,
    (map_eqToHom_map_comp_obj f (SegalGamma.segalMorphism 2 1) T).1,
    (map_eqToHom_map_comp_obj f gammaFold T).2]
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => Subtype.ext ?_
  rfl

/-- The unit line of the ambient algebra, for a set of labels that is empty. -/
noncomputable def vectUnit (X : TensorFamily K m) {S : Set (Fin (m + 1))} (h : ∅ = S) :
    𝟙_ (ModuleCat.{u} K) ≅ (tensorFamilySpace K S).obj X :=
  (X.unitEquiv.trans (LinearEquiv.ofEq _ _ (congrArg X.V h))).toModuleIso

/-- Morphisms of tuples keep the unit lines. -/
theorem vectUnit_naturality {X Y : TensorFamily K m} (f : X ⟶ Y) {S : Set (Fin (m + 1))}
    (h : ∅ = S) :
    (vectUnit X h).hom ≫ (tensorFamilySpace K S).map f = (vectUnit Y h).hom := by
  subst h
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  refine Subtype.ext ?_
  change (f.app ∅ (X.unitEquiv 1) : Y.R) = (Y.unitEquiv 1 : Y.R)
  rw [show X.unitEquiv 1 = ⟨1, X.one_mem⟩ from Subtype.ext X.coe_unitEquiv_one,
    Y.coe_unitEquiv_one]
  exact f.app_one

end Split

/-- No label of `⟨0⟩` is sent to `1`. -/
theorem empty_eq_preimage_unitHom :
    (∅ : Set (Fin 1)) = (SegalGamma.unitHom (1 : ℕ)).hom.toFun ⁻¹' {(1 : Fin 2)} := by
  refine Set.ext fun (j : Fin 1) => iff_of_false (Set.notMem_empty j) ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact zero_notMem_preimage_one (SegalGamma.unitHom (1 : ℕ))

/-- The unit line as the space of the image of an object over `⟨0⟩`. -/
noncomputable def vectUnitAt (T : hoCat ((vectGamma K).obj (0 : ℕ))) :
    𝟙_ (ModuleCat.{u} K) ≅
      (vectSpace K).obj ((hoCat.map ((vectGamma K).map (SegalGamma.unitHom (1 : ℕ)))).obj T) :=
  vectUnit ((vectTuple K (0 : ℕ)).obj T) empty_eq_preimage_unitHom

/-- The unit lines are kept by the morphisms over `⟨0⟩`. -/
theorem vectUnitAt_naturality {T T' : hoCat ((vectGamma K).obj (0 : ℕ))} (g : T ⟶ T') :
    (vectUnitAt T).hom ≫
        (vectSpace K).map ((hoCat.map ((vectGamma K).map (SegalGamma.unitHom (1 : ℕ)))).map g) =
      (vectUnitAt T').hom := by
  rw [vectSpace_map_map]
  exact vectUnit_naturality ((vectTuple K (0 : ℕ)).map g) empty_eq_preimage_unitHom

/-- The identity of `⟨1⟩` keeps every vector. -/
theorem map_hoGammaIdIso (X : hoCat ((vectGamma K).obj (1 : ℕ))) :
    (vectSpace K).map (hoGammaIdIso (vectGamma K) X).hom = 𝟙 _ ∧
      (vectSpace K).map (hoGammaIdIso (vectGamma K) X).inv = 𝟙 _ :=
  ⟨(vectSpace K).map_id _, (vectSpace K).map_id _⟩

/-- For every structure read off the vector spaces, taking underlying spaces is a braided
monoidal functor to modules. -/
theorem nonempty_braided_vectSpace
    [MonoidalCategory (hoCat ((vectGamma K).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((vectGamma K).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (vectGamma K))) : Nonempty (vectSpace K).Braided := by
  obtain ⟨⟨hA, τ, ε, hα, hβ, hu⟩⟩ := h
  have := Bridge.isEquivalence_segalPair hA
  let A := vectGamma K
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  let Φ := vectSpace K
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} K)).obj P
  let s₀ : GammaSplit (SegalGamma.segalMorphism 2 0) (SegalGamma.segalMorphism 2 1) gammaFold :=
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _, Category.id_comp _⟩
  -- at lifts of pairs: the multiplication
  let η₂ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)) ⋙ Φ).prod'
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)) ⋙ Φ) ⋙ tensor _ ≅
      hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) ⋙ Φ :=
    NatIso.ofComponents (fun T => vectMul s₀ T) (by
      intro T T' g
      change ((Φ.map ((hoCat.map (A.map _)).map g)) ⊗ₘ Φ.map ((hoCat.map (A.map _)).map g)) ≫ _ =
        _ ≫ Φ.map ((hoCat.map (A.map _)).map g)
      simp only [A, Φ, vectSpace_map_map]
      refine ModuleCat.MonoidalCategory.tensor_ext fun x y => Subtype.ext ?_
      let φ := (vectTuple K (2 : ℕ)).map g
      change ((φ.app _ x : ((vectTuple K (2 : ℕ)).obj T').R)) * φ.app _ y = _
      refine (φ.app_mul _ _ (zero_notMem_preimage_one _) (zero_notMem_preimage_one _)
        (disjoint_preimage_one s₀) x y).symm.trans ?_
      have key : ∀ {S U : Set (Fin 3)} (e : S = U)
          (z : ((vectTuple K (2 : ℕ)).obj T).V S),
          (φ.app S z : ((vectTuple K (2 : ℕ)).obj T').R) =
            φ.app U (LinearEquiv.ofEq _ _ (congrArg ((vectTuple K (2 : ℕ)).obj T).V e) z) := by
        intro S U e z
        subst e
        rfl
      exact key (union_preimage_one s₀) _)
  let θ : P ⋙ (Φ.prod Φ ⋙ tensor _) ≅ P ⋙ (tensor _ ⋙ Φ) :=
    η₂ ≪≫ Functor.isoWhiskerRight τ.symm Φ
  let ν : Φ.prod Φ ⋙ tensor _ ≅ tensor _ ⋙ Φ := W.preimageIso θ
  have hν : ∀ S : hoCat (A.obj (2 : ℕ)),
      ν.hom.app (P.obj S) ≫ Φ.map (τ.hom.app S) = η₂.hom.app S := fun S => by
    rw [show ν.hom.app (P.obj S) = θ.hom.app S from
      congrArg (fun t => NatTrans.app t S) (W.map_preimage θ.hom)]
    simp [θ, ← Φ.map_comp]; exact Category.comp_id _
  let μ : ∀ X Y, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y) := fun X Y => ν.app (X, Y)
  have hμ : ∀ {X X' Y Y' : hoCat (A.obj (1 : ℕ))} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g) := fun f g =>
    ν.hom.naturality (Prod.mkHom f g)
  have hν' : ∀ S : hoCat (A.obj (2 : ℕ)),
      (μ ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj S)
          ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj S)).hom ≫
        Φ.map (τ.hom.app S) = (vectMul s₀ S).hom := hν
  -- along every decomposition the comparison goes to the multiplication
  have key : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ k (1 : ℕ)}
      (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
      (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj k)),
      (μ _ _).hom ≫ Φ.map (tensorIsoAt A τ f ha hb hc T).hom =
        (vectMul ⟨f, ha, hb, hc⟩ T).hom := by
    intro k f a b c ha hb hc T
    subst ha hb hc
    have e : (tensorIsoAt A τ f rfl rfl rfl T).hom =
        (eqToHom (map_comp_obj f (SegalGamma.segalMorphism 2 0) T) ⊗ₘ
            eqToHom (map_comp_obj f (SegalGamma.segalMorphism 2 1) T)) ≫
          τ.hom.app ((hoCat.map (A.map f)).obj T) ≫
            eqToHom (map_comp_obj f gammaFold T).symm := rfl
    rw [e, Φ.map_comp, ← Category.assoc, ← hμ, Category.assoc, Φ.map_comp,
      ← Category.assoc (μ _ _).hom]
    refine Eq.trans ?_ (vectMul_pullback f T)
    exact congrArg
      (fun q => (Φ.map (eqToHom (map_comp_obj f (SegalGamma.segalMorphism 2 0) T)) ⊗ₘ
        Φ.map (eqToHom (map_comp_obj f (SegalGamma.segalMorphism 2 1) T))) ≫
          q ≫ Φ.map (eqToHom (map_comp_obj f gammaFold T).symm))
      (hν' ((hoCat.map (A.map f)).obj T))
  -- units
  let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
  let p₀ := (hoCat.map (A.map f₀)).obj (𝟙_ (hoCat (A.obj (1 : ℕ))))
  let η : 𝟙_ (ModuleCat.{u} K) ≅ Φ.obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) :=
    vectUnitAt p₀ ≪≫ Φ.mapIso (ε.app p₀).symm
  have hη : ∀ q : hoCat (A.obj (0 : ℕ)),
      η.hom ≫ Φ.map (ε.hom.app q) = (vectUnitAt q).hom := by
    intro q
    obtain ⟨u⟩ := hA.nonempty_hoCat_zero_hom p₀ q
    have e₁ := ε.hom.naturality u
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at e₁
    rw [← vectUnitAt_naturality u]
    change ((vectUnitAt p₀).hom ≫ Φ.map (ε.inv.app p₀)) ≫ Φ.map (ε.hom.app q) = _
    rw [Category.assoc, ← Φ.map_comp, e₁, Iso.inv_hom_id_app_assoc]
  obtain ⟨b⟩ := Functor.nonempty_braided_of_tensorator Φ μ η hμ
    (fun X Y Z => by
      obtain ⟨T, ⟨e⟩⟩ := (hA.isEquivalence_hoSegalFunctor 3).essSurj.mem_essImage ![X, Y, Z]
      refine Functor.tensorator_assoc_of_iso Φ μ hμ (Pi.isoApp e 0).symm (Pi.isoApp e 1).symm
        (Pi.isoApp e 2).symm ?_
      refine Functor.tensorator_assoc_of_comparison Φ μ hμ _ _ _ _ _ _ _ _ (key _ _ _ _ T)
        (key _ _ _ _ T) (key _ _ _ _ T) (key _ _ _ _ T) (hα T) ?_
      refine ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z => Subtype.ext ?_
      exact (mul_assoc (_ : ((vectTuple K (3 : ℕ)).obj T).R) _ _).symm)
    (fun X => by
      refine Functor.tensorator_leftUnitor_of_comparison Φ μ η hμ _ _ _ _
        ((vectUnitAt ((hoCat.map (A.map f₀)).obj X)).hom ≫
          Φ.map (eqToHom (map_comp_obj f₀ (SegalGamma.unitHom (1 : ℕ)) X).symm)) _
        ?_ (key _ _ _ _ X) (hu X) ?_
      · rw [Φ.map_comp, ← Category.assoc, hη]
        rfl
      · simp only [A, Φ, (map_eqToHom_map_comp_obj f₀ (SegalGamma.unitHom (1 : ℕ)) X).2,
          (map_hoGammaIdIso X).1, (map_hoGammaIdIso X).2]
        refine ModuleCat.MonoidalCategory.tensor_ext fun r x => Subtype.ext ?_
        let R := ((vectTuple K (1 : ℕ)).obj X).R
        let v : R := Subtype.val (p := fun z => z ∈ ((vectTuple K (1 : ℕ)).obj X).V {1}) x
        let T₀ := (vectTuple K (0 : ℕ)).obj ((hoCat.map (A.map f₀)).obj X)
        let w : R := Subtype.val (p := fun z => z ∈ T₀.V ∅) (T₀.unitEquiv r)
        have e : w = r • (1 : R) := by
          change Subtype.val (p := fun z => z ∈ T₀.V ∅) (T₀.unitEquiv r) = r • (1 : T₀.R)
          rw [show r = r • (1 : K) by simp, map_smul, Submodule.coe_smul,
            TensorFamily.coe_unitEquiv_one]
          simp only [smul_eq_mul, mul_one]
        change r • v = w * v
        rw [e, smul_one_mul])
    (fun X Y => by
      let T := P.objPreimage (X, Y)
      let e : P.obj T ≅ (X, Y) := P.objObjPreimageIso (X, Y)
      refine Functor.tensorator_braiding_of_iso Φ μ hμ
        ((CategoryTheory.Prod.fst _ _).mapIso e).symm
        ((CategoryTheory.Prod.snd _ _).mapIso e).symm ?_
      refine Functor.tensorator_braiding_of_comparison Φ μ (τ.hom.app T) _ (η₂.hom.app T) _ (hν T)
        (key _ _ _ _ T) (hβ T) ?_
      refine ModuleCat.MonoidalCategory.tensor_ext fun x y => Subtype.ext ?_
      exact mul_comm (_ : ((vectTuple K (2 : ℕ)).obj T).R) _)
  exact ⟨b⟩

/-- For every structure read off the vector spaces over a field, an object has a right dual in
the homotopy category exactly when its space is finite-dimensional. -/
theorem nonempty_hasRightDual_vectGamma_iff
    [MonoidalCategory (hoCat ((vectGamma K).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((vectGamma K).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (vectGamma K))) (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    Nonempty (HasRightDual (hoCat.mk x)) ↔ Module.Finite K (vectGamma.space K x) := by
  obtain ⟨b⟩ := nonempty_braided_vectSpace h
  let _ := b.toMonoidal
  constructor
  · rintro ⟨d⟩
    have := d.exact
    have : HasRightDual ((vectSpace K).obj (hoCat.mk x)) :=
      { rightDual := (vectSpace K).obj d.rightDual
        exact := Functor.Monoidal.mapExactPairing _ (hoCat.mk x) d.rightDual }
    exact PrTensorLemmas.finite_of_hasRightDual K ((vectSpace K).obj (hoCat.mk x))
  · intro hx
    have : Module.Finite K ((vectSpace K).obj (hoCat.mk x)) := hx
    obtain ⟨d⟩ := PrTensorLemmas.nonempty_hasLeftDual_of_finite K
      ((vectSpace K).obj (hoCat.mk x))
    have := d.exact
    let y : hoCat ((vectGamma K).obj (1 : ℕ)) := hoCat.mk (vectGamma.object K d.leftDual)
    let i : (vectSpace K).obj y ≅ d.leftDual :=
      (vectGamma.spaceObjectEquiv K d.leftDual).toModuleIso
    have : ExactPairing ((vectSpace K).obj y) ((vectSpace K).obj (hoCat.mk x)) :=
      exactPairingCongrLeft i
    let q : HasLeftDual (hoCat.mk x) :=
      { leftDual := y, exact := ExactPairing.ofFullyFaithful (vectSpace K) y (hoCat.mk x) }
    exact ⟨BraidedCategory.hasRightDualOfHasLeftDual⟩

end CobordismLow
