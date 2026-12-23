import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartClasses

/-!
# Degrees of families of classes

A family of classes with values in a module on a smooth `X` has degree `e` when its class of
`Ext` degree `n` lives on the part of dimension `n - e`, as the classes of degree `e` of the
pushforward to the point do.  The projections onto these pieces commute with maps, lower `e` by
`δ` along classes living on the parts of relative dimension `δ + q`, and add on external products.
So these pieces are independent, are kept by pairings and added by products, and products with a
fixed homogeneous class reflect them when they are injective.

## Main definitions

* `LanglandsSatake.degreeProjection`, `LanglandsSatake.degreeClasses`.

## Main results

* `LanglandsSatake.iSupIndep_degreeClasses`
* `LanglandsSatake.degreeProjection_pullback_comp`
* `LanglandsSatake.degreeProjection_external`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Projections

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {V W : Opens T}
  (hV : IsClosed (V : Set T)) (hW : IsClosed (W : Set T)) {A B : SheafOfModules.{u} R} {n : ℕ}

/-- Following a class by two projections is following it by that of the intersection. -/
theorem comp_clopenProjection_comp (x : Ext A B n) :
    (x.comp (Ext.mk₀ ((clopenProjection R hV).app B)) (add_zero n)).comp
        (Ext.mk₀ ((clopenProjection R hW).app B)) (add_zero n) =
      x.comp (Ext.mk₀ ((clopenProjection R (W := V ⊓ W) (hV.inter hW)).app B)) (add_zero n) := by
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← NatTrans.comp_app,
    clopenProjection_comp]

variable {V' W' : Opens T}

/-- Two projections after a class only depend on the intersection. -/
theorem comp_clopenProjection_comp_congr {hV' : IsClosed (V' : Set T)}
    {hW' : IsClosed (W' : Set T)} (h : V ⊓ W = V' ⊓ W') (x : Ext A B n) :
    (x.comp (Ext.mk₀ ((clopenProjection R hV).app B)) (add_zero n)).comp
        (Ext.mk₀ ((clopenProjection R hW).app B)) (add_zero n) =
      (x.comp (Ext.mk₀ ((clopenProjection R hV').app B)) (add_zero n)).comp
        (Ext.mk₀ ((clopenProjection R hW').app B)) (add_zero n) := by
  rw [comp_clopenProjection_comp, comp_clopenProjection_comp,
    clopenProjection_congr h _ (hV'.inter hW')]

/-- The projections of parts that agree on the part of a class agree on the class. -/
private theorem mk₀_clopenProjection_comp_of_inf_eq (hW' : IsClosed (W' : Set T)) {x : Ext A B n}
    (hx : x.comp (Ext.mk₀ ((clopenProjection R hV).app B)) (add_zero n) = x)
    (h : V ⊓ W = V ⊓ W') :
    (Ext.mk₀ ((clopenProjection R hW).app A)).comp x (zero_add n) =
      x.comp (Ext.mk₀ ((clopenProjection R hW').app B)) (add_zero n) := by
  rw [mk₀_clopenProjection_comp, ← hx]
  exact comp_clopenProjection_comp_congr _ _ h _

end Projections

section Composite

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w₂} D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An endomorphism after a class is one after its composite, when the next class commutes. -/
theorem mapExactFunctor_comp_mk₀_comp {A M : C} {N : D} {i j n : ℕ} (x : Ext A M i) (e : M ⟶ M)
    (z : Ext (F.obj M) N j) (f : N ⟶ N) (h : i + j = n)
    (hef : (Ext.mk₀ (F.map e)).comp z (zero_add j) = z.comp (Ext.mk₀ f) (add_zero j)) :
    ((x.comp (Ext.mk₀ e) (add_zero i)).mapExactFunctor F).comp z h =
      ((x.mapExactFunctor F).comp z h).comp (Ext.mk₀ f) (add_zero n) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero, hef,
    Ext.comp_assoc_of_third_deg_zero]

/-- An exact functor keeps the classes that an endomorphism fixes. -/
private theorem mapExactFunctor_comp_mk₀_eq {A M : C} {n : ℕ} {y : Ext A M n} {p : M ⟶ M}
    (hy : y.comp (Ext.mk₀ p) (add_zero n) = y) {q : F.obj M ⟶ F.obj M} (hq : F.map p = q) :
    (y.mapExactFunctor F).comp (Ext.mk₀ q) (add_zero n) = y.mapExactFunctor F := by
  rw [← hq, ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp, hy]

end Composite

section Components

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w₁} C]
  [Linear k C] {A A' M N : C}

variable (k) in
/-- A family of classes, followed in each degree by an endomorphism. -/
private def componentMap (p : ℕ → (M ⟶ M)) : (∀ n, Ext A M n) →ₗ[k] ∀ n, Ext A M n :=
  LinearMap.pi fun n => (Ext.mk₀ (p n)).postcompOfLinear k A (add_zero n) ∘ₗ LinearMap.proj n

private theorem componentMap_apply (p : ℕ → (M ⟶ M)) (x : ∀ n, Ext A M n) (n : ℕ) :
    componentMap k p x n = (x n).comp (Ext.mk₀ (p n)) (add_zero n) :=
  rfl

variable {L L' : (∀ n, Ext A M n) →ₗ[k] ∀ n, Ext A M n} {p p' : ℕ → (M ⟶ M)}

private theorem component_apply (hL : L = componentMap k p) (x : ∀ n, Ext A M n) (n : ℕ) :
    L x n = (x n).comp (Ext.mk₀ (p n)) (add_zero n) := by
  subst hL
  rfl

variable (k) in
/-- The families of classes that are fixed by an endomorphism in each degree. -/
private def componentClasses (p : ℕ → (M ⟶ M)) : Submodule k (∀ n, Ext A M n) :=
  LinearMap.eqLocus (componentMap k p) LinearMap.id

private theorem mem_iff_component_eq (hL : L = componentMap k p) {S : Submodule k (∀ n, Ext A M n)}
    (hS : S = componentClasses k p) {x : ∀ n, Ext A M n} : x ∈ S ↔ L x = x := by
  subst hL hS
  rfl

private theorem component_component (hL : L = componentMap k p) (hp : ∀ n, p n ≫ p n = p n)
    (x : ∀ n, Ext A M n) : L (L x) = L x := by
  subst hL
  funext n
  rw [componentMap_apply, componentMap_apply, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    hp]

private theorem component_eq_zero (hL : L = componentMap k p) (hL' : L' = componentMap k p')
    (hp : ∀ n, p' n ≫ p n = 0) {x : ∀ n, Ext A M n} (hx : L' x = x) : L x = 0 := by
  subst hL hL'
  rw [← hx]
  funext n
  rw [componentMap_apply, componentMap_apply, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    hp, Ext.mk₀_zero, Ext.comp_zero]
  rfl

private theorem component_gradedPost (hL : L = componentMap k p) {q : ℕ → (N ⟶ N)}
    {K : (∀ n, Ext A N n) →ₗ[k] ∀ n, Ext A N n} (hK : K = componentMap k q) {g : M ⟶ N}
    (hg : ∀ n, g ≫ q n = p n ≫ g) (x : ∀ n, Ext A M n) :
    K (gradedPost x g) = gradedPost (L x) g := by
  subst hL hK
  funext n
  simp only [componentMap_apply, gradedPost, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    hg]

private theorem component_gradedPre (hL : L = componentMap k p)
    {K : (∀ n, Ext A' M n) →ₗ[k] ∀ n, Ext A' M n} (hK : K = componentMap k p) (g : A' ⟶ A)
    (x : ∀ n, Ext A M n) : K (gradedPre g x) = gradedPre g (L x) := by
  subst hL hK
  funext n
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w₂} D] [Linear k D] {F : C ⥤ D}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem component_gradedComp (hL : L = componentMap k p) {O : D} {q : ℕ → (O ⟶ O)}
    {K : (∀ n, Ext (F.obj A) O n) →ₗ[k] ∀ n, Ext (F.obj A) O n} (hK : K = componentMap k q)
    {z : ∀ n, Ext (F.obj M) O n}
    (h : ∀ i j, (Ext.mk₀ (F.map (p i))).comp (z j) (zero_add j) =
      (z j).comp (Ext.mk₀ (q (i + j))) (add_zero j)) (x : ∀ n, Ext A M n) :
    K (gradedComp (LanglandsSatake.gradedMap F x) z) = gradedComp (LanglandsSatake.gradedMap F
        (L x)) z := by
  subst hL hK
  funext n
  rw [componentMap_apply, gradedComp_eq, gradedComp_eq, finset_sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
  simp only [compIn, dif_pos]
  exact (mapExactFunctor_comp_mk₀_comp F (x i.1) (p i.1) (z i.2) _ rfl (h _ _)).symm

end Components

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The part of dimension `n - e`. -/
def degreeLocus (e : ℤ) (n : ℕ) : X.left.Opens :=
  ⨆ (d : ℕ) (_ : (d : ℤ) + e = n), dimensionLocus X d

variable {X} [Smooth X.hom]

/-- At a point of dimension `m` the part of dimension `n - e` is read off. -/
theorem mem_degreeLocus_iff {e : ℤ} {n m : ℕ} {x : X.left} (hm : x ∈ dimensionLocus X m) :
    x ∈ degreeLocus X e n ↔ (m : ℤ) + e = n := by
  refine ⟨fun hx => ?_, fun h => Opens.mem_iSup.2 ⟨m, Opens.mem_iSup.2 ⟨h, hm⟩⟩⟩
  obtain ⟨d, hd⟩ := Opens.mem_iSup.1 hx
  obtain ⟨h, hd⟩ := Opens.mem_iSup.1 hd
  obtain rfl := dimensionLocus_unique hm hd
  exact h

theorem isClosed_degreeLocus (e : ℤ) (n : ℕ) : IsClosed (degreeLocus X e n : Set X.left) := by
  refine isClosed_iff_nhds.2 fun x hx => ?_
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
  obtain ⟨y, hym, hy⟩ := hx _ ((dimensionLocus X m).isOpen.mem_nhds hm)
  exact (mem_degreeLocus_iff hm).2 ((mem_degreeLocus_iff hym).1 hy)

theorem degreeLocus_inf_of_ne {e e' : ℤ} (h : e ≠ e') (n : ℕ) :
    degreeLocus X e n ⊓ degreeLocus X e' n = ⊥ :=
  eq_bot_iff.2 fun x ⟨hx, hx'⟩ => by
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
    have := (mem_degreeLocus_iff hm).1 hx
    have := (mem_degreeLocus_iff hm).1 hx'
    omega

section Pieces

variable (e : ℤ) (A M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The endomorphisms onto the parts of dimension `n - e`. -/
private def partEndomorphism (n : ℕ) : M ⟶ M :=
  (clopenProjection (differentialOperatorSheaf X) (isClosed_degreeLocus e n)).app M

/-- The component of degree `e` of a family of classes. -/
def degreeProjection : (∀ n, Ext A M n) →ₗ[k] ∀ n, Ext A M n :=
  componentMap k (partEndomorphism e M)

/-- The families of degree `e`. -/
def degreeClasses : Submodule k (∀ n, Ext A M n) :=
  componentClasses k (partEndomorphism e M)

private theorem degreeProjection_eq :
    degreeProjection e A M = componentMap k (partEndomorphism e M) :=
  rfl

private theorem degreeClasses_eq :
    degreeClasses e A M = componentClasses k (partEndomorphism e M) :=
  rfl

variable {e A M}

theorem degreeProjection_apply (x : ∀ n, Ext A M n) (n : ℕ) :
    degreeProjection e A M x n = (x n).comp (Ext.mk₀ ((clopenProjection
      (differentialOperatorSheaf X) (isClosed_degreeLocus e n)).app M)) (add_zero n) :=
  rfl

theorem mem_degreeClasses_iff {x : ∀ n, Ext A M n} :
    x ∈ degreeClasses e A M ↔ degreeProjection e A M x = x :=
  mem_iff_component_eq (degreeProjection_eq e A M) (degreeClasses_eq e A M)

private theorem partEndomorphism_comp (n : ℕ) :
    partEndomorphism e M n ≫ partEndomorphism e M n = partEndomorphism e M n :=
  (congrArg (fun P : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ⟶ 𝟭 _ => P.app M)
    (clopenProjection_comp (isClosed_degreeLocus e n) (isClosed_degreeLocus e n))).trans
      (congrArg (fun P : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ⟶ 𝟭 _ => P.app M)
        (clopenProjection_congr (inf_idem _) _ _))

/-- The components are of their degree. -/
theorem degreeProjection_mem (x : ∀ n, Ext A M n) :
    degreeProjection e A M x ∈ degreeClasses e A M :=
  mem_degreeClasses_iff.2 (component_component (degreeProjection_eq e A M) partEndomorphism_comp x)

private theorem partEndomorphism_comp_of_ne {e' : ℤ} (h : e' ≠ e) (n : ℕ) :
    partEndomorphism e' M n ≫ partEndomorphism e M n = 0 :=
  (congrArg (fun P : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ⟶ 𝟭 _ => P.app M)
    (clopenProjection_comp (isClosed_degreeLocus e' n) (isClosed_degreeLocus e n))).trans
      (congrArg (fun P : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ⟶ 𝟭 _ => P.app M)
        ((clopenProjection_congr (degreeLocus_inf_of_ne h n) _
          (by rw [Opens.coe_bot]; exact isClosed_empty)).trans (clopenProjection_bot _)))

/-- A family of another degree has no component. -/
theorem degreeProjection_eq_zero {e' : ℤ} (h : e' ≠ e) {x : ∀ n, Ext A M n}
    (hx : x ∈ degreeClasses e' A M) : degreeProjection e A M x = 0 :=
  component_eq_zero (degreeProjection_eq e A M) (degreeProjection_eq e' A M)
    (partEndomorphism_comp_of_ne h) (mem_degreeClasses_iff.1 hx)

/-- **The degrees are independent.** -/
theorem iSupIndep_degreeClasses : iSupIndep fun e => degreeClasses e A M := fun e => by
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  have : ⨆ (e') (_ : e' ≠ e), degreeClasses e' A M ≤ LinearMap.ker (degreeProjection e A M) :=
    iSup₂_le fun e' h y hy => degreeProjection_eq_zero h hy
  exact (mem_degreeClasses_iff.1 hx).symm.trans (this hx')

/-- The components commute with maps of the target. -/
theorem degreeProjection_gradedPost (x : ∀ n, Ext A M n)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ N) :
    degreeProjection e A N (gradedPost x g) = gradedPost (degreeProjection e A M x) g :=
  component_gradedPost (degreeProjection_eq e A M) (degreeProjection_eq e A N)
    (fun n => (clopenProjection _ (isClosed_degreeLocus e n)).naturality g) x

/-- The components commute with maps of the source. -/
theorem degreeProjection_gradedPre {A' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : A' ⟶ A) (x : ∀ n, Ext A M n) :
    degreeProjection e A' M (gradedPre g x) = gradedPre g (degreeProjection e A M x) :=
  component_gradedPre (degreeProjection_eq e A M) (degreeProjection_eq e A' M) g x

end Pieces

section Pullback

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (g : X ⟶ Y)
  [PreservesFiniteLimits (transferBimodule g).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule g).sheafTensorOnSheaves]
  {A M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {δ : ℕ}
  {z : ∀ n, Ext ((transferBimodule g).sheafTensorOnSheaves.obj M) N n}

omit [PreservesFiniteLimits (transferBimodule g).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule g).sheafTensorOnSheaves] in
private theorem codimensionLocus_inf_degreeLocus (e : ℤ) (i j : ℕ) :
    codimensionLocus g δ j ⊓ g.left ⁻¹ᵁ degreeLocus Y e i =
      codimensionLocus g δ j ⊓ degreeLocus X (e - δ) (i + j) := by
  ext x
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
  obtain ⟨m', hm'⟩ := exists_mem_dimensionLocus (X := Y) (g.left x)
  simp only [codimensionLocus_eq_relativeDimensionPart, Opens.coe_inf, Set.mem_inter_iff,
    SetLike.mem_coe, mem_relativeDimensionPart_iff g hm hm', mem_degreeLocus_iff hm]
  rw [show x ∈ g.left ⁻¹ᵁ degreeLocus Y e i ↔ (m' : ℤ) + e = i from mem_degreeLocus_iff hm']
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> omega

/-- **Inverse image followed by classes of the codimensions `δ + q` lowers degrees by `δ`.** -/
theorem degreeProjection_pullback_comp (hz : z ∈ codimensionClasses g δ M N)
    (x : ∀ n, Ext A M n) (e : ℤ) :
    degreeProjection (e - δ) _ N
        (gradedComp (LanglandsSatake.gradedMap (transferBimodule g).sheafTensorOnSheaves x) z) =
      gradedComp (LanglandsSatake.gradedMap (transferBimodule g).sheafTensorOnSheaves
        (degreeProjection e A M x)) z := by
  refine component_gradedComp (degreeProjection_eq e A M) (degreeProjection_eq _ _ N)
    (fun i j => ?_) x
  have hW : IsClosed ((g.left ⁻¹ᵁ degreeLocus Y e i : X.left.Opens) : Set X.left) :=
    (isClosed_degreeLocus e i).preimage g.left.continuous
  have hq := (mem_codimensionClasses_iff_post (f := g) (δ := δ) (M := M) (N := N) (x := z)).1 hz j
  refine Eq.trans (congrArg (fun f => (Ext.mk₀ f).comp (z j) (zero_add j))
    (sheafTensorOnSheaves_map_clopenProjection (transferBimodule g)
      (isClosed_degreeLocus e i) hW M)) ?_
  exact mk₀_clopenProjection_comp_of_inf_eq (isClosed_codimensionLocus g δ j) hW
    (isClosed_degreeLocus (e - δ) (i + j)) hq (codimensionLocus_inf_degreeLocus g e i j)

end Pullback

section External

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth (X ⨯ Y).hom]
  (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))
  [∀ M, (F.obj M).Additive] [∀ N, (F.flip.obj N).Additive]
  [∀ M, PreservesFiniteLimits (F.obj M)] [∀ M, PreservesFiniteColimits (F.obj M)]
  [∀ N, PreservesFiniteLimits (F.flip.obj N)] [∀ N, PreservesFiniteColimits (F.flip.obj N)]
  (hl : ∀ M N (W : X.left.Opens) (hW : IsClosed (W : Set X.left)),
    (F.map ((clopenProjection _ hW).app M)).app N =
      (clopenProjection (differentialOperatorSheaf (X ⨯ Y))
        (W := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ W)
        (hW.preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous)).app ((F.obj M).obj N))
  (hr : ∀ M N (W : Y.left.Opens) (hW : IsClosed (W : Set Y.left)),
    (F.obj M).map ((clopenProjection _ hW).app N) =
      (clopenProjection (differentialOperatorSheaf (X ⨯ Y))
        (W := (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ W)
        (hW.preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous)).app ((F.obj M).obj N))
  {A M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {B N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

private theorem preimage_degreeLocus_inf_degreeLocus (e e' : ℤ) (i j : ℕ) :
    (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ degreeLocus Y e' j ⊓
        (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ degreeLocus X e i =
      (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ degreeLocus Y e' j ⊓
        degreeLocus (X ⨯ Y) (e + e') (i + j) := by
  ext x
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) ((prod.fst : X ⨯ Y ⟶ X).left x)
  obtain ⟨m', hm'⟩ := exists_mem_dimensionLocus (X := Y) ((prod.snd : X ⨯ Y ⟶ Y).left x)
  simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
    mem_degreeLocus_iff (mem_dimensionLocus_prod hm hm')]
  rw [show x ∈ (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ degreeLocus X e i ↔ (m : ℤ) + e = i from
      mem_degreeLocus_iff hm,
    show x ∈ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ degreeLocus Y e' j ↔ (m' : ℤ) + e' = j from
      mem_degreeLocus_iff hm']
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> omega

include hl hr

/-- **External products add degrees.** -/
theorem degreeProjection_external (x : ∀ n, Ext A M n) {y : ∀ n, Ext B N n} (e : ℤ) {e' : ℤ}
    (hy : y ∈ degreeClasses e' B N) :
    degreeProjection (e + e') _ _
        (gradedComp (LanglandsSatake.gradedMap (F.flip.obj B) x) (LanglandsSatake.gradedMap (F.obj
            M) y)) =
      gradedComp (LanglandsSatake.gradedMap (F.flip.obj B) (degreeProjection e A M x))
        (LanglandsSatake.gradedMap (F.obj M) y) := by
  refine component_gradedComp (F := F.flip.obj B) (z := LanglandsSatake.gradedMap (F.obj M) y)
    (degreeProjection_eq e A M) (degreeProjection_eq _ _ _) (fun i j => ?_) x
  have hj := mapExactFunctor_comp_mk₀_eq (F.obj M)
    ((component_apply (degreeProjection_eq e' B N) y j).symm.trans
      (congrFun (mem_degreeClasses_iff.1 hy) j)) (hr M N _ (isClosed_degreeLocus e' j))
  refine Eq.trans (congrArg (fun f => (Ext.mk₀ f).comp (LanglandsSatake.gradedMap (F.obj M) y j)
      (zero_add j))
    (hl M B _ (isClosed_degreeLocus e i))) ?_
  exact mk₀_clopenProjection_comp_of_inf_eq _ _ (isClosed_degreeLocus (e + e') (i + j)) hj
    (preimage_degreeLocus_inf_degreeLocus e e' i j)

end External

end SatakePackage.LanglandsSatake

end
