import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.AlgebraicTopology.Spectrum.Symmetric.Simplicial

universe u

namespace SimplicialPowerFunctor

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

variable (K : PointedSSet.{u})

/-- Postcomposition `Map_{S∗}(K, X) → Map_{S∗}(K, Y)` with a based map `g : X → Y`. -/
def postcomp {X Y : PointedSSet.{u}} (g : X ⟶ Y) :
    PointedSSet.mappingSpaceObj K X ⟶ PointedSSet.mappingSpaceObj K Y where
  app k := ↾fun f => ⟨f.1 ≫ g.right, by
    have hf : K.hom ▷ _ ≫ f.1 = toUnit _ ≫ X.hom := f.2
    change K.hom ▷ _ ≫ f.1 ≫ g.right = toUnit _ ≫ Y.hom
    rw [reassoc_of% hf, Under.w g]⟩
  naturality _ _ θ := by
    ext f
    refine Subtype.ext ?_
    change (K.right ◁ SSet.stdSimplex.map θ.unop ≫ f.1) ≫ g.right =
      K.right ◁ SSet.stdSimplex.map θ.unop ≫ f.1 ≫ g.right
    exact Category.assoc _ _ _

/-- The power functor `(−)^K = Map_{S∗}(K, −) : S∗ → S∗`, acting on maps by postcomposition. -/
def powerFunctor : PointedSSet.{u} ⥤ PointedSSet.{u} where
  obj X := PointedSSet.mappingSpace K X
  map g := Under.homMk (postcomp K g) (by
    ext k ⟨⟩
    refine Subtype.ext ?_
    change (toUnit _ ≫ _) ≫ g.right = toUnit _ ≫ _
    rw [Category.assoc, Under.w g])
  map_id X := Under.UnderMorphism.ext (by
    ext k f
    exact Subtype.ext (Category.comp_id _))
  map_comp g g' := Under.UnderMorphism.ext (by
    ext k f
    exact Subtype.ext (Category.assoc _ _ _).symm)

/-- The composite `f ∘ (g, s) : K × Δ[m] → Y` of a based map `f : X × A → Y` with a simplex
`g : K × Δ[m] → X` of `Map_{S∗}(K, X)` and an `m`-simplex `s` of `A`. -/
def pairComp {X Y : PointedSSet.{u}} {A : SSet.{u}} (f : X.right ⊗ A ⟶ Y.right)
    {m : SimplexCategoryᵒᵖ} (g : K.right ⊗ SSet.stdSimplex.obj m.unop ⟶ X.right)
    (s : A.obj m) : K.right ⊗ SSet.stdSimplex.obj m.unop ⟶ Y.right :=
  lift g (snd _ _ ≫ SSet.yonedaEquiv.symm s) ≫ f

/-- The composite `f ∘ (∗, s)` is the constant map when `f` kills `∗ × A`. -/
theorem lift_base_comp {X Y : PointedSSet.{u}} {A B : SSet.{u}} (f : X.right ⊗ A ⟶ Y.right)
    (hf : X.hom ▷ A ≫ f = toUnit _ ≫ Y.hom) (h : B ⟶ A) :
    lift (toUnit B ≫ X.hom) h ≫ f = toUnit B ≫ Y.hom := by
  rw [← lift_whiskerRight, Category.assoc, hf, ← Category.assoc]
  congr 1

/-- The composite `f ∘ (g, s)` is based when `f` and `g` are. -/
theorem pairComp_based {X Y : PointedSSet.{u}} {A : SSet.{u}} (f : X.right ⊗ A ⟶ Y.right)
    (hf : X.hom ▷ A ≫ f = toUnit _ ≫ Y.hom) {m : SimplexCategoryᵒᵖ}
    (g : (PointedSSet.mappingSpaceObj K X).obj m) (s : A.obj m) :
    K.hom ▷ _ ≫ pairComp K f g.1 s = toUnit _ ≫ Y.hom := by
  have hg : K.hom ▷ _ ≫ g.1 = toUnit _ ≫ X.hom := g.2
  rw [pairComp, ← Category.assoc, comp_lift, hg, whiskerRight_snd_assoc]
  exact lift_base_comp f hf _

/-- The map of simplicial sets `(g, s) ↦ f ∘ (g, s)`, from `Map_{S∗}(K, X) × A` to
`Map_{S∗}(K, Y)`, of a based map `f : X × A → Y`. -/
def compMap {X Y : PointedSSet.{u}} {A : SSet.{u}} (f : X.right ⊗ A ⟶ Y.right)
    (hf : X.hom ▷ A ≫ f = toUnit _ ≫ Y.hom) :
    PointedSSet.mappingSpaceObj K X ⊗ A ⟶ PointedSSet.mappingSpaceObj K Y where
  app m := ↾fun p => ⟨pairComp K f p.1.1 p.2, pairComp_based K f hf p.1 p.2⟩
  naturality m m' θ := by
    ext p
    refine Subtype.ext ?_
    change lift (K.right ◁ SSet.stdSimplex.map θ.unop ≫ p.1.1)
        (snd _ _ ≫ SSet.yonedaEquiv.symm (A.map θ p.2)) ≫ f =
      K.right ◁ SSet.stdSimplex.map θ.unop ≫ lift p.1.1 (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫ f
    have hy : SSet.yonedaEquiv.symm (A.map θ p.2) =
        SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm p.2 :=
      (SSet.yonedaEquiv_symm_naturality_left θ.unop p.2).symm
    rw [hy, ← Category.assoc (K.right ◁ _), comp_lift, whiskerLeft_snd_assoc]

/-- On simplices, `compMap` is `(g, s) ↦ f ∘ (g, s)`. -/
theorem compMap_app {X Y : PointedSSet.{u}} {A : SSet.{u}} (f : X.right ⊗ A ⟶ Y.right)
    (hf : X.hom ▷ A ≫ f = toUnit _ ≫ Y.hom) (m : SimplexCategoryᵒᵖ)
    (p : (PointedSSet.mappingSpaceObj K X ⊗ A).obj m) :
    ((compMap K f hf).app m p).1 = pairComp K f p.1.1 p.2 :=
  rfl

/-- The `n`-simplex `(g, s) ↦ f ∘ (g, s)` of `Map_{S∗}(Map_{S∗}(K, X), Map_{S∗}(K, Y))` of an
`n`-simplex `f` of `Map_{S∗}(X, Y)`. -/
def enrichSimplex {X Y : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ}
    (f : (PointedSSet.mappingSpaceObj X Y).obj n) :
    (PointedSSet.mappingSpaceObj (PointedSSet.mappingSpace K X)
      (PointedSSet.mappingSpace K Y)).obj n :=
  ⟨compMap K f.1 f.2, by
    ext m ⟨⟨⟩, s⟩
    refine Subtype.ext ?_
    change lift (toUnit _ ≫ X.hom) (snd _ _ ≫ SSet.yonedaEquiv.symm s) ≫ f.1 = toUnit _ ≫ Y.hom
    exact lift_base_comp f.1 f.2 _⟩

/-- The enrichment `Map_{S∗}(X, Y) → Map_{S∗}(Map_{S∗}(K, X), Map_{S∗}(K, Y))` of `(−)^K`, as a
map of simplicial sets. -/
def enrichObj (X Y : PointedSSet.{u}) : PointedSSet.mappingSpaceObj X Y ⟶
    PointedSSet.mappingSpaceObj (PointedSSet.mappingSpace K X) (PointedSSet.mappingSpace K Y) where
  app n := ↾fun f => enrichSimplex K f
  naturality n n' θ := by
    ext f
    refine Subtype.ext ?_
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Subtype.ext ?_
    change lift p.1.1 (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫
        (X.right ◁ SSet.stdSimplex.map θ.unop ≫ f.1) =
      lift p.1.1 (snd _ _ ≫ SSet.yonedaEquiv.symm ((SSet.stdSimplex.map θ.unop).app m p.2)) ≫ f.1
    have hy : SSet.yonedaEquiv.symm ((SSet.stdSimplex.map θ.unop).app m p.2) =
        SSet.yonedaEquiv.symm p.2 ≫ SSet.stdSimplex.map θ.unop :=
      SSet.yonedaEquiv.symm_apply_eq.2 (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    rw [hy, ← Category.assoc, lift_whiskerLeft, Category.assoc]

/-- The enrichment of `(−)^K` as a based map `Map_{S∗}(X, Y) → Map_{S∗}(X^K, Y^K)`. -/
def enrich (X Y : PointedSSet.{u}) : PointedSSet.mappingSpace X Y ⟶
    PointedSSet.mappingSpace ((powerFunctor K).obj X) ((powerFunctor K).obj Y) :=
  Under.homMk (enrichObj K X Y) (by
    ext n ⟨⟩
    refine Subtype.ext ?_
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Subtype.ext ?_
    change lift p.1.1 (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫ toUnit _ ≫ Y.hom = toUnit _ ≫ Y.hom
    rw [← Category.assoc]
    congr 1)

/-- On simplices, the enrichment is `f ↦ ((g, s) ↦ f ∘ (g, s))`. -/
theorem enrich_app {X Y : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ}
    (f : (PointedSSet.mappingSpaceObj X Y).obj n) (m : SimplexCategoryᵒᵖ)
    (p : (PointedSSet.mappingSpaceObj K X ⊗ SSet.stdSimplex.obj n.unop).obj m) :
    ((((enrich K X Y).right.app n f).1).app m p).1 = pairComp K f.1 p.1.1 p.2 :=
  rfl

/-- On `0`-simplices the enrichment is `(−)^K`: the constant simplex at `g` goes to `g^K`. -/
theorem enrich_zero {X Y : PointedSSet.{u}} (g : X ⟶ Y)
    (f : (PointedSSet.mappingSpaceObj X Y).obj (op ⦋0⦌)) :
    f.1 = fst _ _ ≫ g.right →
      ((enrich K X Y).right.app _ f).1 = fst _ _ ≫ ((powerFunctor K).map g).right := by
  intro h
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine Subtype.ext ?_
  change lift p.1.1 (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫ f.1 = p.1.1 ≫ g.right
  rw [h, lift_fst_assoc]

/-- Unit law of the enrichment: identity simplices go to identity simplices. -/
theorem enrich_id {X : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ}
    (f : (PointedSSet.mappingSpaceObj X X).obj n) :
    f.1 = fst _ _ → ((enrich K X X).right.app n f).1 = fst _ _ := by
  intro h
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine Subtype.ext ?_
  change lift p.1.1 (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫ f.1 = p.1.1
  rw [h, lift_fst]

/-- Associativity law of the enrichment: simplex-wise composites go to composites. -/
theorem enrich_comp {X Y Z : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ}
    (f : (PointedSSet.mappingSpaceObj X Y).obj n) (g : (PointedSSet.mappingSpaceObj Y Z).obj n)
    (h : (PointedSSet.mappingSpaceObj X Z).obj n) :
    h.1 = lift f.1 (snd _ _) ≫ g.1 →
      ((enrich K X Z).right.app n h).1 =
        lift ((enrich K X Y).right.app n f).1 (snd _ _) ≫ ((enrich K Y Z).right.app n g).1 := by
  intro e
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine Subtype.ext ?_
  change lift p.1.1 (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫ h.1 =
    lift (lift p.1.1 (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫ f.1)
      (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫ g.1
  rw [e, ← Category.assoc, comp_lift, lift_snd]

variable {K} {K' : PointedSSet.{u}}

/-- Precomposition `Map_{S∗}(K, X) → Map_{S∗}(K', X)`, `g ↦ g ∘ (φ × Δ[m])`, along `φ : K' → K`. -/
def precompObj (φ : K' ⟶ K) (X : PointedSSet.{u}) :
    PointedSSet.mappingSpaceObj K X ⟶ PointedSSet.mappingSpaceObj K' X where
  app k := ↾fun g => ⟨φ.right ▷ _ ≫ g.1, by
    have hg : K.hom ▷ _ ≫ g.1 = toUnit _ ≫ X.hom := g.2
    change K'.hom ▷ _ ≫ φ.right ▷ _ ≫ g.1 = toUnit _ ≫ X.hom
    rw [← comp_whiskerRight_assoc, Under.w φ, hg]⟩
  naturality _ _ θ := by
    ext g
    refine Subtype.ext ?_
    change φ.right ▷ _ ≫ K.right ◁ SSet.stdSimplex.map θ.unop ≫ g.1 =
      K'.right ◁ SSet.stdSimplex.map θ.unop ≫ φ.right ▷ _ ≫ g.1
    rw [whisker_exchange_assoc]

/-- Precomposition along `φ : K' → K` as a natural transformation `(−)^K ⟶ (−)^{K'}`. -/
def precomp (φ : K' ⟶ K) : powerFunctor K ⟶ powerFunctor K' where
  app X := Under.homMk (precompObj φ X) (by
    ext k ⟨⟩
    refine Subtype.ext ?_
    change φ.right ▷ _ ≫ toUnit _ ≫ X.hom = toUnit _ ≫ X.hom
    rw [← Category.assoc]
    congr 1)
  naturality X Y g := Under.UnderMorphism.ext (by
    ext k f
    refine Subtype.ext ?_
    change (φ.right ▷ _ ≫ f.1) ≫ g.right = φ.right ▷ _ ≫ f.1 ≫ g.right
    exact Category.assoc _ _ _)

/-- On simplices, precomposition is `g ↦ g ∘ (φ × Δ[m])`. -/
theorem precomp_app (φ : K' ⟶ K) (X : PointedSSet.{u}) {k : SimplexCategoryᵒᵖ}
    (g : (PointedSSet.mappingSpaceObj K X).obj k) :
    (((precomp φ).app X).right.app k g).1 = φ.right ▷ _ ≫ g.1 :=
  rfl

/-- Precomposition is S∗-natural: `τ_Y ∘ (f ∘ −) = (f ∘ −) ∘ (τ_X × Δ[n])` on `n`-simplices. -/
theorem precomp_enrich (φ : K' ⟶ K) {X Y : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ}
    (f : (PointedSSet.mappingSpaceObj X Y).obj n) :
    ((enrich K X Y).right.app n f).1 ≫ ((precomp φ).app Y).right =
      (((precomp φ).app X).right ▷ _) ≫ ((enrich K' X Y).right.app n f).1 := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine Subtype.ext ?_
  change φ.right ▷ _ ≫ lift p.1.1 (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫ f.1 =
    lift (φ.right ▷ _ ≫ p.1.1) (snd _ _ ≫ SSet.yonedaEquiv.symm p.2) ≫ f.1
  rw [← Category.assoc, comp_lift, whiskerRight_snd_assoc]

/-- The interval `Δ[1]`, pointed at its vertex `0`. -/
noncomputable def interval : PointedSSet.{u} :=
  Under.mk (SSet.const (X := 𝟙_ SSet.{u}) (Y := (SSet.boundary.{u} 1 : SSet.{u}))
    (⟨SSet.stdSimplex.const 1 0 _, by rw [SSet.boundary_obj_eq_univ 0 1]; trivial⟩ :
      (SSet.boundary.{u} 1 : SSet.{u}) _⦋0⦌) ≫ (SSet.boundary.{u} 1).ι)

/-- The quotient map `Δ[1] → Δ[1]/∂Δ[1] = S¹`, a based map. -/
noncomputable def intervalToCircle : interval.{u} ⟶ PointedSSet.circle.{u} :=
  Under.homMk (Limits.pushout.inl _ _) (by
    change (_ ≫ (SSet.boundary.{u} 1).ι) ≫ Limits.pushout.inl _ _ = Limits.pushout.inr _ _
    rw [Category.assoc, Limits.pushout.condition, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (Limits.pushout.inr _ _)]
    congr 1)

/-- The `k`-simplices of `Δ[1]` off `∂Δ[1]` (the surjections `[k] → [1]`). -/
abbrev Interior (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj k) : Prop :=
  t ∉ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k

/-- The `k`-simplices of the open cube, tuples with every coordinate interior. -/
abbrev OpenCube (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type :=
  {v : Fin n → (Δ[1] : SSet.{0}).obj k // ∀ i, Interior k (v i)}

open Classical in
/-- A tuple as a simplex of `Δ[1]ⁿ/∂`: itself if it is interior, else the basepoint. -/
noncomputable def normalize {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) : Option (OpenCube n k) :=
  if h : ∀ i, Interior k (v i) then Option.some ⟨v, h⟩ else none

/-- An operation on tuples that reflects interiority, applied to `Δ[1]ⁿ/∂`. -/
noncomputable def cubeLift {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (x : Option (OpenCube n k)) : Option (OpenCube n' k') :=
  x.bind fun v => normalize (F v.1)

/-- An interior tuple normalizes to itself. -/
theorem normalize_of {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : OpenCube n k) :
    normalize v.1 = Option.some v := by
  rw [normalize, dif_pos v.2]

/-- Lifting the identity operation is the identity. -/
theorem cubeLift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube n k)) :
    cubeLift id x = x := by
  cases x with
  | none => rfl
  | some v => exact normalize_of v

/-- Lifts compose when the outer operation reflects interiority. -/
theorem cubeLift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (G : (Fin n' → (Δ[1] : SSet.{0}).obj k') → Fin n'' → (Δ[1] : SSet.{0}).obj k'')
    (hG : ∀ v, (∀ j, Interior k'' (G v j)) → ∀ i, Interior k' (v i))
    (x : Option (OpenCube n k)) : cubeLift G (cubeLift F x) = cubeLift (G ∘ F) x := by
  cases x with
  | none => rfl
  | some v =>
    show (normalize (F v.1)).bind _ = normalize (G (F v.1))
    by_cases h : ∀ i, Interior k' (F v.1 i)
    · rw [normalize, dif_pos h]
      rfl
    · rw [normalize, dif_neg h, normalize, dif_neg fun h' => h (hG _ h')]
      rfl

/-- `∂Δ[1]` is a subcomplex, so interiority is reflected by simplicial operators. -/
theorem interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : (Δ[1] : SSet.{0}).obj k)
    (h : Interior k' ((Δ[1] : SSet.{0}).map θ t)) : Interior k t :=
  fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map θ ht)

/-- The simplicial sphere `Sⁿ = Δ[1]ⁿ/∂`, with `k`-simplices the interior tuples and a
basepoint. -/
noncomputable def sphereLevel (n : ℕ) : SSet.{0} where
  obj k := Option (OpenCube n k)
  map θ := TypeCat.ofHom (cubeLift fun v i => (Δ[1] : SSet.{0}).map θ (v i))
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_id_apply, TypeCat.ofHom_apply]
    simp only [Functor.map_id_apply]
    exact cubeLift_id x
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
      cubeLift_lift _ _ fun v h i => interior_of_map g _ (h i)]
    simp only [Functor.map_comp_apply]
    rfl

/-- The simplicial operators of `Sⁿ` act coordinatewise. -/
theorem sphereLevel_map_apply {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (sphereLevel n).obj k) :
    (sphereLevel n).map θ x = cubeLift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x :=
  rfl

/-- Permuting coordinates reflects interiority. -/
theorem interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (v (γ.symm j))) (i : Fin n) :
    Interior k (v i) := by
  simpa only [Equiv.symm_apply_apply] using h (γ i)

/-- `γ ∈ Σn` acts on `Sⁿ` by permuting coordinates, `v ↦ v ∘ γ⁻¹`. -/
noncomputable def sphereActHom (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    sphereLevel n ⟶ sphereLevel n where
  app k := TypeCat.ofHom (cubeLift fun v i => v (γ.symm i))
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_comp_apply, types_comp_apply, sphereLevel_map_apply, sphereLevel_map_apply]
    exact (cubeLift_lift _ _ (interior_of_perm γ) x).trans
      (cubeLift_lift _ _ (fun v h i => interior_of_map θ _ (h i)) x).symm

/-- `γ` acts on a simplex of `Sⁿ` by `v ↦ v ∘ γ⁻¹`. -/
theorem sphereActHom_app_apply (n : ℕ) (γ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ}
    (x : (sphereLevel n).obj k) :
    (sphereActHom n γ).app k x = cubeLift (fun v i => v (γ.symm i)) x :=
  rfl

/-- The coordinate action is a left action. -/
theorem sphereActHom_comp (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    sphereActHom n δ ≫ sphereActHom n γ = sphereActHom n (γ * δ) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rw [NatTrans.comp_app, types_comp_apply, sphereActHom_app_apply, sphereActHom_app_apply,
    sphereActHom_app_apply]
  exact cubeLift_lift _ _ (interior_of_perm γ) x

/-- The identity permutation acts trivially. -/
theorem sphereActHom_one (n : ℕ) : sphereActHom n 1 = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact cubeLift_id x

/-- The `Σn`-action on `Sⁿ` by automorphisms. -/
noncomputable def sphereAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (sphereLevel n) where
  toFun γ := { hom := sphereActHom n γ, inv := sphereActHom n γ⁻¹
               hom_inv_id := by rw [sphereActHom_comp, inv_mul_cancel, sphereActHom_one]
               inv_hom_id := by rw [sphereActHom_comp, mul_inv_cancel, sphereActHom_one] }
  map_one' := Iso.ext (sphereActHom_one n)
  map_mul' γ δ := Iso.ext (sphereActHom_comp n γ δ).symm

/-- The inverse of a block sum on the first block. -/
theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
      Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]

/-- The inverse of a block sum on the second block. -/
theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
      Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]

/-- Appending a coordinate reflects interiority. -/
theorem interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (t : (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (Fin.snoc (α := fun _ => _) v t j))
    (i : Fin n) : Interior k (v i) := by
  simpa only [Fin.snoc_castSucc] using h i.castSucc

/-- Concatenation reflects interiority of the first block. -/
theorem interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (w : Fin m → (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (Fin.append v w j))
    (i : Fin n) : Interior k (v i) := by
  simpa only [Fin.append_left] using h (Fin.castAdd m i)

/-- `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹`, concatenation `(v, t) ↦ (v₁, …, vₙ, t)`. -/
noncomputable def sphereσ (n : ℕ) : sphereLevel n ⊗ Δ[1] ⟶ sphereLevel (n + 1) where
  app k := TypeCat.ofHom fun xt => cubeLift (fun v => Fin.snoc (α := fun _ => _) v xt.2) xt.1
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
    have e1 := cubeLift_lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i))
      (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map θ t))
      (interior_of_snoc (t := (Δ[1] : SSet.{0}).map θ t)) x
    have e2 := cubeLift_lift (fun v => Fin.snoc (α := fun _ => _) v t)
      (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) (fun v h i => interior_of_map θ _ (h i)) x
    exact e1.trans (Eq.trans (congrArg (cubeLift · x) (funext fun v => (Fin.comp_snoc _ v t).symm))
      e2.symm)

/-- The iterated structure map of the sphere spectrum is concatenation. -/
theorem iter_sphereσ (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m (x : (sphereLevel n).obj k) w,
    SSet.SymmetricSpectrum.iterStructureMap sphereσ n k m x w =
      cubeLift (fun v => Fin.append v w) x := by
  intro m
  induction m with
  | zero =>
    intro x w
    exact ((congrArg (cubeLift · x) (funext fun v => funext fun i => Fin.append_left v w i)).trans
      (cubeLift_id x)).symm
  | succ m ih =>
    intro x w
    have e1 := congrArg (cubeLift fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (ih x (Fin.init w))
    have e2 := cubeLift_lift (fun v => Fin.append v (Fin.init w))
      (fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (interior_of_snoc (t := w (Fin.last m))) x
    exact e1.trans (e2.trans (congrArg (cubeLift · x) (funext fun v =>
      (Fin.append_snoc v (Fin.init w) (w (Fin.last m))).symm.trans
        (congrArg (Fin.append v) (Fin.snoc_init_self w)))))

/-- The simplicial sphere spectrum, `Sⁿ = Δ[1]ⁿ/∂` with `Σn` permuting coordinates and
`σ` concatenation. -/
noncomputable def sphereSpectrum : SSet.SymmetricSpectrum.{0} where
  X := sphereLevel
  base n := { app k := TypeCat.ofHom fun _ => none }
  act := sphereAction
  act_base _ _ := rfl
  σ := sphereσ
  σ_base _ := rfl
  σ_boundary n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    cases x with
    | none => rfl
    | some v =>
      refine dif_neg fun h => ?_
      have h' := h (Fin.last n)
      simp only [Fin.snoc_last] at h'
      exact h' t.2
  equivariant n m γ τ k x w := by
    rw [iter_sphereσ, iter_sphereσ]
    have e1 := cubeLift_lift (fun v i => v (γ.symm i)) (fun v => Fin.append v fun j => w (τ.symm j))
      (interior_of_append (w := fun j => w (τ.symm j))) x
    have e2 := cubeLift_lift (fun v => Fin.append v w)
      (fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
      (interior_of_perm (Equiv.Perm.blockSum n m (γ, τ))) x
    refine e1.trans (Eq.trans (congrArg (cubeLift · x) (funext fun v => funext fun i => ?_))
      e2.symm)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w)
        (blockSum_symm_castAdd γ τ a)).trans (Fin.append_left v w _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w)
        (blockSum_symm_natAdd γ τ b)).trans (Fin.append_right v w _)).symm

variable (X : SSet.SymmetricSpectrum.{u}) (K : PointedSSet.{u})

/-- The level `Xₙ` of a symmetric spectrum, pointed at its basepoint. -/
abbrev levelPt (n : ℕ) : PointedSSet.{u} := Under.mk (X.base n)

/-- `f ≫ e ≫ e⁻¹ = f`. -/
theorem comp_hom_inv {A B : SSet.{u}} (f : A ⟶ B) (e : B ≅ B) : (f ≫ e.hom) ≫ e.inv = f := by
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `f ≫ e⁻¹ ≫ e = f`. -/
theorem comp_inv_hom {A B : SSet.{u}} (f : A ⟶ B) (e : B ≅ B) : (f ≫ e.inv) ≫ e.hom = f := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `σ ∈ Σₙ` acting on `Map_{S∗}(K, Xₙ)` by postcomposition. -/
def powerAct (n : ℕ) : Equiv.Perm (Fin n) →* Aut (PointedSSet.mappingSpaceObj K (levelPt X n)) where
  toFun γ :=
    { hom := postcomp K (Under.homMk (X.act n γ).hom (X.act_base n γ))
      inv := postcomp K (Under.homMk (X.act n γ).inv ((Iso.comp_inv_eq _).2 (X.act_base n γ).symm))
      hom_inv_id := by
        ext k f
        refine Subtype.ext ?_
        change (f.1 ≫ (X.act n γ : X.X n ≅ X.X n).hom) ≫ (X.act n γ : X.X n ≅ X.X n).inv = f.1
        exact comp_hom_inv _ _
      inv_hom_id := by
        ext k f
        refine Subtype.ext ?_
        change (f.1 ≫ (X.act n γ : X.X n ≅ X.X n).inv) ≫ (X.act n γ : X.X n ≅ X.X n).hom = f.1
        exact comp_inv_hom _ _ }
  map_one' := Iso.ext (by
    ext k f
    refine Subtype.ext ?_
    change f.1 ≫ (X.act n 1).hom = f.1
    rw [map_one]
    exact Category.comp_id _)
  map_mul' γ δ := Iso.ext (by
    ext k f
    refine Subtype.ext ?_
    change f.1 ≫ (X.act n (γ * δ)).hom = (f.1 ≫ (X.act n δ).hom) ≫ (X.act n γ).hom
    rw [map_mul, Aut.Aut_mul_def]
    exact (Category.assoc _ _ _).symm)

/-- The structure map `σ(f, t) = σₙ ∘ (f, t) : K × Δ[k] → Xₙ₊₁` of `X^K`. -/
def powerσ (n : ℕ) : PointedSSet.mappingSpaceObj K (levelPt X n) ⊗ Δ[1] ⟶
    PointedSSet.mappingSpaceObj K (levelPt X (n + 1)) :=
  compMap K (X := levelPt X n) (Y := levelPt X (n + 1)) (X.σ n) (X.σ_base n)

/-- `σₙ(x, t) = ∗` for `t` on `∂Δ[1]`. -/
theorem lift_boundary_σ (n : ℕ) {A B : SSet.{u}} (f : A ⟶ X.X n) (g : A ⟶ B) (s : B ⟶ ∂Δ[1]) :
    lift f (g ≫ s ≫ (∂Δ[1]).ι) ≫ X.σ n = toUnit A ≫ X.base (n + 1) := by
  rw [← Category.assoc, ← lift_whiskerLeft, Category.assoc, X.σ_boundary, ← Category.assoc]
  congr 1

/-- Two simplices of `Map_{S∗}(K, Y)` agree if they agree on every simplex. -/
theorem simplex_ext {Y : PointedSSet.{u}} {k : SimplexCategoryᵒᵖ}
    (f g : (PointedSSet.mappingSpaceObj K Y).obj k)
    (h : ∀ j (cs : (K.right ⊗ SSet.stdSimplex.obj k.unop).obj j),
      f.1.app j cs = g.1.app j cs) : f = g := by
  apply Subtype.ext
  exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun cs => h j cs)

/-- The iterated structure map of `X^K` on a simplex `(c, s)` of `K × Δ[k]` is the iterated
structure map of `X` on `(f(c, s), v(s))`. -/
theorem powerIter_app (n : ℕ) (k : SimplexCategoryᵒᵖ) (m : ℕ)
    (f : (PointedSSet.mappingSpaceObj K (levelPt X n)).obj k)
    (v : Fin m → (Δ[1] : SSet.{u}).obj k)
    (j : SimplexCategoryᵒᵖ) (cs : (K.right ⊗ SSet.stdSimplex.obj k.unop).obj j) :
    (SSet.SymmetricSpectrum.iterStructureMap (powerσ X K) n k m f v).1.app j cs =
      SSet.SymmetricSpectrum.iterStructureMap X.σ n j m (f.1.app j cs)
        (fun i => ((SSet.yonedaEquiv (n := k.unop)).symm (v i)).app j cs.2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (X.σ (n + m)).app j
      ((SSet.SymmetricSpectrum.iterStructureMap (powerσ X K) n k m f (Fin.init v)).1.app j cs,
        ((SSet.yonedaEquiv (n := k.unop)).symm (v (Fin.last m))).app j cs.2) = _
    rw [ih]
    rfl

/-- The power spectrum `X^K`: levels `Map_{S∗}(K, Xₙ)`, `Σₙ` acting by postcomposition and
`σ(f, t) = σₙ ∘ (f, t)`. -/
def powerSpectrum : SSet.SymmetricSpectrum.{u} where
  X n := PointedSSet.mappingSpaceObj K (levelPt X n)
  base n := (PointedSSet.mappingSpace K (levelPt X n)).hom
  act := powerAct X K
  act_base n γ := by
    ext k ⟨⟩
    refine Subtype.ext ?_
    change (toUnit _ ≫ X.base n) ≫ (X.act n γ).hom = toUnit _ ≫ X.base n
    rw [Category.assoc, X.act_base]
  σ := powerσ X K
  σ_base n := by
    ext k ⟨⟨⟩, t⟩
    refine Subtype.ext ?_
    change lift (toUnit _ ≫ X.base n) (snd _ _ ≫ _) ≫ X.σ n = toUnit _ ≫ X.base (n + 1)
    exact lift_base_comp (X := levelPt X n) (Y := levelPt X (n + 1)) _ (X.σ_base n) _
  σ_boundary n := by
    ext k ⟨f, t⟩
    refine Subtype.ext ?_
    change lift f.1 (snd _ _ ≫ (SSet.yonedaEquiv (n := k.unop)).symm ((∂Δ[1]).ι.app k t)) ≫
      X.σ n = toUnit _ ≫ X.base (n + 1)
    have hy : (SSet.yonedaEquiv (n := k.unop)).symm ((∂Δ[1]).ι.app k t) =
        (SSet.yonedaEquiv (n := k.unop)).symm t ≫ (∂Δ[1]).ι :=
      SSet.yonedaEquiv.symm_apply_eq.2 (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    rw [hy]
    exact lift_boundary_σ X n _ _ _
  equivariant n m γ τ k f v := by
    refine simplex_ext K _ _ fun j cs => ?_
    rw [powerIter_app]
    change _ = ((X.act (n + m) _).hom).app j
      ((SSet.SymmetricSpectrum.iterStructureMap (powerσ X K) n k m f v).1.app j cs)
    rw [powerIter_app]
    exact X.equivariant n m γ τ j (f.1.app j cs)
      (fun i => ((SSet.yonedaEquiv (n := k.unop)).symm (v i)).app j cs.2)

/-- The restriction of the identity simplex of `Δ[m]` along `θ` is `θ`. -/
theorem stdSimplex_map_id_simplex {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    (SSet.stdSimplex.map θ.unop).app m' (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m'.unop))) =
      (SSet.stdSimplex.obj m.unop).map θ (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop))) := by
  have h := SSet.yonedaEquiv_naturality θ.unop (𝟙 (SSet.stdSimplex.obj m.unop))
  rw [Category.comp_id] at h
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  exact h.symm

/-- A simplex read off the map `Δ[m] → A` it names, at the identity simplex. -/
theorem yonedaEquiv_symm_app_self {A : SSet.{u}} {m : SimplexCategoryᵒᵖ} (t : A.obj m) :
    (SSet.yonedaEquiv.symm t).app m (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop))) = t := by
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- Evaluation `Map_{S∗}(K, Y) × K → Y`, `(g, c) ↦ g(c, ι)` with `ι` the identity simplex. -/
def evalMap (Y : PointedSSet.{u}) : PointedSSet.mappingSpaceObj K Y ⊗ K.right ⟶ Y.right where
  app m := ↾fun p => p.1.1.app m (p.2, SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop)))
  naturality m m' θ := by
    ext p
    change p.1.1.app m' (K.right.map θ p.2,
        (SSet.stdSimplex.map θ.unop).app m' (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m'.unop)))) =
      Y.right.map θ (p.1.1.app m (p.2, SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop))))
    rw [stdSimplex_map_id_simplex]
    let x : (K.right ⊗ SSet.stdSimplex.obj m.unop).obj m :=
      (p.2, SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop)))
    exact NatTrans.naturality_apply
      (p.1.1 : K.right ⊗ SSet.stdSimplex.obj m.unop ⟶ Y.right) θ x

/-- Evaluation kills `∗ × K`: the constant map evaluates to the basepoint. -/
theorem evalMap_base (n : ℕ) :
    ((powerSpectrum X K).base n ▷ K.right) ≫ evalMap K (levelPt X n) =
      toUnit _ ≫ X.base n := by
  ext m ⟨⟨⟩, c⟩
  rfl

/-- Evaluation is `Σₙ`-equivariant. -/
theorem evalMap_act (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    (((powerSpectrum X K).act n γ).hom ▷ K.right) ≫ evalMap K (levelPt X n) =
      evalMap K (levelPt X n) ≫ (X.act n γ).hom := by
  ext m ⟨g, c⟩
  rfl

/-- Evaluation at the basepoint of `K` is the zero map: a simplex of `Map_{S∗}(K, Xₙ)` sends the
basepoint of `K` to the basepoint. -/
theorem evalMap_basepoint (n : ℕ) :
    ((powerSpectrum X K).X n ◁ K.hom) ≫ evalMap K (levelPt X n) = toUnit _ ≫ X.base n := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
  have hg : K.hom ▷ _ ≫ p.1.1 = toUnit _ ≫ X.base n := p.1.2
  exact congrArg (fun φ : 𝟙_ SSet.{u} ⊗ SSet.stdSimplex.obj m.unop ⟶ X.X n =>
    φ.app m (p.2, SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop)))) hg

/-- Evaluation commutes with the structure maps, `σₙ(g(c), t) = σ(g, t)(c)`. -/
theorem evalMap_σ (n : ℕ) :
    (evalMap K (levelPt X n) ▷ Δ[1]) ≫ X.σ n =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫
        ((powerSpectrum X K).σ n ▷ K.right) ≫ evalMap K (levelPt X (n + 1)) := by
  ext m ⟨⟨g, c⟩, t⟩
  change (X.σ n).app m (g.1.app m (c, SSet.yonedaEquiv (𝟙 _)), t) =
    (X.σ n).app m (g.1.app m (c, SSet.yonedaEquiv (𝟙 _)),
      (SSet.yonedaEquiv.symm t).app m (SSet.yonedaEquiv (𝟙 _)))
  rw [yonedaEquiv_symm_app_self]

/-- The identity simplex of `Δ[1]`. -/
noncomputable def idSimplex : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) :=
  SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋1⦌))

/-- The identity simplex of `Δ[1]` is off `∂Δ[1]`. -/
theorem idSimplex_interior : Interior (op ⦋1⦌) idSimplex :=
  SSet.stdSimplex.notMem_boundary 1

/-- The fundamental `1`-simplex of `S¹ = Δ[1]/∂`, the class of the interior `1`-simplex. -/
noncomputable def fundSimplex : (sphereLevel 1).obj (op ⦋1⦌) :=
  Option.some ⟨fun _ => idSimplex, fun _ => idSimplex_interior⟩

/-- The map `Δ[1] → S¹` of the fundamental simplex sends `∂Δ[1]` to the basepoint. -/
theorem boundary_fundSimplex :
    (SSet.boundary.{0} 1).ι ≫ SSet.yonedaEquiv.symm fundSimplex =
      toUnit _ ≫ sphereSpectrum.base 1 := by
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun s => ?_)
  change normalize (fun _ => (Δ[1] : SSet.{0}).map (SSet.stdSimplex.objEquiv s.1).op idSimplex) =
    none
  rw [normalize, dif_neg]
  intro h
  exact h 0 s.2

/-- On the identity simplex, the map `Δ[1] → S¹` is the fundamental simplex. -/
theorem yonedaEquiv_symm_fundSimplex :
    (SSet.yonedaEquiv.symm fundSimplex).app (op ⦋1⦌) idSimplex = fundSimplex :=
  yonedaEquiv_symm_app_self fundSimplex

/-- The fundamental loop `S¹ → Sⁿ` at `n = 1`, the identity of `Δ[1]/∂` read off the pushout. -/
noncomputable def fundLoop : PointedSSet.circle.{0}.right ⟶ sphereLevel 1 :=
  Limits.pushout.desc (SSet.yonedaEquiv.symm fundSimplex) (sphereSpectrum.base 1)
    boundary_fundSimplex

/-- The fundamental loop as a `0`-simplex of `Map_{S∗}(S¹, S¹)`. -/
noncomputable def fundLoopSimplex :
    (PointedSSet.mappingSpaceObj PointedSSet.circle (levelPt sphereSpectrum 1)).obj (op ⦋0⦌) :=
  ⟨fst _ _ ≫ fundLoop, by
    change PointedSSet.circle.hom ▷ _ ≫ fst _ _ ≫ fundLoop = toUnit _ ≫ sphereSpectrum.base 1
    rw [whiskerRight_fst_assoc]
    have h : Limits.pushout.inr _ _ ≫ fundLoop = sphereSpectrum.base 1 :=
      Limits.pushout.inr_desc _ _ _
    exact (congrArg (fst _ _ ≫ ·) h).trans
      (congrArg (· ≫ sphereSpectrum.base 1) (toUnit_unique _ _))⟩

/-- The loop spectrum `𝕊^{S¹}` is not a point in level `1`, degree `0`: the fundamental loop is not
the constant loop. -/
theorem powerSpectrum_circle_not_subsingleton :
    ¬ Subsingleton (((powerSpectrum sphereSpectrum PointedSSet.circle).X 1).obj (op ⦋0⦌)) := by
  intro hs
  have e := congrArg (fun f : (PointedSSet.mappingSpaceObj PointedSSet.circle
      (levelPt sphereSpectrum 1)).obj (op ⦋0⦌) =>
    f.1.app (op ⦋1⦌) ((Limits.pushout.inl _ _ : _ ⟶ PointedSSet.circle.{0}.right).app _ idSimplex,
      SSet.yonedaEquiv (toUnit _ ≫ SSet.stdSimplex.isTerminalObj₀.from _ : Δ[1] ⟶ Δ[0])))
    (hs.elim fundLoopSimplex ((PointedSSet.mappingSpace PointedSSet.circle
      (levelPt sphereSpectrum 1)).hom.app _ PUnit.unit))
  have h2 : Limits.pushout.inl _ _ ≫ fundLoop = SSet.yonedaEquiv.symm fundSimplex :=
    Limits.pushout.inl_desc _ _ _
  have h3 : (Limits.pushout.inl _ _ ≫ fundLoop).app (op ⦋1⦌) idSimplex = fundSimplex := by
    rw [h2]
    exact yonedaEquiv_symm_fundSimplex
  exact Option.some_ne_none _ (h3.symm.trans e)

/-- Loops to paths is not the zero transformation: the fundamental loop of `S¹` goes to a path
that is not the constant path. -/
theorem precomp_fundLoop_ne_base :
    ((precomp intervalToCircle).app (levelPt sphereSpectrum 1)).right.app _ fundLoopSimplex ≠
      (PointedSSet.mappingSpace interval (levelPt sphereSpectrum 1)).hom.app _ PUnit.unit := by
  intro h
  have e := congrArg (fun f : (PointedSSet.mappingSpaceObj interval
      (levelPt sphereSpectrum 1)).obj (op ⦋0⦌) =>
    f.1.app (op ⦋1⦌) (idSimplex,
      SSet.yonedaEquiv (toUnit _ ≫ SSet.stdSimplex.isTerminalObj₀.from _ : Δ[1] ⟶ Δ[0]))) h
  have h2 : Limits.pushout.inl _ _ ≫ fundLoop = SSet.yonedaEquiv.symm fundSimplex :=
    Limits.pushout.inl_desc _ _ _
  have h3 : (Limits.pushout.inl _ _ ≫ fundLoop).app (op ⦋1⦌) idSimplex = fundSimplex := by
    rw [h2]
    exact yonedaEquiv_symm_fundSimplex
  exact Option.some_ne_none _ (h3.symm.trans e)

/-- The map `Δ[1] → S¹` of the fundamental simplex sends the basepoint `0` of `Δ[1]` to the
basepoint. -/
theorem interval_hom_fund :
    interval.hom ≫ SSet.yonedaEquiv.symm fundSimplex = toUnit _ ≫ sphereSpectrum.base 1 :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) boundary_fundSimplex).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toUnit_unique _ _))))

/-- A path `Δ[1] × Δ[1] → S¹`, the projection followed by the fundamental simplex, as a
`1`-simplex of `Map_{S∗}(Δ[1], S¹)` (it starts at the basepoint). -/
noncomputable def fundPathSimplex :
    (PointedSSet.mappingSpaceObj interval (levelPt sphereSpectrum 1)).obj (op ⦋1⦌) :=
  ⟨fst _ _ ≫ SSet.yonedaEquiv.symm fundSimplex, by
    change interval.hom ▷ Δ[1] ≫ fst _ _ ≫ SSet.yonedaEquiv.symm fundSimplex =
      toUnit _ ≫ sphereSpectrum.base 1
    exact (whiskerRight_fst_assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) interval_hom_fund).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toUnit_unique _ _))))⟩

/-- Evaluation `𝕊^{Δ[1]} ∧ Δ[1]₊ → 𝕊` is not the zero map in level `1`: the path
`fundPathSimplex` evaluated at the identity simplex of `Δ[1]` is the fundamental simplex. -/
theorem evalMap_interval_ne_zero :
    evalMap interval (levelPt sphereSpectrum 1) ≠ toUnit _ ≫ sphereSpectrum.base 1 := by
  intro h
  have e := congrArg (fun f => f.app (op ⦋1⦌) (fundPathSimplex, idSimplex)) h
  change (SSet.yonedaEquiv.symm fundSimplex).app (op ⦋1⦌) idSimplex = none at e
  rw [yonedaEquiv_symm_fundSimplex] at e
  exact Option.some_ne_none _ e

end SimplicialPowerFunctor
