import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.HomFunctor

/-!
# The evaluation of the maps between two complexes of sheaves

Let `K` and `L` be complexes of sheaves of modules on a site. A section of `K` sends a section of
the complex `Hom(K, L)` to its value, up to a sign. So there is a map from `K` to the complex
`Hom(Hom(K, L), L)`. The maps from `M` to `Hom(K, L)` are therefore the maps from `K` to
`Hom(M, L)`.

## Main definitions

* `WebsterWilliamson.evaluation K L`: the map from `K` to `Hom(Hom(K, L), L)`.
* `WebsterWilliamson.homAdjunction L`: the functor `Hom(-, L)` is adjoint to itself.
-/

open CategoryTheory Opposite CochainComplex.HomComplex

noncomputable section

namespace WeightDuality

variable {A : Type*} [Category* A]

/-- A contravariant functor `D` with natural maps from the objects `K` to `D (D K)` is adjoint to
itself, if the triangle identity holds. -/
def selfAdjunction {D : Aᵒᵖ ⥤ A} (η : 𝟭 A ⟶ D.rightOp ⋙ D)
    (h : ∀ K, η.app (D.obj (op K)) ≫ D.map (η.app K).op = 𝟙 _) : D.rightOp ⊣ D :=
  .mkOfUnitCounit
    { unit := η
      counit :=
        { app K := (η.app K.unop).op
          naturality _ _ f := congrArg Quiver.Hom.op (η.naturality f.unop).symm }
      left_triangle := NatTrans.ext (funext fun K ↦ by simpa using congrArg Quiver.Hom.op (h K))
      right_triangle := NatTrans.ext (funext fun K ↦ by simpa using h K.unop) }

variable (X : A → A → A) (Y : ∀ K K' L L' : A, (K' ⟶ K) → (L ⟶ L') → (X K L ⟶ X K' L'))
  (h₁ : ∀ P : Aᵒᵖ × A, Y _ _ _ _ (Prod.fst (𝟙 P)).unop (Prod.snd (𝟙 P)) = 𝟙 (X P.1.unop P.2))
  (h₂ : ∀ {P Q S : Aᵒᵖ × A} (f : P ⟶ Q) (g : Q ⟶ S), Y _ _ _ _ (f ≫ g).1.unop (f ≫ g).2 =
    Y _ _ _ _ f.1.unop f.2 ≫ Y _ _ _ _ g.1.unop g.2)

/-- The functor of two objects with given values. -/
abbrev pairFunctor : Aᵒᵖ × A ⥤ A where
  obj P := X P.1.unop P.2
  map f := Y _ _ _ _ f.1.unop f.2
  map_id := h₁
  map_comp := h₂

variable {X Y} in
/-- Such a functor `X` is adjoint to itself in the first variable, if there are natural maps from
the objects `K` to `X (X K L) L` with the triangle identity. -/
def pairAdjunction {L : A} (η : ∀ K, K ⟶ X (X K L) L)
    (h₃ : ∀ {K K' : A} (f : K ⟶ K'), f ≫ η K' = η K ≫ Y _ _ _ _ (Y _ _ _ _ f (𝟙 L)) (𝟙 L))
    (h₄ : ∀ K, η (X K L) ≫ Y _ _ _ _ (η K) (𝟙 L) = 𝟙 _) :
    ((Functor.curry.obj (pairFunctor X Y h₁ h₂)).flip.obj L).rightOp ⊣
      (Functor.curry.obj (pairFunctor X Y h₁ h₂)).flip.obj L :=
  selfAdjunction { app := η, naturality _ _ := h₃ } h₄

end WeightDuality

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]
  [EssentiallySmall.{0} C] {K K' L L' : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} {X Y : C}
  {n m : ℤ}

/-- The sections of the complex of the sheaves of maps are cochains. -/
def homCochain : ((homComplex K L).X n).obj.obj (op X) ≃ₗ[R]
    Cochain (restrictedComplex K X) (restrictedComplex L X) n :=
  Shrink.linearEquiv R _

/-- The value of a section of `Hom(K, L)` at a section of `K`. -/
def homApply (p q : ℤ) (h : p + n = q) : ((homComplex K L).X n).obj.obj (op X) →ₗ[R]
    (K.X p).obj.obj (op X) →ₗ[R] (L.X q).obj.obj (op X) where
  toFun φ := restrictedApp ((homCochain φ).v p q h) (𝟙 X)
  map_add' φ ψ := by
    rw [map_add]
    rfl
  map_smul' r φ := by
    rw [map_smul]
    rfl

theorem homCochain_map (f : Y ⟶ X) (φ : ((homComplex K L).X n).obj.obj (op X)) :
    homCochain (((homComplex K L).X n).obj.map f.op φ) = restrictCochain f (homCochain φ) :=
  (Shrink.linearEquiv R _).apply_symm_apply _

theorem homCochain_d (φ : ((homComplex K L).X n).obj.obj (op X)) :
    homCochain (((homComplex K L).d n m).hom.app (op X) φ) = δ n m (homCochain φ) :=
  (Shrink.linearEquiv R _).apply_symm_apply _

theorem homApply_map_left (f : Y ⟶ X) (φ : ((homComplex K L).X n).obj.obj (op X)) {p q : ℤ}
    (h : p + n = q) (s : (K.X p).obj.obj (op Y)) :
    homApply p q h (((homComplex K L).X n).obj.map f.op φ) s =
      restrictedApp ((homCochain φ).v p q h) f s := by
  change restrictedApp ((homCochain (((homComplex K L).X n).obj.map f.op φ)).v p q h) (𝟙 Y) s = _
  rw [homCochain_map]
  change restrictedApp ((homCochain φ).v p q h) (𝟙 Y ≫ f) s = _
  rw [Category.id_comp]

/-- Values are compatible with restrictions. -/
theorem homApply_map (f : Y ⟶ X) (φ : ((homComplex K L).X n).obj.obj (op X)) {p q : ℤ}
    (h : p + n = q) (s : (K.X p).obj.obj (op X)) :
    homApply p q h (((homComplex K L).X n).obj.map f.op φ) ((K.X p).obj.map f.op s) =
      (L.X q).obj.map f.op (homApply p q h φ s) := by
  rw [homApply_map_left]
  have h₁ := restrictedApp_map ((homCochain φ).v p q h) (𝟙 X) f s
  rw [Category.comp_id] at h₁
  exact h₁

/-- Sections of `Hom(K, L)` are equal if they have the same values. -/
theorem hom_section_ext {φ ψ : ((homComplex K L).X n).obj.obj (op X)}
    (h : ∀ (Y : C) (f : Y ⟶ X) (p q : ℤ) (h : p + n = q) (s : (K.X p).obj.obj (op Y)),
      homApply p q h (((homComplex K L).X n).obj.map f.op φ) s =
        homApply p q h (((homComplex K L).X n).obj.map f.op ψ) s) : φ = ψ := by
  refine homCochain.injective ?_
  ext p q hpq : 1
  refine NatTrans.ext (funext fun A ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  exact (homApply_map_left A.unop.hom φ hpq s).symm.trans
    ((h _ A.unop.hom p q hpq s).trans (homApply_map_left A.unop.hom ψ hpq s))

/-- The section of `Hom(K, L)` with given values. -/
def homSection (v : ∀ (Y : C) (_ : Y ⟶ X) (p q : ℤ) (_ : p + n = q),
      (K.X p).obj.obj (op Y) →ₗ[R] (L.X q).obj.obj (op Y))
    (hv : ∀ {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (p q : ℤ) (h : p + n = q)
      (s : (K.X p).obj.obj (op Y)), v Z (g ≫ f) p q h ((K.X p).obj.map g.op s) =
        (L.X q).obj.map g.op (v Y f p q h s)) : ((homComplex K L).X n).obj.obj (op X) :=
  homCochain.symm (Cochain.mk fun p q h ↦
    { app A := ModuleCat.ofHom (v _ A.unop.hom p q h)
      naturality A B g := by
        refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
        have h₁ := hv A.unop.hom g.unop.left p q h s
        rw [Over.w] at h₁
        exact h₁ })

theorem homApply_homSection {v : ∀ (Y : C) (_ : Y ⟶ X) (p q : ℤ) (_ : p + n = q),
      (K.X p).obj.obj (op Y) →ₗ[R] (L.X q).obj.obj (op Y)}
    (hv : ∀ {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (p q : ℤ) (h : p + n = q)
      (s : (K.X p).obj.obj (op Y)), v Z (g ≫ f) p q h ((K.X p).obj.map g.op s) =
        (L.X q).obj.map g.op (v Y f p q h s)) (f : Y ⟶ X) {p q : ℤ} (h : p + n = q)
    (s : (K.X p).obj.obj (op Y)) :
    homApply p q h (((homComplex K L).X n).obj.map f.op (homSection v hv)) s = v Y f p q h s := by
  rw [homApply_map_left, homSection, LinearEquiv.apply_symm_apply, Cochain.mk_v]
  rfl

/-- The differential of a section of `Hom(K, L)`. -/
theorem homApply_d (φ : ((homComplex K L).X n).obj.obj (op X)) {p q p' q' : ℤ} (h : p + n = q)
    (hm : n + 1 = m) (h' : p' + n = q') (hp : p + 1 = p') (hq : q + 1 = q')
    (s : (K.X p).obj.obj (op X)) :
    homApply p q' (by lia) (((homComplex K L).d n m).hom.app (op X) φ) s =
      (L.d q q').hom.app (op X) (homApply p q h φ s) +
        m.negOnePow • homApply p' q' h' φ ((K.d p p').hom.app (op X) s) := by
  change restrictedApp ((homCochain (((homComplex K L).d n m).hom.app (op X) φ)).v p q' _) (𝟙 X) s
    = _
  rw [homCochain_d, δ_v n m hm _ p q' _ q p' (by lia) hp]
  rfl

/-! ### The evaluation -/

theorem smul_homApply_map (s : (K.X n).obj.obj (op X)) {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (p q : ℤ)
    (h : p + n = q) (φ : ((homComplex K L).X p).obj.obj (op Y)) :
    (n * p).negOnePow • homApply n q (by lia) (((homComplex K L).X p).obj.map g.op φ)
        ((K.X n).obj.map (g ≫ f).op s) =
      (L.X q).obj.map g.op ((n * p).negOnePow • homApply n q (by lia) φ
        ((K.X n).obj.map f.op s)) := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, homApply_map]
  exact (((L.X q).obj.map g.op).hom.map_smul_of_tower _ _).symm

/-- The section of `Hom(Hom(K, L), L)` that a section of `K` defines. -/
def evaluationSection (s : (K.X n).obj.obj (op X)) :
    ((homComplex (homComplex K L) L).X n).obj.obj (op X) :=
  homSection (fun _ f p q h ↦ (n * p).negOnePow •
      (homApply n q (by lia)).flip ((K.X n).obj.map f.op s)) (smul_homApply_map s)

theorem homApply_map_evaluationSection (s : (K.X n).obj.obj (op X)) (f : Y ⟶ X) {p q : ℤ}
    (h : p + n = q) (φ : ((homComplex K L).X p).obj.obj (op Y)) :
    homApply p q h (((homComplex (homComplex K L) L).X n).obj.map f.op (evaluationSection s)) φ =
      (n * p).negOnePow • homApply n q (by lia) φ ((K.X n).obj.map f.op s) :=
  homApply_homSection (smul_homApply_map s) f h φ

theorem homApply_evaluationSection (s : (K.X n).obj.obj (op X)) {p q : ℤ} (h : p + n = q)
    (φ : ((homComplex K L).X p).obj.obj (op X)) : homApply p q h (evaluationSection s) φ =
      (n * p).negOnePow • homApply n q (by lia) φ s := by
  have h₁ := homApply_map_evaluationSection s (𝟙 X) h φ
  rwa [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h₁

theorem evaluationSection_add (s t : (K.X n).obj.obj (op X)) :
    evaluationSection (L := L) (s + t) = evaluationSection s + evaluationSection t := by
  refine hom_section_ext fun Y f p q h φ ↦ ?_
  have h₁ : ((homComplex (homComplex K L) L).X n).obj.map f.op
      (evaluationSection s + evaluationSection t) = ((homComplex (homComplex K L) L).X n).obj.map f.op
        (evaluationSection s) + ((homComplex (homComplex K L) L).X n).obj.map f.op
          (evaluationSection t) := LinearMap.map_add (ModuleCat.Hom.hom _) _ _
  have h₂ : (K.X n).obj.map f.op (s + t) = (K.X n).obj.map f.op s + (K.X n).obj.map f.op t :=
    LinearMap.map_add (ModuleCat.Hom.hom _) _ _
  rw [h₁, LinearMap.map_add, LinearMap.add_apply, homApply_map_evaluationSection,
    homApply_map_evaluationSection, homApply_map_evaluationSection, h₂, LinearMap.map_add, smul_add]

theorem evaluationSection_smul (r : R) (s : (K.X n).obj.obj (op X)) :
    evaluationSection (L := L) (r • s) = r • evaluationSection s := by
  refine hom_section_ext fun Y f p q h φ ↦ ?_
  have h₁ : ((homComplex (homComplex K L) L).X n).obj.map f.op (r • evaluationSection s) =
      r • ((homComplex (homComplex K L) L).X n).obj.map f.op (evaluationSection s) :=
    LinearMap.map_smul (ModuleCat.Hom.hom _) _ _
  have h₂ : (K.X n).obj.map f.op (r • s) = r • (K.X n).obj.map f.op s :=
    LinearMap.map_smul (ModuleCat.Hom.hom _) _ _
  rw [h₁, LinearMap.map_smul, LinearMap.smul_apply, homApply_map_evaluationSection,
    homApply_map_evaluationSection, h₂, LinearMap.map_smul, smul_comm]

theorem map_evaluationSection (s : (K.X n).obj.obj (op X)) (f : Y ⟶ X) :
    ((homComplex (homComplex K L) L).X n).obj.map f.op (evaluationSection s) =
      evaluationSection ((K.X n).obj.map f.op s) := by
  refine hom_section_ext fun Z g p q h φ ↦ ?_
  rw [homApply_map_evaluationSection, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    homApply_map_evaluationSection, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]

omit [EssentiallySmall.{0} C] in
/-- Maps of sheaves are compatible with restrictions. -/
theorem hom_app_map {F G : Sheaf J (ModuleCat.{0} R)} (g : F ⟶ G) (f : Y ⟶ X)
    (s : F.obj.obj (op X)) :
    G.obj.map f.op (g.hom.app (op X) s) = g.hom.app (op Y) (F.obj.map f.op s) :=
  (ConcreteCategory.congr_hom (g.hom.naturality f.op) s).symm

theorem d_evaluationSection (hm : n + 1 = m) (s : (K.X n).obj.obj (op X)) :
    ((homComplex (homComplex K L) L).d n m).hom.app (op X) (evaluationSection s) =
      evaluationSection ((K.d n m).hom.app (op X) s) := by
  refine hom_section_ext fun Y f p q hpq φ ↦ ?_
  rw [hom_app_map, map_evaluationSection, map_evaluationSection, hom_app_map,
    homApply_d (evaluationSection _) rfl hm (p' := p + 1) (by lia) rfl (by lia),
    homApply_evaluationSection, homApply_evaluationSection, homApply_evaluationSection,
    homApply_d φ (q := p + n) (by lia) rfl (p' := m) (q' := q) (by lia) hm (by lia)]
  generalize (K.X n).obj.map f.op s = t
  have h₁ : (L.d (p + n) q).hom.app (op Y) ((n * p).negOnePow • homApply n (p + n) (by lia) φ t) =
      (n * p).negOnePow • (L.d (p + n) q).hom.app (op Y) (homApply n (p + n) (by lia) φ t) :=
    ((L.d (p + n) q).hom.app (op Y)).hom.map_smul_of_tower _ _
  have h₂ : m.negOnePow * (n * (p + 1)).negOnePow = -(n * p).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_iff]
    exact ⟨n, by subst hm; ring⟩
  have h₃ : -(n * p).negOnePow * (p + 1).negOnePow = (m * p).negOnePow := by
    rw [← Int.negOnePow_succ, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨1, by subst hm; ring⟩
  rw [h₁, smul_smul, h₂, smul_add, smul_smul, h₃, Units.neg_smul, ← add_assoc, add_neg_cancel,
    zero_add]

variable (K L) in
/-- The evaluation: a section of `K` in degree `n` sends a section of `Hom(K, L)` in degree `p` to
its value, with the sign `(-1) ^ (n * p)`. -/
def evaluation : K ⟶ homComplex (homComplex K L) L where
  f _ := ⟨
    { app X := ModuleCat.ofHom
        { toFun := evaluationSection (X := X.unop)
          map_add' := evaluationSection_add
          map_smul' := evaluationSection_smul }
      naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun s ↦
        (map_evaluationSection s f.unop).symm) }⟩
  comm' _ _ h := Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ d_evaluationSection h s)))

theorem homApply_evaluation (s : (K.X n).obj.obj (op X)) {p q : ℤ} (h : p + n = q)
    (φ : ((homComplex K L).X p).obj.obj (op X)) :
    homApply p q h (((evaluation K L).f n).hom.app (op X) s) φ =
      (n * p).negOnePow • homApply n q (by lia) φ s :=
  homApply_evaluationSection s h φ

theorem homCochain_homComplexMap (f : K' ⟶ K) (g : L ⟶ L')
    (φ : ((homComplex K L).X n).obj.obj (op X)) :
    homCochain (((homComplexMap f g).f n).hom.app (op X) φ) =
      cochainMap R (restrictedMap f X) (restrictedMap g X) n (homCochain φ) :=
  (Shrink.linearEquiv R _).apply_symm_apply _

/-- The values of the composition with maps of complexes. -/
theorem homApply_homComplexMap (f : K' ⟶ K) (g : L ⟶ L') (φ : ((homComplex K L).X n).obj.obj (op X))
    {p q : ℤ} (h : p + n = q) (s : (K'.X p).obj.obj (op X)) :
    homApply p q h (((homComplexMap f g).f n).hom.app (op X) φ) s =
      (g.f q).hom.app (op X) (homApply p q h φ ((f.f p).hom.app (op X) s)) := by
  change restrictedApp ((homCochain (((homComplexMap f g).f n).hom.app (op X) φ)).v p q h) (𝟙 X) s =
    _
  rw [homCochain_homComplexMap, cochainMap_v]
  rfl

/-- Maps to the complex `Hom(K, L)` are equal if their values are. -/
theorem hom_homComplex_ext {M : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ}
    {f g : M ⟶ homComplex K L} (h : ∀ (n : ℤ) (X : C) (m : (M.X n).obj.obj (op X)) (p q : ℤ)
      (h : p + n = q) (s : (K.X p).obj.obj (op X)),
        homApply p q h ((f.f n).hom.app (op X) m) s = homApply p q h ((g.f n).hom.app (op X) m) s) :
    f = g := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ Sheaf.hom_ext (NatTrans.ext (funext fun X ↦
    ModuleCat.hom_ext (LinearMap.ext fun m ↦ hom_section_ext fun Y a p q hpq s ↦ ?_))))
  have h₁ := h n Y ((M.X n).obj.map a.op m) p q hpq s
  rw [← hom_app_map, ← hom_app_map] at h₁
  exact h₁

/-- The evaluation is natural. -/
theorem evaluation_naturality (f : K ⟶ K') : f ≫ evaluation K' L =
    evaluation K L ≫ homComplexMap (homComplexMap f (𝟙 L)) (𝟙 L) := by
  refine hom_homComplex_ext fun n X s p q h φ ↦ ?_
  have h₁ := homApply_homComplexMap (homComplexMap f (𝟙 L)) (𝟙 L)
    (((evaluation K L).f n).hom.app (op X) s) h φ
  have h₂ := homApply_evaluation ((f.f n).hom.app (op X) s) h φ
  refine h₂.trans (Eq.trans ?_ h₁.symm)
  have h₃ := homApply_evaluation s h (((homComplexMap f (𝟙 L)).f p).hom.app (op X) φ)
  refine Eq.trans ?_ h₃.symm
  rw [homApply_homComplexMap]
  rfl

/-- The triangle identity. -/
theorem evaluation_comp_homComplexMap :
    evaluation (homComplex K L) L ≫ homComplexMap (evaluation K L) (𝟙 L) = 𝟙 _ := by
  refine hom_homComplex_ext fun p X φ n q h s ↦ ?_
  have h₁ := homApply_homComplexMap (evaluation K L) (𝟙 L)
    (((evaluation (homComplex K L) L).f p).hom.app (op X) φ) h s
  have h₂ := homApply_evaluation φ h (((evaluation K L).f n).hom.app (op X) s)
  refine h₁.trans (h₂.trans ?_)
  rw [homApply_evaluation, smul_smul, ← Int.negOnePow_add, Int.negOnePow_even, one_smul]
  · rfl
  · exact ⟨n * p, by ring⟩

/-- The contravariant functor `Hom(-, L)` is adjoint to itself: the maps from `K` to `Hom(M, L)` are
the maps from `M` to `Hom(K, L)`. -/
def homAdjunction (L : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ) :
    ((Functor.curry.obj (homFunctor J R)).flip.obj L).rightOp ⊣
      (Functor.curry.obj (homFunctor J R)).flip.obj L :=
  WeightDuality.pairAdjunction (A := CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ)
    (X := fun K L ↦ homComplex K L) (Y := fun _ _ _ _ f g ↦ homComplexMap f g)
    (homFunctor J R).map_id (fun f g ↦ (homFunctor J R).map_comp f g) (fun K ↦ evaluation K L)
    evaluation_naturality fun _ ↦ evaluation_comp_homComplexMap

end WebsterWilliamson
