import Canon.Lemmas.SSet.SliceSeparated
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Products.Basic

/-!
# Setting values of a map into the nerve of a pointed category to zero

For a map `H : Z ⟶ N(A)` into the nerve of a category with a zero object and a set `b` of vertices
of `Z` such that `H` is zero at the source of every edge entering `b` from outside, the map
`SSet.NerveTruncation.truncate H b` has the zero object at the vertices in `b` and the values of
`H` elsewhere. Also, a map `N(Q) ⊗ Δ¹ ⟶ N(A)` is the cylinder of a natural transformation.

## Main results

* `SSet.NerveTruncation.truncate`, `truncate_eq_self`, `isZero_truncate_app`.
* `SSet.NerveTruncation.cylinder`, `exists_cylinder_eq`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace SSet.NerveTruncation

variable {A : Type u} [SmallCategory A]

section Mask

variable [HasZeroMorphisms A] [HasZeroObject A]

open ZeroObject

open Classical in
/-- The chain with the zero object at the places in `b`. -/
def mask {m : ℕ} (s : ComposableArrows A m) (b : Fin (m + 1) → Prop)
    (h : ∀ i j, i ≤ j → ¬ b i → b j → IsZero (s.obj i)) : ComposableArrows A m where
  obj i := if b i then 0 else s.obj i
  map {i j} f := if hi : b i then 0 else if hj : b j then 0 else
    eqToHom (if_neg hi) ≫ s.map f ≫ eqToHom (if_neg hj).symm
  map_id i := by
    by_cases hi : b i
    · exact IsZero.eq_of_src (by rw [if_pos hi]; exact isZero_zero A) _ _
    · simp [hi]
  map_comp {i j k} f g := by
    by_cases hi : b i
    · simp [hi]
    by_cases hk : b k
    · simp [hi, hk]
    by_cases hj : b j
    · simp [hi, hj, hk, (h i j (leOfHom f) hi hj).eq_of_src (s.map (f ≫ g)) 0]
    · simp [hi, hj, hk]

/-- The masked chain depends on the set of places only. -/
theorem mask_congr {m : ℕ} {s s' : ComposableArrows A m} {b b' : Fin (m + 1) → Prop} {h h'}
    (hs : s = s') (hb : b = b') : mask s b h = mask s' b' h' := by
  subst hs hb
  rfl

/-- With no place to mask the chain is unchanged. -/
theorem mask_eq_self {m : ℕ} (s : ComposableArrows A m) (b : Fin (m + 1) → Prop) (h)
    (hb : ∀ i, ¬ b i) : mask s b h = s := by
  refine CategoryTheory.Functor.ext (fun i => if_neg (hb i)) fun i j f => ?_
  simp [mask, hb i, hb j]

variable {Z W : SSet.{u}} (H : Z ⟶ nerve A) (b : Z _⦋0⦌ → Prop)

/-- The set `b` of vertices can be set to zero in `H`: the value of `H` is zero at the source of
every edge into `b` from outside. -/
def CanTruncate : Prop :=
  ∀ e : Z _⦋1⦌, ¬ b (Z.δ 1 e) → b (Z.δ 0 e) → IsZero (nerveEquiv (H.app _ (Z.δ 1 e)))

variable {H b}

omit [HasZeroMorphisms A] [HasZeroObject A] in
/-- The places of a chain that go to zero satisfy the condition on a chain. -/
theorem CanTruncate.chain (h : CanTruncate H b) {n : SimplexCategoryᵒᵖ} (z : Z.obj n)
    (i j : Fin (n.unop.len + 1)) (hij : i ≤ j)
    (hi : ¬ b (Z.map (SimplexCategory.const ⦋0⦌ n.unop i).op z))
    (hj : b (Z.map (SimplexCategory.const ⦋0⦌ n.unop j).op z)) :
    IsZero ((H.app n z : ComposableArrows A n.unop.len).obj i) := by
  set e : Z _⦋1⦌ := Z.map (SimplexCategory.mkOfLe i j hij).op z with he
  have h1 : Z.δ 1 e = Z.map (SimplexCategory.const ⦋0⦌ n.unop i).op z := by
    rw [he, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun φ : ⦋0⦌ ⟶ n.unop => Z.map φ.op z) (by ext k : 3; fin_cases k; rfl)
  have h0 : Z.δ 0 e = Z.map (SimplexCategory.const ⦋0⦌ n.unop j).op z := by
    rw [he, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun φ : ⦋0⦌ ⟶ n.unop => Z.map φ.op z) (by ext k : 3; fin_cases k; rfl)
  have hz := h e (h1 ▸ hi) (h0 ▸ hj)
  rw [h1, NatTrans.naturality_apply] at hz
  exact hz

variable (H b)

/-- `H` with the values at the vertices in `b` set to zero. -/
def truncate (h : CanTruncate H b) : Z ⟶ nerve A where
  app n := ↾fun z => mask (H.app n z)
    (fun i => b (Z.map (SimplexCategory.const ⦋0⦌ n.unop i).op z)) (h.chain z)
  naturality n n' θ := by
    ext z
    refine (mask_congr (h := h.chain (Z.map θ z))
      (h' := fun i j hij hi hj => h.chain z _ _ (θ.unop.toOrderHom.monotone hij) hi hj)
      (NatTrans.naturality_apply H θ z) (funext fun i => congrArg b ?_)).trans rfl
    exact (Functor.map_comp_apply Z θ (SimplexCategory.const ⦋0⦌ n'.unop i).op z).symm

variable {H b}

/-- Precomposition of a truncation. -/
theorem comp_truncate (h : CanTruncate H b) (f : W ⟶ Z)
    (h' : CanTruncate (f ≫ H) fun w => b (f.app _ w)) :
    f ≫ truncate H b h = truncate (f ≫ H) (fun w => b (f.app _ w)) h' := by
  ext n w
  refine mask_congr (h := h.chain _) (h' := h'.chain _) ?_ ?_
  · rfl
  · exact funext fun i => congrArg b (NatTrans.naturality_apply f _ w).symm

/-- A map with no vertex to set to zero is unchanged. -/
theorem truncate_eq_self (h : CanTruncate H b) (hb : ∀ z, ¬ b z) : truncate H b h = H := by
  ext n z
  exact mask_eq_self _ _ (h.chain z) fun i => hb _

/-- A vertex outside `b` keeps its value. -/
theorem truncate_app_of_not (h : CanTruncate H b) (z : Z _⦋0⦌) (hz : ¬ b z) :
    (truncate H b h).app _ z = H.app _ z :=
  mask_eq_self _ _ (h.chain z) fun i => by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ i) (𝟙 _), op_id, Functor.map_id_apply]
    exact hz

open Classical in
/-- A vertex in `b` goes to the zero object. -/
theorem isZero_truncate_app (h : CanTruncate H b) (z : Z _⦋0⦌) (hz : b z) :
    IsZero (nerveEquiv ((truncate H b h).app _ z)) := by
  have hb : b (Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z) := by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
    exact hz
  change IsZero (if b (Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z) then (0 : A) else _)
  rw [if_pos hb]
  exact isZero_zero A

end Mask

section Cylinder

variable {Q : Type u} [SmallCategory Q]

/-- A simplex of `N(Q) ⊗ Δ¹` as a chain in `Q × [1]`. -/
def join : nerve Q ⊗ Δ[1] ⟶ nerve (Q × Fin 2) where
  app d := ↾fun p => (p.1 : ComposableArrows Q d.unop.len).prod'
    (SimplexCategory.toCat.map (stdSimplex.objEquiv p.2)).toFunctor
  naturality _ _ _ := rfl

/-- A chain in `Q × [1]` as a simplex of `N(Q) ⊗ Δ¹`. -/
def split : nerve (Q × Fin 2) ⟶ nerve Q ⊗ Δ[1] where
  app d := ↾fun x => (x ⋙ CategoryTheory.Prod.fst Q (Fin 2),
    stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨fun i => (x ⋙ CategoryTheory.Prod.snd Q (Fin 2)).obj i,
        fun _ _ h => leOfHom ((x ⋙ CategoryTheory.Prod.snd Q (Fin 2)).map (homOfLE h))⟩))
  naturality d d' θ := by
    ext x
    exact Prod.ext rfl (stdSimplex.ext _ _ fun i => rfl)

/-- Joining and splitting gives the simplex back. -/
theorem join_split : (join : nerve Q ⊗ Δ[1] ⟶ _) ≫ split = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact Prod.ext rfl (stdSimplex.ext _ _ fun i => rfl)

/-- The two end functors `Q ⥤ Q × [1]` are the slices of `join`. -/
theorem lift_const_join (i : Fin 2) :
    lift (𝟙 (nerve Q)) (const (stdSimplex.obj₀Equiv.symm i)) ≫ join =
      nerveMap (CategoryTheory.Prod.sectL Q i) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- The functor `Q × [1] ⥤ A` of a natural transformation. -/
def cylinderFunctor {F G : Q ⥤ A} (α : F ⟶ G) : Q × Fin 2 ⥤ A :=
  CategoryTheory.Prod.swap Q (Fin 2) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α)

/-- The map `N(Q) ⊗ Δ¹ ⟶ N(A)` of a natural transformation. -/
def cylinder {F G : Q ⥤ A} (α : F ⟶ G) : nerve Q ⊗ Δ[1] ⟶ nerve A :=
  join ≫ nerveMap (cylinderFunctor α)

/-- The cylinder of a transformation starts at its source. -/
theorem cylinder_zero {F G : Q ⥤ A} (α : F ⟶ G) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ cylinder α = nerveMap F := by
  rw [cylinder, ← Category.assoc, lift_const_join]
  refine congrArg (fun K : Q ⥤ A => nerveMap K) (show CategoryTheory.Prod.sectL Q 0 ⋙
    cylinderFunctor α = F from ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
  change 𝟙 _ ≫ F.map f = _
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The cylinder of a transformation ends at its target. -/
theorem cylinder_one {F G : Q ⥤ A} (α : F ⟶ G) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ cylinder α = nerveMap G := by
  rw [cylinder, ← Category.assoc, lift_const_join]
  refine congrArg (fun K : Q ⥤ A => nerveMap K) (show CategoryTheory.Prod.sectL Q 1 ⋙
    cylinderFunctor α = G from ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
  change 𝟙 _ ≫ G.map f = _
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Every map `N(Q) ⊗ Δ¹ ⟶ N(A)` is the cylinder of a natural transformation. -/
theorem exists_cylinder_eq (e : nerve Q ⊗ Δ[1] ⟶ nerve A) (F G : Q ⥤ A)
    (h0 : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ e = nerveMap F)
    (h1 : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ e = nerveMap G) :
    ∃ α : F ⟶ G, cylinder α = e := by
  obtain ⟨⟨Φ⟩, hΦ⟩ :=
    nerveFunctor.map_surjective (X := Cat.of (Q × Fin 2)) (Y := Cat.of A) (split ≫ e)
  change Q × Fin 2 ⥤ A at Φ
  have he : join ≫ nerveMap Φ = e := by
    refine (congrArg (join ≫ ·) (show nerveMap Φ = split ≫ e from hΦ)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e) join_split).trans (Category.id_comp e))
  have hF : CategoryTheory.Prod.sectL Q (0 : Fin 2) ⋙ Φ = F := by
    replace h0 := ((congrArg (_ ≫ ·) he).trans h0)
    replace h0 := ((congrArg (· ≫ nerveMap Φ) (lift_const_join 0)).symm.trans
      (Category.assoc _ _ _)).trans h0
    exact congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective (X := Cat.of Q) (Y := Cat.of A)
      (a₁ := (CategoryTheory.Prod.sectL Q (0 : Fin 2) ⋙ Φ).toCatHom)
      (a₂ := F.toCatHom) h0)
  have hG : CategoryTheory.Prod.sectL Q (1 : Fin 2) ⋙ Φ = G := by
    replace h1 := ((congrArg (_ ≫ ·) he).trans h1)
    replace h1 := ((congrArg (· ≫ nerveMap Φ) (lift_const_join 1)).symm.trans
      (Category.assoc _ _ _)).trans h1
    exact congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective (X := Cat.of Q) (Y := Cat.of A)
      (a₁ := (CategoryTheory.Prod.sectL Q (1 : Fin 2) ⋙ Φ).toCatHom)
      (a₂ := G.toCatHom) h1)
  subst hF hG
  refine ⟨{ app := fun q => Φ.map (Prod.mkHom (𝟙 q) (homOfLE (Fin.zero_le 1)))
            naturality := fun q r f => ?_ }, ?_⟩
  · refine (Φ.map_comp _ _).symm.trans ((congrArg Φ.map ?_).trans (Φ.map_comp _ _))
    exact CategoryTheory.Prod.hom_ext ((Category.comp_id f).trans (Category.id_comp f).symm)
      (Subsingleton.elim _ _)
  · refine Eq.trans (congrArg (fun K : Q × Fin 2 ⥤ A => join ≫ nerveMap K) ?_) he
    refine CategoryTheory.Functor.ext (fun ⟨q, i⟩ => ?_) fun ⟨q, i⟩ ⟨r, j⟩ f => ?_
    · fin_cases i <;> rfl
    · obtain ⟨f, g⟩ := f
      fin_cases i <;> fin_cases j
      · change 𝟙 _ ≫ Φ.map (Prod.mkHom f (𝟙 0)) = _ ≫ Φ.map _ ≫ _
        refine ((Category.id_comp _).trans (congrArg Φ.map ?_)).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)
      · change Φ.map (Prod.mkHom (𝟙 q) (homOfLE (Fin.zero_le 1))) ≫
          Φ.map (Prod.mkHom f (𝟙 1)) = _ ≫ Φ.map _ ≫ _
        refine ((Φ.map_comp _ _).symm.trans (congrArg Φ.map ?_)).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact CategoryTheory.Prod.hom_ext (Category.id_comp f) (Subsingleton.elim _ _)
      · exact absurd (leOfHom g : (1 : Fin 2) ≤ 0) (by decide)
      · change 𝟙 _ ≫ Φ.map (Prod.mkHom f (𝟙 1)) = _ ≫ Φ.map _ ≫ _
        refine ((Category.id_comp _).trans (congrArg Φ.map ?_)).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)

/-- The edge of a cylinder over an object is the component there. -/
theorem cylinder_slice {F G : Q ⥤ A} (α : F ⟶ G) (q : Q) :
    lift (const (nerveEquiv.symm q : (nerve Q) _⦋0⦌)) (𝟙 Δ[1]) ≫ cylinder α =
      yonedaEquiv.symm (nerve.edgeMk (α.app q)).edge := by
  refine hom_ext_edge ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  change α.app q ≫ G.map (𝟙 q) = 𝟙 _ ≫ α.app q ≫ 𝟙 _
  simp

/-- A constant map followed by the map of nerves of a functor. -/
theorem const_comp_nerveMap {B C : Type u} [SmallCategory B] [SmallCategory C] (J : B ⥤ C)
    (q : B) {W : SSet.{u}} :
    (const (nerveEquiv.symm q : (nerve B) _⦋0⦌) : W ⟶ nerve B) ≫ nerveMap J =
      const (nerveEquiv.symm (J.obj q)) :=
  (const_comp _ _).trans (congrArg const (nerveMap_app_mk₀ J q))

/-- Restriction of a cylinder along a functor is the cylinder of the restricted transformation. -/
theorem whiskerRight_cylinder {Q' : Type u} [SmallCategory Q'] (J : Q' ⥤ Q) {F G : Q ⥤ A}
    (α : F ⟶ G) : nerveMap J ▷ Δ[1] ≫ cylinder α = cylinder (Functor.whiskerLeft J α) := by
  refine sliceSeparated_nerve _ _ (fun v => ?_) fun t => ?_
  · obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective v
    rw [lift_whiskerRight_assoc]
    refine (congrArg (fun z => lift z (𝟙 Δ[1]) ≫ cylinder α) (const_comp_nerveMap J q)).trans ?_
    rw [cylinder_slice, cylinder_slice, Functor.whiskerLeft_app]
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have hl : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ nerveMap J ▷ Δ[1] =
        nerveMap J ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) := by
      rw [lift_whiskerRight, comp_lift, comp_const, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, hl, Category.assoc]
    fin_cases i
    · exact (congrArg (nerveMap J ≫ ·) (cylinder_zero α)).trans
        (cylinder_zero (Functor.whiskerLeft J α)).symm
    · exact (congrArg (nerveMap J ≫ ·) (cylinder_one α)).trans
        (cylinder_one (Functor.whiskerLeft J α)).symm

/-- The cylinder of an identity is constant. -/
theorem cylinder_id (F : Q ⥤ A) : cylinder (𝟙 F) = fst _ _ ≫ nerveMap F := by
  refine sliceSeparated_nerve _ _ (fun v => ?_) fun t => ?_
  · obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective v
    refine (cylinder_slice _ q).trans (hom_ext_edge ?_)
    refine Eq.trans (yonedaEquiv_symm_app_id _) ?_
    rw [lift_fst_assoc]
    refine Eq.trans ?_ (congrArg (fun f : Δ[1] ⟶ nerve A => f.app _ (yonedaEquiv (𝟙 _)))
      (const_comp_nerveMap F q)).symm
    exact (nerve.σ_zero_nerveEquiv_symm (F.obj q)).symm.trans (const_app_one _ _).symm
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [lift_fst_assoc, Category.id_comp]
    fin_cases i
    · exact cylinder_zero _
    · exact cylinder_one _

end Cylinder

end SSet.NerveTruncation

end
