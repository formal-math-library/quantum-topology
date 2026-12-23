import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.SmallTargets
import Canon.Lemmas.TensorCat.TC.Condensation.Equivalence
import Canon.Lemmas.TensorCat.TC.Condensation.Proofs.Generator

/-!
# Composition over a point that another point is a quotient of

In a collage let the unit of a point `a` be a quotient of a composite `a → b → a`.

* `isRelativeTensor_of_epi`: if the endomorphisms of `b` are rigid, the composition of the cells
  from `a` to `b` with those from `b` to `c` is a relative tensor product over them.
* `act`, `fold`: every cell is a quotient of its composite with `a → b → a`, and the values of a
  balanced functor are quotients of its values at the cell from `a` to `b`.
-/

universe w v₁ u₁

noncomputable section

open CategoryTheory Limits MonoidalCategory Canon

namespace TensorCat.Condensation

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B : Collage k P} {a b c d : P}
  {hab : a ≤ b} {hba : b ≤ a} {u : B.Cell a b hab} {r : B.Cell b a hba}
  (ε : B.mul hab hba u r ⟶ B.unit a)

/-- The morphism from the composite of a cell with `u` and `r` to the cell. -/
def act (h : a ≤ c) (x : B.Cell a c h) : B.mul hab (hba.trans h) u (B.mul hba h r x) ⟶ x :=
  (B.assoc hab hba h u r x).inv ≫ B.mulRight le_rfl h ε x ≫ (B.lu h x).hom

/-- It is natural. -/
theorem act_naturality (h : a ≤ c) {x y : B.Cell a c h} (f : x ⟶ y) :
    B.mulLeft hab (hba.trans h) u (B.mulLeft hba h r f) ≫ act ε h y = act ε h x ≫ f := by
  have h₁ : B.mulLeft hab (hba.trans h) u (B.mulLeft hba h r f) ≫ (B.assoc hab hba h u r y).inv =
      (B.assoc hab hba h u r x).inv ≫ B.mulLeft (hab.trans hba) h _ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (B.assoc_naturality_right hab hba h u r f).symm
  have h₂ := B.exchange le_rfl h ε f
  have h₃ := B.lu_naturality h f
  unfold act
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- It is an epimorphism. -/
theorem epi_act [Epi ε] (h : a ≤ c) (x : B.Cell a c h) : Epi (act ε h x) := by
  have := (B.rightExactLinear_right le_rfl h x).preservesFiniteColimits
  have : Epi (B.mulRight le_rfl h ε x) :=
    inferInstanceAs (Epi (((B.comp le_rfl h).flip.obj x).map ε))
  unfold act
  infer_instance

/-- The pentagon for the inverses of the associators. -/
theorem pentagon_inv {i j l p q : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (e : p ≤ q)
    (X : B.Cell i j h) (Y : B.Cell j l h') (Z : B.Cell l p h'') (W : B.Cell p q e) :
    B.mulLeft h ((h'.trans h'').trans e) X (B.assoc h' h'' e Y Z W).inv ≫
        (B.assoc h (h'.trans h'') e X (B.mul h' h'' Y Z) W).inv ≫
          B.mulRight ((h.trans h').trans h'') e (B.assoc h h' h'' X Y Z).inv W =
      (B.assoc h h' (h''.trans e) X Y (B.mul h'' e Z W)).inv ≫
        (B.assoc (h.trans h') h'' e (B.mul h h' X Y) Z W).inv := by
  have h := congrArg Iso.inv (Iso.ext (B.pentagon h h' h'' e X Y Z W) :
    ((B.comp ((h.trans h').trans h'') e).mapIso (B.assoc h h' h'' X Y Z)).app W ≪≫
        B.assoc h (h'.trans h'') e X (B.mul h' h'' Y Z) W ≪≫
          ((B.comp h ((h'.trans h'').trans e)).obj X).mapIso (B.assoc h' h'' e Y Z W) =
      B.assoc (h.trans h') h'' e (B.mul h h' X Y) Z W ≪≫
        B.assoc h h' (h''.trans e) X Y (B.mul h'' e Z W))
  simp only [Iso.trans_inv, Category.assoc] at h
  exact h

/-- The morphism of a composite is that of its first factor. -/
theorem act_mul (h : a ≤ c) (h' : c ≤ d) (x : B.Cell a c h) (y : B.Cell c d h') :
    act ε (h.trans h') (B.mul h h' x y) =
      B.mulLeft hab (hba.trans (h.trans h')) u (B.assoc hba h h' r x y).inv ≫
        (B.assoc hab (hba.trans h) h' u (B.mul hba h r x) y).inv ≫
          B.mulRight h h' (act ε h x) y := by
  have h₁ := pentagon_inv hab hba h h' u r x y
  have h₂ : B.mulRight (le_rfl.trans h) h' (B.mulRight le_rfl h ε x) y ≫
      (B.assoc le_rfl h h' (B.unit a) x y).hom =
        (B.assoc (hab.trans hba) h h' (B.mul hab hba u r) x y).hom ≫
          B.mulRight le_rfl (h.trans h') ε (B.mul h h' x y) :=
    B.assoc_naturality_left le_rfl h h' ε x y
  have h₃ := B.assoc_lu h h' x y
  have h₄ : B.mulRight h h' (act ε h x) y =
      B.mulRight h h' (B.assoc hab hba h u r x).inv y ≫
        B.mulRight (le_rfl.trans h) h' (B.mulRight le_rfl h ε x) y ≫
          B.mulRight h h' (B.lu h x).hom y := by
    simp [act, Collage.mulRight]
  rw [h₄, reassoc_of% h₁, act, ← h₃, reassoc_of% h₂]
  simp

section Fold

variable {L : Type u₁} [Category.{v₁} L] [Preadditive L] [Linear k L] {hbc : b ≤ c}
  (H : BalancedFunctor k (B.Cell b b le_rfl) (B.Cell a b hab) (B.Cell b c hbc) L)

/-- The inverse of the balancing, for the composition of cells. -/
def unbalance (m : B.Cell a b hab) (x : B.Cell b b le_rfl) (n : B.Cell b c hbc) :
    (H.toFunctor.obj m).obj (B.mul le_rfl hbc x n) ⟶
      (H.toFunctor.obj (B.mul hab le_rfl m x)).obj n :=
  (H.balance m x n).inv

@[reassoc]
theorem unbalance_naturality_left {m m' : B.Cell a b hab} (f : m ⟶ m') (x : B.Cell b b le_rfl)
    (n : B.Cell b c hbc) : (H.toFunctor.map f).app (B.mul le_rfl hbc x n) ≫ unbalance H m' x n =
      unbalance H m x n ≫ (H.toFunctor.map (B.mulRight hab le_rfl f x)).app n :=
  (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
    ((Iso.inv_comp_eq _).2 (H.balance_naturality_left f x n))).symm

@[reassoc]
theorem unbalance_naturality_middle (m : B.Cell a b hab) {x x' : B.Cell b b le_rfl} (f : x ⟶ x')
    (n : B.Cell b c hbc) : (H.toFunctor.obj m).map (B.mulRight le_rfl hbc f n) ≫
      unbalance H m x' n = unbalance H m x n ≫
        (H.toFunctor.map (B.mulLeft hab le_rfl m f)).app n :=
  (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
    ((Iso.inv_comp_eq _).2 (H.balance_naturality_middle m f n))).symm

@[reassoc]
theorem unbalance_naturality_right (m : B.Cell a b hab) (x : B.Cell b b le_rfl)
    {n n' : B.Cell b c hbc} (f : n ⟶ n') : (H.toFunctor.obj m).map (B.mulLeft le_rfl hbc x f) ≫
      unbalance H m x n' = unbalance H m x n ≫
        (H.toFunctor.obj (B.mul hab le_rfl m x)).map f :=
  (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
    ((Iso.inv_comp_eq _).2 (H.balance_naturality_right m x f))).symm

@[reassoc]
theorem unbalance_unbalance (m : B.Cell a b hab) (x y : B.Cell b b le_rfl) (n : B.Cell b c hbc) :
    unbalance H m x (B.mul le_rfl hbc y n) ≫ unbalance H (B.mul hab le_rfl m x) y n =
      (H.toFunctor.obj m).map (B.assoc le_rfl le_rfl hbc x y n).inv ≫
        unbalance H m (B.mul le_rfl le_rfl x y) n ≫
          (H.toFunctor.map (B.assoc hab le_rfl le_rfl m x y).inv).app n := by
  have h := congrArg Iso.inv (Iso.ext (H.pentagon m x y n) :
    H.balance m (x ⊗ y) n ≪≫ (H.toFunctor.obj m).mapIso (B.assoc le_rfl le_rfl hbc x y n) =
      (H.toFunctor.mapIso (B.assoc hab le_rfl le_rfl m x y).symm).app n ≪≫
        H.balance (B.mul hab le_rfl m x) y n ≪≫ H.balance m x (B.mul le_rfl hbc y n))
  have h' : (H.toFunctor.obj m).map (B.assoc le_rfl le_rfl hbc x y n).inv ≫
      unbalance H m (B.mul le_rfl le_rfl x y) n =
        (unbalance H m x (B.mul le_rfl hbc y n) ≫ unbalance H (B.mul hab le_rfl m x) y n) ≫
          (H.toFunctor.map (B.assoc hab le_rfl le_rfl m x y).hom).app n := h
  rw [reassoc_of% h', ← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]

/-- The values of a balanced functor are quotients of those at `u`. -/
def fold (m : B.Cell a b hab) (n : B.Cell b c hbc) :
    (H.toFunctor.obj u).obj (B.mul hba (hab.trans hbc) r (B.mul hab hbc m n)) ⟶
      (H.toFunctor.obj m).obj n :=
  (H.toFunctor.obj u).map (B.assoc hba hab hbc r m n).inv ≫
    unbalance H u (B.mul hba hab r m) n ≫ (H.toFunctor.map (act ε hab m)).app n

/-- It is natural in the first variable. -/
theorem fold_naturality_left {m m' : B.Cell a b hab} (f : m ⟶ m') (n : B.Cell b c hbc) :
    (H.toFunctor.obj u).map (B.mulLeft hba (hab.trans hbc) r (B.mulRight hab hbc f n)) ≫
        fold ε H m' n = fold ε H m n ≫ (H.toFunctor.map f).app n := by
  have h₁ : B.mulLeft hba (hab.trans hbc) r (B.mulRight hab hbc f n) ≫
      (B.assoc hba hab hbc r m' n).inv = (B.assoc hba hab hbc r m n).inv ≫
        B.mulRight (hba.trans hab) hbc (B.mulLeft hba hab r f) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (B.assoc_naturality_middle hba hab hbc r f n).symm
  have h₃ := congrArg (fun g => (H.toFunctor.map g).app n) (act_naturality ε hab f)
  simp only [Functor.map_comp, NatTrans.comp_app] at h₃
  rw [fold, fold, ← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc,
    unbalance_naturality_middle_assoc, h₃]
  simp only [Category.assoc]

/-- It is natural in the second variable. -/
theorem fold_naturality_right (m : B.Cell a b hab) {n n' : B.Cell b c hbc} (f : n ⟶ n') :
    (H.toFunctor.obj u).map (B.mulLeft hba (hab.trans hbc) r (B.mulLeft hab hbc m f)) ≫
        fold ε H m n' = fold ε H m n ≫ (H.toFunctor.obj m).map f := by
  have h₁ : B.mulLeft hba (hab.trans hbc) r (B.mulLeft hab hbc m f) ≫
      (B.assoc hba hab hbc r m n').inv = (B.assoc hba hab hbc r m n).inv ≫
        B.mulLeft (hba.trans hab) hbc (B.mul hba hab r m) f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (B.assoc_naturality_right hba hab hbc r m f).symm
  rw [fold, fold, ← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc,
    unbalance_naturality_right_assoc, NatTrans.naturality]
  simp only [Category.assoc]

/-- It is compatible with the balancing. -/
theorem fold_unbalance (m : B.Cell a b hab) (x : B.Cell b b le_rfl) (n : B.Cell b c hbc) :
    fold ε H m (B.mul le_rfl hbc x n) ≫ unbalance H m x n =
      (H.toFunctor.obj u).map (B.mulLeft hba (hab.trans hbc) r (B.assoc hab le_rfl hbc m x n).inv) ≫
        fold ε H (B.mul hab le_rfl m x) n := by
  have h₁ := congrArg (H.toFunctor.obj u).map (pentagon_inv hba hab le_rfl hbc r m x n)
  simp only [Functor.map_comp] at h₁
  rw [fold, fold, act_mul, Category.assoc, Category.assoc, unbalance_naturality_left,
    unbalance_unbalance_assoc, Functor.map_comp, Functor.map_comp, NatTrans.comp_app,
    NatTrans.comp_app, ← unbalance_naturality_middle_assoc, reassoc_of% h₁]

/-- It is an epimorphism. -/
theorem epi_fold [Epi ε] (m : B.Cell a b hab) (n : B.Cell b c hbc) : Epi (fold ε H m n) := by
  have := epi_act ε hab m
  have := (H.rightExactLinear_right n).preservesFiniteColimits
  have : Epi ((H.toFunctor.map (act ε hab m)).app n) :=
    inferInstanceAs (Epi ((H.toFunctor.flip.obj n).map (act ε hab m)))
  have : IsIso (unbalance H u (B.mul hba hab r m) n) := (H.balance _ _ _).isIso_inv
  unfold fold
  infer_instance

variable {H} in
/-- It is natural in the balanced functor. -/
theorem fold_comp {H' : BalancedFunctor k (B.Cell b b le_rfl) (B.Cell a b hab) (B.Cell b c hbc) L}
    (τ : H ⟶ H') (m : B.Cell a b hab) (n : B.Cell b c hbc) :
    fold ε H m n ≫ (τ.toNatTrans.app m).app n = (τ.toNatTrans.app u).app _ ≫ fold ε H' m n := by
  have h₁ : unbalance H u (B.mul hba hab r m) n ≫
      (τ.toNatTrans.app (B.mul hab (hba.trans hab) u (B.mul hba hab r m))).app n =
        (τ.toNatTrans.app u).app (B.mul (hba.trans hab) hbc (B.mul hba hab r m) n) ≫
          unbalance H' u (B.mul hba hab r m) n :=
    (Iso.inv_comp_eq _).2 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).2 (τ.comm u (B.mul hba hab r m) n))).symm
  have h₂ := congrArg (fun f => f.app n) (τ.toNatTrans.naturality (act ε hab m))
  simp only [NatTrans.comp_app] at h₂
  rw [fold, fold, Category.assoc, Category.assoc, h₂, reassoc_of% h₁, NatTrans.naturality_assoc]

/-- It is compatible with right exact functors. -/
theorem fold_postcompObj {L' : Type u₁} [Category.{v₁} L'] [Preadditive L'] [Linear k L']
    (G : RightExactLinearFunctor k L L') (m : B.Cell a b hab) (n : B.Cell b c hbc) :
    fold ε (H.postcompObj G) m n = G.obj.map (fold ε H m n) := by
  rw [fold, fold, Functor.map_comp, Functor.map_comp]
  rfl

/-- For the composition of cells it is the morphism of a composite. -/
theorem fold_balanced (m : B.Cell a b hab) (n : B.Cell b c hbc) :
    fold ε (B.balanced hab hbc) m n = act ε (hab.trans hbc) (B.mul hab hbc m n) :=
  (act_mul ε hab hbc m n).symm

/-- The values of a balanced functor at `u`, as a right exact functor of the composites. -/
def atComposite : RightExactLinearFunctor k (B.Cell a c (hab.trans hbc)) L :=
  ⟨(B.comp hba (hab.trans hbc)).obj r ⋙ H.toFunctor.obj u,
    (B.rightExactLinear_left _ _ r).comp (H.rightExactLinear_left u)⟩

/-- The values of a balanced functor as quotients of those at `u`, all together. -/
def foldTrans : (B.balanced hab hbc).postcompObj (atComposite (r := r) (u := u) H) ⟶ H where
  toNatTrans :=
    { app := fun m =>
        { app := fold ε H m
          naturality := fun _ _ f => fold_naturality_right ε H m f }
      naturality := fun _ _ f => NatTrans.ext (funext fun n => fold_naturality_left ε H f n) }
  comm m x n :=
    ((Iso.inv_comp_eq ((atComposite H).obj.mapIso (B.assoc hab le_rfl hbc m x n))).1
      ((Category.assoc _ _ _).symm.trans
        ((Iso.comp_inv_eq (H.balance m x n)).1 (fold_unbalance ε H m x n)).symm)).symm

end Fold

/-- **Composition over a point that another point is a quotient of is a relative tensor product.**
Let `b` be a point of a collage with a rigid category of endomorphisms, and let the unit of `a` be
a quotient of a composite `u · r` of cells from `a` to `b` and back.  Then the cells from `a` to `c`
are the relative tensor product, over the endomorphisms of `b`, of those from `a` to `b` and those
from `b` to `c`. -/
theorem isRelativeTensor_of_epi (hb : Nonempty (RigidCategory (B.Cell b b le_rfl))) [Epi ε]
    (hbc : b ≤ c) : (B.balanced hab hbc).IsRelativeTensor := by
  obtain ⟨_⟩ := hb
  obtain ⟨A, T, hT, m₀, n₀, hg⟩ := exists_isRelativeTensor_generator (k := k) (B.Cell b b le_rfl)
    (B.Cell a b hab) (B.Cell b c hbc) (B.rightExactLinear_left hab le_rfl)
    (B.rightExactLinear_right hab le_rfl) (B.rightExactLinear_left le_rfl hbc)
  let Q := B.Cell a c (hab.trans hbc)
  have := hT Q
  have := hT A.Obj
  let F : RightExactLinearFunctor k A.Obj Q := (T.postcomp Q).objPreimage (B.balanced hab hbc)
  let e : T.postcompObj F ≅ B.balanced hab hbc := (T.postcomp Q).objObjPreimageIso _
  let G : RightExactLinearFunctor k Q A.Obj := atComposite (r := r) (u := u) T
  let FG : RightExactLinearFunctor k A.Obj A.Obj := ⟨F.obj ⋙ G.obj, F.property.comp G.property⟩
  let one : RightExactLinearFunctor k A.Obj A.Obj :=
    ⟨𝟭 A.Obj, ⟨inferInstance, inferInstance, inferInstance⟩⟩
  let t : (T.postcomp A.Obj).obj FG ⟶ (T.postcomp A.Obj).obj one :=
    (BalancedFunctor.postcompFunctor G).map e.hom ≫ foldTrans ε T
  let θ : FG ⟶ one := (T.postcomp A.Obj).preimage t
  let E (m : B.Cell a b hab) (n : B.Cell b c hbc) :
      F.obj.obj ((T.toFunctor.obj m).obj n) ⟶ B.mul hab hbc m n := (e.hom.toNatTrans.app m).app n
  have hE (m n) : IsIso (E m n) := ⟨(e.inv.toNatTrans.app m).app n,
    congrArg (fun τ => (BalancedTransformation.toNatTrans τ |>.app m).app n) e.hom_inv_id,
    congrArg (fun τ => (BalancedTransformation.toNatTrans τ |>.app m).app n) e.inv_hom_id⟩
  have hθ (m n) : θ.hom.app ((T.toFunctor.obj m).obj n) = G.obj.map (E m n) ≫ fold ε T m n :=
    congrArg (fun τ => (BalancedTransformation.toNatTrans τ |>.app m).app n)
      ((T.postcomp A.Obj).map_preimage t)
  have hθ' (p) : Epi (θ.hom.app p) := by
    obtain ⟨i, s, hs⟩ := hg p
    have : Epi (θ.hom.app ((T.toFunctor.obj m₀).obj n₀)) := by
      have h₂ : Epi (G.obj.map (E m₀ n₀) ≫ fold ε T m₀ n₀) :=
        @epi_comp A.Obj _ _ _ _ (G.obj.map (E m₀ n₀)) inferInstance _ (epi_fold ε T m₀ n₀)
      exact (hθ m₀ n₀).symm ▸ h₂
    refine ⟨fun {Z} f f' h => hs f f' fun j => ?_⟩
    rw [← cancel_epi (θ.hom.app ((T.toFunctor.obj m₀).obj n₀))]
    have hj := θ.hom.naturality (s j)
    refine (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ f) hj.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm))).trans
        ((congrArg (· ≫ f') hj).trans (Category.assoc _ _ _)))
  let δ : G.obj ⋙ F.obj ⟶ 𝟭 Q :=
    { app := fun q => E u (B.mul hba (hab.trans hbc) r q) ≫ act ε (hab.trans hbc) q
      naturality := fun q q' f => by
        have h₁ := (e.hom.toNatTrans.app u).naturality (B.mulLeft hba (hab.trans hbc) r f)
        have h₂ := act_naturality ε (hab.trans hbc) f
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ act ε _ q') h₁).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
            (Category.assoc _ _ _).symm))) }
  have hδ (m n) : F.obj.map (fold ε T m n) ≫ E m n = δ.app (B.mul hab hbc m n) := by
    have h := fold_comp ε e.hom m n
    rw [fold_postcompObj, fold_balanced] at h
    exact h
  let FGF : RightExactLinearFunctor k A.Obj Q := ⟨FG.obj ⋙ F.obj, FG.property.comp F.property⟩
  let α : FGF ⟶ F := ObjectProperty.homMk (Functor.whiskerRight θ.hom F.obj)
  let β : FGF ⟶ F := ObjectProperty.homMk (Functor.whiskerLeft F.obj δ)
  have key : α = β := (T.postcomp Q).map_injective (BalancedFunctor.hom_ext (NatTrans.ext
    (funext fun m => NatTrans.ext (funext fun n => by
      have h : F.obj.map (θ.hom.app ((T.toFunctor.obj m).obj n)) =
          δ.app (F.obj.obj ((T.toFunctor.obj m).obj n)) := by
        have := hE m n
        rw [hθ, ← cancel_mono (E m n)]
        exact (congrArg (· ≫ E m n) (F.obj.map_comp _ _)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hδ m n)).trans (δ.naturality (E m n))))
      exact h))))
  obtain ⟨_, _, _⟩ := F.property
  have : F.obj.IsEquivalence := isEquivalence_of_epi θ.hom δ hθ' (fun q =>
    @epi_comp Q _ _ _ _ (E u _) inferInstance _ (epi_act ε (hab.trans hbc) q)) fun p =>
      congr_app (congrArg (fun τ => τ.hom) key) p
  intro L _ _ _
  have := T.postcompObj_postcomp_isEquivalence F L (hT L)
  refine Functor.isEquivalence_of_iso (F := (T.postcompObj F).postcomp L)
    (NatIso.ofComponents (fun K => (BalancedFunctor.postcompFunctor K).mapIso e) fun {K K'} f => ?_)
  exact BalancedFunctor.hom_ext (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n =>
    (f.hom.naturality _).symm)))

end TensorCat.Condensation
