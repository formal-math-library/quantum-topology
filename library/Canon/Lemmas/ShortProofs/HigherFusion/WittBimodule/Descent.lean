import Canon.Lemmas.ShortProofs.HigherFusion.WittBimodule.Interchange

/-!
# Endomorphisms of a 1-morphism that commute with all exchanges descend

When `1_j` is a condensate of `y ⊗ x` and the identity of `x ⊗ y` one of the unit of `i`, a
2-morphism between values of the left action at `x` that commutes with all exchanges is the value
of one between endomorphisms of the unit of `j`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace ShortProofs.HigherFusion.WittBimodule

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι}

/-- Named objects on two labels. -/
abbrev two {α : Sort*} (a b : α) : Bool → α := fun t => cond t b a

variable (x : D.hom i j) (y : D.hom j i)

theorem two_right : ∀ t, D.tensor (two (D.unit i) (D.tensor x y) t) x =
    two x (D.tensor x (D.tensor y x)) t
  | false => D.unit_tensor x
  | true => D.tensor_assoc x y x

theorem two_left : ∀ t, D.tensor x (two (D.unit j) (D.tensor y x) t) =
    two x (D.tensor x (D.tensor y x)) t
  | false => D.tensor_unit x
  | true => rfl

/-- Tensoring with `x` on the right, between `1_i`, `x ⊗ y` and `x`, `x ⊗ (y ⊗ x)`. -/
abbrev alongRight : Along (D.hom i i) (D.hom i j) (two (D.unit i) (D.tensor x y))
    (two x (D.tensor x (D.tensor y x))) :=
  Along.ofFun (D.right x) _ _ (two_right D x y)

/-- Tensoring with `x` on the left, between `1_j`, `y ⊗ x` and `x`, `x ⊗ (y ⊗ x)`. -/
abbrev alongLeft : Along (D.hom j j) (D.hom i j) (two (D.unit j) (D.tensor y x))
    (two x (D.tensor x (D.tensor y x))) :=
  Along.ofFun (D.left x) _ _ (two_left D x y)

/-- Interchange with an endomorphism of `x` along tensoring on the right. -/
abbrev familyRight (v : x ⟶ x) : Family (alongRight D x y) :=
  interchangeRight D v _ _ (two_right D x y)

/-- Interchange with an endomorphism of `x` along tensoring on the left. -/
abbrev familyLeft (c : x ⟶ x) : Family (alongLeft D x y) :=
  interchangeLeft D c _ _ (two_left D x y)

theorem familyRight_endo (v : x ⟶ x) : (familyRight D x y v).endo false = v :=
  eq_of_heq ((castEnd_obj_heq _ _).trans
    (heq_obj (D.unit_tensor x) (D.unit_tensor x) (D.left_unit x x) v))

theorem familyLeft_endo (c : x ⟶ x) : (familyLeft D x y c).endo false = c :=
  eq_of_heq ((castEnd_obj_heq _ _).trans
    (heq_obj (D.tensor_unit x) (D.tensor_unit x) (D.right_unit x x) c))

theorem alongLeft_map : (alongLeft D x y).map false false = D.actLeft x :=
  congrArg ((D.left x).map _ _ ⋙ ·) (castHom_self _)

theorem alongRight_map : (alongRight D x y).map false false = D.actRight x :=
  congrArg ((D.right x).map _ _ ⋙ ·) (castHom_self _)

/-- A 2-functor carries a moved square to the moved value. -/
theorem map_castSquare_heq {B C : LinearTwoCat.{w, u} k} {f : B → C} (G : LinearTwoFun B C f)
    {a b a' b' : B} (ha : a = a') (hb : b = b') {p : a ⟶ a} {q : a ⟶ b} {r : b ⟶ b}
    (e : p ≫ q ≅ q ≫ r) {g : a' ⟶ b'} (hg : HEq q g) :
    HEq ((G.map a' b').map (castSquare ha hb e hg).hom) ((G.map a b).map e.hom) := by
  subst ha; subst hb; obtain rfl := eq_of_heq hg; rfl

variable {x y}

/-- Two 2-morphisms between values of the left action commute with all exchanges. -/
def IsCentral {b b' : D.EndUnit j} (η : (D.actLeft x).obj b ⟶ (D.actLeft x).obj b') : Prop :=
  ∀ c : x ⟶ x, LegsComm (D.swapLeft b c) (D.swapLeft b' c) η η

section Descent

variable {p : D.tensor x y ⟶ D.unit i} {q : D.unit i ⟶ D.tensor x y}
  (η₀ : 𝟙 (D.tensor x y) ⟶ p ≫ q) (θ₀ : p ≫ q ⟶ 𝟙 (D.tensor x y))
  {f : D.unit j ⟶ D.tensor y x} {g : D.tensor y x ⟶ D.unit j}
  (S₀ : 𝟙 (D.unit j) ⟶ f ≫ g) (R₀ : f ≫ g ⟶ 𝟙 (D.unit j))

/-- The 2-morphism between endomorphisms of the unit obtained by averaging. -/
def descend {b b' : D.EndUnit j} (η : (D.actLeft x).obj b ⟶ (D.actLeft x).obj b') : b ⟶ b' :=
  eqToHom (LinearGrayCat.CentralEnd.actLeft_unit_obj j b).symm ≫
    average (D.swapLeft b f) (D.swapLeft b' f)
      (eqToHom (D.actLeft_tensor y x b) ≫ ((D.left y).map x x).map η ≫
        eqToHom (D.actLeft_tensor y x b').symm) S₀ R₀ ≫
      eqToHom (LinearGrayCat.CentralEnd.actLeft_unit_obj j b')

variable {S₀ R₀}

/-- Averaging recovers a 2-morphism from its value. -/
theorem descend_map (h : S₀ ≫ R₀ = 𝟙 _) {b b' : D.EndUnit j} (θ : b ⟶ b') :
    descend D S₀ R₀ ((D.actLeft x).map θ) = θ := by
  have hl : LegsComm (D.swapLeft b f) (D.swapLeft b' f) ((D.actLeft (D.unit j)).map θ)
      (eqToHom (D.actLeft_tensor y x b) ≫ ((D.left y).map x x).map ((D.actLeft x).map θ) ≫
        eqToHom (D.actLeft_tensor y x b').symm) :=
    legsComm_of_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      ((actLeft_map_heq D x y θ).trans
        ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm) (legsComm_swapLeft D θ f)
  rw [descend, average_eq hl h]
  refine eq_of_heq ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_))
  exact (castEnd_map_heq _ _).trans
    (heq_functor_map (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) θ)

theorem map_descend (hq : η₀ ≫ θ₀ = 𝟙 _) (h : S₀ ≫ R₀ = 𝟙 _) {b b' : D.EndUnit j}
    {η : (D.actLeft x).obj b ⟶ (D.actLeft x).obj b'} (hη : IsCentral D η) :
    (D.actLeft x).map (descend D S₀ R₀ η) = η := by
  let PR := alongRight D x y
  let PL := alongLeft D x y
  let wt := D.tensor x (D.tensor y x)
  -- the 2-morphism at the middle object
  have hw : ∀ d : D.EndUnit j,
      (D.actLeft wt).obj d = (familyRight D x y ((D.actLeft x).obj d)).endo true := fun d => by
    refine eq_of_heq ((castEnd_obj_heq _ _).trans (HEq.trans ?_ (castEnd_obj_heq _ _).symm))
    refine HEq.trans ?_ (map_obj_heq (D.left (D.tensor x y)) (D.tensor_unit x) (D.tensor_unit x)
      (castEnd_obj_heq _ _).symm)
    have hx : D.tensor x (D.tensor y x) = D.tensor (D.tensor x y) x :=
      (D.tensor_assoc x y x).symm
    have hx' : D.tensor (D.tensor (D.tensor x y) x) (D.unit j) =
        D.tensor (D.tensor x y) (D.tensor x (D.unit j)) := D.tensor_assoc _ _ _
    refine HEq.trans ?_ (heq_obj hx'.symm hx'.symm
      (D.left_tensor (D.tensor x y) x (D.unit j) (D.unit j)) d).symm
    exact congr_arg_heq (fun w => ((D.left w).map _ _).obj d) hx
  let ν : (D.actLeft wt).obj b ⟶ (D.actLeft wt).obj b' :=
    eqToHom (hw b) ≫ (castEnd (two_right D x y true)).map
      (((D.left (D.tensor x y)).map x x).map η) ≫ eqToHom (hw b').symm
  have hν : HEq ν ((castEnd (two_right D x y true)).map
      (((D.left (D.tensor x y)).map x x).map η)) :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  -- the exchange at `q` commutes with the two 2-morphisms
  have hswap : ∀ d : D.EndUnit j, HEq
      ((familyRight D x y ((D.actLeft x).obj d)).iso (s := false) (t := true) q).hom
      (D.swapLeft d ((PR.map false true).obj q)).hom := fun d => by
    refine (castSquare_hom_heq _ _ _ _).trans (HEq.trans ?_ (castSquare_hom_heq _ _ _ _).symm)
    refine HEq.trans ?_ (interchange_inv_heq D (D.unit_tensor x) (D.tensor_assoc x y x) rfl rfl
      (castHom_obj_heq _ _ _).symm HEq.rfl)
    exact (interchange_inv_heq D rfl rfl (D.tensor_unit x).symm (D.tensor_unit x).symm HEq.rfl
      (castEnd_obj_heq _ _)).trans (middle_interchange_inv D x q d).symm
  have hlq : LegsComm (D.swapLeft b ((PR.map false true).obj q))
      (D.swapLeft b' ((PR.map false true).obj q)) η ν :=
    legsComm_of_heq (a₁ := x) (b₁ := wt) rfl rfl HEq.rfl
      (heq_of_eq (familyRight_endo D x y _)) (heq_of_eq (familyRight_endo D x y _))
      (heq_of_eq (hw b).symm) (heq_of_eq (hw b').symm) (hswap b) (hswap b')
      ((castEnd_map_heq _ _).trans (heq_functor_map (D.unit_tensor x) (D.unit_tensor x)
        (D.left_unit x x) η)) hν.symm
      (legsComm_interchangeRight D η _ _ (two_right D x y) (s := false) (t := true) q)
  -- the exchange at the condensation commutes with them
  let F : x ⟶ wt := (PL.map false true).obj f
  let G : wt ⟶ x := (PL.map true false).obj g
  let P' : wt ⟶ x := (PR.map true false).obj p
  let r : P' ≫ (PR.map false true).obj q ⟶ 𝟙 wt := PR.mapCounit (s := true) (t := false) θ₀
  have hr : PR.mapUnit (s := true) (t := false) η₀ ≫ r = 𝟙 _ := PR.mapUnit_mapCounit hq
  have : IsSplitEpi r := IsSplitEpi.mk' ⟨_, hr⟩
  let π : (F ≫ P') ≫ (PR.map false true).obj q ⟶ F :=
    (α_ _ _ _).hom ≫ F ◁ r ≫ (ρ_ F).hom
  have hc : ∀ d : D.EndUnit j, SquareComm
      (pasteNat (D.swapLeft d (F ≫ P')) (D.swapLeft d ((PR.map false true).obj q)))
      (D.swapLeft d F) π π := fun d => by
    rw [(swapLeft_laws D d).2]; exact (swapLeft_laws D d).1 π
  have hlF : LegsComm (D.swapLeft b F) (D.swapLeft b' F) η ν :=
    Retract.legsComm_of_squareComm (hc b) (hc b')
      (sqPaste2_legs (hη _) hlq)
  -- compare the averages
  have hS : (PL.mapUnit (s := false) (t := true) S₀) ≫
      PL.mapCounit (s := false) (t := true) R₀ = 𝟙 _ := PL.mapUnit_mapCounit h
  refine eq_of_heq (HEq.trans ?_ (heq_of_eq (average_eq hlF hS)))
  refine ((congr_arg_heq (fun F => F.map (descend D S₀ R₀ η)) (alongLeft_map D x y)).symm).trans
    ?_
  have h1 : ∀ d : D.EndUnit j, (PL.map false false).obj ((D.actLeft (D.unit j)).obj d) =
      (D.actLeft x).obj d := fun d => by
    rw [LinearGrayCat.CentralEnd.actLeft_unit_obj]
    exact congrArg (fun F => F.obj d) (alongLeft_map D x y)
  have h2 : ∀ d : D.EndUnit j, (PL.map true true).obj ((D.actLeft (D.tensor y x)).obj d) =
      (D.actLeft wt).obj d := fun d => by
    refine eq_of_heq (HEq.trans (castHom_obj_heq (two_left D x y true) (two_left D x y true)
      (((D.left x).map _ _).obj ((D.actLeft (D.tensor y x)).obj d))) ?_)
    refine HEq.trans ?_ (castEnd_obj_heq _ _).symm
    refine (map_obj_heq (D.left x) (D.tensor_unit _).symm (D.tensor_unit _).symm
      (castEnd_obj_heq _ _)).trans ?_
    exact heq_obj (D.tensor_assoc x (D.tensor y x) (D.unit j)).symm
      (D.tensor_assoc x (D.tensor y x) (D.unit j)).symm
      (D.left_tensor x (D.tensor y x) (D.unit j) (D.unit j)) d
  have h3 : ∀ d : D.EndUnit j, HEq (PL.mapSquare (s := false) (t := true) (D.swapLeft d f)).hom
      (D.swapLeft d F).hom :=
    fun d => by
      unfold Along.mapSquare
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
      refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
      refine HEq.trans (castHom_map_heq (two_left D x y false) (two_left D x y true)
        (((D.left x).map _ _).map (D.swapLeft d f).hom)) ?_
      refine (map_castSquare_heq (D.left x) _ _ _ _).trans ?_
      refine (left_interchange_inv D x f d).trans ?_
      refine HEq.trans ?_ (castSquare_hom_heq _ _ _ _).symm
      exact interchange_inv_heq D (two_left D x y false) (two_left D x y true) rfl rfl
        (castHom_obj_heq _ _ _).symm HEq.rfl
  simp only [descend, Functor.map_comp, eqToHom_map]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  refine (heq_of_eq (PL.map_average _ _ _ _ _)).trans
    (average_congr rfl rfl (h1 b) (h1 b') (h2 b) (h2 b') (h3 b) (h3 b') ?_ HEq.rfl HEq.rfl)
  refine HEq.trans ?_ hν.symm
  refine HEq.trans (castHom_map_heq (two_left D x y true) (two_left D x y true)
    (((D.left x).map _ _).map (eqToHom (D.actLeft_tensor y x b) ≫
      ((D.left y).map x x).map η ≫ eqToHom (D.actLeft_tensor y x b').symm))) ?_
  simp only [Functor.map_comp, eqToHom_map]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  refine HEq.trans ?_ (castEnd_map_heq _ _).symm
  exact heq_functor_map (D.tensor_assoc x y x).symm (D.tensor_assoc x y x).symm
    (D.left_tensor x y x x) η

end Descent

end ShortProofs.HigherFusion.WittBimodule
