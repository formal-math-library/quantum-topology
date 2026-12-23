import Canon.Models.SingularCohomologyAdditive
import Canon.Models.SingularCohomologyHomotopy
import Canon.Models.SingularCohomologyPoint
import Canon.Models.SingularCohomologySequence
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.FiberBundle.Constructions

open CategoryTheory Opposite Bundle TopPair

noncomputable section

namespace ThomLine

/-- The coefficient ring `ℤ/2`. -/
abbrev R : Type := ULift (ZMod 2)

/-- Mod 2 singular cohomology `Hⁿ(−, −; ℤ/2)` as a functor on pairs. -/
abbrev H (n : ℤ) : TopPair.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  SingularCohomology.cohomology R (ModuleCat.of R R) n

/-- The one-point space. -/
abbrev pt : TopCat.{0} := TopCat.of PUnit

/-- The total space `E` of the trivial line bundle over a point. -/
abbrev E : TopCat.{0} := TopCat.of (TotalSpace ℝ (Trivial PUnit ℝ))

/-- The pair `(E, E₀)`, `E₀` the non-zero vectors. -/
abbrev P : TopPair.{0} := TopPair.ofSubset (X := E) {x | x.2 ≠ 0}

/-- The family of two points indexed by `ULift Bool`. -/
abbrev Xpt : ULift.{0} Bool → TopCat.{0} := fun _ => TopCat.of PUnit

/-- The two-point space `∗ ⊔ ∗`. -/
abbrev two : TopCat.{0} := TopCat.of (Σ i, Xpt i)

/-- The fibre coordinate `E → ℝ` is continuous. -/
theorem continuous_coord : Continuous fun x : TotalSpace ℝ (Trivial PUnit ℝ) => (x.2 : ℝ) :=
  continuous_snd.comp (Trivial.isInducing_toProd PUnit ℝ).continuous

/-- A map into `E` is continuous when its fibre coordinate is. -/
theorem continuous_to_E {Z : Type} [TopologicalSpace Z] {f : Z → ℝ} (hf : Continuous f) :
    Continuous fun z => (⟨PUnit.unit, f z⟩ : TotalSpace ℝ (Trivial PUnit ℝ)) :=
  (Trivial.isInducing_toProd PUnit ℝ).continuous_iff.2 (continuous_const.prodMk hf)

/-- The map `E → ∗`. -/
def p : E ⟶ pt := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

/-- The zero section `∗ → E`. -/
def s : pt ⟶ E := TopCat.ofHom ⟨fun _ => ⟨PUnit.unit, 0⟩, continuous_to_E continuous_const⟩

/-- The map `∗ ⊔ ∗ → ∗`. -/
def q : two ⟶ pt := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

/-- The sign map `E₀ → ∗ ⊔ ∗`, `true` on the positive half line. -/
def e : P.snd ⟶ two := TopCat.ofHom ⟨fun x => ⟨⟨decide (0 < (x.1.2 : ℝ))⟩, PUnit.unit⟩, by
  rw [continuous_discrete_rng]
  rintro ⟨⟨b⟩, ⟨⟩⟩
  have hc : Continuous fun x : P.snd => (x.1.2 : ℝ) := continuous_coord.comp continuous_subtype_val
  have key : ∀ s t : Set P.snd, IsOpen t → s = t → IsOpen s := fun s t ht h => h ▸ ht
  have key' : ∀ x : P.snd, (x.1.2 : ℝ) < 0 ∨ 0 < (x.1.2 : ℝ) := fun x => lt_or_gt_of_ne x.2
  cases b
  · refine key _ _ (isOpen_lt hc (continuous_const (y := (0 : ℝ)))) (Set.ext fun x => ?_)
    rcases key' x with h | h
    · simp [not_lt.2 h.le]
      exact h
    · simp [h]
      exact h.not_gt
  · refine key _ _ (isOpen_lt (continuous_const (y := (0 : ℝ))) hc) (Set.ext fun x => ?_)
    rcases key' x with h | h
    · simp [h.not_gt]
      exact h.not_gt
    · simp [h]
      exact h⟩

/-- The map `∗ ⊔ ∗ → E₀` onto `{1, −1}`. -/
def s₂ : two ⟶ P.snd := TopCat.ofHom ⟨fun b => ⟨⟨PUnit.unit, if b.1.down then 1 else -1⟩, by
  show (if b.1.down then (1 : ℝ) else -1) ≠ 0
  split_ifs <;> norm_num⟩, continuous_of_discreteTopology⟩

/-- Homotopic maps of spaces induce the same map in mod 2 cohomology. -/
theorem map_eq_of_homotopic (n : ℤ) {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) :
    (H n).map (incl.map f).op = (H n).map (incl.map g).op := by
  obtain ⟨F⟩ := h
  exact SingularCohomology.homotopy R (ModuleCat.of R R) n
    ⟨⟨F, TopCat.Homotopy.refl (TopPair.Hom.snd (incl.map f)), by
      ext p
      exact PEmpty.elim p.1⟩⟩

/-- `f* ∘ g* = id` when `f ≫ g` (the map `g ∘ f`) is homotopic to the identity. -/
theorem map_map_of_homotopic (n : ℤ) {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : ContinuousMap.Homotopic (f ≫ g).hom (TopCat.Hom.hom (𝟙 X)))
    (a : (H n).obj (op (incl.obj X))) :
    ((H n).map (incl.map f).op).hom (((H n).map (incl.map g).op).hom a) = a := by
  have h' := ConcreteCategory.congr_hom (map_eq_of_homotopic n h) a
  rw [Functor.map_comp, op_comp, Functor.map_comp, CategoryTheory.Functor.map_id, op_id,
    CategoryTheory.Functor.map_id] at h'
  exact h'

/-- A homotopy equivalence induces a bijection in mod 2 cohomology. -/
theorem bijective_of_homotopic (n : ℤ) {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : ContinuousMap.Homotopic (f ≫ g).hom (TopCat.Hom.hom (𝟙 X)))
    (h₂ : ContinuousMap.Homotopic (g ≫ f).hom (TopCat.Hom.hom (𝟙 Y))) :
    Function.Bijective ((H n).map (incl.map f).op).hom :=
  ⟨Function.LeftInverse.injective (g := ((H n).map (incl.map g).op).hom)
      (map_map_of_homotopic n g f h₂),
    Function.RightInverse.surjective (map_map_of_homotopic n f g h₁)⟩

/-- `s ∘ p` is homotopic to the identity of `E`, by scaling. -/
theorem homotopic_sp : ContinuousMap.Homotopic (p ≫ s).hom (TopCat.Hom.hom (𝟙 E)) :=
  ⟨{ toFun := fun x => ⟨PUnit.unit, (x.1 : ℝ) * x.2.2⟩
     continuous_toFun := continuous_to_E
       ((continuous_subtype_val.comp continuous_fst).mul (continuous_coord.comp continuous_snd))
     map_zero_left := fun x => by
       show (⟨PUnit.unit, ((0 : unitInterval) : ℝ) * x.2⟩ : TotalSpace ℝ (Trivial PUnit ℝ)) =
         ⟨PUnit.unit, 0⟩
       rw [Set.Icc.coe_zero, zero_mul]
     map_one_left := fun x => by
       show (⟨PUnit.unit, ((1 : unitInterval) : ℝ) * x.2⟩ : TotalSpace ℝ (Trivial PUnit ℝ)) = x
       rw [Set.Icc.coe_one, one_mul] }⟩

/-- `(1 − t)·σ + t·x` stays non-zero for `x ≠ 0`, `σ` the sign of `x`, `t ∈ [0, 1]`. -/
theorem ne_zero_path (t : unitInterval) (x : ℝ) (hx : x ≠ 0) :
    (1 - (t : ℝ)) * (if decide (0 < x) then 1 else -1) + (t : ℝ) * x ≠ 0 := by
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  rcases lt_or_gt_of_ne hx with h | h
  · have hd : decide (0 < x) = false := decide_eq_false (not_lt.2 h.le)
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    rcases lt_or_ge (t : ℝ) 1 with ht | ht
    · nlinarith [mul_nonneg h0 (neg_nonneg.2 h.le)]
    · nlinarith [mul_pos (by linarith : (0 : ℝ) < t) (neg_pos.2 h)]
  · have hd : decide (0 < x) = true := decide_eq_true h
    simp only [hd, ↓reduceIte]
    rcases lt_or_ge (t : ℝ) 1 with ht | ht
    · nlinarith [mul_nonneg h0 h.le]
    · nlinarith [mul_pos (by linarith : (0 : ℝ) < t) h]

/-- `s₂ ∘ e` is homotopic to the identity of `E₀`. -/
theorem homotopic_es : ContinuousMap.Homotopic (e ≫ s₂).hom (TopCat.Hom.hom (𝟙 P.snd)) :=
  ⟨{ toFun := fun y => ⟨⟨PUnit.unit, (1 - (y.1 : ℝ)) *
        (if decide (0 < (y.2.1.2 : ℝ)) then 1 else -1) + (y.1 : ℝ) * y.2.1.2⟩,
        ne_zero_path y.1 _ y.2.2⟩
     continuous_toFun := by
       refine Continuous.subtype_mk (continuous_to_E ?_) _
       have ht : Continuous fun y : unitInterval × P.snd => (y.1 : ℝ) :=
         continuous_subtype_val.comp continuous_fst
       have hx : Continuous fun y : unitInterval × P.snd => (y.2.1.2 : ℝ) :=
         continuous_coord.comp (continuous_subtype_val.comp continuous_snd)
       have hσ : Continuous fun y : unitInterval × P.snd =>
           ((s₂ (e y.2)).1.2 : ℝ) :=
         continuous_coord.comp (continuous_subtype_val.comp
           ((s₂.hom.continuous.comp e.hom.continuous).comp continuous_snd))
       exact ((continuous_const.sub ht).mul hσ).add (ht.mul hx)
     map_zero_left := fun y => by
       apply Subtype.ext
       show (⟨PUnit.unit, (1 - ((0 : unitInterval) : ℝ)) *
         (if decide (0 < (y.1.2 : ℝ)) then 1 else -1) + ((0 : unitInterval) : ℝ) * y.1.2⟩ :
           TotalSpace ℝ (Trivial PUnit ℝ)) =
             ⟨PUnit.unit, if decide (0 < (y.1.2 : ℝ)) then 1 else -1⟩
       rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
     map_one_left := fun y => by
       apply Subtype.ext
       show (⟨PUnit.unit, (1 - ((1 : unitInterval) : ℝ)) *
         (if decide (0 < (y.1.2 : ℝ)) then 1 else -1) + ((1 : unitInterval) : ℝ) * y.1.2⟩ :
           TotalSpace ℝ (Trivial PUnit ℝ)) = y.1
       rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add] }⟩

/-- `e ∘ s₂` is the identity of `∗ ⊔ ∗`. -/
theorem s₂_comp_e : s₂ ≫ e = 𝟙 two := by
  refine TopCat.hom_ext (ContinuousMap.ext ?_)
  rintro ⟨⟨b⟩, ⟨⟩⟩
  cases b
  · show (⟨⟨decide (0 < (-1 : ℝ))⟩, PUnit.unit⟩ : Σ i, Xpt i) = ⟨⟨false⟩, PUnit.unit⟩
    simp
  · show (⟨⟨decide (0 < (1 : ℝ))⟩, PUnit.unit⟩ : Σ i, Xpt i) = ⟨⟨true⟩, PUnit.unit⟩
    simp

/-- `p*` is bijective: `E` is contractible. -/
theorem p_bijective (n : ℤ) : Function.Bijective ((H n).map (incl.map p).op).hom :=
  bijective_of_homotopic n p s homotopic_sp (ContinuousMap.Homotopic.refl _)

/-- `e*` is bijective: `E₀` is homotopy equivalent to two points. -/
theorem e_bijective (n : ℤ) : Function.Bijective ((H n).map (incl.map e).op).hom :=
  bijective_of_homotopic n e s₂ homotopic_es (by rw [s₂_comp_e])

/-- The two components `H(∗ ⊔ ∗) → H(∗)`. -/
abbrev comp (n : ℤ) (i : ULift.{0} Bool) : (H n).obj (op (incl.obj two)) →+
    (H n).obj (op (incl.obj pt)) :=
  ((H n).map (incl.map (TopCat.sigmaι.{0, 0} Xpt i)).op).hom

/-- `Hⁿ(∗) = 0` for `n ≠ 0`. -/
theorem pt_eq_zero {n : ℤ} (hn : n ≠ 0) (a : (H n).obj (op (incl.obj pt))) : a = 0 :=
  @Subsingleton.elim _ (SingularCohomology.subsingleton_coeff R (ModuleCat.of R R) n hn) _ _

/-- `Hⁿ(E) = 0` for `n ≠ 0`. -/
theorem E_eq_zero {n : ℤ} (hn : n ≠ 0) (a : (H n).obj (op (incl.obj E))) : a = 0 := by
  obtain ⟨b, rfl⟩ := (p_bijective n).2 a
  rw [pt_eq_zero hn b, map_zero]

/-- `Hⁿ(∗ ⊔ ∗) = 0` for `n ≠ 0`. -/
theorem two_eq_zero {n : ℤ} (hn : n ≠ 0) (a : (H n).obj (op (incl.obj two))) : a = 0 :=
  (SingularCohomology.additive Xpt R (ModuleCat.of R R) n).1
    (funext fun _ => (pt_eq_zero hn _).trans (pt_eq_zero hn _).symm)

/-- `Hⁿ(E₀) = 0` for `n ≠ 0`. -/
theorem E₀_eq_zero {n : ℤ} (hn : n ≠ 0) (a : (H n).obj (op (incl.obj P.snd))) : a = 0 := by
  obtain ⟨b, rfl⟩ := (e_bijective n).2 a
  rw [two_eq_zero hn b, map_zero]

/-- Both components of `q*c` are `c`. -/
theorem comp_q (n : ℤ) (i : ULift.{0} Bool) (c : (H n).obj (op (incl.obj pt))) :
    comp n i (((H n).map (incl.map q).op).hom c) = c := by
  have h : (H n).map (incl.map (TopCat.sigmaι.{0, 0} Xpt i ≫ q)).op =
      (H n).map (incl.map (𝟙 pt)).op := by
    rw [show TopCat.sigmaι.{0, 0} Xpt i ≫ q = 𝟙 pt from rfl]
  rw [Functor.map_comp, op_comp, Functor.map_comp, CategoryTheory.Functor.map_id, op_id,
    CategoryTheory.Functor.map_id] at h
  exact ConcreteCategory.congr_hom h c

/-- `i* p* = e* q*`, `i : E₀ → E`. -/
theorem i_p (n : ℤ) (c : (H n).obj (op (incl.obj pt))) :
    ((H n).map (incl.map P.map).op).hom (((H n).map (incl.map p).op).hom c) =
      ((H n).map (incl.map e).op).hom (((H n).map (incl.map q).op).hom c) := by
  have h : (H n).map (incl.map p).op ≫ (H n).map (incl.map P.map).op =
      (H n).map (incl.map q).op ≫ (H n).map (incl.map e).op := by
    have h0 : (incl.map p).op ≫ (incl.map P.map).op = (incl.map q).op ≫ (incl.map e).op := rfl
    exact ((H n).map_comp _ _).symm.trans ((congrArg (H n).map h0).trans ((H n).map_comp _ _))
  exact ConcreteCategory.congr_hom h c

/-- A class of `H⁰(∗ ⊔ ∗)` with equal components is `q*c`. -/
theorem eq_q_of_comp_eq (y : (H 0).obj (op (incl.obj two)))
    (hy : comp 0 ⟨true⟩ y = comp 0 ⟨false⟩ y) :
    y = ((H 0).map (incl.map q).op).hom (comp 0 ⟨true⟩ y) := by
  refine (SingularCohomology.additive Xpt R (ModuleCat.of R R) 0).1 (funext fun i => ?_)
  show comp 0 i y = comp 0 i _
  rw [comp_q]
  obtain ⟨_ | _⟩ := i
  · exact hy.symm
  · rfl

/-- `y ↦ δ(e*y) : H⁰(∗ ⊔ ∗) → H¹(E, E₀)`. -/
abbrev de : (H 0).obj (op (incl.obj two)) →+ (H 1).obj (op P) :=
  ((SingularCohomology.δ R (ModuleCat.of R R) 0).app (op P)).hom.comp
    ((H 0).map (incl.map e).op).hom

/-- The connecting map kills `e*y` exactly when the two components of `y` agree. -/
theorem δ_e_eq_zero_iff (y : (H 0).obj (op (incl.obj two))) :
    de y = 0 ↔ comp 0 ⟨true⟩ y = comp 0 ⟨false⟩ y := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (SingularCohomology.exact_mid R (ModuleCat.of R R) 0 P _).1 h
    obtain ⟨c, rfl⟩ := (p_bijective 0).2 b
    have hb' := (e_bijective 0).1 ((hb.symm.trans (i_p 0 c)).symm)
    rw [← hb', comp_q, comp_q]
  · intro h
    rw [eq_q_of_comp_eq y h]
    exact (congrArg ((SingularCohomology.δ R (ModuleCat.of R R) 0).app (op P)).hom
      (i_p 0 _).symm).trans ((SingularCohomology.exact_mid R (ModuleCat.of R R) 0 P _).2 ⟨_, rfl⟩)

/-- In a group with two elements, `x ≠ y` and `z ≠ 0` give `x − z = y`. -/
theorem sub_eq_of_ne (x y z : (H 0).obj (op (incl.obj pt))) (hxy : x ≠ y) (hz : z ≠ 0) :
    x - z = y := by
  let c := SingularCohomology.coeffEquiv R (ModuleCat.of R R)
  apply c.injective
  rw [map_sub]
  have hxy' : c x ≠ c y := fun h => hxy (c.injective h)
  have hz' : c z ≠ 0 := fun h => hz (c.injective (h.trans c.map_zero.symm))
  generalize c x = a at hxy' ⊢
  generalize c y = b at hxy' ⊢
  generalize c z = d at hz' ⊢
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨d⟩ := d
  revert a b d
  decide

/-- A non-zero class of `H⁰(∗; ℤ/2)`. -/
theorem exists_pt_ne_zero : ∃ z : (H 0).obj (op (incl.obj pt)), z ≠ 0 :=
  ⟨(SingularCohomology.coeffEquiv R (ModuleCat.of R R)).symm ⟨1⟩, fun h => by
    have := congrArg (SingularCohomology.coeffEquiv R (ModuleCat.of R R)) h
    rw [AddEquiv.apply_symm_apply, map_zero] at this
    exact absurd (congrArg ULift.down this) (by decide)⟩

/-- A class of `H⁰(∗ ⊔ ∗)` with components `z ≠ 0` and `0`. -/
theorem exists_y₀ : ∃ y : (H 0).obj (op (incl.obj two)),
    comp 0 ⟨true⟩ y ≠ 0 ∧ comp 0 ⟨false⟩ y = 0 := by
  obtain ⟨z, hz⟩ := exists_pt_ne_zero
  obtain ⟨y, hy⟩ := (SingularCohomology.additive Xpt R (ModuleCat.of R R) 0).2
    fun i => if i.down then z else 0
  exact ⟨y, (congrFun hy ⟨true⟩).trans_ne hz, congrFun hy ⟨false⟩⟩

/-- `H¹(E, E₀; ℤ/2)` has a non-zero class `u` and every class is `0` or `u`. -/
theorem exists_u : ∃ u : (H 1).obj (op P), u ≠ 0 ∧ ∀ v : (H 1).obj (op P), v = 0 ∨ v = u := by
  obtain ⟨y₀, h₁, h₂⟩ := exists_y₀
  refine ⟨de y₀, fun h => h₁ ?_, fun v => ?_⟩
  · rw [(δ_e_eq_zero_iff y₀).1 h, h₂]
  · obtain ⟨a, rfl⟩ := (SingularCohomology.exact_right R (ModuleCat.of R R) 0 P v).1
      (E_eq_zero one_ne_zero _)
    obtain ⟨y, rfl⟩ := (e_bijective 0).2 a
    show de y = 0 ∨ de y = de y₀
    by_cases hy : comp 0 ⟨true⟩ y = comp 0 ⟨false⟩ y
    · exact Or.inl ((δ_e_eq_zero_iff y).2 hy)
    · refine Or.inr (sub_eq_zero.1 ?_)
      rw [← map_sub, δ_e_eq_zero_iff, map_sub, map_sub, h₂, sub_zero]
      exact sub_eq_of_ne _ _ _ hy h₁

/-- `H⁰(E) → H⁰(E₀)` is injective. -/
theorem i_injective (b : (H 0).obj (op (incl.obj E)))
    (hb : ((H 0).map (incl.map P.map).op).hom b = 0) : b = 0 := by
  obtain ⟨c, rfl⟩ := (p_bijective 0).2 b
  rw [i_p] at hb
  have hq := (e_bijective 0).1 (hb.trans (map_zero _).symm)
  have hc : c = 0 := by
    rw [← comp_q 0 ⟨true⟩ c, hq, map_zero]
  rw [hc, map_zero]

/-- `Hⁿ(E, E₀; ℤ/2) = 0` for `n ≠ 1`. -/
theorem P_eq_zero {n : ℤ} (hn : n ≠ 1) (w : (H n).obj (op P)) : w = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m ≠ 0 := fun h => hn (by rw [h]; rfl)
  have hj : ((H (m + 1)).map (j P).op).hom w = 0 := by
    by_cases hm' : m = -1
    · subst hm'
      exact i_injective _ ((SingularCohomology.exact_left R (ModuleCat.of R R) 0 P _).2
        ⟨w, rfl⟩)
    · exact E_eq_zero (by omega) _
  obtain ⟨a, rfl⟩ := (SingularCohomology.exact_right R (ModuleCat.of R R) m P w).1 hj
  exact (congrArg _ (E₀_eq_zero hm a)).trans (map_zero _)

/-- An additive map `H⁰(∗) → H¹(E, E₀)` that is non-zero at some class is bijective. -/
theorem bijective_zero (f : (H 0).obj (op (incl.obj pt)) →+ (H 1).obj (op P))
    (x : (H 0).obj (op (incl.obj pt))) (hx : f x ≠ 0) : Function.Bijective f := by
  obtain ⟨u, hu, hv⟩ := exists_u
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  refine ⟨fun a b hab => by_contra fun hne => hx ?_, fun v => ?_⟩
  · rw [← sub_eq_of_ne a b x hne hx0, map_sub] at hab
    exact sub_eq_self.1 hab.symm
  · rcases hv v with rfl | rfl
    · exact ⟨0, map_zero f⟩
    · exact ⟨x, (hv (f x)).resolve_left hx⟩

/-- Every additive map `Hᵏ(∗) → Hᵏ⁺¹(E, E₀)`, `k ≠ 0`, is bijective: both groups are `0`. -/
theorem bijective_ne_zero {k : ℤ} (hk : k ≠ 0)
    (f : (H k).obj (op (incl.obj pt)) →+ (H (k + 1)).obj (op P)) : Function.Bijective f :=
  ⟨fun a b _ => (pt_eq_zero hk a).trans (pt_eq_zero hk b).symm,
    fun v => ⟨0, (map_zero f).trans (P_eq_zero (by omega) v).symm⟩⟩

end ThomLine

end
