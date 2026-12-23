import Canon.LanglandsStatement.TotalPushforward
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.Homology.ExtInterchange
import Canon.Lemmas.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.LanglandsStatement.DimensionPart

/-!
# Cup products on the total pushforward are multiplicative

The parts of a Yoneda product of classes of `O_X` are the products of the parts, as the projection
to the components of one dimension commutes with every class; so the cup product with a product is
the composite of the cup products.

## Main results

* `SatakeTheory.classOfDim_comp`: the parts of a product.
* `SatakeTheory.pointPushforwardCup_comp`: cup products of a product.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement TopologicalSpace Opposite

namespace SatakeTheory

section Identity

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]

/-- The identity functor induces the identity on classes. -/
theorem mapExactFunctor_id_of_injectives {A B : C} {n : ℕ} (a : Ext.{w} A B n) :
    a.mapExactFunctor (𝟭 C) = a := by
  induction n generalizing B with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective A B).2 a
    simp [Ext.mapExactFunctor_mk₀]
  | succ n ih =>
    obtain ⟨b, rfl⟩ := ExtExternal.exists_comp_extClass a
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, ih]
    rfl

/-- Natural endomorphisms of the identity commute with every class. -/
theorem comp_app_eq_app_comp (θ : 𝟭 C ⟶ 𝟭 C) {A B : C} {n : ℕ} (a : Ext.{w} A B n) :
    a.comp (Ext.mk₀ (θ.app B)) (add_zero n) = (Ext.mk₀ (θ.app A)).comp a (zero_add n) := by
  have h := ExtExternal.mapExactFunctor_naturality θ a
  rwa [mapExactFunctor_id_of_injectives] at h

end Identity

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

omit [CharZero k] in
/-- The retraction to a part followed by its inclusion is the projection. -/
theorem retraction_comp_ι (n : ℕ) :
    structureModuleRetraction X n ≫ sectionsSupportedInι (structureModule X) (dimensionLocus X n) =
      dimensionProjection X n :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ => rfl)

omit [CharZero k] in
/-- The inclusion of a part followed by the retraction is the identity. -/
theorem ι_comp_retraction (n : ℕ) :
    sectionsSupportedInι (structureModule X) (dimensionLocus X n) ≫
      structureModuleRetraction X n = 𝟙 _ := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun s => Subtype.ext ?_))
  let t : Γ(X.left, U.unop) := s.1
  change restrictSections X le_top (dimensionFunction X n) * t = t
  have hloc : ∀ x : U.unop, ∃ (V : X.left.Opens) (hV : V ≤ U.unop), x.1 ∈ V ∧
      restrictSections X hV (restrictSections X le_top (dimensionFunction X n) * t) =
        restrictSections X hV t := by
    rintro ⟨x, hx⟩
    by_cases hn : x ∈ dimensionLocus X n
    · refine ⟨U.unop ⊓ dimensionLocus X n, inf_le_left, ⟨hx, hn⟩, ?_⟩
      let := sectionsAlgebra X (U.unop ⊓ dimensionLocus X n)
      rw [map_mul, restrictSections_restrictSections,
        dimensionFunction_restrict X n inf_le_right, if_pos rfl, one_mul]
    · obtain ⟨V, hV, hxV, h0⟩ := s.2 x hx hn
      refine ⟨V, hV, hxV, ?_⟩
      rw [map_mul]
      have h0' : restrictSections X hV t = 0 := h0
      rw [h0', mul_zero]
  choose V hV hxV he using hloc
  exact X.left.sheaf.eq_of_locally_eq' V U.unop (fun x => homOfLE (hV x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) _ _ he

omit [CharZero k] in
/-- The part of a product is the product of the parts. -/
theorem classOfDim_comp {a b : ℕ} (c : Ext (structureModule X) (structureModule X) a)
    (c' : Ext (structureModule X) (structureModule X) b) (n : ℕ) :
    classOfDim X (c.comp c' (rfl : a + b = a + b)) n =
      (classOfDim X c n).comp (classOfDim X c' n) rfl := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  obtain ⟨θ, hθ⟩ := LanglandsSatake.exists_natTrans_app_structureModule (dimensionProjection X n)
  have hc : c'.comp (Ext.mk₀ (dimensionProjection X n)) (add_zero b) =
      (Ext.mk₀ (dimensionProjection X n)).comp c' (zero_add b) :=
    hθ ▸ comp_app_eq_app_comp θ c'
  have hp : (Ext.mk₀ (dimensionProjection X n)).comp
      (c'.comp (Ext.mk₀ (structureModuleRetraction X n)) (add_zero b)) (zero_add b) =
      c'.comp (Ext.mk₀ (structureModuleRetraction X n)) (add_zero b) := by
    rw [← Ext.comp_assoc_of_third_deg_zero, ← hc, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, ← retraction_comp_ι, Category.assoc, ι_comp_retraction, Category.comp_id]
  symm
  unfold classOfDim
  rw [Ext.comp_assoc _ _ _ (zero_add a) rfl (by omega),
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, retraction_comp_ι, hp,
    ← Ext.comp_assoc_of_third_deg_zero]

omit [CharZero k] [Smooth X.hom] in
/-- Composites of compositions with classes in integer degrees. -/
theorem cupInDegree_comp {a b : ℕ} {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (c : Ext O O a) (c' : Ext O O b) {i j l : ℤ} (h₁ : i + b = j) (h₂ : j + a = l)
    (h₃ : i + (a + b : ℕ) = l) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (y : IntExt O M i) :
    cupInDegree X c j l h₂ M (cupInDegree X c' i j h₁ M y) =
      cupInDegree X (c.comp c' (rfl : a + b = a + b)) i l h₃ M y := by
  funext m
  simp only [cupInDegree, LinearMap.pi_apply]
  split_ifs with ha hab hab
  all_goals simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply,
    LinearMap.pi_apply, LinearMap.zero_apply]
  · rw [dif_pos (show b ≤ m.1 - a by omega)]
    have key : ∀ (q q' : ℕ) (hq : (q : ℤ) = i) (hq' : (q' : ℤ) = i) (h : b + q = m.1 - a)
        (h' : a + (m.1 - a) = m.1) (h'' : a + b + q' = m.1),
        c.comp (c'.comp (y ⟨q, hq⟩) h) h' =
          (c.comp c' (rfl : a + b = a + b)).comp (y ⟨q', hq'⟩) h'' := by
      intro q q' hq hq' h h' h''
      obtain rfl : q = q' := by omega
      exact (Ext.comp_assoc c c' _ rfl h (by omega)).symm
    exact key (m.1 - a - b) (m.1 - (a + b)) (by have := m.2; omega) (by have := m.2; omega)
      (Nat.add_sub_of_le (by omega)) (Nat.add_sub_of_le ha) (Nat.add_sub_of_le hab)
  · rw [dif_neg (show ¬ b ≤ m.1 - a by omega)]
    simp [Ext.precompOfLinear]
  · omega

omit [CharZero k] [Smooth X.hom] in
/-- Composition with a class does not depend on how the target degree is written. -/
theorem cupInDegree_congr {a : ℕ} {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (c : Ext O O a) {i l l' : ℤ} (h : i + a = l) (h' : i + a = l')
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (y : IntExt O M i)
    (m : {m : ℕ // (m : ℤ) = l}) :
    cupInDegree X c i l h M y m = cupInDegree X c i l' h' M y ⟨m.1, by rw [m.2, ← h, h']⟩ := by
  obtain rfl : l = l' := h.symm.trans h'
  rfl

/-- The cup product on one summand. -/
theorem pointPushforwardCup_lof_apply {a : ℕ}
    (c : Ext (structureModule X) (structureModule X) a)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (e : ℤ)
    (x : (pointPushforward X e).obj M) :
    ((pointPushforwardCup X c).app M).hom
        (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x) =
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) (e + a)
        (fun n => cupInDegree X (classOfDim X c n) ((n : ℤ) + e) ((n : ℤ) + (e + a)) (by omega) M
          (x n)) :=
  Functor.integerSumShiftApp_lof _ _ M e x

/-- **Cup product with a Yoneda product is the composite of the cup products.** -/
theorem pointPushforwardCup_comp {a b : ℕ} (c : Ext (structureModule X) (structureModule X) a)
    (c' : Ext (structureModule X) (structureModule X) b) :
    pointPushforwardCup X c' ≫ pointPushforwardCup X c =
      pointPushforwardCup X (c.comp c' (rfl : a + b = a + b)) := by
  ext M : 2
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e => LinearMap.ext fun x => ?_)
  change ((pointPushforwardCup X c).app M).hom (((pointPushforwardCup X c').app M).hom
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x)) =
    ((pointPushforwardCup X (c.comp c' (rfl : a + b = a + b))).app M).hom
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x)
  refine ((congrArg ((pointPushforwardCup X c).app M).hom
    (pointPushforwardCup_lof_apply X c' M e x)).trans
    (pointPushforwardCup_lof_apply X c M (e + b) _)).trans (Eq.trans ?_
      (pointPushforwardCup_lof_apply X (c.comp c' (rfl : a + b = a + b)) M e x).symm)
  have hcast : ∀ (e₁ e₂ : ℤ) (he : e₁ = e₂) (y : (pointPushforward X e₁).obj M)
      (z : (pointPushforward X e₂).obj M),
      (∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = (n : ℤ) + e₁}),
        (y n) m = (z n) ⟨m.1, by rw [m.2, he]⟩) →
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e₁ y =
        DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e₂ z := by
    rintro e₁ _ rfl y z h
    exact congrArg _ (funext fun n => funext fun m => h n m)
  refine hcast (e + b + a) (e + (a + b : ℕ)) (by omega) _ _ fun n m => ?_
  beta_reduce
  rw [classOfDim_comp X c c' n]
  have h₁ : ((n : ℤ) + e) + (b : ℤ) = (n : ℤ) + (e + b) := by omega
  have h₂ : ((n : ℤ) + (e + b)) + (a : ℤ) = (n : ℤ) + (e + b + a) := by omega
  have h₃ : ((n : ℤ) + e) + ((a + b : ℕ) : ℤ) = (n : ℤ) + (e + b + a) := by push_cast; omega
  have h₄ : ((n : ℤ) + e) + ((a + b : ℕ) : ℤ) = (n : ℤ) + (e + ((a + b : ℕ) : ℤ)) := by omega
  exact (congrFun (cupInDegree_comp X (classOfDim X c n) (classOfDim X c' n) h₁ h₂ h₃ M (x n))
    m).trans (cupInDegree_congr X ((classOfDim X c n).comp (classOfDim X c' n) rfl) h₃ h₄ M (x n) m)

end SatakeTheory

end
