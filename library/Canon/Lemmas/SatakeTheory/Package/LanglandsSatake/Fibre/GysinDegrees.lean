import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp

/-!
# Gysin families in their own degree

Let endomorphisms `q e n` of the identity functor be the projections to the parts of an orthogonal
decomposition, `q e n` to the part numbered `n - e`.  A family of classes has degree `e` when its
class of `Ext` degree `n` is fixed by `q e n`.  Classes after a family whose parts have one degree
each are projected as the classes are; and a family of degree `e` which is `γ`, of this degree on a
part, followed by classes is `γ` followed by one map, because classes of positive degree raise the
degree.

## Main definitions

* `LanglandsSatake.IsDegreeParts`, `LanglandsSatake.degreeComponent`, `LanglandsSatake.HasDegree`

## Main results

* `LanglandsSatake.degreeComponent_gradedComp_gradedMap`
* `LanglandsSatake.exists_eq_gradedPost_map_of_hasDegree`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Parts

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The endomorphisms `q e n` of the identity functor are the projections to orthogonal parts,
`q e n` to the part numbered `n - e`. -/
def IsDegreeParts (q : ℤ → ℕ → (𝟭 C ⟶ 𝟭 C)) : Prop :=
  ∀ (e e' : ℤ) (n n' : ℕ), ((n : ℤ) - e = n' - e' → q e n ≫ q e' n' = q e n) ∧
    ((n : ℤ) - e ≠ n' - e' → q e n ≫ q e' n' = 0)

/-- Finitely many parts of an object add up to the identity. -/
def HasFiniteParts (q : ℤ → ℕ → (𝟭 C ⟶ 𝟭 C)) (A : C) : Prop :=
  ∃ S : Finset ℕ, ∑ m ∈ S, (q (-(m : ℤ)) 0).app A = 𝟙 A

variable [HasExt.{w} C] {q : ℤ → ℕ → (𝟭 C ⟶ 𝟭 C)} {e : ℤ} {A A' M N : C}

variable (q e) in
/-- The component of degree `e` of a family of classes. -/
def degreeComponent (x : ∀ n, Ext A M n) (n : ℕ) : Ext A M n :=
  (x n).comp (Ext.mk₀ ((q e n).app M)) (add_zero n)

variable (q e) in
/-- A family of classes is its component of degree `e`. -/
def HasDegree (x : ∀ n, Ext A M n) : Prop :=
  degreeComponent q e x = x

theorem degreeComponent_gradedPost (x : ∀ n, Ext A M n) (f : M ⟶ N) :
    degreeComponent q e (gradedPost x f) = gradedPost (degreeComponent q e x) f :=
  funext fun n => by
    simp only [degreeComponent, gradedPost, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    exact congrArg (fun f => (x n).comp (Ext.mk₀ f) (add_zero n)) ((q e n).naturality f)

theorem degreeComponent_gradedPre (f : A' ⟶ A) (x : ∀ n, Ext A M n) :
    degreeComponent q e (gradedPre f x) = gradedPre f (degreeComponent q e x) :=
  funext fun _ => Ext.comp_assoc_of_third_deg_zero _ _ _ _

theorem HasDegree.gradedPost {x : ∀ n, Ext A M n} (hx : HasDegree q e x) (f : M ⟶ N) :
    HasDegree q e (gradedPost x f) :=
  (degreeComponent_gradedPost x f).trans (congrArg (LanglandsSatake.gradedPost · f) hx)

theorem HasDegree.gradedPre {x : ∀ n, Ext A M n} (hx : HasDegree q e x) (f : A' ⟶ A) :
    HasDegree q e (gradedPre f x) :=
  (degreeComponent_gradedPre f x).trans (congrArg (LanglandsSatake.gradedPre f) hx)

/-- Components are of their degree. -/
theorem hasDegree_degreeComponent (hq : IsDegreeParts q) (x : ∀ n, Ext A M n) :
    HasDegree q e (degreeComponent q e x) :=
  funext fun n => by
    have h : (q e n).app M ≫ (q e n).app M = (q e n).app M :=
      (NatTrans.comp_app _ _ _).symm.trans (congrArg (fun θ : 𝟭 C ⟶ 𝟭 C => θ.app M)
        ((hq e e n n).1 rfl))
    change ((x n).comp (Ext.mk₀ ((q e n).app M)) (add_zero n)).comp (Ext.mk₀ ((q e n).app M))
      (add_zero n) = (x n).comp (Ext.mk₀ ((q e n).app M)) (add_zero n)
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, h]

/-- An endomorphism of the identity functor passes every class. -/
theorem mk₀_app_comp [EnoughInjectives C] (θ : 𝟭 C ⟶ 𝟭 C) {n : ℕ} (z : Ext A M n) :
    (Ext.mk₀ (θ.app A)).comp z (zero_add n) = z.comp (Ext.mk₀ (θ.app M)) (add_zero n) := by
  have h := ExtExternal.mapExactFunctor_naturality θ z
  rw [mapExactFunctor_id_of_enoughInjectives] at h
  exact h.symm

/-- A family of degree `e` followed by a class of positive degree has no such component. -/
theorem HasDegree.comp_comp_eq_zero [EnoughInjectives C] (hq : IsDegreeParts q) {i j n : ℕ}
    {x : ∀ n, Ext A M n} (hx : HasDegree q e x) (z : Ext M N j) (h : i + j = n) (hj : j ≠ 0) :
    ((x i).comp z h).comp (Ext.mk₀ ((q e n).app N)) (add_zero n) = 0 := by
  have hz : (Ext.mk₀ ((q e i).app M)).comp (z.comp (Ext.mk₀ ((q e n).app N)) (add_zero j))
      (zero_add j) = 0 := by
    rw [← mk₀_app_comp, Ext.mk₀_comp_mk₀_assoc, ← NatTrans.comp_app, (hq e e i n).2 (by omega),
      NatTrans.app_zero, Ext.mk₀_zero, Ext.zero_comp]
  rw [← congrFun hx i, degreeComponent, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_second_deg_zero, hz, Ext.comp_zero]

end Parts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] [EnoughInjectives D]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {q : ℤ → ℕ → (𝟭 C ⟶ 𝟭 C)} {q' : ℤ → ℕ → (𝟭 D ⟶ 𝟭 D)} {A M : C} {A' : D}
  {γ : ∀ n, Ext A' (F.obj A) n}

/-- The part `P` of a family has degree `-m` when it is cut out by the projection of the part
numbered `m`. -/
private theorem comp_mapExactFunctor_comp_eq (hq : IsDegreeParts q) (hq' : IsDegreeParts q')
    {m c j n : ℕ} {P : A ⟶ A} (hP : (q (-(m : ℤ)) 0).app A = P)
    (hγ : HasDegree q' (-(m : ℤ)) (gradedPost γ (F.map P))) (w : Ext A M j) (hn : c + j = n)
    (e : ℤ) :
    ((gradedPost γ (F.map P) c).comp (w.mapExactFunctor F) hn).comp
        (Ext.mk₀ ((q' e n).app (F.obj M))) (add_zero n) =
      (gradedPost γ (F.map P) c).comp
        ((w.comp (Ext.mk₀ ((q e j).app M)) (add_zero j)).mapExactFunctor F) hn := by
  rw [Ext.comp_assoc_of_third_deg_zero, ← mk₀_app_comp, ← mk₀_app_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero]
  congr 1
  have e₁ : (gradedPost γ (F.map P) c).comp (Ext.mk₀ ((q' e n).app (F.obj A))) (add_zero c) =
      (gradedPost γ (F.map P) c).comp
        (Ext.mk₀ ((q' (-(m : ℤ)) c ≫ q' e n).app (F.obj A))) (add_zero c) := by
    conv_lhs => rw [← congrFun hγ c]
    rw [degreeComponent, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, NatTrans.comp_app]
  have e₂ : (gradedPost γ (F.map P) c).comp (Ext.mk₀ (F.map ((q e j).app A))) (add_zero c) =
      (γ c).comp (Ext.mk₀ (F.map ((q (-(m : ℤ)) 0 ≫ q e j).app A))) (add_zero c) := by
    rw [gradedPost, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← F.map_comp,
      NatTrans.comp_app, hP]
  rw [e₁, e₂]
  by_cases hm : (j : ℤ) - e = m
  · rw [(hq' _ _ _ _).1 (by omega), (hq _ _ _ _).1 (by omega), hP]
    exact congrFun hγ c
  · rw [(hq' _ _ _ _).2 (by omega), (hq _ _ _ _).2 (by omega), NatTrans.app_zero,
      NatTrans.app_zero, F.map_zero, Ext.mk₀_zero, Ext.comp_zero, Ext.comp_zero]

/-- **Classes after a family are projected as the classes are**, when its part numbered `m` has
degree `-m`. -/
theorem degreeComponent_gradedComp_gradedMap (hq : IsDegreeParts q) (hq' : IsDegreeParts q')
    (hS : HasFiniteParts q A) {P : ℕ → (A ⟶ A)} (hP : ∀ m : ℕ, (q (-(m : ℤ)) 0).app A = P m)
    (hγ : ∀ m : ℕ, HasDegree q' (-(m : ℤ)) (gradedPost γ (F.map (P m)))) (w : ∀ n, Ext A M n)
    (e : ℤ) :
    degreeComponent q' e (gradedComp γ (gradedMap F w)) =
      gradedComp γ (gradedMap F (degreeComponent q e w)) := by
  obtain ⟨S, hS⟩ := hS
  simp only [hP] at hS
  funext n
  simp only [degreeComponent, gradedComp_eq, finset_sum_comp]
  refine Finset.sum_congr rfl fun ⟨c, j⟩ hcj => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hcj
  have hc : γ c = ∑ m ∈ S, gradedPost γ (F.map (P m)) c := by
    refine (Ext.comp_mk₀_id (γ c)).symm.trans ?_
    rw [← F.map_id, ← hS, F.map_sum]
    exact map_sum (AddMonoidHom.mk' (fun f => (γ c).comp (Ext.mk₀ f) (add_zero c)) fun f f' => by
      rw [Ext.mk₀_add, Ext.comp_add]) _ _
  simp only [compIn, dif_pos, gradedMap]
  rw [hc, finset_sum_comp, finset_sum_comp, finset_sum_comp]
  exact Finset.sum_congr rfl fun m _ =>
    comp_mapExactFunctor_comp_eq hq hq' (hP m) (hγ m) (w j) rfl e

/-- **A family of one degree comes from one of that degree** when it comes from any family. -/
theorem exists_hasDegree_gradedComp_gradedMap_eq (hq : IsDegreeParts q) (hq' : IsDegreeParts q')
    (hS : HasFiniteParts q A) {P : ℕ → (A ⟶ A)} (hP : ∀ m : ℕ, (q (-(m : ℤ)) 0).app A = P m)
    (hγ : ∀ m : ℕ, HasDegree q' (-(m : ℤ)) (gradedPost γ (F.map (P m)))) {e : ℤ}
    {x : ∀ n, Ext A' (F.obj M) n} (hx : HasDegree q' e x)
    (h : ∃ w : ∀ n, Ext A M n, gradedComp γ (gradedMap F w) = x) :
    ∃ w : ∀ n, Ext A M n, HasDegree q e w ∧ gradedComp γ (gradedMap F w) = x := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨degreeComponent q e w, hasDegree_degreeComponent hq w,
    (degreeComponent_gradedComp_gradedMap hq hq' hS hP hγ w e).symm.trans hx⟩

/-- **A family of the degree of `γ` on a part is `γ` followed by a map** when it is `γ` followed by
classes: those of positive degree raise the degree. -/
theorem exists_eq_gradedPost_map_of_hasDegree (hq' : IsDegreeParts q') {p : 𝟭 C ⟶ 𝟭 C} {e : ℤ}
    (hγ : HasDegree q' e (gradedPost γ (F.map (p.app A)))) {x : ∀ n, Ext A' (F.obj M) n}
    (hx : HasDegree q' e x) (hxp : gradedPost x (F.map (p.app M)) = x) {w : ∀ n, Ext A M n}
    (hw : gradedComp γ (gradedMap F w) = x) :
    ∃ a : A ⟶ M, x = gradedPost γ (F.map (p.app A ≫ a)) := by
  have hw' : gradedComp (gradedPost γ (F.map (p.app A))) (gradedMap F w) = x := by
    rw [← hxp, ← hw, gradedPost_gradedComp, ← gradedComp_gradedPost]
    refine congrArg (gradedComp γ) (funext fun n => ?_)
    simp only [gradedPre, gradedPost, gradedMap, ← Ext.mapExactFunctor_mk₀,
      ← Ext.mapExactFunctor_comp, mk₀_app_comp]
  obtain ⟨a, ha⟩ := (Ext.mk₀_bijective A M).2 (w 0)
  refine ⟨a, funext fun n => ?_⟩
  rw [← congrFun hx n, degreeComponent, ← hw', gradedComp_eq, finset_sum_comp,
    Finset.sum_eq_single (n, 0)]
  · rw [compIn, dif_pos (add_zero n), gradedMap, ← ha, Ext.mapExactFunctor_mk₀,
      F.map_comp, ← gradedPost_gradedPost]
    exact (congrFun (degreeComponent_gradedPost _ (F.map a)) n).trans
      (congrFun (congrArg (gradedPost · (F.map a)) hγ) n)
  · rintro ⟨i, j⟩ hi hne
    have hij : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
    rw [compIn, dif_pos hij]
    exact hγ.comp_comp_eq_zero hq' _ hij
      fun hj => hne (Prod.ext (by dsimp only; omega) hj)
  · exact fun h => (h (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n))).elim

end SatakePackage.LanglandsSatake

end
