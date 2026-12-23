import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.ClassValues

/-!
# Cup products of restricted classes along an exact functor

Let a class `x` of a closed subset `Z` be the restriction of a class `x'` of `Z'` along an exact
functor with Gysin classes. On an object whose restrictions to `Z` and to `Z'` are isomorphisms, the
Gysin classes carry a cup product with `x` to a cup product with `x'`.

## Main results

* `SatakeTheory.CupTransfer.IsCup.transfer`
-/

noncomputable section

universe w t u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsStatement TopologicalSpace

namespace SatakePackage.SatakeTheory.CupTransfer

open _root_.SatakeTheory.CupTransfer

open SatakePackage

attribute [local instance 10000] sheafToPresheaf_isRightAdjoint

variable {k : Type t} [Field k]

section Algebra

universe v

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] (A B D : C) {p q : ℤ}

/-- Composition into a natural degree on the natural numbers that the degrees name. -/
theorem comp_apply_nat {r : ℕ} (h : p + q = (r : ℤ)) {j i : ℕ} (hj : (j : ℤ) = p)
    (hi : (i : ℤ) = q)
    (a : IntExt A B p) (b : IntExt B A q) :
    IntExt.comp (k := k) A B p q r h a b =
      (a ⟨j, hj⟩).comp (b ⟨i, hi⟩) (show j + i = r by omega) := by
  subst hj hi
  simp [IntExt.comp]

/-- Composition in integer degrees on the natural numbers that they name. -/
theorem intComp_apply_nat {s : ℤ} (h : p + q = s) {j i l : ℕ} (hj : (j : ℤ) = p) (hi : (i : ℤ) = q)
    (hl : (l : ℤ) = s) (a : IntExt A B p) (b : IntExt B D q) :
    intComp (k := k) A B D p q s h a b ⟨l, hl⟩ =
      (a ⟨j, hj⟩).comp (b ⟨i, hi⟩) (show j + i = l by omega) := by
  subst hj hi
  simp [intComp]

end Algebra

section Zero

variable {K : Type*} [Ring K] {A B C : ModuleCat K} {f : A ⟶ C}

/-- Two maps agree on zero. -/
theorem hom_eq_hom_of_eq_zero (g : B ⟶ C) {a : A} {b : B} (ha : a = 0) (hb : b = 0) :
    f.hom a = g.hom b := by
  rw [ha, hb, map_zero, map_zero]

/-- An injective map detects zero. -/
theorem eq_zero_of_hom_eq (hf : Function.Injective f.hom) {g : B ⟶ C} {a : A} {b : B} (hb : b = 0)
    (h : f.hom a = g.hom b) : a = 0 :=
  hf (by rw [h, hb, map_zero, map_zero])

end Zero

variable {X : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{w} (SheafOfModules.{u} R)] {O M : SheafOfModules.{u} R} {Z : Set X} (hZ : IsClosed Z)
  [(extendByZero (R := R) hZ.isLocallyClosed).Linear k] {n a : ℕ}
  {x : (SupportDual.equivariantFunctor k O hZ.isLocallyClosed n ((a : ℤ) - n)).obj O}

variable (x) in
/-- The class `v` is the cup product of the class `u` with the class `x` of a closed subset. -/
structure IsCup {e : ℤ} (u : IntExt O M ((n : ℤ) + e)) (v : IntExt O M ((n : ℤ) + (e + a))) :
    Prop where
  eq : ((SupportDual.equivariantOfExt (k := k) O hZ n (e + a)).app M).hom v =
    ((supportCupMap hZ.isLocallyClosed O n e x).app M).hom u

/-- Zero is the cup product of zero. -/
theorem isCup_of_eq_zero {e : ℤ} {u : IntExt O M ((n : ℤ) + e)}
    {v : IntExt O M ((n : ℤ) + (e + a))} (hu : u = 0) (hv : v = 0) : IsCup hZ x u v :=
  ⟨hom_eq_hom_of_eq_zero _ hv hu⟩

/-- A cup product in natural degrees. -/
theorem isCup_iff [PreservesFiniteLimits (extendByZero (R := R) hZ.isLocallyClosed)]
    [PreservesFiniteColimits (extendByZero (R := R) hZ.isLocallyClosed)] {e : ℤ} {i j l q : ℕ}
    (hq : (q : ℤ) = n + e) (hj : (j : ℤ) = n + (e + a)) (hl : (l : ℤ) = n - (e + a))
    (hi : q + l = i) {u : IntExt O M ((n : ℤ) + e)} {v : IntExt O M ((n : ℤ) + (e + a))} :
    IsCup hZ x u v ↔ ∀ b : Ext ((extendByZero hZ.isLocallyClosed).obj M) O l,
      (v ⟨j, hj⟩).comp ((Ext.mk₀ (restrictToClosed M hZ)).comp b (zero_add l))
          (show j + l = 2 * n by omega) =
        valueAt x (show i + a = 2 * n by omega)
          (((u ⟨q, hq⟩).mapExactFunctor (extendByZero hZ.isLocallyClosed)).comp b hi) := by
  let G := extendByZero (R := R) hZ.isLocallyClosed
  have h₁ : ∀ b : IntExt (G.obj M) O ((n : ℤ) - (e + a)),
      SupportDual.ofExt (k := k) O M hZ n (e + a) v b = (v ⟨j, hj⟩).comp
        ((Ext.mk₀ (restrictToClosed M hZ)).comp (b ⟨l, hl⟩) (zero_add l))
          (show j + l = 2 * n by omega) := fun b =>
    comp_apply_nat (k := k) O M (by push_cast; ring) hj hl v _
  have h₂ : ∀ b : IntExt (G.obj M) O ((n : ℤ) - (e + a)),
      (supportCup hZ.isLocallyClosed O n e x M u).1 b =
        valueAt x (show i + a = 2 * n by omega)
          (((u ⟨q, hq⟩).mapExactFunctor G).comp (b ⟨l, hl⟩) hi) := fun b =>
    (apply_eq_valueAt x (show i + a = 2 * n by omega) _).trans
      (congrArg _ (intComp_apply_nat (k := k) _ _ _ (by omega) hq hl _ _ _))
  let E := intExtEquiv (k := k) (G.obj M) O hl
  refine ⟨fun h b => ?_, fun h => ⟨Subtype.ext (LinearMap.ext fun b =>
    (h₁ b).trans ((h _).trans (h₂ b).symm))⟩⟩
  exact (h₁ (E.symm b)).symm.trans
    ((LinearMap.congr_fun (congrArg Subtype.val h.eq) (E.symm b)).trans (h₂ (E.symm b)))

/-- A class in integer degrees and its image under an exact functor composed with a class. -/
structure IsPushed {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] [HasExt.{w} C]
    [HasExt.{w} D] {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {O M : C} {O' : D} {d : ℕ} (g : Ext O' (F.obj O) d) {p p' : ℤ} (hp : d + p = p')
    (u : IntExt O M p) (u' : IntExt O' (F.obj M) p') : Prop where
  zero (h : u = 0) : u' = 0
  apply (q : ℕ) (hq : (q : ℤ) = p) : u' ⟨d + q, by omega⟩ =
    g.comp ((u ⟨q, hq⟩).mapExactFunctor F) rfl

variable {Y : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  [Linear k (SheafOfModules.{u} S)] [HasExt.{w} (SheafOfModules.{u} S)]
  {F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} [F.Additive] [F.Linear k]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {O' : SheafOfModules.{u} S} {d : ℕ} {g : Ext O' (F.obj O) d} {Z' : Set Y} (hZ' : IsClosed Z')
  [(extendByZero (R := S) hZ'.isLocallyClosed).Linear k]
  [PreservesFiniteLimits (extendByZero (R := S) hZ'.isLocallyClosed)]
  [PreservesFiniteColimits (extendByZero (R := S) hZ'.isLocallyClosed)]
  {hη : ∀ M, IsIso ((restrictionTo hZ').app (F.obj ((extendByZero hZ.isLocallyClosed).obj M)))}
  {x' : (SupportDual.equivariantFunctor k O' hZ'.isLocallyClosed (n + d)
    ((a : ℤ) - (n + d : ℕ))).obj O'}
  {P : ObjectProperty (SheafOfModules.{u} R)} {P' : ObjectProperty (SheafOfModules.{u} S)}

/-- On objects living on the subset a cup product of zero is zero. -/
theorem IsCup.eq_zero (hO : P O) (hP : ∃ tr, IsPerfect k P O (2 * n) tr) (hM : P M)
    [IsIso (restrictToClosed M hZ)] {e : ℤ} {u : IntExt O M ((n : ℤ) + e)}
    {v : IntExt O M ((n : ℤ) + (e + a))} (huv : IsCup hZ x u v) (hu : u = 0) : v = 0 := by
  obtain ⟨t, ht⟩ := hP
  exact eq_zero_of_hom_eq (bijective_equivariantOfExt t (ht.bijective O hO _ _ _) hZ
    (ht.bijective M hM) (ht.subsingleton M hM) (ht.subsingleton' M hM) (e + a)).1 hu huv.eq

/-- **Cup products with restricted classes are carried to cup products.** -/
theorem IsCup.transfer (h : IsGysin k F P P' O O' (2 * n) (2 * (n + d)) g)
    (hx : ∀ i (hi : i + a = 2 * n),
      Correspond g (extendByZero hZ.isLocallyClosed) (extendByZero hZ'.isLocallyClosed)
        (comparison F (restrictionTo hZ) (restrictionTo hZ') hη)
        (show d + 2 * n + d = 2 * (n + d) by omega) (valueAt x hi)
        (valueAt x' (show d + i + d + a = 2 * (n + d) by omega)))
    (hM : P M) [IsIso (restrictToClosed M hZ)] [IsIso (restrictToClosed (F.obj M) hZ')]
    {e : ℤ} {u : IntExt O M ((n : ℤ) + e)} {v : IntExt O M ((n : ℤ) + (e + a))}
    {u' : IntExt O' (F.obj M) (((n + d : ℕ) : ℤ) + e)}
    {v' : IntExt O' (F.obj M) (((n + d : ℕ) : ℤ) + (e + a))}
    (hu : IsPushed g (by push_cast; ring) u u') (hv : IsPushed g (by push_cast; ring) v v')
    (huv : IsCup hZ x u v) : IsCup hZ' x' u' v' := by
  obtain hq | hq := lt_or_ge ((n : ℤ) + e) 0
  · have hu0 : u = 0 := funext fun m => absurd m.2 (by omega)
    exact isCup_of_eq_zero hZ' (hu.zero hu0)
      (hv.zero (huv.eq_zero hZ h.source h.perfect hM hu0))
  obtain hl | hl := lt_or_ge ((n : ℤ) - (e + a)) 0
  · refine ⟨Subtype.ext (LinearMap.ext fun b => ?_)⟩
    obtain rfl : b = 0 := funext fun m => by
      have := h.subsingleton_ext (show d + 2 * n + d = 2 * (n + d) by omega) hM
        (show m.1 < d by have := m.2; omega)
      have h0 := congrArg (fun z => (Ext.mk₀ (inv (restrictToClosed (F.obj M) hZ'))).comp z
        (zero_add m.1)) (Subsingleton.elim ((Ext.mk₀ (restrictToClosed (F.obj M) hZ')).comp (b m)
          (zero_add m.1)) 0)
      simpa using h0
    exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm
  obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le hq
  obtain ⟨l, hl'⟩ := Int.eq_ofNat_of_zero_le hl
  have := SheafOfModules.isGrothendieckAbelian R
  obtain ⟨_, _⟩ := exact_extendByZero_sheaf (R := R) hZ.isLocallyClosed
  have : IsIso ((restrictionTo hZ).app M) := ‹IsIso (restrictToClosed M hZ)›
  have : IsIso ((restrictionTo hZ').app (F.obj M)) := ‹IsIso (restrictToClosed (F.obj M) hZ')›
  obtain ⟨-, -, τ, -, -, -, hgen, -⟩ :=
    h.exists_isTrace (show d + 2 * n + d = 2 * (n + d) by omega)
  refine (isCup_iff hZ' (q := d + q) (j := d + (q + a)) (l := l + d) (i := d + (q + l) + d)
    (by omega) (by omega) (by omega) (by omega)).2 fun b => ?_
  rw [hu.apply q hq'.symm, hv.apply (q + a) (by omega)]
  exact comp_eq_of_correspond F g τ (extendByZero hZ.isLocallyClosed)
    (extendByZero hZ'.isLocallyClosed) _ (restrictionTo hZ) (restrictionTo hZ')
    (show d + 2 * n + d = 2 * (n + d) by omega) (valueAt x (show q + l + a = 2 * n by omega)) _
    (hx (q + l) (by omega) τ) (M := M) (map_restriction F _ _ hη M) rfl
    (show q + a + l = 2 * n by omega)
    (hgen M hM l (by omega)) (u ⟨q, hq'.symm⟩) (v ⟨q + a, by omega⟩)
    ((isCup_iff hZ hq'.symm (by omega) hl'.symm rfl).1 huv) b

end SatakePackage.SatakeTheory.CupTransfer

end
