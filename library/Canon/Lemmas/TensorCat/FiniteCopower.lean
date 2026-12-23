/-
Bilinear functors on finite-dimensional spaces that are the identity at the line.
-/
import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Bilinear functors that are the identity at the line

A functor of two variables `act : Vect × C → C` that is additive in the first variable and is the
identity at the line is, at a space `V`, a direct sum of `dim V` copies of the identity, and is
linear in the second variable. Conversely a sum of one copy of the identity is the identity.
The maps out of `act V X` are the linear maps from `V` to the maps out of `X`, naturally in all
three arguments.
-/

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {act : FGModuleCat.{w} k ⥤ C ⥤ C}

omit [Linear k C] in
/-- A functor of two variables that is additive in the space and is the identity at the line is,
at each space, a direct sum of as many copies of the identity as the dimension. -/
theorem exists_bicone_of_unitIso
    (h : ∀ X, (act.flip.obj X).Additive)
    (ψ : act.obj (FGModuleCat.of k k) ≅ 𝟭 C) (V : FGModuleCat.{w} k) :
    ∃ b : Bicone fun _ : Fin (Module.finrank k V) => 𝟭 C,
      Nonempty b.IsBilimit ∧ Nonempty (act.obj V ≅ b.pt) := by
  classical
  let e := Module.finBasis k V
  let p : ∀ i, V ⟶ FGModuleCat.of k k := fun i => FGModuleCat.ofHom (e.coord i)
  let q : ∀ i, FGModuleCat.of k k ⟶ V := fun i =>
    FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (e i))
  have hqp : ∀ i j, q i ≫ p j = if i = j then 𝟙 _ else 0 := fun i j => by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change e.coord j ((1 : k) • e i) = _
    rw [one_smul, Module.Basis.coord_apply, e.repr_self, Finsupp.single_apply]
    split_ifs <;> rfl
  have hsum : ∑ i, p i ≫ q i = 𝟙 V := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    let φ : (V ⟶ V) →+ V :=
      { toFun := fun f => f.hom.hom x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change φ (∑ i, _) = x
    rw [map_sum]
    exact e.sum_repr x
  let b : Bicone fun _ : Fin (Module.finrank k V) => 𝟭 C :=
    { pt := act.obj V
      π := fun i => act.map (p i) ≫ ψ.hom
      ι := fun i => ψ.inv ≫ act.map (q i)
      ι_π := fun i j => by
        rw [Category.assoc, ← act.map_comp_assoc, hqp]
        split_ifs with hij
        · simp
        · ext X
          have := h X
          have h0 : (act.map (0 : FGModuleCat.of k k ⟶ FGModuleCat.of k k)).app X = 0 :=
            (act.flip.obj X).map_zero _ _
          simp [h0] }
  refine ⟨b, ⟨isBilimitOfTotal b ?_⟩, ⟨Iso.refl _⟩⟩
  ext X
  have := h X
  rw [NatTrans.app_sum]
  simp only [b, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  change ∑ i, (act.flip.obj X).map (p i) ≫ (act.flip.obj X).map (q i) = 𝟙 _
  simp only [← Functor.map_comp, ← Functor.map_sum, hsum]
  exact (act.flip.obj X).map_id V

/-- A functor of two variables that is additive in the space and is the identity at the line is
additive and linear in the object. -/
theorem additive_linear_of_unitIso
    (h : ∀ X, (act.flip.obj X).Additive)
    (ψ : act.obj (FGModuleCat.of k k) ≅ 𝟭 C) (V : FGModuleCat.{w} k) :
    (act.obj V).Additive ∧ (act.obj V).Linear k := by
  obtain ⟨b, ⟨hb⟩, ⟨φ⟩⟩ := exists_bicone_of_unitIso h ψ V
  have key : ∀ {X Y : C} (f : X ⟶ Y), (act.obj V).map f =
      ∑ i, ((φ.hom.app X ≫ (b.π i).app X) ≫ f) ≫ (b.ι i).app Y ≫ φ.inv.app Y := by
    intro X Y f
    have hnat : ∀ i, (b.π i).app X ≫ f = b.pt.map f ≫ (b.π i).app Y := fun i =>
      ((b.π i).naturality f).symm
    have htot : ∑ i, (b.π i).app Y ≫ (b.ι i).app Y = 𝟙 (b.pt.obj Y) := by
      have := congrArg (fun t => NatTrans.app t Y) (IsBilimit.total hb)
      simpa only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app] using this
    calc (act.obj V).map f = φ.hom.app X ≫ b.pt.map f ≫ φ.inv.app Y := by
          rw [← φ.hom.naturality_assoc f (φ.inv.app Y), Iso.hom_inv_id_app, Category.comp_id]
      _ = φ.hom.app X ≫ b.pt.map f ≫
            (∑ i, (b.π i).app Y ≫ (b.ι i).app Y) ≫ φ.inv.app Y := by
          rw [htot]; simp
      _ = _ := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [reassoc_of% (hnat i)]
  refine ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f r => ?_⟩⟩
  · simp only [key, Preadditive.comp_add, Preadditive.add_comp, Finset.sum_add_distrib]
  · simp only [key, Linear.comp_smul, Linear.smul_comp, Finset.smul_sum]

omit [Linear k C] in
/-- A functor of two variables that is, at each space, a sum of as many copies of the identity as
the dimension is the identity at the line. -/
theorem nonempty_unitIso_of_exists_bicone
    (h : ∀ V : FGModuleCat.{w} k, ∃ b : Bicone fun _ : Fin (Module.finrank k V) => 𝟭 C,
      Nonempty b.IsBilimit ∧ Nonempty (act.obj V ≅ b.pt)) :
    Nonempty (act.obj (FGModuleCat.of k k) ≅ 𝟭 C) := by
  obtain ⟨b, ⟨hb⟩, ⟨φ⟩⟩ := h (FGModuleCat.of k k)
  have h1 : Module.finrank k (FGModuleCat.of k k) = 1 := Module.finrank_self k
  have : Unique (Fin (Module.finrank k (FGModuleCat.of k k))) :=
    { default := ⟨0, by omega⟩, uniq := fun i => Fin.ext (by have := i.2; simp only; omega) }
  refine ⟨φ ≪≫ ⟨b.π default, b.ι default, ?_, bicone_ι_π_self b default⟩⟩
  rw [← IsBilimit.total hb]
  exact (Fintype.sum_unique fun i => b.π i ≫ b.ι i).symm

/-- Out of a direct sum of `dim V` copies of the identity, the maps are the linear maps from `V` to
the maps out of the identity, naturally in the object and in the target. -/
theorem exists_homEquiv_of_exists_bicone (V : FGModuleCat.{w} k)
    (h : ∃ b : Bicone fun _ : Fin (Module.finrank k V) => 𝟭 C,
      Nonempty b.IsBilimit ∧ Nonempty (act.obj V ≅ b.pt)) :
    ∃ e : ∀ X Y : C, ((act.obj V).obj X ⟶ Y) ≃ₗ[k] (V →ₗ[k] (X ⟶ Y)),
      (∀ X {Y Y'} (f : (act.obj V).obj X ⟶ Y) (g : Y ⟶ Y') v,
        e X Y' (f ≫ g) v = e X Y f v ≫ g) ∧
      ∀ {X X'} Y (g : X ⟶ X') (f : (act.obj V).obj X' ⟶ Y) v,
        e X Y ((act.obj V).map g ≫ f) v = g ≫ e X' Y f v := by
  classical
  obtain ⟨b, ⟨hb⟩, ⟨φ⟩⟩ := h
  let B := Module.finBasis k V
  let r : ∀ i, ∀ X, X ⟶ (act.obj V).obj X := fun i X => (b.ι i).app X ≫ φ.inv.app X
  let p : ∀ i, ∀ X, (act.obj V).obj X ⟶ X := fun i X => φ.hom.app X ≫ (b.π i).app X
  let Φ : ∀ X Y, ((act.obj V).obj X ⟶ Y) →ₗ[k] (V →ₗ[k] (X ⟶ Y)) := fun X Y =>
    { toFun := fun f => B.constr k fun i => r i X ≫ f
      map_add' := fun f g => B.ext fun i => by
        simp only [LinearMap.add_apply, Module.Basis.constr_basis, Preadditive.comp_add]
      map_smul' := fun c f => B.ext fun i => by
        simp only [RingHom.id_apply, LinearMap.smul_apply, Module.Basis.constr_basis,
          Linear.comp_smul] }
  have hΦ : ∀ X Y f i, Φ X Y f (B i) = r i X ≫ f := fun X Y f i =>
    Module.Basis.constr_basis B k _ i
  have hrp : ∀ i j X, r i X ≫ p j X = if i = j then 𝟙 X else 0 := fun i j X => by
    simp only [r, p, Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← NatTrans.comp_app, b.ι_π]
    split_ifs with hij
    · subst hij; rfl
    · rfl
  have htot : ∀ X, ∑ i, p i X ≫ r i X = 𝟙 ((act.obj V).obj X) := fun X => by
    have := congrArg (fun t => NatTrans.app t X) (IsBilimit.total hb)
    simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app] at this
    calc ∑ i, p i X ≫ r i X
        = φ.hom.app X ≫ (∑ i, (b.π i).app X ≫ (b.ι i).app X) ≫ φ.inv.app X := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, r, p]
      _ = 𝟙 _ := by rw [this]; simp
  refine ⟨fun X Y => LinearEquiv.ofBijective (Φ X Y) ⟨fun f g hfg => ?_, fun g => ?_⟩,
    fun X Y Y' f g v => ?_, fun {X X'} Y g f v => ?_⟩
  · rw [← Category.id_comp f, ← Category.id_comp g, ← htot X, Preadditive.sum_comp,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [p, Category.assoc]
    rw [show r i X ≫ f = r i X ≫ g by rw [← hΦ, ← hΦ, hfg]]
  · refine ⟨∑ i, p i X ≫ g (B i), B.ext fun j => ?_⟩
    rw [hΦ, Preadditive.comp_sum]
    simp only [← Category.assoc, hrp, ite_comp, Category.id_comp, zero_comp,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · exact LinearMap.congr_fun (B.ext (f₁ := Φ X Y' (f ≫ g))
      (f₂ := (Linear.rightComp k X g).comp (Φ X Y f)) fun i => by
        simp only [hΦ, LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc]) v
  · exact LinearMap.congr_fun (B.ext (f₁ := Φ X Y ((act.obj V).map g ≫ f))
      (f₂ := (Linear.leftComp k Y g).comp (Φ X' Y f)) fun i => by
        simp only [hΦ, LinearMap.comp_apply, Linear.leftComp_apply, r, Category.assoc]
        rw [← φ.inv.naturality_assoc g f, ← (b.ι i).naturality_assoc g]
        rfl) v

/-- A functor of two variables that is linear in the space and is the identity at the line is a
tensoring: the maps out of `act V X` are the linear maps from `V` to the maps out of `X`, naturally
in all three arguments. -/
theorem exists_homEquiv_of_unitIso
    (h : ∀ X, (act.flip.obj X).Additive ∧ (act.flip.obj X).Linear k)
    (ψ : act.obj (FGModuleCat.of k k) ≅ 𝟭 C) :
    ∃ e : ∀ (V : FGModuleCat.{w} k) (X Y : C),
        ((act.obj V).obj X ⟶ Y) ≃ₗ[k] (V →ₗ[k] (X ⟶ Y)),
      (∀ V X {Y Y'} (f : (act.obj V).obj X ⟶ Y) (g : Y ⟶ Y') v,
        e V X Y' (f ≫ g) v = e V X Y f v ≫ g) ∧
      (∀ V {X X'} Y (g : X ⟶ X') (f : (act.obj V).obj X' ⟶ Y) v,
        e V X Y ((act.obj V).map g ≫ f) v = g ≫ e V X' Y f v) ∧
      ∀ {V V'} X Y (a : V ⟶ V') (f : (act.obj V').obj X ⟶ Y) v,
        e V X Y ((act.map a).app X ≫ f) v = e V' X Y f (a.hom.hom v) := by
  classical
  have hadd := fun X => (h X).1
  have hlin := fun X => (h X).2
  let line : ∀ V : FGModuleCat.{w} k, V →ₗ[k] (FGModuleCat.of k k ⟶ V) := fun V =>
    { toFun := fun v => FGModuleCat.ofHom (LinearMap.toSpanSingleton k V v)
      map_add' := fun v w => by
        apply FGModuleCat.hom_ext
        ext
        change (1 : k) • (v + w) = (1 : k) • v + (1 : k) • w
        rw [smul_add]
      map_smul' := fun c v => by
        apply FGModuleCat.hom_ext
        ext
        change (1 : k) • c • v = c • ((1 : k) • v)
        rw [one_smul, one_smul] }
  let Φ : ∀ V X Y, ((act.obj V).obj X ⟶ Y) →ₗ[k] (V →ₗ[k] (X ⟶ Y)) := fun V X Y =>
    LinearMap.mk₂ k (fun f v => ψ.inv.app X ≫ (act.flip.obj X).map (line V v) ≫ f)
      (fun f g v => by rw [Preadditive.comp_add, Preadditive.comp_add])
      (fun c f v => by rw [Linear.comp_smul, Linear.comp_smul])
      (fun f v w => by
        rw [map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add])
      (fun c f v => by
        rw [map_smul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul])
  have hbij : ∀ V X Y, Function.Bijective (Φ V X Y) := fun V X Y => by
    let e := Module.finBasis k V
    let p : Fin (Module.finrank k V) → (V ⟶ FGModuleCat.of k k) :=
      fun i => FGModuleCat.ofHom (e.coord i)
    have hline : ∀ v i, line V v ≫ p i = e.coord i v • 𝟙 _ := fun v i => by
      apply FGModuleCat.hom_ext
      refine LinearMap.ext_ring ?_
      change e.coord i ((1 : k) • v) = e.coord i v • (1 : k)
      rw [one_smul, smul_eq_mul, mul_one]
    have hsum : ∑ i, p i ≫ line V (e i) = 𝟙 V := by
      apply FGModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      let φ : (V ⟶ V) →+ V :=
        { toFun := fun f => f.hom.hom x
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change φ (∑ i, _) = x
      rw [map_sum]
      exact e.sum_repr x
    refine ⟨fun f g hfg => ?_, fun g => ?_⟩
    · have key : ∀ (t : (act.obj V).obj X ⟶ Y),
          t = ∑ i, (act.flip.obj X).map (p i) ≫ ψ.hom.app X ≫ Φ V X Y t (e i) := fun t => by
        calc t = (act.flip.obj X).map (∑ i, p i ≫ line V (e i)) ≫ t := by
              rw [hsum, CategoryTheory.Functor.map_id, Category.id_comp]
          _ = _ := by
              rw [Functor.map_sum, Preadditive.sum_comp]
              refine Finset.sum_congr rfl fun i _ => ?_
              change _ = _ ≫ ψ.hom.app X ≫ ψ.inv.app X ≫ _ ≫ t
              rw [Iso.hom_inv_id_app_assoc, Functor.map_comp, Category.assoc]
      rw [key f, key g]
      simp only [hfg]
    · refine ⟨∑ i, (act.flip.obj X).map (p i) ≫ ψ.hom.app X ≫ g (e i), LinearMap.ext fun v => ?_⟩
      change ψ.inv.app X ≫ (act.flip.obj X).map (line V v) ≫ _ = g v
      simp only [Preadditive.comp_sum, ← Category.assoc ((act.flip.obj X).map (line V v)),
        ← Functor.map_comp, hline, Functor.map_smul, CategoryTheory.Functor.map_id,
        Linear.smul_comp, Linear.comp_smul]
      calc ∑ i, e.coord i v • ψ.inv.app X ≫ 𝟙 _ ≫ ψ.hom.app X ≫ g (e i)
          = ∑ i, e.coord i v • g (e i) := Finset.sum_congr rfl fun i _ => by
            rw [Category.id_comp, Iso.inv_hom_id_app_assoc]
        _ = g v := by
            conv_rhs => rw [← e.sum_repr v, map_sum]
            simp only [map_smul, Module.Basis.coord_apply]
  refine ⟨fun V X Y => LinearEquiv.ofBijective (Φ V X Y) (hbij V X Y), fun V X Y Y' f g v => ?_,
    fun V X X' Y g f v => ?_, fun {V V'} X Y a f v => ?_⟩
  · change ψ.inv.app X ≫ _ ≫ f ≫ g = (ψ.inv.app X ≫ _ ≫ f) ≫ g
    simp only [Category.assoc]
  · change ψ.inv.app X ≫ (act.map (line V v)).app X ≫ _ ≫ f =
      g ≫ ψ.inv.app X' ≫ (act.map (line V v)).app X' ≫ f
    rw [← (act.map (line V v)).naturality_assoc g f, ← ψ.inv.naturality_assoc g]
    rfl
  · change ψ.inv.app X ≫ (act.map (line V v)).app X ≫ (act.map a).app X ≫ f =
      ψ.inv.app X ≫ (act.map (line V' (a.hom.hom v))).app X ≫ f
    have : line V v ≫ a = line V' (a.hom.hom v) := by
      apply FGModuleCat.hom_ext
      refine LinearMap.ext_ring ?_
      change a.hom.hom ((1 : k) • v) = (1 : k) • a.hom.hom v
      rw [one_smul, one_smul]
    rw [← this, act.map_comp, NatTrans.comp_app, Category.assoc]

/-- A functor of two variables whose maps out of `act V X` are the linear maps from `V` to the maps
out of `X`, naturally in the space, is additive in the space. -/
theorem additive_of_homEquiv
    (e : ∀ (V : FGModuleCat.{w} k) (X Y : C),
      ((act.obj V).obj X ⟶ Y) ≃ₗ[k] (V →ₗ[k] (X ⟶ Y)))
    (hV : ∀ {V V'} X Y (a : V ⟶ V') (f : (act.obj V').obj X ⟶ Y) v,
      e V X Y ((act.map a).app X ≫ f) v = e V' X Y f (a.hom.hom v)) (X : C) :
    (act.flip.obj X).Additive := by
  refine ⟨fun {V V' a b} => ?_⟩
  refine (e V X ((act.obj V').obj X)).injective (LinearMap.ext fun v => ?_)
  change e V X _ ((act.map (a + b)).app X) v = e V X _ ((act.map a).app X + (act.map b).app X) v
  rw [map_add, LinearMap.add_apply, ← Category.comp_id ((act.map (a + b)).app X),
    ← Category.comp_id ((act.map a).app X), ← Category.comp_id ((act.map b).app X), hV, hV, hV,
    ← map_add]
  rfl

/-- A functor of two variables whose maps out of `act V X` are the linear maps from `V` to the maps
out of `X`, naturally in the space, is linear in the space where it is additive. -/
theorem linear_of_homEquiv
    (h : ∀ X, (act.flip.obj X).Additive)
    (e : ∀ (V : FGModuleCat.{w} k) (X Y : C),
      ((act.obj V).obj X ⟶ Y) ≃ₗ[k] (V →ₗ[k] (X ⟶ Y)))
    (hV : ∀ {V V'} X Y (a : V ⟶ V') (f : (act.obj V').obj X ⟶ Y) v,
      e V X Y ((act.map a).app X ≫ f) v = e V' X Y f (a.hom.hom v)) (X : C) :
    (act.flip.obj X).Additive ∧ (act.flip.obj X).Linear k := by
  have := h X
  refine ⟨h X, ⟨fun {V V'} a c => ?_⟩⟩
  refine (e V X ((act.obj V').obj X)).injective (LinearMap.ext fun v => ?_)
  change e V X _ ((act.map (c • a)).app X) v = e V X _ (c • (act.map a).app X) v
  rw [map_smul, LinearMap.smul_apply, ← Category.comp_id ((act.map (c • a)).app X),
    ← Category.comp_id ((act.map a).app X), hV, hV, ← map_smul]
  rfl

end TensorCat
