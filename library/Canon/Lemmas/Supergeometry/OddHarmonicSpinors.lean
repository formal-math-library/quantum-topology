import Canon.Lemmas.Supergeometry.Line.Spin
import Canon.Lemmas.Supergeometry.OddLocal
import Canon.Lemmas.Supergeometry.OpenEmbeddings
import Canon.Lemmas.Supergeometry.TwistSheaf
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Harmonic spinors in dimension `0|1`

As in dimension one and two, the spinors on a closed Euclidean spin manifold of dimension zero are
the odd functions on the super Euclidean manifold that belongs to it: in a chart they are `f θ`.
There is no direction in which `f` could be differentiated, so the Dirac operator is zero and all
spinors are harmonic.  The line of the twist `T^1` is their top exterior power.

## Main definitions

* `Supermanifold.OddFamily.HarmonicSpinor Y U`: the harmonic spinors on the part of the family `Y`
  over the open set `U` of parameters.
* `Supermanifold.OddFamily.HarmonicSpinor.ofExterior Y U k`: the map from their exterior power of
  degree `k` to the sections of `T^1` over `U`.

## Main results

* `Supermanifold.OddFamily.HarmonicSpinor.bijective_ofExterior`: it is bijective if the family has
  `k` members over `U`.
* `Supermanifold.OddFamily.HarmonicSpinor.product_restrict`,
  `Supermanifold.OddFamily.HarmonicSpinor.product_pull`: it commutes with restrictions and with
  pullbacks along isometries.
* `Supermanifold.OddFamily.HarmonicSpinor.parity_product`: its values have the parity of `k`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace SuperCommAlgebra

variable {A B : SuperCommAlgebra.{u}}

/-- The even elements. -/
def evenSubalgebra (A : SuperCommAlgebra.{u}) : Subalgebra ℝ A :=
  AlgHom.equalizer A.parity.toAlgHom (.id ℝ A)

instance (A : SuperCommAlgebra.{u}) : CommRing A.evenSubalgebra where
  __ := A.evenSubalgebra.toRing
  mul_comm a b := Subtype.ext (A.even_comm a.1 b.1 a.2)

/-- The values of a homomorphism on the even elements. -/
def Hom.onEven (f : Hom A B) : A.evenSubalgebra →ₐ[ℝ] B.evenSubalgebra :=
  (f.toAlgHom.comp A.evenSubalgebra.val).codRestrict B.evenSubalgebra fun a =>
    (f.map_parity a.1).symm.trans (congrArg f.toAlgHom a.2)

theorem Hom.bijective_onEven {f : Hom A B} (h : Function.Bijective f) :
    Function.Bijective f.onEven := by
  refine ⟨fun a b e => Subtype.ext (h.1 (congrArg Subtype.val e)), fun b => ?_⟩
  obtain ⟨a, ha⟩ := h.2 b.1
  exact ⟨⟨a, h.1 ((f.map_parity a).trans ((congrArg B.parity ha).trans (b.2.trans ha.symm)))⟩,
    Subtype.ext ha⟩

end SuperCommAlgebra

namespace Supermanifold

open SuperCommAlgebra (ThetaPair OddIsometry)

variable {S T T' : Supermanifold.{u}}

theorem coeff_oddLineMap_onGlobal (r : Hom T' T) (g : OddIsometry (T'.functions ⊤))
    (x : (oddLine T).functions ⊤) : ThetaPair.coeff ((oddLineMap r g).onGlobal x) =
      g.sign * r.onGlobal (ThetaPair.coeff x) := by
  refine (map_mul (T'.restrict _).toAlgHom _ _).trans (congrArg (· * _) ?_)
  exact (T'.restrict_restrict _ _ _).trans (T'.restrict_refl _ _)

namespace OddFamily

variable {Y : OddFamily S} {U : Opens S.space} {k : ℕ} {n : ℤ}

/-- The part of the family `Y` over the open set `U` of parameters. -/
abbrev partOver (Y : OddFamily S) (U : Opens S.space) : Opens Y.total.space :=
  Opens.comap Y.proj.toContinuousMap U

/-- The harmonic spinors on the part of the family over the open set `U`: the odd functions, which
in a chart are `f θ` with a function `f` of the parameters, if these have no odd coordinates.  All
of them are harmonic, since the Dirac operator is zero in dimension zero. -/
def HarmonicSpinor (Y : OddFamily S) (U : Opens S.space := ⊤) : Type u :=
  (Y.total.functions (Y.partOver U)).oddPart

namespace HarmonicSpinor

instance : AddCommGroup (Y.HarmonicSpinor U) :=
  { AddSubgroup.toAddGroup _ with
    add_comm := fun a b => Subtype.ext (add_comm a.1 b.1) }

instance : Module (S.functions U).evenSubalgebra (Y.HarmonicSpinor U) where
  smul r a := ⟨(Y.proj.pullback U).onEven r * a.1, by
    refine (map_mul (Y.total.functions _).parity _ _).trans ?_
    rw [a.2, mul_neg]
    exact congrArg (fun x => -(x * a.1)) ((Y.proj.pullback U).onEven r).2⟩
  one_smul a := Subtype.ext ((congrArg (· * a.1) (map_one (Y.proj.pullback U).toAlgHom)).trans
    (one_mul _))
  mul_smul r s a := Subtype.ext ((congrArg (· * a.1) (map_mul (Y.proj.pullback U).toAlgHom r.1
    s.1)).trans (mul_assoc _ _ _))
  smul_zero _ := Subtype.ext (mul_zero _)
  smul_add _ _ _ := Subtype.ext (mul_add _ _ _)
  add_smul r s a := Subtype.ext ((congrArg (· * a.1) (map_add (Y.proj.pullback U).toAlgHom r.1
    s.1)).trans (add_mul _ _ _))
  zero_smul a := Subtype.ext ((congrArg (· * a.1) (map_zero (Y.proj.pullback U).toAlgHom)).trans
    (zero_mul _))

variable {f : Hom T S} {f' : Hom T' S}

theorem le_comap (e : Isometry f (line T) Y) (h : ⊤ ≤ Opens.comap f.toContinuousMap U) :
    ⊤ ≤ Opens.comap e.map.toContinuousMap (Y.partOver U) := fun t _ =>
  (congrArg (fun k : Hom (oddLine T) S => k.toContinuousMap t ∈ U) e.proj_comp).mpr
    (h (x := t) trivial)

/-- The value of a harmonic spinor on a spin frame: its pullback to the odd line is `c + θ b`, with
the value `b`. -/
def value (a : Y.HarmonicSpinor U) (e : Isometry f (line T) Y)
    (h : ⊤ ≤ Opens.comap f.toContinuousMap U) : (T.functions ⊤).evenSubalgebra :=
  ⟨ThetaPair.coeff (e.map.pullTo (le_comap e h) a.1), neg_injective (congrArg ThetaPair.coeff
    (((e.map.pullTo (le_comap e h)).map_parity a.1).symm.trans ((congrArg _ a.2).trans
      (map_neg (e.map.pullTo (le_comap e h)).toAlgHom a.1))))⟩

theorem value_comp (a : Y.HarmonicSpinor U) {e : Isometry f (line T) Y}
    {e' : Isometry f' (line T') Y} {r : Hom T' T} {g : OddIsometry (T'.functions ⊤)}
    (he : e'.map = e.map.comp (oddLineMap r g)) (h : ⊤ ≤ Opens.comap f.toContinuousMap U)
    (h' : ⊤ ≤ Opens.comap f'.toContinuousMap U) :
    a.value e' h' = ⟨g.sign, g.parity_sign⟩ * r.onGlobal.onEven (a.value e h) :=
  Subtype.ext <| by
    have k := congrArg (fun p : SuperCommAlgebra.Hom _ _ => p a.1)
      ((Hom.pullTo_congr he (le_comap e' h') (le_comap e' h' |>.trans (he ▸ le_rfl))).trans
        (e.map.pullTo_comp_pullTo (oddLineMap r g) (le_comap e h) (map_top _).ge).symm)
    exact (congrArg ThetaPair.coeff k).trans (coeff_oddLineMap_onGlobal r g _)

theorem value_add (a b : Y.HarmonicSpinor U) (e : Isometry f (line T) Y)
    (h : ⊤ ≤ Opens.comap f.toContinuousMap U) :
    (a + b).value e h = a.value e h + b.value e h :=
  Subtype.ext (congrArg ThetaPair.coeff (map_add (e.map.pullTo (le_comap e h)).toAlgHom a.1 b.1))

theorem value_smul (r : (S.functions U).evenSubalgebra) (a : Y.HarmonicSpinor U)
    (e : Isometry f (line T) Y) (h : ⊤ ≤ Opens.comap f.toContinuousMap U) :
    (r • a).value e h = (f.pullTo h).onEven r * a.value e h :=
  Subtype.ext <| by
    have k : e.map.pullTo (le_comap e h) (Y.proj.pullback U r.1) =
        (T.functions ⊤).inclOdd (f.pullTo h r.1) := by
      refine (congrArg (e.map.pullTo (le_comap e h)) (Y.total.restrict_refl _ _).symm).trans ?_
      refine (congrArg (fun p : SuperCommAlgebra.Hom _ _ => p r.1) ((Y.proj.pullTo_comp_pullTo e.map
        le_rfl (le_comap e h)).trans ((Hom.pullTo_congr e.proj_comp _ fun _ hx => h hx).trans
          (f.pullTo_comp_pullTo (oddLineProj T) h le_rfl).symm))).trans ?_
      exact (oddLine T).restrict_refl _ _
    refine (congrArg ThetaPair.coeff ((map_mul (e.map.pullTo (le_comap e h)).toAlgHom _ _).trans
      (congrArg (· * _) k))).trans ?_
    refine (congrArg₂ (· + ·) (zero_mul _) (congrArg (· * _) ?_)).trans (zero_add _)
    exact ((f.pullTo h).onEven r).2

/-- The values of `k` harmonic spinors in a frame with `k` members. -/
def values (a : Fin k → Y.HarmonicSpinor U) (φ : Y.Frame T k) (h : φ.IsOver U) :
    Matrix (Fin k) (Fin k) (T.functions ⊤).evenSubalgebra :=
  .of fun i j => (a i).value (φ.map j) h

/-- A change of the frame multiplies the determinant of the values by the multiplier of `T^1`. -/
theorem det_values_of_isChange (a : Fin k → Y.HarmonicSpinor U) {φ : Y.Frame T k}
    {φ' : Y.Frame T' k} {r : Hom T' T} {σ : Equiv.Perm (Fin k)}
    {g : Fin k → OddIsometry (T'.functions ⊤)} (hc : φ.IsChange φ' r σ g) (h : φ.IsOver U)
    (h' : φ'.IsOver U) : (values a φ' h').det.1 =
      twistFactor 1 σ g * r.onGlobal (values a φ h).det.1 := by
  let ε (j : Fin k) : (T'.functions ⊤).evenSubalgebra := ⟨(g j).sign, (g j).parity_sign⟩
  have e : values a φ' h' = .of fun i j => ε j *
      (r.onGlobal.onEven.toRingHom.mapMatrix (values a φ h)).submatrix id σ i j :=
    Matrix.ext fun i j => (a i).value_comp (hc.2 j) h h'
  have k : (values a φ' h').det = ((Equiv.Perm.sign σ : ℤ) : (T'.functions ⊤).evenSubalgebra) *
      (List.ofFn ε).prod * r.onGlobal.onEven (values a φ h).det := by
    rw [List.prod_ofFn, mul_assoc, mul_left_comm]
    exact (congrArg Matrix.det e).trans ((Matrix.det_mul_row ε _).trans
      (congrArg (_ * ·) ((Matrix.det_permute' σ _).trans
        (congrArg (_ * ·) (r.onGlobal.onEven.toRingHom.map_det _).symm))))
  refine (congrArg Subtype.val k).trans (congrArg (· * _) ?_)
  rw [twistFactor, Int.natAbs_one, pow_one]
  refine congrArg (_ * ·) ((map_list_prod (T'.functions ⊤).evenSubalgebra.val _).trans ?_)
  rw [List.map_ofFn]
  rfl

theorem values_update (a : Fin k → Y.HarmonicSpinor U) (i : Fin k) (x : Y.HarmonicSpinor U)
    (φ : Y.Frame T k) (h : φ.IsOver U) : values (Function.update a i x) φ h =
      (values a φ h).updateRow i fun j => x.value (φ.map j) h :=
  Matrix.ext fun i' j => by
    rcases eq_or_ne i' i with rfl | hi
    · rw [Matrix.updateRow_self]
      exact congrArg (fun x : Y.HarmonicSpinor U => x.value (φ.map j) h)
        (Function.update_self _ _ _)
    · rw [Matrix.updateRow_ne hi]
      exact congrArg (fun x : Y.HarmonicSpinor U => x.value (φ.map j) h)
        (Function.update_of_ne hi _ _)

/-- The exterior product of `k` harmonic spinors as a section of the twist `T^1`: its coefficient in
a frame with `k` members is the determinant of the values of the spinors. -/
def product (a : Fin k → Y.HarmonicSpinor U) : Y.TwistSection 1 U where
  coeff {_ k'} φ h := if hk : k' = k then (values (a ∘ Fin.cast hk) φ h).det.1 else 0
  coeff_change {_ _ k'} φ φ' f σ e hb he h h' := by
    choose g hg using fun i => exists_eq_lineIsometry (e i)
    obtain rfl := funext hg
    rw [multiplier_lineIsometry]
    split_ifs with hk
    · exact det_values_of_isChange _ ⟨hb, he⟩ h h'
    · exact ((mul_zero _).symm.trans (congrArg _ (map_zero f.onGlobal.toAlgHom).symm))

theorem coeff_product (a : Fin k → Y.HarmonicSpinor U) (φ : Y.Frame T k) (h : φ.IsOver U) :
    (product a).coeff φ h = (values a φ h).det.1 :=
  dif_pos rfl

theorem product_ext {a : Fin k → Y.HarmonicSpinor U} {s : Y.TwistSection 1 U}
    (h : ∀ {T : Supermanifold.{u}} (φ : Y.Frame T k) (h : φ.IsOver U),
      (values a φ h).det.1 = s.coeff φ h)
    (h' : ∀ {T : Supermanifold.{u}} {k' : ℕ} (φ : Y.Frame T k') (h : φ.IsOver U), k' ≠ k →
      s.coeff φ h = 0) : product a = s :=
  TwistSection.ext fun {T k'} φ hφ => by
    by_cases hk : k' = k
    · subst hk
      exact (coeff_product a φ hφ).trans (h φ hφ)
    · exact (dif_neg hk).trans (h' φ hφ hk).symm

theorem coeff_product_of_ne (a : Fin k → Y.HarmonicSpinor U) {k' : ℕ} (hk : k' ≠ k)
    (φ : Y.Frame T k') (h : φ.IsOver U) : (product a).coeff φ h = 0 :=
  dif_neg hk

variable (Y U k) in
/-- The exterior product of `k` harmonic spinors, an alternating map that is linear over the even
functions. -/
def wedge : Y.HarmonicSpinor U [⋀^Fin k]→ₗ[(S.functions U).evenSubalgebra] Y.TwistSection 1 U where
  toFun := product
  map_update_add' {inst} a i x y := by
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    refine product_ext (fun φ h => ?_) fun φ h hk => ?_
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (coeff_product _ φ h) (coeff_product _ φ h)).symm
      rw [values_update, values_update, values_update]
      exact congrArg Subtype.val ((congrArg (fun r => ((values a φ h).updateRow i r).det)
        (funext fun j => value_add x y _ h)).trans (Matrix.det_updateRow_add _ _ _ _))
    · exact (congrArg₂ (· + ·) (coeff_product_of_ne _ hk φ h)
        (coeff_product_of_ne _ hk φ h)).trans (add_zero _)
  map_update_smul' {inst} a i r x := by
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    refine product_ext (fun φ h => ?_) fun φ h hk => ?_
    · refine Eq.trans ?_ (congrArg (φ.base.pullTo h r.1 * ·) (coeff_product _ φ h)).symm
      rw [values_update, values_update]
      exact congrArg Subtype.val ((congrArg (fun r => ((values a φ h).updateRow i r).det)
        (funext fun j => value_smul r x _ h)).trans (Matrix.det_updateRow_smul _ _ _ _))
    · exact (congrArg (φ.base.pullTo h r.1 * ·) (coeff_product_of_ne _ hk φ h)).trans (mul_zero _)
  map_eq_zero_of_eq' a i j h hij := product_ext (fun φ hφ => congrArg Subtype.val
    (Matrix.det_zero_of_row_eq hij (funext fun l => congrArg
      (fun x : Y.HarmonicSpinor U => x.value (φ.map l) hφ) h))) fun _ _ _ => rfl

/-- The functions on the part of a family over an open set with a frame are the families of
functions on the odd lines of the frame. -/
theorem bijective_pullTo (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U) (h : φ.IsOver U) :
    Function.Bijective fun (a : Y.total.functions (Y.partOver U)) (i : Fin k) =>
      (φ.map i).map.pullTo (W := (⊤ : Opens (oddLine (S.sub U)).space))
        (le_comap (φ.map i) h) a := by
  have hp (i) (t : U) : Y.proj ((φ.map i).map t) = t.1 :=
    (congrArg (fun k : Hom (oddLine (S.sub U)) S => k t) (φ.map i).proj_comp).trans
      (congrArg (fun k : Hom (S.sub U) S => k t) hφ)
  have he (i) : (φ.map i).map.IsOpenEmbeddingOn ⊤ :=
    (φ.map i).isOpenEmbeddingOn (hφ ▸ isOpenEmbeddingOn_incl U) fun t t' e =>
      Subtype.ext ((hp i t).symm.trans ((congrArg Y.proj e).trans (hp i t')))
  let V (i : ULift.{u} (Fin k)) : Opens Y.total.space :=
    ⟨range (φ.map i.1).map, (he i.1).isOpenEmbedding.isOpen_range⟩
  have hV (i) : V i ≤ Y.partOver U := by
    rintro _ ⟨t, rfl⟩
    exact le_comap (φ.map i.1) h (x := t) trivial
  have hU (y) (hy : y ∈ Y.partOver U) : ∃ i, y ∈ V i := by
    obtain ⟨i, hi, -⟩ := φ.2 ⟨Y.proj y, hy⟩ y (congrArg (fun k : Hom (S.sub U) S =>
      k ⟨Y.proj y, hy⟩) hφ).symm
    exact ⟨⟨i⟩, _, hi⟩
  have hb (i) : Function.Bijective ((φ.map i.1).map.pullTo (V := V i)
      (W := (⊤ : Opens (oddLine (S.sub U)).space)) fun t _ => ⟨t, rfl⟩) :=
    (FurtherNotions.Superfamily.functionsEquiv _ (le_antisymm le_top fun t _ => ⟨t, rfl⟩ :
      Opens.comap (φ.map i.1).map.toContinuousMap (V i) = ⊤)).bijective.comp
        ((he i.1).bijective_pullback subset_rfl)
  have hr (i) (a : Y.total.functions (Y.partOver U)) : (φ.map i.1).map.pullTo (V := V i)
      (W := (⊤ : Opens (oddLine (S.sub U)).space)) (fun t _ => ⟨t, rfl⟩)
        (Y.total.restrict (hV i) a) = (φ.map i.1).map.pullTo (le_comap (φ.map i.1) h) a :=
    congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a) ((φ.map i.1).map.pullTo_comp_restrict _ _)
  refine ⟨fun a b e => ?_, fun x => ?_⟩
  · refine (existsUnique_glue hV hU (fun i => Y.total.restrict (hV i) a) fun i j =>
      (Y.total.restrict_restrict _ _ _).trans (Y.total.restrict_restrict _ _ _).symm).unique
        (fun _ => rfl) fun i => (hb i).1 ?_
    exact (hr i b).trans ((congrFun e i.1).symm.trans (hr i a).symm)
  · choose s hs using fun i : ULift.{u} (Fin k) => (hb i).2 (x i.1)
    obtain ⟨a, ha, -⟩ := existsUnique_glue hV hU s fun i j => by
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · refine eq_of_locally_eq fun y hy => (hij ?_).elim
        obtain ⟨⟨t, ht⟩, t', ht'⟩ := hy
        obtain rfl : t = t' := Subtype.ext ((hp i.1 t).symm.trans ((congrArg Y.proj
          (ht.trans ht'.symm)).trans (hp j.1 t')))
        exact ULift.ext _ _ ((φ.2 t y ((congrArg Y.proj ht).symm.trans ((hp i.1 t).trans
          (congrArg (fun k : Hom (S.sub U) S => k t) hφ).symm))).unique ht ht')
    exact ⟨a, funext fun i => (hr ⟨i⟩ a).symm.trans ((congrArg _ (ha ⟨i⟩)).trans (hs ⟨i⟩))⟩

/-- Over a manifold without odd coordinates a harmonic spinor is a family of functions, its values
in a frame. -/
theorem bijective_value (hS : S.oddDim = 0) (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U)
    (h : φ.IsOver U) :
    Function.Bijective fun (a : Y.HarmonicSpinor U) (i : Fin k) => a.value (φ.map i) h := by
  have hb := bijective_pullTo φ hφ h
  refine ⟨fun a b e => Subtype.ext (hb.1 (funext fun i => ?_)), fun b => ?_⟩
  · have k (a : Y.HarmonicSpinor U) :
        ThetaPair.const ((φ.map i).map.pullTo (le_comap (φ.map i) h) a.1) = 0 :=
      eq_zero_of_odd (S := S.sub U) hS (congrArg ThetaPair.const
        ((((φ.map i).map.pullTo (le_comap (φ.map i) h)).map_parity a.1).symm.trans
          ((congrArg _ a.2).trans (map_neg ((φ.map i).map.pullTo (le_comap (φ.map i) h)).toAlgHom
            a.1))))
    exact ThetaPair.ext ((k a).trans (k b).symm) (congrArg Subtype.val (congrFun e i))
  · obtain ⟨a, ha⟩ := hb.2 fun i => ThetaPair.mk 0 (b i).1
    refine ⟨⟨a, hb.1 (funext fun i => ?_)⟩, funext fun i => Subtype.ext ?_⟩
    · have k := congrFun ha i
      refine (((φ.map i).map.pullTo (le_comap (φ.map i) h)).map_parity a).trans (Eq.trans ?_
        (map_neg ((φ.map i).map.pullTo (le_comap (φ.map i) h)).toAlgHom a).symm)
      refine (congrArg _ k).trans (Eq.trans ?_ (congrArg Neg.neg k).symm)
      exact ThetaPair.ext ((map_zero _).trans neg_zero.symm) (congrArg Neg.neg (b i).2)
    · exact congrArg ThetaPair.coeff (congrFun ha i)

/-- The restriction of a harmonic spinor to the part over a smaller open set. -/
def restrict {V : Opens S.space} (hU : U ≤ V) (a : Y.HarmonicSpinor V) : Y.HarmonicSpinor U :=
  ⟨Y.total.restrict (OrderHomClass.mono (Opens.comap Y.proj.toContinuousMap) hU) a.1,
    ((Y.total.restrict _).map_parity a.1).symm.trans ((congrArg _ a.2).trans
      (map_neg (Y.total.restrict _).toAlgHom a.1))⟩

theorem value_restrict {V : Opens S.space} (hU : U ≤ V) (a : Y.HarmonicSpinor V)
    (e : Isometry f (line T) Y) (h : ⊤ ≤ Opens.comap f.toContinuousMap U) :
    (a.restrict hU).value e h = a.value e fun _ ht => hU (h ht) :=
  Subtype.ext (congrArg ThetaPair.coeff (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a.1)
    (e.map.pullTo_comp_restrict _ _)))

/-- The exterior product commutes with restrictions. -/
theorem product_restrict {V : Opens S.space} (hU : U ≤ V) (a : Fin k → Y.HarmonicSpinor V) :
    product (fun i => (a i).restrict hU) = (product a).restrict hU :=
  product_ext (fun φ h => Eq.trans (congrArg (fun m : Matrix _ _ _ => m.det.1)
    (Matrix.ext fun i j => (a i).value_restrict hU (φ.map j) h)) (coeff_product a φ _).symm)
      fun φ _ hk => coeff_product_of_ne a hk φ _

/-- The exterior product of `k` harmonic spinors has the parity of `k`. -/
theorem parity_product (a : Fin k → Y.HarmonicSpinor U) :
    (product a).parity = ((-1) ^ k : S.functions U) • product a := by
  refine TwistSection.ext fun {T k'} φ h => ?_
  by_cases hk : k' = k
  · subst hk
    have e : φ.base.pullTo h ((-1) ^ k') = (-1) ^ k' :=
      (map_pow (φ.base.pullTo h).toAlgHom _ _).trans (congrArg (· ^ k')
        ((map_neg (φ.base.pullTo h).toAlgHom 1).trans (congrArg Neg.neg
          (map_one (φ.base.pullTo h).toAlgHom))))
    refine (congrArg₂ (· * ·) ?_ ?_).trans (congrArg (· * _) e.symm)
    · rw [Int.natAbs_one, one_mul]
    · rw [coeff_product]
      exact (values a φ h).det.2
  · refine (congrArg (fun x => _ * (T.functions ⊤).parity x) (coeff_product_of_ne a hk φ h)).trans
      (Eq.trans ?_ (congrArg (φ.base.pullTo h _ * ·) (coeff_product_of_ne a hk φ h)).symm)
    rw [map_zero, mul_zero, mul_zero]

section Pull

variable {S' : Supermanifold.{u}} {Y' : OddFamily S'} {q : Hom S' S}

/-- The pullback of a harmonic spinor along an isometry. -/
def pull (i : Isometry q Y' Y) (a : Y.HarmonicSpinor U) :
    Y'.HarmonicSpinor (Opens.comap q.toContinuousMap U) :=
  have hi : Y'.partOver (Opens.comap q.toContinuousMap U) ≤
      Opens.comap i.map.toContinuousMap (Y.partOver U) := fun y hy =>
    (congrArg (fun k : Hom Y'.total S => k y ∈ U) i.proj_comp).mpr hy
  ⟨i.map.pullTo hi a.1, ((i.map.pullTo hi).map_parity a.1).symm.trans ((congrArg _ a.2).trans
    (map_neg (i.map.pullTo hi).toAlgHom a.1))⟩

theorem value_pull (i : Isometry q Y' Y) (a : Y.HarmonicSpinor U) {f : Hom T S'}
    (e : Isometry f (line T) Y')
    (h : ⊤ ≤ Opens.comap f.toContinuousMap (Opens.comap q.toContinuousMap U)) :
    (a.pull i).value e h = a.value (i.comp e) h :=
  Subtype.ext (congrArg ThetaPair.coeff (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a.1)
    (i.map.pullTo_comp_pullTo e.map _ _)))

/-- The exterior product commutes with pullbacks along isometries. -/
theorem product_pull {i : Isometry q Y' Y} (hi : i.IsFibrewise) (a : Fin k → Y.HarmonicSpinor U) :
    product (fun j => (a j).pull i) = hi.pull (product a) :=
  product_ext (fun φ h => Eq.trans (congrArg (fun m : Matrix _ _ _ => m.det.1)
    (Matrix.ext fun j l => (a j).value_pull i (φ.map l) h)) (coeff_product a (hi.frame φ) _).symm)
      fun φ _ hk => coeff_product_of_ne a hk (hi.frame φ) _

end Pull

theorem bijective_pullTo_incl (h : ⊤ ≤ Opens.comap (S.incl U).toContinuousMap U) :
    Function.Bijective ((S.incl U).pullTo h) :=
  (FurtherNotions.Superfamily.functionsEquiv (S.sub U) (le_antisymm le_top h)).bijective.comp
    ((isOpenEmbeddingOn_incl U).bijective_pullback fun x hx => ⟨⟨x, hx⟩, rfl⟩)

theorem bijective_val_even (hS : S.oddDim = 0) :
    Function.Bijective (Subtype.val : (S.functions U).evenSubalgebra → S.functions U) :=
  ⟨Subtype.val_injective, fun a =>
    have h : (S.functions U).parity a = a := sub_eq_zero.1 (eq_zero_of_odd hS (by
      rw [map_sub, (S.functions U).parity_parity, neg_sub]))
    ⟨⟨a, h⟩, rfl⟩⟩

section Frame

variable (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U) (h : φ.IsOver U)

include hφ in
theorem bijective_pullTo_base : Function.Bijective (φ.base.pullTo h) := by
  have h' : ⊤ ≤ Opens.comap (S.incl U).toContinuousMap U := hφ ▸ h
  rw [Hom.pullTo_congr hφ h h']
  exact bijective_pullTo_incl h'

/-- The functions on an open set are those on the corresponding supermanifold. -/
def pullEquiv : (S.functions U).evenSubalgebra ≃ₐ[ℝ] ((S.sub U).functions ⊤).evenSubalgebra :=
  .ofBijective (φ.base.pullTo h).onEven
    (SuperCommAlgebra.Hom.bijective_onEven (bijective_pullTo_base φ hφ h))

variable (hS : S.oddDim = 0)

/-- The values in a frame, as functions on the parameters. -/
def valueEquiv : Y.HarmonicSpinor U ≃ₗ[(S.functions U).evenSubalgebra]
    (Fin k → (S.functions U).evenSubalgebra) :=
  .ofBijective
    { toFun := fun a i => (pullEquiv φ hφ h).symm (a.value (φ.map i) h)
      map_add' := fun a b => funext fun _ => (congrArg _ (value_add a b _ h)).trans (map_add _ _ _)
      map_smul' := fun r a => funext fun _ => (congrArg _ (value_smul r a _ h)).trans
        ((map_mul _ _ _).trans (congrArg (· * _) ((pullEquiv φ hφ h).symm_apply_apply r))) }
    ((Equiv.piCongrRight fun _ => (pullEquiv φ hφ h).symm.toEquiv).bijective.comp
      (bijective_value hS φ hφ h))

/-- A frame gives a basis of the harmonic spinors. -/
def basis : Module.Basis (Fin k) (S.functions U).evenSubalgebra (Y.HarmonicSpinor U) :=
  .ofEquivFun (valueEquiv φ hφ h hS)

theorem values_basis : values (basis φ hφ h hS) φ h = 1 := Matrix.ext fun i j => by
  have e := congrFun ((valueEquiv φ hφ h hS).apply_symm_apply (Pi.single i 1)) j
  refine ((pullEquiv φ hφ h).symm_apply_eq.1 ((congrArg (fun a : Y.HarmonicSpinor U =>
    (pullEquiv φ hφ h).symm (a.value (φ.map j) h)) ?_).trans e)).trans ?_
  · exact congrFun (Module.Basis.coe_ofEquivFun _) i
  · rw [Pi.single_apply, Matrix.one_apply, apply_ite (pullEquiv φ hφ h), map_one, map_zero]
    exact if_congr eq_comm rfl rfl

include hφ hS in
/-- A linear map from a line to the sections of a twist is bijective if it sends a basis to the
section with the coefficient one in a frame. -/
theorem bijective_of_basis {M : Type*} [AddCommGroup M] [Module (S.functions U).evenSubalgebra M]
    (B : Module.Basis Unit (S.functions U).evenSubalgebra M)
    (L : M →ₗ[(S.functions U).evenSubalgebra] Y.TwistSection n U)
    (hL : (L (B ())).coeff φ h = 1) : Function.Bijective L := by
  refine ((TwistSection.bijective_coeff_sub n φ hφ h).of_comp_iff' L).1 ?_
  have e : (fun s : Y.TwistSection n U => s.coeff φ h) ∘ L =
      fun w => φ.base.pullTo h (B.equivFun w ()).1 := funext fun w => by
    have hw : B.equivFun w () • B () = w := by
      simpa using B.sum_equivFun w
    refine (congrArg (fun w => (L w).coeff φ h) hw.symm).trans ?_
    rw [map_smul]
    exact (congrArg (φ.base.pullTo h _ * ·) hL).trans (mul_one _)
  rw [e]
  exact (bijective_pullTo_base φ hφ h).comp ((bijective_val_even hS).comp
    ((Equiv.funUnique Unit _).bijective.comp B.equivFun.bijective))

variable (Y U k) in
/-- The exterior products of `k` harmonic spinors as sections of the twist `T^1`. -/
def ofExterior : ⋀[(S.functions U).evenSubalgebra]^k (Y.HarmonicSpinor U)
    →ₗ[(S.functions U).evenSubalgebra] Y.TwistSection 1 U :=
  exteriorPower.alternatingMapLinearEquiv (wedge Y U k)

theorem ofExterior_ιMulti (a : Fin k → Y.HarmonicSpinor U) :
    ofExterior Y U k (exteriorPower.ιMulti _ k a) = product a :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

include hφ hS in
/-- The exterior product of the basis that belongs to a frame is a basis of the top exterior
power. -/
theorem exists_basis_exteriorPower : ∃ B : Module.Basis Unit (S.functions U).evenSubalgebra
    (⋀[(S.functions U).evenSubalgebra]^k (Y.HarmonicSpinor U)),
      (ofExterior Y U k (B ())).coeff φ h = 1 := by
  have hs (s : Set.powersetCard (Fin k) k) : ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = id := by
    refine ((OrderEmbedding.strictMono _).range_inj strictMono_id).1 ?_
    rw [range_id, (Finite.injective_iff_surjective.1 (RelEmbedding.injective _)).range_eq]
  have : Unique (Set.powersetCard (Fin k) k) :=
    { default := ⟨Finset.univ, by simp⟩
      uniq := fun s => Subtype.ext (Finset.eq_univ_of_card _ (s.2.trans (by simp))) }
  refine ⟨((basis φ hφ h hS).exteriorPower k).reindex (Equiv.ofUnique _ Unit), ?_⟩
  rw [Module.Basis.reindex_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family, hs,
    Function.comp_id, ofExterior_ιMulti, coeff_product, values_basis, Matrix.det_one]
  rfl

end Frame

theorem isOver_of_eq {φ : Y.Frame (S.sub U) k} (hφ : φ.base = S.incl U) : φ.IsOver U := by
  rw [Frame.IsOver, hφ]
  exact fun t _ => t.2

/-- The line of the twist `T^1` on a family of closed Euclidean manifolds of dimension `0|1` is the
top exterior power of the harmonic spinors. -/
theorem bijective_ofExterior (hS : S.oddDim = 0) (φ : Y.Frame (S.sub U) k)
    (hφ : φ.base = S.incl U) : Function.Bijective (ofExterior Y U k) :=
  have h := isOver_of_eq hφ
  let ⟨B, hB⟩ := exists_basis_exteriorPower φ hφ h hS
  bijective_of_basis φ hφ h hS B _ hB

end HarmonicSpinor

end OddFamily

end Supermanifold

end
