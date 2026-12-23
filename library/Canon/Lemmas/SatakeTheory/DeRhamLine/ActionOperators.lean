import Canon.Lemmas.SatakeTheory.GroundLinear.UnderlyingComplexes

/-!
# The action on the underlying complexes

Over a field `k` an algebra `A` acts on the semifree complexes beneath the members of a tuple, by
multiplication on the complexes of `A`-modules.  An element of `A` also acts by a derivation, which
is zero on the complexes of `k`-modules.

## Main definitions and results

* `SatakeTheory.ActionEntry.operator b e`, with `SatakeTheory.ActionTuple.toComplexes_map_operator`;
* `SatakeTheory.ActionEntry.derivation b e`, with
  `SatakeTheory.ActionTuple.toComplexes_map_derivation`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

namespace ActionEntry

/-- The action of an element of `A` on the underlying complex of a member. -/
def operator (b : A) (e : ActionEntry k A) : e.underlying.toDGModule ⟶ e.underlying.toDGModule :=
  e.underlyingIso.inv ≫ scaleHom b e ≫ e.underlyingIso.hom

/-- On a complex of `k`-modules the action is trivial. -/
theorem operator_of_left (b : A) {e : ActionEntry k A} (h : e.isRight = false) :
    operator b e = 𝟙 _ := by
  match e with
  | .inl _ => rfl
  | .inr _ => exact absurd h (by simp)

/-- Two elements `x` and `y` with `y x = x y + 1` satisfy this relation on the
underlying complex. -/
theorem operator_comm {x y : A} (h : y * x = x * y + 1) (K : ChainComplex (ModuleCat.{u} A) ℤ) :
    operator (k := k) x (.inr K) ≫ operator y (.inr K) =
      operator y (.inr K) ≫ operator x (.inr K) + 𝟙 _ := by
  have h' : scaleHom (k := k) x (.inr K) ≫ scaleHom y (.inr K) =
      scaleHom y (.inr K) ≫ scaleHom x (.inr K) + 𝟙 _ := DGModule.hom_ext fun u => by
    rw [DGModule.comp_apply, DGModule.add_apply, DGModule.comp_apply, scaleHom_apply,
      scaleHom_apply, scaleHom_apply, scaleHom_apply, ← scalar_mul, ← scalar_mul, h,
      scalar_add _ _ rfl, scalar_one]
    rfl
  simp only [operator, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (scaleHom x _), h', Preadditive.add_comp, Preadditive.comp_add,
    Category.id_comp, Iso.inv_hom_id, Category.assoc]

/-- An element of `A` acting as a derivation of the tensor product with complexes of `k`-modules:
on these it is zero. -/
def derivation (b : A) :
    ∀ e : ActionEntry k A, e.underlying.toDGModule ⟶ e.underlying.toDGModule
  | .inl _ => 0
  | .inr K => operator b (.inr K)

theorem derivation_of_left (b : A) {e : ActionEntry k A} (h : e.isRight = false) :
    derivation b e = 0 := by
  match e with
  | .inl _ => rfl
  | .inr _ => exact absurd h (by simp)

theorem derivation_of_right (b : A) {e : ActionEntry k A} (h : e.isRight) :
    derivation b e = operator b e := by
  match e with
  | .inl _ => exact absurd h (by simp)
  | .inr _ => rfl

end ActionEntry

namespace ActionTuple

variable {X Y : ActionTuple k A} (F : X ⟶ Y)

theorem toComplexes_map_indexHom : ((toComplexes k A).map F).1.indexHom = F.1.indexHom :=
  (Category.id_comp (F.1.indexHom ≫ 𝟙 Y.index)).trans (Category.comp_id F.1.indexHom)

/-- The values on the underlying complexes. -/
theorem toComplexes_map_maps (j : Fin Y.index.card)
    (x : ∀ a, ((X.obj a).underlying.toDGModule).Homog) :
    (((toComplexes k A).map F).1.maps j).toFun x = (Y.obj j).underlyingIso.hom.toLinearMap
      ((F.1.maps j).toFun fun a => applyHomog (X.obj a).underlyingIso.inv (x a)) :=
  (familyHom_comp_maps (fun a => (X.obj a).underlyingIso.inv)
    (F.1 ≫ (Y.toComplexesIso).hom) j x).trans
    (comp_familyHom_maps F.1 (fun a => (Y.obj a).underlyingIso.hom) j _)

/-- The maps of underlying complexes keep the action of `A`. -/
theorem toComplexes_map_operator (b : A) (j : Fin Y.index.card)
    (x : ∀ a, ((X.obj a).underlying.toDGModule).Homog) :
    (((toComplexes k A).map F).1.maps j).toFun (fun a => applyHomog ((X.obj a).operator b) (x a)) =
      ((Y.obj j).operator b).toLinearMap ((((toComplexes k A).map F).1.maps j).toFun x) := by
  have hX : ∀ a (u : ((X.obj a).underlying.toDGModule).Homog),
      applyHomog (X.obj a).underlyingIso.inv (applyHomog ((X.obj a).operator b) u) =
        ActionEntry.scale b (applyHomog (X.obj a).underlyingIso.inv u) := fun a u => by
    refine DGModule.Homog.ext rfl ?_
    refine Eq.trans ?_ (ActionEntry.scaleHom_apply b (X.obj a) _)
    exact congrArg (fun f : (X.obj a).underlying.toDGModule ⟶ (X.obj a).toDGModule =>
      f.toLinearMap u.val) (show (X.obj a).operator b ≫ (X.obj a).underlyingIso.inv =
        (X.obj a).underlyingIso.inv ≫ ActionEntry.scaleHom b (X.obj a) by
          simp only [ActionEntry.operator, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  have hY : ∀ u : (Y.obj j).toDGModule.carrier,
      ((Y.obj j).operator b).toLinearMap ((Y.obj j).underlyingIso.hom.toLinearMap u) =
        (Y.obj j).underlyingIso.hom.toLinearMap (ActionEntry.scalar b (Y.obj j) u) := fun u => by
    rw [← ActionEntry.scaleHom_apply]
    exact congrArg (fun f : (Y.obj j).toDGModule ⟶ (Y.obj j).underlying.toDGModule =>
      f.toLinearMap u) (show (Y.obj j).underlyingIso.hom ≫ (Y.obj j).operator b =
        ActionEntry.scaleHom b (Y.obj j) ≫ (Y.obj j).underlyingIso.hom by
          simp only [ActionEntry.operator, Iso.hom_inv_id_assoc])
  refine (toComplexes_map_maps F j _).trans (Eq.trans ?_
    (congrArg ((Y.obj j).operator b).toLinearMap (toComplexes_map_maps F j x)).symm)
  rw [hY, ← (F.2 j).2]
  exact congrArg (fun z => (Y.obj j).underlyingIso.hom.toLinearMap ((F.1.maps j).toFun z))
    (funext fun a => hX a (x a))

/-- No complex of `A`-modules goes to a complex of `k`-modules. -/
theorem isRight_of_left {j : Fin Y.index.card} (h : (Y.obj j).isRight = false)
    {a : Fin X.index.card} (ha : a ∈ fibre F.1.indexHom j) : (X.obj a).isRight = false := by
  have h0 := (F.2 j).1
  rw [h] at h0
  have := Finset.sum_eq_zero_iff.1 h0 a ha
  exact Bool.toNat_eq_zero.1 this

/-- Of the members that go to a complex of `A`-modules, at most one is a complex of `A`-modules. -/
theorem isRight_or {j : Fin Y.index.card} {a b : Fin X.index.card}
    (ha : a ∈ fibre F.1.indexHom j) (hb : b ∈ fibre F.1.indexHom j) (hab : a ≠ b) :
    (X.obj a).isRight = false ∨ (X.obj b).isRight = false := by
  by_contra h
  push Not at h
  rw [Ne, Bool.not_eq_false, Ne, Bool.not_eq_false] at h
  have h2 : ∑ c ∈ {a, b}, (X.obj c).isRight.toNat ≤
      ∑ c ∈ fibre F.1.indexHom j, (X.obj c).isRight.toNat :=
    Finset.sum_le_sum_of_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
  rw [Finset.sum_pair hab, h.1, h.2, (F.2 j).1] at h2
  exact absurd (h2.trans (Bool.toNat_le _)) (by decide)

/-- A complex of `A`-modules goes to each complex of `A`-modules. -/
theorem exists_isRight {j : Fin Y.index.card} (h : (Y.obj j).isRight) :
    ∃ a ∈ fibre F.1.indexHom j, (X.obj a).isRight := by
  by_contra h'
  push Not at h'
  have h0 := (F.2 j).1
  rw [h, Finset.sum_eq_zero fun a ha => by
    rw [Bool.eq_false_of_not_eq_true (h' a ha)]; rfl] at h0
  exact absurd h0 (by decide)

/-- The maps of underlying complexes keep the action of `A` by derivations. -/
theorem toComplexes_map_derivation (b : A) (j : Fin Y.index.card)
    (x : ∀ a, ((X.obj a).underlying.toDGModule).Homog) :
    ((Y.obj j).derivation b).toLinearMap ((((toComplexes k A).map F).1.maps j).toFun x) =
      ∑ a ∈ fibre ((toComplexes k A).map F).1.indexHom j, (((toComplexes k A).map F).1.maps j).toFun
        (DGModule.slot x a (applyHomog ((X.obj a).derivation b) (x a))) := by
  let f := ((toComplexes k A).map F).1.maps j
  have hfib : fibre ((toComplexes k A).map F).1.indexHom j = fibre F.1.indexHom j :=
    congrArg (fun α : X.index ⟶ Y.index => fibre α j) (toComplexes_map_indexHom F)
  have h0 : ∀ a ∈ fibre ((toComplexes k A).map F).1.indexHom j, (X.obj a).isRight = false →
      f.toFun (DGModule.slot x a (applyHomog ((X.obj a).derivation b) (x a))) = 0 :=
    fun a ha h => by
      refine (congrArg (fun z => f.toFun (DGModule.slot x a z)) ?_).trans
        (f.inSlot ha x (x a).degree).map_zero
      exact DGModule.Homog.ext rfl (congrArg (fun g : (X.obj a).underlying.toDGModule ⟶ _ =>
        g.toLinearMap (x a).val) (ActionEntry.derivation_of_left b h))
  by_cases h : (Y.obj j).isRight
  · obtain ⟨a₀, ha₀, hr⟩ := exists_isRight F h
    have hleft : ∀ a ∈ fibre ((toComplexes k A).map F).1.indexHom j, a ≠ a₀ →
        (X.obj a).isRight = false := fun a ha hne =>
      (isRight_or F (hfib ▸ ha) ha₀ hne).resolve_right (by rw [hr]; decide)
    refine Eq.trans ?_ (Finset.sum_eq_single a₀ (fun a ha hne => h0 a ha (hleft a ha hne))
      fun h' => absurd (hfib ▸ ha₀) h').symm
    refine (congrArg (fun g : (Y.obj j).underlying.toDGModule ⟶ _ => g.toLinearMap (f.toFun x))
      (ActionEntry.derivation_of_right b h)).trans
        ((toComplexes_map_operator F b j x).symm.trans ?_)
    refine f.congr' fun a ha => ?_
    rcases eq_or_ne a a₀ with rfl | hne
    · rw [← ActionEntry.derivation_of_right b hr]
      exact (Function.update_self (β := fun a =>
        ((X.obj a).underlying.toDGModule).Homog) a _ x).symm
    · rw [ActionEntry.operator_of_left b (hleft a ha hne)]
      exact (Function.update_of_ne (β := fun a =>
        ((X.obj a).underlying.toDGModule).Homog) hne _ x).symm
  · rw [Bool.not_eq_true] at h
    refine Eq.trans ?_ (Finset.sum_eq_zero fun a ha =>
      h0 a ha (isRight_of_left F h (hfib ▸ ha))).symm
    exact congrArg (fun g : (Y.obj j).underlying.toDGModule ⟶ _ => g.toLinearMap (f.toFun x))
      (ActionEntry.derivation_of_left b h)

end ActionTuple

end SatakeTheory
