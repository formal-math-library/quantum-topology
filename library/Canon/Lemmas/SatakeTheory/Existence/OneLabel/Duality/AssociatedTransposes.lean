import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesAssociator
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ProductDuality

/-!
# Transposes of the associativity of external products

A threefold product of cell objects has two self-dualities, one for each way to bracket it.  The
transpose of the comparison between the two is its inverse, up to a constant that depends on the
spaces alone: along a class from the unit the constant does not change.

## Main results

* `SatakeTheory.Transposition.eq_of_map_eq_smul`: the constant of a natural isomorphism.
* `SatakeTheory.ProductDuality.exists_map_assocM`: the comparison of the two bracketings.
-/

noncomputable section

universe t t₁ t₂ w v v' u u' w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits Abelian LanglandsSatake ExtExternal

namespace SatakeTheory

namespace Transposition

variable {k : Type t} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w₁} C]
  [EnoughInjectives C] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [HasExt.{w₂} D]
  (T : Transposition.{t, t₂} k D) {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (a : F ⟶ G) {A A' : C} [IsIso (a.app A)] [IsIso (a.app A')]

/-- **The constant of a natural isomorphism** whose transposes are multiples of its inverse does not
change along a class with a transpose. -/
theorem eq_of_map_eq_smul {n : ℕ} {x : Ext.{w₁} A' A n} {y : Ext.{w₁} A A' n}
    {δ : T.Dual (F.obj A)} {δ' : T.Dual (F.obj A')} {ε : T.Dual (G.obj A)} {ε' : T.Dual (G.obj A')}
    (hF : T.map δ' δ (x.mapExactFunctor F) = y.mapExactFunctor F)
    (hG : T.map ε' ε (x.mapExactFunctor G) = y.mapExactFunctor G) {r r' : k}
    (hr : T.map δ ε (Ext.mk₀ (a.app A)) = r • Ext.mk₀ (inv (a.app A)))
    (hr' : T.map δ' ε' (Ext.mk₀ (a.app A')) = r' • Ext.mk₀ (inv (a.app A')))
    (hx : x.mapExactFunctor G ≠ 0) : r = r' := by
  have h := congrArg (T.map δ' ε) (mapExactFunctor_naturality a x)
  rw [T.map_comp δ' δ, T.map_comp δ' ε', hF, hG, hr, hr', Ext.smul_comp, Ext.comp_smul] at h
  have h₁ := congrArg (fun z => (Ext.mk₀ (inv (a.app A))).comp
    (z.comp (Ext.mk₀ (inv (a.app A'))) (add_zero n)) (zero_add n)) (mapExactFunctor_naturality a y)
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id,
    Ext.mk₀_id_comp] at h₁
  rw [h₁] at h
  have h₂ := congrArg (fun z => z.comp (Ext.mk₀ (a.app A')) (add_zero n)) h
  simp only [Ext.smul_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
    Ext.comp_mk₀_id] at h₂
  exact smul_left_injective k (fun h₀ => hx ((T.bijective_map ε' ε n).1
    (hG.trans (h₀.trans (map_zero _).symm)))) h₂

end Transposition

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (A : M P), ((E.ext P Q).obj A).Linear k]
  [∀ {P Q : V} (B : M Q), ((E.ext P Q).flip.obj B).Linear k]
  [∀ P, EnoughInjectives (M P)] (N : AssociatorSystem E)
  [∀ {P Q R : V} (A : M P) (B : M Q) (C : M R), IsIso (N.assocM A B C)]

namespace ProductDuality

section Least

variable {D : ProductDuality.{t, t₁} E k} {P Q R : V} (hP : D.good P) (hQ : D.good Q)
  {A A' : M P} {B B' : M Q} (hA : D.cell A) (hA' : D.cell A') (hB : D.cell B) (hB' : D.cell B')
  {n : ℕ}

omit [∀ P, EnoughInjectives (M P)] in
include hP hQ hA hA' hB in
/-- Products with a cell object on the right do not lower the least degree. -/
theorem subsingleton_ext_fst (h : ∀ q < n, Subsingleton (Ext.{w} A A' q)) : ∀ q < n,
    Subsingleton (Ext.{w} (((E.ext P Q).obj A).obj B) (((E.ext P Q).obj A').obj B) q) :=
  fun q hq => subsingleton_of_lt (k := k) (E.ext P Q) (i := n) (j := 0)
    (D.bijective_product hP hQ (D.tame_of_cell hP hA) (D.tame_of_cell hP hA')
      (D.tame_of_cell hQ hB) (D.tame_of_cell hQ hB) q).2 h (fun q hq => absurd hq (by omega)) hq

omit [∀ P, EnoughInjectives (M P)] in
include hP hQ hA hB hB' in
/-- Products with a cell object on the left do not lower the least degree. -/
theorem subsingleton_ext_snd (h : ∀ q < n, Subsingleton (Ext.{w} B B' q)) : ∀ q < n,
    Subsingleton (Ext.{w} (((E.ext P Q).obj A).obj B) (((E.ext P Q).obj A).obj B') q) :=
  fun q hq => subsingleton_of_lt (k := k) (E.ext P Q) (i := 0) (j := n)
    (D.bijective_product hP hQ (D.tame_of_cell hP hA) (D.tame_of_cell hP hA)
      (D.tame_of_cell hQ hB) (D.tame_of_cell hQ hB') q).2 (fun q hq => absurd hq (by omega)) h
        (by omega)

omit [∀ P, EnoughInjectives (M P)] in
include hP hQ hA hA' hB in
/-- Products of a class with a cell object on the right are not zero. -/
theorem mapExactFunctor_fst_ne_zero {x : Ext.{w} A A' n} (hx : x ≠ 0) :
    x.mapExactFunctor ((E.ext P Q).flip.obj B) ≠ 0 := fun h => by
  have h' : pairing (k := k) (E.ext P Q) (add_zero n) x (Ext.mk₀ (𝟙 B)) = 0 := by
    rw [pairing_apply, h, Ext.zero_comp]
  refine (eq_zero_of_pairing_eq_zero (E.ext P Q) (add_zero n) (D.bijective_product hP hQ
    (D.tame_of_cell hP hA) (D.tame_of_cell hP hA') (D.tame_of_cell hQ hB) (D.tame_of_cell hQ hB)
      n).1 h').elim hx fun h => D.not_isZero hQ hB ?_
  exact (IsZero.iff_id_eq_zero _).2 ((Ext.mk₀_eq_zero_iff _).1 h)

omit [∀ P, EnoughInjectives (M P)] in
include hP hQ hA hB hB' in
/-- Products of a class with a cell object on the left are not zero. -/
theorem mapExactFunctor_snd_ne_zero {y : Ext.{w} B B' n} (hy : y ≠ 0) :
    y.mapExactFunctor ((E.ext P Q).obj A) ≠ 0 := fun h => by
  have h' : pairing (k := k) (E.ext P Q) (zero_add n) (Ext.mk₀ (𝟙 A)) y = 0 := by
    rw [pairing_apply, h, Ext.comp_zero]
  refine (eq_zero_of_pairing_eq_zero (E.ext P Q) (zero_add n) (D.bijective_product hP hQ
    (D.tame_of_cell hP hA) (D.tame_of_cell hP hA) (D.tame_of_cell hQ hB) (D.tame_of_cell hQ hB')
      n).1 h').elim (fun h => D.not_isZero hP hA ?_) hy
  exact (IsZero.iff_id_eq_zero _).2 ((Ext.mk₀_eq_zero_iff _).1 h)

end Least

omit [∀ P, EnoughInjectives (M P)] in
/-- The transpose of an isomorphism to a cell object is a multiple of its inverse. -/
theorem exists_map_iso_eq_smul {D : ProductDuality.{t, t₁} E k} {P : V} (hP : D.good P) {X Y : M P}
    (hY : D.cell Y) (e : X ⟶ Y) [IsIso e] (ξ : (D.trans P).Dual X) (η : (D.trans P).Dual Y) :
    ∃ r : k, r ≠ 0 ∧ (D.trans P).map ξ η (Ext.mk₀ e) = r • Ext.mk₀ (inv e) := by
  obtain ⟨g, hg⟩ := (Ext.mk₀_bijective _ _).2 ((D.trans P).map ξ η (Ext.mk₀ e))
  obtain ⟨r, hr⟩ := D.exists_smul_id hP hY (g ≫ e)
  have hg' : g = r • inv e := by
    rw [← cancel_mono e, ← hr, Linear.smul_comp, IsIso.inv_hom_id]
  refine ⟨r, ?_, by rw [← hg, hg', Ext.mk₀_smul]⟩
  rintro rfl
  rw [hg', zero_smul, Ext.mk₀_zero] at hg
  refine D.not_isZero hP hY ((IsZero.iff_id_eq_zero _).2 ?_)
  have h := (Ext.mk₀_eq_zero_iff _).1 (((D.trans P).bijective_map ξ η 0).1
    (hg.symm.trans (map_zero _).symm))
  exact (IsIso.inv_hom_id e).symm.trans ((congrArg (inv e ≫ ·) h).trans comp_zero)

variable (D : ProductDuality.{t, t₁} E k) {P Q R : V} (hP : D.good P) (hQ : D.good Q)
  (hR : D.good R)

/-- The self-duality of a threefold product bracketed on the left. -/
@[reducible]
def assocDual {A : M P} {B : M Q} {C : M R} (hA : D.cell A) (hB : D.cell B) (hC : D.cell C)
    (α : (D.trans P).Dual A) (β : (D.trans Q).Dual B) (γ : (D.trans R).Dual C) :=
  prodDual (D.good_tensor hP hQ) hR (D.cell_ext hP hQ hA hB) hC (prodDual hP hQ hA hB α β) γ

/-- The inverse image of the self-duality of a threefold product bracketed on the right. -/
@[reducible]
def assocDual' {A : M P} {B : M Q} {C : M R} (hA : D.cell A) (hB : D.cell B) (hC : D.cell C)
    (α : (D.trans P).Dual A) (β : (D.trans Q).Dual B) (γ : (D.trans R).Dual C) :=
  (D.lift (D.good_tensor (D.good_tensor hP hQ) hR) (N.assocV P Q R)).dual
    (prodDual hP (D.good_tensor hQ hR) hA (D.cell_ext hQ hR hB hC) α (prodDual hQ hR hB hC β γ))

/-- **The transpose of the comparison of the two bracketings.** -/
theorem exists_map_assocM : ∃ r : k, r ≠ 0 ∧ ∀ {A : M P} {B : M Q} {C : M R} (hA : D.cell A)
    (hB : D.cell B) (hC : D.cell C) (α : (D.trans P).Dual A) (β : (D.trans Q).Dual B)
    (γ : (D.trans R).Dual C),
    (D.trans _).map (D.assocDual' N hP hQ hR hA hB hC α β γ) (D.assocDual hP hQ hR hA hB hC α β γ)
      (Ext.mk₀ (N.assocM A B C)) = r • Ext.mk₀ (inv (N.assocM A B C)) := by
  have key {A : M P} {B : M Q} {C : M R} (hA : D.cell A) (hB : D.cell B) (hC : D.cell C)
      (α : (D.trans P).Dual A) (β : (D.trans Q).Dual B) (γ : (D.trans R).Dual C) :=
    exists_map_iso_eq_smul (D.good_tensor (D.good_tensor hP hQ) hR)
      (D.cell_ext (D.good_tensor hP hQ) hR (D.cell_ext hP hQ hA hB) hC) (N.assocM A B C)
      (D.assocDual' N hP hQ hR hA hB hC α β γ) (D.assocDual hP hQ hR hA hB hC α β γ)
  obtain ⟨r, hr, h⟩ := key (D.cell_one hP) (D.cell_one hQ) (D.cell_one hR) (D.dualOne hP)
    (D.dualOne hQ) (D.dualOne hR)
  refine ⟨r, hr, fun {A B C} hA hB hC α β γ => ?_⟩
  obtain ⟨r₁, -, h₁⟩ := key (D.cell_one hP) (D.cell_one hQ) hC (D.dualOne hP) (D.dualOne hQ) γ
  obtain ⟨r₂, -, h₂⟩ := key (D.cell_one hP) hB hC (D.dualOne hP) β γ
  obtain ⟨r₃, -, h₃⟩ := key hA hB hC α β γ
  have hQR := D.good_tensor hQ hR
  have hPQ := D.good_tensor hP hQ
  have e₃ : r₃ = r₂ := by
    obtain ⟨c, x, hx, hc, -⟩ := D.exists_class hP hA
    have : IsIso ((N.assocMLeft B C).app A) := inferInstanceAs (IsIso (N.assocM A B C))
    have : IsIso ((N.assocMLeft B C).app (D.one P)) := inferInstanceAs (IsIso (N.assocM _ B C))
    refine (D.trans _).eq_of_map_eq_smul (N.assocMLeft B C) (x := x)
      (y := (D.trans P).map (D.dualOne hP) α x) ?_ ?_ h₃ h₂ ?_
    · rw [ExtAction.mapExactFunctor_comp_functor, ExtAction.mapExactFunctor_comp_functor]
      exact ((D.lift _ _).map_dual _ _ _).trans (congrArg _
        (map_prodDual_fst hP hQR (D.cell_one hP) hA (D.cell_ext hQ hR hB hC) _ α _ hc))
    · rw [ExtAction.mapExactFunctor_comp_functor, ExtAction.mapExactFunctor_comp_functor]
      exact (map_prodDual_fst hPQ hR (D.cell_ext hP hQ (D.cell_one hP) hB) (D.cell_ext hP hQ hA hB)
        hC _ _ γ (subsingleton_ext_fst hP hQ (D.cell_one hP) hA hB hc)).trans (congrArg _
          (map_prodDual_fst hP hQ (D.cell_one hP) hA hB _ α β hc))
    · rw [ExtAction.mapExactFunctor_comp_functor]
      exact mapExactFunctor_fst_ne_zero hPQ hR (D.cell_ext hP hQ (D.cell_one hP) hB)
        (D.cell_ext hP hQ hA hB) hC (mapExactFunctor_fst_ne_zero hP hQ (D.cell_one hP) hA hB hx)
  have e₂ : r₂ = r₁ := by
    obtain ⟨c, x, hx, hc, -⟩ := D.exists_class hQ hB
    have : IsIso ((N.assocMMiddle (D.one P) C).app B) :=
      inferInstanceAs (IsIso (N.assocM (D.one P) B C))
    have : IsIso ((N.assocMMiddle (D.one P) C).app (D.one Q)) :=
      inferInstanceAs (IsIso (N.assocM (D.one P) _ C))
    refine (D.trans _).eq_of_map_eq_smul (N.assocMMiddle (D.one P) C) (x := x)
      (y := (D.trans Q).map (D.dualOne hQ) β x) ?_ ?_ h₂ h₁ ?_
    · rw [ExtAction.mapExactFunctor_comp_functor, ExtAction.mapExactFunctor_comp_functor,
        ExtAction.mapExactFunctor_comp_functor, ExtAction.mapExactFunctor_comp_functor]
      exact ((D.lift _ _).map_dual _ _ _).trans (congrArg _ ((map_prodDual_snd hP hQR
        (D.cell_one hP) (D.cell_ext hQ hR (D.cell_one hQ) hC) (D.cell_ext hQ hR hB hC) _ _ _
          (subsingleton_ext_fst hQ hR (D.cell_one hQ) hB hC hc)).trans (congrArg _
            (map_prodDual_fst hQ hR (D.cell_one hQ) hB hC _ β γ hc))))
    · rw [ExtAction.mapExactFunctor_comp_functor, ExtAction.mapExactFunctor_comp_functor]
      exact (map_prodDual_fst hPQ hR (D.cell_ext hP hQ (D.cell_one hP) (D.cell_one hQ))
        (D.cell_ext hP hQ (D.cell_one hP) hB) hC _ _ γ (subsingleton_ext_snd hP hQ (D.cell_one hP)
          (D.cell_one hQ) hB hc)).trans (congrArg _
            (map_prodDual_snd hP hQ (D.cell_one hP) (D.cell_one hQ) hB _ _ β hc))
    · rw [ExtAction.mapExactFunctor_comp_functor]
      exact mapExactFunctor_fst_ne_zero hPQ hR (D.cell_ext hP hQ (D.cell_one hP) (D.cell_one hQ))
        (D.cell_ext hP hQ (D.cell_one hP) hB) hC
        (mapExactFunctor_snd_ne_zero hP hQ (D.cell_one hP) (D.cell_one hQ) hB hx)
  have e₁ : r₁ = r := by
    obtain ⟨c, x, hx, hc, -⟩ := D.exists_class hR hC
    have : IsIso ((N.assocMRight (D.one P) (D.one Q)).app C) :=
      inferInstanceAs (IsIso (N.assocM (D.one P) (D.one Q) C))
    have : IsIso ((N.assocMRight (D.one P) (D.one Q)).app (D.one R)) :=
      inferInstanceAs (IsIso (N.assocM (D.one P) (D.one Q) _))
    refine (D.trans _).eq_of_map_eq_smul (N.assocMRight (D.one P) (D.one Q)) (x := x)
      (y := (D.trans R).map (D.dualOne hR) γ x) ?_ ?_ h₁ h ?_
    · rw [ExtAction.mapExactFunctor_comp_functor, ExtAction.mapExactFunctor_comp_functor,
        ExtAction.mapExactFunctor_comp_functor, ExtAction.mapExactFunctor_comp_functor]
      exact ((D.lift _ _).map_dual _ _ _).trans (congrArg _ ((map_prodDual_snd hP hQR
        (D.cell_one hP) (D.cell_ext hQ hR (D.cell_one hQ) (D.cell_one hR))
        (D.cell_ext hQ hR (D.cell_one hQ) hC) _ _ _ (subsingleton_ext_snd hQ hR (D.cell_one hQ)
          (D.cell_one hR) hC hc)).trans (congrArg _
            (map_prodDual_snd hQ hR (D.cell_one hQ) (D.cell_one hR) hC _ _ γ hc))))
    · exact map_prodDual_snd hPQ hR (D.cell_ext hP hQ (D.cell_one hP) (D.cell_one hQ))
        (D.cell_one hR) hC _ _ γ hc
    · exact mapExactFunctor_snd_ne_zero hPQ hR (D.cell_ext hP hQ (D.cell_one hP) (D.cell_one hQ))
        (D.cell_one hR) hC hx
  rw [h₃, e₃, e₂, e₁]

end ProductDuality

end SatakeTheory
