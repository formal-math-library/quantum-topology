import Canon.AlgebraicGeometry.LogScheme.Basic
import Canon.AlgebraicGeometry.LogScheme.Basic.Sanity
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Sheaves.PUnit

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.LogScheme.Basic

section LogPoint

variable (Y : Scheme.{u})

/-- Sections over an empty open form a trivial ring. -/
lemma subsingleton_Γ_of_isEmpty {U : Y.Opens} (h : IsEmpty U) : Subsingleton Γ(Y, U) := by
  have hU : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ (h.false ⟨x, hx⟩).elim
  subst hU
  infer_instance

/-- Sections of a log structure over an empty open form a trivial monoid. -/
lemma subsingleton_logStructure_of_isEmpty (L : Y.LogStructure) {V : Y.Opens} (h : IsEmpty V) :
    Subsingleton (L.monoid.obj (op V)) := by
  have hV : V = ⊥ := eq_bot_iff.mpr fun x hx ↦ (h.false ⟨x, hx⟩).elim
  have it := TopCat.Sheaf.isTerminalOfEqEmpty ⟨L.monoid, L.isSheaf⟩ hV
  have h1 := it.hom_ext (𝟙 _) (CommMonCat.ofHom 1)
  refine ⟨fun a b ↦ ?_⟩
  rw [show a = 1 from ConcreteCategory.congr_hom h1 a,
    show b = 1 from ConcreteCategory.congr_hom h1 b]

/-- Restriction of `ℕ`-valued functions along `V ≤ U`. -/
def restrictNat {U V : Y.Opens} (h : V ≤ U) :
    Multiplicative (U → ℕ) →* Multiplicative (V → ℕ) where
  toFun n := Multiplicative.ofAdd fun x ↦ n.toAdd ⟨x.1, h x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- `n ↦ 0^n` (`1` if `n = 0`, else `0`). -/
noncomputable def zeroPow (U : Y.Opens) : Multiplicative (U → ℕ) →* Γ(Y, U) where
  toFun n := if n = 1 then 1 else 0
  map_one' := if_pos rfl
  map_mul' a b := by
    by_cases ha : a = 1
    · subst ha; simp
    by_cases hb : b = 1
    · subst hb; simp
    have hab : a * b ≠ 1 := fun h ↦ ha <| Multiplicative.toAdd.injective <| funext fun x ↦ by
      have := congrFun (congrArg Multiplicative.toAdd h) x
      simp only [toAdd_mul, Pi.add_apply, toAdd_one, Pi.zero_apply] at this ⊢
      omega
    simp [ha, hb, hab]

variable [Subsingleton Y]

lemma restrictNat_eq_one_iff {U V : Y.Opens} (h : V ≤ U) [Nonempty V] (n) :
    restrictNat Y h n = 1 ↔ n = 1 := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ hn ▸ map_one _⟩
  obtain ⟨x₀⟩ := ‹Nonempty V›
  apply Multiplicative.toAdd.injective
  funext y
  obtain rfl : y = ⟨x₀.1, h x₀.2⟩ := Subtype.ext (Subsingleton.elim _ _)
  exact congrFun (congrArg Multiplicative.toAdd hn) x₀

/-- The monoid sheaf of the standard log point: `V ↦ 𝒪(V)^× × (V → ℕ)`. -/
noncomputable def logPointMonoid : TopCat.Presheaf CommMonCat.{u} Y.carrier where
  obj U := CommMonCat.of ((Γ(Y, U.unop))ˣ × Multiplicative (U.unop → ℕ))
  map i := CommMonCat.ofHom <| MonoidHom.prodMap
    (Units.map (Y.presheaf.map i).hom.toMonoidHom) (restrictNat Y (leOfHom i.unop))
  map_id U := CommMonCat.hom_ext (MonoidHom.ext fun a ↦ Prod.ext
    (Units.ext (ConcreteCategory.congr_hom (Y.presheaf.map_id U) a.1.1)) rfl)
  map_comp i j := CommMonCat.hom_ext (MonoidHom.ext fun a ↦ Prod.ext
    (Units.ext (ConcreteCategory.congr_hom (Y.presheaf.map_comp i j) a.1.1)) rfl)

omit [Subsingleton Y] in
lemma subsingleton_logPointMonoid {V : Y.Opens} (h : IsEmpty V) :
    Subsingleton ((logPointMonoid Y).obj (op V)) := by
  have := subsingleton_Γ_of_isEmpty Y h
  refine ⟨fun a b ↦ Prod.ext (Units.ext (Subsingleton.elim _ _)) ?_⟩
  exact Multiplicative.toAdd.injective (funext fun x ↦ (h.false x).elim)

lemma logPointMonoid_isSheaf : (logPointMonoid Y).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete (IndiscreteTopology.eq_top _) _ <|
    have := subsingleton_logPointMonoid Y (V := ⊥) ⟨fun x ↦ by simpa using x.2⟩
    IsTerminal.ofUniqueHom (fun _ ↦ CommMonCat.ofHom 1)
      fun _ _ ↦ CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)

/-- The structure map of the standard log point: `(u, n) ↦ u · 0^n`. -/
noncomputable def logPointα : logPointMonoid Y ⟶ Y.presheaf ⋙ forget₂ CommRingCat CommMonCat where
  app U := CommMonCat.ofHom ((Units.coeHom _).comp (MonoidHom.fst _ _) *
    (zeroPow Y U.unop).comp (MonoidHom.snd _ _))
  naturality U V i := CommMonCat.hom_ext <| MonoidHom.ext fun a ↦ by
    change (Y.presheaf.map i).hom a.1 * zeroPow Y _ (restrictNat Y (leOfHom i.unop) a.2) =
      (Y.presheaf.map i).hom (a.1 * zeroPow Y _ a.2)
    rw [map_mul]
    congr 1
    by_cases hV : Nonempty V.unop
    · simp only [zeroPow, MonoidHom.coe_mk, OneHom.coe_mk, restrictNat_eq_one_iff]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd ((restrictNat_eq_one_iff Y _ _).mp h1) h2
      · exact absurd (by rw [h2]; exact map_one _) h1
      · simp
    · have := subsingleton_Γ_of_isEmpty Y (not_nonempty_iff.mp hV)
      exact Subsingleton.elim _ _

lemma logPointα_apply (V : Y.Opens) (a : (logPointMonoid Y).obj (op V)) :
    ((logPointα Y).app (op V)).hom a = (a.1 : Γ(Y, V)) * zeroPow Y V a.2 := rfl

/-- The standard log point on a one-point scheme `Y`: `M = 𝒪^× × ℕ`, `(u, n) ↦ u · 0^n`. -/
noncomputable def logPoint : Y.LogStructure where
  monoid := logPointMonoid Y
  isSheaf := logPointMonoid_isSheaf Y
  α := logPointα Y
  isLogStructure U := by
    refine ⟨fun _ h ↦ h, ?_, fun a ha ↦ ⟨(ha.unit, 1), ?_, ?_⟩⟩
    · intro a ha b hb hab
      by_cases hU : Nonempty U.unop
      · have key : ∀ c : (logPointMonoid Y).obj U,
            IsUnit (((logPointα Y).app U).hom c) → c.2 = 1 := fun c hc ↦ by
          have hz : IsUnit (zeroPow Y _ c.2) := isUnit_of_mul_isUnit_right hc
          by_contra hne
          simp only [zeroPow, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hne] at hz
          exact not_isUnit_zero hz
        have ha2 := key a ha
        have hb2 := key b hb
        change (a.1 : Γ(Y, U.unop)) * zeroPow Y _ a.2 = b.1 * zeroPow Y _ b.2 at hab
        rw [ha2, hb2, map_one, mul_one, mul_one] at hab
        exact Prod.ext (Units.ext hab) (ha2.trans hb2.symm)
      · exact (subsingleton_logPointMonoid Y (not_nonempty_iff.mp hU)).elim _ _
    · show IsUnit (_ * zeroPow Y _ 1)
      simpa using ha
    · show _ * zeroPow Y _ 1 = a
      simp

end LogPoint

section LogPointBasics

variable {Y : Scheme.{u}}

/-- For a log structure, the inverse of `α` on units, as a monoid hom `𝒪(V)^× → M(V)`. -/
noncomputable def unitLift (L : Y.LogStructure) (V : Y.Opens) : Γ(Y, V)ˣ →* L.monoid.obj (op V) :=
  have H := fun u : Γ(Y, V)ˣ ↦ (L.isLogStructure (op V)).surjOn
    (u.isUnit : IsUnit (u : Γ(Y, V)))
  { toFun u := (H u).choose
    map_one' := by
      have h1 := (H 1).choose_spec
      refine (L.isLogStructure (op V)).injOn h1.1 (show IsUnit _ by rw [map_one]; exact isUnit_one)
        ?_
      rw [h1.2, map_one, Units.val_one]
    map_mul' a b := by
      have ha := (H a).choose_spec
      have hb := (H b).choose_spec
      have hab := (H (a * b)).choose_spec
      refine (L.isLogStructure (op V)).injOn hab.1
        (show IsUnit _ by rw [map_mul, ha.2, hb.2]; exact (a * b).isUnit) ?_
      rw [hab.2, map_mul, ha.2, hb.2, Units.val_mul] }

lemma α_unitLift (L : Y.LogStructure) (V : Y.Opens) (u : Γ(Y, V)ˣ) :
    (L.α.app (op V)).hom (unitLift L V u) = (u : Γ(Y, V)) :=
  ((L.isLogStructure (op V)).surjOn (u.isUnit : IsUnit (u : Γ(Y, V)))).choose_spec.2

lemma eq_unitLift (L : Y.LogStructure) {V : Y.Opens} {u : Γ(Y, V)ˣ} {m : L.monoid.obj (op V)}
    (hm : (L.α.app (op V)).hom m = (u : Γ(Y, V))) : m = unitLift L V u :=
  (L.isLogStructure (op V)).injOn (show IsUnit _ by rw [hm]; exact u.isUnit)
    (show IsUnit _ by rw [α_unitLift]; exact u.isUnit) (hm.trans (α_unitLift L V u).symm)

lemma α_map_apply (L : Y.LogStructure) {U V : Y.Opens} (i : op U ⟶ op V)
    (m : L.monoid.obj (op U)) :
    (L.α.app (op V)).hom (L.monoid.map i m) = (Y.presheaf.map i).hom ((L.α.app (op U)).hom m) :=
  ConcreteCategory.congr_hom (L.α.naturality i) m

end LogPointBasics

section Padic

variable (p : ℕ) [Fact p.Prime]

lemma valuation_units (w : ℤ_[p]ˣ) : (w : ℤ_[p]).valuation = 0 := by
  have h := PadicInt.valuation_mul (Units.ne_zero w) (Units.ne_zero w⁻¹)
  rw [Units.mul_inv, PadicInt.valuation_one] at h
  omega

lemma unitCoeff_eq_of_eq {x : ℤ_[p]} (hx : x ≠ 0) {w : ℤ_[p]ˣ} {n : ℕ}
    (h : x = w * (p : ℤ_[p]) ^ n) : PadicInt.unitCoeff hx = w ∧ x.valuation = n := by
  have hv : x.valuation = n := by
    rw [h, PadicInt.valuation_mul (Units.ne_zero w) (pow_ne_zero _ (NeZero.ne _)),
      PadicInt.valuation_pow, PadicInt.valuation_p, valuation_units, mul_one, zero_add]
  refine ⟨Units.ext ?_, hv⟩
  have hs := PadicInt.unitCoeff_spec hx
  rw [hv] at hs
  exact mul_right_cancel₀ (pow_ne_zero _ (NeZero.ne _)) (hs.symm.trans h)

/-- `x = u p^n ↦ (u, n)` on the nonzero elements of `ℤ_p`. -/
noncomputable def decomp : nonZeroDivisors ℤ_[p] →* ℤ_[p]ˣ × Multiplicative ℕ where
  toFun x :=
    (PadicInt.unitCoeff (mem_nonZeroDivisors_iff_ne_zero.mp x.2), .ofAdd (x : ℤ_[p]).valuation)
  map_one' := by
    obtain ⟨h1, h2⟩ := unitCoeff_eq_of_eq p (x := 1) one_ne_zero (w := 1) (n := 0) (by simp)
    exact Prod.ext h1 (congrArg Multiplicative.ofAdd h2)
  map_mul' x y := by
    have hx := mem_nonZeroDivisors_iff_ne_zero.mp x.2
    have hy := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    obtain ⟨h1, h2⟩ := unitCoeff_eq_of_eq p (x := (x * y : nonZeroDivisors ℤ_[p]))
      (mem_nonZeroDivisors_iff_ne_zero.mp (x * y).2)
      (w := PadicInt.unitCoeff hx * PadicInt.unitCoeff hy)
      (n := (x : ℤ_[p]).valuation + (y : ℤ_[p]).valuation) (by
        rw [Submonoid.coe_mul]
        conv_lhs => rw [PadicInt.unitCoeff_spec hx, PadicInt.unitCoeff_spec hy]
        push_cast; ring)
    exact Prod.ext h1 (congrArg Multiplicative.ofAdd h2)

lemma decomp_spec (x : nonZeroDivisors ℤ_[p]) :
    (x : ℤ_[p]) = ((decomp p x).1 : ℤ_[p]) * (p : ℤ_[p]) ^ (decomp p x).2.toAdd :=
  PadicInt.unitCoeff_spec (mem_nonZeroDivisors_iff_ne_zero.mp x.2)

/-- `Spec ℤ_p`. -/
noncomputable abbrev SZp : Scheme.{0} := Spec (.of ℤ_[p])

/-- The closed point of `Spec ℤ_p`. -/
noncomputable abbrev sZp : SZp p := IsLocalRing.closedPoint (CommRingCat.of ℤ_[p])

/-- A section near the closed point, read in `ℤ_p = 𝒪_{Spec ℤ_p, s}`. -/
noncomputable def germZp (U : (SZp p).Opens) (hU : sZp p ∈ U) : Γ(SZp p, U) →+* ℤ_[p] :=
  ((SZp p).presheaf.germ U _ hU ≫ (stalkClosedPointIso (.of ℤ_[p])).hom).hom

lemma germZp_injective (U : (SZp p).Opens) (hU : sZp p ∈ U) :
    Function.Injective (germZp p U hU) := by
  intro a b hab
  have hg : (SZp p).presheaf.germ U _ hU a = (SZp p).presheaf.germ U _ hU b :=
    (stalkClosedPointIso (.of ℤ_[p])).commRingCatIsoToRingEquiv.injective hab
  refine TopCat.Presheaf.section_ext (SZp p).sheaf U a b fun y hy ↦ ?_
  have hsp := IsLocalRing.specializes_closedPoint (R := ℤ_[p]) y
  have h1 := (SZp p).presheaf.germ_stalkSpecializes_apply hU hsp a
  have h2 := (SZp p).presheaf.germ_stalkSpecializes_apply hU hsp b
  exact h1.symm.trans ((congrArg _ hg).trans h2)

lemma germZp_res_top (U : (SZp p).Opens) (hU : sZp p ∈ U) (r : ℤ_[p]) :
    germZp p U hU ((SZp p).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom r)) = r := by
  have := ConcreteCategory.congr_hom (germ_stalkClosedPointIso_hom (.of ℤ_[p]))
    ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom r)
  simp only [germZp, CommRingCat.hom_comp, RingHom.comp_apply,
    TopCat.Presheaf.germ_res_apply] at this ⊢
  exact this.trans (by simp)

lemma germZp_ne_zero (U : (SZp p).Opens) (hU : sZp p ∈ U)
    (m : (SZp p).canonicalLogSubmonoid p U) : germZp p U hU m.1 ≠ 0 := by
  intro h0
  have hm0 : m.1 = 0 := germZp_injective p U hU (h0.trans (map_zero _).symm)
  have hU' : U = ⊤ := IsLocalRing.closed_point_mem_iff.mp hU
  have hle : (SZp p).basicOpen ((p : ℕ) : Γ(SZp p, ⊤)) ≤ ⊥ := fun x hx ↦ by
    have := m.2 ⟨by rw [hU']; trivial, hx⟩
    rwa [hm0, Scheme.basicOpen_zero] at this
  rw [le_bot_iff, basicOpen_eq_bot_iff] at hle
  have := congrArg (Scheme.ΓSpecIso (.of ℤ_[p])).hom.hom hle
  rw [map_natCast, map_zero] at this
  exact NeZero.ne (p : ℤ_[p]) this

/-- `M_{Spec ℤ_p}(U) → ℤ_p ∖ 0` near the closed point. -/
noncomputable def toNZD (U : (SZp p).Opens) (hU : sZp p ∈ U) :
    (SZp p).canonicalLogSubmonoid p U →* nonZeroDivisors ℤ_[p] :=
  ((germZp p U hU).toMonoidHom.comp (Submonoid.subtype _)).codRestrict _
    fun m ↦ mem_nonZeroDivisors_of_ne_zero (germZp_ne_zero p U hU m)

end Padic

section Strict

/-- Constant functions. -/
def constNat {Y : Scheme.{u}} (V : Y.Opens) : Multiplicative ℕ →* Multiplicative (V → ℕ) where
  toFun n := .ofAdd fun _ ↦ n.toAdd
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- The value of `n : V → ℕ` at the point (`0` if `V = ∅`). -/
noncomputable def evalNat {Y : Scheme.{u}} (V : Y.Opens) :
    Multiplicative (V → ℕ) →* Multiplicative ℕ where
  toFun n := if h : Nonempty V then .ofAdd (n.toAdd h.some) else 1
  map_one' := by split_ifs <;> rfl
  map_mul' a b := by split_ifs <;> rfl

lemma zeroPow_constNat {Y : Scheme.{u}} (V : Y.Opens) (x : Multiplicative ℕ) :
    zeroPow Y V (constNat V x) = 0 ^ x.toAdd := by
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    by_cases hx : x.toAdd = 0
    · have : constNat V x = 1 := Multiplicative.toAdd.injective (funext fun _ ↦ hx)
      rw [this, map_one, hx, pow_zero]
    · have : constNat V x ≠ 1 := fun h ↦ hx (congrFun (congrArg Multiplicative.toAdd h) v)
      simp only [zeroPow, MonoidHom.coe_mk, OneHom.coe_mk, if_neg this, zero_pow hx]
  · have := subsingleton_Γ_of_isEmpty Y (not_nonempty_iff.mp hV)
    exact Subsingleton.elim _ _

lemma eq_constNat_evalNat {Y : Scheme.{u}} [Subsingleton Y] (V : Y.Opens) [h : Nonempty V]
    (n : Multiplicative (V → ℕ)) : n = constNat V (evalNat V n) := by
  apply Multiplicative.toAdd.injective
  funext x
  simp only [constNat, evalNat, MonoidHom.coe_mk, OneHom.coe_mk, dif_pos h, toAdd_ofAdd]
  exact congrArg (Multiplicative.toAdd n) (Subtype.ext (Subsingleton.elim (α := Y) _ _))

lemma evalNat_constNat {Y : Scheme.{u}} (V : Y.Opens) [h : Nonempty V] (x : Multiplicative ℕ) :
    evalNat V (constNat V x) = x := by
  simp [constNat, evalNat, dif_pos h]

lemma evalNat_restrictNat {Y : Scheme.{u}} [Subsingleton Y] {U V : Y.Opens} (hle : V ≤ U)
    [h : Nonempty V] (n : Multiplicative (U → ℕ)) :
    evalNat V (restrictNat Y hle n) = evalNat U n := by
  have hU : Nonempty U := ⟨⟨h.some.1, hle h.some.2⟩⟩
  simp only [evalNat, restrictNat, MonoidHom.coe_mk, OneHom.coe_mk, dif_pos h, dif_pos hU,
    toAdd_ofAdd]
  exact congrArg (fun k ↦ Multiplicative.ofAdd (Multiplicative.toAdd n k))
    (Subtype.ext (Subsingleton.elim (α := Y) _ _))

variable (p : ℕ) [Fact p.Prime] {Y : Scheme.{0}} [Subsingleton Y] (g : Y ⟶ SZp p)

omit [Subsingleton Y] in
lemma le_preimage_top (V : Y.Opens) : V ≤ g ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial

/-- `ℤ_p → 𝒪_Y(V)` through `g`. -/
noncomputable def toFibre (V : Y.Opens) : ℤ_[p] →+* Γ(Y, V) :=
  (Y.presheaf.map (homOfLE (le_preimage_top p g V)).op).hom.comp
    ((g.app ⊤).hom.comp (Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom)

omit [Subsingleton Y] in
lemma toFibre_res {V W : Y.Opens} (i : W ⟶ V) (r : ℤ_[p]) :
    (Y.presheaf.map i.op).hom (toFibre p g V r) = toFibre p g W r := by
  simp only [toFibre, RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

omit [Subsingleton Y] in
lemma app_res_top (U : (SZp p).Opens) (r : ℤ_[p]) :
    (g.app U).hom ((SZp p).presheaf.map (homOfLE le_top : U ⟶ ⊤).op
      ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom r)) = toFibre p g (g ⁻¹ᵁ U) r := by
  have := ConcreteCategory.congr_hom (g.naturality (homOfLE le_top : U ⟶ ⊤).op)
    ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom r)
  simp only [CommRingCat.comp_apply] at this
  rw [this]
  rfl

open scoped Classical in
omit [Subsingleton Y] in
/-- `M_{Spec ℤ_p}(U) → M(g⁻¹U)`, `u p^n ↦ (ū, n)`. -/
noncomputable def specialMap (U : (SZp p).Opens) :
    (SZp p).canonicalLogSubmonoid p U →* (logPointMonoid Y).obj (op (g ⁻¹ᵁ U)) :=
  if hU : sZp p ∈ U then
    (MonoidHom.prodMap (Units.map (toFibre p g (g ⁻¹ᵁ U)).toMonoidHom)
      (constNat (g ⁻¹ᵁ U))).comp ((decomp p).comp (toNZD p U hU))
  else 1

omit [Subsingleton Y] in
open scoped Classical in
lemma specialMap_of_mem (U : (SZp p).Opens) (hU : sZp p ∈ U) (m) :
    specialMap p g U m = (Units.map (toFibre p g _).toMonoidHom (decomp p (toNZD p U hU m)).1,
      constNat _ (decomp p (toNZD p U hU m)).2) := by
  unfold specialMap
  exact DFunLike.congr_fun (dif_pos hU) m

lemma canonical_decomp (U : (SZp p).Opens) (hU : sZp p ∈ U)
    (m : (SZp p).canonicalLogSubmonoid p U) :
    m.1 = (SZp p).presheaf.map (homOfLE le_top : U ⟶ ⊤).op ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom
      ((decomp p (toNZD p U hU m)).1 : ℤ_[p])) *
      ((p : ℕ) : Γ(SZp p, U)) ^ (decomp p (toNZD p U hU m)).2.toAdd := by
  apply germZp_injective p U hU
  rw [map_mul, map_pow, map_natCast, germZp_res_top]
  exact decomp_spec p (toNZD p U hU m)

omit [Subsingleton Y] in
variable {p g} in
lemma isEmpty_preimage (hg : ∀ y, g.base y = sZp p) {U : (SZp p).Opens} (hU : sZp p ∉ U) :
    IsEmpty (g ⁻¹ᵁ U) :=
  ⟨fun y ↦ hU (hg y.1 ▸ y.2)⟩

variable (hg : ∀ y, g.base y = sZp p) (hp : ∀ V : Y.Opens, ((p : ℕ) : Γ(Y, V)) = 0)

/-- The log map `M_{Spec ℤ_p} → g_* M` of the log special fibre, `u p^n ↦ (ū, n)`. -/
noncomputable def specialLogMap :
    Scheme.Hom.LogMap g (logPoint Y) ((SZp p).canonicalLogStructure p) where
  hom :=
    { app U := CommMonCat.ofHom (specialMap p g U.unop)
      naturality U V i := CommMonCat.hom_ext <| MonoidHom.ext fun m ↦ by
        by_cases hV : sZp p ∈ V.unop
        · have hU : sZp p ∈ U.unop := leOfHom i.unop hV
          have hn : toNZD p V.unop hV (((SZp p).canonicalLogMonoid p).map i m) =
              toNZD p U.unop hU m :=
            Subtype.ext (by
              change (stalkClosedPointIso (.of ℤ_[p])).hom.hom ((SZp p).presheaf.germ _ _ hV
                  ((SZp p).presheaf.map i m.1)) =
                (stalkClosedPointIso (.of ℤ_[p])).hom.hom ((SZp p).presheaf.germ _ _ hU m.1)
              rw [TopCat.Presheaf.germ_res_apply'])
          change specialMap p g V.unop (((SZp p).canonicalLogMonoid p).map i m) =
            (logPointMonoid Y).map _ (specialMap p g U.unop m)
          erw [specialMap_of_mem p g _ hV, specialMap_of_mem p g _ hU, hn]
          exact Prod.ext (Units.ext (toFibre_res p g _ _).symm) rfl
        · exact (subsingleton_logPointMonoid Y (isEmpty_preimage hg hV)).elim _ _ }
  comm U m := by
    by_cases hU : sZp p ∈ U
    · change ((logPointα Y).app (op (g ⁻¹ᵁ U))).hom (specialMap p g U m) = (g.app U).hom m.1
      erw [logPointα_apply, specialMap_of_mem p g U hU]
      rw [canonical_decomp p U hU m, map_mul,
        map_pow, map_natCast, app_res_top, hp, zeroPow_constNat]
      rfl
    · exact @Subsingleton.elim _ (subsingleton_Γ_of_isEmpty Y (isEmpty_preimage hg hU)) _ _

/-- `p ∈ M_{Spec ℤ_p}(Spec ℤ_p)`. -/
noncomputable def pSection : (SZp p).canonicalLogSubmonoid p ⊤ :=
  ⟨((p : ℕ) : Γ(SZp p, ⊤)), by change (⊤ : (SZp p).Opens) ⊓ _ ≤ _; exact inf_le_right⟩

omit [Subsingleton Y] in
lemma specialMap_pSection :
    specialMap p g ⊤ (pSection p) = (1, constNat (g ⁻¹ᵁ ⊤) (.ofAdd 1)) := by
  rw [specialMap_of_mem p g ⊤ trivial]
  have hx : ((toNZD p ⊤ trivial (pSection p) : nonZeroDivisors ℤ_[p]) : ℤ_[p]) = p :=
    by change germZp p ⊤ trivial ((p : ℕ) : Γ(SZp p, ⊤)) = p; exact map_natCast _ p
  obtain ⟨h1, h2⟩ := unitCoeff_eq_of_eq p (mem_nonZeroDivisors_iff_ne_zero.mp
    (toNZD p ⊤ trivial (pSection p)).2) (w := 1) (n := 1) (by rw [hx]; simp)
  have hd : decomp p (toNZD p ⊤ trivial (pSection p)) = (1, .ofAdd 1) :=
    Prod.ext h1 (congrArg Multiplicative.ofAdd h2)
  rw [hd, map_one]

variable {p g}

/-- `π = ψ(p)` restricted to `V`. -/
noncomputable def piElt (L : Y.LogStructure)
    (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p)) (V : Y.Opens) :
    L.monoid.obj (op V) :=
  L.monoid.map (homOfLE (le_preimage_top p g V)).op ((ψ.hom.app (op ⊤)).hom (pSection p))

omit [Subsingleton Y] in
lemma piElt_res (L : Y.LogStructure) (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p))
    {V W : (Y.Opens)ᵒᵖ} (i : V ⟶ W) : L.monoid.map i (piElt L ψ V.unop) = piElt L ψ W.unop := by
  rw [piElt, piElt, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

include hp in
omit [Subsingleton Y] in
lemma α_piElt (L : Y.LogStructure) (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p))
    (V : Y.Opens) : (L.α.app (op V)).hom (piElt L ψ V) = (0 : Γ(Y, V)) := by
  rw [piElt, α_map_apply, ψ.comm ⊤ (pSection p)]
  have h1 : (((SZp p).canonicalLogStructure p).α.app (op ⊤)).hom (pSection p) =
      ((p : ℕ) : Γ(SZp p, ⊤)) := rfl
  rw [h1, map_natCast, map_natCast, hp]

/-- The map `M → L`, `(u, n) ↦ α_L⁻¹(u) · π^n`. -/
noncomputable def chiMap (L : Y.LogStructure)
    (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p)) (V : Y.Opens) :
    (logPointMonoid Y).obj (op V) →* L.monoid.obj (op V) :=
  (unitLift L V).comp (MonoidHom.fst _ _) *
    ((powersHom _ (piElt L ψ V)).comp (evalNat V)).comp (MonoidHom.snd _ _)

omit [Subsingleton Y] in
lemma chiMap_apply (L : Y.LogStructure)
    (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p)) (V : Y.Opens) (a) :
    chiMap L ψ V a = unitLift L V a.1 * piElt L ψ V ^ (evalNat V a.2).toAdd := rfl

include hp in
/-- The map `M → L` as a morphism of log structures. -/
noncomputable def chiHom (L : Y.LogStructure)
    (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p)) : (logPoint Y).Hom L where
  hom :=
    { app V := CommMonCat.ofHom (chiMap L ψ V.unop)
      naturality V W i := CommMonCat.hom_ext <| MonoidHom.ext fun a ↦ by
        change chiMap L ψ W.unop ((logPointMonoid Y).map i a) = L.monoid.map i (chiMap L ψ V.unop a)
        by_cases hW : Nonempty W.unop
        · rw [chiMap_apply]
          erw [chiMap_apply]
          rw [map_mul, map_pow, piElt_res L ψ i]
          change _ * _ ^ (evalNat W.unop (restrictNat Y (leOfHom i.unop) a.2)).toAdd = _
          rw [evalNat_restrictNat]
          congr 1
          refine (eq_unitLift L ?_).symm
          rw [α_map_apply, α_unitLift]
          rfl
        · exact (subsingleton_logStructure_of_isEmpty Y L (not_nonempty_iff.mp hW)).elim _ _ }
  comm := NatTrans.ext <| funext fun V ↦ CommMonCat.hom_ext <| MonoidHom.ext fun a ↦ by
    change (L.α.app V).hom (chiMap L ψ V.unop a) = ((logPointα Y).app (op V.unop)).hom a
    erw [logPointα_apply, chiMap_apply]
    rw [map_mul, map_pow, α_unitLift, α_piElt hp]
    by_cases hV : Nonempty V.unop
    · rw [eq_constNat_evalNat V.unop a.2, zeroPow_constNat, evalNat_constNat]
    · exact @Subsingleton.elim _ (subsingleton_Γ_of_isEmpty Y (not_nonempty_iff.mp hV)) _ _

omit [Subsingleton Y] in
lemma LogStructure_hom_ext {L L' : Y.LogStructure} {χ χ' : L.Hom L'} (h : χ.hom = χ'.hom) :
    χ = χ' := by
  cases χ; cases χ'; cases h; rfl

include hg hp in
/-- The log map `M_{Spec ℤ_p} → g_* M` is strict: `M` is the pullback log structure `g*M`. -/
theorem specialLogMap_isStrict : (specialLogMap p g hg hp).IsStrict := by
  intro L ψ
  refine ⟨chiHom hp L ψ, ?_, fun χ' hχ' ↦ ?_⟩
  · refine NatTrans.ext <| funext fun U ↦ CommMonCat.hom_ext <| MonoidHom.ext fun m ↦ ?_
    change (ψ.hom.app U).hom m = chiMap L ψ (g ⁻¹ᵁ U.unop) (specialMap p g U.unop m)
    by_cases hU : sZp p ∈ U.unop
    · by_cases hY : Nonempty (g ⁻¹ᵁ U.unop)
      · set w := (decomp p (toNZD p U.unop hU m)).1
        set k := (decomp p (toNZD p U.unop hU m)).2
        have hw : IsUnit ((SZp p).presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op
            ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom (w : ℤ_[p]))) :=
          (w.isUnit.map _).map _
        let ŵ : ((SZp p).canonicalLogStructure p).monoid.obj U :=
          (⟨_, le_of_le_of_eq inf_le_left ((SZp p).basicOpen_of_isUnit hw).symm⟩ :
            (SZp p).canonicalLogSubmonoid p U.unop)
        let pU : ((SZp p).canonicalLogStructure p).monoid.obj U :=
          ((SZp p).canonicalLogMonoid p).map (homOfLE le_top : U.unop ⟶ ⊤).op (pSection p)
        have hm : m = ŵ * pU ^ k.toAdd := by
          refine Subtype.ext ((canonical_decomp p U.unop hU m).trans ?_)
          change _ = _ * ((SZp p).presheaf.map _).hom ((p : ℕ) : Γ(SZp p, ⊤)) ^ _
          rw [map_natCast]
        erw [specialMap_of_mem p g _ hU, chiMap_apply]
        rw [evalNat_constNat]
        refine (congrArg (ψ.hom.app U).hom hm).trans ?_
        rw [map_mul, map_pow]
        congr 1
        · refine eq_unitLift L ?_
          rw [ψ.comm]
          exact app_res_top p g U.unop _
        · congr 1
          exact ConcreteCategory.congr_hom (ψ.hom.naturality (homOfLE le_top).op) (pSection p)
      · exact (subsingleton_logStructure_of_isEmpty Y L (not_nonempty_iff.mp hY)).elim _ _
    · exact (subsingleton_logStructure_of_isEmpty Y L (isEmpty_preimage hg hU)).elim _ _
  · refine LogStructure_hom_ext (NatTrans.ext <| funext fun V ↦ CommMonCat.hom_ext <|
      MonoidHom.ext fun a ↦ ?_)
    change (χ'.hom.app V).hom a = chiMap L ψ V.unop a
    by_cases hV : Nonempty V.unop
    · let a1 : (logPointMonoid Y).obj (op V.unop) := (a.1, 1)
      have ha : a = a1 * ((logPointMonoid Y).map (homOfLE (le_preimage_top p g V.unop)).op
          (specialMap p g ⊤ (pSection p))) ^ (evalNat V.unop a.2).toAdd := by
        rw [specialMap_pSection]
        refine Prod.ext ?_ ?_
        · change a.1 = a.1 * (Units.map _ 1) ^ _
          rw [map_one, one_pow, mul_one]
        · change a.2 = 1 * (restrictNat Y (le_preimage_top p g V.unop) (constNat _ (.ofAdd 1))) ^ _
          rw [one_mul]
          conv_lhs => rw [eq_constNat_evalNat V.unop a.2]
          apply Multiplicative.toAdd.injective
          funext y
          simp only [toAdd_pow, Pi.smul_apply, smul_eq_mul]
          change _ = _ * 1
          rw [mul_one]
          rfl
      refine (congrArg (χ'.hom.app V).hom ha).trans ?_
      erw [map_mul, map_pow]
      erw [chiMap_apply]
      congr 1
      · refine eq_unitLift L ?_
        have := ConcreteCategory.congr_hom (NatTrans.congr_app χ'.comm V) a1
        erw [this, logPointα_apply]
        simp [a1]
      · congr 1
        have h1 := ConcreteCategory.congr_hom
          (χ'.hom.naturality (homOfLE (le_preimage_top p g V.unop)).op)
          (specialMap p g ⊤ (pSection p))
        have h2 : (ψ.hom.app (op ⊤)).hom (pSection p) =
            (χ'.hom.app (op (g ⁻¹ᵁ ⊤))).hom (specialMap p g ⊤ (pSection p)) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hχ' (op ⊤)) (pSection p)
        refine h1.trans ?_
        rw [piElt, h2]
        rfl
    · exact (subsingleton_logStructure_of_isEmpty Y L (not_nonempty_iff.mp hV)).elim _ _

end Strict

section Model

variable (p : ℕ) [Fact p.Prime]

/-- `Spec ℤ_p` as the (smooth, proper) integral model of the `ℚ_p`-point `Spec ℚ_p`. -/
noncomputable def integralModel : IntegralModel ℤ_[p] (𝟙 (Spec (.of ℚ_[p]))) where
  model := Spec (.of ℤ_[p])
  hom := 𝟙 _
  isProper := inferInstance
  genericFiberIso := asIso (pullback.snd (𝟙 _) _)
  genericFiberIso_hom_comp := by simp

/-- The special fibre `Spec ℤ_p ×_{ℤ_p} 𝔽_p` of the model. -/
noncomputable abbrev specialFibre : Scheme.{0} :=
  pullback (integralModel p).hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p])))

/-- The projection `X_k → 𝒳` of the special fibre. -/
noncomputable abbrev fibreFst : specialFibre p ⟶ SZp p :=
  pullback.fst (integralModel p).hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p])))

instance : IsIso (integralModel p).hom := inferInstanceAs (IsIso (𝟙 _))

instance subsingleton_specialFibre : Subsingleton (specialFibre p) := by
  refine ⟨fun x y ↦ ?_⟩
  let e := asIso (pullback.snd (integralModel p).hom
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p]))))
  rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y]
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum (IsLocalRing.ResidueField ℤ_[p])) _ _)

lemma fst_specialFibre (y : specialFibre p) : fibreFst p y = sZp p := by
  have h := congrArg (fun φ ↦ φ y) (pullback.condition (f := (integralModel p).hom)
    (g := Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p]))))
  simp only [Scheme.Hom.comp_apply] at h
  change fibreFst p y = _ at h
  rw [h]
  exact IsLocalRing.PrimeSpectrum.comap_residue ℤ_[p] _

lemma natCast_specialFibre (V : (specialFibre p).Opens) : ((p : ℕ) : Γ(specialFibre p, V)) = 0 := by
  have hk : ((p : ℕ) : IsLocalRing.ResidueField ℤ_[p]) = 0 := by
    rw [← map_natCast (IsLocalRing.residue ℤ_[p]), IsLocalRing.residue_eq_zero_iff,
      PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have h0 : ((p : ℕ) : Γ(Spec (.of (IsLocalRing.ResidueField ℤ_[p])), ⊤)) = 0 := by
    apply (Scheme.ΓSpecIso (.of (IsLocalRing.ResidueField ℤ_[p])))
      |>.commRingCatIsoToRingEquiv.injective
    rw [map_natCast, map_zero]
    exact hk
  rw [← map_natCast ((specialFibre p).presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom p,
    ← map_natCast (pullback.snd (integralModel p).hom
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p])))).appTop.hom p, h0, map_zero,
    map_zero]

/-- The log special fibre of `Spec ℤ_p`: the standard log point `(Spec 𝔽_p, 𝔽_p^× ⊕ ℕ)`. -/
noncomputable def logSpecialFibre : (integralModel p).LogSpecialFibre p where
  logStructure := logPoint (specialFibre p)
  logMap := specialLogMap p (fibreFst p) (fst_specialFibre p) (natCast_specialFibre p)
  isStrict := specialLogMap_isStrict (fst_specialFibre p) (natCast_specialFibre p)

end Model

/-- The standard log point `(Spec 𝔽₂, 𝔽₂^× ⊕ ℕ)` as the log special fibre `X_log,k` of the model
`Spec ℤ₂` of `X = Spec ℚ₂` (Fontaine §6.2.4: the underlying scheme of `(Spec O_K)_log,k` is
`Spec k`), with its strict log map to `(Spec ℤ₂)_log`. -/
noncomputable def standardLogPoint : (integralModel 2).LogSpecialFibre 2 :=
  logSpecialFibre 2

end NT.Witnesses.AlgebraicGeometry.LogScheme.Basic
