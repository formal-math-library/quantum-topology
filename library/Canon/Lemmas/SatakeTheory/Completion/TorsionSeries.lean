import Canon.Lemmas.DerivedGeometry.ClosedSupport.TorsionBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedDegreeZero
import Canon.Lemmas.SatakeTheory.Completion.PowerSeries

/-!
# Torsion modules and power series

Let `f` be a function on a commutative dg algebra `R`, and `R[[X]] / (X - f)` the algebra of power
series with an odd variable killing `X - f`.  It is a completion of `R` along `f`: a semifree
module torsion at `f` does not change under base change to it.

## Main results

* `SatakeTheory.quasiIsomorphisms_toSeriesCell`.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat
open DerivedGeometry.SemifreeModule

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {ι : Type u}

variable (R ι) in
/-- The coefficients of a combination of generators with power series as coefficients. -/
def entryMap (l : ℕ) : (ι →₀ (seriesAlgebra R).obj.carrier) →+ (ι →₀ R.obj.carrier) :=
  Finsupp.mapRange.addMonoidHom (seriesEntry R l).toAddMonoidHom

variable (R ι) in
/-- Division of the coefficients by the variable. -/
def shiftMap : (ι →₀ (seriesAlgebra R).obj.carrier) →+ (ι →₀ (seriesAlgebra R).obj.carrier) :=
  Finsupp.mapRange.addMonoidHom (seriesShift R)

theorem entryMap_ext {u v : ι →₀ (seriesAlgebra R).obj.carrier}
    (h : ∀ l, entryMap R ι l u = entryMap R ι l v) : u = v :=
  Finsupp.ext fun i => seriesEntry_ext fun l => DFunLike.congr_fun (h l) i

theorem entryMap_shiftMap (l : ℕ) (u : ι →₀ (seriesAlgebra R).obj.carrier) :
    entryMap R ι l (shiftMap R ι u) = entryMap R ι (l + 1) u :=
  Finsupp.ext fun i => seriesEntry_shift l (u i)

theorem entryMap_zero_var_smul (u : ι →₀ (seriesAlgebra R).obj.carrier) :
    entryMap R ι 0 ((seriesVar R).1 • u) = 0 :=
  Finsupp.ext fun i => seriesEntry_zero_var_mul (u i)

theorem entryMap_succ_var_smul (l : ℕ) (u : ι →₀ (seriesAlgebra R).obj.carrier) :
    entryMap R ι (l + 1) ((seriesVar R).1 • u) = entryMap R ι l u :=
  Finsupp.ext fun i => seriesEntry_succ_var_mul l (u i)

theorem entryMap_incl_smul (l : ℕ) (a : R.obj.carrier) (u : ι →₀ (seriesAlgebra R).obj.carrier) :
    entryMap R ι l ((seriesIncl R).hom.toAlgHom a • u) = a • entryMap R ι l u :=
  Finsupp.ext fun i => seriesEntry_incl_mul l a (u i)

theorem entryMap_zero_mapRange (x : ι →₀ R.obj.carrier) :
    entryMap R ι 0 (x.mapRange (seriesIncl R).hom.toAlgHom (map_zero _)) = x :=
  Finsupp.ext fun i => seriesEntry_zero_incl (x i)

theorem entryMap_succ_mapRange (l : ℕ) (x : ι →₀ R.obj.carrier) :
    entryMap R ι (l + 1) (x.mapRange (seriesIncl R).hom.toAlgHom (map_zero _)) = 0 :=
  Finsupp.ext fun i => seriesEntry_succ_incl l (x i)

theorem entryMap_extendD (l : ℕ) (δ : ι → ι →₀ R.obj.carrier)
    (u : ι →₀ (seriesAlgebra R).obj.carrier) :
    entryMap R ι l (extendD (seriesAlgebra R).obj
      (fun i => (δ i).mapRange (seriesIncl R).hom.toAlgHom (map_zero _)) u) =
        extendD R.obj δ (entryMap R ι l u) :=
  mapRange_extendD (φ := (seriesIncl R).hom) (seriesEntry_d l) (seriesEntry_twist l)
    (seriesEntry_mul_incl l) δ u

/-- The function `X - f`. -/
def seriesEquation (f : zeroCycles R) : zeroCycles (seriesAlgebra R) :=
  seriesVar R - zeroCyclesMap (seriesIncl R) f

theorem map_pow_mem_zero (f : zeroCycles R) (a : ℕ) :
    (seriesIncl R).hom.toAlgHom f.1 ^ a ∈ (seriesAlgebra R).obj.deg 0 ∧
      (seriesAlgebra R).obj.d ((seriesIncl R).hom.toAlgHom f.1 ^ a) = 0 :=
  pow_mem_zero (zeroCyclesMap (seriesIncl R) f).2.1 (zeroCyclesMap (seriesIncl R) f).2.2 a

theorem seriesEquation_mul_pow (f : zeroCycles R) (a : ℕ) :
    (seriesEquation f).1 * (seriesIncl R).hom.toAlgHom f.1 ^ a =
      (seriesIncl R).hom.toAlgHom f.1 ^ a * (seriesEquation f).1 :=
  congrArg Subtype.val (mul_comm (seriesEquation f) (zeroCyclesMap (seriesIncl R) f ^ a))

theorem entryMap_zero_equation_smul (f : zeroCycles R) (u : ι →₀ (seriesAlgebra R).obj.carrier) :
    entryMap R ι 0 ((seriesEquation f).1 • u) = -(f.1 • entryMap R ι 0 u) := by
  rw [show (seriesEquation f).1 = (seriesVar R).1 - (seriesIncl R).hom.toAlgHom f.1 from rfl,
    sub_smul, map_sub, entryMap_zero_var_smul, entryMap_incl_smul, zero_sub]

theorem entryMap_succ_equation_smul (f : zeroCycles R) (l : ℕ)
    (u : ι →₀ (seriesAlgebra R).obj.carrier) :
    entryMap R ι (l + 1) ((seriesEquation f).1 • u) =
      entryMap R ι l u - f.1 • entryMap R ι (l + 1) u := by
  rw [show (seriesEquation f).1 = (seriesVar R).1 - (seriesIncl R).hom.toAlgHom f.1 from rfl,
    sub_smul, map_sub, entryMap_succ_var_smul, entryMap_incl_smul]

section Shift

variable (M : SemifreeModule R.obj) (f : zeroCycles R)

/-- The differential of the module of power series. -/
abbrev seriesModuleD : (M.basis →₀ (seriesAlgebra R).obj.carrier) →+
    (M.basis →₀ (seriesAlgebra R).obj.carrier) :=
  extendD (seriesAlgebra R).obj (M.baseChange (seriesIncl R).hom).differential

variable {M} in
theorem shiftMap_mem {n : ℤ} {u : M.basis →₀ (seriesAlgebra R).obj.carrier}
    (hu : u ∈ (M.baseChange (seriesIncl R).hom).degSubgroup n) :
    shiftMap R M.basis u ∈ (M.baseChange (seriesIncl R).hom).degSubgroup n :=
  fun i => mem_deg_seriesAlgebra.2 fun l =>
    (seriesEntry_shift l (u i)).symm ▸ mem_deg_seriesAlgebra.1 (hu i) (l + 1)

variable {M f} in
/-- **Division by the variable.**  Let the pair `(u, v)` be a cycle up to constants.  If its
multiple by `f` is a boundary up to constants, so is the pair. -/
theorem eq_of_smul_eq {u v p q : M.basis →₀ (seriesAlgebra R).obj.carrier}
    {c m : M.basis →₀ R.obj.carrier}
    (hu : seriesModuleD M u + (seriesEquation f).1 • v = M.toBaseChange (seriesIncl R).hom c)
    (h₁ : (seriesIncl R).hom.toAlgHom f.1 • u = M.toBaseChange (seriesIncl R).hom m +
      seriesModuleD M p + (seriesEquation f).1 • q)
    (h₂ : (seriesIncl R).hom.toAlgHom f.1 • v = -seriesModuleD M q) :
    u = M.toBaseChange (seriesIncl R).hom (entryMap R M.basis 0 u + entryMap R M.basis 0 q) +
        seriesModuleD M (shiftMap R M.basis p) +
          (seriesEquation f).1 • shiftMap R M.basis (q + u) ∧
      v = -seriesModuleD M (shiftMap R M.basis (q + u)) := by
  have hι₀ (x : M.basis →₀ R.obj.carrier) :
      entryMap R M.basis 0 (M.toBaseChange (seriesIncl R).hom x) = x := entryMap_zero_mapRange x
  have hι (l : ℕ) (x : M.basis →₀ R.obj.carrier) :
      entryMap R M.basis (l + 1) (M.toBaseChange (seriesIncl R).hom x) = 0 :=
    entryMap_succ_mapRange l x
  have hD (l : ℕ) (x : M.basis →₀ (seriesAlgebra R).obj.carrier) :
      entryMap R M.basis l (seriesModuleD M x) =
        extendD R.obj M.differential (entryMap R M.basis l x) := entryMap_extendD l _ x
  have k₁ (l : ℕ) := congrArg (entryMap R M.basis (l + 1)) h₁
  have k₂ (l : ℕ) := congrArg (entryMap R M.basis (l + 1)) h₂
  have k (l : ℕ) := congrArg (entryMap R M.basis (l + 1)) hu
  simp only [map_add, map_neg, hι, hD, entryMap_incl_smul, entryMap_succ_equation_smul,
    zero_add] at k₁ k₂ k
  refine ⟨entryMap_ext fun l => ?_, entryMap_ext fun l => ?_⟩
  · rcases l with _ | l
    · simp only [map_add, hι₀, hD, entryMap_zero_equation_smul, entryMap_shiftMap, zero_add,
        smul_add, k₁ 0]
      abel
    · simp only [map_add, hι, hD, entryMap_succ_equation_smul, entryMap_shiftMap, zero_add,
        smul_add, k₁ (l + 1)]
      abel
  · have h := k l
    rw [k₂ l] at h
    simp only [map_add, map_neg, hD, entryMap_shiftMap]
    rw [← sub_eq_zero, ← h]
    abel

/-- The pair `(u, v)` is a boundary up to constants. -/
def BoundsUpToConstants (n : ℤ) (u v : M.basis →₀ (seriesAlgebra R).obj.carrier) : Prop :=
  ∃ (m : M.basis →₀ R.obj.carrier) (p q : M.basis →₀ (seriesAlgebra R).obj.carrier),
    (m ∈ M.degSubgroup n ∧ p ∈ (M.baseChange (seriesIncl R).hom).degSubgroup (n + 1) ∧
      q ∈ (M.baseChange (seriesIncl R).hom).degSubgroup n) ∧
    u = M.toBaseChange (seriesIncl R).hom m + seriesModuleD M p + (seriesEquation f).1 • q ∧
      v = -seriesModuleD M q

variable {M f} in
/-- A pair whose multiple by a power of `f` is a boundary up to constants is one. -/
theorem BoundsUpToConstants.of_pow_smul {n : ℤ} (N : ℕ) :
    ∀ {u v : M.basis →₀ (seriesAlgebra R).obj.carrier} {c : M.basis →₀ R.obj.carrier},
      u ∈ (M.baseChange (seriesIncl R).hom).degSubgroup n →
      seriesModuleD M u + (seriesEquation f).1 • v = M.toBaseChange (seriesIncl R).hom c →
      BoundsUpToConstants M f n ((seriesIncl R).hom.toAlgHom f.1 ^ N • u)
        ((seriesIncl R).hom.toAlgHom f.1 ^ N • v) → BoundsUpToConstants M f n u v := by
  induction N with
  | zero =>
    intro u v c _ _ h
    simpa only [pow_zero, one_smul] using h
  | succ N ih =>
    intro u v c hu hd ⟨m, p, q, ⟨hm, hp, hq⟩, h₁, h₂⟩
    have hF := map_pow_mem_zero f N
    have hu' : (seriesIncl R).hom.toAlgHom f.1 ^ N • u ∈
        (M.baseChange (seriesIncl R).hom).degSubgroup n :=
      smul_mem_zero (M := M.baseChange (seriesIncl R).hom) hF.1 hu
    refine ih hu hd ⟨_, _, _, ⟨add_mem (fun i => ?_) (fun i => ?_), shiftMap_mem hp,
      shiftMap_mem (add_mem hq hu')⟩, eq_of_smul_eq (c := f.1 ^ N • c) (m := m) ?_ ?_ ?_⟩
    · exact mem_deg_seriesAlgebra.1 (hu' i) 0
    · exact mem_deg_seriesAlgebra.1 (hq i) 0
    · rw [M.toBaseChange_smul, ← hd, map_pow, smul_add, ← mul_smul, ← mul_smul]
      exact congrArg₂ (· + ·) (extendD_zero_smul _ hF.1 hF.2 u)
        (congrArg (· • v) (seriesEquation_mul_pow f N))
    · rw [← h₁, pow_succ', mul_smul]
    · rw [← h₂, pow_succ', mul_smul]

variable {M} in
/-- Constants are determined by their images. -/
theorem toBaseChange_seriesIncl_injective :
    Function.Injective (M.toBaseChange (seriesIncl R).hom) := fun x y e =>
  (entryMap_zero_mapRange x).symm.trans
    ((congrArg (entryMap R M.basis 0) e).trans (entryMap_zero_mapRange y))

variable {M f} in
/-- A cycle up to constants that is a boundary up to constants has the same differential as its
constant part. -/
theorem seriesModuleD_eq {u v p q : M.basis →₀ (seriesAlgebra R).obj.carrier}
    {m : M.basis →₀ R.obj.carrier} (h₁ : u = M.toBaseChange (seriesIncl R).hom m +
      seriesModuleD M p + (seriesEquation f).1 • q) (h₂ : v = -seriesModuleD M q) :
    seriesModuleD M u + (seriesEquation f).1 • v =
      M.toBaseChange (seriesIncl R).hom (extendD R.obj M.differential m) := by
  have hd : seriesModuleD M (seriesModuleD M p) = 0 :=
    (M.baseChange (seriesIncl R).hom).extendD_extendD p
  have hg : seriesModuleD M ((seriesEquation f).1 • q) =
      (seriesEquation f).1 • seriesModuleD M q :=
    extendD_zero_smul _ (seriesEquation f).2.1 (seriesEquation f).2.2 q
  have hι : seriesModuleD M (M.toBaseChange (seriesIncl R).hom m) =
      M.toBaseChange (seriesIncl R).hom (extendD R.obj M.differential m) :=
    (M.toBaseChange_d (seriesIncl R).hom m).symm
  rw [h₁, h₂, map_add, map_add, hd, hg, hι, add_zero, smul_neg, add_neg_cancel_right]

variable [Algebra ℚ k]

/-- The odd variable that kills `X - f`. -/
abbrev seriesCell : CellExtension (seriesAlgebra R) :=
  oneCell (seriesEquation f).2.1 (seriesEquation f).2.2

variable {M f} in
/-- Over a torsion module every cycle up to constants is a boundary up to constants. -/
theorem boundsUpToConstants_of_isTorsionAt (hM : M.toDGModule.IsTorsionAt f.1) {n : ℤ}
    {u v : M.basis →₀ (seriesAlgebra R).obj.carrier} {c : M.basis →₀ R.obj.carrier}
    (hu : u ∈ (M.baseChange (seriesIncl R).hom).degSubgroup n)
    (hv : v ∈ (M.baseChange (seriesIncl R).hom).degSubgroup (n - 1))
    (hc : c ∈ M.degSubgroup (n - 1))
    (hd : seriesModuleD M u + (seriesEquation f).1 • v = M.toBaseChange (seriesIncl R).hom c)
    (hdv : seriesModuleD M v = 0) : BoundsUpToConstants M f n u v := by
  have hg := (seriesEquation f).2
  have hF := map_pow_mem_zero f
  have hdc : extendD R.obj M.differential c = 0 := by
    have h := congrArg (seriesModuleD M) hd
    rw [map_add, show seriesModuleD M (seriesModuleD M u) = 0 from
      (M.baseChange (seriesIncl R).hom).extendD_extendD u,
      show seriesModuleD M ((seriesEquation f).1 • v) = _ from extendD_zero_smul _ hg.1 hg.2 v,
      hdv, smul_zero, add_zero] at h
    exact (entryMap_zero_mapRange _).symm.trans ((congrArg (entryMap R M.basis 0)
      (h.trans (M.toBaseChange_d (seriesIncl R).hom c).symm).symm).trans (map_zero _))
  obtain ⟨a, y, hy, hdy⟩ := ((M.isTorsionAt_iff _).1 hM) (n - 1) c hc hdc
  rw [sub_add_cancel] at hy
  have ht := isTorsionAt_baseChange (seriesIncl R) f hM
  rw [isTorsionAt_iff] at ht
  have hx : seriesModuleD M ((seriesIncl R).hom.toAlgHom f.1 ^ a • u -
      M.toBaseChange (seriesIncl R).hom y) +
        (seriesEquation f).1 • (seriesIncl R).hom.toAlgHom f.1 ^ a • v = 0 := by
    have e₁ : seriesModuleD M (M.toBaseChange (seriesIncl R).hom y) =
        M.toBaseChange (seriesIncl R).hom (f.1 ^ a • c) :=
      (M.toBaseChange_d (seriesIncl R).hom y).symm.trans (congrArg _ hdy)
    have e₂ : seriesModuleD M ((seriesIncl R).hom.toAlgHom f.1 ^ a • u) =
        (seriesIncl R).hom.toAlgHom f.1 ^ a • seriesModuleD M u :=
      extendD_zero_smul _ (hF a).1 (hF a).2 u
    rw [map_sub, e₁, e₂, M.toBaseChange_smul, ← hd, map_pow, smul_add, sub_add_cancel_left,
      ← mul_smul, ← mul_smul, seriesEquation_mul_pow, neg_add_cancel]
  obtain ⟨j, p, hp, q, hq, h₁, h₂⟩ := (oneCell_isOddCell hg.1 hg.2).exists_boundary_combine
    (M := M.baseChange (seriesIncl R).hom) (zeroCyclesMap (seriesIncl R) f).2.1
    (zeroCyclesMap (seriesIncl R) f).2.2 ht n _ _
    (sub_mem (smul_mem_zero (hF a).1 hu) (M.toBaseChange_mem _ hy)) (smul_mem_zero (hF a).1 hv) hx
    ((extendD_zero_smul _ (hF a).1 (hF a).2 v).trans ((congrArg _ hdv).trans (smul_zero _)))
  change M.basis →₀ (seriesAlgebra R).obj.carrier at p q
  have k₁ : seriesModuleD M p + (seriesEquation f).1 • q = (seriesIncl R).hom.toAlgHom f.1 ^ j •
      ((seriesIncl R).hom.toAlgHom f.1 ^ a • u - M.toBaseChange (seriesIncl R).hom y) := h₁
  have k₂ : -seriesModuleD M q =
      (seriesIncl R).hom.toAlgHom f.1 ^ j • (seriesIncl R).hom.toAlgHom f.1 ^ a • v := h₂
  refine .of_pow_smul (j + a) hu hd ⟨f.1 ^ j • y, p, q,
    ⟨smul_mem_zero (pow_mem_zero f.2.1 f.2.2 j).1 hy, hp, hq⟩, ?_, ?_⟩
  · rw [M.toBaseChange_smul, map_pow, add_assoc, k₁, smul_sub, add_sub_cancel, pow_add, mul_smul]
  · rw [k₂, pow_add, mul_smul]

/-- The map to the algebra of power series with `X - f` killed. -/
abbrev toSeriesCell : R ⟶ (seriesCell f).total :=
  seriesIncl R ≫ (seriesCell f).incl

variable {M f} in
/-- **Torsion modules do not change.**  A semifree module torsion at `f` maps by a
quasi-isomorphism to its base change to the power series with `X - f` killed. -/
theorem quasiIsomorphisms_toSeriesCell (hM : M.toDGModule.IsTorsionAt f.1) :
    DGModule.quasiIsomorphisms R.obj (DGModule.toBaseChangeHom (toSeriesCell f).hom M) := by
  have h := oneCell_isOddCell (seriesEquation f).2.1 (seriesEquation f).2.2
  have hD (y : M.basis →₀ (seriesCell f).total.obj.carrier) :
      extendD (seriesCell f).total.obj (M.baseChange (toSeriesCell f).hom).differential y =
        extendD (seriesCell f).total.obj (fun i =>
          ((M.baseChange (seriesIncl R).hom).differential i).mapRange
            (seriesCell f).incl.hom.toAlgHom (map_zero _)) y :=
    congrArg (fun δ => extendD _ δ y) (funext fun i => Finsupp.ext fun j => rfl)
  have h₁ (y : M.basis →₀ (seriesCell f).total.obj.carrier) :
      h.fstMap (extendD (seriesCell f).total.obj
        (M.baseChange (toSeriesCell f).hom).differential y) =
          seriesModuleD M (h.fstMap y) + (seriesEquation f).1 • h.sndMap y :=
    (congrArg h.fstMap (hD y)).trans (h.fstMap_extendD _ y)
  have h₂ (y : M.basis →₀ (seriesCell f).total.obj.carrier) :
      h.sndMap (extendD (seriesCell f).total.obj
        (M.baseChange (toSeriesCell f).hom).differential y) =
          -seriesModuleD M (h.sndMap y) :=
    (congrArg h.sndMap (hD y)).trans (h.sndMap_extendD _ y)
  have hfst (x : M.basis →₀ R.obj.carrier) : h.fstMap (M.toBaseChange (toSeriesCell f).hom x) =
      M.toBaseChange (seriesIncl R).hom x := Finsupp.ext fun i => h.fst_map _
  have hsnd (x : M.basis →₀ R.obj.carrier) : h.sndMap (M.toBaseChange (toSeriesCell f).hom x) = 0 :=
    Finsupp.ext fun i => h.snd_map _
  have hmem {n : ℤ} {y : M.basis →₀ (seriesCell f).total.obj.carrier}
      (hy : y ∈ (M.baseChange (toSeriesCell f).hom).degSubgroup n) :
      h.fstMap y ∈ (M.baseChange (seriesIncl R).hom).degSubgroup n ∧
        h.sndMap y ∈ (M.baseChange (seriesIncl R).hom).degSubgroup (n - 1) :=
    ⟨fun i => h.fst_mem (hy i), fun i => by
      have := h.snd_mem (hy i)
      rwa [sub_right_comm] at this⟩
  refine fun n => ⟨fun (y : M.basis →₀ (seriesCell f).total.obj.carrier) hy => ?_,
    fun (x : M.basis →₀ R.obj.carrier) hx hb => ?_⟩
  · have e₁ := (h₁ y).symm.trans ((congrArg h.fstMap hy.2).trans
      ((map_zero _).trans (map_zero (M.toBaseChange (seriesIncl R).hom)).symm))
    have e₂ := (h₂ y).symm.trans ((congrArg h.sndMap hy.2).trans (map_zero _))
    obtain ⟨m, p, q, ⟨hm, hp, hq⟩, k₁, k₂⟩ := boundsUpToConstants_of_isTorsionAt hM
      (hmem hy.1).1 (hmem hy.1).2 (zero_mem _) e₁ (neg_eq_zero.1 e₂)
    refine ⟨m, ⟨hm, toBaseChange_seriesIncl_injective
      ((seriesModuleD_eq k₁ k₂).symm.trans e₁)⟩, DGModule.mem_boundaries.2
      ⟨-IsOddCell.combine (φ := (seriesCell f).incl.hom) (e := oneCellGen _ _) p q,
        neg_mem fun i => ?_, ?_⟩⟩
    · exact h.combine_mem M.degree hp (fun i => by rw [add_sub_cancel_right]; exact hq i) i
    · let w : M.basis →₀ (seriesCell f).total.obj.carrier :=
        IsOddCell.combine (φ := (seriesCell f).incl.hom) (e := oneCellGen _ _) p q
      let t : M.basis →₀ (seriesCell f).total.obj.carrier := M.toBaseChange (toSeriesCell f).hom m
      have t₁ : h.fstMap t = M.toBaseChange (seriesIncl R).hom m := hfst m
      have t₂ : h.sndMap t = 0 := hsnd m
      have w₁ : h.fstMap (-w) = -p := (map_neg _ _).trans (congrArg _ (h.fstMap_combine _ _))
      have w₂ : h.sndMap (-w) = -q := (map_neg _ _).trans (congrArg _ (h.sndMap_combine _ _))
      have k₃ : seriesModuleD M (h.fstMap (-w)) + (seriesEquation f).1 • h.sndMap (-w) =
          h.fstMap (t - y) := by
        rw [w₁, w₂, map_sub, t₁, k₁, map_neg, smul_neg]
        abel
      have k₄ : -seriesModuleD M (h.sndMap (-w)) = h.sndMap (t - y) := by
        rw [w₂, map_sub, t₂, k₂, map_neg, zero_sub]
      exact h.finsupp_ext (ι := M.basis) ((h₁ _).trans k₃) ((h₂ _).trans k₄)
  · obtain ⟨z, hz, hdz⟩ := DGModule.mem_boundaries.1 hb
    have e₁ := (h₁ z).symm.trans ((congrArg h.fstMap hdz).trans (hfst x))
    have e₂ := (h₂ z).symm.trans ((congrArg h.sndMap hdz).trans (hsnd x))
    obtain ⟨m, p, q, ⟨hm, -, -⟩, k₁, k₂⟩ := boundsUpToConstants_of_isTorsionAt hM
      (hmem hz).1 (hmem hz).2 (by rw [add_sub_cancel_right]; exact hx.1) e₁ (neg_eq_zero.1 e₂)
    exact DGModule.mem_boundaries.2 ⟨m, hm, toBaseChange_seriesIncl_injective
      ((seriesModuleD_eq k₁ k₂).symm.trans e₁)⟩

end Shift

end SatakeTheory

end
