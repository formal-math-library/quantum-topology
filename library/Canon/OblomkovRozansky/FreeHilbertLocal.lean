import Canon.OblomkovRozansky.FreeHilbertComplex
import Canon.Lemmas.MatrixFactorization.LocalizedCech

/-!
# Equivariant modules on the charts of the free flag Hilbert scheme

The chart minors are semi-invariant, so the restriction of an equivariant module to an intersection
of charts is again a rational representation of `B × T_sc`.  This file gives that representation.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.localRep P J`: the action on the localization of `P` at the
  product of the chart minors in `J`.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-- The characters of the chart minors have the inverse characters as inverses. -/
theorem chartWeight_mul_inv (w : Fin n → List (Fin 2)) (h : EquivGroup Unit n 1) :
    chartWeight w h * chartWeight w h⁻¹ = 1 := by
  have hp : ∀ a, pairFactor h a * pairFactor h⁻¹ a = 1 := fun a => by
    fin_cases a <;> simp [pairFactor, inv_pow]
    field_simp
  have hl : ∀ l : List (Fin 2), (l.map (pairFactor h)).prod * (l.map (pairFactor h⁻¹)).prod = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [mul_mul_mul_comm, hp, ih, one_mul]
  have hg : ∀ r, (matrixPart h : Matrix (Fin n) (Fin n) ℂ) r r *
      (matrixPart h⁻¹ : Matrix (Fin n) (Fin n) ℂ) r r = 1 := fun r =>
    (mul_apply_self_of_blockTriangular (blockTriangular_matrixPart h)
      (blockTriangular_matrixPart h⁻¹) r).symm.trans
        ((congrFun₂ (Units.mul_inv (matrixPart h)) r r).trans (Matrix.one_apply_eq r))
  have hs : (h.2.2.1 : ℂ) * (h⁻¹ : EquivGroup Unit n 1).2.2.1 = 1 := h.2.2.1.mul_inv
  rw [chartWeight, chartWeight, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  simp only [← Finset.prod_mul_distrib, hg, Finset.prod_const_one, mul_one]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun r _ => ?_
  rw [mul_mul_mul_comm, hs, hl, one_mul]

/-- The characters of the chart minors are regular. -/
theorem chartWeight_mem (w : Fin n → List (Fin 2)) :
    chartWeight w ∈ equivGroupRing unitFunctions n 1 := by
  let E := equivGroupRing unitFunctions n 1
  have hl : (fun h : EquivGroup Unit n 1 => (h.2.2.1 : ℂ)) ∈ E :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
  have hl' : (fun h : EquivGroup Unit n 1 => (h.2.2.1 : ℂ)⁻¹) ∈ E :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hm : (fun h : EquivGroup Unit n 1 => (h.2.2.2 : ℂ)) ∈ E :=
    Algebra.subset_adjoin (Or.inr
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hp : ∀ a, (fun h : EquivGroup Unit n 1 => pairFactor h a) ∈ E := by
    intro a
    fin_cases a
    · convert E.mul_mem hl' hl' using 1
      funext h
      simp [pairFactor, sq]
    · convert E.mul_mem (E.mul_mem hl hl) (E.mul_mem hm hm) using 1
      funext h
      simp [pairFactor, sq]
  have hlist : ∀ l : List (Fin 2),
      (fun h : EquivGroup Unit n 1 => (l.map (pairFactor h)).prod) ∈ E := by
    intro l
    induction l with
    | nil => exact E.one_mem
    | cons a l ih => simpa [Pi.mul_def] using E.mul_mem (hp a) ih
  have hg : ∀ r, (fun h : EquivGroup Unit n 1 =>
      (matrixPart h : Matrix (Fin n) (Fin n) ℂ) r r) ∈ E := fun r =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, r, r), rfl⟩)))
  have := E.mul_mem
    (Subalgebra.prod_mem E fun i (_ : i ∈ Finset.univ) =>
      Subalgebra.prod_mem E fun r (_ : r ∈ Finset.Ici i) => E.mul_mem hl (hlist (w r)))
    (Subalgebra.prod_mem E fun i (_ : i ∈ Finset.univ) =>
      Subalgebra.prod_mem E fun r (_ : r ∈ Finset.Ici i) => hg r)
  convert this using 1
  funext h
  simp [chartWeight, Finset.prod_apply]

/-- The function that cuts out the intersection of the charts in `J`. -/
abbrev coverFunction (J : Finset (ChartIndex n)) : functions n :=
  ∏ w ∈ J, chartFunction w

/-- The character of the function of an intersection of charts. -/
def coverWeight (J : Finset (ChartIndex n)) (h : EquivGroup Unit n 1) : ℂ :=
  ∏ w ∈ J, chartWeight (ofLex w.1) h

theorem coverWeight_mul_inv (J : Finset (ChartIndex n)) (h : EquivGroup Unit n 1) :
    coverWeight J h * coverWeight J h⁻¹ = 1 := by
  simp [coverWeight, ← Finset.prod_mul_distrib, chartWeight_mul_inv]

theorem functionRep_coverFunction (J : Finset (ChartIndex n)) (h : EquivGroup Unit n 1) (k : ℕ) :
    functionRep n h (coverFunction J ^ k) = coverWeight J h⁻¹ ^ k • coverFunction J ^ k := by
  refine Subtype.ext (funext fun p => ?_)
  show evalAt (h⁻¹ • p) (coverFunction J ^ k) = coverWeight J h⁻¹ ^ k * evalAt p (coverFunction J ^ k)
  simp only [map_pow, map_prod, ← mul_pow, coverWeight, ← Finset.prod_mul_distrib,
    evalAt_smul_chartMinor]

namespace PeriodicComplex

variable (P : PeriodicComplex n) (J : Finset (ChartIndex n))

/-- The module of sections over the intersection of the charts in `J`. -/
abbrev Local : Type :=
  LocalizedModule (Submonoid.powers (coverFunction J)) P.carrier

/-- The restriction to the intersection of the charts in `J`. -/
abbrev toLocal : P.carrier →ₗ[functions n] P.Local J :=
  LocalizedModule.mkLinearMap _ _

theorem smul_coverFunction_bijective (k : ℕ) (h : EquivGroup Unit n 1) :
    Function.Bijective fun x : P.Local J => functionRep n h (coverFunction J ^ k) • x := by
  have hb : Function.Bijective fun x : P.Local J => coverFunction J ^ k • x :=
    (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (P.toLocal J)
      (⟨_, k, rfl⟩ : Submonoid.powers (coverFunction J)))
  have hc : coverWeight J h⁻¹ ^ k ≠ 0 := fun h0 => by
    have := congrArg (· ^ k) (coverWeight_mul_inv J h)
    simp [mul_pow, h0] at this
  have hu : IsUnit (algebraMap ℂ (functions n) (coverWeight J h⁻¹ ^ k)) :=
    (isUnit_iff_ne_zero.2 hc).map _
  simp only [functionRep_coverFunction, Algebra.smul_def, mul_smul]
  exact (show Function.Bijective fun x : P.Local J =>
    algebraMap ℂ (functions n) (coverWeight J h⁻¹ ^ k) • x from
      ⟨fun x y e => hu.smul_left_cancel.1 e, fun y => ⟨(hu.unit⁻¹ : (functions n)ˣ).1 • y, by
        show algebraMap ℂ (functions n) _ • _ = y
        rw [smul_smul, IsUnit.mul_val_inv, one_smul]⟩⟩).comp hb

theorem exists_smul_translate_eq (h : EquivGroup Unit n 1)
    (s : Submonoid.powers (coverFunction J)) (x : P.Local J) :
    ∃ y : P.Local J, functionRep n h (s : functions n) • y = x := by
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  obtain ⟨y, hy⟩ := (P.smul_coverFunction_bijective J k h).2 x
  exact ⟨y, by rw [← hk]; exact hy⟩

/-- Division by a translated denominator. -/
def divTranslate (h : EquivGroup Unit n 1) (s : Submonoid.powers (coverFunction J))
    (x : P.Local J) : P.Local J :=
  (P.exists_smul_translate_eq J h s x).choose

theorem smul_divTranslate (h : EquivGroup Unit n 1) (s : Submonoid.powers (coverFunction J))
    (x : P.Local J) : functionRep n h (s : functions n) • P.divTranslate J h s x = x :=
  (P.exists_smul_translate_eq J h s x).choose_spec

theorem smul_translate_cancel (h : EquivGroup Unit n 1)
    (s : Submonoid.powers (coverFunction J)) {x y : P.Local J}
    (e : functionRep n h (s : functions n) • x = functionRep n h (s : functions n) • y) :
    x = y := by
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  exact (P.smul_coverFunction_bijective J k h).1 (by simpa [hk] using e)

/-- The action of a group element on the sections over the intersection. -/
def localAct (h : EquivGroup Unit n 1) (x : P.Local J) : P.Local J :=
  x.liftOn (fun q => P.divTranslate J h q.2 (P.toLocal J (P.rep h q.1))) fun q q' ⟨u, hu⟩ => by
    apply P.smul_translate_cancel J h (u * q.2 * q'.2)
    simp only [Submonoid.coe_mul, functionRep_mul]
    calc _ = (functionRep n h (u : functions n) * functionRep n h (q'.2 : functions n)) •
          functionRep n h (q.2 : functions n) • P.divTranslate J h q.2 (P.toLocal J (P.rep h q.1)) := by
          rw [smul_smul]; congr 1; ring
      _ = P.toLocal J (P.rep h ((u : functions n) • (q'.2 : functions n) • q.1)) := by
          rw [P.smul_divTranslate, mul_smul, P.rep_smul, P.rep_smul, map_smul, map_smul]
      _ = P.toLocal J (P.rep h ((u : functions n) • (q.2 : functions n) • q'.1)) :=
          congrArg (fun z => P.toLocal J (P.rep h z)) hu
      _ = _ := by
          rw [P.rep_smul, P.rep_smul, map_smul, map_smul, mul_smul (_ * _),
            P.smul_divTranslate, mul_smul]

theorem smul_localAct_mk (h : EquivGroup Unit n 1) (m : P.carrier)
    (s : Submonoid.powers (coverFunction J)) :
    functionRep n h (s : functions n) • P.localAct J h (LocalizedModule.mk m s) =
      P.toLocal J (P.rep h m) := by
  rw [localAct, LocalizedModule.liftOn_mk]
  exact P.smul_divTranslate J h s _

theorem localAct_smul (h : EquivGroup Unit n 1) (f : functions n) (x : P.Local J) :
    P.localAct J h (f • x) = functionRep n h f • P.localAct J h x := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    apply P.smul_translate_cancel J h s
    rw [LocalizedModule.smul'_mk, smul_localAct_mk, smul_comm, smul_localAct_mk, P.rep_smul,
      map_smul]

theorem localAct_add (h : EquivGroup Unit n 1) (x y : P.Local J) :
    P.localAct J h (x + y) = P.localAct J h x + P.localAct J h y := by
  induction x, y using LocalizedModule.induction_on₂ with
  | h m m' s s' =>
    apply P.smul_translate_cancel J h (s * s')
    rw [LocalizedModule.mk_add_mk, smul_localAct_mk, smul_add, Submonoid.smul_def,
      Submonoid.smul_def, map_add, map_add, P.rep_smul, P.rep_smul, map_smul, map_smul,
      Submonoid.coe_mul, functionRep_mul, mul_smul, mul_smul, smul_localAct_mk,
      smul_comm (functionRep n h (s : functions n)), smul_localAct_mk]

/-- The action of `B × T_sc` on the sections over the intersection of the charts in `J`:
`h (m / s) = h m / h s`. -/
def localRep : Representation ℂ (EquivGroup Unit n 1) (P.Local J) where
  toFun h :=
    { toFun := P.localAct J h
      map_add' := P.localAct_add J h
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← algebraMap_smul (functions n) c x, localAct_smul,
          show functionRep n h (algebraMap ℂ (functions n) c) = algebraMap ℂ (functions n) c
            from rfl, algebraMap_smul] }
  map_one' := LinearMap.ext fun x => by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      apply P.smul_translate_cancel J 1 s
      show functionRep n 1 (s : functions n) • P.localAct J 1 (LocalizedModule.mk m s) =
        functionRep n 1 (s : functions n) • LocalizedModule.mk m s
      rw [smul_localAct_mk, map_one, map_one, Module.End.one_apply, Module.End.one_apply,
        LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel]
      rfl
  map_mul' g h := LinearMap.ext fun x => by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      apply P.smul_translate_cancel J (g * h) s
      show functionRep n (g * h) (s : functions n) • P.localAct J (g * h) (LocalizedModule.mk m s) =
        functionRep n (g * h) (s : functions n) •
          P.localAct J g (P.localAct J h (LocalizedModule.mk m s))
      rw [smul_localAct_mk, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        ← localAct_smul, smul_localAct_mk]
      have := P.smul_localAct_mk J g (P.rep h m) 1
      rw [OneMemClass.coe_one, show functionRep n g (1 : functions n) = 1 from rfl, one_smul] at this
      exact this.symm

/-- The localised representation is rational. -/
theorem isRationalRep_localRep : IsRationalRep unitFunctions (P.localRep J) := fun x => by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
    let L : P.carrier →ₗ[ℂ] P.Local J :=
      { toFun := fun y => LocalizedModule.mk y s
        map_add' := fun y y' => by
          rw [LocalizedModule.mk_add_mk, ← smul_add, ← LocalizedModule.mk_cancel_common_left s s (y + y')]
        map_smul' := fun c y => by
          rw [RingHom.id_apply, ← algebraMap_smul (functions n) c y,
            ← algebraMap_smul (functions n) c (LocalizedModule.mk y s), LocalizedModule.smul'_mk] }
    have key : ∀ h, P.localRep J h (LocalizedModule.mk m s) =
        coverWeight J h ^ k • L (P.rep h m) := fun h => by
      apply P.smul_translate_cancel J h s
      rw [show P.localRep J h (LocalizedModule.mk m s) = P.localAct J h (LocalizedModule.mk m s)
        from rfl, P.smul_localAct_mk, ← hk, functionRep_coverFunction, hk, smul_assoc,
        ← smul_comm (coverWeight J h ^ k), smul_smul, ← mul_pow, mul_comm (coverWeight J h⁻¹),
        coverWeight_mul_inv, one_pow, one_smul]
      show _ = (s : functions n) • LocalizedModule.mk (P.rep h m) s
      rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel]
      rfl
    simp only [key]
    have hw : (fun h => coverWeight J h ^ k) ∈ equivGroupRing unitFunctions n 1 := by
      convert Subalgebra.pow_mem _ (Subalgebra.prod_mem (equivGroupRing unitFunctions n 1)
        fun w (_ : w ∈ J) => chartWeight_mem (ofLex w.1)) k using 1
      funext h
      simp [coverWeight]
    exact smul_mem_regularMaps hw (linearMap_comp_mem_regularMaps L (P.rational m))

end PeriodicComplex

end OblomkovRozansky
