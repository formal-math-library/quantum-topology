import Canon.Lemmas.StableHomotopy.SphereShiftClasses

/-!
# The suspension spectra of the spheres

The smash products of spheres are spheres, `S^m ∧ (S^n ∧ Z) = S^(m+n) ∧ Z`, and the suspension of
the suspension spectrum of `S^k ∧ Z` is the suspension spectrum of `S^(k+1) ∧ Z`.  So the
suspension spectrum of the `k`-sphere is the `k`-fold suspension of the sphere spectrum, and
`[Σ^∞ S^k, X] ≅ π_k X` for every spectrum `X` (Freed–Hopkins, Example 6.3, for `k ≥ 0`).

## Main results

* `SequentialSpectrum.SmashSphere.assoc`: the homeomorphism `S^m ∧ (S^n ∧ Z) ≃ S^(m+n) ∧ Z`.
* `SequentialSpectrum.suspensionSpectrumIso`: the isomorphism of suspension spectra of a based
  homeomorphism.
* `SequentialSpectrum.suspensionSuspensionSpectrumIso`: the isomorphism
  `(Σ^∞ (S^k ∧ Z)) ∧ S¹ ≅ Σ^∞ (S^(k+1) ∧ Z)`.
* `SequentialSpectrum.exists_equiv_homotopyClasses_suspensionSpectrum_smashSphere`: the isomorphism
  `[Σ^∞ S^k, X] ≅ π_k X`.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

namespace SequentialSpectrum

section Assoc

variable (m n : ℕ) (Z : Type u) [TopologicalSpace Z] (z₀ : Z)

/-- A point of the cube `I^(m+n) = I^m × I^n` lies on the boundary exactly when one of its two
parts does. -/
theorem append_mem_boundary_iff {m n : ℕ} (v : Fin m → I) (w : Fin n → I) :
    Fin.append v w ∈ Cube.boundary (Fin (m + n)) ↔
      v ∈ Cube.boundary (Fin m) ∨ w ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa using hi⟩
    | right i => exact Or.inr ⟨i, by simpa using hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd n i, by simpa using hi⟩
    · exact ⟨Fin.natAdd m i, by simpa using hi⟩

/-- The map `S^n ∧ Z → S^(m+n) ∧ Z`, `[w, z] ↦ [(v, w), z]`, of a point `v` of `I^m`. -/
def SmashSphere.prepend (v : Fin m → I) (x : SmashSphere n Z z₀) : SmashSphere (m + n) Z z₀ :=
  Quotient.liftOn x
    (fun q : (Fin n → I) × Z => (SmashSphere.mk (Fin.append v q.1) q.2 : SmashSphere (m + n) Z z₀))
    (by
      rintro ⟨w, z⟩ ⟨w', z'⟩ (h | ⟨h, h'⟩)
      · rw [h]
      · exact SmashSphere.mk_eq_mk_iff.2 (Or.inr
          ⟨h.imp_left fun h => (append_mem_boundary_iff _ _).2 (Or.inr h),
            h'.imp_left fun h => (append_mem_boundary_iff _ _).2 (Or.inr h)⟩))

/-- The smash product of spheres is a sphere: the homeomorphism `S^m ∧ (S^n ∧ Z) ≃ S^(m+n) ∧ Z`,
`[v, [w, z]] ↦ [(v, w), z]`. -/
def SmashSphere.assoc :
    SmashSphere m (SmashSphere n Z z₀) (SmashSphere.base n Z z₀) ≃ₜ SmashSphere (m + n) Z z₀ where
  toFun := Quotient.lift
    (fun p : (Fin m → I) × SmashSphere n Z z₀ => SmashSphere.prepend m n Z z₀ p.1 p.2)
    (by
      have key : ∀ p : (Fin m → I) × SmashSphere n Z z₀,
          p ∈ smashSphereCollapsed m (SmashSphere n Z z₀) (SmashSphere.base n Z z₀) →
          SmashSphere.prepend m n Z z₀ p.1 p.2 = SmashSphere.base (m + n) Z z₀ := by
        rintro ⟨v, x⟩ h
        obtain ⟨w, z, rfl⟩ := SmashSphere.exists_mk_eq x
        refine SmashSphere.mk_eq_base_iff.2 ?_
        rcases h with h | h
        · exact Or.inl ((append_mem_boundary_iff _ _).2 (Or.inl h))
        · exact (SmashSphere.mk_eq_base_iff.1 h).imp_left
            fun h => (append_mem_boundary_iff _ _).2 (Or.inr h)
      rintro p q (rfl | ⟨hp, hq⟩)
      · rfl
      · exact (key p hp).trans (key q hq).symm)
  invFun := Quotient.lift
    (fun p : (Fin (m + n) → I) × Z => (SmashSphere.mk (fun i => p.1 (Fin.castAdd n i))
      (SmashSphere.mk (fun i => p.1 (Fin.natAdd m i)) p.2) :
        SmashSphere m (SmashSphere n Z z₀) (SmashSphere.base n Z z₀)))
    (by
      have key : ∀ p : (Fin (m + n) → I) × Z, p ∈ smashSphereCollapsed (m + n) Z z₀ →
          (SmashSphere.mk (fun i => p.1 (Fin.castAdd n i))
            (SmashSphere.mk (fun i => p.1 (Fin.natAdd m i)) p.2) :
              SmashSphere m (SmashSphere n Z z₀) (SmashSphere.base n Z z₀)) =
            SmashSphere.base m _ _ := by
        rintro ⟨w, z⟩ h
        refine SmashSphere.mk_eq_base_iff.2 ?_
        rcases h with ⟨i, hi⟩ | h
        · induction i using Fin.addCases with
          | left i => exact Or.inl ⟨i, hi⟩
          | right i => exact Or.inr (SmashSphere.mk_eq_base_iff.2 (Or.inl ⟨i, hi⟩))
        · exact Or.inr (SmashSphere.mk_eq_base_iff.2 (Or.inr h))
      rintro p q (rfl | ⟨hp, hq⟩)
      · rfl
      · exact (key p hp).trans (key q hq).symm)
  left_inv x := by
    obtain ⟨v, y, rfl⟩ := SmashSphere.exists_mk_eq x
    obtain ⟨w, z, rfl⟩ := SmashSphere.exists_mk_eq y
    change (SmashSphere.mk (fun i => Fin.append v w (Fin.castAdd n i))
      (SmashSphere.mk (fun i => Fin.append v w (Fin.natAdd m i)) z) :
        SmashSphere m (SmashSphere n Z z₀) (SmashSphere.base n Z z₀)) = _
    simp only [Fin.append_left, Fin.append_right]
  right_inv x := by
    obtain ⟨v, z, rfl⟩ := SmashSphere.exists_mk_eq x
    exact congrArg (fun v => (SmashSphere.mk v z : SmashSphere (m + n) Z z₀))
      (Fin.append_castAdd_natAdd (f := v))
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    refine (isQuotientMap_quotient_mk'
      (s := smashSphereSetoid n Z z₀)).continuous_lift_prod_right ?_
    exact continuous_quotient_mk'.comp (((Fin.appendHomeomorph (X := I) m n).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  continuous_invFun := by
    refine Continuous.quotient_lift ?_ _
    exact continuous_quotient_mk'.comp
      ((continuous_pi fun i => (continuous_apply _).comp continuous_fst).prodMk
        (continuous_quotient_mk'.comp
          ((continuous_pi fun i => (continuous_apply _).comp continuous_fst).prodMk
            continuous_snd)))

end Assoc

section Iso

variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W] {z₀ : Z} {w₀ : W}

/-- The isomorphism `Σ^∞ Z ≅ Σ^∞ W` of a based homeomorphism. -/
def suspensionSpectrumIso (e : Z ≃ₜ W) (he : e z₀ = w₀) :
    suspensionSpectrum Z z₀ ≅ suspensionSpectrum W w₀ where
  hom := suspensionSpectrumMap (e : C(Z, W)) he
  inv := suspensionSpectrumMap (e.symm : C(W, Z))
    ((congrArg e.symm he.symm).trans (e.symm_apply_apply z₀))
  hom_inv_id := hom_ext fun n x => by
    obtain ⟨v, z, rfl⟩ := SmashSphere.exists_mk_eq x
    exact congrArg (SmashSphere.mk v) (e.symm_apply_apply z)
  inv_hom_id := hom_ext fun n x => by
    obtain ⟨v, z, rfl⟩ := SmashSphere.exists_mk_eq x
    exact congrArg (SmashSphere.mk v) (e.apply_symm_apply z)

end Iso

section Suspension

variable (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (k n : ℕ)

/-- The map `S^n ∧ (S^k ∧ Z) → S^n ∧ (S^(k+1) ∧ Z)`, `[v, x] ↦ [v, [t, x]]`, of a point `t` of the
interval. -/
def SmashSphere.insertCircle (t : I)
    (x : SmashSphere n (SmashSphere k Z z₀) (SmashSphere.base k Z z₀)) :
    SmashSphere n (SmashSphere (k + 1) Z z₀) (SmashSphere.base (k + 1) Z z₀) :=
  Quotient.liftOn x
    (fun q : (Fin n → I) × SmashSphere k Z z₀ =>
      (SmashSphere.mk q.1 (SmashSphere.suspend k Z z₀ (t, q.2)) :
        SmashSphere n (SmashSphere (k + 1) Z z₀) (SmashSphere.base (k + 1) Z z₀)))
    (by
      have hb : SmashSphere.suspend k Z z₀ (t, SmashSphere.base k Z z₀) =
          SmashSphere.base (k + 1) Z z₀ :=
        (suspensionSpectrum Z z₀).structMap_base k t
      rintro ⟨w, z⟩ ⟨w', z'⟩ (h | ⟨h, h'⟩)
      · rw [h]
      · exact SmashSphere.mk_eq_mk_iff.2 (Or.inr
          ⟨h.imp_right fun h =>
              (congrArg (fun y => SmashSphere.suspend k Z z₀ (t, y)) h).trans hb,
            h'.imp_right fun h =>
              (congrArg (fun y => SmashSphere.suspend k Z z₀ (t, y)) h).trans hb⟩))

theorem SmashSphere.continuous_insertCircle :
    Continuous fun p : SmashSphere n (SmashSphere k Z z₀) (SmashSphere.base k Z z₀) × I =>
      SmashSphere.insertCircle Z z₀ k n p.2 p.1 := by
  refine (isQuotientMap_quotient_mk' (s := smashSphereSetoid n (SmashSphere k Z z₀)
    (SmashSphere.base k Z z₀))).continuous_lift_prod_left ?_
  exact continuous_quotient_mk'.comp ((continuous_fst.comp continuous_fst).prodMk
    ((SmashSphere.suspend k Z z₀).continuous.comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

/-- The map `(Σ^∞ (S^k ∧ Z)) ∧ S¹ → Σ^∞ (S^(k+1) ∧ Z)`, `[[v, x], t] ↦ [v, [t, x]]`. -/
def suspensionToSuspensionSpectrum :
    (suspensionSpectrum (SmashSphere k Z z₀) (SmashSphere.base k Z z₀)).suspension ⟶
      suspensionSpectrum (SmashSphere (k + 1) Z z₀) (SmashSphere.base (k + 1) Z z₀) where
  app n := ⟨Quot.lift (fun p : SmashSphere n (SmashSphere k Z z₀) (SmashSphere.base k Z z₀) × I =>
      SmashSphere.insertCircle Z z₀ k n p.2 p.1) (by
        have key : ∀ p : SmashSphere n (SmashSphere k Z z₀) (SmashSphere.base k Z z₀) × I,
            (suspensionSpectrum (SmashSphere k Z z₀) (SmashSphere.base k Z z₀)).IsCollapsed
              I {0, 1} n p →
            SmashSphere.insertCircle Z z₀ k n p.2 p.1 = SmashSphere.base n _ _ := by
          rintro ⟨x, t⟩ h
          obtain ⟨v, y, rfl⟩ := SmashSphere.exists_mk_eq x
          refine SmashSphere.mk_eq_base_iff.2 ?_
          rcases h with h | h
          · rcases SmashSphere.mk_eq_base_iff.1 h with h | h
            · exact Or.inl h
            · right
              rw [h]
              exact (suspensionSpectrum Z z₀).structMap_base k t
          · right
            rcases h with h | h
            · rw [show t = 0 from h]
              exact (suspensionSpectrum Z z₀).structMap_zero k y
            · rw [show t = 1 from h]
              exact (suspensionSpectrum Z z₀).structMap_one k y
        exact fun p q h => (key p h.1).trans (key q h.2).symm),
    continuous_quot_lift _ (SmashSphere.continuous_insertCircle Z z₀ k n)⟩
  app_base n := SmashSphere.mk_eq_base_iff.2 (Or.inr ((suspensionSpectrum Z z₀).structMap_base k 0))
  app_structMap n t x := by
    induction x using Quot.ind with
    | _ p =>
      obtain ⟨x, r⟩ := p
      obtain ⟨v, y, rfl⟩ := SmashSphere.exists_mk_eq x
      rfl

/-- The map `S^(k+1) ∧ Z → (S^n ∧ (S^k ∧ Z)) ∧ S¹`, `[w, z] ↦ [[v, [w', z]], w₀]`, where `w₀` is the
first coordinate of `w` and `w'` are the others, of a point `v` of `I^n`. -/
def SmashSphere.extractCircle (v : Fin n → I) (x : SmashSphere (k + 1) Z z₀) :
    (suspensionSpectrum (SmashSphere k Z z₀) (SmashSphere.base k Z z₀)).suspension.space n :=
  Quotient.liftOn x
    (fun q : (Fin (k + 1) → I) × Z =>
      (Quot.mk _ ((SmashSphere.mk v (SmashSphere.mk (fun i => q.1 i.succ) q.2) :
        SmashSphere n (SmashSphere k Z z₀) (SmashSphere.base k Z z₀)), q.1 0) :
          (suspensionSpectrum (SmashSphere k Z z₀)
            (SmashSphere.base k Z z₀)).SmashSpace I {0, 1} n))
    (by
      have key : ∀ q : (Fin (k + 1) → I) × Z, q ∈ smashSphereCollapsed (k + 1) Z z₀ →
          (suspensionSpectrum (SmashSphere k Z z₀) (SmashSphere.base k Z z₀)).IsCollapsed I {0, 1} n
            ((SmashSphere.mk v (SmashSphere.mk (fun i => q.1 i.succ) q.2) :
              SmashSphere n (SmashSphere k Z z₀) (SmashSphere.base k Z z₀)), q.1 0) := by
        rintro ⟨w, z⟩ h
        rcases h with ⟨i, hi⟩ | h
        · induction i using Fin.cases with
          | zero => exact Or.inr hi
          | succ i => exact Or.inl (SmashSphere.mk_eq_base_iff.2 (Or.inr
              (SmashSphere.mk_eq_base_iff.2 (Or.inl ⟨i, hi⟩))))
        · exact Or.inl (SmashSphere.mk_eq_base_iff.2 (Or.inr
              (SmashSphere.mk_eq_base_iff.2 (Or.inr h))))
      rintro p q (h | ⟨h, h'⟩)
      · rw [h]
      · exact Quot.sound ⟨key p h, key q h'⟩)

theorem SmashSphere.continuous_extractCircle :
    Continuous fun p : (Fin n → I) × SmashSphere (k + 1) Z z₀ =>
      SmashSphere.extractCircle Z z₀ k n p.1 p.2 := by
  refine (isQuotientMap_quotient_mk'
    (s := smashSphereSetoid (k + 1) Z z₀)).continuous_lift_prod_right ?_
  refine continuous_quot_mk.comp (Continuous.prodMk ?_ ((continuous_apply 0).comp
    (continuous_fst.comp continuous_snd)))
  exact continuous_quotient_mk'.comp (continuous_fst.prodMk (continuous_quotient_mk'.comp
    ((continuous_pi fun i => (continuous_apply i.succ).comp
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))))

/-- The isomorphism `(Σ^∞ (S^k ∧ Z)) ∧ S¹ ≅ Σ^∞ (S^(k+1) ∧ Z)`, `[[v, x], t] ↦ [v, [t, x]]`. -/
def suspensionSuspensionSpectrumIso :
    (suspensionSpectrum (SmashSphere k Z z₀) (SmashSphere.base k Z z₀)).suspension ≅
      suspensionSpectrum (SmashSphere (k + 1) Z z₀) (SmashSphere.base (k + 1) Z z₀) where
  hom := suspensionToSuspensionSpectrum Z z₀ k
  inv :=
    { app n := ⟨Quotient.lift (fun p : (Fin n → I) × SmashSphere (k + 1) Z z₀ =>
          SmashSphere.extractCircle Z z₀ k n p.1 p.2) (by
            have key : ∀ p : (Fin n → I) × SmashSphere (k + 1) Z z₀,
                p ∈ smashSphereCollapsed n (SmashSphere (k + 1) Z z₀)
                  (SmashSphere.base (k + 1) Z z₀) →
                SmashSphere.extractCircle Z z₀ k n p.1 p.2 =
                  (suspensionSpectrum (SmashSphere k Z z₀)
                    (SmashSphere.base k Z z₀)).suspension.base n := by
              rintro ⟨v, x⟩ h
              obtain ⟨w, z, rfl⟩ := SmashSphere.exists_mk_eq x
              refine smashSpace_eq_base _ (0 : I) ?_
              rcases h with h | h
              · exact Or.inl (SmashSphere.mk_eq_base_iff.2 (Or.inl h))
              · rcases SmashSphere.mk_eq_base_iff.1 h with ⟨i, hi⟩ | h
                · induction i using Fin.cases with
                  | zero => exact Or.inr hi
                  | succ i => exact Or.inl (SmashSphere.mk_eq_base_iff.2 (Or.inr
                      (SmashSphere.mk_eq_base_iff.2 (Or.inl ⟨i, hi⟩))))
                · exact Or.inl (SmashSphere.mk_eq_base_iff.2 (Or.inr
                    (SmashSphere.mk_eq_base_iff.2 (Or.inr h))))
            rintro p q (rfl | ⟨hp, hq⟩)
            · rfl
            · exact (key p hp).trans (key q hq).symm),
        (SmashSphere.continuous_extractCircle Z z₀ k n).quotient_lift _⟩
      app_base n := smashSpace_eq_base _ (0 : I) (Or.inl (SmashSphere.mk_eq_base_iff.2 (Or.inr
        (SmashSphere.mk_eq_base_iff.2 (Or.inr rfl)))))
      app_structMap n t x := by
        obtain ⟨v, y, rfl⟩ := SmashSphere.exists_mk_eq x
        obtain ⟨w, z, rfl⟩ := SmashSphere.exists_mk_eq y
        rfl }
  hom_inv_id := hom_ext fun n x => by
    induction x using Quot.ind with
    | _ p =>
      obtain ⟨x, r⟩ := p
      obtain ⟨v, y, rfl⟩ := SmashSphere.exists_mk_eq x
      obtain ⟨w, z, rfl⟩ := SmashSphere.exists_mk_eq y
      rfl
  inv_hom_id := hom_ext fun n x => by
    obtain ⟨v, y, rfl⟩ := SmashSphere.exists_mk_eq x
    obtain ⟨w, z, rfl⟩ := SmashSphere.exists_mk_eq y
    exact congrArg (fun w : Fin (k + 1) → I => (SmashSphere.mk v (SmashSphere.mk w z) :
      SmashSphere n (SmashSphere (k + 1) Z z₀) (SmashSphere.base (k + 1) Z z₀)))
      (Fin.cons_self_tail w)

/-- The homeomorphism `S⁰ ∧ Z ≃ Z`. -/
def SmashSphere.zeroHomeomorph : SmashSphere 0 Z z₀ ≃ₜ Z where
  toFun := Quotient.lift (fun p : (Fin 0 → I) × Z => p.2) (by
    rintro ⟨v, z⟩ ⟨v', z'⟩ (h | ⟨h, h'⟩)
    · exact congrArg Prod.snd h
    · exact (h.resolve_left fun ⟨i, _⟩ => i.elim0).trans
        (h'.resolve_left fun ⟨i, _⟩ => i.elim0).symm)
  invFun z := SmashSphere.mk (fun i => i.elim0) z
  left_inv x := by
    obtain ⟨v, z, rfl⟩ := SmashSphere.exists_mk_eq x
    exact congrArg (fun w : Fin 0 → I => (SmashSphere.mk w z : SmashSphere 0 Z z₀))
      (funext fun i => i.elim0)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

/-- The suspension spectrum of `S^k ∧ Z` is the `k`-fold suspension of the suspension spectrum of
`Z`. -/
theorem nonempty_iterate_suspension_iso_smashSphere (k : ℕ) :
    Nonempty (suspension^[k] (suspensionSpectrum Z z₀) ≅
      suspensionSpectrum (SmashSphere k Z z₀) (SmashSphere.base k Z z₀)) := by
  induction k with
  | zero => exact ⟨(suspensionSpectrumIso (z₀ := SmashSphere.base 0 Z z₀)
      (SmashSphere.zeroHomeomorph Z z₀) rfl).symm⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨Iso.trans ?_ (suspensionSuspensionSpectrumIso Z z₀ k)⟩
    exact
      { hom := smashPairMap I {0, 1} e.hom 0
        inv := smashPairMap I {0, 1} e.inv 0
        hom_inv_id := hom_ext fun n x => by
          induction x using Quot.ind with
          | _ p => exact congrArg (Quot.mk _) (Prod.ext
              (congrArg (fun f => Hom.app f n p.1) e.hom_inv_id) rfl)
        inv_hom_id := hom_ext fun n x => by
          induction x using Quot.ind with
          | _ p => exact congrArg (Quot.mk _) (Prod.ext
              (congrArg (fun f => Hom.app f n p.1) e.inv_hom_id) rfl) }

end Suspension

/-- `[Σ^∞ S^k, X] ≅ π_k X`: there is a bijection from the set of homotopy classes of maps from the
suspension spectrum of the `k`-sphere `S^k ∧ S⁰` into `X` onto `π_k X` that takes sums to
products. -/
theorem exists_equiv_homotopyClasses_suspensionSpectrum_smashSphere (k : ℕ)
    (X : SequentialSpectrum.{u}) :
    ∃ e : HomotopyClasses (suspensionSpectrum (SmashSphere k (ULift.{u} Bool) ⟨false⟩)
        (SmashSphere.base k _ _)) X ≃ X.homotopyGroup k,
      ∀ f g, e (hoAdd X f g) = e f * e g := by
  obtain ⟨i⟩ := nonempty_iterate_suspension_iso_smashSphere (ULift.{u} Bool) ⟨false⟩ k
  obtain ⟨e, he⟩ := exists_equiv_homotopyClasses_iterate_suspension_sphereSpectrum k X
  refine ⟨((toHomotopyCategory.mapIso i).homCongr (Iso.refl _)).symm.trans e, fun f g => ?_⟩
  refine Eq.trans (congrArg e ?_) (he _ _)
  simp only [Iso.homCongr_symm, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_symm, Iso.refl_hom,
    Category.comp_id]
  exact comp_hoAdd X _ f g

end SequentialSpectrum
