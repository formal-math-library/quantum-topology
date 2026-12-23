/-
The values of orientations at bases of the cohomology.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.BaseProduct
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairBases
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairOrientation

/-!
# The values of orientations at bases of the cohomology

An element of the determinant line of a complex has a value at every pair of bases of its cohomology
groups.  The values of an orientation of the complex of a pair of spaces make an orientation of that
pair.

## Main definitions

* `StatementNotions.OpenModuli.baseValue`: the value of an element of a determinant line.
* `StatementNotions.OpenModuli.Orientation.toPair`: the orientation of a pair of spaces.
-/

open AlgebraicTopology Set Function DetCohomology Module

universe u v

noncomputable section

namespace StatementNotions.OpenModuli

section Value

variable {R : Type u} [CommRing R] {M₀ M₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [Module R M₀] [Module R M₁] {d : M₀ →ₗ[R] M₁} {p q : ℕ}

/-- The value of an element of the determinant line at bases of the cohomology groups. -/
def baseValue (ω : detLine d) (b : Basis (Fin p) R (LinearMap.ker d))
    (c : Basis (Fin q) R (M₁ ⧸ LinearMap.range d)) : R :=
  ω.1 ⟨basisApprox b (surjInv (Submodule.mkQ_surjective _) ∘ c),
    isQuis_basisApprox b c fun _ => surjInv_eq _ _⟩

theorem eval_basisApprox (ω : detLine d) (b : Basis (Fin p) R (LinearMap.ker d))
    (c : Basis (Fin q) R (M₁ ⧸ LinearMap.range d)) {v : Fin q → M₁}
    (hv : ∀ i, (LinearMap.range d).mkQ (v i) = c i) :
    ω.1 ⟨basisApprox b v, isQuis_basisApprox b c hv⟩ = baseValue ω b c := by
  refine (detLine_basisApprox ω b b c c (v := surjInv (Submodule.mkQ_surjective _) ∘ c)
    (fun _ => surjInv_eq _ _) hv).trans ?_
  rw [b.det_self, c.det_self, one_mul, one_mul, baseValue]

theorem baseValue_eq_det_mul (ω : detLine d) (b b' : Basis (Fin p) R (LinearMap.ker d))
    (c c' : Basis (Fin q) R (M₁ ⧸ LinearMap.range d)) :
    baseValue ω b' c' = b'.det b * c.det c' * baseValue ω b c :=
  detLine_basisApprox ω b b' c c' (fun _ => surjInv_eq _ _) fun _ => surjInv_eq _ _

/-- Maps that are bijective on cohomology respect the values at bases. -/
theorem baseValue_detLineMap {N₀ N₁ : Type v} [AddCommGroup N₀] [AddCommGroup N₁] [Module R N₀]
    [Module R N₁] {d' : N₀ →ₗ[R] N₁} {φ : Square d d'} (hφ : φ.IsQuis) (ω : detLine d')
    {b : Basis (Fin p) R (LinearMap.ker d)} {c : Basis (Fin q) R (M₁ ⧸ LinearMap.range d)}
    {b' : Basis (Fin p) R (LinearMap.ker d')} {c' : Basis (Fin q) R (N₁ ⧸ LinearMap.range d')}
    (hb : ∀ i, φ.φ₀ (b i) = b' i)
    (hc : ∀ i m, (LinearMap.range d).mkQ m = c i → (LinearMap.range d').mkQ (φ.φ₁ m) = c' i) :
    baseValue (detLineMap φ hφ ω) b c = baseValue ω b' c' := by
  let v := surjInv (LinearMap.range d).mkQ_surjective ∘ c
  have hv : ∀ i, (LinearMap.range d').mkQ (φ.φ₁ (v i)) = c' i := fun i => hc i _ (surjInv_eq _ _)
  refine .trans (congrArg ω.1 (Subtype.ext ?_)) (eval_basisApprox ω b' c' hv)
  simp only [Approx.push, basisApprox, Approx.mk.injEq, heq_eq_eq, true_and]
  constructor <;> refine ext_single fun i => ?_
  · simp [hb]
  · simp [ofColumns_single, v]

end Value

/-- The determinant of a change of integer bases is that of the opposite change. -/
theorem det_comm {M : Type*} [AddCommGroup M] {n : ℕ} (b b' : Basis (Fin n) ℤ M) :
    b.det b' = b'.det b := by
  rw [← b.det_inv b', Int.units_inv_eq_self, IsUnit.unit_spec]

section Pair

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {A : Set S} {B : Set T}

theorem det_map_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] {n : ℕ}
    (b b' : Basis (Fin n) ℤ M) (e : M ≃ₗ[ℤ] N) : (b.map e).det (b'.map e) = b.det b' := by
  rw [Basis.det_map]
  exact congrArg b.det (funext fun i => by simp)

theorem Orientation.isUnit_baseValue {M₀ M₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁]
    {d : M₀ →ₗ[ℤ] M₁} (o : Orientation d) {p q : ℕ} (b : Basis (Fin p) ℤ (LinearMap.ker d))
    (c : Basis (Fin q) ℤ (M₁ ⧸ LinearMap.range d)) : IsUnit (baseValue o.toLine b c) :=
  o.isUnit _

/-- The orientation of a pair of spaces given by one of its complex. -/
def Orientation.toPair (o : Orientation (relCoboundary A)) : PairOrientation A :=
  ⟨fun _ _ b c => (o.isUnit_baseValue (b.map (relH0Equiv A)) (c.map (relH1Equiv A))).unit,
    fun m n b b' c c' => by
      rw [IsUnit.unit_spec, IsUnit.unit_spec, baseValue_eq_det_mul _ (b.map (relH0Equiv A)) _
        (c.map (relH1Equiv A)), det_map_map, det_map_map, det_comm b']⟩

variable {m n : ℕ}

theorem Orientation.toPair_apply (o : Orientation (relCoboundary A))
    (b : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ A 0))
    (c : Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ A 1)) :
    (o.toPair.1 m n b c : ℤ) =
      baseValue o.toLine (b.map (relH0Equiv A)) (c.map (relH1Equiv A)) := rfl

/-- Orientations of a complex are equal if they are so at one pair of bases. -/
theorem Orientation.ext_baseValue {M₀ M₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁]
    {d : M₀ →ₗ[ℤ] M₁} {o o' : Orientation d} (b : Basis (Fin m) ℤ (LinearMap.ker d))
    (c : Basis (Fin n) ℤ (M₁ ⧸ LinearMap.range d))
    (h : baseValue o.toLine b c = baseValue o'.toLine b c) : o = o' :=
  toLine_injective (detLine_ext _ h)

theorem Orientation.toPair_injective :
    Injective (toPair : Orientation (relCoboundary A) → PairOrientation A) := fun o o' h => by
  obtain ⟨a⟩ := o.nonempty_res
  obtain ⟨m, n, ⟨b⟩, ⟨c⟩⟩ := exists_bases a
  refine ext_baseValue (b.map (relH0Equiv A)) (c.map (relH1Equiv A)) ?_
  rw [← toPair_apply, h, toPair_apply]

/-- Orientations of a pair are equal if they are so at one pair of bases. -/
theorem PairOrientation.ext_apply {p p' : PairOrientation A}
    (b : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ A 0))
    (c : Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ A 1)) (h : p.1 m n b c = p'.1 m n b c) :
    p = p' := by
  refine Subtype.ext (funext fun m' => funext fun n' => funext fun b' => funext fun c' =>
    Units.ext ?_)
  obtain rfl := Fin.equiv_iff_eq.1 ⟨b'.indexEquiv b⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨c'.indexEquiv c⟩
  rw [p.2 _ _ b b' c c', p'.2 _ _ b b' c c', h]

theorem Orientation.toPair_neg (o : Orientation (relCoboundary A)) : (-o).toPair = -o.toPair :=
  Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun _ => Units.ext rfl)

theorem Orientation.exists_toPair_eq (a : Res (relCoboundary A)) (p : PairOrientation A) :
    ∃ o : Orientation (relCoboundary A), o.toPair = p := by
  obtain ⟨m, n, ⟨b⟩, ⟨c⟩⟩ := exists_bases a
  obtain ⟨o⟩ := nonempty_of_res a
  by_cases h : p.1 m n b c = o.toPair.1 m n b c
  · exact ⟨o, PairOrientation.ext_apply b c h.symm⟩
  · exact ⟨-o, PairOrientation.ext_apply b c (by rw [toPair_neg, Int.units_ne_iff_eq_neg.1 h]; rfl)⟩

theorem relH1Equiv_map {f : C(S, T)} {h : MapsTo f A B} {y : relativeCohomology ℤ T ℤ B 1}
    {e : relCocycles B} (he : (LinearMap.range (relCoboundary B)).mkQ e = relH1Equiv B y) :
    (LinearMap.range (relCoboundary A)).mkQ ((relRestrict f h).φ₁ e) =
      relH1Equiv A (relativeCohomology.map ℤ ℤ 1 f h y) := by
  obtain ⟨φ, rfl⟩ := (relCocyclesEquiv B).surjective e
  obtain rfl : Submodule.Quotient.mk φ = y := (relH1Equiv B).injective he
  rw [relativeCohomology.map_mk, relH1Equiv_mk, relCocyclesEquiv_map]
  rfl

/-- Pullback of orientations of complexes and of pairs agree. -/
theorem Orientation.pull_toPair {f : C(S, T)} {h : MapsTo f A B}
    (hf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)) (hq : (relRestrict f h).IsQuis)
    (o : Orientation (relCoboundary B)) : o.toPair.pull f h hf = (o.map hq).toPair := by
  refine Subtype.ext (funext fun m => funext fun n => funext fun b => funext fun c => Units.ext ?_)
  rw [toPair_apply]
  refine (toPair_apply _ _ _).trans ?_
  rw [← detLineMap_map hq o]
  refine baseValue_detLineMap hq _ (fun i => ?_) fun i e he => ?_
  · rw [Basis.map_apply, Basis.map_apply, Basis.map_apply, ← relH0Equiv_map (h := h)]
    exact congrArg (fun y => (relH0Equiv A y).1) (LinearEquiv.apply_ofBijective_symm_apply _ _)
  · refine (relH1Equiv_map he).trans (congrArg (relH1Equiv A) ?_)
    exact LinearEquiv.apply_ofBijective_symm_apply (h := hf 1 one_lt_two) _ _

/-- Maps of pairs that are bijective on cohomology are so on that of the complexes. -/
theorem isQuis_of_bijective_map {f : C(S, T)} {h : MapsTo f A B}
    (hf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)) : (relRestrict f h).IsQuis := by
  have key : ∀ e : relCocycles B, ∃ y, (LinearMap.range (relCoboundary B)).mkQ e = relH1Equiv B y :=
    fun e => ⟨(relH1Equiv B).symm (Submodule.Quotient.mk e),
      ((relH1Equiv B).apply_symm_apply (Submodule.Quotient.mk e)).symm⟩
  refine ⟨fun m hm hm' => ?_, fun n hn => ?_, fun e n hen => ?_, fun n => ?_⟩
  · obtain ⟨x, hx⟩ := (relH0Equiv B).surjective ⟨m, hm⟩
    obtain rfl : (relH0Equiv B x).1 = m := congrArg Subtype.val hx
    rw [← relH0Equiv_map (h := h)] at hm'
    have := (relH0Equiv A).map_eq_zero_iff.1 (Subtype.ext hm')
    rw [(hf 0 two_pos).1 (this.trans (map_zero _).symm), map_zero]
    rfl
  · obtain ⟨y, hy⟩ := (relH0Equiv A).surjective ⟨n, hn⟩
    obtain ⟨x, rfl⟩ := (hf 0 two_pos).2 y
    exact ⟨(relH0Equiv B x).1, (relH0Equiv B x).2,
      (relH0Equiv_map x).symm.trans (congrArg Subtype.val hy)⟩
  · obtain ⟨y, hy⟩ := key e
    have h₀ : (LinearMap.range (relCoboundary A)).mkQ ((relRestrict f h).φ₁ e) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨n, hen.symm⟩
    rw [relH1Equiv_map hy, LinearEquiv.map_eq_zero_iff] at h₀
    rw [(hf 1 one_lt_two).1 (h₀.trans (map_zero _).symm), map_zero] at hy
    exact (Submodule.Quotient.mk_eq_zero _).1 hy
  · obtain ⟨y, hy⟩ := (relH1Equiv A).surjective (Submodule.Quotient.mk n)
    obtain ⟨x, rfl⟩ := (hf 1 one_lt_two).2 y
    obtain ⟨e, he⟩ := (LinearMap.range (relCoboundary B)).mkQ_surjective (relH1Equiv B x)
    obtain ⟨m, hm⟩ := (Submodule.Quotient.eq _).1 (hy.symm.trans (relH1Equiv_map (h := h) he).symm)
    exact ⟨e, m, by rw [hm, add_sub_cancel]⟩

theorem Orientation.isOne_toPair {o : Orientation (relCoboundary A)} :
    o.toPair.IsOne ↔ o.IsOne := by
  have key : ∀ (b : Basis (Fin 0) ℤ (LinearMap.ker (relCoboundary A)))
      (c : Basis (Fin 0) ℤ (relCocycles A ⧸ LinearMap.range (relCoboundary A))),
      basisApprox b (surjInv (Submodule.mkQ_surjective _) ∘ c) = zeroApprox (relCoboundary A) :=
    fun b c => by
      simp only [basisApprox, zeroApprox, Approx.mk.injEq, heq_eq_eq, true_and]
      exact ⟨ext_single fun i => i.elim0, ext_single fun i => i.elim0⟩
  constructor
  · rintro ⟨b, c, h⟩
    have h' := key (b.map (relH0Equiv A)) (c.map (relH1Equiv A))
    exact ⟨h' ▸ isQuis_basisApprox _ _ fun _ => surjInv_eq _ _,
      (congrArg o.toLine.1 (Subtype.ext h')).symm.trans (congrArg Units.val h)⟩
  · rintro ⟨h, ho⟩
    have h' := isQuis_zeroApprox_iff.1 h
    have : Subsingleton (LinearMap.ker (relCoboundary A)) := by
      rw [LinearMap.ker_eq_bot.2 h'.1]
      infer_instance
    have : Subsingleton (relCocycles A ⧸ LinearMap.range (relCoboundary A)) :=
      Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 h'.2)
    have := (relH0Equiv A).toEquiv.subsingleton
    have := (relH1Equiv A).toEquiv.subsingleton
    refine ⟨Basis.empty _, Basis.empty _, Units.ext ?_⟩
    exact (congrArg o.toLine.1 (Subtype.ext (key _ _))).trans ho

end Pair

end StatementNotions.OpenModuli
