import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.KashiwaraVergne.Homogeneous

/-!
# The pentagon equation as an equation between series in the chords

The two sides of the pentagon relation of a series `Ψ(A, B)` are written as noncommutative formal
series in the chords on four strands. They are group-like when `Ψ` is, and the pentagon equation
of `KV.IsDrinfeldAssociator` for the series `Ψ(B, A)` says that the terms of the same degree of
the two sides act in the same way on the series in four variables.

## Main results

* `RefinedNotions.DrinfeldSeries.eq_of_opSum_eq`: a series of operators, the coefficient of degree
  `d` of which is homogeneous of degree `d`, is determined by its sum.
* `RefinedNotions.DrinfeldSeries.chordRep_component_eq`: the pentagon equation, degree by degree.
-/

open GradedCompletion (component degreeGE)
open FreeAlgebra (gradedPart)

namespace RefinedNotions.DrinfeldSeries

open KV KV.Ass ChordDiagram

variable {K : Type*} [Field K] {X Y : Type*}

/-! ### Homogeneous operators -/

/-- An operator on noncommutative formal series is homogeneous of degree `d` when it sends
homogeneous series of degree `m` to homogeneous series of degree `m + d`. -/
def IsHomogeneousBy (d : ℕ) (T : Module.End K (Ass K X)) : Prop :=
  ∀ m, ∀ f ∈ homPart K X m, T f ∈ homPart K X (m + d)

/-- The product of `m` letters is homogeneous of degree `m`. -/
theorem prod_gen_mem_homPart (l : List X) :
    (l.map (gen : X → Ass K X)).prod ∈ homPart K X l.length := by
  induction l with
  | nil => exact one_mem_homPart
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact mul_mem_homPart (gen_mem_homPart x) ih

/-- The tangential derivation of a tuple of linear forms is homogeneous of degree one. -/
theorem isHomogeneousBy_tupleDer {n : ℕ} {u : Fin n → Ass K (Fin n)}
    (hu : ∀ k, u k ∈ homPart K (Fin n) 1) : IsHomogeneousBy 1 (tupleDer u) := by
  have hg : ∀ k, tupleDer u (gen k) ∈ homPart K (Fin n) 2 := fun k => by
    have h1 := mul_mem_homPart (gen_mem_homPart k) (hu k)
    have h2 := mul_mem_homPart (hu k) (gen_mem_homPart k)
    rw [one_add_one_eq_two] at h1 h2
    rw [tupleDer_gen]
    exact Submodule.sub_mem _ h1 h2
  have hl : ∀ l : List (Fin n), tupleDer u (l.map (gen : Fin n → Ass K (Fin n))).prod ∈
      homPart K (Fin n) (l.length + 1) := by
    intro l
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, tupleDer_one]
      exact Submodule.zero_mem _
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, tupleDer_mul, List.length_cons]
      refine Submodule.add_mem _ ?_ ?_
      · have h := mul_mem_homPart (gen_mem_homPart (K := K) x) ih
        rwa [show 1 + (l.length + 1) = l.length + 1 + 1 by omega] at h
      · have h := mul_mem_homPart (hg x) (prod_gen_mem_homPart l)
        rwa [show 2 + l.length = l.length + 1 + 1 by omega] at h
  intro m f hf
  rw [← homComp_of_mem_homPart hf]
  change tupleDer u (FreeAlgebra.lift K gen (component (gradedPart K (Fin n)) m f)) ∈ _
  have hm := component_mem m f
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hm
  generalize component (gradedPart K (Fin n)) m f = p at hm ⊢
  induction hm using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨w, hw, rfl⟩ := hP
    have hw : w.length = m := hw
    subst hw
    rw [lift_basisFreeMonoid]
    exact hl w.toList
  | zero => simp
  | add P Q _ _ ihP ihQ => rw [map_add, map_add]; exact Submodule.add_mem _ ihP ihQ
  | smul r P _ ihP => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ihP

/-- The value at homogeneous operators of degree one of a noncommutative polynomial of degree `d`
is homogeneous of degree `d`. -/
theorem isHomogeneousBy_lift {N : Y → Module.End K (Ass K X)} (hN : ∀ y, IsHomogeneousBy 1 (N y))
    {d : ℕ} {P : FreeAlgebra K Y} (hP : P ∈ gradedPart K Y d) :
    IsHomogeneousBy d (FreeAlgebra.lift K N P) := by
  intro m f hf
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨w, hw, rfl⟩ := hP
    have hw : w.length = d := hw
    subst hw
    have e : FreeAlgebra.lift K N (FreeAlgebra.basisFreeMonoid K Y w) = (w.toList.map N).prod :=
      lift_basisFreeMonoid N w
    rw [e]
    change (w.toList.map N).prod f ∈ homPart K X (m + w.toList.length)
    induction w.toList with
    | nil => exact hf
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons, ← add_assoc]
      exact hN x _ _ ih
  | zero => simp
  | add P Q _ _ ihP ihQ =>
    rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ihP ihQ
  | smul r P _ ihP =>
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ihP

/-- A series of operators, the coefficient of degree `d` of which is homogeneous of degree `d`
and raises degrees by `d`, is determined by its sum. -/
theorem eq_of_opSum_eq {P Q : PowerSeries (Module.End K (Ass K X))} (hP : IsGradedSeries P)
    (hQ : IsGradedSeries Q) (hP' : ∀ d, IsHomogeneousBy d (PowerSeries.coeff d P))
    (hQ' : ∀ d, IsHomogeneousBy d (PowerSeries.coeff d Q)) (h : opSum P = opSum Q) : P = Q := by
  have key : ∀ {R : PowerSeries (Module.End K (Ass K X))},
      (∀ d, IsHomogeneousBy d (PowerSeries.coeff d R)) → ∀ (d m : ℕ) (f : Ass K X),
      f ∈ homPart K X m → component (gradedPart K X) (m + d) (opSum R f) =
        component (gradedPart K X) (m + d) (PowerSeries.coeff d R f) := by
    intro R hR d m f hf
    rw [opSum_apply, component_sum, Finset.sum_eq_single d]
    · intro i _ hi
      exact mem_homPart_iff.mp (hR i m f hf) _ (by omega)
    · intro hd
      exact absurd (Finset.mem_range.mpr (by omega)) hd
  refine PowerSeries.ext fun d => linearMap_ext_of_lift_gen
    (fun n f hf => degreeGE_antitone (Nat.le_add_right n d) (hP d n f hf))
    (fun n f hf => degreeGE_antitone (Nat.le_add_right n d) (hQ d n f hf)) fun a => ?_
  have hb : (PowerSeries.coeff d P).comp (FreeAlgebra.lift K (gen : X → Ass K X)).toLinearMap =
      (PowerSeries.coeff d Q).comp (FreeAlgebra.lift K (gen : X → Ass K X)).toLinearMap := by
    refine (FreeAlgebra.basisFreeMonoid K X).ext fun w => ?_
    have hw : FreeAlgebra.lift K (gen : X → Ass K X) (FreeAlgebra.basisFreeMonoid K X w) ∈
        homPart K X w.toList.length := by
      rw [lift_basisFreeMonoid]
      exact prod_gen_mem_homPart _
    change PowerSeries.coeff d P (FreeAlgebra.lift K gen _) =
      PowerSeries.coeff d Q (FreeAlgebra.lift K gen _)
    refine ext_component fun e => ?_
    by_cases he : e = w.toList.length + d
    · subst he
      rw [← key hP' d _ _ hw, ← key hQ' d _ _ hw, h]
    · rw [mem_homPart_iff.mp (hP' d _ _ hw) e he, mem_homPart_iff.mp (hQ' d _ _ hw) e he]
  exact LinearMap.congr_fun hb a

/-! ### Linear forms in place of the variables -/

open Associator (eval freeComul)
open TensorProduct

/-- The coproduct of a linear form in the letters. -/
theorem freeComul_of_mem_gradedPart_one {p : FreeAlgebra K Y} (hp : p ∈ gradedPart K Y 1) :
    freeComul K Y p = p ⊗ₜ[K] 1 + 1 ⊗ₜ[K] p := by
  rw [gradedPart, pow_one] at hp
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨y, rfl⟩ := hp; exact freeComul_ι y
  | zero => simp
  | add p q _ _ ihp ihq => rw [map_add, ihp, ihq, add_tmul, tmul_add]; abel
  | smul c p _ ihp => rw [map_smul, ihp, smul_add, smul_tmul', tmul_smul]

/-- A group-like series stays group-like when linear forms are put for its variables. -/
theorem isGroupLike_subst {ℓ : X → FreeAlgebra K Y} (hℓ : ∀ x, ℓ x ∈ gradedPart K Y 1)
    {Ψ : Ass K X} (h : Associator.IsGroupLike Ψ) :
    Associator.IsGroupLike
      (Ass.subst (fun x => FreeAlgebra.lift K (gen : Y → Ass K Y) (ℓ x)) Ψ : Ass K Y) := by
  have key : (freeComul K Y).comp (FreeAlgebra.lift K ℓ) =
      (Algebra.TensorProduct.map (FreeAlgebra.lift K ℓ) (FreeAlgebra.lift K ℓ)).comp
        (freeComul K X) := by
    apply FreeAlgebra.hom_ext
    funext x
    simp [freeComul_of_mem_gradedPart_one (hℓ x), freeComul_ι]
  refine ⟨?_, fun d => ?_⟩
  · rw [component_subst_lift_gen hℓ, h.component_zero, map_one]
  · rw [component_subst_lift_gen hℓ]
    have e := AlgHom.congr_fun key (component (gradedPart K X) d Ψ)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h.comul_component d, map_sum] at e
    rw [e]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Algebra.TensorProduct.map_tmul, component_subst_lift_gen hℓ, component_subst_lift_gen hℓ]

/-- The product of two group-like series is group-like. -/
theorem isGroupLike_mul {G H : Ass K Y} (hG : Associator.IsGroupLike G)
    (hH : Associator.IsGroupLike H) : Associator.IsGroupLike (G * H) := by
  rw [Ass.isGroupLike_iff_comul_eq_mul] at hG hH ⊢
  refine ⟨?_, Ass.comul_mul_of_comul_eq hG.2 hH.2⟩
  rw [GradedCompletion.component_zero_mul, hG.1, hH.1, one_mul]

/-- An algebra map sends the series `Ψ(ℓ 0, ℓ 1)` in the letters to the value of `Ψ` at the
images of `ℓ 0` and `ℓ 1`. -/
theorem map_subst {S : Type*} [Ring S] [Algebra K S] (f : FreeAlgebra K Y →ₐ[K] S)
    {ℓ : Fin 2 → FreeAlgebra K Y} (hℓ : ∀ x, ℓ x ∈ gradedPart K Y 1) (Ψ : Ass K (Fin 2)) :
    PowerSeries.map f.toRingHom
      ((Ass.subst (fun x => FreeAlgebra.lift K (gen : Y → Ass K Y) (ℓ x)) Ψ : Ass K Y) :
        PowerSeries (FreeAlgebra K Y)) = eval Ψ (f (ℓ 0)) (f (ℓ 1)) := by
  have h : f.comp (FreeAlgebra.lift K ℓ) = FreeAlgebra.lift K ![f (ℓ 0), f (ℓ 1)] := by
    apply FreeAlgebra.hom_ext
    funext x
    fin_cases x <;> simp
  ext d
  rw [PowerSeries.coeff_map, coeff_eval, ← h, AlgHom.comp_apply, ← component_subst_lift_gen hℓ]
  rfl

/-! ### The two sides of the pentagon relation -/

/-- The series `Ψ(a, b)` for two linear forms `a`, `b` in the letters. -/
noncomputable def formSubst (Ψ : Ass K (Fin 2)) (a b : FreeAlgebra K Y) : Ass K Y :=
  Ass.subst (fun x => FreeAlgebra.lift K (gen : Y → Ass K Y) ((![a, b] : Fin 2 → _) x)) Ψ

/-- The series `Ψ(a, b)` is group-like when `Ψ` is. -/
theorem isGroupLike_formSubst {Ψ : Ass K (Fin 2)} (h : Associator.IsGroupLike Ψ)
    {a b : FreeAlgebra K Y} (ha : a ∈ gradedPart K Y 1) (hb : b ∈ gradedPart K Y 1) :
    Associator.IsGroupLike (formSubst Ψ a b) :=
  isGroupLike_subst (fun x => by fin_cases x <;> assumption) h

/-- An algebra map sends `Ψ(a, b)` to the value of `Ψ` at the images of `a` and `b`. -/
theorem map_formSubst {S : Type*} [Ring S] [Algebra K S] (f : FreeAlgebra K Y →ₐ[K] S)
    (Ψ : Ass K (Fin 2)) {a b : FreeAlgebra K Y} (ha : a ∈ gradedPart K Y 1)
    (hb : b ∈ gradedPart K Y 1) :
    PowerSeries.map f.toRingHom (formSubst Ψ a b : PowerSeries (FreeAlgebra K Y)) =
      eval Ψ (f a) (f b) :=
  map_subst f (fun x => by fin_cases x <;> assumption) Ψ

/-- The letter of the chord joining two strands. -/
noncomputable def letter (K : Type*) [Field K] (i j : Fin 4) (h : i ≠ j) :
    FreeAlgebra K (Chord 4) :=
  FreeAlgebra.ι K (Chord.mk i j h)

/-- The letters are linear forms. -/
theorem letter_mem (i j : Fin 4) (h : i ≠ j) : letter K i j h ∈ gradedPart K (Chord 4) 1 :=
  ι_mem_gradedPart_one _

/-- The sums of two letters are linear forms. -/
theorem letter_add_letter_mem (i j k l : Fin 4) (h : i ≠ j) (h' : k ≠ l) :
    letter K i j h + letter K k l h' ∈ gradedPart K (Chord 4) 1 :=
  Submodule.add_mem _ (letter_mem i j h) (letter_mem k l h')

/-- The side `Ψ(t₁₂, t₂₃ + t₂₄) Ψ(t₁₃ + t₂₃, t₃₄)` of the pentagon relation, as a series in the
chords. -/
noncomputable def pentagonLeft (Ψ : Ass K (Fin 2)) : Ass K (Chord 4) :=
  formSubst Ψ (letter K 0 1 (by decide)) (letter K 1 2 (by decide) + letter K 1 3 (by decide)) *
    formSubst Ψ (letter K 0 2 (by decide) + letter K 1 2 (by decide)) (letter K 2 3 (by decide))

/-- The side `Ψ(t₂₃, t₃₄) Ψ(t₁₂ + t₁₃, t₂₄ + t₃₄) Ψ(t₁₂, t₂₃)` of the pentagon relation, as a series
in the chords. -/
noncomputable def pentagonRight (Ψ : Ass K (Fin 2)) : Ass K (Chord 4) :=
  formSubst Ψ (letter K 1 2 (by decide)) (letter K 2 3 (by decide)) *
    formSubst Ψ (letter K 0 1 (by decide) + letter K 0 2 (by decide))
      (letter K 1 3 (by decide) + letter K 2 3 (by decide)) *
    formSubst Ψ (letter K 0 1 (by decide)) (letter K 1 2 (by decide))

/-- The left side of the pentagon relation is group-like. -/
theorem isGroupLike_pentagonLeft {Ψ : Ass K (Fin 2)} (h : Associator.IsGroupLike Ψ) :
    Associator.IsGroupLike (pentagonLeft Ψ) :=
  isGroupLike_mul
    (isGroupLike_formSubst h (letter_mem _ _ _) (letter_add_letter_mem _ _ _ _ _ _))
    (isGroupLike_formSubst h (letter_add_letter_mem _ _ _ _ _ _) (letter_mem _ _ _))

/-- The right side of the pentagon relation is group-like. -/
theorem isGroupLike_pentagonRight {Ψ : Ass K (Fin 2)} (h : Associator.IsGroupLike Ψ) :
    Associator.IsGroupLike (pentagonRight Ψ) :=
  isGroupLike_mul
    (isGroupLike_mul (isGroupLike_formSubst h (letter_mem _ _ _) (letter_mem _ _ _))
      (isGroupLike_formSubst h (letter_add_letter_mem _ _ _ _ _ _)
        (letter_add_letter_mem _ _ _ _ _ _)))
    (isGroupLike_formSubst h (letter_mem _ _ _) (letter_mem _ _ _))

/-- The values of the left side of the pentagon relation. -/
theorem map_pentagonLeft {S : Type*} [Ring S] [Algebra K S] (f : FreeAlgebra K (Chord 4) →ₐ[K] S)
    (Ψ : Ass K (Fin 2)) :
    PowerSeries.map f.toRingHom (pentagonLeft Ψ : PowerSeries (FreeAlgebra K (Chord 4))) =
      eval Ψ (f (letter K 0 1 (by decide)))
          (f (letter K 1 2 (by decide)) + f (letter K 1 3 (by decide))) *
        eval Ψ (f (letter K 0 2 (by decide)) + f (letter K 1 2 (by decide)))
          (f (letter K 2 3 (by decide))) := by
  rw [← map_add, ← map_add,
    ← map_formSubst f Ψ (letter_mem _ _ _) (letter_add_letter_mem _ _ _ _ _ _),
    ← map_formSubst f Ψ (letter_add_letter_mem _ _ _ _ _ _) (letter_mem _ _ _),
    ← map_mul]
  rfl

/-- The values of the right side of the pentagon relation. -/
theorem map_pentagonRight {S : Type*} [Ring S] [Algebra K S] (f : FreeAlgebra K (Chord 4) →ₐ[K] S)
    (Ψ : Ass K (Fin 2)) :
    PowerSeries.map f.toRingHom (pentagonRight Ψ : PowerSeries (FreeAlgebra K (Chord 4))) =
      eval Ψ (f (letter K 1 2 (by decide))) (f (letter K 2 3 (by decide))) *
        eval Ψ (f (letter K 0 1 (by decide)) + f (letter K 0 2 (by decide)))
          (f (letter K 1 3 (by decide)) + f (letter K 2 3 (by decide))) *
        eval Ψ (f (letter K 0 1 (by decide))) (f (letter K 1 2 (by decide))) := by
  rw [← map_add, ← map_add, ← map_formSubst f Ψ (letter_mem _ _ _) (letter_mem _ _ _),
    ← map_formSubst f Ψ (letter_mem _ _ _) (letter_mem _ _ _),
    ← map_formSubst f Ψ (letter_add_letter_mem _ _ _ _ _ _)
      (letter_add_letter_mem _ _ _ _ _ _), ← map_mul, ← map_mul]
  rfl

/-- The operators of the chords are homogeneous of degree one. -/
theorem isHomogeneousBy_chordOp (c : K) {m n : ℕ} (e : Fin m → Fin n) (s : Chord m) :
    IsHomogeneousBy 1 (chordOp c e s) := by
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk s
  rw [chordOp_mk]
  intro r f hf
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ c (isHomogeneousBy_tupleDer (fun k => ?_) r f hf)
  unfold infBraid
  split_ifs
  · exact gen_mem_homPart _
  · exact gen_mem_homPart _
  · exact Submodule.zero_mem _

/-- The operators of the chords raise degrees. -/
theorem raisesDegree_chordOp (c : K) {m n : ℕ} (e : Fin m → Fin n) (s : Chord m) :
    RaisesDegree (chordOp c e s) := by
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk s
  rw [chordOp_mk, ← tupleDer_smul]
  exact raisesDegree_tupleDer _

/-- The pentagon equation for the series `Ψ(B, A)`, degree by degree: the terms of degree `d` of
the two sides of the pentagon relation of `Ψ` act in the same way on the series in four
variables, the strands being taken in the reverse order. -/
theorem chordRep_component_eq {Ψ : Ass K (Fin 2)}
    (h : KV.IsDrinfeldAssociator.pentagonDefect (Ass.subst ![gen 1, gen 0] Ψ) = 0) (d : ℕ) :
    chordRep (1 : K) Fin.rev Fin.rev_injective
        (HorizontalAlgebra.mk K 4 (component (gradedPart K (Chord 4)) d (pentagonLeft Ψ))) =
      chordRep (1 : K) Fin.rev Fin.rev_injective
        (HorizontalAlgebra.mk K 4 (component (gradedPart K (Chord 4)) d (pentagonRight Ψ))) := by
  set f : FreeAlgebra K (Chord 4) →ₐ[K] Module.End K (Ass K (Fin 4)) :=
    FreeAlgebra.lift K (chordOp (1 : K) Fin.rev) with hf
  have hρ : (chordRep (1 : K) Fin.rev Fin.rev_injective).comp (HorizontalAlgebra.mk K 4) = f := by
    apply FreeAlgebra.hom_ext
    funext s
    obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk s
    exact (chordRep_chord (1 : K) Fin.rev Fin.rev_injective i j hij).trans
      (FreeAlgebra.lift_ι_apply (chordOp (1 : K) Fin.rev) (Chord.mk i j hij)).symm
  have hg : ∀ G : Ass K (Chord 4), IsGradedSeries
      (PowerSeries.map f.toRingHom (G : PowerSeries (FreeAlgebra K (Chord 4)))) := by
    intro G e m x hx
    rw [PowerSeries.coeff_map]
    exact lift_apply_mem_degreeGE (raisesDegree_chordOp (1 : K) Fin.rev) (component_mem e G) hx
  have hh : ∀ (G : Ass K (Chord 4)) (e : ℕ), IsHomogeneousBy e (PowerSeries.coeff e
      (PowerSeries.map f.toRingHom (G : PowerSeries (FreeAlgebra K (Chord 4))))) := by
    intro G e
    rw [PowerSeries.coeff_map]
    exact isHomogeneousBy_lift (isHomogeneousBy_chordOp (1 : K) Fin.rev) (component_mem e G)
  have key : PowerSeries.map f.toRingHom
      (pentagonLeft Ψ : PowerSeries (FreeAlgebra K (Chord 4))) = PowerSeries.map f.toRingHom
      (pentagonRight Ψ : PowerSeries (FreeAlgebra K (Chord 4))) := by
    refine eq_of_opSum_eq (hg _) (hg _) (hh _) (hh _) ?_
    have hc : ∀ (i j : Fin 4) (hij : i ≠ j), f (letter K i j hij) =
        (1 : K) • tupleDer (infBraid K 4 (Fin.rev i) (Fin.rev j)) := fun i j hij =>
      FreeAlgebra.lift_ι_apply (chordOp (1 : K) Fin.rev) (Chord.mk i j hij)
    have hr : ∀ u : Fin 4 → Ass K (Fin 4), RaisesDegree ((1 : K) • tupleDer u) := fun u => by
      rw [← tupleDer_smul]
      exact raisesDegree_tupleDer _
    have he : ∀ u v : Fin 4 → Ass K (Fin 4),
        IsGradedSeries (eval Ψ ((1 : K) • tupleDer u) ((1 : K) • tupleDer v)) := fun u v =>
      isGradedSeries_eval (hr u) (hr v) Ψ
    have r0 : Fin.rev (0 : Fin 4) = 3 := rfl
    have r1 : Fin.rev (1 : Fin 4) = 2 := rfl
    have r2 : Fin.rev (2 : Fin 4) = 1 := rfl
    have r3 : Fin.rev (3 : Fin 4) = 0 := rfl
    have e1 : (Ass.subst ![gen 1, gen 0] Ψ : Ass K (Fin 2)) =
        Ass.subst ![(1 : K) • gen 1, (1 : K) • gen 0] Ψ := by rw [one_smul, one_smul]
    rw [e1] at h
    unfold KV.IsDrinfeldAssociator.pentagonDefect assocAut at h
    rw [opEval_subst_swap_smul, opEval_subst_swap_smul, opEval_subst_swap_smul,
      opEval_subst_swap_smul, opEval_subst_swap_smul] at h
    have hL := map_pentagonLeft (S := Module.End K (Ass K (Fin 4))) f Ψ
    have hR := map_pentagonRight (S := Module.End K (Ass K (Fin 4))) f Ψ
    simp only [hc, r0, r1, r2, r3, infBraid_comm 4 3 2, infBraid_comm 4 2 1, infBraid_comm 4 2 0,
      infBraid_comm 4 3 1, infBraid_comm 4 1 0, ← smul_add, ← tupleDer_add] at hL hR
    rw [add_comm (infBraid K 4 1 2) (infBraid K 4 0 2),
      add_comm (infBraid K 4 1 3) (infBraid K 4 1 2)] at hL
    rw [add_comm (infBraid K 4 2 3) (infBraid K 4 1 3),
      add_comm (infBraid K 4 0 2) (infBraid K 4 0 1)] at hR
    refine (congrArg opSum hL).trans (Eq.trans ?_ (congrArg opSum hR).symm)
    rw [opSum_mul (he _ _) (he _ _), opSum_mul ((he _ _).mul (he _ _)) (he _ _),
      opSum_mul (he _ _) (he _ _)]
    simp only [fun Φ u v => opSum_eval Φ (hr u) (hr v)]
    exact sub_eq_zero.mp h
  have hd := congrArg (PowerSeries.coeff d) key
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hρ]
  exact hd

end RefinedNotions.DrinfeldSeries
