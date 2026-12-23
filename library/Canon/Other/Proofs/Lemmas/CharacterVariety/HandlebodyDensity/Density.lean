import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.UniversalTuple
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Vanishing
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.PresentedGroup

/-!
# Twisted handlebody representations are dense

An element of the representation algebra of a closed surface group that vanishes at every
representation factoring through the handlebody composed with a product of twists is zero, when
the algebra is a domain. Its value at the universal representation over an algebraic closure of
the fraction field vanishes: that representation is generic, hence a twisted handlebody one for
twists by elements of the centralisers.
-/

open Matrix Canon.SurfaceWord
open scoped MatrixGroups

namespace Canon.CharacterVariety.HandlebodyDensity

variable {g : ℕ}

/-- The representation algebra of the group of the closed surface of genus `g`. -/
abbrev SurfaceRing (g : ℕ) : Type := representationRing (PresentedGroup {orientableWord g})

/-- The product of the first terms of a sequence with at most two nontrivial terms. -/
private lemma prefixProd_two {G : Type*} [Group G] (a b : G) {i k : ℕ} (hik : i < k) (n : ℕ) :
    prefixProd (fun l => if l = i then a else if l = k then b else 1) n =
      (if i < n then a else 1) * if k < n then b else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefixProd_succ, ih]
    rcases lt_trichotomy n k with h | rfl | h
    · rcases eq_or_ne n i with rfl | hn
      · simp [show ¬ k < n by omega, show ¬ k < n + 1 by omega]
      · simp [hn, h.ne, show ¬ k < n by omega, show ¬ k < n + 1 by omega,
          show (i < n + 1) = (i < n) by simp; omega]
    · simp [hik.ne', hik, show i < n + 1 by omega]
    · simp [show n ≠ i by omega, h.ne', show i < n by omega, show i < n + 1 by omega, h,
        show k < n + 1 by omega]

/-- A root of unity in a field over `ℂ` comes from `ℂ`. -/
private lemma exists_algebraMap_eq_of_pow_eq_one {K : Type*} [Field K] [Algebra ℂ K] {t : K}
    {n : ℕ} (hn : 0 < n) (ht : t ^ n = 1) : ∃ c : ℂ, algebraMap ℂ K c = t := by
  have hint : IsIntegral ℂ t := IsIntegral.of_pow hn (ht ▸ isIntegral_one)
  exact minpoly.mem_range_of_degree_eq_one ℂ t
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hint))

/-- A sequence of twists keeps the relation. -/
lemma relation_seq {G : Type*} [Group G] : ∀ {L : List Twist}, (∀ τ ∈ L, τ.Valid g) →
    ∀ {P : Tuple G}, P.Relation g → (Twist.seq g L P).Relation g
  | [], _, _, h => h
  | τ :: _, hL, _, h => Twist.relation_act (hL τ List.mem_cons_self) (Commute.refl _)
      (relation_seq (fun t ht => hL t (List.mem_cons_of_mem _ ht)) h)

/-- The universal representation is generic over any field containing its algebra. -/
private lemma isGeneric_universalTuple (hg : 0 < g) {K : Type*} [Field K] [Algebra ℂ K]
    (φ : SurfaceRing g →ₐ[ℂ] K) (hφ : Function.Injective φ) :
    IsGeneric g ((universalTuple g).map ((Matrix.SpecialLinearGroup.map
      (φ : SurfaceRing g →+* K)).comp (universalRepresentation _))) := by
  set U : Tuple SL(2, SurfaceRing g) :=
    (universalTuple g).map (universalRepresentation _)
  set T := (universalTuple g).map ((Matrix.SpecialLinearGroup.map
      (φ : SurfaceRing g →+* K)).comp (universalRepresentation _))
  let M := Matrix.SpecialLinearGroup.map (n := Fin 2) (φ : SurfaceRing g →+* K)
  have hT : T = U.map M := rfl
  let ev : (ℕ → SL(2, ℂ)) → (SurfaceRing g →ₐ[ℂ] ℂ) := fun Y =>
    evalRepresentation (representationOfTuple (Tuple.handlebody Y) (Tuple.relation_handlebody g Y))
  let e : (ℕ → SL(2, ℂ)) → (SL(2, SurfaceRing g) →* SL(2, ℂ)) := fun Y =>
    Matrix.SpecialLinearGroup.map (ev Y : SurfaceRing g →+* ℂ)
  have hU : ∀ Y, U.map (e Y) = (universalTuple g).map
      (representationOfTuple (Tuple.handlebody Y) (Tuple.relation_handlebody g Y)) := fun Y => by
    simp only [U, e, ev, Tuple.map, Function.comp_def, map_evalRepresentation]
  have hx : ∀ Y, ∀ i < g, e Y (U.x i) = Y i := fun Y i hi =>
    (congrFun (congrArg Tuple.x (hU Y)) i).trans ((universalTuple_map _ _).1 i hi)
  have hy : ∀ Y, ∀ i < g, e Y (U.y i) = Y i := fun Y i hi => by
    have hs : e Y (U.s i) = 1 :=
      (congrFun (congrArg Tuple.s (hU Y)) i).trans ((universalTuple_map _ _).2 i hi)
    simp [Tuple.y, hx Y i hi, hs]
  have hpx : ∀ Y, ∀ j ≤ g, e Y (prefixProd U.x j) = prefixProd Y j := fun Y j hj => by
    rw [map_prefixProd]
    exact prefixProd_congr fun i hi => hx Y i (by omega)
  have hsy : ∀ Y, ∀ j ≤ g, e Y (suffixProd g U.y j) = suffixProd g Y j := fun Y j hj => by
    rw [map_suffixProd, suffixProd, suffixProd,
      prefixProd_congr (x := e Y ∘ U.y) fun i (hi : i < j) => hy Y i (by omega),
      prefixProd_congr (x := e Y ∘ U.y) fun i (hi : i < g) => hy Y i hi]
  have hxT : T.x = M ∘ U.x := rfl
  have hyT : T.y = M ∘ U.y := by rw [hT, Tuple.y_map]
  let Ua : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let Va : SL(2, ℂ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hUV : sTr (Ua * Va) = 3 := by
    rw [sTr_eq, mul_entry, mul_entry]; simp [Ua, Va]; norm_num
  have hk : fricke (sTr Ua) (sTr Va) (sTr (Ua * Va)) ≠ 2 := by
    rw [hUV, sTr_eq, sTr_eq]; simp [Ua, Va, fricke]; norm_num
  -- a nonconstant trace is free of torsion
  have tors : ∀ A : SL(2, SurfaceRing g), (∃ Y, sTr (e Y A) = 3) →
      sTr (e (fun _ => 1) A) = 2 → IsTorsionFreeTrace (sTr (M A)) := by
    rintro A ⟨Y, hY⟩ h1 t ht n hn htn
    obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_pow_eq_one hn htn
    rw [← map_inv₀, ← map_add, sTr_map] at ht
    have hc : algebraMap ℂ (SurfaceRing g) (c + c⁻¹) = sTr A :=
      hφ ((φ.commutes _).trans ht)
    rw [sTr_map, ← hc] at hY h1
    simp only [RingHom.coe_coe, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hY h1
    norm_num [h1] at hY
  have pants : ∀ A B C : SL(2, SurfaceRing g), (∃ Y, e Y A = Ua ∧ e Y B = Va ∧
      e Y C = Ua * Va) → fricke (sTr (M A)) (sTr (M B)) (sTr (M C)) ≠ 2 := by
    rintro A B C ⟨Y, hA, hB, hC⟩ heq
    rw [sTr_map, sTr_map, sTr_map, ← map_fricke] at heq
    have h2 : fricke (sTr A) (sTr B) (sTr C) = 2 := hφ (heq.trans (map_ofNat _ 2).symm)
    have := congrArg (ev Y : SurfaceRing g →+* ℂ) h2
    rw [map_fricke, ← sTr_map, ← sTr_map, ← sTr_map, map_ofNat] at this
    exact hk (by rw [← hC, ← hA, ← hB]; exact this)
  have sTr_one : sTr (1 : SL(2, ℂ)) = 2 := by simp [sTr_eq]; norm_num
  have pre_one : ∀ n, prefixProd (fun _ : ℕ => (1 : SL(2, ℂ))) n = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [prefixProd_succ, ih, one_mul]
  constructor
  · intro i hi
    rw [hxT]
    exact tors _ ⟨fun _ => Ua * Va, by rw [hx _ i hi, hUV]⟩ (by rw [hx _ i hi, sTr_one])
  · intro j h0 hj
    rw [hxT, ← map_prefixProd]
    refine tors _ ⟨fun l => if l = 0 then Ua * Va else 1, ?_⟩
      (by rw [hpx _ j hj, pre_one, sTr_one])
    have := prefixProd_two (Ua * Va) (1 : SL(2, ℂ)) (i := 0) (k := g + 1) (by omega) j
    simp only [ite_self, mul_one] at this
    rw [hpx _ j hj, this, if_pos h0, hUV]
  · intro j hj
    rw [hyT, ← map_suffixProd]
    refine tors _ ⟨fun l => if l = g - 1 then Ua * Va else 1, ?_⟩
      (by rw [hsy _ j hj.le, suffixProd, pre_one, pre_one]; simp [sTr_one])
    have := prefixProd_two (Ua * Va) (1 : SL(2, ℂ)) (i := g - 1) (k := g) (by omega)
    simp only [ite_self, mul_one] at this
    rw [hsy _ j hj.le, suffixProd, this, this, if_neg (by omega), if_pos (by omega), inv_one,
      one_mul, hUV]
  · intro j h0 hj
    rw [hxT, ← map_prefixProd, ← map_prefixProd]
    refine pants _ _ _ ⟨fun l => if l = 0 then Ua else if l = j then Va else 1, ?_⟩
    have := prefixProd_two Ua Va (i := 0) (k := j) h0
    refine ⟨?_, ?_, ?_⟩
    · rw [hpx _ j hj.le, this]; simp [h0]
    · rw [hx _ j hj]; simp [h0.ne']
    · rw [hpx _ (j + 1) hj, this]; simp
  · intro j hj
    rw [hyT, ← map_suffixProd, ← map_suffixProd]
    refine pants _ _ _ ⟨fun l => if l = j then Ua else if l = g - 1 then Va else 1, ?_⟩
    have := prefixProd_two Ua Va (i := j) (k := g - 1) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hy _ j (by omega)]; simp
    · rw [hsy _ (j + 1) hj.le, suffixProd, this, this]
      simp [show j < g by omega, show g - 1 < g by omega, show ¬ g - 1 < j + 1 by omega]
    · rw [hsy _ j (by omega), suffixProd, this, this]
      simp [show j < g by omega, show g - 1 < g by omega, show ¬ g - 1 < j by omega]
  · intro j h0 hj
    rw [hxT, hyT, ← map_suffixProd, ← map_prefixProd, ← map_prefixProd]
    refine pants _ _ _ ⟨fun l => if l = 0 then Ua else if l = g - 1 then Va else 1, ?_⟩
    have := prefixProd_two Ua Va (i := 0) (k := g - 1) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hpx _ j hj.le, this]; simp [h0, show ¬ g - 1 < j by omega]
    · rw [hsy _ j hj.le, suffixProd, this, this]
      simp [h0, hg, show ¬ g - 1 < j by omega, show g - 1 < g by omega]
    · rw [hpx _ g le_rfl, this]; simp [hg, show g - 1 < g by omega]

/-- The free functions of standard generators: a function vanishing at all twisted handlebody
representations comes from one vanishing on all twists of handlebody tuples. -/
lemma exists_value_eq_evalRepresentation (f : SurfaceRing g)
    (h : ∀ (X : ℕ → SL(2, ℂ)) (L : List Twist), (∀ τ ∈ L, τ.Valid g) →
      ∀ ρ : PresentedGroup {orientableWord g} →* SL(2, ℂ),
      (∀ x, ρ (PresentedGroup.of x) = (Twist.seq g L (Tuple.handlebody X)).standard g x) →
        evalRepresentation ρ f = 0) :
    ∃ p : representationRing (FreeGroup (Fin g × Fin 2)),
      (∀ X : ℕ → SL(2, ℂ), VanishesOnTwists p (Tuple.handlebody X)) ∧
      ∀ {R : Type} [CommRing R] [Algebra ℂ R]
        (ρ : PresentedGroup {orientableWord g} →* SL(2, R)),
        evalRepresentation ρ f = value p (ofStandard g fun x => ρ (PresentedGroup.of x)) := by
  let π : representationRing (FreeGroup (Fin g × Fin 2)) →ₐ[ℂ] SurfaceRing g :=
    evalRepresentation ((universalRepresentation _).comp (PresentedGroup.mk _))
  have hπ : Function.Surjective π := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    suffices Ideal.Quotient.mk _ a ∈ π.range from this
    induction a using MvPolynomial.induction_on with
    | C c => exact π.range.algebraMap_mem c
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a x ha =>
      obtain ⟨γ, i, j⟩ := x
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
      rw [map_mul]
      exact mul_mem ha ⟨universalMatrix _ w i j, evalRepresentation_universalMatrix _ w i j⟩
  obtain ⟨p, rfl⟩ := hπ f
  have comp : ∀ {R : Type} [CommRing R] [Algebra ℂ R]
      (ρ : PresentedGroup {orientableWord g} →* SL(2, R)),
      evalRepresentation ρ (π p) = evalRepresentation (ρ.comp (PresentedGroup.mk _)) p := by
    intro R _ _ ρ
    refine DFunLike.congr_fun (?_ : (evalRepresentation ρ).comp π = _) p
    refine map_universalRepresentation_injective fun w => ?_
    rw [map_comp_apply, map_evalRepresentation, map_evalRepresentation, MonoidHom.comp_apply,
      map_evalRepresentation]
    rfl
  have base : ∀ X : ℕ → SL(2, ℂ), VanishesOnTwists p (Tuple.handlebody X) :=
      fun X L hL => by
    set P := Twist.seq g L (Tuple.handlebody X)
    have := h X L hL (representationOfTuple P (relation_seq hL (Tuple.relation_handlebody g X)))
      fun x => PresentedGroup.toGroup.of _
    rw [comp] at this
    rw [value]
    convert this using 2
    exact congrArg evalRepresentation (FreeGroup.ext_hom _ _ fun x => by
      rw [FreeGroup.lift_apply_of]
      refine Eq.symm ?_
      show representationOfTuple P (relation_seq hL (Tuple.relation_handlebody g X))
        (PresentedGroup.of x) = _
      unfold representationOfTuple
      exact PresentedGroup.toGroup.of _)
  refine ⟨p, base, fun {R} _ _ ρ => ?_⟩
  rw [comp, value, standard_ofStandard]
  exact congrArg (fun r => evalRepresentation r p) (FreeGroup.ext_hom _ _ fun x => by simp; rfl)

variable [IsDomain (representationRing
  (PresentedGroup {orientableWord g}))]

/-- A function on the representations of a closed surface group vanishing at all twisted
handlebody representations is zero. -/
theorem eq_zero_of_forall_twisted_handlebody_of_isDomain (hg : 0 < g) (f : SurfaceRing g)
    (h : ∀ (X : ℕ → SL(2, ℂ)) (L : List Twist), (∀ τ ∈ L, τ.Valid g) →
      ∀ ρ : PresentedGroup {orientableWord g} →* SL(2, ℂ),
      (∀ x, ρ (PresentedGroup.of x) = (Twist.seq g L (Tuple.handlebody X)).standard g x) →
        evalRepresentation ρ f = 0) :
    f = 0 := by
  obtain ⟨p, base, comp⟩ := exists_value_eq_evalRepresentation f h
  let K := AlgebraicClosure (FractionRing (SurfaceRing g))
  let φ : SurfaceRing g →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ _ K
  have hφ : Function.Injective φ := by
    show Function.Injective (algebraMap (SurfaceRing g) K)
    rw [IsScalarTower.algebraMap_eq _ (FractionRing (SurfaceRing g)) K]
    exact (algebraMap (FractionRing (SurfaceRing g)) K).injective.comp
      (IsFractionRing.injective _ _)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  set ρK := (Matrix.SpecialLinearGroup.map (φ : SurfaceRing g →+* K)).comp
    (universalRepresentation _)
  have hV : VanishesOnTwists p ((universalTuple g).map ρK) :=
    of_handlebody_of_act hg (VanishesOnTwists p) (fun _ _ hx hs hT => hT.congr hx hs)
      (fun X => vanishesOnTwists_handlebody base X) (fun τ hτ m T hm ht hT => hT.act hτ hm ht)
      (isGeneric_universalTuple hg φ hφ) (relation_universalTuple.map ρK)
  have h0 : value p ((universalTuple g).map ρK) = 0 := hV [] (by simp)
  rw [universalTuple, ofStandard_map] at h0
  refine hφ ?_
  rw [map_zero, ← h0]
  have e1 : (evalRepresentation ρK : SurfaceRing g →ₐ[ℂ] K) = φ :=
    map_universalRepresentation_injective fun w => map_evalRepresentation ρK w
  rw [← e1, comp]
  rfl

omit [IsDomain (representationRing (PresentedGroup {orientableWord g}))] in
/-- A function on the representations of the group of a closed surface of genus at least two that
vanishes at all twisted handlebody representations is zero. -/
theorem eq_zero_of_forall_twisted_handlebody (hg : 2 ≤ g) (f : SurfaceRing g)
    (h : ∀ (X : ℕ → SL(2, ℂ)) (L : List Twist), (∀ τ ∈ L, τ.Valid g) →
      ∀ ρ : PresentedGroup {orientableWord g} →* SL(2, ℂ),
      (∀ x, ρ (PresentedGroup.of x) = (Twist.seq g L (Tuple.handlebody X)).standard g x) →
        evalRepresentation ρ f = 0) :
    f = 0 :=
  have := Relator.isDomain_representationRing_orientableWord hg
  eq_zero_of_forall_twisted_handlebody_of_isDomain (by omega) f h

end Canon.CharacterVariety.HandlebodyDensity
