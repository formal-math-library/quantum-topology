/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FormsContraction
import Canon.Lemmas.OblomkovRozansky.RootOperators

/-!
# Forms with values in a module with operators of the roots

A family of operators indexed by the roots gives a differential of forms with values in their
space by the Chevalley–Eilenberg formula. It squares to zero exactly when the operators satisfy
the commutation relations of the roots.

## Main definitions

* `MatrixFactorization.RootRelations`: the commutation relations of the roots.
* `MatrixFactorization.rootDifferential`: the differential of forms.

## Main results

* `MatrixFactorization.rootDifferential_mul_self`: it squares to zero.
* `MatrixFactorization.rootRelations_of_apply_single`: conversely.
-/

noncomputable section

open OblomkovRozansky

namespace MatrixFactorization

variable {n ℓ : ℕ} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- The operator of the composite of two roots, zero if they do not compose. -/
def compOperator (L : Root n ℓ → Module.End ℂ W) (a b : Root n ℓ) : Module.End ℂ W :=
  if h : a.Composes b then L (a.comp b h) else 0

/-- The commutation relations of the operators of the roots. -/
def RootRelations (L : Root n ℓ → Module.End ℂ W) : Prop :=
  ∀ a b, L a * L b - L b * L a = compOperator L a b - compOperator L b a

/-- Operators with the relations of the roots that are locally nilpotent one by one annihilate
every vector by all long enough words. -/
theorem RootRelations.exists_mem_annihilatedFiltration {L : Root n ℓ → Module.End ℂ W}
    (h : RootRelations L) (hnil : ∀ a v, ∃ m : ℕ, (L a ^ m) v = 0) (v : W) :
    ∃ j, v ∈ annihilatedFiltration L Set.univ j := by
  refine OblomkovRozansky.exists_mem_annihilatedFiltration
    (ht := fun a : Root n ℓ => (a.col : ℕ) - a.row) (fun a b => ?_) hnil v
  have hlt : ∀ {p q : Root n ℓ} (h : p.Composes q),
      (p.col : ℕ) - p.row < ((p.comp q h).col : ℕ) - (p.comp q h).row ∧
        (q.col : ℕ) - q.row < ((p.comp q h).col : ℕ) - (p.comp q h).row := fun {p q} h => by
    have h1 := Fin.lt_def.1 p.row_lt_col
    have h2 := Fin.lt_def.1 q.row_lt_col
    have h3 : (p.col : ℕ) = q.row := congrArg Fin.val h.2
    show _ < (q.col : ℕ) - p.row ∧ _ < (q.col : ℕ) - p.row
    omega
  rw [h a b, compOperator, compOperator]
  refine sub_mem ?_ ?_
  · split_ifs with h
    · exact Submodule.subset_span ⟨_, hlt h, rfl⟩
    · exact zero_mem _
  · split_ifs with h
    · exact Submodule.subset_span ⟨_, (hlt h).symm, rfl⟩
    · exact zero_mem _

/-- The relations of the roots restrict to a stable subspace. -/
theorem RootRelations.restrict {L : Root n ℓ → Module.End ℂ W} (h : RootRelations L)
    (U : Submodule ℂ W) (hU : ∀ a, ∀ w ∈ U, L a w ∈ U) :
    RootRelations fun a => (L a).restrict (hU a) := fun a b => by
  refine LinearMap.ext fun w => Subtype.ext ?_
  have key : ∀ p q : Root n ℓ, (compOperator (fun c => (L c).restrict (hU c)) p q w).1 =
      compOperator L p q w.1 := fun p q => by
    simp only [compOperator]
    split_ifs <;> rfl
  have h' := LinearMap.congr_fun (h a b) w.1
  rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    ← key, ← key] at h'
  exact h'

/-- The relations of the roots pass to a quotient by a stable subspace. -/
theorem RootRelations.mapQ {L : Root n ℓ → Module.End ℂ W} (h : RootRelations L)
    (U : Submodule ℂ W) (hU : ∀ a, ∀ w ∈ U, L a w ∈ U) :
    RootRelations fun a => U.mapQ U (L a) (hU a) := fun a b => by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
  have key : ∀ p q : Root n ℓ, compOperator (fun c => U.mapQ U (L c) (hU c)) p q (U.mkQ w) =
      U.mkQ (compOperator L p q w) := fun p q => by
    simp only [compOperator]
    split_ifs
    · rfl
    · exact (map_zero U.mkQ).symm
  have h' := congrArg U.mkQ (LinearMap.congr_fun (h a b) w)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, ← key] at h'
  exact h'

/-- Locally nilpotent operators stay so on a stable subspace. -/
theorem exists_restrict_pow_apply_eq_zero {L : Module.End ℂ W} (U : Submodule ℂ W)
    (hU : ∀ w ∈ U, L w ∈ U) (h : ∀ w, ∃ k : ℕ, (L ^ k) w = 0) (w : U) :
    ∃ k : ℕ, (L.restrict hU ^ k) w = 0 := by
  obtain ⟨k, hk⟩ := h w.1
  refine ⟨k, Subtype.ext ?_⟩
  rw [Module.End.pow_restrict k]
  exact hk

/-- Generators of forms anticommute. -/
theorem formsExt_mul_formsExt {I : Type*} [LinearOrder I] [Fintype I] (a b : I) :
    (formsExt a * formsExt b : Module.End ℂ (Finset I → W)) =
      (-(formsExt b * formsExt a) : Module.End ℂ (Finset I → W)) := by
  refine LinearMap.ext fun x => funext fun T => ?_
  have h := congrFun (congrFun (Forms.ext_ext a b fun U (_ : Unit) => x U) T) ()
  simp only [Pi.neg_apply, formsExt_apply] at h
  exact h

/-- The part of the differential of forms that differentiates the generators. -/
def rootBracket : Module.End ℂ (Finset (Root n ℓ) → W) :=
  ∑ a : Root n ℓ, ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
    formsExt (Root.mk a.copy a.row j j.2.1) * formsExt (Root.mk a.copy j a.col j.2.2) *
      formsInt a

/-- The Chevalley–Eilenberg differential of forms for operators indexed by the roots. -/
def rootDifferential (L : Root n ℓ → Module.End ℂ W) :
    Module.End ℂ (Finset (Root n ℓ) → W) :=
  ∑ a, formsExt a * formsMap (Root n ℓ) (L a) - rootBracket

/-- The differential commutes with maps that commute with the operators. -/
theorem rootDifferential_map {L : Root n ℓ → Module.End ℂ W} {L' : Root n ℓ → Module.End ℂ W'}
    (f : W →ₗ[ℂ] W') (hf : ∀ a w, f (L a w) = L' a (f w)) (x : Finset (Root n ℓ) → W)
    (T : Finset (Root n ℓ)) :
    f (rootDifferential L x T) = rootDifferential L' (fun U => f (x U)) T := by
  have he : ∀ a (y : Finset (Root n ℓ) → W),
      (fun U => f (formsExt a y U)) = formsExt a fun U => f (y U) := fun a y => funext fun U => by
    show f (if a ∈ U then _ else _) = if a ∈ U then _ else _
    split_ifs <;> simp
  have hi : ∀ a (y : Finset (Root n ℓ) → W),
      (fun U => f (formsInt a y U)) = formsInt a fun U => f (y U) := fun a y => funext fun U => by
    show f (if a ∈ U then _ else _) = if a ∈ U then _ else _
    split_ifs <;> simp
  simp only [rootDifferential, rootBracket, LinearMap.sub_apply, LinearMap.sum_apply,
    Pi.sub_apply, Finset.sum_apply, map_sub, map_sum, Module.End.mul_apply]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun a _ => ?_)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_)
  · exact (congrFun (he a _) T).trans
      (congrFun (congrArg (formsExt a) (funext fun U => hf a (x U))) T)
  · refine (congrFun (he _ _) T).trans ?_
    rw [he, hi]

/-- The differential raises the degree of forms by exactly one. -/
theorem rootDifferential_apply_congr (L : Root n ℓ → Module.End ℂ W)
    {x y : Finset (Root n ℓ) → W} {T : Finset (Root n ℓ)}
    (h : ∀ U, U.card + 1 = T.card → x U = y U) :
    rootDifferential L x T = rootDifferential L y T := by
  suffices key : ∀ z : Finset (Root n ℓ) → W, (∀ U, U.card + 1 = T.card → z U = 0) →
      rootDifferential L z T = 0 by
    rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    exact key _ fun U hU => by rw [Pi.sub_apply, h U hU, sub_self]
  intro z hz
  simp only [rootDifferential, rootBracket, LinearMap.sub_apply, LinearMap.sum_apply,
    Pi.sub_apply, Finset.sum_apply, Module.End.mul_apply]
  rw [Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun a _ => ?_, sub_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    show (if _ ∈ T then _ • (if _ ∈ _ then _ • (if a ∈ _ then 0 else _ • z _) else (0 : W))
      else 0) = 0
    split_ifs with hp hq ha <;> try simp only [smul_zero]
    rw [hz _ (by
      rw [Finset.card_insert_of_notMem ha, Finset.card_erase_add_one hq,
        Finset.card_erase_add_one hp]), smul_zero, smul_zero, smul_zero]
  · show (if a ∈ T then _ • L a (z (T.erase a)) else (0 : W)) = 0
    split_ifs with ha
    · rw [hz _ (Finset.card_erase_add_one ha), map_zero, smul_zero]
    · rfl

/-- The differential of a value. -/
theorem rootDifferential_single_empty_singleton (L : Root n ℓ → Module.End ℂ W) (w : W)
    (a : Root n ℓ) : rootDifferential L (Pi.single ∅ w) {a} = L a w := by
  classical
  simp only [rootDifferential, rootBracket, LinearMap.sub_apply, LinearMap.sum_apply,
    Pi.sub_apply, Finset.sum_apply, Module.End.mul_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => ?_,
    sub_zero]
  · show (if a ∈ ({a} : Finset _) then _ • L a (Pi.single (M := fun _ => W) ∅ w _) else (0 : W)) = _
    simp
  · show (if _ ∈ ({a} : Finset _) then _ • (if _ ∈ _ then _ else (0 : W)) else 0) = 0
    split_ifs with hp hq
    · simp [Finset.mem_singleton.1 hp] at hq
    · simp
    · rfl
  · intro b _ hb
    show (if b ∈ ({a} : Finset _) then _ else (0 : W)) = 0
    rw [if_neg (by simpa using hb)]
  · simp

/-- A space with one point. -/
private def pointSpace (n ℓ : ℕ) : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ where
  Point := Unit
  action :=
    { smul := fun _ _ => ()
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  ring := ⊤
  regular_inv _ _ := Algebra.mem_top
  regular_smul a _ := by
    convert Subalgebra.algebraMap_mem _ (a ()) using 1
    rfl

/-- The differential of generators squares to zero. -/
theorem rootBracket_mul_self :
    (rootBracket * rootBracket : Module.End ℂ (Finset (Root n ℓ) → W)) = 0 := by
  let ρ : Representation ℂ (EquivGroup Unit n ℓ) W := 1
  have hρ : IsRationalRep (⊤ : Subalgebra ℂ (Unit → ℂ)) ρ := fun v => by
    simpa [ρ] using const_mem_regularMaps v
  have hmem : ∀ y : Finset (Root n ℓ) → W,
      (fun U (_ : (pointSpace n ℓ).Point) => y U) ∈ (pointSpace n ℓ).cochains W := fun y U =>
    const_mem_regularMaps (y U)
  have hce : ∀ y : Finset (Root n ℓ) → W,
      (pointSpace n ℓ).ce ρ (fun U (_ : (pointSpace n ℓ).Point) => y U) =
        fun U _ => -(rootBracket y U) := fun y => by
    have hl : ∀ a, (pointSpace n ℓ).lieForm ρ a (fun U _ => y U) = 0 := fun a => funext fun U => by
      show curveDeriv (fun t => (pointSpace n ℓ).mapRep ρ (rootSubgroup a t) fun _ => y U) = 0
      rw [show (fun t => (pointSpace n ℓ).mapRep ρ (rootSubgroup a t) fun _ => y U) =
        fun _ _ => y U from funext fun t => funext fun z => by simp [ρ]]
      exact curveDeriv_const _
    funext T z
    have h0 : ∀ a : Root n ℓ,
        Forms.ext a (0 : Finset (Root n ℓ) → (pointSpace n ℓ).Point → W) = 0 := fun a =>
      Forms.mul_zero _ _ _
    simp only [BorelSpace.ce, BorelSpace.ceOn, hl, h0, BorelSpace.bracketForm, Finset.mem_univ,
      Finset.filter_true, Finset.sum_apply, Pi.neg_apply, rootBracket, LinearMap.sum_apply,
      Module.End.mul_apply, zero_sub, Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_)
    refine (formsExt_apply _ _ _ _).trans (congrArg (fun y => formsExt _ y T) (funext fun U => ?_))
    exact formsExt_apply _ _ _ _
  refine LinearMap.ext fun x => funext fun T => ?_
  have h := BorelSpace.ceOn_ceOn (K := Finset.univ) hρ (hmem x)
  rw [← BorelSpace.ce, ← BorelSpace.ce, hce,
    show (fun U (_ : (pointSpace n ℓ).Point) => -(rootBracket x U)) =
      fun U _ => (-rootBracket x) U from rfl, hce] at h
  have h' := congrFun (congrFun h T) ()
  simp only [map_neg] at h'
  exact (congrFun (neg_neg _) T).symm.trans h'

/-- A generator with an operator and the differential of generators. -/
theorem formsExt_bracket_anticommutator (c p q a : Root n ℓ) (X : Module.End ℂ W) :
    formsExt c * formsMap (Root n ℓ) X * (formsExt p * formsExt q * formsInt a) +
        formsExt p * formsExt q * formsInt a * (formsExt c * formsMap (Root n ℓ) X) =
      if c = a then formsExt p * formsExt q * formsMap (Root n ℓ) X else 0 := by
  have hX : formsMap (Root n ℓ) X * (formsExt p * formsExt q * formsInt a) =
      formsExt p * formsExt q * formsInt a * formsMap (Root n ℓ) X :=
    (((commute_formsExt_formsMap p X).mul_left (commute_formsExt_formsMap q X)).mul_left
      (commute_formsInt_formsMap a X)).eq.symm
  have hc : (formsExt c * (formsExt p * formsExt q) : Module.End ℂ (Finset (Root n ℓ) → W)) =
      formsExt p * formsExt q * formsExt c := by
    rw [← mul_assoc, formsExt_mul_formsExt c p]
    have hneg : ∀ u v : Module.End ℂ (Finset (Root n ℓ) → W), -u * v = -(u * v) := fun u v =>
      LinearMap.ext fun x => rfl
    have hneg' : ∀ u v : Module.End ℂ (Finset (Root n ℓ) → W), u * -v = -(u * v) := fun u v =>
      LinearMap.ext fun x => map_neg u (v x)
    rw [hneg, mul_assoc, formsExt_mul_formsExt c q, hneg', mul_assoc]
    exact LinearMap.ext fun x => neg_neg _
  rw [mul_assoc (formsExt c), hX, ← mul_assoc (formsExt c), ← mul_assoc (formsExt c) (_ * _),
    hc, ← mul_assoc (formsExt p * formsExt q * formsInt a), ← add_mul,
    mul_assoc (formsExt p * formsExt q) (formsInt a), formsInt_mul_formsExt c a,
    mul_assoc (formsExt p * formsExt q) (formsExt c), ← mul_add, add_sub_cancel, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul]

/-- The square of the differential. -/
theorem rootDifferential_mul_rootDifferential (L : Root n ℓ → Module.End ℂ W) :
    rootDifferential L * rootDifferential L =
      ∑ a, ∑ b, formsExt a * formsExt b *
        formsMap (Root n ℓ) (L a * L b - compOperator L a b) := by
  classical
  let A : Module.End ℂ (Finset (Root n ℓ) → W) :=
    ∑ a, formsExt a * formsMap (Root n ℓ) (L a)
  have hAA : A * A = ∑ a, ∑ b, formsExt a * formsExt b * formsMap (Root n ℓ) (L a * L b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc (formsExt a), ← mul_assoc (formsMap _ _) (formsExt b),
      ← (commute_formsExt_formsMap b (L a)).eq, map_mul]
    simp only [mul_assoc]
  have hAB : A * rootBracket + rootBracket * A =
      ∑ a, ∑ b, formsExt a * formsExt b * formsMap (Root n ℓ) (compOperator L a b) := by
    have h1 : A * rootBracket + rootBracket * A = ∑ c : Root n ℓ,
        ∑ j : {j : Fin n // c.row < j ∧ j < c.col},
          formsExt (Root.mk c.copy c.row j j.2.1) * formsExt (Root.mk c.copy j c.col j.2.2) *
            formsMap (Root n ℓ) (L c) := by
      simp only [A, rootBracket, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun c _ => formsExt_bracket_anticommutator c _ _ a (L c),
        Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
    rw [h1, Finset.sum_sigma', ← Finset.sum_product',
      ← Finset.sum_filter_of_ne (s := Finset.univ ×ˢ Finset.univ)
        (p := fun x : Root n ℓ × Root n ℓ => x.1.Composes x.2)]
    · refine Finset.sum_bij'
        (fun y _ => (Root.mk y.1.copy y.1.row y.2.1 y.2.2.1,
          Root.mk y.1.copy y.2.1 y.1.col y.2.2.2))
        (fun x hx => ⟨x.1.comp x.2 (Finset.mem_filter.1 hx).2,
          ⟨x.1.col, x.1.row_lt_col, (Finset.mem_filter.1 hx).2.2 ▸ x.2.row_lt_col⟩⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro y _
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          rfl, rfl⟩
      · intro x _
        simp
      · intro y _
        rfl
      · intro x hx
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hx).2
        exact Prod.ext (Root.ext' rfl rfl rfl) (Root.ext' h₁ h₂ rfl)
      · intro y _
        simp only [compOperator, dif_pos (show Root.Composes
          (Root.mk y.1.copy y.1.row y.2.1 y.2.2.1)
          (Root.mk y.1.copy y.2.1 y.1.col y.2.2.2) from ⟨rfl, rfl⟩)]
    · intro x _ hx
      by_contra h
      exact hx (by rw [compOperator, dif_neg h, map_zero, mul_zero])
  show (A - rootBracket) * (A - rootBracket) = _
  rw [sub_mul, mul_sub, mul_sub, rootBracket_mul_self, sub_zero, sub_sub, hAA, hAB,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [← mul_sub, ← map_sub]

/-- **The differential squares to zero** when the operators satisfy the relations of the roots. -/
theorem rootDifferential_mul_self {L : Root n ℓ → Module.End ℂ W} (h : RootRelations L) :
    rootDifferential L * rootDifferential L = 0 := by
  have h2 : rootDifferential L * rootDifferential L + rootDifferential L * rootDifferential L =
      0 := by
    rw [rootDifferential_mul_rootDifferential]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [formsExt_mul_formsExt b a, show L b * L a - compOperator L b a =
      L a * L b - compOperator L a b by
      rw [← sub_eq_zero, ← neg_eq_zero, ← sub_eq_zero.2 (h a b)]; abel]
    exact LinearMap.ext fun x => by simp [Module.End.mul_apply]
  rw [← two_smul ℂ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Operators satisfy the relations of the roots if the differential of forms squares to zero on
the forms of degree zero. -/
theorem rootRelations_of_apply_single {L : Root n ℓ → Module.End ℂ W}
    (h : ∀ w, rootDifferential L (rootDifferential L (Pi.single ∅ w)) = 0) : RootRelations L := by
  classical
  intro a b
  by_cases hab : a = b
  · subst hab
    simp
  refine LinearMap.ext fun w => sub_eq_zero.1 ?_
  have h' := congrFun (h w) {a, b}
  rw [← Module.End.mul_apply, rootDifferential_mul_rootDifferential] at h'
  simp only [LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply] at h'
  have hval : ∀ p q (X : Module.End ℂ W),
      (formsExt p * formsExt q * formsMap (Root n ℓ) X : Module.End ℂ _) (Pi.single ∅ w) {a, b} =
        if p = a ∧ q = b then Forms.shuffle {a} {b} • X w
        else if p = b ∧ q = a then Forms.shuffle {b} {a} • X w else 0 := by
    intro p q X
    show (if p ∈ ({a, b} : Finset _) then _ • (if q ∈ _ then _ • X (Pi.single (M := fun _ => W) ∅ w
      (Finset.erase (Finset.erase {a, b} p) q)) else 0) else 0) = _
    have e₁ : ({a, b} : Finset (Root n ℓ)).erase a = {b} :=
      Finset.erase_insert (by simpa using hab)
    have e₂ : ({a, b} : Finset (Root n ℓ)).erase b = {a} := by
      rw [Finset.pair_comm, Finset.erase_insert (by simpa using Ne.symm hab)]
    by_cases hp : p = a
    · subst hp
      by_cases hq : q = b
      · subst hq
        simp [e₁]
      · simp [e₁, hq, hab]
    · by_cases hp' : p = b
      · subst hp'
        by_cases hq : q = a
        · subst hq
          simp [e₂, hp]
        · simp [e₂, hq, hp]
      · simp [hp, hp']
  simp only [hval] at h'
  rw [← Finset.sum_product', Finset.sum_eq_add (a, b) (b, a) (by simp [hab])] at h'
  · simp only [and_self, if_true, if_neg (show ¬(b = a ∧ a = b) from fun e => hab e.2)] at h'
    rw [Forms.shuffle_comm (Finset.disjoint_singleton.2 hab)] at h'
    simp only [Finset.card_singleton, mul_one, pow_one, mul_smul, neg_smul, one_smul,
      ← sub_eq_add_neg, ← smul_sub] at h'
    have h'' := congrArg (Forms.shuffle {a} {b} • ·) h'
    simp only [smul_smul, Forms.shuffle_mul_self, one_smul, smul_zero] at h''
    rw [← h'']
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    abel
  · intro x _ hx
    rw [if_neg fun e => hx.1 (Prod.ext e.1 e.2), if_neg fun e => hx.2 (Prod.ext e.1 e.2)]
  · exact fun e => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) e
  · exact fun e => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) e

/-- The relations of the roots hold on a quotient when the square of the differential maps forms
of degree zero to forms with values in the subspace. -/
theorem rootRelations_mapQ_of_apply_single (L : Root n ℓ → Module.End ℂ W) (U : Submodule ℂ W)
    (hU : ∀ a, ∀ w ∈ U, L a w ∈ U)
    (h : ∀ w T, T.card = 2 → rootDifferential L (rootDifferential L (Pi.single ∅ w)) T ∈ U) :
    RootRelations fun a => U.mapQ U (L a) (hU a) := by
  classical
  refine rootRelations_of_apply_single fun y => funext fun T => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective U y
  by_cases hT : T.card = 2
  · have hm : ∀ (z : Finset (Root n ℓ) → W) (V : Finset (Root n ℓ)),
        U.mkQ (rootDifferential L z V) =
          rootDifferential (fun a => U.mapQ U (L a) (hU a)) (fun V' => U.mkQ (z V')) V :=
      fun z V => rootDifferential_map U.mkQ (fun _ _ => rfl) z V
    rw [show (Pi.single ∅ (Submodule.Quotient.mk w) : Finset (Root n ℓ) → W ⧸ U) =
        fun V => U.mkQ ((Pi.single ∅ w : Finset (Root n ℓ) → W) V) from
      funext fun V => (Pi.apply_single (fun _ => U.mkQ) (fun _ => map_zero _) ∅ w V).symm,
      ← funext (hm (Pi.single ∅ w)), ← hm]
    exact (Submodule.Quotient.mk_eq_zero U).2 (h w T hT)
  · rw [rootDifferential_apply_congr _ (y := 0) fun V hV => ?_, map_zero]
    rw [rootDifferential_apply_congr _ (y := 0) fun V' hV' => ?_, map_zero]
    rw [Pi.single_eq_of_ne (by rintro rfl; simp at hV'; omega), Pi.zero_apply]

end MatrixFactorization
