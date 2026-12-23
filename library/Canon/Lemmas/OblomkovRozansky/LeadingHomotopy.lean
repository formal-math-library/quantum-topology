/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.WeightedCechCover

/-!
# Homotopies of the leading operator of a factorisation

In the grading by the degree of forms the total operator of an equivariant factorisation has as
leading part the differential at the empty set, with the sign of the degree.  The derivative of
that differential along curves commuting with the strongly acting group is a homotopy for it of
the derivative of the potential.  So, for the potential zero, a subfamily of a cover has the same
Čech homology in each weight as the family as soon as the further members lie in the radical of
the ideal of the subfamily and of the functions with such a homotopy.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.IsNullScalar`: a function with a homotopy.

## Main results

* `MatrixFactorization.EquivariantFactorization.exists_curve_homotopy`: homotopies from curves.
* `MatrixFactorization.EquivariantFactorization.nonempty_subcover_equiv`: the change of cover.
-/

noncomputable section

open LocalizedCech MvPolynomial
open OblomkovRozansky.CoverIndependence (ModuleGrading)

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

namespace BorelSpace

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}

/-- The fixed cochains as a module over the functions fixed by the strongly acting group. -/
@[reducible]
def fixedModule : Module S.leftInvariants (S.fixedCochains ρ) where
  smul f m := ⟨S.potentialMul f.1 m.1, potentialMul_mem_fixedCochains f.2 m.2⟩
  one_smul m := Subtype.ext (funext fun T => funext fun z => one_smul ℂ (m.1 T z))
  mul_smul f f' m := Subtype.ext (funext fun T => funext fun z =>
    mul_smul (f.1 z) (f'.1 z) (m.1 T z))
  smul_zero f := Subtype.ext (funext fun _ => funext fun z => smul_zero (f.1 z))
  smul_add f m m' := Subtype.ext (funext fun T => funext fun z =>
    smul_add (f.1 z) (m.1 T z) (m'.1 T z))
  add_smul f f' m := Subtype.ext (funext fun T => funext fun z =>
    add_smul (f.1 z) (f'.1 z) (m.1 T z))
  zero_smul m := Subtype.ext (funext fun T => funext fun z => zero_smul ℂ (m.1 T z))

attribute [local instance] fixedModule

/-- The part of a form of one degree. -/
def fixedPiece (i : ℤ) : Module.End S.leftInvariants (S.fixedCochains ρ) where
  toFun m := ⟨fun T => if (T.card : ℤ) = i then m.1 T else 0, by
    refine ⟨fun T => ?_, fun g => funext fun T => ?_⟩
    · show (if (T.card : ℤ) = i then m.1 T else 0) ∈ regularMaps S.ring W
      split_ifs
      exacts [m.2.1 T, Submodule.zero_mem _]
    · have h := congrFun (m.2.2 g) T
      by_cases hT : (T.card : ℤ) = i <;> simp_all [formRep]⟩
  map_add' m m' := Subtype.ext (funext fun T => by
    show (if (T.card : ℤ) = i then m.1 T + m'.1 T else 0) =
      (if (T.card : ℤ) = i then m.1 T else 0) + (if (T.card : ℤ) = i then m'.1 T else 0)
    split_ifs <;> simp)
  map_smul' f m := Subtype.ext (funext fun T => funext fun z => by
    show (if (T.card : ℤ) = i then fun z => f.1 z • m.1 T z else 0) z =
      f.1 z • (if (T.card : ℤ) = i then m.1 T else 0) z
    split_ifs <;> simp)

theorem fixedPiece_apply (i : ℤ) (m : S.fixedCochains ρ) (T : Finset (Root n ℓ)) :
    (fixedPiece i m).1 T = if (T.card : ℤ) = i then m.1 T else 0 :=
  rfl

/-- An equivariant family of operators acting on fixed cochains, with the sign of the degree. -/
def signedFamily (L : S.Point → Module.End ℂ W)
    (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W)
    (hequiv : ∀ (g : G) z w,
      L (((g, 1, 1) : EquivGroup G n ℓ) • z) (ρ (g, 1, 1) w) = ρ (g, 1, 1) (L z w)) :
    Module.End S.leftInvariants (S.fixedCochains ρ) where
  toFun m := ⟨fun T z => (-1 : ℂ) ^ T.card • L z (m.1 T z),
    fun T => Submodule.smul_mem _ ((-1 : ℂ) ^ T.card) (apply_mem_regularMaps hreg (m.2.1 T)),
    fun g => funext fun T => funext fun z => by
      have h := congrFun (congrFun (m.2.2 g) T) z
      simp only [formRep, Pi.smul_apply, mapRep_apply, strongIncl_left, monomialWeight_left,
        Units.val_one, one_smul] at h ⊢
      rw [map_smul, ← hequiv, smul_inv_smul, h]⟩
  map_add' m m' := Subtype.ext (funext fun T => funext fun z => by
    show (-1 : ℂ) ^ T.card • L z (m.1 T z + m'.1 T z) = _
    rw [map_add, smul_add]
    rfl)
  map_smul' f m := Subtype.ext (funext fun T => funext fun z => by
    show (-1 : ℂ) ^ T.card • L z (f.1 z • m.1 T z) = f.1 z • (-1 : ℂ) ^ T.card • L z (m.1 T z)
    rw [map_smul, smul_comm])

theorem signedFamily_apply {L : S.Point → Module.End ℂ W} {h₁ h₂} (m : S.fixedCochains ρ)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    (signedFamily (ρ := ρ) L h₁ h₂ m).1 T z = (-1 : ℂ) ^ T.card • L z (m.1 T z) :=
  rfl

theorem signedFamily_signedFamily {L L' : S.Point → Module.End ℂ W} {h₁ h₂ h₁' h₂'}
    (m : S.fixedCochains ρ) (T : Finset (Root n ℓ)) (z : S.Point) :
    (signedFamily (ρ := ρ) L h₁ h₂ (signedFamily L' h₁' h₂' m)).1 T z = L z (L' z (m.1 T z)) := by
  simp [signedFamily_apply, smul_smul, ← mul_pow]

/-- The degree of forms grades the fixed cochains and commutes with such operators. -/
def fixedGrading {L : S.Point → Module.End ℂ W} {h₁ h₂} :
    ModuleGrading (signedFamily (ρ := ρ) L h₁ h₂) where
  lo := 0
  hi := Fintype.card (Root n ℓ) + 1
  π := fixedPiece
  π_self i := LinearMap.ext fun m => Subtype.ext (funext fun T => by
    simp only [Module.End.mul_apply, fixedPiece_apply]
    split_ifs <;> rfl)
  π_of_ne {i j} hij := LinearMap.ext fun m => Subtype.ext (funext fun T => by
    simp only [Module.End.mul_apply, fixedPiece_apply]
    split_ifs with h h'
    exacts [absurd (h.symm.trans h') hij, rfl, rfl])
  π_eq_zero {i} hi := LinearMap.ext fun m => Subtype.ext (funext fun T => by
    have := T.card_le_univ
    rw [fixedPiece_apply, if_neg (show ¬(T.card : ℤ) = i by omega)]
    rfl)
  sum_π := LinearMap.ext fun m => Subtype.ext (funext fun T => by
    have := T.card_le_univ
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, fixedPiece_apply,
      Module.End.one_apply]
    rw [Finset.sum_eq_single (T.card : ℤ) (fun i _ hi => if_neg (Ne.symm hi))
      (fun h => absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h), if_pos rfl])
  comm i := LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => by
    simp only [Module.End.mul_apply, fixedPiece_apply, signedFamily_apply]
    split_ifs <;> simp [signedFamily_apply])

end BorelSpace

namespace EquivariantFactorization

open BorelSpace

variable {F : S.Point → ℂ} (P : MixedFactorization S F)

/-- In the least degree of a form the total operator is the differential at the empty set, with
the sign of the degree. -/
theorem total_apply_of_lower {m : Finset (Root n ℓ) → S.Point → P.carrier}
    {T : Finset (Root n ℓ)} (h : ∀ U : Finset (Root n ℓ), U.card < T.card → m U = 0)
    (z : S.Point) : P.total m T z = (-1 : ℂ) ^ T.card • P.diff ∅ z (m T z) := by
  have hce : S.ce P.rep m T z = 0 := by
    simp only [ce, ceOn, Finset.sum_apply, Pi.sub_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Forms.ext_apply]
    simp only [bracketForm, Finset.sum_apply, Forms.ext_apply, lieForm]
    rw [Finset.sum_eq_zero fun j _ => ?_, sub_zero]
    · split_ifs with ha
      · rw [h _ (Finset.card_erase_lt_of_mem ha), lie_zero]
        simp
      · rfl
    · split_ifs with hb hc
      · simp only [Forms.int]
        split_ifs with hi
        · simp
        · have h₁ := Finset.card_erase_of_mem hc
          have h₂ := Finset.card_erase_lt_of_mem hb
          have h₃ := Finset.card_pos.2 ⟨_, hc⟩
          rw [h _ (by rw [Finset.card_insert_of_notMem hi]; omega)]
          simp
      · simp
      · rfl
  have hact : S.act P.sign P.sign P.diff m T z = (-1 : ℂ) ^ T.card • P.diff ∅ z (m T z) := by
    show ∑ U ∈ T.powerset, _ = _
    rw [Finset.sum_eq_single ∅]
    · simp [P.homogeneous.conjParity_pow P.sign_sign]
    · intro U hU hne
      have h₁ := Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hU)
      have h₂ := Finset.card_le_card (Finset.mem_powerset.1 hU)
      have h₃ := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      rw [h (T \ U) (by omega)]
      simp
    · simp
  show S.ce P.rep m T z + S.act P.sign P.sign P.diff m T z = _
  rw [hce, hact, zero_add]

/-- The differential at the empty set squares to the potential. -/
theorem diff_empty_diff_empty (z : S.Point) (w : P.carrier) :
    P.diff ∅ z (P.diff ∅ z w) = F z • w := by
  have h := congrFun (congrFun (P.total_total (Forms.single ∅ fun _ => w)
    (single_mem_cochains _ (const_mem_regularMaps w))) ∅) z
  change P.total (P.total _) ∅ z = _ at h
  rw [P.total_apply_of_lower (fun U hU => absurd hU (by simp)),
    P.total_apply_of_lower (fun U hU => absurd hU (by simp))] at h
  simpa [potentialMul, Forms.single_apply_self] using h

/-- The differential at the empty set commutes with the strongly acting group. -/
theorem diff_empty_smul (g : G) (z : S.Point) (w : P.carrier) :
    P.diff ∅ (((g, 1, 1) : EquivGroup G n ℓ) • z) (P.rep (g, 1, 1) w) =
      P.rep (g, 1, 1) (P.diff ∅ z w) := by
  have h := P.homogeneous.equivariant (g, 1, 1) ∅ z w
  rw [strongIncl_left] at h
  simpa using h

/-- The differential at the empty set is odd. -/
theorem sign_diff_empty (z : S.Point) (w : P.carrier) :
    P.sign (P.diff ∅ z w) = -P.diff ∅ z (P.sign w) := by
  simpa using P.homogeneous.parity ∅ z w

/-- A function that is the anticommutator of the differential at the empty set with a regular
family of operators commuting with the strongly acting group. -/
def IsNullScalar (a : S.Point → ℂ) : Prop :=
  ∃ L : S.Point → Module.End ℂ P.carrier,
    (∀ w, (fun z => L z w) ∈ regularMaps S.ring P.carrier) ∧
    (∀ (g : G) z w, L (((g, 1, 1) : EquivGroup G n ℓ) • z) (P.rep (g, 1, 1) w) =
      P.rep (g, 1, 1) (L z w)) ∧
    ∀ z w, P.diff ∅ z (L z w) + L z (P.diff ∅ z w) = a z • w

/-- **Homotopies from curves.** The derivative of the differential at the empty set along curves
commuting with the strongly acting group is odd, and its anticommutator with the differential is
the derivative of the potential. -/
theorem exists_curve_homotopy (c : ℂ → S.Point → S.Point) (hc0 : ∀ z, c 0 z = z)
    (hc : ∀ (g : G) t z,
      c t (((g, 1, 1) : EquivGroup G n ℓ) • z) = ((g, 1, 1) : EquivGroup G n ℓ) • c t z)
    (hreg : ∀ a ∈ S.ring, (fun p : ℂ × S.Point => a (c p.1 p.2)) ∈ prodRing polyRing S.ring)
    {e : S.Point → ℂ} (hF : ∀ t z, F (c t z) = F z + t * e z) :
    ∃ L : S.Point → Module.End ℂ P.carrier,
      (∀ w, (fun z => L z w) ∈ regularMaps S.ring P.carrier) ∧
      (∀ (g : G) z w, L (((g, 1, 1) : EquivGroup G n ℓ) • z) (P.rep (g, 1, 1) w) =
        P.rep (g, 1, 1) (L z w)) ∧
      (∀ z w, P.sign (L z w) = -L z (P.sign w)) ∧
      ∀ z w, P.diff ∅ z (L z w) + L z (P.diff ∅ z w) = e z • w := by
  have hC : ∀ w, (fun t z => P.diff ∅ (c t z) w) ∈
      regularMaps polyRing (S.Point → P.carrier) := fun w =>
    curry_vec_mem_regularMaps
      (comp_mem_regularMaps (fun p : ℂ × S.Point => c p.1 p.2) hreg (P.homogeneous.regular ∅ w))
  have hpt : ∀ z w, (fun t => P.diff ∅ (c t z) w) ∈ regularMaps polyRing P.carrier := fun z w =>
    linearMap_comp_mem_regularMaps
      (LinearMap.proj z : (S.Point → P.carrier) →ₗ[ℂ] P.carrier) (hC w)
  let L : S.Point → Module.End ℂ P.carrier := fun z =>
    { toFun := fun w => curveDeriv fun t => P.diff ∅ (c t z) w
      map_add' := fun w w' => by
        rw [← curveDeriv_add (hpt z w) (hpt z w')]
        congr 1
        funext t
        simp
      map_smul' := fun r w => by
        rw [RingHom.id_apply, ← curveDeriv_smul r (hpt z w)]
        congr 1
        funext t
        simp }
  refine ⟨L, fun w => ?_, fun g z w => ?_, fun z w => ?_, fun z w => ?_⟩
  · have h : (fun z => L z w) = curveDeriv fun t z => P.diff ∅ (c t z) w := funext fun z =>
      curveDeriv_linearMap (LinearMap.proj z : (S.Point → P.carrier) →ₗ[ℂ] P.carrier) (hC w)
    rw [h]
    exact curveDeriv_mem (hC w) fun t => comp_mem_regularMaps (c t)
      (fun a ha => section_mem_of_mem_prodRing (hreg a ha) t) (P.homogeneous.regular ∅ w)
  · show curveDeriv _ = P.rep _ (curveDeriv _)
    rw [← curveDeriv_linearMap (P.rep _) (hpt z w)]
    congr 1
    funext t
    rw [hc, P.diff_empty_smul]
  · show P.sign (curveDeriv _) = -curveDeriv _
    rw [← curveDeriv_linearMap P.sign (hpt z w), ← neg_one_smul ℂ (curveDeriv _),
      ← curveDeriv_smul _ (hpt z (P.sign w))]
    congr 1
    funext t
    rw [Pi.smul_apply, neg_one_smul, P.sign_diff_empty]
  · have key : ∀ u ∈ regularMaps polyRing P.carrier, u ∈ regularMaps polyRing P.carrier ∧
        (fun t => P.diff ∅ (c t z) (u t)) ∈ regularMaps polyRing P.carrier ∧
        curveDeriv (fun t => P.diff ∅ (c t z) (u t)) =
          L z (u 0) + P.diff ∅ z (curveDeriv u) := by
      intro u hu
      refine regularMaps_induction (P := fun u => u ∈ regularMaps polyRing P.carrier ∧
        (fun t => P.diff ∅ (c t z) (u t)) ∈ regularMaps polyRing P.carrier ∧
        curveDeriv (fun t => P.diff ∅ (c t z) (u t)) =
          L z (u 0) + P.diff ∅ z (curveDeriv u)) hu (fun a ha v => ?_)
        (fun f g hf hg => ?_)
      · have e : (fun t => P.diff ∅ (c t z) (a t • v)) =
            fun t => LinearMap.lsmul ℂ P.carrier (a t) (P.diff ∅ (c t z) v) := by
          funext t
          simp
        obtain ⟨a', ha'⟩ := exists_hasDerivAt_of_mem_polyRing ha 0
        have hda : curveDeriv a = a' := by simpa using curveDeriv_smul_vec ha' (1 : ℂ)
        refine ⟨smul_vec_mem_regularMaps ha v, ?_, ?_⟩
        · rw [e]
          exact bilinear_mem_regularMaps _ (regularMaps_complex.2 ha) (hpt z v)
        · rw [e, curveDeriv_bilinear _ (regularMaps_complex.2 ha) (hpt z v), hda,
            curveDeriv_smul_vec ha']
          simp [L, hc0, add_comm]
      · have e : (fun t => P.diff ∅ (c t z) ((f + g) t)) =
            (fun t => P.diff ∅ (c t z) (f t)) + fun t => P.diff ∅ (c t z) (g t) := by
          funext t
          simp
        refine ⟨add_mem hf.1 hg.1, ?_, ?_⟩
        · rw [e]
          exact add_mem hf.2.1 hg.2.1
        · rw [e, curveDeriv_add hf.2.1 hg.2.1, hf.2.2, hg.2.2, curveDeriv_add hf.1 hg.1,
            Pi.add_apply, map_add, map_add]
          abel
    obtain ⟨-, -, h⟩ := key _ (hpt z w)
    simp only [P.diff_empty_diff_empty, hF, hc0] at h
    rw [curveDeriv_smul_vec (a' := e z)
      (by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (e z)).const_add (F z))] at h
    rw [h, add_comm]
    rfl

/-! ### Subcovers -/

section Subcover

variable {ι κ : Type} (φ : S.CoverFamily κ)

/-- A member of a cover as a function fixed by the strongly acting group. -/
abbrev coverInvariant (k : κ) : S.leftInvariants :=
  ⟨(φ.fn k).1, (φ.fn k).2.1⟩

attribute [local instance] fixedModule

/-- **A subfamily computes the same homology** when the further members lie in the radical of
the ideal of its members and the null-homotopic functions. -/
theorem nonempty_subcover_equiv (Q : MixedFactorization S (0 : S.Point → ℂ)) [Fintype ι]
    [LinearOrder ι] [Fintype κ] [LinearOrder κ] (ψ : S.CoverFamily ι) (e : ι ↪o κ)
    (hfn : ∀ i, φ.fn (e i) = ψ.fn i) (hweight : ∀ i, φ.weight (e i) = ψ.weight i)
    {I : Set S.leftInvariants} (hI : ∀ a ∈ I, Q.IsNullScalar (a : S.Point → ℂ))
    (hrad : ∀ k, coverInvariant φ k ∈
      (Ideal.span (I ∪ Set.range fun i => coverInvariant φ (e i))).radical)
    (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((Q.cechModule φ).Homology Finset.univ c ≃ₗ[ℂ]
      (Q.cechModule ψ).Homology Finset.univ c) := by
  let : Module S.leftInvariants (Q.cechModule φ).carrier :=
    (fixedModule : Module S.leftInvariants (S.fixedCochains Q.rep))
  have : SMulCommClass ℂ S.leftInvariants (Q.cechModule φ).carrier :=
    ⟨fun a f m => Subtype.ext (funext fun T => funext fun z => smul_comm a (f.1 z) (m.1 T z))⟩
  let d₀ : Module.End S.leftInvariants (S.fixedCochains Q.rep) :=
    signedFamily (fun z => Q.diff ∅ z) (Q.homogeneous.regular ∅) Q.diff_empty_smul
  have hd₀ : d₀ * d₀ = 0 := LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => by
    show (d₀ (d₀ m)).1 T z = 0
    rw [signedFamily_signedFamily, Q.diff_empty_diff_empty, Pi.zero_apply, zero_smul])
  have hS₀ : ∀ a ∈ I, ∃ h : Module.End S.leftInvariants (S.fixedCochains Q.rep),
      d₀ * h + h * d₀ = a • 1 := fun a ha => by
    obtain ⟨L, h₁, h₂, h₃⟩ := hI a ha
    refine ⟨signedFamily L h₁ h₂, LinearMap.ext fun m => Subtype.ext (funext fun T =>
      funext fun z => ?_)⟩
    show (d₀ (signedFamily L h₁ h₂ m)).1 T z + (signedFamily L h₁ h₂ (d₀ m)).1 T z =
      (a : S.Point → ℂ) z • m.1 T z
    rw [signedFamily_signedFamily, signedFamily_signedFamily, h₃]
  let d : Module.End S.leftInvariants (Q.cechModule φ).carrier := d₀
  have hd : d * d = 0 := hd₀
  have hS : ∀ a ∈ I, ∃ h : Module.End S.leftInvariants (Q.cechModule φ).carrier,
      d * h + h * d = a • 1 := hS₀
  have hsq : (Q.cechModule φ).differential * (Q.cechModule φ).differential = 0 :=
    LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => by
      show Q.total (Q.total m.1) T z = 0
      rw [show Q.total (Q.total m.1) = S.potentialMul 0 m.1 from Q.total_total _ m.2.1]
      simp [potentialMul])
  have hX : ∀ k (m : (Q.cechModule φ).carrier),
      (X k : MvPolynomial κ ℂ) • m = coverInvariant φ k • m := fun k m =>
    Subtype.ext (Q.cechModule_smul_X φ k m)
  have hlead : ∀ i j, j ≤ i → ∀ m : (Q.cechModule φ).carrier,
      fixedPiece j ((Q.cechModule φ).differential (fixedPiece i m)) =
        fixedPiece j (d (fixedPiece i m)) := fun i j hij m =>
    Subtype.ext (funext fun T => by
      let m₀ : S.fixedCochains Q.rep := m
      show (if (T.card : ℤ) = j then Q.total (fixedPiece i m₀).1 T else 0) =
        (if (T.card : ℤ) = j then (d₀ (fixedPiece i m₀)).1 T else 0)
      split_ifs with h
      · funext z
        rw [Q.total_apply_of_lower fun U hU => by rw [fixedPiece_apply, if_neg (by omega)]]
        rfl
      · rfl)
  obtain ⟨f₁⟩ := WeightedModule.nonempty_subcover_homology_equiv (M := Q.cechModule φ)
    (g := coverInvariant φ) (I₀ := Finset.univ.map e.toEmbedding) (I₁ := Finset.univ) hX hd hS
    fixedGrading hlead hsq (Finset.subset_univ _)
    (fun k _ => by
      refine Ideal.radical_mono (Ideal.span_mono (Set.union_subset_union_right _ ?_)) (hrad k)
      rintro _ ⟨i, rfl⟩
      exact ⟨e i, by simp, rfl⟩) c
  obtain ⟨f₂⟩ := (Q.cechModule φ).nonempty_comapIndex_homology_equiv e Finset.univ c
  let f : ((Q.cechModule φ).comapIndex e).carrier →ₗ[MvPolynomial ι ℂ] (Q.cechModule ψ).carrier :=
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun p m => Subtype.ext (funext fun T => funext fun z => by
        show (φ.eval (rename e p) : S.Point → ℂ) z • m.1 T z =
          (ψ.eval p : S.Point → ℂ) z • m.1 T z
        rw [CoverFamily.eval, CoverFamily.eval, aeval_rename,
          show φ.fn ∘ e = ψ.fn from funext hfn]) }
  have hχ : (fun i => φ.signedWeight (e i)) = ψ.signedWeight := funext fun i => by
    rw [CoverFamily.signedWeight, CoverFamily.signedWeight, hweight]
  have hb : ∀ j : ℤ, WeightedModule.BijOnWeights f Finset.univ (c * degreeCharacter n ℓ (-1) ^ j)
      (c * degreeCharacter n ℓ (-1) ^ j) := fun j J _ k => by
    rw [show WeightedModule.weightProd (fun i => φ.signedWeight (e i)) J =
      WeightedModule.weightProd ψ.signedWeight J by rw [hχ]]
    exact Set.bijOn_id _
  exact ⟨f₁.trans (f₂.symm.trans (WeightedModule.homologyEquiv (f := f) (fun _ => rfl) hb))⟩

end Subcover

end EquivariantFactorization

end MatrixFactorization
