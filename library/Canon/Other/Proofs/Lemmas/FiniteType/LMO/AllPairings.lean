import Canon.Other.Proofs.FiniteType.Jacobi.TrivalentAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.ArcShortCircle
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Joining
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.LinearCombination

/-!
# Joining some legs in all pairings

Le, Murakami and Ohtsuki's relation `P_{n+1}` is the sum over all pairings of `2n + 2` points. With
a circle counting as `-2n`, joining the legs of any legged graph by it gives trivalent graphs of
degree greater than `n` (their Lemma 3.4).
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

variable {V J J' L L' : Type}

/-- The divisions of `J` into pairs, as involutions without fixed points. -/
abbrev LegPairing (J : Type) : Type :=
  {σ : Equiv.Perm J // Function.Involutive σ ∧ ∀ j, σ j ≠ j}

namespace LegPairing

/-- The pairing carried along a bijection. -/
def congr (π : J ≃ J') : LegPairing J ≃ LegPairing J' :=
  π.permCongr.subtypeEquiv fun σ => by
    simp [Function.Involutive, Equiv.permCongr_apply, π.surjective.forall]

/-- The carried pairing, as a permutation. -/
theorem coe_congr (π : J ≃ J') (σ : LegPairing J) : (congr π σ).1 = π.permCongr σ.1 := rfl

/-- The carried pairing, on a point. -/
@[simp] theorem congr_apply (π : J ≃ J') (σ : LegPairing J) (j : J) :
    (congr π σ).1 (π j) = π (σ.1 j) := by
  simp [coe_congr, Equiv.permCongr_apply]

/-- A pairing is one joining `a` to `b`, and a point: the one that `a` is then joined to. -/
def equivSigma [DecidableEq J] {a b : J} (hab : a ≠ b) :
    LegPairing J ≃ {τ : LegPairing J // τ.1 a = b} × {x : J // x ≠ a} where
  toFun σ := ⟨⟨congr (Equiv.swap b (σ.1 a)) σ, by
      have := congr_apply (Equiv.swap b (σ.1 a)) σ a
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab (σ.2.2 a).symm] at this⟩,
    ⟨σ.1 a, σ.2.2 a⟩⟩
  invFun p := congr (Equiv.swap b p.2.1) p.1.1
  left_inv σ := by
    refine Subtype.ext (Equiv.ext fun j => ?_)
    simp [coe_congr, Equiv.swap_apply_self]
  right_inv := by
    rintro ⟨⟨τ, hτ⟩, x, hx⟩
    have h : (congr (Equiv.swap b x) τ).1 a = x := by
      have := congr_apply (Equiv.swap b x) τ a
      rwa [hτ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab hx.symm] at this
    refine Prod.ext (Subtype.ext (Subtype.ext (Equiv.ext fun j => ?_))) (Subtype.ext h)
    simp only [h]
    simp [coe_congr, Equiv.swap_apply_self]

end LegPairing

variable [Fintype J] [Fintype L]

/-- Finitely many points have finitely many pairings. -/
@[implicit_reducible]
def LegPairing.fintype (J : Type) [Fintype J] : Fintype (LegPairing J) := Fintype.ofFinite _

attribute [local instance] LegPairing.fintype

variable {R : Type*} [CommRing R]

/-- Joining the legs in `J` in all pairings and adding up, each circle counting as `c`: joining
them to the relation `P` of Le, Murakami and Ohtsuki. -/
def joinAllPairings (R : Type*) [CommRing R] (J L : Type) [Fintype J] [Fintype L] (c : R) :
    LeggedSpace R (J ⊕ L) →ₗ[R] LeggedSpace R L :=
  ∑ σ : LegPairing J, joinLegsCls R c σ.2.1 σ.2.2

/-- Joining in all pairings, on a class. -/
theorem joinAllPairings_apply (c : R) (u : LeggedSpace R (J ⊕ L)) :
    joinAllPairings R J L c u = ∑ σ : LegPairing J, joinLegsCls R c σ.2.1 σ.2.2 u :=
  LinearMap.sum_apply _ _ _

/-- Joining in all pairings does not see the names of the legs joined. -/
theorem joinAllPairings_mapLegsCls [Fintype J'] [Fintype L'] (c : R) (π : J ≃ J') (ρ : L ≃ L')
    (u : LeggedSpace R (J ⊕ L)) :
    joinAllPairings R J' L' c (mapLegsCls R (π.sumCongr ρ) u) =
      mapLegsCls R ρ (joinAllPairings R J L c u) := by
  rw [joinAllPairings_apply, joinAllPairings_apply, map_sum]
  exact (Fintype.sum_equiv (LegPairing.congr π) _ _ fun σ => (joinLegsCls_mapLegsCls c σ.2.1 σ.2.2
    (LegPairing.congr π σ).2.1 (LegPairing.congr π σ).2.2 π ρ
    (fun j => (LegPairing.congr_apply π σ j).symm) u).symm).symm

variable [Fintype V] (G : LeggedGraph V (J ⊕ L))

/-- An edge between two of the legs to be joined gives a factor: the value of a circle plus the
number of the other legs. -/
theorem joinAllPairings_cls_of_mate_leg [DecidableEq J] (c : R) {a b : J}
    (hG : G.mate (.inr (.inl a)) = .inr (.inl b)) :
    joinAllPairings R J L c (cls R G) = (c + (Fintype.card J - 2 : ℕ)) •
      ∑ τ : {τ : LegPairing J // τ.1 a = b},
        c ^ (numJoinCircles G τ.1.1 - 1) • cls R (joinLegs G τ.1.1 τ.1.2.1 τ.1.2.2) := by
  classical
  have hab : a ≠ b := fun h => G.mate_ne _ (hG.trans (by rw [h]))
  rw [joinAllPairings_apply, ← (LegPairing.equivSigma hab).symm.sum_comp, Fintype.sum_prod_type,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  obtain ⟨τ, hτ⟩ := τ
  have hτb : τ.1 b = a := by rw [← hτ, τ.2.1]
  have hterm : ∀ x : {x : J // x ≠ a},
      joinLegsCls R c ((LegPairing.equivSigma hab).symm (⟨τ, hτ⟩, x)).2.1
          ((LegPairing.equivSigma hab).symm (⟨τ, hτ⟩, x)).2.2 (cls R G) =
        (if (x : J) = b then c else 1) •
          c ^ (numJoinCircles G τ.1 - 1) • cls R (joinLegs G τ.1 τ.2.1 τ.2.2) := by
    rintro ⟨x, hxa⟩
    rw [joinLegsCls_cls, joinValue]
    have hpos : 1 ≤ numJoinCircles G τ.1 := by
      have : Nonempty (ClosedComponent G.mate (legGluing (V := V) (L := L) τ.1)) := by
        refine ⟨⟨Quot.mk _ (.inr (.inl a)), fun p hp => ?_⟩⟩
        rcases mem_of_mk_eq G.mate_mate (legGluing_involutive τ.2.1)
          (S := {q | q = .inr (.inl a) ∨ q = .inr (.inl b)})
          (by rintro q (rfl | rfl); exacts [Or.inr hG, Or.inl (by rw [← hG, G.mate_mate])])
          (by rintro q (rfl | rfl) <;> simp [legGluing, hτ, hτb])
          (Or.inl rfl) hp with rfl | rfl <;> simp [legGluing, hτ, hτb, hab, hab.symm]
      exact Nat.card_pos
    by_cases hxb : x = b
    · subst hxb
      have : (LegPairing.equivSigma hab).symm (⟨τ, hτ⟩, ⟨x, hxa⟩) = τ :=
        Subtype.ext (Equiv.ext fun j => by simp [LegPairing.equivSigma, LegPairing.congr])
      rw [if_pos rfl, smul_smul, ← pow_succ', Nat.sub_add_cancel hpos]
      congr 1 <;> simp only [this]
    · set σ := (LegPairing.equivSigma hab).symm (⟨τ, hτ⟩, ⟨x, hxa⟩)
      have hσ : σ = LegPairing.congr (Equiv.swap b x) τ := rfl
      have hy₁ : τ.1 x ≠ a := fun h => hxb (by rw [← hτ, ← h, τ.2.1])
      have hy₂ : τ.1 x ≠ b := fun h => hxa (τ.1.injective (h.trans hτ.symm))
      have hyx : τ.1 x ≠ x := τ.2.2 x
      have hσa : σ.1 a = x := by
        simp [hσ, LegPairing.coe_congr, Equiv.swap_apply_of_ne_of_ne hab hxa.symm,
          hτ]
      have hσb : σ.1 b = τ.1 x := by
        simp [hσ, LegPairing.coe_congr,
          Equiv.swap_apply_of_ne_of_ne hy₂ hyx]
      have hrest : ∀ p : LeggedPort V (J ⊕ L), p ≠ .inr (.inl a) → p ≠ .inr (.inl b) →
          p ≠ .inr (.inl x) → p ≠ .inr (.inl (τ.1 x)) →
          legGluing τ.1 p = legGluing σ.1 p := by
        rintro (q | j | l) h₁ h₂ h₃ h₄ <;> try rfl
        simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq] at h₁ h₂ h₃ h₄
        have e₁ : τ.1 j ≠ b := fun h => h₁ (τ.1.injective (h.trans hτ.symm))
        have e₂ : τ.1 j ≠ x := fun h => h₄ (by rw [← h, τ.2.1])
        simp [legGluing, hσ, LegPairing.coe_congr,
          Equiv.swap_apply_of_ne_of_ne h₂ h₃, Equiv.swap_apply_of_ne_of_ne e₁ e₂]
      have hlg : ∀ (ρ : Equiv.Perm J) (j : J),
          legGluing (V := V) (L := L) ρ (.inr (.inl j)) = .inr (.inl (ρ j)) := fun _ _ => rfl
      have hcount : numJoinCircles G τ.1 = numJoinCircles G σ.1 + 1 :=
        numCircles_shortCircle G.mate_mate (legGluing_involutive σ.2.1) (legGluing_involutive τ.2.1)
          hG (by rw [hlg, hσa]) (by rw [hlg, hσb]) (by rw [hlg, hτ]) (by rw [hlg]) hrest
          (by simp [hab]) (by simp [hxa]) (by simp [hxb]) (by simp [hy₁]) (by simp [hy₂])
      have hgraph : joinLegs G σ.1 σ.2.1 σ.2.2 = joinLegs G τ.1 τ.2.1 τ.2.2 :=
        eq_of_mate fun p => joinLegs_mate_eq G σ.1 σ.2.1 σ.2.2
          (mk_eq_of_mk_eq_shortCircle (legGluing_involutive τ.2.1) hG (by rw [hlg, hσa])
            (by rw [hlg, hσb]) (by rw [hlg, hτ]) (by rw [hlg]) hrest
            (mk_joinLegs_mate G τ.1 τ.2.1 τ.2.2 p))
          ((joinLegs G τ.1 τ.2.1 τ.2.2).mate_ne p)
      rw [if_neg hxb, one_smul, hgraph, hcount, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.sum_smul]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨b, hab.symm⟩ : {x : J // x ≠ a})), if_pos rfl,
    Finset.sum_congr (g := fun _ => (1 : R)) rfl fun x hx => if_neg fun h =>
      Finset.ne_of_mem_erase hx (Subtype.ext h),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, nsmul_one]
  congr 2

omit [Fintype J] [Fintype L] [Fintype V] in
/-- Two legs at one vertex are exchanged by reversing that vertex. -/
theorem rewire_atVertex_eq_mapLegs [DecidableEq V] [DecidableEq J] {a b : J} {v : V} {i j : Fin 3}
    (ha : G.mate (.inr (.inl a)) = .inl (v, i)) (hb : G.mate (.inr (.inl b)) = .inl (v, j)) :
    G.rewire (atVertex v (Equiv.swap i j)) =
      G.mapLegs ((Equiv.swap a b).sumCongr (Equiv.refl L)) := by
  classical
  set A : LeggedPort V (J ⊕ L) := .inl (v, i) with hA
  set B : LeggedPort V (J ⊕ L) := .inl (v, j)
  set a' : LeggedPort V (J ⊕ L) := .inr (.inl a)
  set b' : LeggedPort V (J ⊕ L) := .inr (.inl b)
  have hA' : G.mate A = a' := by rw [← ha, G.mate_mate]
  have hB' : G.mate B = b' := by rw [← hb, G.mate_mate]
  have hg : (atVertex v (Equiv.swap i j)).sumCongr (Equiv.refl (J ⊕ L)) = Equiv.swap A B := by
    refine Equiv.ext ?_
    rintro (⟨w, k⟩ | l)
    · by_cases hw : w = v
      · subst hw
        by_cases hi : k = i
        · subst hi; simp [atVertex, A, B]
        by_cases hj : k = j
        · subst hj; simp [atVertex, A, B]
        simp [atVertex, A, B, Equiv.swap_apply_of_ne_of_ne hi hj,
          Equiv.swap_apply_of_ne_of_ne, hi, hj]
      · simp [atVertex, A, B, hw, Equiv.swap_apply_of_ne_of_ne]
    · simp [A, B, Equiv.swap_apply_of_ne_of_ne]
  have hh : (Equiv.refl (V × Fin 3)).sumCongr ((Equiv.swap a b).sumCongr (Equiv.refl L)) =
      Equiv.swap a' b' := by
    refine Equiv.ext ?_
    rintro (q | l | l)
    · simp [a', b', Equiv.swap_apply_of_ne_of_ne]
    · by_cases h₁ : l = a
      · subst h₁; simp [a', b']
      by_cases h₂ : l = b
      · subst h₂; simp [a', b']
      simp [a', b', Equiv.swap_apply_of_ne_of_ne, h₁, h₂]
    · simp [a', b', Equiv.swap_apply_of_ne_of_ne]
  refine eq_of_mate fun p => ?_
  show (G.map ((atVertex v (Equiv.swap i j)).sumCongr (Equiv.refl (J ⊕ L)))).mate p =
    (G.map ((Equiv.refl (V × Fin 3)).sumCongr ((Equiv.swap a b).sumCongr (Equiv.refl L)))).mate p
  have h₁ : ∀ z, G.mate (Equiv.swap A B z) = Equiv.swap a' b' (G.mate z) := fun z => by
    rw [← hA', ← hB', G.mate.injective.swap_apply]
  have h₂ : ∀ z, G.mate (Equiv.swap a' b' z) = Equiv.swap A B (G.mate z) := fun z => by
    rw [← ha, ← hb, G.mate.injective.swap_apply]
  rw [map_mate_apply, map_mate_apply, hg, hh, Equiv.symm_swap, Equiv.symm_swap, h₁, h₂]
  rcases G.mate p with q | l <;> simp only [A, B, a', b', Equiv.swap_apply_def] <;> grind

end LeggedGraph

namespace LeggedGraph

variable {R : Type} [CommRing R] [Algebra ℚ R] {J L V : Type} [Fintype J] [Fintype L] [Fintype V]
  (G : LeggedGraph V (J ⊕ L))

/-- Two legs to be joined at one vertex make the sum over all pairings vanish. -/
theorem joinAllPairings_cls_of_mate_vertex (c : R) {a b : J} (hab : a ≠ b) {v : V} {i j : Fin 3}
    (ha : G.mate (.inr (.inl a)) = .inl (v, i)) (hb : G.mate (.inr (.inl b)) = .inl (v, j)) :
    joinAllPairings R J L c (cls R G) = 0 := by
  classical
  have hij : i ≠ j := fun h => hab (Sum.inl.inj (Sum.inr.inj (G.mate.injective
    (ha.trans (h ▸ hb.symm)))))
  have h := congrArg (joinAllPairings R J L c)
    (cls_atVertex (R := R) G v (Equiv.swap i j))
  rw [rewire_atVertex_eq_mapLegs G ha hb, ← mapLegsCls_cls, joinAllPairings_mapLegsCls,
    mapLegsCls_refl, Equiv.Perm.sign_swap hij, map_smul] at h
  have hu : IsUnit (algebraMap ℚ R 2) := (IsUnit.mk0 _ two_ne_zero).map _
  refine (hu.smul_eq_zero).1 ?_
  rw [map_ofNat, two_smul]
  nth_rewrite 1 [h]
  simp

/-- Le, Murakami and Ohtsuki's Lemma 3.4: with a circle counting as `-2n`, joining `2n + 2` legs
by all pairings gives an element of `D_{>n}`. -/
theorem ofLegged_joinAllPairings_mem (n : ℕ) (hJ : Fintype.card J = 2 * n + 2)
    (u : LeggedSpace R (J ⊕ Empty)) :
    TrivalentSpace.ofLegged (joinAllPairings R J Empty (-(2 * n : R)) u) ∈ degreeGTIdeal R n := by
  classical
  suffices h : (TrivalentSpace.ofLegged ∘ₗ joinAllPairings R J Empty (-(2 * n : R))) u ∈
      (degreeGTIdeal R n).restrictScalars R from h
  refine (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun
    (f := Submodule.mkQ _ ∘ₗ TrivalentSpace.ofLegged ∘ₗ joinAllPairings R J Empty (-(2 * n : R)))
    (g := 0) (hom_ext fun k G => ?_) u)
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  rw [LinearMap.comp_apply, Submodule.restrictScalars_mem]
  by_cases hleg : ∃ a b : J, G.mate (.inr (.inl a)) = .inr (.inl b)
  · obtain ⟨a, b, hG⟩ := hleg
    rw [joinAllPairings_cls_of_mate_leg G _ hG, hJ, Nat.add_sub_cancel, Nat.cast_mul,
      Nat.cast_ofNat, neg_add_cancel, zero_smul, map_zero]
    exact zero_mem _
  have hv : ∀ a : J, ∃ q, G.mate (.inr (.inl a)) = .inl q := fun a => by
    rcases h : G.mate (.inr (.inl a)) with q | b | l
    · exact ⟨q, rfl⟩
    · exact absurd ⟨a, b, h⟩ hleg
    · exact l.elim
  choose q hq using hv
  by_cases hshare : ∃ a b : J, a ≠ b ∧ (q a).1 = (q b).1
  · obtain ⟨a, b, hab, h⟩ := hshare
    rw [joinAllPairings_cls_of_mate_vertex G _ hab (hq a) (j := (q b).2)
      (by rw [hq b, h]), map_zero]
    exact zero_mem _
  have hinj : Function.Injective fun a => (q a).1 := fun a b h => by
    by_contra hne
    exact hshare ⟨a, b, hne, h⟩
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [hJ] at hcard
  rw [joinAllPairings_apply, map_sum]
  refine sum_mem fun σ _ => ?_
  rw [joinLegsCls_cls, joinValue, map_smul]
  refine Submodule.smul_of_tower_mem _ _ 
    (Ideal.subset_span ⟨(joinLegs G σ.1 σ.2.1 σ.2.2).toDiagram, ?_, ?_⟩)
  · rw [TrivalentSpace.degree_toDiagram]
    omega
  · rw [cls, TrivalentSpace.ofLegged, weaken_mk]

end LeggedGraph

end Canon.FiniteType
