import Canon.Lemmas.Checks.TangentialDerivations
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoChords
import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.RingTheory.GradedCompletionLogCongr

/-!
# Group-like series of horizontal chords are determined by their action

The chord between two strands `i` and `j` acts on the noncommutative formal series in `x_1, …, x_n`
by the tangential derivation of an infinitesimal braid, and the Drinfeld–Kohno Lie algebra acts
faithfully (Alekseev–Torossian, Proposition 3.3). So two group-like series in the chords with the
same action, degree by degree, have the same classes in the algebra of horizontal chord diagrams.

* `RefinedNotions.DrinfeldSeries.toChords_eq_zero_of_chordRep`: the action is faithful on the
  Drinfeld–Kohno Lie algebra.
* `RefinedNotions.DrinfeldSeries.mk_component_eq`: the statement on group-like series.
-/

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra FreeLieAlgebra KV

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RefinedNotions.DrinfeldSeries

variable {K : Type*} [Field K]

/-- Noncommutative polynomials are series. -/
theorem lift_gen_injective {X : Type*} :
    Function.Injective (FreeAlgebra.lift K (Ass.gen : X → Ass K X)) := by
  classical
  have h : ∀ (w : FreeMonoid X) (p : FreeAlgebra K X),
      Ass.coeff w.toList (FreeAlgebra.lift K (Ass.gen : X → Ass K X) p) =
        (FreeAlgebra.basisFreeMonoid K X).repr p w := by
    intro w p
    have e : (Ass.coeff w.toList).comp (FreeAlgebra.lift K (Ass.gen : X → Ass K X)).toLinearMap =
        (FreeAlgebra.basisFreeMonoid K X).coord w := by
      refine (FreeAlgebra.basisFreeMonoid K X).ext fun v => ?_
      have hv : FreeAlgebra.basisFreeMonoid K X v ∈ FreeAlgebra.gradedPart K X v.length := by
        rw [FreeAlgebra.gradedPart_eq_span_basis]
        exact Submodule.subset_span ⟨v, rfl, rfl⟩
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ass.coeff_eq_repr_component,
        Ass.component_lift_gen_of_mem hv, Module.Basis.coord_apply, Module.Basis.repr_self]
      split_ifs with hl
      · rw [Module.Basis.repr_self]
        rfl
      · rw [map_zero, Finsupp.zero_apply, Finsupp.single_apply, if_neg]
        rintro rfl
        exact hl rfl
    exact LinearMap.congr_fun e p
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine (FreeAlgebra.basisFreeMonoid K X).repr.injective (Finsupp.ext fun w => ?_)
  rw [← h, hp, map_zero, map_zero, Finsupp.zero_apply]

variable {n : ℕ}

/-- The class of a Lie polynomial in the chords is the value of its class in the Drinfeld–Kohno Lie
algebra. -/
theorem mk_toFreeAlgebra (ℓ : FreeLieAlgebra K (Chord n)) :
    HorizontalAlgebra.mk K n (toFreeAlgebra K (Chord n) ℓ) =
      toChords K n (DrinfeldKohnoLieAlgebra.mk K ℓ) := by
  refine Checks.Chords.free_induction K (P := fun ℓ =>
      HorizontalAlgebra.mk K n (toFreeAlgebra K (Chord n) ℓ) =
        toChords K n (DrinfeldKohnoLieAlgebra.mk K ℓ)) (fun c => ?_) (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb]) (fun c a ha => by simp only [map_smul, ha])
    (fun a b ha hb => ?_) ℓ
  · obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
    rw [toFreeAlgebra_of]
    exact (toChords_gen K i j h).symm
  · simp only [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, ha, hb]

/-- The relabelling of the strands from right to left. -/
theorem exists_rev :
    ∃ θ : DrinfeldKohnoLieAlgebra K n →ₗ⁅K⁆ DrinfeldKohnoLieAlgebra K n,
      Function.Injective θ ∧ ∀ (i j : Fin n) (h : i ≠ j),
        θ (gen K i j h) = gen K i.rev j.rev (Fin.rev_injective.ne h) := by
  have hne : ∀ {i j : Fin n}, i ≠ j → i.rev ≠ j.rev := fun h => Fin.rev_injective.ne h
  obtain ⟨θ, hθ⟩ := exists_lieHom K (fun i j : Fin n => genFamily K i.rev j.rev)
    (fun i j _ => genFamily_comm K _ _)
    (fun i j l m hij hlm hil him hjl hjm => lie_genFamily_of_disjoint K _ _ _ _ (hne hij)
      (hne hlm) (hne hil) (hne him) (hne hjl) (hne hjm))
    (fun i j l hij hil hjl => lie_genFamily_add K _ _ _ (hne hij) (hne hil) (hne hjl))
  have h1 : ∀ (i j : Fin n) (h : i ≠ j), θ (gen K i j h) = gen K i.rev j.rev (hne h) :=
    fun i j h => (hθ i j h).trans (genFamily_of_ne K (hne h))
  have h2 : θ.comp θ = LieHom.id := lieHom_ext K fun i j h => by
    rw [LieHom.comp_apply, h1, h1, LieHom.id_apply]
    congr 1 <;> exact Fin.rev_rev _
  exact ⟨θ, Function.LeftInverse.injective (g := θ) fun a => LieHom.congr_fun h2 a, h1⟩

variable [CharZero K]

/-- **The action is faithful**: an element of the Drinfeld–Kohno Lie algebra that acts on the
noncommutative formal series as zero is zero. -/
theorem toChords_eq_zero_of_chordRep {a : DrinfeldKohnoLieAlgebra K n}
    (h : chordRep 1 Fin.rev Fin.rev_injective (toChords K n a) = 0) : a = 0 := by
  obtain ⟨φ, hφ⟩ := Checks.Chords.exists_lieHom_tangentialDerivations K (n := n)
  obtain ⟨θ, hθ, hgen⟩ := exists_rev (K := K) (n := n)
  set ε := FreeAlgebra.lift K (Ass.gen : Fin n → Ass K (Fin n)) with hε
  have key : ∀ (a : DrinfeldKohnoLieAlgebra K n) (u : FreeLieAlgebra K (Fin n)),
      chordRep 1 Fin.rev Fin.rev_injective (toChords K n a) (ε (toFreeAlgebra K (Fin n) u)) =
        ε (toFreeAlgebra K (Fin n) ((φ (θ a)).1 u)) := by
    intro a
    have ha : a ∈ LieSubalgebra.lieSpan K (DrinfeldKohnoLieAlgebra K n)
        {x | ∃ i j, i ≠ j ∧ x = genFamily K i j} := by
      rw [lieSpan_genFamily]; exact LieSubalgebra.mem_top a
    induction ha using LieSubalgebra.lieSpan_induction with
    | mem a ha =>
      obtain ⟨i, j, hij, rfl⟩ := ha
      rw [genFamily_of_ne K hij, toChords_gen, chordRep_chord, one_smul, hgen i j hij]
      refine Checks.Chords.free_induction K (fun k => ?_) (by simp)
        (fun u v hu hv => by simp only [map_add, hu, hv])
        (fun c u hu => by simp only [map_smul, hu]) fun u v hu hv => ?_
      · rw [toFreeAlgebra_of, hε, FreeAlgebra.lift_ι_apply, tupleDer_gen, hφ, infBraid]
        split_ifs <;> simp_all [Ring.lie_def, toFreeAlgebra_of]
      · simp only [LieHom.map_lie, LieDerivation.apply_lie_eq_add, Ring.lie_def, map_sub, map_mul,
          map_add, tupleDer_mul, hu, hv]
        abel
    | zero => simp
    | add a b _ _ ha hb => intro u; simp [ha, hb]
    | smul c a _ ha => intro u; simp [ha]
    | lie a b _ _ ha hb =>
      intro u
      simp only [LieHom.map_lie, LieSubalgebra.coe_bracket, LieDerivation.commutator_apply,
        Ring.lie_def, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, ha, hb]
  have h0 : φ (θ a) = 0 := Subtype.ext (LieDerivation.ext fun u =>
    (toFreeAlgebra_injective (K := K)) (lift_gen_injective (by
      rw [← hε, ← key, h]
      simp)))
  have h1 : θ a = 0 :=
    Checks.Chords.injective_tangentialDerivations φ hφ (h0.trans (map_zero φ).symm)
  exact hθ (h1.trans (map_zero θ).symm)

/-- Two group-like series in the chords with the same action on the noncommutative formal series,
degree by degree, have the same terms in the algebra of horizontal chord diagrams. -/
theorem mk_component_eq {G H : Ass K (Chord n)} (hG : Associator.IsGroupLike G)
    (hH : Associator.IsGroupLike H)
    (h : ∀ d, chordRep 1 Fin.rev Fin.rev_injective (HorizontalAlgebra.mk K n
        (GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d G)) =
      chordRep 1 Fin.rev Fin.rev_injective (HorizontalAlgebra.mk K n
        (GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d H))) (d : ℕ) :
    HorizontalAlgebra.mk K n
        (GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d G) =
      HorizontalAlgebra.mk K n
        (GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d H) := by
  have hker : ∀ {B : Type _} [Ring B] [Algebra K B] (f : FreeAlgebra K (Chord n) →ₐ[K] B),
      (∀ d, GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d
          (GradedCompletion.log G) -
        GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d
          (GradedCompletion.log H) ∈ LinearMap.ker f.toLinearMap) ↔
      ∀ d, GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d G -
        GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d H ∈
          LinearMap.ker f.toLinearMap := by
    intro B _ _ f
    have e := fun k => GradedCompletion.forall_component_log_sub_mem_iff
      (N := LinearMap.ker f.toLinearMap)
      (fun y x hx => by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hx ⊢
        rw [map_mul, hx, mul_zero])
      (fun y x hx => by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hx ⊢
        rw [map_mul, hx, zero_mul]) hG.component_zero hH.component_zero (k := k)
    exact ⟨fun h d => (e d).1 (fun i _ => h i) d le_rfl,
      fun h d => (e d).2 (fun i _ => h i) d le_rfl⟩
  have h1 := (hker (B := Module.End K (Ass K (Fin n)))
    ((chordRep 1 Fin.rev Fin.rev_injective).comp (HorizontalAlgebra.mk K n))).2
    fun d => by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact h d
  have h2 := (hker (HorizontalAlgebra.mk K n)).1 (fun d => ?_) d
  · rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h2
  · obtain ⟨a, ha⟩ : GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d
        (GradedCompletion.log G) -
        GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d
          (GradedCompletion.log H) ∈ (toFreeAlgebra K (Chord n)).range := by
      have hl : ∀ {F : Ass K (Chord n)}, Associator.IsGroupLike F →
          GradedCompletion.component (FreeAlgebra.gradedPart K (Chord n)) d
            (GradedCompletion.log F) ∈ (toFreeAlgebra K (Chord n)).range := fun hF => by
        have := mem_lie_iff.1 ((Ass.isGroupLike_iff_log_mem_lie _).1 hF).2 d
        rwa [← range_lift_ι_eq_lieSpan] at this
      exact LieSubalgebra.sub_mem _ (hl hG) (hl hH)
    have h3 := h1 d
    rw [← ha] at h3 ⊢
    rw [LinearMap.mem_ker] at h3 ⊢
    change HorizontalAlgebra.mk K n (toFreeAlgebra K (Chord n) a) = 0
    change chordRep 1 Fin.rev Fin.rev_injective
      (HorizontalAlgebra.mk K n (toFreeAlgebra K (Chord n) a)) = 0 at h3
    rw [mk_toFreeAlgebra] at h3 ⊢
    rw [toChords_eq_zero_of_chordRep h3, map_zero]

end RefinedNotions.DrinfeldSeries
