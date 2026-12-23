import Canon.Lemmas.FurtherNotions.FilteredAlgebras.SiftedNerve
import Canon.Lemmas.FurtherNotions.GluedExcision.ZigzagCofinal
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Order.Fin.Tuple

/-!
# Systems of disjoint intervals

The systems of disjoint intervals in increasing order that lie in given intervals are ordered by
inclusion.  If the given intervals increase weakly, the nerve of this ordered set is weakly
contractible: when the last interval is forgotten, the intervals that can be added to a given system
form a directed set, so Quillen's Theorem A applies.

## Main definitions

* `PointedMorita.HasContractibleNerve`: ordered sets with a weakly contractible nerve.
* `PointedMorita.IsDisjointSystem`: disjoint intervals in increasing order.

## Main results

* `PointedMorita.hasContractibleNerve_disjointSystems`
-/

universe u

open CategoryTheory HigherCat

namespace PointedMorita

/-- The nerve of an ordered set is weakly contractible. -/
def HasContractibleNerve (P : Type u) [Preorder P] : Prop :=
  IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve P))

namespace HasContractibleNerve

variable {A B : Type u} [Preorder A] [Preorder B]

/-- **Quillen's Theorem A for ordered sets.** Let `f` be a monotone map such that for every `b` the
set of the `a` with `b ≤ f a` has a weakly contractible nerve.  Then the source has one if the
target has one. -/
theorem of_monotone {f : A → B} (hf : Monotone f) (h : ∀ b, HasContractibleNerve {a // b ≤ f a})
    (hB : HasContractibleNerve B) : HasContractibleNerve A := by
  have h' : IsWeakEquivalence (nerveMap hf.functor) := by
    refine FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal
      (FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence _ fun b => ?_)
    let F : StructuredArrow b hf.functor ⥤ {a // b ≤ f a} :=
      { obj := fun X => ⟨X.right, leOfHom X.hom⟩
        map := fun g => homOfLE (leOfHom g.right) }
    have : F.Faithful := ⟨fun _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
    have : F.Full := ⟨fun g => ⟨StructuredArrow.homMk (homOfLE (leOfHom g)) (Subsingleton.elim _ _),
      Subsingleton.elim _ _⟩⟩
    have : F.EssSurj := ⟨fun a => ⟨StructuredArrow.mk (Y := a.1) (homOfLE a.2), ⟨Iso.refl _⟩⟩⟩
    have : F.IsEquivalence := { }
    exact FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence F.asEquivalence (h b)
  have := h'.comp hB
  rwa [SSet.stdSimplex.isTerminalObj₀.comp_from] at this

/-- Ordered sets joined by a Galois connection have weakly contractible nerves together. -/
theorem of_galoisConnection {l : A → B} {r : B → A} (gc : GaloisConnection l r)
    (hA : HasContractibleNerve A) : HasContractibleNerve B := by
  have := (isWeakEquivalence_nerveMap_of_rightAdjoint gc.adjunction).comp hA
  rwa [SSet.stdSimplex.isTerminalObj₀.comp_from] at this

/-- The product of two ordered sets with weakly contractible nerves has one. -/
theorem prod (hA : HasContractibleNerve A) (hB : HasContractibleNerve B) :
    HasContractibleNerve (A × B) :=
  of_monotone monotone_fst (fun a => of_galoisConnection
    (l := fun b : B => (⟨(a, b), le_rfl⟩ : {p : A × B // a ≤ p.1})) (r := fun p => p.1.2)
      (fun _ p => ⟨fun h => h.2, fun h => ⟨p.2, h⟩⟩) hB) hA

/-- A finite product of ordered sets with weakly contractible nerves has one. -/
theorem pi {n : ℕ} {P : Fin n → Type u} [∀ d, Preorder (P d)]
    (h : ∀ d, HasContractibleNerve (P d)) : HasContractibleNerve (∀ d, P d) := by
  induction n with
  | zero =>
    exact FurtherNotions.GluedExcision.isWeakEquivalence_nerve_of_zigzag (K := ∀ d, P d) monotone_id
      (k := fun d => Fin.elim0 d) (.inl fun a => ⟨le_rfl, fun j => Fin.elim0 j⟩)
  | succ n ih =>
    exact of_galoisConnection (Fin.consOrderIso P).to_galoisConnection
      ((h 0).prod (ih fun d => h _))

end HasContractibleNerve

variable {L : Type u} [LinearOrder L] {m : ℕ}

/-- The pairs `S j` of a left and a right end are disjoint open intervals in increasing order.  The
order on such pairs, by inclusion, is that of the product with the dual order on left ends. -/
def IsDisjointSystem (S : Fin m → Lᵒᵈ × L) : Prop :=
  (∀ j, (S j).1.ofDual < (S j).2) ∧ ∀ j k, j < k → (S j).2 ≤ (S k).1.ofDual

/-- The left ends of disjoint intervals in increasing order increase. -/
theorem IsDisjointSystem.monotone_left {S : Fin m → Lᵒᵈ × L} (h : IsDisjointSystem S) :
    Monotone fun j => (S j).1.ofDual :=
  monotone_iff_forall_lt.2 fun j k hjk => (h.1 j).le.trans (h.2 j k hjk)

/-- The right ends of disjoint intervals in increasing order increase. -/
theorem IsDisjointSystem.monotone_right {S : Fin m → Lᵒᵈ × L} (h : IsDisjointSystem S) :
    Monotone fun j => (S j).2 :=
  monotone_iff_forall_lt.2 fun j k hjk => (h.2 j k hjk).trans (h.1 k).le

/-- The intervals inside `V`, with right end below `c`, that can be added to the system `T`. -/
abbrev NextInterval (T : Fin m → Lᵒᵈ × L) (V : Lᵒᵈ × L) (c : WithTop L) : Type u :=
  {U : Lᵒᵈ × L // U ≤ V ∧ U.2 < c ∧ U.1.ofDual < U.2 ∧ ∀ j, (T j).2 ≤ U.1.ofDual}

/-- The intervals that can be added to a system form a directed set. -/
theorem hasContractibleNerve_nextInterval [DenselyOrdered L] {T : Fin m → Lᵒᵈ × L} {V : Lᵒᵈ × L}
    {c : WithTop L} (hV : V.1.ofDual < V.2) (hc : V.1.ofDual < c)
    (hT : ∀ j, (T j).2 < V.2 ∧ (T j).2 < c) : HasContractibleNerve (NextInterval T V c) := by
  have : Nonempty (NextInterval T V c) := by
    let e : Option (Fin m) → L := fun i => i.elim V.1.ofDual fun j => (T j).2
    obtain ⟨i, hi⟩ := Finite.exists_max e
    have hi' : e i < V.2 ∧ e i < c := by
      cases i with
      | none => exact ⟨hV, hc⟩
      | some j => exact hT j
    obtain ⟨d, hd, hdb, hdc⟩ : ∃ d, e i < d ∧ d ≤ V.2 ∧ d ≤ c := by
      induction c using WithTop.recTopCoe with
      | top => exact ⟨V.2, hi'.1, le_rfl, le_top⟩
      | coe c => exact ⟨min V.2 c, lt_min hi'.1 (WithTop.coe_lt_coe.1 hi'.2), min_le_left _ _,
          WithTop.coe_le_coe.2 (min_le_right _ _)⟩
    obtain ⟨y, hy, hyd⟩ := exists_between hd
    exact ⟨(OrderDual.toDual (e i), y), ⟨hi none, hyd.le.trans hdb⟩,
      (WithTop.coe_lt_coe.2 hyd).trans_le hdc, hy, fun j => hi (some j)⟩
  have : IsDirectedOrder (NextInterval T V c) := ⟨fun U W => ⟨⟨U.1 ⊔ W.1,
    sup_le U.2.1 W.2.1, by
      rcases le_total U.1.2 W.1.2 with h | h
      · exact (congrArg _ (max_eq_right h)).trans_lt W.2.2.1
      · exact (congrArg _ (max_eq_left h)).trans_lt U.2.2.1,
    (min_le_left _ _).trans_lt (U.2.2.2.1.trans_le (le_max_left _ _)),
    fun j => le_min (U.2.2.2.2 j) (W.2.2.2.2 j)⟩,
    (le_sup_left : U.1 ≤ U.1 ⊔ W.1), (le_sup_right : W.1 ≤ U.1 ⊔ W.1)⟩⟩
  exact FurtherNotions.isWeakEquivalence_nerve_of_isFiltered _

/-- The systems of disjoint intervals inside given intervals whose ends increase weakly, with right
ends below `c`, form an ordered set with a weakly contractible nerve. -/
theorem hasContractibleNerve_below [DenselyOrdered L] {R : Fin m → Lᵒᵈ × L}
    (h₁ : Monotone fun j => (R j).1.ofDual) (h₂ : Monotone fun j => (R j).2)
    (hR : ∀ j, (R j).1.ofDual < (R j).2) {c : WithTop L} (hc : ∀ j, (R j).1.ofDual < c) :
    HasContractibleNerve {S // IsDisjointSystem S ∧ S ≤ R ∧ ∀ j, (S j).2 < c} := by
  induction m generalizing c with
  | zero =>
    exact FurtherNotions.GluedExcision.isWeakEquivalence_nerve_of_zigzag monotone_id
      (k := ⟨fun j => j.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩, fun j => j.elim0,
        fun j => j.elim0⟩) (.inl fun a => ⟨le_rfl, fun j => j.elim0⟩)
  | succ m ih =>
    let c' : WithTop L := min (R (Fin.last m)).2 c
    have hlast : (R (Fin.last m)).1.ofDual < c' := lt_min (WithTop.coe_lt_coe.2 (hR _)) (hc _)
    let A := {S // IsDisjointSystem S ∧ S ≤ R ∧ ∀ j, (S j).2 < c}
    let B := {T : Fin m → Lᵒᵈ × L // IsDisjointSystem T ∧ T ≤ Fin.init R ∧ ∀ j, (T j).2 < c'}
    have hS (S : A) (j : Fin m) : ((S.1 j.castSucc).2 : WithTop L) < c' := by
      have h : (S.1 j.castSucc).2 < (S.1 (Fin.last m)).2 :=
        (S.2.1.2 _ _ (Fin.castSucc_lt_last j)).trans_lt (S.2.1.1 _)
      exact lt_min (WithTop.coe_lt_coe.2 (h.trans_le (S.2.2.1 _).2))
        ((WithTop.coe_lt_coe.2 h).trans (S.2.2.2 _))
    let f : A → B := fun S => ⟨Fin.init S.1,
      ⟨fun j => S.2.1.1 _, fun j k h => S.2.1.2 _ _ (Fin.castSucc_lt_castSucc_iff.2 h)⟩,
      fun j => S.2.2.1 _, hS S⟩
    refine .of_monotone (f := f) (fun S S' h j => h _) (fun T => ?_)
      (ih (fun j k h => h₁ (Fin.castSucc_le_castSucc_iff.2 h))
        (fun j k h => h₂ (Fin.castSucc_le_castSucc_iff.2 h)) (fun j => hR _)
        fun j => (WithTop.coe_le_coe.2 (h₁ (Fin.le_last _))).trans_lt hlast)
    let N := NextInterval T.1 (R (Fin.last m)) c
    let w (U : N) : Fin (m + 1) → Lᵒᵈ × L := Fin.snoc T.1 U.1
    have w₁ (U : N) (j : Fin m) : w U j.castSucc = T.1 j := Fin.snoc_castSucc ..
    have w₂ (U : N) : w U (Fin.last m) = U.1 := Fin.snoc_last ..
    let v : N → {S // T ≤ f S} := fun U => ⟨⟨w U, by
        refine ⟨⟨Fin.forall_fin_succ'.2 ⟨fun j => ?_, ?_⟩, Fin.forall_fin_succ'.2
          ⟨fun j => Fin.forall_fin_succ'.2 ⟨fun k h => ?_, fun _ => ?_⟩,
            fun k h => absurd h (Fin.le_last k).not_gt⟩⟩, Fin.forall_fin_succ'.2
              ⟨fun j => (w₁ U j).le.trans (T.2.2.1 j), (w₂ U).le.trans U.2.1⟩,
                Fin.forall_fin_succ'.2 ⟨fun j => ?_, ?_⟩⟩
        · rw [w₁]
          exact T.2.1.1 j
        · rw [w₂]
          exact U.2.2.2.1
        · rw [w₁, w₁]
          exact T.2.1.2 j k (Fin.castSucc_lt_castSucc_iff.1 h)
        · rw [w₁, w₂]
          exact U.2.2.2.2 j
        · rw [w₁]
          exact (T.2.2.2 j).trans_le (min_le_right _ _)
        · rw [w₂]
          exact U.2.2.1⟩, fun j => (w₁ U j).ge⟩
    exact .of_galoisConnection (l := v) (r := fun S => ⟨S.1.1 (Fin.last m), S.1.2.2.1 _,
      S.1.2.2.2 _, S.1.2.1.1 _, fun j =>
        (S.2 j).2.trans (S.1.2.1.2 _ _ (Fin.castSucc_lt_last j))⟩)
      (fun U S => ⟨fun h => (w₂ U).ge.trans (h (Fin.last m)), fun h => Fin.forall_fin_succ'.2
        ⟨fun j => (w₁ U j).le.trans (S.2 j), (w₂ U).le.trans h⟩⟩)
      (hasContractibleNerve_nextInterval (hR _) (hc _) fun j =>
        ⟨WithTop.coe_lt_coe.1 ((T.2.2.2 j).trans_le (min_le_left _ _)),
          (T.2.2.2 j).trans_le (min_le_right _ _)⟩)

/-- The systems of disjoint intervals inside given intervals whose ends increase weakly form an
ordered set with a weakly contractible nerve. -/
theorem hasContractibleNerve_disjointSystems [DenselyOrdered L] {R : Fin m → Lᵒᵈ × L}
    (h₁ : Monotone fun j => (R j).1.ofDual) (h₂ : Monotone fun j => (R j).2)
    (hR : ∀ j, (R j).1.ofDual < (R j).2) :
    HasContractibleNerve {S // IsDisjointSystem S ∧ S ≤ R} :=
  .of_galoisConnection (l := fun S => ⟨S.1, S.2.1, S.2.2.1⟩)
    (r := fun S => ⟨S.1, S.2.1, S.2.2, fun _ => WithTop.coe_lt_top _⟩) (fun _ _ => Iff.rfl)
    (hasContractibleNerve_below h₁ h₂ hR fun _ => WithTop.coe_lt_top _)

end PointedMorita
