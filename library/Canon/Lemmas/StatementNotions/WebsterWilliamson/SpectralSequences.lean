import Canon.Algebra.Homology.SpectralSequence.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Spectral sequences with few columns

The differentials of a spectral sequence with finitely many columns vanish on the late pages. Terms
that do not change any more are their own limit. Finite filtrations with few steps.

## Main results

* `WebsterWilliamson.SpectralSequence.exists_limit_iff`: the limit of terms that do not change any
  more.
* `WebsterWilliamson.SpectralSequence.exists_filtration`: a filtration with two steps.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.SpectralSequence

variable {A : Type*} [Category* A] [Abelian A]

/-- If the differentials from and to the term `i` vanish from the page `s` on, then the limit of the
terms is the term on this page. -/
theorem exists_limit_iff {r₀ : ℤ} {E : CohomologicalSpectralSequence A r₀} {i : ℤ × ℤ} {s : ℤ}
    (hs : r₀ ≤ s) (h : ∀ (r : ℤ) (hr : s ≤ r) (j : ℤ × ℤ), (E.page r).d j i = 0)
    (h' : ∀ (r : ℤ) (hr : s ≤ r) (j : ℤ × ℤ), (E.page r).d i j = 0) {G : ℕᵒᵖ ⥤ A}
    (hG : G = Functor.ofOpSequence (X := fun m ↦ (E.page (s + m)).X i) fun m ↦
      (E.pageXIsoOfEq i (s + (m + 1 : ℕ)) (s + m + 1)).hom ≫
        E.edgeMono (by lia) i (h (s + m) (by lia) _)) (L : A) :
    (∃ _ : HasLimit G, Nonempty (limit G ≅ L)) ↔ Nonempty ((E.page s).X i ≅ L) := by
  have hc : G.IsEventuallyConstantTo (op 0) := by
    subst hG
    rintro ⟨n⟩ g
    induction n with
    | zero =>
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      infer_instance
    | succ n ih =>
      obtain rfl : g = (homOfLE (n.le_add_right 1)).op ≫ (homOfLE n.zero_le).op :=
        Subsingleton.elim _ _
      rw [Functor.map_comp]
      refine IsIso.comp_isIso' ?_ (ih _)
      have := (E.page (s + n)).isIso_iCycles i _ rfl (h' (s + n) (by lia) _)
      have : IsIso (E.edgeMono (by lia) i (h (s + n) (by lia) _)) := by
        rw [SpectralSequence.edgeMono]
        infer_instance
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact @IsIso.comp_isIso _ _ _ _ _ (E.pageXIsoOfEq i (s + (n + 1 : ℕ)) (s + n + 1)).hom _
        inferInstance this
  have := hc.hasLimit
  have e : limit G ≅ (E.page s).X i :=
    (limit.isLimit _).conePointUniqueUpToIso hc.isLimitCone ≪≫
      eqToIso (by subst hG; rfl) ≪≫ E.pageXIsoOfEq i (s + (0 : ℕ)) s
  exact ⟨fun ⟨_, ⟨i⟩⟩ ↦ ⟨e.symm ≪≫ i⟩, fun ⟨i⟩ ↦ ⟨this, ⟨e ≪≫ i⟩⟩⟩

/-- A term that is zero stays zero. -/
theorem isZero_page {r₀ : ℤ} (E : CohomologicalSpectralSequence A r₀) {i : ℤ × ℤ} {s : ℤ}
    (hs : r₀ ≤ s) (h : IsZero ((E.page s).X i)) (r : ℤ) (hr : s ≤ r) :
    IsZero ((E.page r).X i) := by
  induction r, hr using Int.leInduction with
  | base => exact h
  | succ r hr ih =>
    exact (((E.page r).sc i).isZero_homology_of_isZero_X₂ ih).of_iso (E.iso r (r + 1) i).symm

/-- The differentials of a spectral sequence with `m` columns vanish from the page `m` on. -/
theorem d_eq_zero (E : CohomologicalSpectralSequence A 1) {p m : ℤ}
    (h : ∀ i, i.1 < p ∨ p + m ≤ i.1 → IsZero ((E.page 1).X i)) {r : ℤ} (hr : 1 ≤ r) (hm : m ≤ r)
    (i j : ℤ × ℤ) : (E.page r).d i j = 0 := by
  by_cases hj : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j
  · obtain rfl := hj
    by_cases hi : i.1 < p
    · exact (isZero_page E le_rfl (h i (.inl hi)) r hr).eq_of_src _ _
    · exact (isZero_page E le_rfl (h _ (.inr (by dsimp; lia))) r hr).eq_of_tgt _ _
  · exact (E.page r).shape _ _ hj

variable {B : A}

theorem eq_of_isZero_cokernel {U V : Subobject B} (h : U ≤ V)
    (h' : IsZero (cokernel (U.ofLE V h))) : U = V := by
  have : Epi (U.ofLE V h) := Preadditive.epi_of_isZero_cokernel _ h'
  have : IsIso (U.ofLE V h) := isIso_of_mono_of_epi _
  exact le_antisymm h (Subobject.le_of_comm (inv (U.ofLE V h)) (by simp))

theorem isZero_cokernel_ofLE {U V : Subobject B} (h : U ≤ V) (h' : U = V) :
    IsZero (cokernel (U.ofLE V h)) := by
  subst h'
  rw [Subobject.ofLE_refl]
  exact isZero_cokernel_of_epi _

theorem nonempty_cokernel_iso_of_eq_bot {U V : Subobject B} (h : U ≤ V) (hU : U = ⊥) :
    Nonempty (cokernel (U.ofLE V h) ≅ (V : A)) := by
  subst hU
  rw [zero_of_source_iso_zero (Subobject.ofLE _ V h) Subobject.botCoeIsoZero]
  exact ⟨cokernelZeroIsoTarget⟩

theorem nonempty_cokernel_iso_of_eq_top {U V : Subobject B} (h : U ≤ V) (hV : V = ⊤) {C : A}
    (f : C ⟶ B) [Mono f] (hU : U = .mk f) : Nonempty (cokernel (U.ofLE V h) ≅ cokernel f) := by
  subst hV hU
  exact ⟨cokernel.mapIso _ _ (Subobject.underlyingIso f) (asIso (Subobject.arrow ⊤)) (by simp)⟩

/-- A decreasing filtration with the union everything and the intersection zero, whose only steps
are between `p` and `q`, is everything at `p` and zero at `q`. -/
theorem eq_top_and_eq_bot {F : ℤ → Subobject B} (hF : Antitone F) (h₁ : IsLUB (Set.range F) ⊤)
    (h₂ : IsGLB (Set.range F) ⊥) {p q : ℤ} (h : ∀ i, i < p ∨ q ≤ i → F (i + 1) = F i) :
    F p = ⊤ ∧ F q = ⊥ := by
  constructor
  · refine top_le_iff.1 (h₁.2 (Set.forall_mem_range.2 fun i ↦ ?_))
    obtain hi | hi := le_total p i
    · exact hF hi
    · induction p, hi using Int.leInduction with
      | base => exact le_rfl
      | succ p hp ih => exact (ih fun j hj ↦ h j (by lia)).trans (h p (.inl (lt_add_one p))).ge
  · refine le_bot_iff.1 (h₂.2 (Set.forall_mem_range.2 fun i ↦ ?_))
    obtain hi | hi := le_total i q
    · exact hF hi
    · induction i, hi using Int.leInduction with
      | base => exact le_rfl
      | succ i hi ih => exact ih.trans (h i (.inr hi)).ge

/-- A subobject gives a filtration with two steps. -/
theorem exists_filtration (U : Subobject B) (p : ℤ) : ∃ F : ℤ → Subobject B, Antitone F ∧ F p = ⊤ ∧
    F (p + 1) = U ∧ F (p + 2) = ⊥ ∧ ∀ i, i ≠ p → i ≠ p + 1 → F (i + 1) = F i := by
  refine ⟨fun i ↦ if i ≤ p then ⊤ else if i = p + 1 then U else ⊥, fun i j h ↦ ?_, if_pos le_rfl,
    by simp, (if_neg (by lia)).trans (if_neg (by lia)), fun i hi hi' ↦ ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | lia
  · dsimp only
    split_ifs <;> first | rfl | lia

end WebsterWilliamson.SpectralSequence
