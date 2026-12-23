/-
Cosets on the flags of tuples in general position.
-/
import Canon.Lemmas.Ptolemy.DecorationIndependence
import Canon.Lemmas.Topology.TetrahedralGluing.Subdivision

/-!
# Cosets on the flags

Fix three cosets `Z 0`, `Z 1`, `Z 2`. The barycentre of an edge, a face or the whole of a
tetrahedron with four cosets in general position gets the translate of the first, second or third
of them by the shift of two of the cosets of that cell. This choice is equivariant, so it agrees
across faces, and for suitable `Z` the four cosets of every flag are in general position; then the
signed sum of their classes is the signed sum of the classes of the tetrahedra.

## Main results

* `Ptolemy.exists_flagCoset_translates`: suitable translates.
* `Ptolemy.flagCoset_vertexMap`: agreement across a face.
* `Ptolemy.sum_cosetClass_flagCoset`: the classes.
-/

noncomputable section

open Matrix Equiv

universe v

namespace Ptolemy

variable {n : ℕ} (Z : Fin 3 → Coset n) (q : Fin 4 → Coset n)

/-- The coset at a barycentre of the flag of an order of the labels. -/
def flagCoset (π : Perm (Fin 4)) : Fin 4 → Coset n :=
  ![q (π 0), pairShift (q (min (π 0) (π 1))) (q (max (π 0) (π 1))) • Z 0,
    pairShift (q ((π 3).succAbove 0)) (q ((π 3).succAbove 1)) • Z 1,
    pairShift (q 0) (q 1) • Z 2]

/-- The barycentres of an edge, a face and the tetrahedron have cosets in general position with
those at the vertices of their cells. -/
def AreFlagTranslates : Prop :=
  IsGeneralPosition ![q 0, q 1, q 2, q 3, pairShift (q 0) (q 1) • Z 2] ∧
    (∀ i : Fin 4, IsGeneralPosition ![q (i.succAbove 0), q (i.succAbove 1), q (i.succAbove 2),
      pairShift (q (i.succAbove 0)) (q (i.succAbove 1)) • Z 1, pairShift (q 0) (q 1) • Z 2]) ∧
    ∀ (i : Fin 4) (j : Fin 3), IsGeneralPosition ![q (i.succAbove (j.succAbove 0)),
      q (i.succAbove (j.succAbove 1)),
      pairShift (q (i.succAbove (j.succAbove 0))) (q (i.succAbove (j.succAbove 1))) • Z 0,
      pairShift (q (i.succAbove 0)) (q (i.succAbove 1)) • Z 1, pairShift (q 0) (q 1) • Z 2]

/-- Finitely many tuples in general position have common translates. -/
theorem exists_flagCoset_translates {τ : Type v} [Finite τ] (Q : τ → Fin 4 → Coset n)
    (hQ : ∀ t, IsGeneralPosition (Q t)) : ∃ Z, ∀ t, AreFlagTranslates Z (Q t) := by
  let eh : τ × Fin 4 × Fin 3 → SpecialLinearGroup (Fin n) ℂ := fun x =>
    pairShift (Q x.1 (x.2.1.succAbove (x.2.2.succAbove 0)))
      (Q x.1 (x.2.1.succAbove (x.2.2.succAbove 1)))
  let fh : τ × Fin 4 → SpecialLinearGroup (Fin n) ℂ := fun x =>
    pairShift (Q x.1 (x.2.succAbove 0)) (Q x.1 (x.2.succAbove 1))
  let th : τ → SpecialLinearGroup (Fin n) ℂ := fun t => pairShift (Q t 0) (Q t 1)
  obtain ⟨Z₁, hZ₁⟩ := exists_cone_translate (k := 1) eh
    (fun x => Q x.1 ∘ (x.2.1.succAbove ∘ x.2.2.succAbove))
    (fun x => (hQ x.1).comp (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective))
  obtain ⟨Z₂, hZ₂⟩ := exists_cone_translate (k := 2)
    (Sum.elim fh fun x : τ × Fin 4 × Fin 3 => fh (x.1, x.2.1))
    (Sum.elim (fun x => Q x.1 ∘ x.2.succAbove) fun x =>
      Fin.cons (eh x • Z₁) (Q x.1 ∘ (x.2.1.succAbove ∘ x.2.2.succAbove)))
    (by
      rintro (x | x)
      · exact (hQ x.1).comp Fin.succAbove_right_injective
      · exact hZ₁ x)
  obtain ⟨Z₃, hZ₃⟩ := exists_cone_translate (k := 3)
    (Sum.elim th (Sum.elim (fun x : τ × Fin 4 => th x.1) fun x : τ × Fin 4 × Fin 3 => th x.1))
    (Sum.elim Q (Sum.elim (fun x => Fin.cons (fh x • Z₂) (Q x.1 ∘ x.2.succAbove)) fun x =>
      Fin.cons (fh (x.1, x.2.1) • Z₂)
        (Fin.cons (eh x • Z₁) (Q x.1 ∘ (x.2.1.succAbove ∘ x.2.2.succAbove)))))
    (by
      rintro (t | x | x)
      · exact hQ t
      · exact hZ₂ (.inl x)
      · exact hZ₂ (.inr x))
  refine ⟨![Z₁, Z₂, Z₃], fun t => ⟨?_, fun i => ?_, fun i j => ?_⟩⟩
  · convert (hZ₃ (.inl t)).comp
      (show Function.Injective ![(1 : Fin 5), 2, 3, 4, 0] by decide) using 1
    funext l
    fin_cases l <;> rfl
  · convert (hZ₃ (.inr (.inl (t, i)))).comp
      (show Function.Injective ![(2 : Fin 5), 3, 4, 1, 0] by decide) using 1
    funext l
    fin_cases l <;> rfl
  · convert (hZ₃ (.inr (.inr (t, i, j)))).comp
      (show Function.Injective ![(3 : Fin 5), 4, 2, 1, 0] by decide) using 1
    funext l
    fin_cases l <;> rfl

variable {Z q}

/-- The order of the labels of a flag with last label `i`, then `j` and `l` in the rest. -/
def flagPerm (i : Fin 4) (j : Fin 3) (l : Fin 2) : Fin 4 → Fin 4 :=
  ![i.succAbove (j.succAbove l), i.succAbove (j.succAbove (1 - l)), i.succAbove j, i]

/-- The orders of the labels are the flags. -/
theorem exists_flagEquiv : ∃ e : Fin 4 × Fin 3 × Fin 2 ≃ Perm (Fin 4),
    ∀ x, (⇑(e x) : Fin 4 → Fin 4) = flagPerm x.1 x.2.1 x.2.2 := by
  have hb : ∀ x : Fin 4 × Fin 3 × Fin 2, Function.Bijective (flagPerm x.1 x.2.1 x.2.2) := by decide
  let P : Fin 4 × Fin 3 × Fin 2 → Perm (Fin 4) := fun x => Equiv.ofBijective _ (hb x)
  have hi : Function.Injective fun x : Fin 4 × Fin 3 × Fin 2 => flagPerm x.1 x.2.1 x.2.2 := by
    decide
  exact ⟨Equiv.ofBijective P ((Fintype.bijective_iff_injective_and_card P).2
    ⟨fun x y h => hi (congrArg (fun π : Perm (Fin 4) => (⇑π : Fin 4 → Fin 4)) h), by decide⟩),
    fun _ => rfl⟩

/-- The sign of a flag. -/
theorem sign_flagPerm (π : Perm (Fin 4)) (i : Fin 4) (j : Fin 3) (l : Fin 2)
    (h : flagPerm i j l = π) :
    (Perm.sign π : ℤ) = -((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) * (-1) ^ (l : ℕ)) := by
  revert π i j l
  decide

/-- The cosets of a flag in terms of its last three cells. -/
theorem flagCoset_flagPerm (π : Perm (Fin 4)) {i : Fin 4} {j : Fin 3} {l : Fin 2}
    (h : flagPerm i j l = π) : flagCoset Z q π = ![q (i.succAbove (j.succAbove l)),
      pairShift (q (i.succAbove (j.succAbove 0))) (q (i.succAbove (j.succAbove 1))) • Z 0,
      pairShift (q (i.succAbove 0)) (q (i.succAbove 1)) • Z 1, pairShift (q 0) (q 1) • Z 2] := by
  have hmm : ∀ (i : Fin 4) (j : Fin 3) (l : Fin 2),
      min (flagPerm i j l 0) (flagPerm i j l 1) = i.succAbove (j.succAbove 0) ∧
        max (flagPerm i j l 0) (flagPerm i j l 1) = i.succAbove (j.succAbove 1) := by decide
  obtain ⟨h1, h2⟩ := hmm i j l
  simp only [flagCoset, ← h]
  rw [h1, h2]
  rfl

/-- The cosets of every flag are in general position. -/
theorem AreFlagTranslates.isGeneralPosition (h : AreFlagTranslates Z q) (π : Perm (Fin 4)) :
    IsGeneralPosition (flagCoset Z q π) := by
  obtain ⟨e, he⟩ := exists_flagEquiv
  obtain ⟨⟨i, j, l⟩, rfl⟩ := e.surjective π
  rw [flagCoset_flagPerm _ (he _).symm]
  have hinj : ∀ l : Fin 2, Function.Injective ![(l.castLE (by omega) : Fin 5), 2, 3, 4] := by decide
  convert (h.2.2 i j).comp (hinj l) using 1
  funext k
  fin_cases k <;> fin_cases l <;> rfl

variable (Z)

/-- A relabelling that keeps the order on the cells of a flag below the tetrahedron keeps their
cosets. -/
theorem flagCoset_vertexMap {τ : Type v} {g : TetrahedralGluing τ} (hord : g.IsOrdered)
    (Q : τ → Fin 4 → Coset n) (hQ : ∀ t, IsGeneralPosition (Q t)) (f : τ × Fin 4)
    {a : SpecialLinearGroup (Fin n) ℂ}
    (ha : ∀ i, i ≠ f.2 → a • Q (g.partner f).1 (g.vertexMap f i) = Q f.1 i) {π : Perm (Fin 4)}
    (hπ : π 3 = f.2) {k : Fin 4} (hk : k ≠ 3) :
    a • flagCoset Z (Q (g.partner f).1) (g.vertexMap f * π) k = flagCoset Z (Q f.1) π k := by
  have hne : ∀ m : Fin 4, m ≠ 3 → π m ≠ f.2 := fun m hm e => hm (π.injective (e.trans hπ.symm))
  have hmono : ∀ b c, b ≠ f.2 → c ≠ f.2 →
      min (g.vertexMap f b) (g.vertexMap f c) = g.vertexMap f (min b c) ∧
        max (g.vertexMap f b) (g.vertexMap f c) = g.vertexMap f (max b c) := by
    intro b c hb hc
    rcases lt_trichotomy b c with h | rfl | h
    · have := hord f b c hb hc h
      simp [h.le, this.le]
    · simp
    · have := hord f c b hc hb h
      simp [h.le, this.le]
  have hpair : ∀ {i j : Fin 4}, i ≠ j → ∀ x : SpecialLinearGroup (Fin n) ℂ,
      pairShift (x • Q (g.partner f).1 i) (x • Q (g.partner f).1 j) =
        x * pairShift (Q (g.partner f).1 i) (Q (g.partner f).1 j) := fun {i j} hij x => by
    refine pairShift_smul ?_ x
    convert (hQ _).comp (show Function.Injective ![i, j] by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [eq_comm]) using 1
    funext l
    fin_cases l <;> rfl
  fin_cases k
  · exact ha _ (hne 0 (by decide))
  · show a • pairShift (Q _ (min (g.vertexMap f (π 0)) (g.vertexMap f (π 1))))
        (Q _ (max (g.vertexMap f (π 0)) (g.vertexMap f (π 1)))) • Z 0 = _
    obtain ⟨h1, h2⟩ := hmono _ _ (hne 0 (by decide)) (hne 1 (by decide))
    rw [h1, h2, ← mul_smul, ← hpair ((g.vertexMap f).injective.ne
      (ne_of_lt (min_lt_max.2 (π.injective.ne (by decide))))), ha, ha]
    · rfl
    · rcases max_choice (π 0) (π 1) with e | e <;> rw [e]
      exacts [hne 0 (by decide), hne 1 (by decide)]
    · rcases min_choice (π 0) (π 1) with e | e <;> rw [e]
      exacts [hne 0 (by decide), hne 1 (by decide)]
  · show a • pairShift (Q _ ((g.vertexMap f (π 3)).succAbove 0))
        (Q _ ((g.vertexMap f (π 3)).succAbove 1)) • Z 1 = _
    rw [hπ, g.vertexMap_self, ← vertexMap_succAbove g hord f 0, ← vertexMap_succAbove g hord f 1,
      ← mul_smul, ← hpair ((g.vertexMap f).injective.ne
        (Fin.succAbove_right_injective.ne (by decide))),
      ha _ (Fin.succAbove_ne _ _), ha _ (Fin.succAbove_ne _ _), ← hπ]
    rfl
  · exact absurd rfl hk

/-- The part of a face in the classes of the flags. -/
def faceCone (r : Fin 3 → Coset n) : ExtendedBloch.PreBlochGroup :=
  faceClass r (fun j => pairShift (r (j.succAbove 0)) (r (j.succAbove 1)) • Z 0)
    (pairShift (r 0) (r 1) • Z 1)

/-- Translation keeps the part of a face. -/
theorem faceCone_smul (hn : 2 ≤ n) {r : Fin 3 → Coset n} (hr : IsGeneralPosition r)
    (a : SpecialLinearGroup (Fin n) ℂ) : faceCone Z (a • r) = faceCone Z r := by
  have hpair : ∀ i j : Fin 3, i ≠ j →
      pairShift (a • r i) (a • r j) = a * pairShift (r i) (r j) := fun i j hij => by
    refine pairShift_smul ?_ a
    convert hr.comp (show Function.Injective ![i, j] by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [eq_comm]) using 1
    funext l
    fin_cases l <;> rfl
  have hc : ∀ x y z w : Coset n, cosetClass ![a • x, a • y, a • z, a • w] =
      cosetClass ![x, y, z, w] := fun x y z w => by
    rw [← cosetClass_smul hn a ![x, y, z, w]]
    exact congrArg cosetClass (funext fun l => by fin_cases l <;> rfl)
  have hE : ∀ j : Fin 3, pairShift (a • r (j.succAbove 0)) (a • r (j.succAbove 1)) • Z 0 =
      a • pairShift (r (j.succAbove 0)) (r (j.succAbove 1)) • Z 0 := fun j => by
    rw [hpair _ _ (Fin.succAbove_right_injective.ne (by decide)), mul_smul]
  have hF : pairShift (a • r 0) (a • r 1) • Z 1 = a • pairShift (r 0) (r 1) • Z 1 := by
    rw [hpair _ _ (by decide), mul_smul]
  simp only [faceCone, faceClass, Pi.smul_apply, hE, hF, hc]

/-- **The classes of the flags** sum to those of the tetrahedra when the faces cancel. -/
theorem sum_cosetClass_flagCoset {τ : Type v} [Fintype τ] {g : TetrahedralGluing τ} (hn : 2 ≤ n)
    (hord : g.IsOrdered) (ε : τ → ℤ)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (Q : τ → Fin 4 → Coset n) (hQ : ∀ t, IsGeneralPosition (Q t))
    (hZ : ∀ t, AreFlagTranslates Z (Q t))
    (hglue : ∀ f : τ × Fin 4, ∃ a : SpecialLinearGroup (Fin n) ℂ, ∀ i, i ≠ f.2 →
      a • Q (g.partner f).1 (g.vertexMap f i) = Q f.1 i) :
    ∑ x : τ × Perm (Fin 4), (ε x.1 * Perm.sign x.2) • cosetClass (flagCoset Z (Q x.1) x.2) =
      ∑ t, ε t • cosetClass (Q t) := by
  classical
  let face : (Fin 3 → Coset n) → ExtendedBloch.PreBlochGroup := faceCone Z
  have key : ∀ t, ∑ π : Perm (Fin 4), (Perm.sign π : ℤ) • cosetClass (flagCoset Z (Q t) π) =
      cosetClass (Q t) + ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • face fun k => Q t (i.succAbove k) := by
    intro t
    rw [cosetClass_eq_sum_flags hn (q := Q t)
      (E := fun e => pairShift (Q t (e 0)) (Q t (e 1)) • Z 0)
      (F := fun i => pairShift (Q t (i.succAbove 0)) (Q t (i.succAbove 1)) • Z 1)
      (hZ t).1 (hZ t).2.1 (hZ t).2.2]
    simp only [face, faceCone, Function.comp_apply, sub_add_cancel]
    rw [flagSum, ← Finset.sum_neg_distrib]
    simp only [Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul, ← neg_zsmul]
    obtain ⟨e, he⟩ := exists_flagEquiv
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [sign_flagPerm _ _ _ _ (he (i, j, l)).symm, flagCoset_flagPerm _ (he (i, j, l)).symm]
    congr 1
    ring
  rw [Fintype.sum_prod_type]
  simp only [mul_smul, ← Finset.smul_sum, key, smul_add, Finset.sum_add_distrib]
  rw [add_eq_left]
  simp only [Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (f := fun t (i : Fin 4) =>
    (ε t * (-1) ^ (i : ℕ)) • face fun k => Q t (i.succAbove k))]
  refine Finset.sum_involution (fun f _ => g.partner f) (fun f _ => ?_)
    (fun f _ hne he => hne ?_) (fun _ _ => Finset.mem_univ _) (fun f _ => g.partner_partner f)
  · obtain ⟨a, ha⟩ := hglue f
    have e : (fun k => Q f.1 (f.2.succAbove k)) =
        a • fun k => Q (g.partner f).1 ((g.partner f).2.succAbove k) := funext fun k => by
      rw [Pi.smul_apply, ← vertexMap_succAbove g hord f k]
      exact (ha _ (Fin.succAbove_ne _ _)).symm
    have hface : face (fun k => Q f.1 (f.2.succAbove k)) =
        face fun k => Q (g.partner f).1 ((g.partner f).2.succAbove k) :=
      (congrArg face e).trans
        (faceCone_smul Z hn ((hQ _).comp Fin.succAbove_right_injective) a)
    rw [hsign f, hface, neg_zsmul, add_neg_cancel]
  · have := hsign f
    rw [he] at this
    rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, zero_zsmul]

end Ptolemy

end
