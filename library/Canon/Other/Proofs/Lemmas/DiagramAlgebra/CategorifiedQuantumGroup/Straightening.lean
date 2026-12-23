import Canon.Other.Proofs.Lemmas.Category.SummandOfSum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Commutation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Powers

/-!
# Straightening of sequences of one label

The two decompositions of a pair of opposite strands write the identity of a pair as a sum through
the opposite pair and shifts of the empty sequence. Hence a sequence of one label is a summand of a
sum of shifts of sequences in which all letters of one sign come first, and the nilHecke idempotents
make each constant sequence a summand of a sum of shifts of a divided power. No bubble is evaluated
and no triangularity is used, so the parameters and the ring are arbitrary.

## Main statements

* `Canon.CategorifiedQuantumGroup.isSummandOfSum_sorted`
* `Canon.CategorifiedQuantumGroup.exists_dividedPower_decomposition`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam mu nu : X}

namespace IsSummandOfSum

variable {L Γ : Type*} [AddCommGroup Γ] {S : TwoPresentation k L X Γ}

/-- Horizontal composition of shifted paths preserves summands of sums. -/
lemma hcomp {s : S.ShiftedPath mu nu → Prop} {t : S.ShiftedPath lam mu → Prop}
    {r : S.ShiftedPath lam nu → Prop} {M : S.ShiftedPath mu nu} {N : S.ShiftedPath lam mu}
    (hM : IsSummandOfSum s M) (hN : IsSummandOfSum t N)
    (h : ∀ A B, s A → t B → r (A.hcomp B)) : IsSummandOfSum r (M.hcomp N) :=
  map₂ (C := S.ShiftedPath mu nu) (A := S.ShiftedPath lam mu) (D := S.ShiftedPath lam nu)
    (fun A B => A.hcomp B) (fun f g => TwoPresentation.ShiftedPath.hcompHom f g)
    TwoPresentation.ShiftedPath.hcompHom_id
    (fun f f' g g' => TwoPresentation.ShiftedPath.hcompHom_comp f f' g g')
    TwoPresentation.ShiftedPath.hcompHom_add_left TwoPresentation.ShiftedPath.hcompHom_add_right
    hM hN h

/-- Horizontal composition in the completion preserves summands of sums. -/
lemma completionHcomp {s : S.Completion mu nu → Prop} {t : S.Completion lam mu → Prop}
    {r : S.Completion lam nu → Prop} {M : S.Completion mu nu} {N : S.Completion lam mu}
    (hM : IsSummandOfSum s M) (hN : IsSummandOfSum t N)
    (h : ∀ A B, s A → t B → r (TwoPresentation.Completion.hcomp A B)) :
    IsSummandOfSum r (TwoPresentation.Completion.hcomp M N) :=
  map₂ (C := S.Completion mu nu) (A := S.Completion lam mu) (D := S.Completion lam nu)
    (fun A B => TwoPresentation.Completion.hcomp A B)
    (fun f g => TwoPresentation.Completion.hcompMap f g)
    TwoPresentation.Completion.hcompMap_id
    (fun f f' g g' => TwoPresentation.Completion.hcompMap_comp f f' g g')
    TwoPresentation.Completion.hcompMap_add_left TwoPresentation.Completion.hcompMap_add_right
    hM hN h

end IsSummandOfSum

namespace CategorifiedQuantumGroup

open TwoPresentation SignedIndex Generator
open GradedTwoQuiver hiding degree source target

/-- Combinations of diagrams through shifted sequences that add up to the identity make a shifted
sequence a summand of their sum. -/
lemma isSummandOfSum_of_congr {M : (presentation R P).ShiftedPath lam mu} {ι : Type} [Fintype ι]
    {s : (presentation R P).ShiftedPath lam mu → Prop}
    (N : ι → (presentation R P).ShiftedPath lam mu) (a b : ι → (quiver R).DiagramAlgebra k)
    (ha : ∀ i, a i ∈ (quiver R).homogeneousDiagrams k lam M.path (N i).path
      (M.shift - (N i).shift))
    (hb : ∀ i, b i ∈ (quiver R).homogeneousDiagrams k lam (N i).path M.path
      ((N i).shift - M.shift))
    (hN : ∀ i, s (N i))
    (hsum : (presentation R P).Congr lam M.path M.path (∑ i, a i * b i) 1) :
    IsSummandOfSum s M := by
  refine ⟨ι, inferInstance, N, fun i => ShiftedPath.homMk (S := presentation R P) (a i) (ha i),
    fun i => ShiftedPath.homMk (S := presentation R P) (b i) (hb i), hN, ?_⟩
  simp only [ShiftedPath.homMk_comp]
  rw [← homMk_sum Finset.univ]
  exact ShiftedPath.homMk_eq (S := presentation R P) _ _ hsum

/-- A pair `E_i F_i` is a summand of a sum of shifts of `F_i E_i` and of the empty sequence. -/
lemma isSummandOfSum_pos_neg (i : I) (M : (presentation R P).ShiftedPath lam mu)
    (hM : M.path = [pos i, neg i]) :
    IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
      (N.path = [neg i, pos i] ∧ N.shift = M.shift) ∨ N.path = []) M := by
  obtain ⟨w, h, t⟩ := M
  cases hM
  obtain rfl : lam = mu := by simpa using h
  set n := (R.coroot i lam).toNat with hn
  set dt := dotAt k R [] (pos i) [neg i] with hdt
  let N : Option (Fin n) → (presentation R P).ShiftedPath lam lam := fun r =>
    r.elim ⟨[neg i, pos i], by simp, t⟩
      fun a => ⟨[], by simp, t + (D.d i : ℤ) * ((n : ℤ) - 1 - 2 * (a : ℕ))⟩
  refine isSummandOfSum_of_congr N
    (fun r => r.elim (crossEF k R i i)
      fun a => dt ^ (a : ℕ) * (quiver R).slice k [] (cap (pos i)) [])
    (fun r => r.elim (-crossFE k R i i) fun a => ∑ b ∈ Finset.range (n - a),
      counterclockwiseBubble k R i lam (n - 1 - a - b) * (quiver R).slice k [] (cup (pos i)) [] *
        dt ^ b) ?_ ?_ ?_ ?_
  · rintro (_ | a)
    · simpa [N, CartanDatum.dot] using crossEF_mem (k := k) (R := R) lam i i
    · have := a.2
      refine mul_mem_homogeneousDiagrams
        (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [neg i] rfl) a)
        (slice_mem_homogeneous [] (cap (pos i)) [] rfl rfl rfl) ?_
      have hc : R.coroot i lam = n := by omega
      simp [N, degree, SignedIndex.sign, SignedIndex.index, hc]
      ring
  · rintro (_ | a)
    · refine neg_mem ?_
      simpa [N, CartanDatum.dot] using crossFE_mem (k := k) (R := R) lam i i
    · refine Submodule.sum_mem _ fun b hb => ?_
      have := Finset.mem_range.1 hb
      have := a.2
      refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (counterclockwiseBubble_mem i lam _)
        (slice_mem_homogeneous [] (cup (pos i)) [] rfl rfl rfl) rfl)
        (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [neg i] rfl) b) ?_
      have hc : R.coroot i lam = n := by omega
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp [N, degree, SignedIndex.sign, SignedIndex.index, hc]
      ring
  · rintro (_ | a)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr rfl
  · refine ((Congr.of_eq ?_).trans
      (congr_of_localRelation (LocalRelation.decomposeEF (R := R) (P := P) lam i)).symm)
    rw [Fintype.sum_option, ← hn]
    simp only [Option.elim]
    rw [mul_neg]
    refine congrArg₂ _ rfl ?_
    simp only [Fin.sum_univ_eq_sum_range fun a => dt ^ a *
      (quiver R).slice k [] (cap (pos i)) [] * ∑ b ∈ Finset.range (n - a),
        counterclockwiseBubble k R i lam (n - 1 - a - b) * (quiver R).slice k [] (cup (pos i)) [] *
          dt ^ b]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum, hdt, mul_assoc]

/-- A pair `F_i E_i` is a summand of a sum of shifts of `E_i F_i` and of the empty sequence. -/
lemma isSummandOfSum_neg_pos (i : I) (M : (presentation R P).ShiftedPath lam mu)
    (hM : M.path = [neg i, pos i]) :
    IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
      (N.path = [pos i, neg i] ∧ N.shift = M.shift) ∨ N.path = []) M := by
  obtain ⟨w, h, t⟩ := M
  cases hM
  obtain rfl : lam = mu := by simpa using h
  set n := (-R.coroot i lam).toNat with hn
  set dt := dotAt k R [neg i] (pos i) [] with hdt
  let N : Option (Fin n) → (presentation R P).ShiftedPath lam lam := fun r =>
    r.elim ⟨[pos i, neg i], by simp, t⟩
      fun a => ⟨[], by simp, t + (D.d i : ℤ) * ((n : ℤ) - 1 - 2 * (a : ℕ))⟩
  refine isSummandOfSum_of_congr N
    (fun r => r.elim (crossFE k R i i)
      fun a => dt ^ (a : ℕ) * (quiver R).slice k [] (cap (neg i)) [])
    (fun r => r.elim (-crossEF k R i i) fun a => ∑ b ∈ Finset.range (n - a),
      clockwiseBubble k R i lam (n - 1 - a - b) * (quiver R).slice k [] (cup (neg i)) [] *
        dt ^ b) ?_ ?_ ?_ ?_
  · rintro (_ | a)
    · simpa [N, CartanDatum.dot] using crossFE_mem (k := k) (R := R) lam i i
    · have := a.2
      refine mul_mem_homogeneousDiagrams
        (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [neg i] (pos i) [] rfl) a)
        (slice_mem_homogeneous [] (cap (neg i)) [] rfl rfl rfl) ?_
      have hc : R.coroot i lam = -(n : ℤ) := by omega
      simp [N, degree, SignedIndex.sign, SignedIndex.index, hc]
      ring
  · rintro (_ | a)
    · refine neg_mem ?_
      simpa [N, CartanDatum.dot] using crossEF_mem (k := k) (R := R) lam i i
    · refine Submodule.sum_mem _ fun b hb => ?_
      have := Finset.mem_range.1 hb
      have := a.2
      refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (clockwiseBubble_mem i lam _)
        (slice_mem_homogeneous [] (cup (neg i)) [] rfl rfl rfl) rfl)
        (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [neg i] (pos i) [] rfl) b) ?_
      have hc : R.coroot i lam = -(n : ℤ) := by omega
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp [N, degree, SignedIndex.sign, SignedIndex.index, hc]
      ring
  · rintro (_ | a)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr rfl
  · refine ((Congr.of_eq ?_).trans
      (congr_of_localRelation (LocalRelation.decomposeFE (R := R) (P := P) lam i)).symm)
    rw [Fintype.sum_option, ← hn]
    simp only [Option.elim]
    rw [mul_neg]
    refine congrArg₂ _ rfl ?_
    simp only [Fin.sum_univ_eq_sum_range fun a => dt ^ a *
      (quiver R).slice k [] (cap (neg i)) [] * ∑ b ∈ Finset.range (n - a),
        clockwiseBubble k R i lam (n - 1 - a - b) * (quiver R).slice k [] (cup (neg i)) [] *
          dt ^ b]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum, hdt, mul_assoc]

/-- An adjacent pair `(r^-, r)` is a summand of a sum of shifts of `(r, r^-)` and of the empty
sequence, for both signs. -/
lemma isSummandOfSum_swap (r : SignedIndex I) (M : (presentation R P).ShiftedPath lam mu)
    (hM : M.path = [r.swap, r]) :
    IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
      (N.path = [r, r.swap] ∧ N.shift = M.shift) ∨ N.path = []) M := by
  cases r with
  | pos i => exact isSummandOfSum_neg_pos i M hM
  | neg i => exact isSummandOfSum_pos_neg i M hM

lemma ShiftedPath.eq_hcomp_of_path_eq_append {M : (presentation R P).ShiftedPath lam mu}
    {u v : SignedSequence I} (hM : M.path = u ++ v) :
    ∃ (A : (presentation R P).ShiftedPath (lam + R.seqWeight v) mu)
      (B : (presentation R P).ShiftedPath lam (lam + R.seqWeight v)),
      A.path = u ∧ B.path = v ∧ M = A.hcomp B := by
  refine ⟨⟨u, ?_, 0⟩, ⟨v, rfl, M.shift⟩, rfl, rfl, ShiftedPath.ext' hM (zero_add _).symm⟩
  have h := M.weight_eq
  rw [hM] at h
  simp only [quiver_pathWeight, RootDatum.seqWeight_append] at h ⊢
  rw [← h]
  abel

/-- `N` descends from `M`: its sequence is shorter, or just as long with the same shift. -/
def Descends (N M : (presentation R P).ShiftedPath lam mu) : Prop :=
  (N.path.length = M.path.length ∧ N.shift = M.shift) ∨ N.path.length < M.path.length

lemma Descends.trans {N N' M : (presentation R P).ShiftedPath lam mu} (h : Descends N N')
    (h' : Descends N' M) : Descends N M := by
  rcases h with ⟨e, e'⟩ | h <;> rcases h' with ⟨f, f'⟩ | h'
  · exact Or.inl ⟨e.trans f, e'.trans f'⟩
  all_goals right; omega

lemma Descends.hcomp {A A' : (presentation R P).ShiftedPath mu nu}
    {B B' : (presentation R P).ShiftedPath lam mu} (h : Descends A A') (h' : Descends B B') :
    Descends (A.hcomp B) (A'.hcomp B') := by
  rcases h with ⟨e, e'⟩ | h <;> rcases h' with ⟨f, f'⟩ | h'
  · exact Or.inl ⟨by simp [ShiftedPath.hcomp, e, f], by simp [ShiftedPath.hcomp, e', f']⟩
  all_goals right; simp [ShiftedPath.hcomp]; omega

/-- A sequence beginning with `r^-` and followed by copies of `r` and then of `r^-` descends to
sequences of copies of `r` followed by copies of `r^-`, of sums of shifts of which it is a
summand. -/
lemma isSummandOfSum_swap_cons (r : SignedIndex I) (d c : ℕ) :
    ∀ {lam mu : X} (M : (presentation R P).ShiftedPath lam mu),
      M.path = r.swap :: (List.replicate d r ++ List.replicate c r.swap) →
      IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
        (∃ d' c', N.path = List.replicate d' r ++ List.replicate c' r.swap) ∧ Descends N M) M := by
  induction d with
  | zero =>
    exact fun M hM => .of_mem
      ⟨⟨0, c + 1, by simpa [List.replicate_succ] using hM⟩, Or.inl ⟨rfl, rfl⟩⟩
  | succ d ih =>
    intro lam mu M hM
    obtain ⟨A, B, hA, hB, rfl⟩ := ShiftedPath.eq_hcomp_of_path_eq_append (u := [r.swap, r])
      (v := List.replicate d r ++ List.replicate c r.swap) (by
        simpa [List.replicate_succ] using hM)
    refine ((isSummandOfSum_swap r A hA).hcomp
      (.of_mem (s := fun N => N.path = B.path ∧ Descends N B) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (r := fun N => (N.path = [r] ++ r.swap :: B.path ∨ N.path = B.path) ∧
        Descends N (A.hcomp B)) ?_).trans ?_
    · rintro A' B' (⟨h, e⟩ | h) ⟨h', hd⟩
      · exact ⟨Or.inl (by simp [ShiftedPath.hcomp, h, h']),
          Descends.hcomp (Or.inl ⟨by simp [h, hA], e⟩) hd⟩
      · exact ⟨Or.inr (by simp [ShiftedPath.hcomp, h, h']),
          Descends.hcomp (Or.inr (by simp [h, hA])) hd⟩
    · rintro N ⟨h | h, hd⟩
      · obtain ⟨A', B', hA', hB', rfl⟩ := ShiftedPath.eq_hcomp_of_path_eq_append h
        refine (IsSummandOfSum.of_mem (s := fun N => N.path = A'.path ∧ Descends N A')
          ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).hcomp (ih B' (by rw [hB', hB])) ?_
        rintro A'' B'' ⟨h'', hd''⟩ ⟨⟨d', c', h'⟩, hd'⟩
        exact ⟨⟨d' + 1, c', by simp [ShiftedPath.hcomp, h'', hA', h', List.replicate_succ]⟩,
          (hd''.hcomp hd').trans hd⟩
      · exact .of_mem ⟨⟨d, c, h.trans hB⟩, hd⟩

/-- A sequence of the signed indices `r` and `r^-` is a summand of a sum of shifts of sequences
of copies of `r` followed by copies of `r^-`, all of which descend from it. -/
theorem isSummandOfSum_sorted (r : SignedIndex I) (M : (presentation R P).ShiftedPath lam mu)
    (hM : ∀ s ∈ M.path, s = r ∨ s = r.swap) :
    IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
      (∃ d c, N.path = List.replicate d r ++ List.replicate c r.swap) ∧ Descends N M) M := by
  suffices h : ∀ (w : SignedSequence I) {lam mu : X} (M : (presentation R P).ShiftedPath lam mu),
      M.path = w → (∀ s ∈ w, s = r ∨ s = r.swap) →
      IsSummandOfSum (fun N : (presentation R P).ShiftedPath lam mu =>
        (∃ d c, N.path = List.replicate d r ++ List.replicate c r.swap) ∧ Descends N M) M from
    h M.path M rfl hM
  intro w
  induction w with
  | nil => exact fun M h _ => .of_mem ⟨⟨0, 0, by simp [h]⟩, Or.inl ⟨rfl, rfl⟩⟩
  | cons s w ih =>
    intro lam mu M h hw
    obtain ⟨A, B, hA, hB, rfl⟩ := ShiftedPath.eq_hcomp_of_path_eq_append (u := [s]) (v := w) h
    refine ((IsSummandOfSum.of_mem (s := fun N => N.path = [s] ∧ Descends N A)
        ⟨hA, Or.inl ⟨rfl, rfl⟩⟩).hcomp (ih B hB fun s' hs' => hw s' (List.mem_cons_of_mem s hs'))
      (r := fun N => (∃ d c, N.path = s :: (List.replicate d r ++ List.replicate c r.swap)) ∧
        Descends N (A.hcomp B)) ?_).trans ?_
    · rintro A' B' ⟨h', hd'⟩ ⟨⟨d, c, h''⟩, hd''⟩
      exact ⟨⟨d, c, by simp [ShiftedPath.hcomp, h', h'']⟩, hd'.hcomp hd''⟩
    · rintro N ⟨⟨d, c, hN⟩, hd⟩
      rcases hw s (List.mem_cons_self ..) with rfl | rfl
      · exact .of_mem ⟨⟨d + 1, c, by simp [hN, List.replicate_succ]⟩, hd⟩
      · exact (isSummandOfSum_swap_cons r d c N hN).mono fun N' h => ⟨h.1, h.2.trans hd⟩

/-- A constant sequence is a summand of a sum of shifts of the divided power, of which the
largest, by `d (m choose 2)`, is a retract of it. -/
theorem exists_dividedPower_decomposition (s : SignedIndex I) (m : ℕ)
    (h : lam + R.seqWeight (List.replicate m s) = mu) (t : ℤ) :
    IsSummandOfSum (fun N : (presentation R P).Completion lam mu =>
        ∃ n : ℤ, n ≤ t + (D.d s.index : ℤ) * m.choose 2 ∧
          Nonempty (N ≅ (dividedPower R P s m h).shiftBy n))
      (Completion.of (⟨List.replicate m s, h, t⟩ : (presentation R P).ShiftedPath lam mu)) ∧
    IsSummandOfSum (fun N => N =
        Completion.of (⟨List.replicate m s, h, t⟩ : (presentation R P).ShiftedPath lam mu))
      ((dividedPower R P s m h).shiftBy (t + (D.d s.index : ℤ) * m.choose 2)) := by
  let φ := (presentation R P).toEndRing lam (List.replicate m s)
  let τ : ℕ → (presentation R P).endDiagrams (List.replicate m s) :=
    fun a => ⟨_, strandCrossing_mem s m a⟩
  let y : ℕ → (presentation R P).endDiagrams (List.replicate m s) :=
    fun a => ⟨_, strandDot_mem s m a⟩
  set τ₀ := strandCrossing k R s m with hτ₀
  set y₀ := strandDot k R s m with hy₀
  let d : ℤ := (D.d s.index : ℤ)
  have hd : (D.dot s.index s.index : ℤ) = 2 * d := D.dot_self _
  have hτ : ∀ a, τ₀ a ∈ (quiver R).homogeneousDiagrams k lam (List.replicate m s)
      (List.replicate m s) (-(2 * d)) := fun a => by
    rw [← hd]; exact strandCrossing_mem_homogeneousDiagrams lam s m a
  have hy : ∀ a, y₀ a ∈ (quiver R).homogeneousDiagrams k lam (List.replicate m s)
      (List.replicate m s) (2 * d) := fun a => by
    rw [← hd]; exact strandDot_mem_homogeneousDiagrams lam s m a
  have H := nilHeckeRelations R P lam s m
  have key : ∀ {p q : (presentation R P).endDiagrams (List.replicate m s)}, φ p = φ q →
      (presentation R P).Congr lam _ _ (p : (quiver R).DiagramAlgebra k) q :=
    fun e => (toEndRing_eq_iff _).1 e
  have he : ∀ j, (nilHeckeIdempotent τ₀ y₀ j) =
      ((nilHeckeIdempotent τ y j : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) := fun j =>
    (map_nilHeckeIdempotent ((presentation R P).endDiagrams (List.replicate m s)).val.toRingHom
      τ y j).symm
  have hl : ∀ j r, (splitLeft τ₀ y₀ j r) =
      ((splitLeft τ y j r : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) := fun j r =>
    (map_splitLeft ((presentation R P).endDiagrams (List.replicate m s)).val.toRingHom
      τ y j r).symm
  have hr : ∀ j r, (splitRight τ₀ y₀ j r) =
      ((splitRight τ y j r : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) := fun j r =>
    (map_splitRight ((presentation R P).endDiagrams (List.replicate m s)).val.toRingHom
      τ y j r).symm
  have hidem : ∀ j ≤ m, (presentation R P).Congr lam _ _
      (nilHeckeIdempotent τ₀ y₀ j * nilHeckeIdempotent τ₀ y₀ j)
      (nilHeckeIdempotent τ₀ y₀ j) := fun j hj => by
    rw [he]
    exact key (p := nilHeckeIdempotent τ y j * nilHeckeIdempotent τ y j) (by
      simp only [φ, map_mul, map_nilHeckeIdempotent]
      exact (H.mono hj).isIdempotentElem.eq)
  let E : ∀ j ≤ m, ℤ → (presentation R P).Completion lam mu := fun j hj t =>
    summand h t _ (nilHeckeIdempotent_mem_homogeneousDiagrams hτ hy j) (hidem j hj)
  let top : (presentation R P).Completion lam mu → Prop := fun N =>
    ∃ n : ℤ, n ≤ t + d * m.choose 2 ∧ Nonempty (N ≅ (dividedPower R P s m h).shiftBy n)
  let shifted : ∀ t', E m le_rfl t' ≅ (dividedPower R P s m h).shiftBy (t' + d * m.choose 2) :=
    fun t' => (shiftBySummandIso h _ (by ring) _
      (dividedIdempotentDiagram_mem R lam s m)
      (isIdempotent_dividedIdempotentDiagram R P lam s m)).symm
  have htop : ∀ t' ≤ t, top (E m le_rfl t') := fun t' ht =>
    ⟨_, by omega, ⟨shifted t'⟩⟩
  have step : ∀ j (hj : j + 1 ≤ m) (t : ℤ),
      IsSummandOfSum (fun N => ∃ t' ≤ t, N = E (j + 1) hj t') (E j (Nat.le_of_succ_le hj) t) ∧
        IsSummandOfSum (fun N => N = E j (Nat.le_of_succ_le hj) t) (E (j + 1) hj t) := by
    intro j hj t
    have Hj := H.mono hj
    have hc : ∀ r : ℕ, splitLeft τ₀ y₀ j r ∈ (quiver R).homogeneousDiagrams k lam
        (List.replicate m s) (List.replicate m s) (t - (t - 2 * d * r)) := fun r => by
      rw [show t - (t - 2 * d * r) = 2 * d * r by ring]
      exact splitLeft_mem_homogeneousDiagrams hτ hy j r
    have hc' : ∀ r : Fin (j + 1), splitRight τ₀ y₀ j r ∈ (quiver R).homogeneousDiagrams k lam
        (List.replicate m s) (List.replicate m s) (t - 2 * d * (r : ℕ) - t) := fun r => by
      rw [show t - 2 * d * (r : ℕ) - t = -(2 * d * (r : ℕ)) by ring]
      exact splitRight_mem_homogeneousDiagrams hτ hy j r (Nat.lt_succ_iff.1 r.2)
    let U : ∀ r : Fin (j + 1), E j (Nat.le_of_succ_le hj) t ⟶ E (j + 1) hj (t - 2 * d * (r : ℕ)) :=
      fun r => summandHom (splitLeft τ₀ y₀ j r) (hc r)
        (by
          rw [he, hl]
          exact key (p := nilHeckeIdempotent τ y j * splitLeft τ y j r) (by
            simp only [φ, map_mul, map_nilHeckeIdempotent, map_splitLeft]
            exact Hj.nilHeckeIdempotent_mul_splitLeft r))
        (by
          rw [he, hl]
          exact key (p := splitLeft τ y j r * nilHeckeIdempotent τ y (j + 1)) (by
            simp only [φ, map_mul, map_nilHeckeIdempotent, map_splitLeft]
            exact Hj.splitLeft_mul_nilHeckeIdempotent r))
    let V : ∀ r : Fin (j + 1), E (j + 1) hj (t - 2 * d * (r : ℕ)) ⟶ E j (Nat.le_of_succ_le hj) t :=
      fun r => summandHom (splitRight τ₀ y₀ j r) (hc' r)
        (by
          rw [he, hr]
          exact key (p := nilHeckeIdempotent τ y (j + 1) * splitRight τ y j r) (by
            simp only [φ, map_mul, map_nilHeckeIdempotent, map_splitRight]
            exact Hj.nilHeckeIdempotent_mul_splitRight r))
        (by
          rw [he, hr]
          exact key (p := splitRight τ y j r * nilHeckeIdempotent τ y j) (by
            simp only [φ, map_mul, map_nilHeckeIdempotent, map_splitRight]
            exact Hj.splitRight_mul_nilHeckeIdempotent r))
    refine ⟨⟨Fin (j + 1), inferInstance, fun r => E (j + 1) hj (t - 2 * d * (r : ℕ)), U, V,
      fun r => ⟨_, ?_, rfl⟩, ?_⟩, ?_⟩
    · have : 0 ≤ d * (r : ℕ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      linarith
    · refine sum_eq_id_of_congr Finset.univ (fun r => U r ≫ V r)
        (fun r => splitLeft τ₀ y₀ j r * splitRight τ₀ y₀ j r)
        (fun r => mul_mem_homogeneousDiagrams (hc r) (hc' r) (by abel))
        (fun r => embedding_map_comp _ _ _ (Congr.refl _)) ?_
      rw [Fin.sum_univ_eq_sum_range fun r => splitLeft τ₀ y₀ j r * splitRight τ₀ y₀ j r, he]
      simp only [hl, hr]
      have hs := key (p := ∑ r ∈ Finset.range (j + 1), splitLeft τ y j r * splitRight τ y j r)
        (q := nilHeckeIdempotent τ y j) (by
          simp only [φ, map_sum, map_mul, map_nilHeckeIdempotent, map_splitLeft, map_splitRight]
          exact Hj.sum_splitLeft_mul_splitRight)
      simpa using hs
    · let e : E (j + 1) hj t ≅ E (j + 1) hj (t - 2 * d * ((0 : Fin (j + 1)) : ℕ)) :=
        eqToIso (by simp)
      refine ⟨Unit, inferInstance, fun _ => _, fun _ => e.hom ≫ V 0, fun _ => U 0 ≫ e.inv,
        fun _ => rfl, ?_⟩
      have hVU : V 0 ≫ U 0 = 𝟙 _ := Karoubi.hom_ext _ _ (embedding_map_comp _ _ _ (by
        rw [he (j + 1), hr, hl]
        exact key (p := splitRight τ y j 0 * splitLeft τ y j 0) (by
          simp only [φ, map_mul, map_nilHeckeIdempotent, map_splitLeft, map_splitRight]
          rw [Hj.splitRight_mul_splitLeft (Nat.zero_le _) (Nat.zero_le _), if_pos rfl])))
      simp only [Finset.univ_unique, Finset.sum_singleton, Category.assoc]
      rw [reassoc_of% hVU, Iso.hom_inv_id]
  have main : ∀ c j (hj : j ≤ m), m = j + c → ∀ t' ≤ t,
      IsSummandOfSum top (E j hj t') := by
    intro c
    induction c with
    | zero =>
      intro j hj e t' ht
      obtain rfl : j = m := by omega
      exact .of_mem (htop t' ht)
    | succ c ih =>
      intro j hj e t' ht
      refine (step j (by omega) t').1.trans ?_
      rintro N ⟨t'', ht'', rfl⟩
      exact ih (j + 1) (by omega) (by omega) t'' (ht''.trans ht)
  have down : ∀ j (hj : j ≤ m),
      IsSummandOfSum (fun N => N = E 0 (Nat.zero_le m) t) (E j hj t) := by
    intro j
    induction j with
    | zero => exact fun _ => .of_mem rfl
    | succ j ih => exact fun hj => (step j hj t).2.trans fun N hN => hN ▸ ih (by omega)
  let bottom : Completion.of (⟨List.replicate m s, h, t⟩ :
      (presentation R P).ShiftedPath lam mu) ≅ E 0 (Nat.zero_le m) t :=
    eqToIso (Karoubi.ext (Q := E 0 (Nat.zero_le m) t) rfl (by
      have e0 : nilHeckeIdempotent τ₀ y₀ 0 = 1 := by
        simp [nilHeckeIdempotent, longestWord, staircase]
      show 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (Mat_.embedding _).map
        (ShiftedPath.homMk (S := presentation R P) _ _)
      simp only [Category.id_comp, e0]
      exact ((Mat_.embedding _).map_id _).symm))
  exact ⟨(IsSummandOfSum.of_iso bottom (s := fun N => N = E 0 (Nat.zero_le m) t) rfl).trans
      fun N hN => hN ▸ main m 0 (Nat.zero_le m) (by omega) t le_rfl,
    ((IsSummandOfSum.of_iso (shifted t).symm (s := fun N => N = E m le_rfl t) rfl).trans
      (t := fun N => N = E 0 (Nat.zero_le m) t) fun N hN => hN ▸ down m le_rfl).trans
      fun N (hN : N = E 0 (Nat.zero_le m) t) => hN ▸ .of_iso bottom.symm rfl⟩

end CategorifiedQuantumGroup

end Canon
