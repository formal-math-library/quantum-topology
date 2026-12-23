import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Rotation
import Canon.Other.Proofs.Lemmas.Category.Split.Sum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Homogeneity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.DividedPowerClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Paths

/-!
# The commutation relations in the Grothendieck group

Two opposite strands of different labels commute. For one label the two decompositions exhibit the
longer of `E_i F_i` and `F_i E_i` as the shorter one plus shifted identities: one composite of the
two maps is the identity by the relation, and the other is an idempotent which is unit triangular,
as bubbles of negative degree vanish and those of degree zero are units.

## Main statements

* `Canon.CategorifiedQuantumGroup.ofPath_pos_neg_comm`: `[E_i F_j] = [F_j E_i]` for `i ≠ j`.
* `Canon.CategorifiedQuantumGroup.ofPath_pos_neg`: `[E_i F_i] = [F_i E_i] + [⟨h_i, λ⟩] [1_λ]`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Limits

namespace Canon

namespace SplitK0

variable {C : Type*} [Category C] [Preadditive C] [IsIdempotentComplete C]

/-- A decomposition of the identity of `M` through `N` and `Y 0, …, Y (n - 1)` is a direct sum
decomposition when the composites in the other order are unit triangular. -/
theorem of_eq_add_sum_of_triangular {M N : C} {n : ℕ} {Y : Fin n → C} (f : M ⟶ N) (g : N ⟶ M)
    (u : ∀ a, M ⟶ Y a) (v : ∀ a, Y a ⟶ M) (hsum : f ≫ g + ∑ a, u a ≫ v a = 𝟙 M)
    (hgf : g ≫ f = 𝟙 N) (hself : ∀ a, v a ≫ u a = 𝟙 (Y a))
    (htri : ∀ a c, c < a → v a ≫ u c = 0) : of M = of N + ∑ a, of (Y a) := by
  classical
  have key : ∀ {A B : C} (p : A ⟶ M) (q : M ⟶ B),
      p ≫ q = (p ≫ f) ≫ g ≫ q + ∑ a, (p ≫ u a) ≫ v a ≫ q := fun p q => by
    conv_lhs => rw [← Category.id_comp q, ← hsum, Preadditive.add_comp, Preadditive.comp_add,
      Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Category.assoc]
  -- the row of `N`
  have hgu : ∀ c, g ≫ u c = 0 := by
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ih =>
      have h := key g (u c)
      rw [hgf, Category.id_comp, left_eq_add, Finset.sum_eq_single c (fun a _ hac => ?_)
        (fun h => absurd (Finset.mem_univ c) h), hself, Category.comp_id] at h
      · exact h
      · rcases lt_or_gt_of_ne hac with hl | hl
        · rw [ih a hl, zero_comp]
        · rw [htri a c hl, comp_zero]
  -- the column of `N`
  have hvf : ∀ a, v a ≫ f = 0 := by
    intro a
    induction a using WellFoundedGT.induction with
    | ind a ih =>
      have h := key (v a) f
      rw [hgf, Category.comp_id, left_eq_add, Finset.sum_eq_single a (fun c _ hca => ?_)
        (fun h => absurd (Finset.mem_univ a) h), hself, Category.id_comp] at h
      · exact h
      · rcases lt_or_gt_of_ne hca with hl | hl
        · rw [htri a c hl, zero_comp]
        · rw [ih c hl, comp_zero]
  have hvu : ∀ a c, a ≠ c → v a ≫ u c = 0 := by
    suffices h : ∀ d : ℕ, ∀ a c : Fin n, (a : ℕ) + d = c → a ≠ c → v a ≫ u c = 0 from
      fun a c hac => (lt_or_gt_of_ne hac).elim
        (fun hl => h ((c : ℕ) - a) a c (by omega) hac) (htri a c)
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a c hd hac
      have h := key (v a) (u c)
      rw [hgu, comp_zero, zero_add,
        ← Finset.sum_subset (Finset.subset_univ {a, c}) fun b _ hb => ?_,
        Finset.sum_pair hac, hself, hself, Category.id_comp, Category.comp_id, left_eq_add] at h
      · exact h
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        rcases lt_or_gt_of_ne hb.1 with hl | hl
        · rw [htri a b hl, zero_comp]
        · rcases lt_or_gt_of_ne hb.2 with hl' | hl'
          · rw [ih ((b : ℕ) - a) (by omega) a b (by omega) (Ne.symm hb.1), zero_comp]
          · rw [htri b c hl', comp_zero]
  let Z : Option (Fin n) → C := fun r => r.elim N Y
  have h := of_eq_sum (Y := Z) Finset.univ (fun r => Option.rec f u r) (fun r => Option.rec g v r)
    (by rw [Fintype.sum_option]; exact hsum)
    (fun r _ => by cases r with | none => exact hgf | some a => exact hself a)
    (fun r _ r' _ hr => by
      cases r with
      | none => cases r' with
        | none => exact absurd rfl hr
        | some c => exact hgu c
      | some a => cases r' with
        | none => exact hvf a
        | some c => exact hvu a c fun e => hr (congrArg some e))
  rw [h, Fintype.sum_option]
  rfl

/-- A triangular decomposition is carried by an additive functor to an idempotent complete
category. -/
theorem of_obj_eq_add_sum_of_triangular {A : Type*} [Category A] [Preadditive A] (F : A ⥤ C)
    [F.Additive] {M N : A} {n : ℕ} {Y : Fin n → A} (f : M ⟶ N) (g : N ⟶ M) (u : ∀ a, M ⟶ Y a)
    (v : ∀ a, Y a ⟶ M) (hsum : f ≫ g + ∑ a, u a ≫ v a = 𝟙 M) (hgf : g ≫ f = 𝟙 N)
    (hself : ∀ a, v a ≫ u a = 𝟙 (Y a)) (htri : ∀ a c, c < a → v a ≫ u c = 0) :
    of (F.obj M) = of (F.obj N) + ∑ a, of (F.obj (Y a)) :=
  of_eq_add_sum_of_triangular (F.map f) (F.map g) (fun a => F.map (u a)) (fun a => F.map (v a))
    (by simp only [← F.map_comp, ← F.map_sum, ← F.map_add, hsum, F.map_id])
    (by rw [← F.map_comp, hgf, F.map_id])
    (fun a => by rw [← F.map_comp, hself, F.map_id])
    (fun a c hac => by rw [← F.map_comp, htri a c hac, F.map_zero])

end SplitK0

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam mu : X}

namespace CategorifiedQuantumGroup

open TwoPresentation SignedIndex Generator
open GradedTwoQuiver hiding degree source target

lemma homMk_sum {M N : (presentation R P).ShiftedPath lam mu} {ι : Type*} (s : Finset ι)
    (a : ι → (quiver R).DiagramAlgebra k)
    (h : ∀ r, a r ∈ (quiver R).homogeneousDiagrams k lam M.path N.path (M.shift - N.shift)) :
    ShiftedPath.homMk (S := presentation R P) (∑ r ∈ s, a r) (sum_mem fun r _ => h r) =
      ∑ r ∈ s, ShiftedPath.homMk (S := presentation R P) (a r) (h r) := by
  let q : (quiver R).homogeneousDiagrams k lam M.path N.path (M.shift - N.shift) →ₗ[k] (M ⟶ N) :=
    ((presentation R P).homogeneousRelations lam M.path N.path (M.shift - N.shift)).mkQ
  show q _ = ∑ r ∈ s, q ⟨a r, h r⟩
  rw [← map_sum]
  exact congrArg q (Subtype.ext (by simp))

/-- Mutually inverse diagrams identify two classes. -/
lemma ofPath_eq_of_inverse {w w' : SignedSequence I} (h : lam + R.seqWeight w = mu)
    (h' : lam + R.seqWeight w' = mu) {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam w w' 0)
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam w' w 0)
    (hab : (presentation R P).Congr lam w w (a * b) 1)
    (hba : (presentation R P).Congr lam w' w' (b * a) 1) :
    K0.ofPath (S := presentation R P) w h = K0.ofPath w' h' :=
  SplitK0.of_eq_of_iso ((Mat_.embedding _ ⋙ toKaroubi _).mapIso
    { hom := ShiftedPath.homMk (S := presentation R P) (M := ⟨w, h, 0⟩) (N := ⟨w', h', 0⟩) a (by
        simpa)
      inv := ShiftedPath.homMk (S := presentation R P) (M := ⟨w', h', 0⟩) (N := ⟨w, h, 0⟩) b (by
          simpa)
      hom_inv_id := ShiftedPath.homMk_eq (S := presentation R P) _ _ hab
      inv_hom_id := ShiftedPath.homMk_eq (S := presentation R P) _ _ hba })

/-- The sum `[n]` of the shifts of the identity by `d (n - 1 - 2 a)`. -/
lemma sum_T_eq_qInt (d : ℤ) (n : ℕ) :
    ∑ a : Fin n, (LaurentPolynomial.T (d * ((n : ℤ) - 1 - 2 * (a : ℕ))) : LaurentPolynomial ℤ) =
      qInt (KLR.qUnit d) (n : ℤ) := by
  cases n with
  | zero =>
    rw [qInt_natCast]
    simp [qNat]
  | succ m =>
    rw [KLR.qInt_qUnit, Fin.sum_univ_eq_sum_range fun a : ℕ =>
      (LaurentPolynomial.T (d * (((m + 1 : ℕ) : ℤ) - 1 - 2 * a)) : LaurentPolynomial ℤ)]
    exact Finset.sum_congr rfl fun a _ => congrArg _ (by push_cast; ring)

/-- The pattern of the two decompositions: a pair `w` is the pair `w'` plus `n` identities. -/
lemma ofPath_eq_add_qInt {w w' : SignedSequence I} (d : ℤ) (n : ℕ)
    (h : lam + R.seqWeight w = lam) (h' : lam + R.seqWeight w' = lam)
    {f g : (quiver R).DiagramAlgebra k} {u v : ℕ → (quiver R).DiagramAlgebra k}
    (hf : f ∈ (quiver R).homogeneousDiagrams k lam w w' 0)
    (hg : g ∈ (quiver R).homogeneousDiagrams k lam w' w 0)
    (hu : ∀ a < n, u a ∈ (quiver R).homogeneousDiagrams k lam w []
      (-(d * ((n : ℤ) - 1 - 2 * a))))
    (hv : ∀ a < n, v a ∈ (quiver R).homogeneousDiagrams k lam [] w (d * ((n : ℤ) - 1 - 2 * a)))
    (hsum : (presentation R P).Congr lam w w (f * g + ∑ a ∈ Finset.range n, u a * v a) 1)
    (hgf : (presentation R P).Congr lam w' w' (g * f) 1)
    (hself : ∀ a < n, (presentation R P).Congr lam [] [] (v a * u a) 1)
    (htri : ∀ a < n, ∀ c < a, (presentation R P).Congr lam [] [] (v a * u c) 0) :
    K0.ofPath (S := presentation R P) w h =
      K0.ofPath w' h' + qInt (KLR.qUnit d) (n : ℤ) • K0.one (presentation R P) lam := by
  let M : (presentation R P).ShiftedPath lam lam := ⟨w, h, 0⟩
  let N : (presentation R P).ShiftedPath lam lam := ⟨w', h', 0⟩
  let Y : Fin n → (presentation R P).ShiftedPath lam lam := fun a =>
    ⟨[], by simp, d * ((n : ℤ) - 1 - 2 * (a : ℕ))⟩
  let F : M ⟶ N := ShiftedPath.homMk (S := presentation R P) f (by simpa [M, N] using hf)
  let G : N ⟶ M := ShiftedPath.homMk (S := presentation R P) g (by simpa [M, N] using hg)
  have hu' : ∀ a : Fin n, u a ∈ (quiver R).homogeneousDiagrams k lam M.path (Y a).path
      (M.shift - (Y a).shift) := fun a => by simpa [M, Y] using hu a a.2
  have hv' : ∀ a : Fin n, v a ∈ (quiver R).homogeneousDiagrams k lam (Y a).path M.path
      ((Y a).shift - M.shift) := fun a => by simpa [M, Y] using hv a a.2
  let U : ∀ a : Fin n, M ⟶ Y a := fun a => ShiftedPath.homMk (S := presentation R P) (u a) (hu' a)
  let V : ∀ a : Fin n, Y a ⟶ M := fun a => ShiftedPath.homMk (S := presentation R P) (v a) (hv' a)
  have hUV : ∀ a : Fin n, u a * v a ∈ (quiver R).homogeneousDiagrams k lam M.path M.path
      (M.shift - M.shift) := fun a =>
    mul_mem_homogeneousDiagrams (hu' a) (hv' a) (sub_add_sub_cancel _ _ _)
  have hS : F ≫ G + ∑ a, U a ≫ V a = 𝟙 M := by
    simp only [F, G, U, V, ShiftedPath.homMk_comp]
    rw [← homMk_sum Finset.univ _ hUV, ← Fin.sum_univ_eq_sum_range fun a => u a * v a] at *
    exact (map_add ((presentation R P).homogeneousRelations lam w w _).mkQ _ _).symm.trans
      (ShiftedPath.homMk_eq (S := presentation R P) (M := M) (N := M) _
        (by simpa [M] using one_mem_homogeneousDiagrams (Q := quiver R) lam w) hsum)
  have e : ∀ a : Fin n, K0.of (Completion.of (Y a)) =
      (LaurentPolynomial.T (d * ((n : ℤ) - 1 - 2 * (a : ℕ))) : LaurentPolynomial ℤ) •
        K0.one (presentation R P) lam := fun a => by
    rw [K0.one, K0.T_smul_of_path]
    exact congrArg _ (congrArg _ (ShiftedPath.ext' rfl (zero_add _).symm))
  rw [← sum_T_eq_qInt, Finset.sum_smul, ← Finset.sum_congr rfl fun a _ => e a]
  refine SplitK0.of_obj_eq_add_sum_of_triangular (Mat_.embedding _ ⋙ toKaroubi _) F G U V hS ?_
    (fun a => ?_) (fun a c hac => ?_)
  · exact ShiftedPath.homMk_eq (S := presentation R P) (M := N) (N := N) _
      (by simpa [N] using one_mem_homogeneousDiagrams (Q := quiver R) lam w') hgf
  · exact ShiftedPath.homMk_eq (S := presentation R P) (M := Y a) (N := Y a) _
      (by simpa [Y] using one_mem_homogeneousDiagrams (Q := quiver R) lam []) (hself a a.2)
  · exact ShiftedPath.homMk_eq (S := presentation R P) (M := Y a) (N := Y c) _ (zero_mem _)
      (htri a a.2 c hac)

/-- `[E_i F_j] = [F_j E_i]` for distinct labels. -/
theorem ofPath_pos_neg_comm {i j : I} (hij : i ≠ j)
    (h : lam + R.seqWeight [pos i, neg j] = mu) (h' : lam + R.seqWeight [neg j, pos i] = mu) :
    K0.ofPath (S := presentation R P) [pos i, neg j] h = K0.ofPath [neg j, pos i] h' := by
  have hu : (((P.t j i)⁻¹ : kˣ) : k) * (P.t j i : k) = 1 := by simp
  have hsmul : ∀ (x : SignedSequence I) (r : k) {a b : (quiver R).DiagramAlgebra k},
      (presentation R P).Congr lam x x a b → (presentation R P).Congr lam x x (r • a) (r • b) :=
    fun x r a b h => by
      show r • a - r • b ∈ _
      rw [← smul_sub]
      exact Submodule.smul_mem _ _ h
  refine ofPath_eq_of_inverse h h' (a := crossEF k R i j)
    (b := (((P.t j i)⁻¹ : kˣ) : k) • crossFE k R j i) ?_ ?_ ?_ ?_
  · simpa [CartanDatum.dot] using crossEF_mem (k := k) (R := R) lam i j
  · exact Submodule.smul_mem _ _
      (by simpa [CartanDatum.dot, D.symmetrizable i j] using crossFE_mem (k := k) (R := R) lam j i)
  · refine (Congr.of_eq (mul_smul_comm _ _ _)).trans
      ((hsmul _ _ (congr_of_localRelation (.mixedEF lam hij))).trans (Congr.of_eq ?_))
    rw [smul_smul, hu, one_smul]
  · refine (Congr.of_eq (smul_mul_assoc _ _ _)).trans
      ((hsmul _ _ (congr_of_localRelation (.mixedFE lam hij.symm))).trans (Congr.of_eq ?_))
    rw [smul_smul, hu, one_smul]

section decomposition

variable {i : I} {n : ℕ}

lemma clockwise_step (hn : R.coroot i lam = n) {m : ℕ} (hm : m + 1 ≤ n) :
    (presentation R P).Congr lam [] [] (clockwiseCircle k R i m)
      (if m + 1 = n then 1 else 0) := by
  split_ifs with he
  · have h := congr_of_localRelation (LocalRelation.clockwiseDegreeZero (R := R) (P := P) lam i
      (by omega))
    rwa [show (R.coroot i lam - 1).toNat = m by omega] at h
  · exact congr_of_localRelation (.clockwiseNegative lam i m (by omega))

lemma counterclockwise_step (hn : R.coroot i lam = -(n : ℤ)) {m : ℕ} (hm : m + 1 ≤ n) :
    (presentation R P).Congr lam [] [] (counterclockwiseCircle k R i m)
      (if m + 1 = n then 1 else 0) := by
  split_ifs with he
  · have h := congr_of_localRelation
      (LocalRelation.counterclockwiseDegreeZero (R := R) (P := P) lam i (by omega))
    rwa [show (-R.coroot i lam - 1).toNat = m by omega] at h
  · exact congr_of_localRelation (.counterclockwiseNegative lam i m (by omega))

/-- The composites of the maps of a decomposition through shifted identities are triangular. -/
lemma sum_bubble_mul_congr {bub cir : ℕ → (quiver R).DiagramAlgebra k}
    (hb : ∀ j, bub j ∈ (quiver R).diagrams k [] []) (hb0 : bub 0 = 1)
    (hcir : ∀ m, m + 1 ≤ n → (presentation R P).Congr lam [] [] (cir m)
      (if m + 1 = n then 1 else 0))
    {a a' : ℕ} (ha : a < n) (ha' : a' ≤ a) :
    (presentation R P).Congr lam [] []
      (∑ b ∈ Finset.range (n - a), bub (n - 1 - a - b) * cir (b + a'))
      (if a' = a then 1 else 0) := by
  have h : (presentation R P).Congr lam [] []
      (∑ b ∈ Finset.range (n - a), bub (n - 1 - a - b) * cir (b + a'))
      (∑ b ∈ Finset.range (n - a), bub (n - 1 - a - b) *
        (if b + a' + 1 = n then 1 else 0)) := by
    show _ - _ ∈ _
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun b hb' => ?_
    exact Congr.mul_left (hb _) (hcir _ (by have := Finset.mem_range.1 hb'; omega))
  refine h.trans (Congr.of_eq ?_)
  rw [Finset.sum_eq_single (n - 1 - a) (fun b hb' hne => ?_) (fun h => ?_)]
  · split_ifs with h₁ h₂ h₂
    · rw [show n - 1 - a - (n - 1 - a) = 0 by omega, hb0, one_mul]
    · omega
    · omega
    · rw [mul_zero]
  · have := Finset.mem_range.1 hb'
    rw [if_neg (by omega), mul_zero]
  · exact absurd (Finset.mem_range.2 (by omega)) h

/-- `[E_i F_i] = [F_i E_i] + [n] [1]` at a weight with `⟨h_i, λ⟩ = n ≥ 0`. -/
lemma ofPath_pos_neg_of_nonneg (hn : R.coroot i lam = n)
    (h : lam + R.seqWeight [pos i, neg i] = lam) (h' : lam + R.seqWeight [neg i, pos i] = lam) :
    K0.ofPath (S := presentation R P) [pos i, neg i] h = K0.ofPath [neg i, pos i] h' +
      qInt (KLR.qUnit (D.d i)) (n : ℤ) • K0.one (presentation R P) lam := by
  set dt := dotAt k R [] (pos i) [neg i] with hdt
  set cp := (quiver R).slice k [] (cap (pos i)) [] with hcp
  set cu := (quiver R).slice k [] (cup (pos i)) [] with hcu
  have hbub : ∀ j, counterclockwiseBubble k R i lam j ∈ (quiver R).diagrams k [] [] := fun j =>
    homogeneousDiagrams_le _ _ _ _ (counterclockwiseBubble_mem i lam j)
  have hprod : ∀ b a, cu * dt ^ b * (dt ^ a * cp) = clockwiseCircle k R i (b + a) := fun b a => by
    simp [clockwiseCircle, hcu, hcp, hdt, dotAt, pow_add, mul_assoc]
  have hb0 : ∀ _ : 1 ≤ n, counterclockwiseBubble k R i lam 0 =
      1 := fun _ => by
    rw [counterclockwiseBubble, if_neg (by omega), fakeCounterclockwiseBubble]
  have hz : (-R.coroot i lam).toNat = 0 := by omega
  have hN : (R.coroot i lam).toNat = n := by omega
  refine ofPath_eq_add_qInt (D.d i) n h h' (f := crossEF k R i i) (g := -crossFE k R i i)
    (u := fun a => dt ^ a * cp)
    (v := fun a => ∑ b ∈ Finset.range (n - a),
      counterclockwiseBubble k R i lam (n - 1 - a - b) * cu * dt ^ b)
    ?_ (neg_mem ?_) (fun a _ => ?_) (fun a ha => Submodule.sum_mem _ fun b hb => ?_) ?_ ?_
    (fun a ha => ?_) (fun a ha c hc => ?_)
  · simpa [CartanDatum.dot] using crossEF_mem (k := k) (R := R) lam i i
  · simpa [CartanDatum.dot] using crossFE_mem (k := k) (R := R) lam i i
  · refine mul_mem_homogeneousDiagrams
      (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [neg i] rfl) a)
      (slice_mem_homogeneous [] (cap (pos i)) [] rfl rfl rfl) ?_
    simp [degree, SignedIndex.sign, SignedIndex.index, hn]
    ring
  · have := Finset.mem_range.1 hb
    refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (counterclockwiseBubble_mem i lam _)
      (slice_mem_homogeneous [] (cup (pos i)) [] rfl rfl rfl) rfl)
      (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [neg i] rfl) b) ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp [degree, SignedIndex.sign, SignedIndex.index, hn]
    ring
  · refine ((Congr.of_eq ?_).trans
      (congr_of_localRelation (LocalRelation.decomposeEF (R := R) (P := P) lam i)).symm)
    rw [hN, mul_neg]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun a _ => ?_)
    simp only [Finset.mul_sum, hdt, hcp, hcu, mul_assoc]
  · refine ((Congr.of_eq ?_).trans
      (congr_of_localRelation (LocalRelation.decomposeFE (R := R) (P := P) lam i)).symm)
    simp [hz]
  · simp only [Finset.sum_mul, mul_assoc _ cu, mul_assoc (counterclockwiseBubble k R i lam _),
      hprod]
    simpa using sum_bubble_mul_congr hbub (hb0 (by omega))
      (fun m => clockwise_step hn) ha (le_refl a)
  · simp only [Finset.sum_mul, mul_assoc _ cu, mul_assoc (counterclockwiseBubble k R i lam _),
      hprod]
    simpa [hc.ne] using sum_bubble_mul_congr hbub (hb0 (by omega))
      (fun m => clockwise_step hn) ha hc.le

/-- `[F_i E_i] = [E_i F_i] + [n] [1]` at a weight with `⟨h_i, λ⟩ = -n ≤ 0`. -/
lemma ofPath_neg_pos_of_nonpos (hn : R.coroot i lam = -(n : ℤ))
    (h : lam + R.seqWeight [pos i, neg i] = lam) (h' : lam + R.seqWeight [neg i, pos i] = lam) :
    K0.ofPath (S := presentation R P) [neg i, pos i] h' = K0.ofPath [pos i, neg i] h +
      qInt (KLR.qUnit (D.d i)) (n : ℤ) • K0.one (presentation R P) lam := by
  set dt := dotAt k R [neg i] (pos i) [] with hdt
  set cp := (quiver R).slice k [] (cap (neg i)) [] with hcp
  set cu := (quiver R).slice k [] (cup (neg i)) [] with hcu
  have hbub : ∀ j, clockwiseBubble k R i lam j ∈ (quiver R).diagrams k [] [] := fun j =>
    homogeneousDiagrams_le _ _ _ _ (clockwiseBubble_mem i lam j)
  have hprod : ∀ b a, cu * dt ^ b * (dt ^ a * cp) = counterclockwiseCircle k R i (b + a) :=
    fun b a => by simp [counterclockwiseCircle, hcu, hcp, hdt, dotAt, pow_add, mul_assoc]
  have hb0 : ∀ _ : 1 ≤ n, clockwiseBubble k R i lam 0 = 1 := fun _ => by
    rw [clockwiseBubble, if_neg (by omega), fakeClockwiseBubble]
  have hz : (R.coroot i lam).toNat = 0 := by omega
  have hN : (-R.coroot i lam).toNat = n := by omega
  refine ofPath_eq_add_qInt (D.d i) n h' h (f := crossFE k R i i) (g := -crossEF k R i i)
    (u := fun a => dt ^ a * cp)
    (v := fun a => ∑ b ∈ Finset.range (n - a),
      clockwiseBubble k R i lam (n - 1 - a - b) * cu * dt ^ b)
    ?_ (neg_mem ?_) (fun a _ => ?_) (fun a ha => Submodule.sum_mem _ fun b hb => ?_) ?_ ?_
    (fun a ha => ?_) (fun a ha c hc => ?_)
  · simpa [CartanDatum.dot] using crossFE_mem (k := k) (R := R) lam i i
  · simpa [CartanDatum.dot] using crossEF_mem (k := k) (R := R) lam i i
  · refine mul_mem_homogeneousDiagrams
      (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [neg i] (pos i) [] rfl) a)
      (slice_mem_homogeneous [] (cap (neg i)) [] rfl rfl rfl) ?_
    simp [degree, SignedIndex.sign, SignedIndex.index, hn]
    ring
  · have := Finset.mem_range.1 hb
    refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (clockwiseBubble_mem i lam _)
      (slice_mem_homogeneous [] (cup (neg i)) [] rfl rfl rfl) rfl)
      (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [neg i] (pos i) [] rfl) b) ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp [degree, SignedIndex.sign, SignedIndex.index, hn]
    ring
  · refine ((Congr.of_eq ?_).trans
      (congr_of_localRelation (LocalRelation.decomposeFE (R := R) (P := P) lam i)).symm)
    rw [hN, mul_neg]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun a _ => ?_)
    simp only [Finset.mul_sum, hdt, hcp, hcu, mul_assoc]
  · refine ((Congr.of_eq ?_).trans
      (congr_of_localRelation (LocalRelation.decomposeEF (R := R) (P := P) lam i)).symm)
    simp [hz]
  · simp only [Finset.sum_mul, mul_assoc _ cu, mul_assoc (clockwiseBubble k R i lam _), hprod]
    simpa using sum_bubble_mul_congr hbub (hb0 (by omega))
      (fun m => counterclockwise_step hn) ha (le_refl a)
  · simp only [Finset.sum_mul, mul_assoc _ cu, mul_assoc (clockwiseBubble k R i lam _), hprod]
    simpa [hc.ne] using sum_bubble_mul_congr hbub (hb0 (by omega))
      (fun m => counterclockwise_step hn) ha hc.le

/-- `[E_i F_i] = [F_i E_i] + [⟨h_i, λ⟩] [1_λ]`. -/
theorem ofPath_pos_neg (h : lam + R.seqWeight [pos i, neg i] = lam)
    (h' : lam + R.seqWeight [neg i, pos i] = lam) :
    K0.ofPath (S := presentation R P) [pos i, neg i] h = K0.ofPath [neg i, pos i] h' +
      qInt (KLR.qUnit (D.d i)) (R.coroot i lam) • K0.one (presentation R P) lam := by
  obtain ⟨n, hn | hn⟩ := (R.coroot i lam).eq_nat_or_neg
  · rw [hn]
    exact ofPath_pos_neg_of_nonneg hn h h'
  · rw [hn, qInt_neg, neg_smul, ofPath_neg_pos_of_nonpos hn h h', add_neg_cancel_right]

end decomposition

end CategorifiedQuantumGroup

end Canon

end
