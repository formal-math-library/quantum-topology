import Canon.Other.Proofs.Lemmas.Category.GradedProjective.InducedLocal
import Mathlib.Order.Interval.Set.Fin

/-!
# Stratified families of graded projective modules

A finite family of modules stratifies the algebra when their idempotents generate the unit ideal
and, modulo the maps through the earlier members, each member has no endomorphisms of negative
degree and only scalars in degree zero. Induction along a map of graded algebras and outer tensor
products keep this.

## Main definitions

* `Canon.GradedProjective.IsScalarModulo`: only scalars in degrees at most zero, modulo an ideal.
* `Canon.GradedProjective.IsStratified`: a stratified family.
* `Canon.GradedProjective.layerAnnihilator`: the scalars that vanish in a layer.

## Main statements

* `Canon.GradedProjective.IsScalarModulo.map`, `Canon.GradedProjective.IsScalarModulo.box`.
* `Canon.GradedProjective.IsLayered.isStratified`: layered lists give stratified families.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory TensorProduct

open scoped Classical

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜]

/-- Modulo `J`, the endomorphisms of `L` of negative degree vanish and those of degree zero are
scalars. -/
def IsScalarModulo (J : Submodule k A) (L : GradedProjective 𝒜) : Prop :=
  ∀ d ≤ (0 : ℤ), ∀ M ∈ endPiece L d,
    ∃ a : k, (d ≠ 0 → a = 0) ∧ ∀ p q, M p q - a • L.idem p q ∈ J

omit [SetLike.GradedMonoid 𝒜] in
lemma IsScalarModulo.mono {J J' : Submodule k A} {L : GradedProjective 𝒜}
    (h : IsScalarModulo J L) (hle : J ≤ J') : IsScalarModulo J' L := fun d hd M hM => by
  obtain ⟨a, ha, h'⟩ := h d hd M hM
  exact ⟨a, ha, fun p q => hle (h' p q)⟩

/-- A family whose idempotents generate the unit ideal and in which each member has only scalar
endomorphisms, in degrees at most zero, modulo the earlier members. -/
structure IsStratified {N : ℕ} (M : Fin N → GradedProjective 𝒜) : Prop where
  one_mem : (1 : A) ∈ entryIdeal (Set.range M)
  scalar : ∀ c, IsScalarModulo (entryIdeal (M '' Set.Iio c)) (M c)

/-- The scalars that kill a member modulo the earlier members. -/
def layerAnnihilator {N : ℕ} (M : Fin N → GradedProjective 𝒜) (c : Fin N) : Ideal k where
  carrier := {a | ∀ p q, a • (M c).idem p q ∈ entryIdeal (M '' Set.Iio c)}
  add_mem' ha hb p q := by rw [add_smul]; exact add_mem (ha p q) (hb p q)
  zero_mem' p q := by rw [zero_smul]; exact zero_mem _
  smul_mem' a b hb p q := by
    rw [smul_eq_mul, mul_smul]
    exact Submodule.smul_mem _ a (hb p q)

omit [SetLike.GradedMonoid 𝒜] in
lemma mem_layerAnnihilator {N : ℕ} {M : Fin N → GradedProjective 𝒜} {c : Fin N} {a : k} :
    a ∈ layerAnnihilator M c ↔ ∀ p q, a • (M c).idem p q ∈ entryIdeal (M '' Set.Iio c) :=
  Iff.rfl

/-- Each member of the list is scalar modulo the set and the earlier members. -/
def IsLayered : Set (GradedProjective 𝒜) → List (GradedProjective 𝒜) → Prop
  | _, [] => True
  | S, X :: l => IsScalarModulo (entryIdeal S) X ∧ IsLayered (insert X S) l

omit [SetLike.GradedMonoid 𝒜] in
lemma IsLayered.mono : ∀ {l : List (GradedProjective 𝒜)} {S T : Set (GradedProjective 𝒜)},
    IsLayered S l → S ⊆ T → IsLayered T l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, hST =>
    ⟨h.1.mono (entryIdeal_mono hST), h.2.mono (Set.insert_subset_insert hST)⟩

omit [SetLike.GradedMonoid 𝒜] in
lemma IsLayered.append : ∀ {l l' : List (GradedProjective 𝒜)} {S : Set (GradedProjective 𝒜)},
    IsLayered S l → IsLayered (S ∪ {X | X ∈ l}) l' → IsLayered S (l ++ l')
  | [], _, S, _, h' => h'.mono (by simp)
  | X :: l, _, _, h, h' => ⟨h.1, h.2.append (h'.mono (by
      intro Y hY
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff] at hY ⊢
      tauto))⟩

omit [SetLike.GradedMonoid 𝒜] in
lemma IsLayered.scalar_get : ∀ {l : List (GradedProjective 𝒜)} {S : Set (GradedProjective 𝒜)},
    IsLayered S l → ∀ c : Fin l.length,
      IsScalarModulo (entryIdeal (S ∪ l.get '' Set.Iio c)) (l.get c)
  | _ :: _, S, h, c => by
    cases c using Fin.cases with
    | zero => exact h.1.mono (entryIdeal_mono Set.subset_union_left)
    | succ c =>
      refine (h.2.scalar_get c).mono (entryIdeal_mono ?_)
      rintro Y ((rfl | hY) | ⟨b, hb, rfl⟩)
      · exact .inr ⟨⟨0, Nat.succ_pos _⟩, Fin.succ_pos c, rfl⟩
      · exact .inl hY
      · exact .inr ⟨b.succ, Fin.succ_lt_succ_iff.2 hb, rfl⟩

omit [SetLike.GradedMonoid 𝒜] in
/-- A layered list that generates the unit ideal is stratified. -/
theorem IsLayered.isStratified {l : List (GradedProjective 𝒜)} (h : IsLayered ∅ l)
    (h1 : (1 : A) ∈ entryIdeal {X | X ∈ l}) : IsStratified l.get where
  one_mem := entryIdeal_mono (fun X hX => List.mem_iff_get.1 hX) h1
  scalar c := by simpa using h.scalar_get c

section map

variable {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C] {ℬ : ℤ → Submodule k B}
  {𝒞 : ℤ → Submodule k C} [SetLike.GradedMonoid ℬ] [SetLike.GradedMonoid 𝒞]
  {φ : B →ₙₐ[k] C} (hφ : ∀ ⦃n : ℤ⦄ ⦃b : B⦄, b ∈ ℬ n → φ b ∈ 𝒞 n) {e : C}

/-- An induced module is scalar modulo an ideal that contains the induced ideal and the ideal
outside which the corner is induced. -/
theorem IsScalarModulo.map (h : SplitsModulo φ ℬ 𝒞 e) {L : GradedProjective ℬ}
    {J : Submodule k B} (hL : IsScalarModulo J L) {J' : Submodule k C}
    (hJ' : ∀ a b, ∀ x ∈ J', a * x * b ∈ J') (he : factorIdeal k e ≤ J')
    (hJ : ∀ x ∈ J, φ x ∈ J') : IsScalarModulo J' (mapObj φ hφ L) := by
  intro d hd M hM
  let f : Matrix L.index L.index C := M
  set E := L.idem.map φ
  have hE1 : E * f = f := hM.2.1
  have hE2 : f * E = f := hM.2.2
  have hE : E * f * E = f := by rw [hE1, hE2]
  have hl : ∀ p q, φ 1 * E p q = E p q := fun p q => by
    simp [E, ← map_mul]
  have hr : ∀ p q, E p q * φ 1 = E p q := fun p q => by
    simp [E, ← map_mul]
  have h1 : ∀ p q, φ 1 * f p q * φ 1 = f p q := fun p q => by
    rw [← hE]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  choose z hz hzf using fun p q => h.exists_split hφ (hM.1 p q) (h1 p q)
  let Z : Matrix L.index L.index B := Matrix.of z
  have hmem : L.idem * Z * L.idem ∈ endPiece L d := by
    refine ⟨fun p q => ?_, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, L.idem_mul_idem],
      by rw [Matrix.mul_assoc, L.idem_mul_idem]⟩
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine sum_mem fun b _ => sum_mem fun a _ => ?_
    have hzab : Z a b ∈ ℬ (L.deg a - L.deg b + d) := hz a b
    have := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (L.idem_mem p a) hzab)
      (L.idem_mem b q)
    have e' : L.deg p - L.deg a + (L.deg a - L.deg b + d) + (L.deg b - L.deg q) =
        L.deg p - L.deg q + d := by ring
    exact e' ▸ this
  obtain ⟨a, ha, hJmem⟩ := hL d hd _ hmem
  refine ⟨a, ha, fun (p q : L.index) => ?_⟩
  have h2 : (f - (L.idem * Z * L.idem).map φ) p q ∈ J' := by
    have e1 : f - (L.idem * Z * L.idem).map φ = E * (f - Z.map φ) * E := by
      rw [matrix_map_mul, matrix_map_mul, Matrix.mul_sub, Matrix.sub_mul, hE]
    rw [e1, Matrix.mul_apply]
    refine sum_mem fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact sum_mem fun _ _ => hJ' _ _ _ (he (hzf _ _))
  have h3 := hJ _ (hJmem p q)
  rw [map_sub, map_smul] at h3
  have h4 := add_mem h2 h3
  rw [Matrix.sub_apply, Matrix.map_apply, sub_add_sub_cancel] at h4
  exact h4

end map

section box

variable {B : Type*} [Ring B] [Algebra k B] {ℬ : ℤ → Submodule k B} [SetLike.GradedMonoid ℬ]

/-- An outer tensor product with a module that has only scalars in degrees at most zero. -/
theorem IsScalarModulo.box {J : Submodule k A} {X : GradedProjective 𝒜} {Y : GradedProjective ℬ}
    (hX : IsScalarModulo J X) (hY : IsScalarModulo (⊥ : Submodule k B) Y) :
    IsScalarModulo (Submodule.map₂ (TensorProduct.mk k A B) J ⊤) (boxObj X Y) := by
  intro d hd F hF
  set φ := NonUnitalAlgHom.id k (A ⊗[k] B)
  set T := Submodule.map₂ (TensorProduct.mk k A B) J ⊤
  let E : Matrix (X.index × Y.index) (X.index × Y.index) (A ⊗[k] B) := pairMatrix φ X.idem Y.idem
  suffices key : ∀ G ∈ Submodule.span k {G | ∃ j, ∃ M ∈ homPiece X X j,
      ∃ N ∈ homPiece Y Y (d - j), pairMatrix φ M N = G},
      ∃ a : k, (d ≠ 0 → a = 0) ∧ ∀ p q, G p q - a • E p q ∈ T from
    key _ (mem_span_pairMatrix hF)
  intro G hG
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨j, M, hM, N, hN, rfl⟩ := hG
    rcases lt_trichotomy (d - j) 0 with hj | hj | hj
    · obtain ⟨b, hb, hN'⟩ := hY _ hj.le N hN
      refine ⟨0, fun _ => rfl, fun p q => ?_⟩
      have h0 : N p.2 q.2 = 0 := by
        have := hN' p.2 q.2
        rw [hb hj.ne] at this
        simpa using this
      simp [h0]
    · obtain ⟨b, -, hN'⟩ := hY _ hj.le N hN
      obtain ⟨a, ha, hM'⟩ := hX j (by omega) M hM
      refine ⟨a * b, fun h => by rw [ha (by omega), zero_mul], fun p q => ?_⟩
      have h0 : N p.2 q.2 = b • Y.idem p.2 q.2 := sub_eq_zero.1 (by simpa using hN' p.2 q.2)
      have := Submodule.apply_mem_map₂ (TensorProduct.mk k A B) (hM' p.1 q.1)
        (Submodule.mem_top (x := b • Y.idem p.2 q.2))
      simpa [E, φ, h0, sub_tmul, smul_tmul', tmul_smul, smul_smul, smul_sub, mul_comm b a]
        using this
    · obtain ⟨a, ha, hM'⟩ := hX j (by omega) M hM
      refine ⟨0, fun _ => rfl, fun p q => ?_⟩
      have := Submodule.apply_mem_map₂ (TensorProduct.mk k A B) (hM' p.1 q.1)
        (Submodule.mem_top (x := N p.2 q.2))
      simpa [φ, ha (by omega)] using this
  | zero => exact ⟨0, fun _ => rfl, fun _ _ => by simp⟩
  | add G G' _ _ hG hG' =>
    obtain ⟨a, ha, h⟩ := hG
    obtain ⟨a', ha', h'⟩ := hG'
    refine ⟨a + a', fun hd => by rw [ha hd, ha' hd, add_zero], fun p q => ?_⟩
    rw [Matrix.add_apply, add_smul, add_sub_add_comm]
    exact add_mem (h p q) (h' p q)
  | smul c G _ hG =>
    obtain ⟨a, ha, h⟩ := hG
    refine ⟨c * a, fun hd => by rw [ha hd, mul_zero], fun p q => ?_⟩
    rw [Matrix.smul_apply, mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ c (h p q)

end box

end Canon.GradedProjective

end
