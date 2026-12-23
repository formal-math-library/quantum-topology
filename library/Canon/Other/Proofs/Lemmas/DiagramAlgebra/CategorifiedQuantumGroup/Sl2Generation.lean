import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Sl2
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Straightening
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ShiftBy

/-!
# Generation of the completed categorified quantum group of `sl₂` by two divided powers

Every 1-morphism from `n` to `m` is a summand of a finite sum of shifts of the products
`F^(b) E^(a) 1_n`, and likewise of the products `E^(a) F^(b) 1_n`, with `n + 2 a - 2 b = m`.
For `0 ≤ n + m` the products of the first kind all satisfy `b - a ≤ n`, and for `n + m ≤ 0` those
of the second kind satisfy `n ≤ b - a`: these are the canonical 1-morphisms. The ring and the
parameters are arbitrary.

## Main statements

* `Canon.CategorifiedQuantumGroup.isSummandOfSum_divFE`
* `Canon.CategorifiedQuantumGroup.isSummandOfSum_divEF`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

namespace TwoPresentation

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam mu : X}

namespace Completion

/-- Every object is a summand of a sum of shifted paths. -/
lemma isSummandOfSum_of (M : Completion S lam mu) :
    IsSummandOfSum (fun N => ∃ A : S.ShiftedPath lam mu, N = Completion.of A) M := by
  classical
  obtain ⟨⟨ι, X⟩, p, hp⟩ := M
  let M : Completion S lam mu := ⟨⟨ι, X⟩, p, hp⟩
  let e := Mat_.isoBiproductEmbedding (⟨ι, X⟩ : Mat_ (S.ShiftedPath lam mu))
  let f : ι → Mat_ (S.ShiftedPath lam mu) := fun i => (Mat_.embedding _).obj (X i)
  refine ⟨ι, inferInstance, fun i => Completion.of (X i),
    fun i => Karoubi.decompId_i M ≫ (toKaroubi _).map (e.hom ≫ Limits.biproduct.π f i),
    fun i => (toKaroubi _).map (Limits.biproduct.ι f i ≫ e.inv) ≫ Karoubi.decompId_p M,
    fun i => ⟨X i, rfl⟩, ?_⟩
  have h1 : ∑ i, (e.hom ≫ Limits.biproduct.π f i) ≫ Limits.biproduct.ι f i ≫ e.inv = 𝟙 _ :=
    calc _ = e.hom ≫ (∑ i, Limits.biproduct.π f i ≫ Limits.biproduct.ι f i) ≫ e.inv := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, f]
      _ = e.hom ≫ e.inv := by
          rw [Limits.biproduct.total]
          exact congrArg _ (Category.id_comp _)
      _ = 𝟙 _ := e.hom_inv_id
  calc _ = Karoubi.decompId_i M ≫ (toKaroubi _).map
        (∑ i, (e.hom ≫ Limits.biproduct.π f i) ≫ Limits.biproduct.ι f i ≫ e.inv) ≫
          Karoubi.decompId_p M := by
        rw [(toKaroubi _).map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(toKaroubi _).map_comp]
        exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    _ = Karoubi.decompId_i M ≫ Karoubi.decompId_p M := by
        rw [h1, (toKaroubi _).map_id]
        exact congrArg _ (Category.id_comp _)
    _ = 𝟙 M := (Karoubi.decompId M).symm

end Completion

end TwoPresentation

namespace CategorifiedQuantumGroup

open TwoPresentation SignedIndex

variable {k : Type*} [CommRing k] {P : KLRParameters (CartanDatum.typeA 1) k} {n m : ℤ}

/-- The length of the symmetrising integer of `sl₂` is one. -/
lemma typeA_one_d (i : Fin 1) : (CartanDatum.typeA 1).d i = 1 := by
  have h := (CartanDatum.typeA 1).dot_self i
  obtain rfl := Subsingleton.elim i 0
  simp [CartanDatum.typeA, CartanDatum.dot, CartanMatrix.A] at h ⊢

/-- The composite of a power of `s` and a power of `r` is a summand of a sum of shifts of the
composite of the two divided powers, of which the largest shift is a retract of it. -/
lemma exists_dividedPower_hcomp_decomposition (s r : SignedIndex (Fin 1)) (d c : ℕ) {l : ℤ}
    (h₁ : l + sl2RootDatum.seqWeight (List.replicate d s) = m)
    (h₂ : n + sl2RootDatum.seqWeight (List.replicate c r) = l)
    (A : (presentation sl2RootDatum P).ShiftedPath n m)
    (hA : A.path = List.replicate d s ++ List.replicate c r) :
    IsSummandOfSum (fun N => ∃ t : ℤ, t ≤ A.shift + (d.choose 2 + c.choose 2 : ℕ) ∧
        Nonempty (N ≅ (Completion.hcomp (dividedPower sl2RootDatum P s d h₁)
          (dividedPower sl2RootDatum P r c h₂)).shiftBy t)) (Completion.of A) ∧
      IsSummandOfSum (fun N => N = Completion.of A) ((Completion.hcomp
        (dividedPower sl2RootDatum P s d h₁) (dividedPower sl2RootDatum P r c h₂)).shiftBy
          (A.shift + (d.choose 2 + c.choose 2 : ℕ))) := by
  obtain ⟨hs, hs'⟩ := exists_dividedPower_decomposition (P := P) s d h₁ A.shift
  obtain ⟨hr, hr'⟩ := exists_dividedPower_decomposition (P := P) r c h₂ 0
  simp only [typeA_one_d, Nat.cast_one, one_mul, zero_add] at hs hs' hr hr'
  let e : Completion.of A ≅ Completion.hcomp
      (Completion.of (⟨List.replicate d s, h₁, A.shift⟩ :
        (presentation sl2RootDatum P).ShiftedPath l m))
      (Completion.of (⟨List.replicate c r, h₂, 0⟩ :
        (presentation sl2RootDatum P).ShiftedPath n l)) :=
    eqToIso (congrArg Completion.of (ShiftedPath.ext' hA (add_zero _).symm)) ≪≫
      (Completion.hcompOfIso _ _).symm
  let F := dividedPower sl2RootDatum P s d h₁
  let G := dividedPower sl2RootDatum P r c h₂
  let j : ∀ t t' : ℤ, Completion.hcomp (F.shiftBy t) (G.shiftBy t') ≅
      (Completion.hcomp F G).shiftBy (t' + t) := fun t t' =>
    K0.hcompShiftLeftIso _ _ _ ≪≫
      (Completion.shiftEquivalence t).functor.mapIso (K0.hcompShiftRightIso _ _ _) ≪≫
        Completion.shiftByShiftByIso _ _ _ rfl _
  constructor
  · refine (IsSummandOfSum.of_iso e (s := fun N => N = _) rfl).trans ?_
    rintro N rfl
    refine hs.completionHcomp hr ?_
    rintro B B' ⟨t, ht, ⟨i⟩⟩ ⟨t', ht', ⟨i'⟩⟩
    exact ⟨t' + t, by omega, ⟨(Completion.rightComposition B').mapIso i ≪≫
      (Completion.leftComposition _).mapIso i' ≪≫ j t t'⟩⟩
  · refine (IsSummandOfSum.of_iso (eqToIso (congrArg (fun x : ℤ =>
      (Completion.hcomp F G).shiftBy x) (by push_cast; ring)) ≪≫ (j _ _).symm)
        (s := fun N => N = Completion.hcomp (F.shiftBy (A.shift + (d.choose 2 : ℕ)))
          (G.shiftBy (c.choose 2 : ℕ))) rfl).trans fun N hN => hN ▸ (hs'.completionHcomp hr'
            (r := fun N' => N' = Completion.hcomp
              (Completion.of (⟨List.replicate d s, h₁, A.shift⟩ :
                (presentation sl2RootDatum P).ShiftedPath l m))
              (Completion.of (⟨List.replicate c r, h₂, 0⟩ :
                (presentation sl2RootDatum P).ShiftedPath n l)))
            fun B B' hB hB' => hB ▸ hB' ▸ rfl).trans
              fun N' hN' => hN' ▸ .of_iso e.symm rfl

/-- A shifted sequence is a summand of a sum of shifts of products `F^(b) E^(a) 1_n` with `a + b`
less than its length, or equal to it and then of shift at most its own shift plus
`(a choose 2) + (b choose 2)`. -/
lemma isSummandOfSum_of_divFE (A : (presentation sl2RootDatum P).ShiftedPath n m) :
    IsSummandOfSum (fun N => ∃ (a b : ℕ) (h : n + 2 * a - 2 * b = m) (t : ℤ),
      Nonempty (N ≅ (divFE P a b h).shiftBy t) ∧
        ((a + b = A.path.length ∧ t ≤ A.shift + (a.choose 2 + b.choose 2 : ℕ)) ∨
          a + b < A.path.length)) (Completion.of A) := by
  refine ((isSummandOfSum_sorted (neg 0) A fun s _ => ?_).map (t := fun N => ∃ B :
      (presentation sl2RootDatum P).ShiftedPath n m, N = Completion.of B ∧
        (∃ d c, B.path = List.replicate d (neg 0) ++ List.replicate c (pos 0)) ∧ Descends B A)
    (Mat_.embedding _ ⋙ toKaroubi _) fun B h => ⟨B, rfl, h⟩).trans ?_
  · cases s with
    | pos i => exact Or.inr (congrArg pos (Subsingleton.elim i 0))
    | neg i => exact Or.inl (congrArg neg (Subsingleton.elim i 0))
  rintro N ⟨B, rfl, ⟨d, c, hB⟩, hd⟩
  have h := B.weight_eq
  rw [hB] at h
  simp only [quiver_pathWeight, RootDatum.seqWeight_append, RootDatum.seqWeight_replicate] at h
  have hm : n + 2 * (c : ℤ) - 2 * (d : ℤ) = m := by
    simp [sl2RootDatum] at h
    omega
  refine (exists_dividedPower_hcomp_decomposition (neg 0) (pos 0) d c (l := n + 2 * c)
    (by simp [sl2RootDatum]; omega) (by simp [sl2RootDatum]; omega) B hB).1.mono
      fun N ⟨t, ht, hN⟩ => ⟨c, d, hm, t, hN, ?_⟩
  have hlen : B.path.length = d + c := by simp [hB]
  rcases hd with ⟨e, e'⟩ | hd
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (by omega)

/-- A shifted sequence is a summand of a sum of shifts of products `E^(a) F^(b) 1_n` with `a + b`
less than its length, or equal to it and then of shift at most its own shift plus
`(a choose 2) + (b choose 2)`. -/
lemma isSummandOfSum_of_divEF (A : (presentation sl2RootDatum P).ShiftedPath n m) :
    IsSummandOfSum (fun N => ∃ (a b : ℕ) (h : n + 2 * a - 2 * b = m) (t : ℤ),
      Nonempty (N ≅ (divEF P a b h).shiftBy t) ∧
        ((a + b = A.path.length ∧ t ≤ A.shift + (a.choose 2 + b.choose 2 : ℕ)) ∨
          a + b < A.path.length)) (Completion.of A) := by
  refine ((isSummandOfSum_sorted (pos 0) A fun s _ => ?_).map (t := fun N => ∃ B :
      (presentation sl2RootDatum P).ShiftedPath n m, N = Completion.of B ∧
        (∃ d c, B.path = List.replicate d (pos 0) ++ List.replicate c (neg 0)) ∧ Descends B A)
    (Mat_.embedding _ ⋙ toKaroubi _) fun B h => ⟨B, rfl, h⟩).trans ?_
  · cases s with
    | pos i => exact Or.inl (congrArg pos (Subsingleton.elim i 0))
    | neg i => exact Or.inr (congrArg neg (Subsingleton.elim i 0))
  rintro N ⟨B, rfl, ⟨d, c, hB⟩, hd⟩
  have h := B.weight_eq
  rw [hB] at h
  simp only [quiver_pathWeight, RootDatum.seqWeight_append, RootDatum.seqWeight_replicate] at h
  have hm : n + 2 * (d : ℤ) - 2 * (c : ℤ) = m := by
    simp [sl2RootDatum] at h
    omega
  refine (exists_dividedPower_hcomp_decomposition (pos 0) (neg 0) d c (l := n - 2 * c)
    (by simp [sl2RootDatum]; omega) (by simp [sl2RootDatum]; omega) B hB).1.mono
      fun N ⟨t, ht, hN⟩ => ⟨d, c, hm, t, hN, ?_⟩
  have hlen : B.path.length = d + c := by simp [hB]
  rcases hd with ⟨e, e'⟩ | hd
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (by omega)

/-- The largest shift of `F^(b) E^(a) 1_n` is a retract of an unshifted sequence of length
`a + b`. -/
lemma isSummandOfSum_top_divFE (a b : ℕ) (h : n + 2 * a - 2 * b = m) :
    IsSummandOfSum (fun N => ∃ A : (presentation sl2RootDatum P).ShiftedPath n m,
        N = Completion.of A ∧ A.path.length = a + b ∧ A.shift = 0)
      ((divFE P a b h).shiftBy (a.choose 2 + b.choose 2 : ℕ)) := by
  let A : (presentation sl2RootDatum P).ShiftedPath n m :=
    ⟨List.replicate b (neg 0) ++ List.replicate a (pos 0), by simp [sl2RootDatum]; omega, 0⟩
  have h' := (exists_dividedPower_hcomp_decomposition (neg 0) (pos 0) b a (l := n + 2 * a)
    (by simp [sl2RootDatum]; omega) (by simp [sl2RootDatum]; omega) A rfl).2
  rw [show A.shift + ((b.choose 2 + a.choose 2 : ℕ) : ℤ) = (a.choose 2 + b.choose 2 : ℕ) by
    simp [A]; ring] at h'
  exact h'.mono fun N hN => ⟨A, hN, by simp [A]; omega, rfl⟩

/-- The largest shift of `E^(a) F^(b) 1_n` is a retract of an unshifted sequence of length
`a + b`. -/
lemma isSummandOfSum_top_divEF (a b : ℕ) (h : n + 2 * a - 2 * b = m) :
    IsSummandOfSum (fun N => ∃ A : (presentation sl2RootDatum P).ShiftedPath n m,
        N = Completion.of A ∧ A.path.length = a + b ∧ A.shift = 0)
      ((divEF P a b h).shiftBy (a.choose 2 + b.choose 2 : ℕ)) := by
  let A : (presentation sl2RootDatum P).ShiftedPath n m :=
    ⟨List.replicate a (pos 0) ++ List.replicate b (neg 0), by simp [sl2RootDatum]; omega, 0⟩
  have h' := (exists_dividedPower_hcomp_decomposition (pos 0) (neg 0) a b (l := n - 2 * b)
    (by simp [sl2RootDatum]; omega) (by simp [sl2RootDatum]; omega) A rfl).2
  rw [show A.shift + ((a.choose 2 + b.choose 2 : ℕ) : ℤ) = (a.choose 2 + b.choose 2 : ℕ) by
    simp [A]] at h'
  exact h'.mono fun N hN => ⟨A, hN, by simp [A], rfl⟩

/-- Every 1-morphism is a summand of a sum of shifts of products `F^(b) E^(a) 1_n`. When
`0 ≤ n + m` these all satisfy `b - a ≤ n`, so they are canonical 1-morphisms. -/
theorem isSummandOfSum_divFE (M : (presentation sl2RootDatum P).Completion n m) :
    IsSummandOfSum (fun N => ∃ (a b : ℕ) (h : n + 2 * a - 2 * b = m) (t : ℤ),
      Nonempty (N ≅ (divFE P a b h).shiftBy t)) M :=
  (Completion.isSummandOfSum_of M).trans fun _ ⟨A, hA⟩ => hA ▸
    (isSummandOfSum_of_divFE A).mono fun _ ⟨a, b, h, t, hN, _⟩ => ⟨a, b, h, t, hN⟩

/-- Every 1-morphism is a summand of a sum of shifts of products `E^(a) F^(b) 1_n`. When
`n + m ≤ 0` these all satisfy `n ≤ b - a`, so they are canonical 1-morphisms. -/
theorem isSummandOfSum_divEF (M : (presentation sl2RootDatum P).Completion n m) :
    IsSummandOfSum (fun N => ∃ (a b : ℕ) (h : n + 2 * a - 2 * b = m) (t : ℤ),
      Nonempty (N ≅ (divEF P a b h).shiftBy t)) M :=
  (Completion.isSummandOfSum_of M).trans fun _ ⟨A, hA⟩ => hA ▸
    (isSummandOfSum_of_divEF A).mono fun _ ⟨a, b, h, t, hN, _⟩ => ⟨a, b, h, t, hN⟩

end CategorifiedQuantumGroup

end Canon
