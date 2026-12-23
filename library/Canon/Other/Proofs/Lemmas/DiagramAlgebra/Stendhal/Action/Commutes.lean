import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Levels
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.CornerTower

/-!
# Invertible commutation in the tower of `T^lam`

At the block of a content `ν` two strands of different colours added at the far right pass each
other, and two of one colour `i` do up to `loopIndex`, that is `∑ lam m i - ∑ b, ν b a(i, b)`,
dotted copies of `T^lam(ν)`: the levels of the tower are corners of cyclotomic quotients over the
colours `I ⊕ Fin ℓ`.

## Main statements

* `Canon.Stendhal.Components.commutes_of_ne`: two different colours.
* `Canon.Stendhal.Components.commutes_self`: one colour.
-/

noncomputable section

namespace Canon.Stendhal.Components

universe u v

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- The index of the commutation of one colour at a content. -/
def loopIndex (D : CartanDatum I) (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ) (i : I) : ℤ :=
  ∑ m, (lam m i : ℤ) - ν.sum fun b c => (c : ℤ) * D.a i b

variable {P lam}

/-- It is the degree of the loops in the cyclotomic quotient over the colours `I ⊕ Fin ℓ`. -/
lemma loopDegree_finContent [Fintype I] (ν : I →₀ ℕ) {n : ℕ} (h : KLR.size ν + ℓ = n) (i : I) :
    KLR.SizeAlgebra.loopDegree ((redDatum D (redValue lam)).comap (finColour I ℓ)) (finPoly k)
      (Sum.inl i) (finContent ν h).1 = loopIndex D lam ν i := by
  rw [KLR.SizeAlgebra.loopDegree, Fintype.sum_sum_type, loopIndex,
    Finsupp.sum_fintype _ _ (by simp)]
  have hl : ∀ b : I, (finContent (ℓ := ℓ) ν h).1 (Sum.inl b) = ν b := fun b => by
    simp [finContent, Finsupp.mapDomain_apply Sum.inl_injective]
  have hr : ∀ m : Fin ℓ, (finContent ν h).1 (Sum.inr m) = 1 := fun m => by
    simp [finContent, Finsupp.mapDomain_of_notMem_range, Finsupp.single_apply]
  simp only [hl, hr, CartanDatum.comap, redDatum, finColour, Function.Embedding.coeFn_mk,
    Sum.map_inl, Sum.map_inr, id_eq, finPoly, Sum.elim_inl, Polynomial.natDegree_one]
  have : ∀ m : Fin ℓ, redValue lam (m : ℕ) i = lam m i := fun m => redValue_fin rfl i
  simp [this]
  ring

variable {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (R : RootDatum D X)
  (Λ : X)

/-- With no strands at all there is nothing to commute. -/
lemma commutes_of_size_eq_zero {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = 0) (i j : I) :
    (tower P lam R Λ).Commutes i j (contentBlock ν) 0 := by
  have hν : ν = 0 := (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp)
    ((Multiset.card_eq_zero.1 (show KLR.size ν = 0 by omega)).trans (map_zero _).symm)
  subst hν
  have hℓ : ℓ = 0 := by omega
  intro V _ _ β hβ c _
  have h1 : ∀ b, (tower P lam R Λ).block (contentBlock 0) * b * (tower P lam R Λ).e i = 0 :=
    fun b => by
      funext μ
      show (if contentBlock μ = contentBlock 0 then 1 else 0) * b μ * shift P lam i 1 μ = 0
      split_ifs with hμ
      · rw [contentBlock_injective hμ, shift_apply_eq_zero (by simp), mul_zero]
      · rw [zero_mul, zero_mul]
  have h2 : ∀ p, shift P lam j ((tower P lam R Λ).block (contentBlock 0)) * p *
      (tower P lam R Λ).e i = 0 := fun p => by
    refine ext_shift (i := j) (fun μ hμ => ?_) fun ν => ?_
    · simp [shift_apply_eq_zero hμ]
    · rw [Pi.mul_apply, Pi.mul_apply, shift_apply_add]
      show TensorProductAlgebra.addStrand ν P lam j
        (if contentBlock ν = contentBlock 0 then 1 else 0) * _ * _ = 0
      split_ifs with hν
      · obtain rfl := contentBlock_injective hν
        have hz : TensorProductAlgebra.addStrand (0 : I →₀ ℕ) P lam j 1 = 0 := by
          rw [← sum_e, map_sum]
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [TensorProductAlgebra.e, TensorProductAlgebra.addStrand_ofStendhal, Placement.hom_e,
              Placement.idem,
            sum_lastBlack_context, ← TensorProductAlgebra.e]
          refine TensorProductAlgebra.e_eq_zero_of_isViolated P lam ⟨j, [], ?_⟩
          have : w.1 = [] := List.length_eq_zero_iff.1 (w.length_eq.trans (by simp [hℓ, KLR.size]))
          show w.1 ++ [some j] = _
          rw [this]
          rfl
        rw [hz, zero_mul, zero_mul]
      · rw [map_zero, zero_mul, zero_mul]
  refine ⟨(0, 0), ⟨fun _ => rfl, fun m => m.elim0, fun b q => ?_, fun m => m.elim0⟩, ?_⟩
  · show 0 + _ = _
    rw [zero_add, ← hβ.block_mul, ← hβ.mul_e, h1, map_zero]
    exact Finset.sum_eq_zero fun m _ => m.elim0
  · rintro ⟨f, d⟩ ⟨hf, -, -, -⟩
    refine Prod.ext (LinearMap.ext fun p => ?_) (funext fun m => m.elim0)
    rw [← hf p, show (tower P lam R Λ).shift = shift P lam from rfl, h2, map_zero]
    rfl

variable [Fintype I]

open KLR.SizeAlgebra

/-- The strand's idempotent with a power of its dot, in one level. -/
lemma levelMap_dot_pow (n : ℕ) (i : I) : ∀ l : ℕ, levelMap P lam (n + 1)
      (cyclotomicMk (finP P lam) (n + 1) (finPoly k)
        (KLR.SizeAlgebra.X (finP P lam) n ^ l * colour (finP P lam) n (Sum.inl i))) =
    levelIdem P lam (n + 1) * ((tower P lam R Λ).e i * (tower P lam R Λ).dot i ^ l)
  | 0 => by
    rw [pow_zero, one_mul, pow_zero, mul_one, levelMap_colour]
    show _ = _ * shift P lam i 1
    rw [levelIdem_mul_shift, mul_one]
  | l + 1 => by
    have hc := (commute_cornerIdem_X (P := finP P lam) (n := n + 1) (O := orderedLists I ℓ)
      n).mul_right (commute_cornerIdem_colour n (Sum.inl i))
    rw [pow_succ, show KLR.SizeAlgebra.X (finP P lam) n ^ l * KLR.SizeAlgebra.X (finP P lam) n *
        colour (finP P lam) n (Sum.inl i) = KLR.SizeAlgebra.X (finP P lam) n ^ l *
          colour (finP P lam) n (Sum.inl i) * (KLR.SizeAlgebra.X (finP P lam) n *
            colour (finP P lam) n (Sum.inl i)) by
      rw [mul_assoc _ (colour (finP P lam) n (Sum.inl i)), ← mul_assoc (colour (finP P lam) n _),
        ← (commute_X_colour n n _).eq,
        mul_assoc _ (colour (finP P lam) n (Sum.inl i)) (colour _ _ _),
        colour_mul_self, ← mul_assoc]]
    funext μ
    rw [levelMap_mk, sizeCornerMap_mul_of_commute hc.symm, ← levelMap_mk, ← levelMap_mk,
      levelMap_dot_pow n i l, levelMap_dot, ← Pi.mul_apply,
      mul_assoc (levelIdem P lam (n + 1)), ← mul_assoc (_ * _) (levelIdem P lam (n + 1)),
      ← (commute_levelIdem _).eq, ← mul_assoc (levelIdem P lam (n + 1)),
      ← mul_assoc (levelIdem P lam (n + 1)) (levelIdem P lam (n + 1))]
    have he : levelIdem P lam (n + 1) * levelIdem P lam (n + 1) = levelIdem P lam (n + 1) :=
      funext fun μ => by rw [Pi.mul_apply, levelIdem]; split_ifs <;> simp
    rw [he]
    simp only [mul_assoc]
    rw [pow_succ]
    rfl

/-- The middle red dots below a black last strand. -/
lemma mul_redDots_mul_colour (n : ℕ) (i : I) (W : LevelAlgebra P lam (n + 2)) (m : Fin ℓ) :
    W * cyclotomicMk (finP P lam) (n + 2) (finPoly k) (redDots P lam (n + 2) m) *
        cyclotomicMk (finP P lam) (n + 2) (finPoly k) (colour (finP P lam) (n + 1) (Sum.inl i)) =
      W * cyclotomicMk (finP P lam) (n + 2) (finPoly k) (colour (finP P lam) (n + 1) (Sum.inl i)) *
        addStrandQuot (finP P lam) (n + 1) (finPoly k)
          (cyclotomicMk (finP P lam) (n + 1) (finPoly k) (redDots P lam (n + 1) m)) := by
  rw [mul_assoc, mul_assoc, addStrandQuot_mk, ← map_mul, ← map_mul,
    ← addStrand_redDots_mul_colour, (commute_addStrand_colour _ _).eq]

/-- The levels around a content are corners of cyclotomic quotients. -/
theorem isCornerModel {ν : I →₀ ℕ} {n : ℕ} (h : KLR.size ν + ℓ = n + 1) :
    IsCornerModel (P := finP P lam) (a := finPoly k) (tower P lam R Λ) (Sum.inl : I → I ⊕ Fin ℓ)
      (orderedLists I ℓ)
      (Set.range fun m =>
        cyclotomicMk (finP P lam) (n + 1) (finPoly k) (redDots P lam (n + 1) m))
      (finContent ν h) (contentBlock ν) (levelMap P lam n) (levelMap P lam (n + 1))
      (levelMap P lam (n + 2)) where
  q_corner := levelMap_levelCorner_mul_mul
  q_mul := levelMap_mul
  q_range b := by rw [levelMap_one]; exact exists_levelMap_eq b
  q_weight := levelMap_weightIdem R Λ h
  q_shift := levelMap_addStrandQuot_mul_colour
  q_dot i l := by rw [levelMap_one, levelMap_dot_pow R Λ]
  r_corner := levelMap_levelCorner_mul_mul
  r_mul := levelMap_mul
  r_range b := by rw [levelMap_one]; exact exists_levelMap_eq b
  r_shift := levelMap_addStrandQuot_mul_colour
  r_dot i l := by rw [levelMap_one, levelMap_dot_pow R Λ]
  r_cross i j := by rw [mul_assoc, levelMap_one, levelMap_cross]; rfl
  q_zero := by
    rintro _ ⟨m, rfl⟩ u
    exact levelMap_eq_zero_of_mem (Submodule.subset_span ⟨u, m, rfl⟩)
  Z_comm := by
    rintro _ ⟨m, rfl⟩
    exact Commute.map (Commute.sum_left _ _ _ fun b _ => ((commute_cornerIdem_X b).mul_right
      (commute_cornerIdem_colour b _)).symm) _
  q_ker u hu := by
    refine Submodule.span_mono ?_ (levelMap_eq_zero_iff.1 hu)
    rintro _ ⟨W, m, rfl⟩
    exact ⟨W, _, ⟨m, rfl⟩, rfl⟩
  r_ker i u hu hr := by
    rw [← hu, ← mul_assoc, mul_assoc _ _ (cyclotomicMk _ _ _ (cornerIdem _ _ _)),
      ← ((commute_cornerIdem_colour (n + 1) (Sum.inl i)).map
        (cyclotomicMk (finP P lam) (n + 2) (finPoly k))).eq, ← mul_assoc]
    suffices key : ∀ y ∈ redDotMultiples P lam (n + 2),
        y * cyclotomicMk (finP P lam) (n + 2) (finPoly k)
            (colour (finP P lam) (n + 1) (Sum.inl i)) ∈
          Submodule.span k {y | ∃ W, ∃ z ∈ Set.range (fun m =>
            cyclotomicMk (finP P lam) (n + 1) (finPoly k) (redDots P lam (n + 1) m)),
              y = W * addStrandQuot (finP P lam) (n + 1) (finPoly k) z} from
      key _ (levelMap_eq_zero_iff.1 hr)
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨W, m, rfl⟩ := hy
      exact Submodule.subset_span ⟨_, _, ⟨m, rfl⟩, mul_redDots_mul_colour n i W m⟩
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- Two different colours pass each other at every content. -/
theorem commutes_of_ne (ν : I →₀ ℕ) {i j : I} (hij : i ≠ j) :
    (tower P lam R Λ).Commutes i j (contentBlock ν) 0 := by
  rcases Nat.eq_zero_or_pos (KLR.size ν + ℓ) with h | h
  · exact commutes_of_size_eq_zero R Λ h i j
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    exact (isCornerModel R Λ (ν := ν) (n := n) (by omega)).commutes_of_ne
      (isBlindTo_orderedLists I ℓ) (fun i => ⟨i, rfl⟩) (Sum.inl_injective.ne hij)

/-- One colour passes itself at every content up to `loopIndex` dotted copies. -/
theorem commutes_self (ν : I →₀ ℕ) (i : I) :
    (tower P lam R Λ).Commutes i i (contentBlock ν) (loopIndex D lam ν i) := by
  rcases Nat.eq_zero_or_pos (KLR.size ν + ℓ) with h | h
  · have hν : ν = 0 := (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp)
      ((Multiset.card_eq_zero.1 (show KLR.size ν = 0 by omega)).trans (map_zero _).symm)
    obtain rfl : ℓ = 0 := by omega
    rw [show loopIndex D lam ν i = 0 by simp [loopIndex, hν]]
    exact commutes_of_size_eq_zero R Λ h i i
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    rw [← loopDegree_finContent (k := k) (lam := lam) ν (n := n + 1) (by omega) i]
    exact (isCornerModel R Λ (ν := ν) (n := n) (by omega)).commutes_self
      (isBlindTo_orderedLists I ℓ) (fun i => ⟨i, rfl⟩) (by simp [finPoly])

end Canon.Stendhal.Components

end
