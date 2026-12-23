import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ClusterSeries

/-!
# Twisting the value of an associator on a braid

Twisting the associator by a symmetric series `F` conjugates the value of a word by the product
of the factors of `F` at the nodes of the parenthesisation of the nested cups.

## Main results

* `Canon.FiniteType.CupTree.permuteStrands_mul_braidValue_twist`.
-/

noncomputable section

namespace Canon.FiniteType

open ChordSeries

variable {R : Type*} [CommRing R] {α β : Type*} {N n m : ℕ}

namespace ChordSeries

/-- A twisted series on clusters is the series between the four factors of the twist. -/
theorem onClusters_twist (f : Fin N → Fin 4) (F : (ChordSeries R 2)ˣ) (Φ : ChordSeries R 3) :
    onClusters f (twist F Φ) =
      onClusters (![2, 0, 1, 2] ∘ f) (↑F⁻¹ : ChordSeries R 2) *
        onClusters (![0, 1, 1, 2] ∘ f) (↑F⁻¹ : ChordSeries R 2) * onClusters f Φ *
        onClusters (![0, 0, 1, 2] ∘ f) (F : ChordSeries R 2) *
        onClusters (![0, 1, 2, 2] ∘ f) (F : ChordSeries R 2) := by
  simp only [twist, map_mul, tensorId, idTensor, doubleStrand]
  rw [onClusters_extendStrands f (Fin.succEmb 2) ![2, 0, 1, 2] (by decide) (by decide) rfl,
    onClusters_pullStrands f (Fin.predAbove 1) ![0, 1, 1, 2] (by decide) rfl,
    onClusters_pullStrands f (Fin.predAbove 0) ![0, 0, 1, 2] (by decide) rfl,
    onClusters_extendStrands f Fin.castSuccEmb ![0, 1, 2, 2] (by decide) (by decide) rfl]

/-- The skew of a series on clusters is the series on the clusters in the opposite order. -/
theorem onClusters_skew (f : Fin N → Fin 4) (Φ : ChordSeries R 3) :
    onClusters f (permuteStrands (Equiv.swap 0 2) Φ) = onClusters (![2, 1, 0, 3] ∘ f) Φ := by
  rw [permuteStrands_eq_pullStrands]
  exact onClusters_pullStrands f _ _ (by decide) rfl Φ

/-- A series invariant under the exchange of two strands, on clusters in the opposite order. -/
theorem onClusters_symmetric (f : Fin N → Fin 3) {F : (ChordSeries R 2)ˣ}
    (hs : IsSymmetric (F : ChordSeries R 2)) :
    onClusters (![1, 0, 2] ∘ f) (F : ChordSeries R 2) = onClusters f (F : ChordSeries R 2) ∧
      onClusters (![1, 0, 2] ∘ f) (↑F⁻¹ : ChordSeries R 2) =
        onClusters f (↑F⁻¹ : ChordSeries R 2) := by
  obtain ⟨h, h'⟩ := pullStrands_swap_of_symmetric hs
  exact ⟨(onClusters_pullStrands f _ _ (by decide) rfl _).symm.trans (congrArg _ h),
    (onClusters_pullStrands f _ _ (by decide) rfl _).symm.trans (congrArg _ h')⟩

end ChordSeries

namespace CupTree

/-- The map of the strands to clusters given on the outer position and on all inner strands. -/
def ringMap (l r rest : α) : Fin ((n + 1) + (n + 1)) → α :=
  Fin.addCases (Fin.cases l fun _ => rest) (Fin.cases r fun _ => rest)

/-- The product of the factors of `F` at the nodes of the cup tree. -/
def treeFactor (F : ChordSeries R 2) : ∀ n, ChordSeries R (n + n)
  | 0 => 1
  | n + 1 => onClusters (ringMap 0 1 1) F * onClusters (ringMap 2 1 0) F *
      extendStrands (innerEmb n) (treeFactor F n)

theorem comp_blockMap (φ : α → β) (l₀ l₁ r₀ r₁ rest : α) :
    φ ∘ blockMap (m := m) l₀ l₁ r₀ r₁ rest = blockMap (φ l₀) (φ l₁) (φ r₀) (φ r₁) (φ rest) := by
  funext s
  induction s using Fin.addCases with
  | left q =>
    simp only [Function.comp_apply, blockMap, Fin.addCases_left]
    induction q using Fin.cases with
    | zero => rfl
    | succ q => induction q using Fin.cases <;> rfl
  | right q =>
    simp only [Function.comp_apply, blockMap, Fin.addCases_right]
    induction q using Fin.cases with
    | zero => rfl
    | succ q => induction q using Fin.cases <;> rfl

theorem blockMap_comp_swap (l₀ l₁ r₀ r₁ rest : α) :
    blockMap (m := m) l₀ l₁ r₀ r₁ rest ∘ (rightPerm (Equiv.swap 0 1)).symm =
      blockMap l₀ l₁ r₁ r₀ rest := by
  funext s
  obtain ⟨s, rfl⟩ := (rightPerm (Equiv.swap (0 : Fin (m + 2)) 1)).surjective s
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  induction s using Fin.addCases with
  | left q =>
    rw [show rightPerm (Equiv.swap 0 1) (Fin.castAdd (m + 2) q) = leftStrand q from
      rightPerm_leftStrand _ q]
    simp only [blockMap, leftStrand, Fin.addCases_left]
  | right q =>
    rw [show rightPerm (Equiv.swap 0 1) (Fin.natAdd (m + 2) q) =
      rightStrand (Equiv.swap 0 1 q) from rightPerm_rightStrand _ q]
    simp only [blockMap, rightStrand, Fin.addCases_right]
    induction q using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; rfl
    | succ q =>
      induction q using Fin.cases with
      | zero => rw [show (Fin.succ 0 : Fin (m + 2)) = 1 from rfl, Equiv.swap_apply_right]; rfl
      | succ q =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (show q.succ.succ ≠ 1 from
          fun h => Fin.succ_ne_zero q (Fin.succ_injective _ h))]
        rfl

/-- Series on clusters of the two outer positions commute if the clusters of one lie inside one
cluster, or none, of the other. -/
theorem commute_blockMap {k l : ℕ} (a : Fin (k + 1)) {g₀ g₁ g₂ g₃ g₄ : Fin (l + 1)}
    {f₀ f₁ f₂ f₃ f₄ : Fin (k + 1)} (h₀ : g₀ ≠ Fin.last l → f₀ = a) (h₁ : g₁ ≠ Fin.last l → f₁ = a)
    (h₂ : g₂ ≠ Fin.last l → f₂ = a) (h₃ : g₃ ≠ Fin.last l → f₃ = a)
    (h₄ : g₄ ≠ Fin.last l → f₄ = a) (y : ChordSeries R l) (x : ChordSeries R k) :
    Commute (onClusters (blockMap (m := m) g₀ g₁ g₂ g₃ g₄) y)
      (onClusters (blockMap f₀ f₁ f₂ f₃ f₄) x) := by
  refine commute_onClusters _ _ a (fun s => ?_) y x
  induction s using Fin.addCases with
  | left q =>
    simp only [blockMap, Fin.addCases_left]
    induction q using Fin.cases with
    | zero => exact h₀
    | succ q =>
      induction q using Fin.cases with
      | zero => exact h₁
      | succ q => exact h₄
  | right q =>
    simp only [blockMap, Fin.addCases_right]
    induction q using Fin.cases with
    | zero => exact h₂
    | succ q =>
      induction q using Fin.cases with
      | zero => exact h₃
      | succ q => exact h₄

variable [Algebra ℚ R]

/-- The exponential in a letter: half a chord between the two outer braided strands, with sign. -/
def outerExp (b : Bool) : ChordSeries R ((m + 2) + (m + 2)) :=
  if b then expHalfChord (rightStrand 0) (rightStrand 1)
  else expNegHalfChord (rightStrand 0) (rightStrand 1)

theorem expHalfChord_eq_onClusters :
    expHalfChord (R := R) (rightStrand (0 : Fin (m + 2))) (rightStrand 1) =
      onClusters (blockMap 2 2 0 1 2) (expHalfChord (0 : Fin 2) 1) := by
  refine (onClusters_expHalfChord _ _ _ ?_ ?_ fun s h0 h1 => ?_).symm
  · simp only [blockMap, rightStrand, Fin.addCases_right, Fin.cases_zero]
  · simp only [blockMap, rightStrand, Fin.addCases_right]
    rfl
  · induction s using Fin.addCases with
    | left q =>
      simp only [blockMap, Fin.addCases_left]
      induction q using Fin.cases with
      | zero => rfl
      | succ q => induction q using Fin.cases <;> rfl
    | right q =>
      simp only [blockMap, Fin.addCases_right]
      induction q using Fin.cases with
      | zero => exact absurd rfl h0
      | succ q =>
        induction q using Fin.cases with
        | zero => exact absurd rfl h1
        | succ q => rfl

/-- What commutes with half the chord of a letter commutes with the exponential in it. -/
theorem commute_outerExp_of (b : Bool) {x : ChordSeries R ((m + 2) + (m + 2))}
    (h : Commute (expHalfChord (rightStrand 0) (rightStrand 1)) x) :
    Commute (outerExp b) x := by
  cases b
  · exact Commute.units_inv_left (u := ⟨_, expNegHalfChord (rightStrand 0) (rightStrand 1),
      expHalfChord_mul_expNegHalfChord _ _, expNegHalfChord_mul_expHalfChord _ _⟩) h
  · exact h

theorem commute_outerExp {k : ℕ} (b : Bool) {f₀ f₁ f f₄ : Fin (k + 1)} (x : ChordSeries R k) :
    Commute (outerExp (R := R) b) (onClusters (blockMap (m := m) f₀ f₁ f f f₄) x) := by
  refine commute_outerExp_of b ?_
  rw [expHalfChord_eq_onClusters]
  exact commute_blockMap f (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) (by simp) _ _

theorem commute_outerExp_pair (b : Bool) (x : ChordSeries R 2) :
    Commute (outerExp (R := R) b) (onClusters (blockMap (m := m) 2 2 1 0 2) x) := by
  refine commute_outerExp_of b ?_
  rw [expHalfChord_eq_onClusters, show blockMap (m := m) (2 : Fin 3) 2 1 0 2 =
      ![1, 0, 2] ∘ blockMap 2 2 0 1 2 from (comp_blockMap ![1, 0, 2] (2 : Fin 3) 2 0 1 2).symm,
    ← onClusters_pullStrands (blockMap 2 2 0 1 2) (Equiv.swap (0 : Fin 2) 1) ![1, 0, 2] (by decide)
      rfl]
  exact onClusters_commute _ (commute_expHalfChord_two _)

/-- The bottom half of a letter: the two reassociations. -/
def outerBottom (Φ : ChordSeries R 3) : ChordSeries R ((m + 2) + (m + 2)) :=
  onClusters (blockMap 3 3 2 1 0) Φ * onClusters (blockMap 3 0 2 1 1) Φ

/-- The top half of a letter: the reassociations back. -/
def outerTop (Φ : ChordSeries R 3) : ChordSeries R ((m + 2) + (m + 2)) :=
  onClusters (blockMap 3 2 1 0 1) Φ * onClusters (blockMap 3 3 1 0 2) Φ

theorem outerValue_eq (Φ : ChordSeries R 3) (b : Bool) :
    outerValue (m := m) Φ b = outerTop Φ * outerExp b * outerBottom Φ := by
  simp only [outerValue, outerTop, outerBottom, outerExp, mul_assoc]

omit [Algebra ℚ R] in
/-- The top of a letter inverts the exchanged bottom. -/
theorem outerTop_mul {Φ : ChordSeries R 3} (hΦ : IsSkewSymmetric Φ) :
    outerTop (m := m) Φ * permuteStrands (rightPerm (Equiv.swap 0 1)) (outerBottom Φ) = 1 ∧
      permuteStrands (rightPerm (Equiv.swap 0 1)) (outerBottom (m := m) Φ) * outerTop Φ = 1 := by
  have inv : ∀ f : Fin ((m + 2) + (m + 2)) → Fin 4,
      onClusters (![2, 1, 0, 3] ∘ f) Φ * onClusters f Φ = 1 ∧
        onClusters f Φ * onClusters (![2, 1, 0, 3] ∘ f) Φ = 1 := fun f => by
    rw [← onClusters_skew f Φ, ← map_mul, ← map_mul, hΦ.1, hΦ.2, map_one]
    exact ⟨rfl, rfl⟩
  obtain ⟨a, a'⟩ := inv (blockMap 3 0 1 2 1)
  obtain ⟨c, c'⟩ := inv (blockMap 3 3 1 2 0)
  simp only [comp_blockMap, Matrix.cons_val] at a a' c c'
  simp only [outerTop, outerBottom, map_mul, permuteStrands_onClusters, blockMap_comp_swap]
  constructor
  · rw [mul_assoc, ← mul_assoc _ (onClusters (blockMap 3 3 1 2 0) Φ), c, one_mul, a]
  · rw [mul_assoc, ← mul_assoc _ (onClusters (blockMap 3 2 1 0 1) Φ), a', one_mul, c']

variable (F : (ChordSeries R 2)ˣ)

/-- The factors of the nodes around the exchanged pair in its parenthesisation. -/
def pairNodes (x : ChordSeries R 2) : ChordSeries R ((m + 2) + (m + 2)) :=
  onClusters (blockMap 2 0 1 1 1) x * onClusters (blockMap 2 2 1 1 0) x *
    onClusters (blockMap 2 2 1 0 2) x

/-- The factors of the nodes inside the second cluster. -/
def cupNodes (x : ChordSeries R 2) : ChordSeries R ((m + 2) + (m + 2)) :=
  onClusters (blockMap 2 0 1 0 0) x * onClusters (blockMap 2 0 2 1 1) x *
    onClusters (blockMap 2 2 2 1 0) x

/-- A product of three units commuting suitably is inverted factor by factor. -/
theorem three_mul_inv {M : Type*} [Monoid M] {a b c a' b' c' : M} (ha : a * a' = 1)
    (hb : b * b' = 1)
    (hc : c * c' = 1) (h₁ : Commute c a') (h₂ : Commute c b') (h₃ : Commute b a') :
    a * b * c * (a' * b' * c') = 1 := by
  calc a * b * c * (a' * b' * c') = a * (b * (c * a') * b' * c') := by simp only [mul_assoc]
    _ = a * (b * a' * (c * b') * c') := by rw [h₁.eq]; simp only [mul_assoc]
    _ = a * a' * (b * b') * (c * c') := by rw [h₂.eq, h₃.eq]; simp only [mul_assoc]
    _ = 1 := by rw [ha, hb, hc, one_mul, one_mul]

omit [Algebra ℚ R] in
theorem map_units (f : Fin N → Fin 3) :
    onClusters f (F : ChordSeries R 2) * onClusters f (↑F⁻¹ : ChordSeries R 2) = 1 ∧
      onClusters f (↑F⁻¹ : ChordSeries R 2) * onClusters f (F : ChordSeries R 2) = 1 :=
  ⟨map_mul_inv _ F, map_inv_mul _ F⟩

omit [Algebra ℚ R] in
theorem pairNodes_inv : pairNodes (m := m) (F : ChordSeries R 2) * pairNodes (↑F⁻¹) = 1 ∧
    pairNodes (↑F⁻¹ : ChordSeries R 2) * pairNodes (m := m) (F : ChordSeries R 2) = 1 := by
  have hfh : ∀ x y : ChordSeries R 2, Commute (onClusters (blockMap (m := m) 2 2 1 1 0) y)
      (onClusters (blockMap 2 0 1 1 1) x) := fun x y => commute_blockMap 1
    (by simp) (by simp) (by simp) (by simp) (by simp) y x
  have hfg : ∀ x y : ChordSeries R 2, Commute (onClusters (blockMap (m := m) 2 2 1 0 2) y)
      (onClusters (blockMap 2 0 1 1 1) x) := fun x y => commute_blockMap 1
    (by simp) (by simp) (by simp) (by simp) (by simp) y x
  have hhg : ∀ x y : ChordSeries R 2, Commute (onClusters (blockMap (m := m) 2 2 1 0 2) y)
      (onClusters (blockMap 2 2 1 1 0) x) := fun x y => commute_blockMap 1
    (by simp) (by simp) (by simp) (by simp) (by simp) y x
  exact ⟨three_mul_inv (map_units F _).1 (map_units F _).1 (map_units F _).1 (hfg _ _) (hhg _ _)
      (hfh _ _),
    three_mul_inv (map_units F _).2 (map_units F _).2 (map_units F _).2 (hfg _ _) (hhg _ _)
      (hfh _ _)⟩

omit [Algebra ℚ R] in
theorem outerBottom_twist (Φ : ChordSeries R 3) :
    pairNodes (F : ChordSeries R 2) * outerBottom (m := m) (twist F Φ) =
      outerBottom Φ * cupNodes (F : ChordSeries R 2) := by
  have hK := (pairNodes_inv (m := m) F).2
  simp only [outerBottom, onClusters_twist, comp_blockMap, Matrix.cons_val]
  set K := pairNodes (m := m) (F : ChordSeries R 2)
  set Ff := onClusters (blockMap (m := m) 2 0 1 1 1) (↑F⁻¹ : ChordSeries R 2)
  set Fg' := onClusters (blockMap (m := m) 2 2 1 0 2) (↑F⁻¹ : ChordSeries R 2)
  set Fh' := onClusters (blockMap (m := m) 2 2 1 1 0) (↑F⁻¹ : ChordSeries R 2)
  set P₂ := onClusters (blockMap (m := m) 3 3 2 1 0) Φ
  set P₁ := onClusters (blockMap (m := m) 3 0 2 1 1) Φ
  set Fa := onClusters (blockMap (m := m) 2 2 2 1 0) (F : ChordSeries R 2)
  set Fe := onClusters (blockMap (m := m) 2 2 1 0 0) (F : ChordSeries R 2)
  have e : K * (Fg' * Fh') = onClusters (blockMap 2 0 1 1 1) (F : ChordSeries R 2) := by
    rw [← mul_assoc]
    simp only [K, pairNodes, Fg', Fh', mul_assoc]
    rw [← mul_assoc (onClusters (blockMap 2 2 1 0 2) (F : ChordSeries R 2)), (map_units F _).1,
      one_mul, (map_units F _).1, mul_one]
  have hae : Commute Fa Fe := commute_blockMap 0 (by simp) (by simp) (by simp) (fun _ => rfl)
    (fun _ => rfl) _ _
  have hef : ∀ x, Commute Fa (onClusters (blockMap (m := m) 2 0 1 1 1) (x : ChordSeries R 2)) :=
    fun x => commute_blockMap 1 (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) _ _
  have hp1 : Commute Fa P₁ :=
    commute_blockMap 1 (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) _ _
  have hp2 : ∀ x, Commute P₂ (onClusters (blockMap (m := m) 2 0 1 1 1) (x : ChordSeries R 2)) :=
    fun x => commute_blockMap 1 (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _
  have hbc : ∀ (f₀ f₁ f₂ f : Fin 3) (x : ChordSeries R 2),
      Commute Fa (onClusters (blockMap (m := m) f₀ f₁ f₂ f f) x) := fun f₀ f₁ f₂ f x =>
    commute_blockMap f (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) _ _
  set Fc := onClusters (blockMap (m := m) 2 0 1 0 0) (F : ChordSeries R 2)
  set Fb := onClusters (blockMap (m := m) 2 0 2 1 1) (F : ChordSeries R 2)
  set Fe' := onClusters (blockMap (m := m) 2 2 1 0 0) (↑F⁻¹ : ChordSeries R 2)
  set G := onClusters (blockMap (m := m) 2 0 1 1 1) (F : ChordSeries R 2)
  have hG : G * Ff = 1 := (map_units F _).1
  have he : Fe * Fe' = 1 := (map_units F _).1
  calc K * (Fg' * Fh' * P₂ * Fe * Fa * (Fe' * Ff * P₁ * Fc * Fb))
      = K * (Fg' * Fh') * P₂ * (Fe * Fa) * Fe' * Ff * P₁ * Fc * Fb := by simp only [mul_assoc]
    _ = G * P₂ * (Fa * (Fe * Fe')) * Ff * P₁ * Fc * Fb := by
      rw [e, ← hae.eq]; simp only [mul_assoc]
    _ = G * P₂ * (Fa * Ff) * P₁ * Fc * Fb := by rw [he, mul_one]; simp only [mul_assoc]
    _ = P₂ * (G * Ff) * (Fa * P₁) * Fc * Fb := by
      rw [(hef _).eq, ← (hp2 _).eq]; simp only [mul_assoc, G, Ff]
    _ = P₂ * P₁ * (Fa * Fc * Fb) := by rw [hG, mul_one, hp1.eq]; simp only [mul_assoc]
    _ = P₂ * P₁ * cupNodes (F : ChordSeries R 2) := by
      rw [cupNodes, (hbc 2 0 1 0 _).eq, mul_assoc Fc, (hbc 2 0 2 1 _).eq, ← mul_assoc Fc]

/-- A twist conjugates the value of a letter on the outer positions by the factors around it. -/
theorem outerValue_twist {Φ : ChordSeries R 3} (hΦ : IsSkewSymmetric Φ)
    (hs : IsSymmetric (F : ChordSeries R 2)) (b : Bool) :
    permuteStrands (rightPerm (Equiv.swap 0 1)) (cupNodes (m := m) (F : ChordSeries R 2)) *
        outerValue (twist F Φ) b =
      outerValue Φ b * cupNodes (F : ChordSeries R 2) := by
  set S := permuteStrands (R := R) (rightPerm (Equiv.swap (0 : Fin (m + 2)) 1))
  set K := pairNodes (m := m) (F : ChordSeries R 2)
  have hSK : S K = K := by
    simp only [K, S, pairNodes, map_mul, permuteStrands_onClusters, blockMap_comp_swap]
    rw [show blockMap (m := m) (2 : Fin 3) 2 0 1 2 = ![1, 0, 2] ∘ blockMap 2 2 1 0 2 from
      (comp_blockMap ![1, 0, 2] (2 : Fin 3) 2 1 0 2).symm, (onClusters_symmetric _ hs).1]
  have hE : Commute (outerExp b) K :=
    ((commute_outerExp b _).mul_right (commute_outerExp b _)).mul_right
      (commute_outerExp_pair b _)
  obtain ⟨hT, -⟩ := outerTop_mul (m := m) hΦ
  obtain ⟨-, hT'⟩ := outerTop_mul (m := m) (hΦ.twist hs)
  set B := outerBottom (m := m) Φ
  set B' := outerBottom (m := m) (twist F Φ)
  have hB : K * B' = B * cupNodes (F : ChordSeries R 2) := outerBottom_twist F Φ
  have key : S (cupNodes (F : ChordSeries R 2)) * outerTop (twist F Φ) = outerTop Φ * K := by
    calc S (cupNodes (F : ChordSeries R 2)) * outerTop (twist F Φ)
        = outerTop Φ * S B * (S (cupNodes (F : ChordSeries R 2)) * outerTop (twist F Φ)) := by
          rw [hT, one_mul]
      _ = outerTop Φ * (S (K * B') * outerTop (twist F Φ)) := by
          rw [hB, map_mul]; simp only [mul_assoc]
      _ = outerTop Φ * K := by rw [map_mul, mul_assoc (S K), hT', mul_one, hSK]
  rw [outerValue_eq, outerValue_eq, ← mul_assoc, ← mul_assoc, key, mul_assoc (outerTop Φ) K,
    ← hE.eq, ← mul_assoc, mul_assoc _ K, hB]
  simp only [mul_assoc]
  rfl

theorem blockMap_eq_ringMap (l₀ r₀ rest : α) :
    blockMap (m := m) l₀ rest r₀ rest rest = ringMap l₀ r₀ rest := by
  funext s
  induction s using Fin.addCases with
  | left q =>
    simp only [blockMap, ringMap, Fin.addCases_left]
    induction q using Fin.cases with
    | zero => rfl
    | succ q => induction q using Fin.cases <;> rfl
  | right q =>
    simp only [blockMap, ringMap, Fin.addCases_right]
    induction q using Fin.cases with
    | zero => rfl
    | succ q => induction q using Fin.cases <;> rfl

omit [Algebra ℚ R] in
/-- A node of the inner positions lies inside the rest of the outer position. -/
theorem extendStrands_ringMap {k : ℕ} (f₀ f₁ f : Fin (k + 1)) (x : ChordSeries R k) :
    extendStrands (innerEmb (m + 1)) (onClusters (ringMap f₀ f₁ f) x) =
      onClusters (blockMap (Fin.last k) f₀ (Fin.last k) f₁ f) x := by
  refine extendStrands_onClusters _ _ _ (fun s => ?_) (fun s hs => ?_) x
  · induction s using Fin.addCases with
    | left q =>
      simp only [innerEmb, Function.Embedding.coeFn_mk, Fin.addCases_left, leftStrand, blockMap,
        ringMap, Fin.cases_succ]
    | right q =>
      simp only [innerEmb, Function.Embedding.coeFn_mk, Fin.addCases_right, rightStrand, blockMap,
        ringMap, Fin.cases_succ]
  · induction s using Fin.addCases with
    | left q =>
      induction q using Fin.cases with
      | zero => simp only [blockMap, Fin.addCases_left, Fin.cases_zero]
      | succ q => exact absurd ⟨Fin.castAdd _ q, by simp [innerEmb, leftStrand]⟩ hs
    | right q =>
      induction q using Fin.cases with
      | zero => simp only [blockMap, Fin.addCases_right, Fin.cases_zero]
      | succ q => exact absurd ⟨Fin.natAdd _ q,
          by simp only [innerEmb, Function.Embedding.coeFn_mk, Fin.addCases_right, rightStrand]⟩ hs

omit [Algebra ℚ R] in
/-- A series of the inner positions commutes with a series on clusters constant there. -/
theorem commute_innerEmb {k : ℕ} (l r f : Fin (k + 1)) (y : ChordSeries R (n + n))
    (x : ChordSeries R k) :
    Commute (extendStrands (innerEmb n) y) (onClusters (ringMap l r f) x) :=
  commute_extendStrands_pullStrands _ _ f (fun s => by
    induction s using Fin.addCases with
    | left q =>
      simp only [innerEmb, Function.Embedding.coeFn_mk, Fin.addCases_left, leftStrand, ringMap,
        Fin.cases_succ]
    | right q =>
      simp only [innerEmb, Function.Embedding.coeFn_mk, Fin.addCases_right, rightStrand, ringMap,
        Fin.cases_succ]) _ _

omit [Algebra ℚ R] in
/-- Exchanges of inner positions act inside. -/
theorem permuteStrands_innerEmb (π : Equiv.Perm (Fin n)) (π' : Equiv.Perm (Fin (n + 1)))
    (h : ∀ q, π' q.succ = (π q).succ) (y : ChordSeries R (n + n)) :
    permuteStrands (rightPerm π') (extendStrands (innerEmb n) y) =
      extendStrands (innerEmb n) (permuteStrands (rightPerm π) y) := by
  have e : ∀ s, rightPerm π' (innerEmb n s) = innerEmb n (rightPerm π s) := fun s => by
    induction s using Fin.addCases with
    | left q =>
      show rightPerm π' (innerEmb n (leftStrand q)) = innerEmb n (rightPerm π (leftStrand q))
      rw [rightPerm_leftStrand]
      simp only [innerEmb, Function.Embedding.coeFn_mk, leftStrand, Fin.addCases_left]
      exact rightPerm_leftStrand π' q.succ
    | right q =>
      show rightPerm π' (innerEmb n (rightStrand q)) = innerEmb n (rightPerm π (rightStrand q))
      rw [rightPerm_rightStrand]
      simp only [innerEmb, Function.Embedding.coeFn_mk, rightStrand, Fin.addCases_right]
      exact (rightPerm_rightStrand π' q.succ).trans (congrArg rightStrand (h q))
  rw [permuteStrands, permuteStrands,
    extendStrands_extendStrands (innerEmb n) _ ((rightPerm π).toEmbedding.trans (innerEmb n)) e,
    extendStrands_extendStrands (rightPerm π).toEmbedding (innerEmb n)
      ((rightPerm π).toEmbedding.trans (innerEmb n)) fun _ => rfl]

omit [Algebra ℚ R] in
/-- Permutations of the inner positions keep the node of the outer one. -/
theorem permuteStrands_ringMap {k : ℕ} (π' : Equiv.Perm (Fin (n + 1))) (h : π' 0 = 0)
    (l r f : Fin (k + 1)) (x : ChordSeries R k) :
    permuteStrands (rightPerm π') (onClusters (ringMap l r f) x) =
      onClusters (ringMap l r f) x := by
  rw [permuteStrands_onClusters]
  refine congrArg (fun g => onClusters g x) (funext fun s => ?_)
  obtain ⟨s, rfl⟩ := (rightPerm π').surjective s
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  induction s using Fin.addCases with
  | left q => exact congrArg (ringMap l r f) (rightPerm_leftStrand π' q).symm
  | right q =>
    refine Eq.trans ?_ (congrArg (ringMap l r f) (rightPerm_rightStrand π' q).symm)
    simp only [ringMap, rightStrand, Fin.addCases_right]
    induction q using Fin.cases with
    | zero => rw [h]
    | succ q =>
      obtain ⟨t, ht⟩ := Fin.exists_succ_eq.2
        (show π' q.succ ≠ 0 from fun e => Fin.succ_ne_zero q (π'.injective (e.trans h.symm)))
      rw [← ht]
      simp only [Fin.cases_succ]

omit [Algebra ℚ R] in
/-- What is inside both outer positions commutes with a series on clusters of these positions. -/
theorem commute_innerEmb_blockMap {k : ℕ} (f₀ f₁ f₂ f₃ f : Fin (k + 1)) (y : ChordSeries R (m + m))
    (x : ChordSeries R k) :
    Commute (extendStrands (innerEmb (m + 1)) (extendStrands (innerEmb m) y))
      (onClusters (blockMap f₀ f₁ f₂ f₃ f) x) := by
  rw [extendStrands_extendStrands (innerEmb m) (innerEmb (m + 1))
    ((innerEmb m).trans (innerEmb (m + 1))) fun _ => rfl]
  refine commute_extendStrands_pullStrands _ _ f (fun s => ?_) _ _
  induction s using Fin.addCases with
  | left q =>
    simp only [Function.Embedding.trans_apply, innerEmb, Function.Embedding.coeFn_mk,
      Fin.addCases_left, leftStrand, blockMap, Fin.cases_succ]
  | right q =>
    simp only [Function.Embedding.trans_apply, innerEmb, Function.Embedding.coeFn_mk,
      Fin.addCases_right, rightStrand, blockMap, Fin.cases_succ]

/-- What is inside both outer positions commutes with the letter on these. -/
theorem commute_innerEmb_outerValue (Φ : ChordSeries R 3) (b : Bool)
    (y : ChordSeries R (m + m)) :
    Commute (extendStrands (innerEmb (m + 1)) (extendStrands (innerEmb m) y))
      (outerValue Φ b) := by
  have h : Commute (extendStrands (innerEmb (m + 1)) (extendStrands (innerEmb m) y))
      (outerExp b) := by
    refine (commute_outerExp_of b ?_).symm
    rw [expHalfChord_eq_onClusters]
    exact (commute_innerEmb_blockMap _ _ _ _ _ _ _).symm
  rw [outerValue_eq]
  exact (((commute_innerEmb_blockMap _ _ _ _ _ _ _).mul_right
    (commute_innerEmb_blockMap _ _ _ _ _ _ _)).mul_right h).mul_right
      ((commute_innerEmb_blockMap _ _ _ _ _ _ _).mul_right
          (commute_innerEmb_blockMap _ _ _ _ _ _ _))

/-- The node of the outermost position commutes with the letter on the two outer positions. -/
theorem commute_node_outerValue (Φ : ChordSeries R 3) (b : Bool) (x : ChordSeries R 2) :
    Commute (onClusters (blockMap (m := m) 0 1 1 1 1) x) (outerValue Φ b) := by
  have h : ∀ (g₁ g₂ g₃ g₄ : Fin 4),
      Commute (onClusters (blockMap (m := m) 3 g₁ g₂ g₃ g₄) Φ)
        (onClusters (blockMap 0 1 1 1 1) x) := fun g₁ g₂ g₃ g₄ =>
    commute_blockMap 1 (fun hg => absurd rfl hg) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) _ _
  rw [outerValue_eq]
  exact ((((h _ _ _ _).mul_left (h _ _ _ _)).mul_left (commute_outerExp b _)).mul_left
    ((h _ _ _ _).mul_left (h _ _ _ _))).symm

omit [Algebra ℚ R] in
theorem treeFactor_add_two (x : ChordSeries R 2) :
    treeFactor x (m + 2) = onClusters (blockMap 0 1 1 1 1) x * cupNodes x *
      extendStrands (innerEmb (m + 1)) (extendStrands (innerEmb m) (treeFactor x m)) := by
  simp only [treeFactor, map_mul, extendStrands_ringMap, cupNodes, mul_assoc]
  rw [show (Fin.last 2 : Fin 3) = 2 from rfl, blockMap_eq_ringMap,
    show ringMap (2 : Fin 3) 1 0 = blockMap (m := m) 2 0 1 0 0 from
        (blockMap_eq_ringMap _ _ _).symm]

/-- A twist conjugates the value of a letter by the product of the factors of the tree. -/
theorem letterValue_twist {Φ : ChordSeries R 3} (hΦ : IsSkewSymmetric Φ)
    (hs : IsSymmetric (F : ChordSeries R 2)) (b : Bool) :
    ∀ {n : ℕ} (i : Fin (n - 1)),
      permuteStrands (rightPerm (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)))
          (treeFactor (F : ChordSeries R 2) n) * letterValue (twist F Φ) i b =
        letterValue Φ i b * treeFactor (F : ChordSeries R 2) n
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i => by
    induction i using Fin.cases with
    | zero =>
      show permuteStrands (rightPerm (Equiv.swap 0 1)) _ * outerValue _ b = outerValue Φ b * _
      rw [treeFactor_add_two, map_mul, map_mul, permuteStrands_onClusters, blockMap_comp_swap]
      have hfix : ∀ y : ChordSeries R (m + m),
          permuteStrands (rightPerm (Equiv.swap (0 : Fin (m + 2)) 1))
              (extendStrands (innerEmb (m + 1)) (extendStrands (innerEmb m) y)) =
            extendStrands (innerEmb (m + 1)) (extendStrands (innerEmb m) y) := fun y => by
        rw [extendStrands_extendStrands (innerEmb m) (innerEmb (m + 1))
            ((innerEmb m).trans (innerEmb (m + 1))) (fun _ => rfl), permuteStrands]
        refine extendStrands_extendStrands _ _ _ (fun s => ?_) y
        induction s using Fin.addCases with
        | left q =>
          simp only [Function.Embedding.trans_apply, innerEmb, Function.Embedding.coeFn_mk,
            Fin.addCases_left, leftStrand]
          exact rightPerm_leftStrand _ _
        | right q =>
          simp only [Function.Embedding.trans_apply, innerEmb, Function.Embedding.coeFn_mk,
            Fin.addCases_right, rightStrand]
          refine (rightPerm_rightStrand _ _).trans (congrArg rightStrand ?_)
          exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            fun h => Fin.succ_ne_zero q (Fin.succ_injective _ h)
      rw [hfix, mul_assoc _ (extendStrands _ _), (commute_innerEmb_outerValue _ b _).eq,
        ← mul_assoc, mul_assoc _ (permuteStrands _ _) (outerValue _ b),
        outerValue_twist F hΦ hs b, ← mul_assoc, (commute_node_outerValue Φ b _).eq]
      simp only [mul_assoc]
    | succ j =>
      let π : Equiv.Perm (Fin (m + 1)) :=
        Equiv.swap (BraidGroup.left (n := m + 1) j) (BraidGroup.right (n := m + 1) j)
      let π' : Equiv.Perm (Fin (m + 2)) :=
        Equiv.swap (BraidGroup.left (n := m + 2) j.succ) (BraidGroup.right (n := m + 2) j.succ)
      have hl : BraidGroup.left (n := m + 2) j.succ = (BraidGroup.left (n := m + 1) j).succ :=
        Fin.ext (by simp [BraidGroup.left])
      have hr : BraidGroup.right (n := m + 2) j.succ = (BraidGroup.right (n := m + 1) j).succ :=
        Fin.ext (by simp [BraidGroup.right])
      have e : ∀ q, π' (Fin.succ q) = (π q).succ := fun q => by
        simp only [π', π, hl, hr]
        exact (Function.Injective.map_swap (Fin.succ_injective _) _ _ q).symm
      have h0 : π' 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (fun h => by simp [BraidGroup.left, Fin.ext_iff] at h)
          (fun h => by simp [BraidGroup.right, Fin.ext_iff] at h)
      show permuteStrands (rightPerm π') (treeFactor (F : ChordSeries R 2) (m + 1 + 1)) *
        extendStrands (innerEmb (m + 1)) (letterValue (twist F Φ) (n := m + 1) j b) =
          extendStrands (innerEmb (m + 1)) (letterValue Φ (n := m + 1) j b) *
            treeFactor (F : ChordSeries R 2) (m + 1 + 1)
      rw [treeFactor, map_mul, map_mul, permuteStrands_ringMap π' h0,
        permuteStrands_ringMap π' h0, permuteStrands_innerEmb π π' e,
        mul_assoc _ (extendStrands (innerEmb (m + 1)) (permuteStrands _ _)), ← map_mul,
        letterValue_twist hΦ hs b (n := m + 1) j, map_mul, ← mul_assoc, ← mul_assoc,
        ((commute_innerEmb _ _ _ _ _).symm.mul_left (commute_innerEmb _ _ _ _ _).symm).eq,
        mul_assoc]

/-- A twist conjugates the value of a word by the product of the factors of the tree, moved along
the permutation of the word. -/
theorem permuteStrands_mul_braidValue_twist {Φ : ChordSeries R 3} (hΦ : IsSkewSymmetric Φ)
    (hs : IsSymmetric (F : ChordSeries R 2)) :
    ∀ w : List (Fin (n - 1) × Bool),
      permuteStrands (rightPerm (BraidGroup.toPerm (BraidGroup.ofWord w)))
          (treeFactor (F : ChordSeries R 2) n) * braidValue (twist F Φ) w =
        braidValue Φ w * treeFactor (F : ChordSeries R 2) n
  | [] => by
    simp only [BraidGroup.ofWord_nil, map_one, rightPerm_one, braidValue, one_mul, mul_one]
    exact extendStrands_refl _
  | (i, b) :: w => by
    have hperm : BraidGroup.toPerm (BraidGroup.ofWord ((i, b) :: w)) =
        Equiv.swap (BraidGroup.left i) (BraidGroup.right i) *
          BraidGroup.toPerm (BraidGroup.ofWord w) := by
      cases b <;> simp [Equiv.swap_inv]
    set S := rightPerm (Equiv.swap (BraidGroup.left i) (BraidGroup.right i))
    have hcomp : ∀ (π : Equiv.Perm (Fin (n + n))) (y : ChordSeries R (n + n)),
        permuteStrands (S * π) y = permuteStrands S (permuteStrands π y) := fun π y =>
      (extendStrands_extendStrands π.toEmbedding S.toEmbedding (S * π).toEmbedding
        (fun _ => rfl) y).symm
    simp only [braidValue, hperm, rightPerm_mul]
    rw [hcomp, ← mul_assoc, ← map_mul, permuteStrands_mul_braidValue_twist hΦ hs w, map_mul,
      mul_assoc, letterValue_twist F hΦ hs b i, ← mul_assoc]

end CupTree

end Canon.FiniteType
