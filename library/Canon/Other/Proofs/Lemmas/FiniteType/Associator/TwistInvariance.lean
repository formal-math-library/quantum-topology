import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Linearisation
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.StrandCommute
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Substitution
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Strand.Weights
import Mathlib.Tactic.FinCases

/-!
# Twists of associators

A twist by a symmetric invertible series on two strands, both of whose deletions are scalars,
keeps strong invertibility, skew symmetry, the pentagon and the hexagon relation, and twisting
twice is twisting by the product. The operations on
strands compose as substitutions do, and series over one point of a map of strands commute with
the pull-backs along it.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {m m' m'' k n : ℕ}

namespace FramedChordSpace

theorem pullStrands_extendStrands (g : Fin m'' → Fin m') (ι : Fin m ↪ Fin m') (κ : Fin k ↪ Fin m'')
    (f : Fin k → Fin m)
    (h : ∀ c, ((List.finRange m).filter fun s => ι s = g c) =
      ((List.finRange k).filter fun a => κ a = c).map f)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    pullStrands g (extendStrands ι x) = extendStrands κ (pullStrands f x) := by
  rw [pullStrands_eq_subst, extendStrands_eq_filter, substStrands_comp, extendStrands_eq_filter,
    pullStrands_eq_subst, substStrands_comp]
  refine congrArg (fun σ => substStrands σ x) (funext fun c => ?_)
  simp [h c, ← List.map_eq_flatMap]

end FramedChordSpace

namespace ChordSeries

/-- Pull-backs compose. -/
theorem pullStrands_pullStrands (f : Fin m' → Fin m) (g : Fin m'' → Fin m') (h : Fin m'' → Fin m)
    (e : ∀ c, f (g c) = h c) (x : ChordSeries R m) :
    pullStrands g (pullStrands f x) = pullStrands h x := by
  obtain rfl : f ∘ g = h := funext e
  exact ext fun n => by simp [FramedChordSpace.pullStrands_pullStrands]

theorem pullStrands_extendStrands (g : Fin m'' → Fin m') (ι : Fin m ↪ Fin m') (κ : Fin k ↪ Fin m'')
    (f : Fin k → Fin m)
    (h : ∀ c, ((List.finRange m).filter fun s => ι s = g c) =
      ((List.finRange k).filter fun a => κ a = c).map f)
    (x : ChordSeries R m) :
    pullStrands g (extendStrands ι x) = extendStrands κ (pullStrands f x) :=
  ext fun n => by simpa using FramedChordSpace.pullStrands_extendStrands g ι κ f h _

theorem extendStrands_extendStrands (ι : Fin m ↪ Fin m') (κ : Fin m' ↪ Fin m'')
    (μ : Fin m ↪ Fin m'')
    (h : ∀ s, κ (ι s) = μ s) (x : ChordSeries R m) :
    extendStrands κ (extendStrands ι x) = extendStrands μ x := by
  obtain rfl : ι.trans κ = μ := DFunLike.ext _ _ h
  exact ext fun n => by simp [FramedChordSpace.extendStrands_extendStrands]

/-- A permutation of the strands is the pull-back along its inverse. -/
theorem permuteStrands_eq_pullStrands (σ : Equiv.Perm (Fin m)) (x : ChordSeries R m) :
    permuteStrands σ x = pullStrands σ.symm x :=
  ext fun n => by
    rw [permuteStrands, component_extendStrands, component_pullStrands,
      FramedChordSpace.pullStrands_eq_subst, ← FramedChordSpace.permuteStrands_eq_subst]
    rfl

variable (F G : (ChordSeries R 2)ˣ) (Φ : ChordSeries R 3)

theorem commute_tensorId_doubleStrand (x y : ChordSeries R 2) :
    Commute (tensorId x) (doubleStrand 0 y) :=
  commute_extendStrands_pullStrands _ _ 0 (by decide) x y

theorem commute_idTensor_doubleStrand (x y : ChordSeries R 2) :
    Commute (idTensor x) (doubleStrand 1 y) :=
  commute_extendStrands_pullStrands _ _ 1 (by decide) x y

/-- Twisting twice is twisting by the product. -/
theorem twist_mul : twist (F * G) Φ = twist G (twist F Φ) := by
  simp only [twist, mul_inv_rev, Units.val_mul, map_mul, mul_assoc]
  rw [(commute_idTensor_doubleStrand (↑F⁻¹ : ChordSeries R 2) ↑G⁻¹).left_comm,
    (commute_tensorId_doubleStrand (↑F : ChordSeries R 2) ↑G).left_comm]

theorem map_inv_mul (g : ChordSeries R m →ₐ[R] ChordSeries R k) (u : (ChordSeries R m)ˣ) :
    g ↑u⁻¹ * g u = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

theorem map_mul_inv (g : ChordSeries R m →ₐ[R] ChordSeries R k) (u : (ChordSeries R m)ˣ) :
    g u * g ↑u⁻¹ = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

variable {F G Φ}

theorem pullStrands_swap_of_symmetric (hs : IsSymmetric (F : ChordSeries R 2)) :
    pullStrands (Equiv.swap (0 : Fin 2) 1) (F : ChordSeries R 2) = F ∧
      pullStrands (Equiv.swap (0 : Fin 2) 1) (↑F⁻¹ : ChordSeries R 2) = ↑F⁻¹ := by
  have h : pullStrands (Equiv.swap (0 : Fin 2) 1) (F : ChordSeries R 2) = F :=
    (permuteStrands_eq_pullStrands (Equiv.swap 0 1) _).symm.trans hs
  refine ⟨h, ?_⟩
  have := map_mul_inv (pullStrands (Equiv.swap (0 : Fin 2) 1)) F
  rw [h] at this
  calc pullStrands (Equiv.swap (0 : Fin 2) 1) (↑F⁻¹ : ChordSeries R 2)
      = ↑F⁻¹ * (↑F * pullStrands (Equiv.swap (0 : Fin 2) 1) (↑F⁻¹ : ChordSeries R 2)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ↑F⁻¹ := by rw [this, mul_one]

/-- A twist by a symmetric series with scalar deletions keeps strong invertibility. -/
theorem IsStronglyInvertible.twist (hΦ : IsStronglyInvertible Φ)
    (hs : IsSymmetric (F : ChordSeries R 2))
    (hε : ∀ i : Fin 2, ∃ c : R,
      deleteStrand i (F : ChordSeries R 2) = algebraMap R (ChordSeries R 1) c) :
    IsStronglyInvertible (twist F Φ) := by
  obtain ⟨c, hc⟩ := hε 0
  set z : ChordSeries R 2 := algebraMap R (ChordSeries R 2) c
  have hz : ∀ x : ChordSeries R 2, Commute z x := fun x => Algebra.commutes c x
  -- every map onto one of the two strands sends `F` to the scalar `z`
  have h0 : pullStrands (![1] : Fin 1 → Fin 2) (F : ChordSeries R 2) = algebraMap R _ c := by
    rw [← hc, deleteStrand]
    congr 2
    decide
  have h1 : pullStrands (![0] : Fin 1 → Fin 2) (F : ChordSeries R 2) = algebraMap R _ c := by
    rw [← (pullStrands_swap_of_symmetric hs).1,
      pullStrands_pullStrands _ _ ![1] (by decide), h0]
  have hconst : ∀ j : Fin 2, pullStrands ![j, j] (F : ChordSeries R 2) = z := fun j => by
    rw [← pullStrands_pullStrands ![j] (fun _ : Fin 2 => (0 : Fin 1)) ![j, j] fun a => by
      fin_cases a <;> rfl]
    fin_cases j <;> simp [h0, h1, z]
  have hbare : ∀ (j : Fin 2) (κ : Fin 1 ↪ Fin 2),
      extendStrands κ (pullStrands ![j] (F : ChordSeries R 2)) = z := fun j κ => by
    fin_cases j <;> simp [h0, h1, z]
  intro i
  -- after a deletion the images of the four factors are `F` and `z` in some order
  have key : ∀ x y : ChordSeries R 2, deleteStrand i (idTensor (F : ChordSeries R 2)) = x →
      deleteStrand i (doubleStrand 1 (F : ChordSeries R 2)) = y →
      deleteStrand i (doubleStrand 0 (F : ChordSeries R 2)) *
        deleteStrand i (tensorId (F : ChordSeries R 2)) = x * y → Commute x y →
      deleteStrand i (ChordSeries.twist F Φ) = 1 := by
    intro x y hx hy hxy hcomm
    simp only [ChordSeries.twist, map_mul, hΦ i, mul_one]
    rw [mul_assoc (deleteStrand i (idTensor _) * _), hxy, hcomm.eq, ← hy, ← hx, mul_assoc,
      ← mul_assoc (deleteStrand i (doubleStrand 1 _)),
      show deleteStrand i (doubleStrand 1 (↑F⁻¹ : ChordSeries R 2)) *
        deleteStrand i (doubleStrand 1 (F : ChordSeries R 2)) = 1 from
        map_inv_mul ((deleteStrand i).comp (doubleStrand 1)) F, one_mul]
    exact map_inv_mul ((deleteStrand i).comp idTensor) F
  fin_cases i
  · refine key F z ?_ ?_ ?_ (hz _).symm
    · exact (pullStrands_extendStrands _ _ (Function.Embedding.refl _) id (by decide) _).trans
        (by rw [pullStrands_id, extendStrands_refl])
    · exact (pullStrands_pullStrands _ _ ![1, 1] (by decide) _).trans (hconst 1)
    · congr 1
      · exact (pullStrands_pullStrands _ _ id (by decide) _).trans (pullStrands_id _)
      · exact (pullStrands_extendStrands _ _ ⟨![0], by decide⟩ ![1] (by decide) _).trans
          (hbare 1 _)
  · refine key z F ?_ ?_ ?_ (hz _)
    · exact (pullStrands_extendStrands _ _ ⟨![1], by decide⟩ ![1] (by decide) _).trans (hbare 1 _)
    · exact (pullStrands_pullStrands _ _ id (by decide) _).trans (pullStrands_id _)
    · rw [(hz _).eq]
      congr 1
      · exact (pullStrands_pullStrands _ _ id (by decide) _).trans (pullStrands_id _)
      · exact (pullStrands_extendStrands _ _ ⟨![0], by decide⟩ ![0] (by decide) _).trans
          (hbare 0 _)
  · refine key z F ?_ ?_ ?_ (hz _)
    · exact (pullStrands_extendStrands _ _ ⟨![1], by decide⟩ ![0] (by decide) _).trans (hbare 0 _)
    · exact (pullStrands_pullStrands _ _ id (by decide) _).trans (pullStrands_id _)
    · congr 1
      · exact (pullStrands_pullStrands _ _ ![0, 0] (by decide) _).trans (hconst 0)
      · exact (pullStrands_extendStrands _ _ (Function.Embedding.refl _) id (by decide) _).trans
          (by rw [pullStrands_id, extendStrands_refl])

/-- The images of the four factors of a twist when the outer strands are exchanged. -/
theorem permuteStrands_outer_factors (x : ChordSeries R 2)
    (hx : pullStrands (Equiv.swap (0 : Fin 2) 1) x = x) :
    permuteStrands (Equiv.swap 0 2) (idTensor x) = tensorId x ∧
      permuteStrands (Equiv.swap 0 2) (doubleStrand 1 x) = doubleStrand 0 x ∧
      permuteStrands (Equiv.swap 0 2) (doubleStrand 0 x) = doubleStrand 1 x ∧
      permuteStrands (Equiv.swap 0 2) (tensorId x) = idTensor x := by
  simp only [permuteStrands_eq_pullStrands, idTensor, tensorId, doubleStrand]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pullStrands_extendStrands _ _ Fin.castSuccEmb (Equiv.swap (0 : Fin 2) 1) (by decide), hx]
  · conv_rhs => rw [← hx]
    rw [pullStrands_pullStrands _ _ _ (fun _ => rfl),
      pullStrands_pullStrands _ _ _ (fun _ => rfl)]
    congr 2
    decide
  · conv_rhs => rw [← hx]
    rw [pullStrands_pullStrands _ _ _ (fun _ => rfl),
      pullStrands_pullStrands _ _ _ (fun _ => rfl)]
    congr 2
    decide
  · rw [pullStrands_extendStrands _ _ (Fin.succEmb 2) (Equiv.swap (0 : Fin 2) 1) (by decide), hx]

/-- The cancellations behind skew symmetry of a twist. -/
private theorem skew_twist {M : Type*} [Monoid M] {a b c d a' b' c' d' x y : M}
    (ha : a * a' = 1) (hb : b * b' = 1) (hxy : x * y = 1) (hc : c * c' = 1) (hd : d * d' = 1) :
    c * d * x * b * a * (a' * b' * y * d' * c') = 1 :=
  calc _ = c * d * x * b * (a * a') * b' * y * d' * c' := by simp only [mul_assoc]
    _ = c * d * x * (b * b') * y * d' * c' := by rw [ha, mul_one]; simp only [mul_assoc]
    _ = c * d * (x * y) * d' * c' := by rw [hb, mul_one]; simp only [mul_assoc]
    _ = c * (d * d') * c' := by rw [hxy, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [hd, mul_one, hc]

/-- A twist by a symmetric series keeps skew symmetry. -/
theorem IsSkewSymmetric.twist (hΦ : IsSkewSymmetric Φ) (hs : IsSymmetric (F : ChordSeries R 2)) :
    IsSkewSymmetric (twist F Φ) := by
  obtain ⟨hF, hF'⟩ := pullStrands_swap_of_symmetric hs
  obtain ⟨a1, a2, -, -⟩ := permuteStrands_outer_factors _ hF'
  obtain ⟨-, -, b3, b4⟩ := permuteStrands_outer_factors _ hF
  unfold IsSkewSymmetric ChordSeries.twist
  simp only [map_mul, a1, a2, b3, b4]
  exact ⟨skew_twist (map_mul_inv tensorId F) (map_mul_inv (doubleStrand 0) F) hΦ.1
      (map_inv_mul idTensor F) (map_inv_mul (doubleStrand 1) F),
    skew_twist (map_mul_inv idTensor F) (map_mul_inv (doubleStrand 1) F) hΦ.2
      (map_inv_mul tensorId F) (map_inv_mul (doubleStrand 0) F)⟩

/-- The cancellations and commutations behind the pentagon relation of a twist. -/
private theorem pentagon_twist {M : Type*} [Monoid M]
    {u a b b' c c' d d' e v p q r r' I N J T O : M}
    (hb : b * b' = 1) (hc : c * c' = 1) (hd : d * d' = 1) (hr : r * r' = 1)
    (cb : Commute c b') (dc : Commute d c') (cp : Commute c p) (cN : Commute c N)
    (cq : Commute c q) (Ip : Commute I p) (Jq : Commute J q) (vu : Commute v u)
    (ru : Commute r u) (vr : Commute v r') (vO : Commute v O) (vq : Commute v q)
    (ve : Commute v e) (uT : Commute u T) (up : Commute u p) (ua : Commute u a)
    (h : I * N * J = T * O) :
    u * a * I * b * c * (b' * p * N * q * d) * (c' * d' * J * e * v) =
      a * p * T * r * v * (u * r' * O * q * e) := by
  have mid : b * c * (b' * p * N * q * d) * (c' * d') = p * N * q :=
    calc _ = b * (c * b') * p * N * q * (d * c') * d' := by simp only [mul_assoc]
      _ = b * b' * c * p * N * q * c' * (d * d') := by rw [cb.eq, dc.eq]; simp only [mul_assoc]
      _ = c * (p * N * q) * c' := by rw [hb, hd, one_mul, mul_one]; simp only [mul_assoc]
      _ = p * N * q * c * c' := by rw [((cp.mul_right cN).mul_right cq).eq]
      _ = p * N * q := by rw [mul_assoc (p * N * q), hc, mul_one]
  have right : r * v * (u * r' * O * q * e) = u * (O * q * e * v) :=
    calc _ = r * (v * u) * r' * O * q * e := by simp only [mul_assoc]
      _ = r * u * (v * r') * O * q * e := by rw [vu.eq]; simp only [mul_assoc]
      _ = u * (r * r') * v * O * q * e := by rw [vr.eq, ru.eq]; simp only [mul_assoc]
      _ = u * (v * (O * q * e)) := by rw [hr, mul_one]; simp only [mul_assoc]
      _ = _ := by rw [((vO.mul_right vq).mul_right ve).eq]
  calc _ = u * a * I * (b * c * (b' * p * N * q * d) * (c' * d')) * J * e * v := by
        simp only [mul_assoc]
    _ = u * a * (I * p) * N * (q * J) * e * v := by rw [mid]; simp only [mul_assoc]
    _ = u * a * p * (I * N * J) * q * e * v := by
        rw [Ip.eq, ← Jq.eq]; simp only [mul_assoc]
    _ = u * (a * p * T) * (O * q * e * v) := by rw [h]; simp only [mul_assoc]
    _ = a * p * T * (r * v * (u * r' * O * q * e)) := by
        rw [((ua.mul_right up).mul_right uT).eq, right, mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- The strands `0, 1` of four. -/
def firstPair : Fin 2 ↪ Fin 4 := Fin.castSuccEmb.trans Fin.castSuccEmb

/-- The strands `1, 2` of four. -/
def middlePair : Fin 2 ↪ Fin 4 := Fin.castSuccEmb.trans (Fin.succEmb 3)

/-- The strands `2, 3` of four. -/
def lastPair : Fin 2 ↪ Fin 4 := (Fin.succEmb 2).trans (Fin.succEmb 3)

section FourStrands

variable (x : ChordSeries R 2)

theorem idTensor_idTensor : idTensor (idTensor x) = extendStrands lastPair x :=
  extendStrands_extendStrands _ _ _ (by decide) x

theorem idTensor_tensorId : idTensor (tensorId x) = extendStrands middlePair x :=
  extendStrands_extendStrands _ _ _ (by decide) x

theorem tensorId_idTensor : tensorId (idTensor x) = extendStrands middlePair x :=
  extendStrands_extendStrands _ _ _ (by decide) x

theorem tensorId_tensorId : tensorId (tensorId x) = extendStrands firstPair x :=
  extendStrands_extendStrands _ _ _ (by decide) x

theorem doubleStrand_zero_idTensor :
    doubleStrand 0 (idTensor x) = extendStrands lastPair x :=
  (pullStrands_extendStrands _ _ lastPair id (by decide) x).trans (by rw [pullStrands_id])

theorem doubleStrand_two_tensorId :
    doubleStrand 2 (tensorId x) = extendStrands firstPair x :=
  (pullStrands_extendStrands _ _ firstPair id (by decide) x).trans (by rw [pullStrands_id])

theorem doubleStrand_zero_tensorId :
    doubleStrand 0 (tensorId x) = tensorId (doubleStrand 0 x) :=
  pullStrands_extendStrands _ _ Fin.castSuccEmb _ (by decide) x

theorem doubleStrand_one_tensorId :
    doubleStrand 1 (tensorId x) = tensorId (doubleStrand 1 x) :=
  pullStrands_extendStrands _ _ Fin.castSuccEmb _ (by decide) x

theorem doubleStrand_one_idTensor :
    doubleStrand 1 (idTensor x) = idTensor (doubleStrand 0 x) :=
  pullStrands_extendStrands _ _ (Fin.succEmb 3) _ (by decide) x

theorem doubleStrand_two_idTensor :
    doubleStrand 2 (idTensor x) = idTensor (doubleStrand 1 x) :=
  pullStrands_extendStrands _ _ (Fin.succEmb 3) _ (by decide) x

theorem doubleStrand_one_doubleStrand_one :
    doubleStrand 1 (doubleStrand 1 x) = pullStrands ![0, 1, 1, 1] x :=
  pullStrands_pullStrands _ _ _ (by decide) x

theorem doubleStrand_two_doubleStrand_one :
    doubleStrand 2 (doubleStrand 1 x) = pullStrands ![0, 1, 1, 1] x :=
  pullStrands_pullStrands _ _ _ (by decide) x

theorem doubleStrand_one_doubleStrand_zero :
    doubleStrand 1 (doubleStrand 0 x) = pullStrands ![0, 0, 0, 1] x :=
  pullStrands_pullStrands _ _ _ (by decide) x

theorem doubleStrand_zero_doubleStrand_zero :
    doubleStrand 0 (doubleStrand 0 x) = pullStrands ![0, 0, 0, 1] x :=
  pullStrands_pullStrands _ _ _ (by decide) x

theorem doubleStrand_zero_doubleStrand_one :
    doubleStrand 0 (doubleStrand 1 x) = pullStrands ![0, 0, 1, 1] x :=
  pullStrands_pullStrands _ _ _ (by decide) x

theorem doubleStrand_two_doubleStrand_zero :
    doubleStrand 2 (doubleStrand 0 x) = pullStrands ![0, 0, 1, 1] x :=
  pullStrands_pullStrands _ _ _ (by decide) x

end FourStrands

/-- Every twist keeps the pentagon relation. -/
theorem SatisfiesPentagon.twist (hΦ : SatisfiesPentagon Φ) :
    SatisfiesPentagon (twist F Φ) := by
  unfold SatisfiesPentagon pentagonLeft pentagonRight ChordSeries.twist
  simp only [map_mul, idTensor_idTensor, idTensor_tensorId, tensorId_idTensor, tensorId_tensorId,
    doubleStrand_zero_idTensor, doubleStrand_two_tensorId, doubleStrand_zero_tensorId,
    doubleStrand_one_tensorId, doubleStrand_one_idTensor, doubleStrand_two_idTensor,
    doubleStrand_one_doubleStrand_one, doubleStrand_two_doubleStrand_one,
    doubleStrand_one_doubleStrand_zero, doubleStrand_zero_doubleStrand_zero,
    doubleStrand_zero_doubleStrand_one, doubleStrand_two_doubleStrand_zero]
  refine pentagon_twist ?hb ?hc ?hd ?hr ?cb ?dc ?cp ?cN ?cq ?Ip ?Jq ?vu ?ru ?vr ?vO ?vq ?ve
    ?uT ?up ?ua ?h
  case h => exact hΦ
  case hb => exact map_mul_inv (idTensor.comp (doubleStrand 0)) F
  case hc => exact map_mul_inv (extendStrands middlePair) F
  case hd => exact map_mul_inv (tensorId.comp (doubleStrand 1)) F
  case hr => exact map_mul_inv (pullStrands ![0, 0, 1, 1]) F
  case cb =>
    rw [← idTensor_tensorId]
    exact (commute_tensorId_doubleStrand _ _).map idTensor
  case dc =>
    rw [← tensorId_idTensor]
    exact ((commute_idTensor_doubleStrand _ _).map tensorId).symm
  case cp => exact commute_extendStrands_pullStrands _ middlePair 1 (by decide) _ _
  case cN => exact commute_extendStrands_pullStrands _ middlePair 1 (by decide) _ _
  case cq => exact commute_extendStrands_pullStrands _ middlePair 0 (by decide) _ _
  case Ip => exact commute_extendStrands_pullStrands _ (Fin.succEmb 3) 1 (by decide) _ _
  case Jq => exact commute_extendStrands_pullStrands _ Fin.castSuccEmb 0 (by decide) _ _
  case vu => exact commute_extendStrands_of_disjoint firstPair lastPair (by decide) _ _
  case ru => exact (commute_extendStrands_pullStrands _ lastPair 1 (by decide) _ _).symm
  case vr => exact commute_extendStrands_pullStrands _ firstPair 0 (by decide) _ _
  case vO => exact commute_extendStrands_pullStrands _ firstPair 0 (by decide) _ _
  case vq => exact commute_extendStrands_pullStrands _ firstPair 0 (by decide) _ _
  case ve =>
    rw [← tensorId_tensorId]
    exact (commute_tensorId_doubleStrand _ _).map tensorId
  case uT => exact commute_extendStrands_pullStrands _ lastPair 2 (by decide) _ _
  case up => exact commute_extendStrands_pullStrands _ lastPair 1 (by decide) _ _
  case ua =>
    rw [← idTensor_idTensor]
    exact (commute_idTensor_doubleStrand _ _).map idTensor

/-- The cancellations and commutations behind the hexagon relation of a twist. -/
private theorem hexagon_twist {M : Type*} [Monoid M] {x o w' w p p' s t A Q Φ R₁ R₂ R₃ : M}
    (hw : w * w' = 1) (hp : p * p' = 1) (wR : Commute w R₁) (pR : Commute p R₁)
    (xR : Commute x R₂) (oR : Commute o R₂) (sR : Commute s R₃) (tR : Commute t R₃)
    (h : A * R₁ * Φ = R₂ * Q * R₃) :
    x * o * A * p * w * R₁ * (w' * p' * Φ * s * t) = R₂ * (x * o * Q * s * t) * R₃ :=
  calc _ = x * o * A * p * (w * R₁) * w' * p' * Φ * s * t := by simp only [mul_assoc]
    _ = x * o * A * (p * R₁) * (w * w') * p' * Φ * s * t := by
        rw [wR.eq]; simp only [mul_assoc]
    _ = x * o * A * R₁ * (p * p') * Φ * s * t := by
        rw [hw, mul_one, pR.eq]; simp only [mul_assoc]
    _ = x * o * (A * R₁ * Φ) * s * t := by rw [hp, mul_one]; simp only [mul_assoc]
    _ = x * o * R₂ * Q * (R₃ * (s * t)) := by rw [h]; simp only [mul_assoc]
    _ = R₂ * (x * o) * Q * (s * t * R₃) := by
        rw [(xR.mul_left oR).eq, (sR.mul_left tR).symm.eq]
    _ = _ := by simp only [mul_assoc]

/-- The strands `0, 2` of three. -/
def outerPair : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩

/-- The images of the four factors of a twist under the permutations in the hexagon relation. -/
theorem permuteStrands_hexagon_factors (x : ChordSeries R 2)
    (hx : pullStrands (Equiv.swap (0 : Fin 2) 1) x = x) :
    (permuteStrands (finRotate 3) (idTensor x) = extendStrands outerPair x ∧
      permuteStrands (finRotate 3) (doubleStrand 1 x) = pullStrands ![0, 1, 0] x ∧
      permuteStrands (finRotate 3) (doubleStrand 0 x) = doubleStrand 1 x ∧
      permuteStrands (finRotate 3) (tensorId x) = idTensor x) ∧
    (permuteStrands (Equiv.swap 0 1) (idTensor x) = extendStrands outerPair x ∧
      permuteStrands (Equiv.swap 0 1) (doubleStrand 1 x) = pullStrands ![0, 1, 0] x ∧
      permuteStrands (Equiv.swap 0 1) (doubleStrand 0 x) = doubleStrand 0 x ∧
      permuteStrands (Equiv.swap 0 1) (tensorId x) = tensorId x) := by
  simp only [permuteStrands_eq_pullStrands, idTensor, tensorId, doubleStrand]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [pullStrands_extendStrands _ _ outerPair (Equiv.swap (0 : Fin 2) 1) (by decide), hx]
  · conv_rhs => rw [← hx]
    rw [pullStrands_pullStrands _ _ _ (fun _ => rfl),
      pullStrands_pullStrands _ _ _ (fun _ => rfl)]
    congr 2
    decide
  · conv_rhs => rw [← hx]
    rw [pullStrands_pullStrands _ _ _ (fun _ => rfl),
      pullStrands_pullStrands _ _ _ (fun _ => rfl)]
    congr 2
    decide
  · rw [pullStrands_extendStrands _ _ (Fin.succEmb 2) id (by decide), pullStrands_id]
  · rw [pullStrands_extendStrands _ _ outerPair id (by decide), pullStrands_id]
  · conv_rhs => rw [← hx]
    rw [pullStrands_pullStrands _ _ _ (fun _ => rfl),
      pullStrands_pullStrands _ _ _ (fun _ => rfl)]
    congr 2
    decide
  · rw [pullStrands_pullStrands _ _ _ (fun _ => rfl)]
    congr 2
    decide
  · rw [pullStrands_extendStrands _ _ Fin.castSuccEmb (Equiv.swap (0 : Fin 2) 1) (by decide), hx]

variable [Algebra ℚ R]

/-- Moving the strands of a chord moves the exponential of half of it. -/
theorem extendStrands_expHalfChord (ι : Fin 2 ↪ Fin m) :
    extendStrands ι (expHalfChord (R := R) 0 1) = expHalfChord (ι 0) (ι 1) := by
  rw [expHalfChord, expHalfChord, GradedCompletion.exp, GradedCompletion.exp, extendStrands,
    mapHom, GradedCompletion.map_evalSeries]
  refine GradedCompletion.evalSeries_congr ?_ _ _
  show extendStrands ι _ = _
  rw [map_smul]
  refine congrArg _ (ext fun n => ?_)
  rcases eq_or_ne n 1 with rfl | hn
  · rw [component_extendStrands, component_singleChord, component_singleChord,
      FramedChordSpace.extendStrands_singleChord]
  · simp [component_singleChord_of_ne _ _ hn]

/-- A twist by a symmetric series keeps the hexagon relation. -/
theorem SatisfiesHexagon.twist (hΦ : SatisfiesHexagon Φ)
    (hs : IsSymmetric (F : ChordSeries R 2)) : SatisfiesHexagon (twist F Φ) := by
  obtain ⟨hF, hF'⟩ := pullStrands_swap_of_symmetric hs
  obtain ⟨⟨a1, a2, -, -⟩, a5, a6, -, -⟩ := permuteStrands_hexagon_factors _ hF'
  obtain ⟨⟨-, -, b3, b4⟩, -, -, b7, b8⟩ := permuteStrands_hexagon_factors _ hF
  have h02 : expHalfChord (R := R) (0 : Fin 3) 2 = extendStrands outerPair (expHalfChord 0 1) :=
    (extendStrands_expHalfChord outerPair).symm
  have h01 : expHalfChord (R := R) (0 : Fin 3) 1 = tensorId (expHalfChord 0 1) :=
    (extendStrands_expHalfChord Fin.castSuccEmb).symm
  unfold SatisfiesHexagon hexagonLeft hexagonRight ChordSeries.twist
  simp only [map_mul, a1, a2, b3, b4, a5, a6, b7, b8]
  refine hexagon_twist (map_mul_inv idTensor F) (map_mul_inv (doubleStrand 1) F)
    (commute_idTensor_doubleStrand _ _) ((commute_expHalfChord_two _).map (doubleStrand 1)).symm
    ?_ ?_ ?_ ?_ hΦ
  · rw [h02]
    exact ((commute_expHalfChord_two _).map (extendStrands outerPair)).symm
  · rw [h02]
    exact (commute_extendStrands_pullStrands _ outerPair 0 (by decide) _ _).symm
  · rw [h01]
    exact (commute_tensorId_doubleStrand _ _).symm
  · rw [h01]
    exact ((commute_expHalfChord_two _).map tensorId).symm

end ChordSeries

end Canon.FiniteType
