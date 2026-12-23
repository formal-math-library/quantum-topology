import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeMorphism
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.HomogeneousPart

/-!
# A marked circle against a markless one

If the Koszul part of every resolution for one marking splits up to homotopy into `n` odd copies
of that for another, naturally for the maps at the crossings, and the other marking has one
markless circle more, the two markings give isomorphic complexes: the copies are the basis vectors
`1, X, …, X ^ (n - 1)` of the factor `A⟨1⟩` of that circle.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- An odd map of degree `k` that anticommutes with the differentials, between two shifts whose
parities differ by one and whose degrees differ by `-k`. -/
def oddShiftHom {M N : MatrixFactorization n w}
    (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) {k : ℤ} (hf : IsHomogeneousMap f k 1)
    (hd : ∀ v, N.differential (f v) = -f (M.differential v)) {p p' : ZMod 2} {q q' : ℤ}
    (hp : p' = p + 1) (hq : q' = q - k) : M.shift p q ⟶ N.shift p' q' :=
  ⟨f, fun i j m h => by
    obtain ⟨h₁, h₂⟩ := hf i j m h
    subst hp hq
    exact ⟨show N.parity j + (p + 1) = M.parity i + p + 0 by
        rw [h₁, show (p + 1 : ZMod 2) = 1 + p from add_comm _ _, ← add_assoc,
          add_assoc (M.parity i), show (1 : ZMod 2) + 1 = 0 by decide, add_zero, add_zero],
      show 2 * (m.degree : ℤ) + (N.degree j + (q - k)) = M.degree i + q + 0 by omega⟩,
    LinearMap.ext fun v => by
      subst hp
      show (N.shift (p + 1) q').differential (f v) = f ((M.shift p q).differential v)
      simp only [shift_differential]
      obtain rfl | rfl := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) p
      · rw [if_neg (by decide : ¬ ((0 : ZMod 2) + 1 = 0)), if_pos rfl]
        exact (congrArg Neg.neg (hd v)).trans (neg_neg _)
      · rw [if_pos (by decide : (1 : ZMod 2) + 1 = 0), if_neg one_ne_zero]
        exact (hd v).trans (map_neg f _).symm⟩

/-- `M` is up to homotopy the sum of `n` copies of `N`, the copy `l` shifted by `⟨1⟩` and in
degree by `2 l + 1 - n`. -/
structure OddSplitting (M N : MatrixFactorization n w) where
  /-- The projections to the copies. -/
  proj : Fin n → (M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier)
  /-- The inclusions of the copies. -/
  incl : Fin n → (N.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier)
  /-- The homotopy from the sum of the projectors to the identity. -/
  homotopy : M.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier
  proj_homogeneous : ∀ l, IsHomogeneousMap (proj l) (n - 1 - 2 * ((l : ℕ) : ℤ)) 1
  proj_differential : ∀ l v, N.differential (proj l v) = -proj l (M.differential v)
  incl_differential : ∀ l u, M.differential (incl l u) = -incl l (N.differential u)
  proj_incl : ∀ l l' u, proj l (incl l' u) = if l = l' then u else 0
  sub_sum_incl_proj : ∀ v,
    v - ∑ l, incl l (proj l v) = M.differential (homotopy v) + homotopy (M.differential v)

end MatrixFactorization

open MatrixFactorization

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} {ν μ : Marking D} {n : ℕ} {ε : Fin b → Bool}
  {hε : D.isInward = ε} (S : ∀ s, OddSplitting (ν.koszulPart n hε s) (μ.koszulPart n hε s))
  (ψ : μ.CircleBasis n ≃ ν.CircleBasis n × Fin n)
  (hdeg : ∀ e, μ.circleDegree n e =
    ν.circleDegree n (ψ e).1 + (2 * (((ψ e).2 : ℕ) : ℤ) + 1 - n))
  (hcard : Fintype.card μ.MarklessCircle = Fintype.card ν.MarklessCircle + 1)

/-- The map of chains in degree `i` from the projections to the copies. -/
def splitChainsHom (i : ℤ) : ν.chains n hε i ⟶ μ.chains n hε i :=
  piLift _ fun x =>
    piProj (ν.summand n hε i) (x.1, (ψ x.2).1) ≫
      oddShiftHom ((S x.1.1).proj (ψ x.2).2) ((S x.1.1).proj_homogeneous _)
        ((S x.1.1).proj_differential _) (by rw [hcard, Nat.cast_add, Nat.cast_one])
        (by rw [hdeg x.2]; ring)

lemma splitChainsHom_apply (i : ℤ) (v : (ν.chains n hε i).Carrier) (x : μ.Summand n i) :
    (splitChainsHom S ψ hdeg hcard i).1 v x =
      (S x.1.1).proj (ψ x.2).2 (v (x.1, (ψ x.2).1)) := rfl

variable (hS : ∀ s c l (v : Finset (Fin ν.numRows) → ν.Ring), EndsAt D s c →
  (S s).proj l (ν.neighbourMap n s c v) =
    μ.neighbourMap n s c ((S (symmDiff s {c})).proj l v))

include hS in
lemma splitChainsHom_comm (i : ℤ) :
    splitChainsHom S ψ hdeg hcard i ≫ μ.cubeDifferential n hε i =
      ν.cubeDifferential n hε i ≫ splitChainsHom S ψ hdeg hcard (i + 1) := by
  refine MatrixFactorization.hom_ext (LinearMap.ext fun v => funext fun y => ?_)
  show μ.cubeMap n hε i ((splitChainsHom S ψ hdeg hcard i).1 v) y =
    (S y.1.1).proj (ψ y.2).2 (ν.cubeMap n hε i v (y.1, (ψ y.2).1))
  rw [cubeMap_apply, cubeMap_apply]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
    (map_sum ((S y.1.1).proj (ψ y.2).2) _ _).symm
  by_cases h : EndsAt D y.1.1 c
  · rw [dif_pos h, dif_pos h]
    refine Eq.trans ?_ (map_zsmul ((S y.1.1).proj (ψ y.2).2) _ _).symm
    exact congrArg (edgeSign D y.1.1 c • ·) (hS y.1.1 c _ _ h).symm
  · rw [dif_neg h, dif_neg h]
    exact (map_zero ((S y.1.1).proj (ψ y.2).2)).symm

include S ψ hdeg hcard hS in
/-- Splittings of the Koszul parts that commute with the maps at the crossings give an
isomorphism of the complexes. -/
theorem nonempty_tangleComplex_iso_of_oddSplitting :
    Nonempty (ν.tangleComplex n hε ≅ μ.tangleComplex n hε) := by
  refine nonempty_tangleComplex_iso_of_chains (splitChainsHom S ψ hdeg hcard)
    (splitChainsHom_comm S ψ hdeg hcard hS) fun i => ?_
  let G : (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ] (ν.chains n hε i).Carrier :=
    LinearMap.pi fun y => ∑ l, (S y.1.1).incl l ∘ₗ
      LinearMap.proj (φ := fun x => (μ.summand n hε i x).Carrier) (y.1, ψ.symm (y.2, l))
  let u : MvPolynomial (Fin b) ℚ := if (Fintype.card ν.MarklessCircle : ZMod 2) = 0 then -1 else 1
  let H : (ν.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ] (ν.chains n hε i).Carrier :=
    LinearMap.pi fun y => u • ((S y.1.1).homotopy ∘ₗ
      LinearMap.proj (φ := fun x => (ν.summand n hε i x).Carrier) y)
  have hG : ∀ x y, G x y = ∑ l, (S y.1.1).incl l (x (y.1, ψ.symm (y.2, l))) := fun x y =>
    LinearMap.sum_apply _ _ _
  have hH : ∀ v y, H v y = u • (S y.1.1).homotopy (v y) := fun v y => rfl
  suffices h : ∃ g₀ : μ.chains n hε i ⟶ ν.chains n hε i, g₀.1 = shiftPart G 0 0 ∧
      IsNullHomotopic (splitChainsHom S ψ hdeg hcard i ≫ g₀ - 𝟙 _) ∧
      IsNullHomotopic (g₀ ≫ splitChainsHom S ψ hdeg hcard i - 𝟙 _) from
    h.imp fun _ h => ⟨h.2.1, h.2.2⟩
  refine exists_homotopy_inverse_of_linear (splitChainsHom S ψ hdeg hcard i) G
    (LinearMap.ext fun x => funext fun y => ?_) H (fun v => funext fun y => ?_) 0
    (fun x => funext fun y => ?_)
  · show (ν.summand n hε i y).differential (G x y) = G ((μ.chains n hε i).differential x) y
    rw [hG, hG]
    refine (map_sum (ν.summand n hε i y).differential _ _).trans
      (Finset.sum_congr rfl fun l _ => ?_)
    show _ = (S y.1.1).incl l ((μ.summand n hε i (y.1, ψ.symm (y.2, l))).differential
      (x (y.1, ψ.symm (y.2, l))))
    simp only [summand, shift_differential, hcard, Nat.cast_add, Nat.cast_one]
    obtain hp | hp := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1)
      (Fintype.card ν.MarklessCircle : ZMod 2)
    · simp only [hp, if_true, zero_add, one_ne_zero, if_false]
      exact ((S y.1.1).incl_differential l _).trans (map_neg ((S y.1.1).incl l) _).symm
    · simp only [hp, one_ne_zero, if_false, show (1 : ZMod 2) + 1 = 0 by decide, if_true]
      exact (congrArg Neg.neg ((S y.1.1).incl_differential l _)).trans (neg_neg _)
  · show G ((splitChainsHom S ψ hdeg hcard i).1 v) y - v y =
      (ν.summand n hε i y).differential (H v y) + H ((ν.chains n hε i).differential v) y
    rw [hG, hH, hH]
    have hv : ∀ l, (splitChainsHom S ψ hdeg hcard i).1 v (y.1, ψ.symm (y.2, l)) =
        (S y.1.1).proj l (v y) := fun l => by
      have : ∀ z : ν.CircleBasis n × Fin n, z = (y.2, l) →
          (S y.1.1).proj z.2 (v (y.1, z.1)) = (S y.1.1).proj l (v y) := by rintro z rfl; rfl
      exact this _ (ψ.apply_symm_apply _)
    refine (congrArg (fun t : (ν.summand n hε i y).Carrier => t - v y)
        (Finset.sum_congr rfl fun l _ =>
      congrArg ((S y.1.1).incl l) (hv l))).trans ?_
    show _ = _ + u • (S y.1.1).homotopy ((ν.summand n hε i y).differential (v y))
    simp only [summand, shift_differential, u]
    have h := congrArg Neg.neg ((S y.1.1).sub_sum_incl_proj (v y))
    refine ((neg_sub _ _).symm.trans h).trans ?_
    by_cases hp : (Fintype.card ν.MarklessCircle : ZMod 2) = 0
    · simp only [if_pos hp, neg_one_smul]
      exact (neg_add _ _).trans
        (congrArg (· + _) (map_neg (ν.koszulPart n hε y.1.1).differential _).symm)
    · simp only [if_neg hp, one_smul]
      exact (neg_add _ _).trans (congrArg _ (map_neg (S y.1.1).homotopy _).symm)
  · rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
    show (splitChainsHom S ψ hdeg hcard i).1 (G x) y - x y = 0
    rw [splitChainsHom_apply, hG]
    refine sub_eq_zero.2 ((map_sum ((S y.1.1).proj (ψ y.2).2) _ _).trans
      ((Finset.sum_eq_single (ψ y.2).2
        (fun l _ hl => ((S y.1.1).proj_incl _ _ _).trans (if_neg hl.symm))
        fun h => absurd (Finset.mem_univ _) h).trans
          (((S y.1.1).proj_incl _ _ _).trans ((if_pos rfl).trans ?_))))
    have : ∀ z, z = y.2 → x (y.1, z) = x y := by rintro z rfl; rfl
    exact this _ (ψ.symm_apply_apply y.2)

end Marking

end Canon.LinkHomology.KhovanovRozansky
