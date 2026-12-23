/-
Upper cluster algebras over a ground ring.
-/
import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Canon.StatementNotions.UpperClusterAlgebra

/-!
# Upper cluster algebras over a ground ring

By the Laurent phenomenon the variables of all seeds have values wherever the Laurent polynomials in
one cluster have. The upper cluster algebra over a ground ring is made of the Laurent polynomials in
these values.

## Main definition

* `StatementNotions.UpperClusterAlgebra.value`: the value of a cluster variable.

## Main results

* `StatementNotions.UpperClusterAlgebra.mem_iff_value`: the elements of the upper cluster algebra over
  any ground ring.
* `StatementNotions.UpperClusterAlgebra.mem_of_forall_mem_laurentRing`: what is a Laurent polynomial
  in every cluster lies in it.
-/

noncomputable section

namespace StatementNotions.UpperClusterAlgebra

open Cluster ClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Type*} (K : Type*) [CommRing R] [Field K] [Algebra R K]
  {S T : SemifieldSeed P F ι} [Algebra S.laurentRing K]

/-- The value in `K` of a coefficient. -/
def coeffValue (S : SemifieldSeed P F ι) [Algebra S.laurentRing K] : P →* K :=
  ((algebraMap S.laurentRing K).comp (algebraMap _ _)).toMonoidHom.comp (MonoidAlgebra.of ℤ P)

/-- The value in `K` of a variable of a seed that is reached from `S`. -/
def value (hT : S.Reachable T) (i : ι) : K :=
  algebraMap S.laurentRing K ⟨T.x i, SemifieldSeed.mem_laurentRing_of_reachable hT i⟩

variable {K} in
/-- The mutation of the values of a seed gives the values of the mutated seed. -/
theorem mutate_value {c : P →* R} (hc : ∀ p, algebraMap R K (c p) = coeffValue K S p)
    (hT : S.Reachable T) {k : ι} (h0 : value K hT k ≠ 0) (hU : S.Reachable (T.mutate k)) :
    upperClusterAlgebra.mutate c (value K hT, T.y, T.B) k =
      (value K hU, (T.mutate k).y, (T.mutate k).B) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change Function.update (value K hT) k
    ((algebraMap R K (c (T.y k)) * ∏ i, value K hT i ^ (T.B i k).toNat +
      ∏ i, value K hT i ^ (-T.B i k).toNat) /
        (algebraMap R K (c (T.y k + 1)) * value K hT k)) i = value K hU i
  let a : ι → S.laurentRing := fun i =>
    ⟨T.x i, SemifieldSeed.mem_laurentRing_of_reachable hT i⟩
  let b : ι → S.laurentRing := fun i =>
    ⟨(T.mutate k).x i, SemifieldSeed.mem_laurentRing_of_reachable hU i⟩
  let e : P → S.laurentRing := fun p =>
    algebraMap (MonoidAlgebra ℤ P) S.laurentRing (MonoidAlgebra.of ℤ P p)
  by_cases hi : i = k
  · rw [hi, Function.update_self, hc, hc, div_eq_iff (mul_ne_zero
      ((Group.isUnit (T.y k + 1)).map (coeffValue K S)).ne_zero h0)]
    have hx : (SemifieldSeed.coeff (T.y k) : F) * ∏ i, T.x i ^ (T.B i k).toNat +
        ∏ i, T.x i ^ (-T.B i k).toNat =
          (T.mutate k).x k * ((SemifieldSeed.coeff (T.y k + 1) : F) * T.x k) := by
      have := (algebraMap (MonoidAlgebra ℤ P) F).domain_nontrivial
      have h1 : (SemifieldSeed.coeff (T.y k + 1) : F) ≠ 0 :=
        ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
      have h2 : T.x k ≠ 0 := T.algebraicIndependent.ne_zero k
      change _ = Function.update T.x k (T.exchangeVariable k) k * _
      rw [Function.update_self, SemifieldSeed.exchangeVariable]
      first
        | exact (div_eq_iff (mul_ne_zero h1 h2)).1 rfl
        | field_simp
    have hinj : Function.Injective S.laurentRing.val := Subtype.val_injective
    have key : e (T.y k) * ∏ i, a i ^ (T.B i k).toNat + ∏ i, a i ^ (-T.B i k).toNat =
        b k * (e (T.y k + 1) * a k) := by
      refine hinj ?_
      simp only [map_add, map_mul, map_prod, map_pow]
      exact hx
    have h := congrArg (algebraMap S.laurentRing K) key
    simp only [map_add, map_mul, map_prod, map_pow] at h
    exact h
  · rw [Function.update_of_ne hi]
    have hab : a i = b i := Subtype.ext (by
      change T.x i = Function.update T.x k _ i
      rw [Function.update_of_ne hi])
    have h := congrArg (algebraMap S.laurentRing K) hab
    exact h

variable {K} in
/-- The upper cluster algebra over `R` is made of the Laurent polynomials over `R` in the
coefficients and in the values of the cluster variables of every seed. Here `c` gives the
coefficients in `R`, and the values of the cluster variables are not `0`, so that they can be
mutated in `K`. -/
theorem mem_iff_value {c : P →* R} (hc : ∀ p, algebraMap R K (c p) = coeffValue K S p)
    (hx : AlgebraicIndependent R (value K (S := S) (T := S) Relation.ReflTransGen.refl))
    (hK : Subfield.closure (Set.range (algebraMap R K) ∪
      Set.range (value K (S := S) (T := S) Relation.ReflTransGen.refl)) = ⊤)
    (hB : S.B.IsSkewSymmetrizable)
    (h0 : ∀ T (hT : S.Reachable T) i, value K hT i ≠ 0) {z : K} :
    z ∈ upperClusterAlgebra c hx hK S.y hB ↔
      ∀ T (hT : S.Reachable T),
        z ∈ Algebra.adjoin R (Set.range (coeffValue K S) ∪
          (Set.range (value K hT) ∪ Set.range fun i => (value K hT i)⁻¹)) := by
  have step (T : SemifieldSeed P F ι) (hT : S.Reachable T) (k : ι) : S.Reachable (T.mutate k) :=
    Relation.ReflTransGen.tail hT ⟨k, rfl⟩
  -- every reachable seed is given by a list of mutations
  have hpath (T : SemifieldSeed P F ι) (hT : S.Reachable T) :
      ∃ (ks : List ι) (hT : S.Reachable T), ks.foldl (upperClusterAlgebra.mutate c)
        (value K (S := S) (T := S) Relation.ReflTransGen.refl, S.y, S.B) =
          (value K hT, T.y, T.B) := by
    induction hT with
    | refl => exact ⟨[], Relation.ReflTransGen.refl, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨k, rfl⟩ := hstep
      obtain ⟨ks, hU, hks⟩ := ih
      refine ⟨ks ++ [k], step _ hU k, ?_⟩
      rw [List.foldl_append, hks]
      exact mutate_value hc hU (h0 _ hU k) (step _ hU k)
  -- every list of mutations gives a reachable seed
  have hreach (ks : List ι) : ∀ (T : SemifieldSeed P F ι) (hT : S.Reachable T),
      ∃ (U : SemifieldSeed P F ι) (hU : S.Reachable U),
        ks.foldl (upperClusterAlgebra.mutate c) (value K hT, T.y, T.B) =
          (value K hU, U.y, U.B) := by
    induction ks with
    | nil => exact fun T hT => ⟨T, hT, rfl⟩
    | cons k ks ih =>
      intro T hT
      rw [List.foldl_cons, mutate_value hc hT (h0 T hT k) (step T hT k)]
      exact ih _ (step T hT k)
  -- the coefficients lie in the ground ring
  have hG (T : SemifieldSeed P F ι) (hT : S.Reachable T) :
      Algebra.adjoin R (Set.range (coeffValue K S) ∪
        (Set.range (value K hT) ∪ Set.range fun i => (value K hT i)⁻¹)) =
      Algebra.adjoin R (Set.range (value K hT) ∪ Set.range fun i => (value K hT i)⁻¹) := by
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset ?_ Algebra.subset_adjoin))
      (Algebra.adjoin_mono Set.subset_union_right)
    rintro _ ⟨p, rfl⟩
    rw [← hc]
    exact Subalgebra.algebraMap_mem _ _
  let G : (ι → K) × (ι → P) × Matrix ι ι ℤ → Subalgebra R K := fun s =>
    Algebra.adjoin R (Set.range s.1 ∪ Set.range fun i => (s.1 i)⁻¹)
  rw [upperClusterAlgebra, Algebra.mem_iInf]
  constructor
  · intro h T hT
    obtain ⟨ks, _, hks⟩ := hpath T hT
    rw [hG T hT]
    exact (congrArg (z ∈ G ·) hks).mp (h ks)
  · intro h ks
    obtain ⟨T, hT, hks⟩ := hreach ks S Relation.ReflTransGen.refl
    have hz := h T hT
    rw [hG T hT] at hz
    exact (congrArg (z ∈ G ·) hks).mpr hz

/-- Over every ground ring with the coefficients, what is a Laurent polynomial in every cluster lies
in the upper cluster algebra. -/
theorem mem_of_forall_mem_laurentRing [Algebra R F] {c : P →* R}
    (hc : ∀ p, algebraMap R F (c p) = SemifieldSeed.coeff p)
    (hx : AlgebraicIndependent R S.x)
    (hF : Subfield.closure (Set.range (algebraMap R F) ∪ Set.range S.x) = ⊤)
    (hB : S.B.IsSkewSymmetrizable) {z : F}
    (hz : ∀ T, S.Reachable T → z ∈ T.laurentRing) :
    z ∈ upperClusterAlgebra c hx hF S.y hB := by
  have := (algebraMap (MonoidAlgebra ℤ P) F).domain_nontrivial
  refine (mem_iff_value (K := F) (S := S) (c := c) hc hx hF hB
    fun T _ i => T.algebraicIndependent.ne_zero i).2 fun T hT => ?_
  replace hz := hz T hT
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin (.inr hz)
  | algebraMap c =>
    induction c using MonoidAlgebra.induction_on with
    | of p => exact Algebra.subset_adjoin (.inl ⟨p, rfl⟩)
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | smul n a ha => rw [map_zsmul]; exact zsmul_mem ha n
  | add z w _ _ hz hw => exact add_mem hz hw
  | mul z w _ _ hz hw => exact mul_mem hz hw

end StatementNotions.UpperClusterAlgebra
