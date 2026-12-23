import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.RankOne

/-!
# The algebra of paths is full on a sector

Fix colours, that is highest weights up to order, a set of summands, a total weight and a word
`η` counting the roots by which it lies below the colours. The sector is spanned by the products,
between two rows of tokens along `η`, of weight vectors of summands of these colours and this
total. The algebra in path coordinates restricts onto all endomorphisms of the sector.

## Main definitions

* `Canon.WeightRepresentation.Summands.sector`: the sector.
* `Canon.WeightRepresentation.Summands.slotProjection`: projections on summands and on weights of
  the first factors.

## Main results

* `Canon.WeightRepresentation.Summands.slotProjection_powerVec`
* `Canon.WeightRepresentation.Summands.exists_forall_eq_on_sector`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup RootDatum.TriangularModel

/-- The half acts through combinations of monomials. -/
theorem raise_lower_mem_span (V : WeightRepresentation D.weightLattice q) (y : Pos D q) :
    V.raise y ∈ Submodule.span k (Set.range V.monomialE) ∧
      V.lower y ∈ Submodule.span k (Set.range V.monomialF) := by
  have hmul : ∀ (f : List I → Module.End k V.space), (∀ s t, f (s ++ t) = f s * f t) →
      ∀ {a b}, a ∈ Submodule.span k (Set.range f) → b ∈ Submodule.span k (Set.range f) →
        a * b ∈ Submodule.span k (Set.range f) := by
    intro f hf a b ha hb
    have := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨s ++ t, hf s t⟩
  induction y using Pos.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp [monomialE]⟩),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp [monomialF]⟩)⟩
  | theta i =>
    exact ⟨Submodule.subset_span ⟨[i], by simp [monomialE, raise_theta]⟩,
      Submodule.subset_span ⟨[i], by simp [monomialF, lower_theta]⟩⟩
  | mul a b ha hb =>
    simp only [map_mul]
    exact ⟨hmul _ (fun s t => by simp [monomialE]) ha.1 hb.1,
      hmul _ (fun s t => by simp [monomialF]) ha.2 hb.2⟩
  | add a b ha hb =>
    simp only [map_add]
    exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩

namespace IsHighest

variable {L : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space}
  {φ : L.space →ₗ[k] k} (h : IsHighest L l v φ)

include h

/-- A weight space is spanned by the monomials in the `F i` at the highest weight vector. -/
theorem mem_span_monomialF {μ : I → ℤ} {x : L.space} (hx : x ∈ L.weightSpace μ) :
    x ∈ Submodule.span k {z | ∃ t : List I,
      μ + (t.map D.weightLattice.root).sum = l ∧ z = L.monomialF t v} := by
  obtain ⟨y, hy⟩ := h.generated x
  rw [← L.weightProj_self hx, ← hy]
  generalize L.lower y = a, (L.raise_lower_mem_span y).2 = ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨t, rfl⟩ := ha
    have hm := L.monomialF_mem t h.mem
    by_cases e : l - (t.map D.weightLattice.root).sum = μ
    · exact Submodule.subset_span ⟨t, by rw [← e, sub_add_cancel], L.weightProj_self (e ▸ hm)⟩
    · rw [L.weightProj_ne e hm]
      exact zero_mem _
  | zero => simp
  | add a b _ _ ha hb =>
    rw [LinearMap.add_apply, map_add]
    exact add_mem ha hb
  | smul r a _ ha =>
    rw [LinearMap.smul_apply, map_smul]
    exact Submodule.smul_mem _ r ha

/-- The functionals on a weight space are combinations of coefficients of monomials in the
`E i`. -/
theorem span_coeff_monomialE_eq_top (μ : I → ℤ) :
    Submodule.span k {χ : Module.Dual k (L.weightSpace μ) | ∃ s : List I,
      μ + (s.map D.weightLattice.root).sum = l ∧
        χ = φ ∘ₗ L.monomialE s ∘ₗ (L.weightSpace μ).subtype} = ⊤ := by
  set W := Submodule.span k {χ : Module.Dual k (L.weightSpace μ) | ∃ s : List I,
      μ + (s.map D.weightLattice.root).sum = l ∧
        χ = φ ∘ₗ L.monomialE s ∘ₗ (L.weightSpace μ).subtype}
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
  suffices W.dualCoannihilator = ⊥ by rw [this, Submodule.dualAnnihilator_bot]
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2 (Subtype.ext (h.separating _ fun y => ?_))
  generalize L.raise y = a, (L.raise_lower_mem_span y).1 = ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s, rfl⟩ := ha
    by_cases e : μ + (s.map D.weightLattice.root).sum = l
    · exact (Submodule.mem_dualCoannihilator x).1 hx _ (Submodule.subset_span ⟨s, e, rfl⟩)
    · exact h.apply_of_ne _ e _ (L.monomialE_mem s x.2)
  | zero => simp
  | add a b _ _ ha hb => rw [LinearMap.add_apply, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [LinearMap.smul_apply, map_smul, ha, smul_zero]

end IsHighest

variable {Z : WeightRepresentation D.weightLattice q}

/-- A product is a combination of the products of spanning vectors. -/
theorem powerVec_mem_of_span {n : ℕ} {K : Submodule k (Z.tensorPower n).space} {ι : Type*}
    (G : ι → Set Z.space) : ∀ (js : List ι) (x : ι → Z.space) (B A : List Z.space),
      n = B.length + (js.length + A.length) → (∀ j, x j ∈ Submodule.span k (G j)) →
      (∀ g : List Z.space, List.Forall₂ (fun y j => y ∈ G j) g js →
        powerVec Z n (B ++ (g ++ A)) ∈ K) →
      powerVec Z n (B ++ (js.map x ++ A)) ∈ K
  | [], x, B, A, _, _, hg => by simpa using hg [] List.Forall₂.nil
  | j :: js, x, B, A, hn, hx, hg => by
    simp only [List.length_cons] at hn
    have hlen : n = B.length + ((js.map x ++ A).length + 1) := by simp; omega
    simp only [List.map_cons, List.cons_append]
    generalize x j = y, hx j = hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      have := powerVec_mem_of_span (K := K) G js x (B ++ [y]) A (by simp; omega) hx fun g hg' => by
        simpa using hg (y :: g) (List.Forall₂.cons hy hg')
      simpa using this
    | zero =>
      have := powerVec_smul Z B (js.map x ++ A) 0 0
      rw [← hlen, zero_smul, zero_smul] at this
      rw [this]
      exact zero_mem _
    | add a b _ _ ha hb =>
      have := powerVec_add Z B (js.map x ++ A) a b
      rw [← hlen] at this
      rw [this]
      exact add_mem ha hb
    | smul r a _ ha =>
      have := powerVec_smul Z B (js.map x ++ A) r a
      rw [← hlen] at this
      rw [this]
      exact Submodule.smul_mem _ r ha

namespace Summands

variable {R : Type} (S : Summands Z R)

/-- The vector lies in the summand and the weight of the slot. -/
def Fits (x : Z.space) (σ : R × (I → ℤ)) : Prop :=
  ∃ u ∈ (S.rep σ.1).weightSpace σ.2, (S.incl σ.1).toLinearMap u = x

/-- An included weight vector fits its summand and weight. -/
theorem fits_incl {r : R} {μ : I → ℤ} {u : (S.rep r).space} (hu : u ∈ (S.rep r).weightSpace μ) :
    S.Fits ((S.incl r).toLinearMap u) (r, μ) := ⟨u, hu, rfl⟩

variable (tok : I → R)

/-- The slots of tokens along `η` around those of `m` factors. -/
def slots (η : List I) {m : ℕ} (r : Fin m → R) (ν : Fin m → I → ℤ) : List (R × (I → ℤ)) :=
  η.map (fun i => (tok i, S.wt (tok i))) ++
    (List.ofFn (fun j => (r j, ν j)) ++ η.map fun i => (tok i, S.wt (tok i)))

/-- Vectors of given summands and weights between two rows of tokens fit their slots. -/
theorem forall₂_between (η : List I) {m : ℕ} (r : Fin m → R) (ν : Fin m → I → ℤ)
    (u : ∀ j, (S.rep (r j)).weightSpace (ν j)) :
    List.Forall₂ S.Fits
      (S.between tok η (List.ofFn fun j => (S.incl (r j)).toLinearMap (u j)))
      (S.slots tok η r ν) := by
  have h : List.Forall₂ S.Fits (η.map fun i => S.topVec (tok i))
      (η.map fun i => (tok i, S.wt (tok i))) :=
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun i _ => S.fits_incl (S.isHighest (tok i)).mem))
  refine List.rel_append h (List.rel_append ?_ h)
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun j _ => S.fits_incl (u j).2))

/-- The span of the products between two rows of tokens along `η` of weight vectors of summands
in `V` with colours `col` up to order and weights of sum `μ`. -/
def sector (n : ℕ) (η : List I) (V : Set R) {m : ℕ} (col : Fin m → I → ℤ) (μ : I → ℤ) :
    Submodule k (Z.tensorPower n).space :=
  Submodule.span k {x | ∃ (r : Fin m → R) (ν : Fin m → I → ℤ)
      (u : ∀ j, (S.rep (r j)).weightSpace (ν j)), (∀ j, r j ∈ V) ∧
    ((List.ofFn r).map S.wt).Perm (List.ofFn col) ∧ ∑ j, ν j = μ ∧
    x = powerVec Z n (S.between tok η (List.ofFn fun j => (S.incl (r j)).toLinearMap (u j)))}

/-- A vector of the slot has its weight. -/
theorem fits_mem {x : Z.space} {σ : R × (I → ℤ)} (h : S.Fits x σ) : x ∈ Z.weightSpace σ.2 := by
  obtain ⟨u, hu, rfl⟩ := h
  exact (S.incl σ.1).map_mem _ u hu

/-- The products of the slots have the sum of their weights. -/
theorem powerVec_mem_sum {xs : List Z.space} {σ : List (R × (I → ℤ))}
    (h : List.Forall₂ S.Fits xs σ) :
    powerVec Z xs.length xs ∈ (Z.tensorPower xs.length).weightSpace (σ.map Prod.snd).sum :=
  powerVec_mem (List.forall₂_map_right_iff.2 (h.imp fun _ _ h => S.fits_mem h))

/-- The slots match the summands, and the given weights of the first factors, above the weight
`b`. -/
def Matches (b : I → ℤ) : List (R × Option (I → ℤ)) → List (R × (I → ℤ)) → Prop
  | [], [] => True
  | (r, o) :: σ, (r', ρ) :: σ' =>
    r' = r ∧ (∀ ν, o = some ν → b + (σ'.map Prod.snd).sum + ρ = ν) ∧ Matches b σ σ'
  | _, _ => False

/-- Slots with all weights of the first factors given, above the weight `b`. -/
def cumulate (b : I → ℤ) : List (R × (I → ℤ)) → List (R × Option (I → ℤ))
  | [] => []
  | (r, ρ) :: τ => (r, some (b + (τ.map Prod.snd).sum + ρ)) :: cumulate b τ

omit S in
/-- Cumulating does not change the length. -/
theorem length_cumulate (b : I → ℤ) : ∀ τ : List (R × (I → ℤ)), (cumulate b τ).length = τ.length
  | [] => rfl
  | (r, ρ) :: τ => by simp [cumulate, length_cumulate b τ]

omit S in
/-- A list matches the cumulated constraints of a list exactly when it is this list. -/
theorem matches_cumulate_iff (b : I → ℤ) :
    ∀ {τ σ' : List (R × (I → ℤ))}, Matches b (cumulate b τ) σ' ↔ σ' = τ
  | [], [] => by simp [cumulate, Matches]
  | [], s :: σ' => by simp [cumulate, Matches]
  | t :: τ, [] => by simp [cumulate, Matches]
  | (r, ρ) :: τ, (r', ρ') :: σ' => by
    simp only [cumulate, Matches, matches_cumulate_iff b, List.cons.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁, h₂, rfl⟩
      exact ⟨⟨h₁, add_left_cancel (h₂ _ rfl)⟩, rfl⟩
    · rintro ⟨⟨h₁, h₂⟩, rfl⟩
      exact ⟨h₁, fun ν e => by rw [h₂]; exact Option.some.inj e, rfl⟩

omit S in
/-- With no constraint on weights only the summands have to agree. -/
theorem matches_none_iff (b : I → ℤ) : ∀ {rs : List R} {σ' : List (R × (I → ℤ))},
    Matches b (rs.map fun r => (r, none)) σ' ↔ σ'.map Prod.fst = rs
  | [], [] => by simp [Matches]
  | [], s :: σ' => by simp [Matches]
  | r :: rs, [] => by simp [Matches]
  | r :: rs, (r', ρ) :: σ' => by simp [Matches, matches_none_iff b]

omit S in
/-- Matching a concatenation is matching both parts, the first after the weight of the second. -/
theorem matches_append_iff (b : I → ℤ) {σ₂ : List (R × Option (I → ℤ))}
    {σ₂' : List (R × (I → ℤ))} :
    ∀ {σ₁ : List (R × Option (I → ℤ))} {σ₁' : List (R × (I → ℤ))}, σ₁.length = σ₁'.length →
      (Matches b (σ₁ ++ σ₂) (σ₁' ++ σ₂') ↔
        Matches (b + (σ₂'.map Prod.snd).sum) σ₁ σ₁' ∧ Matches b σ₂ σ₂')
  | [], [], _ => by simp [Matches]
  | (r, o) :: σ₁, (r', ρ) :: σ₁', hl => by
    simp only [List.cons_append, Matches, List.map_append, List.sum_append,
      matches_append_iff b (σ₁ := σ₁) (σ₁' := σ₁') (by simpa using hl)]
    rw [show b + ((σ₁'.map Prod.snd).sum + (σ₂'.map Prod.snd).sum) + ρ =
      b + (σ₂'.map Prod.snd).sum + (σ₁'.map Prod.snd).sum + ρ by abel]
    tauto

/-- The projection on summands and, where given, weights of the first factors. -/
def slotProjection (n : ℕ) : List (R × Option (I → ℤ)) → Module.End k (Z.tensorPower n).space
  | [] => 1
  | (r, o) :: σ => o.elim 1 (fun ν => prefixProj Z (σ.length + 1) ν n) *
      (if h : σ.length < n then (powerSingle (S.proj r ≫ S.incl r) n σ.length h).toLinearMap
        else 1) * slotProjection n σ

/-- A projection on a weight of the first factors, on a product of weight vectors. -/
theorem prefixProj_powerVec_append {A : List Z.space} {σ : List (R × (I → ℤ))}
    (hA : List.Forall₂ S.Fits A σ) (ν : I → ℤ) [Decidable ((σ.map Prod.snd).sum = ν)] :
    ∀ (B : List Z.space) {n}, n = B.length + A.length →
      prefixProj Z A.length ν n (powerVec Z n (B ++ A)) =
        if (σ.map Prod.snd).sum = ν then powerVec Z n (B ++ A) else 0
  | [], n, hn => by
    obtain rfl : n = A.length := by simpa using hn
    rw [prefixProj_self, List.nil_append]
    split_ifs with e
    · exact weightProj_self _ (e ▸ S.powerVec_mem_sum hA)
    · exact weightProj_ne _ e (S.powerVec_mem_sum hA)
  | x :: B, n, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [prefixProj_succ Z (by simp at hn; omega), List.cons_append, powerVec_cons]
    refine (congrArg (· ⊗ₜ[k] x)
      (prefixProj_powerVec_append hA ν B (n := m) (by simp at hn; omega))).trans ?_
    by_cases e : (σ.map Prod.snd).sum = ν
    · rw [if_pos e]; exact (if_pos e).symm
    · rw [if_neg e]; exact (TensorProduct.zero_tmul _ _).trans (if_neg e).symm

variable {c : Z.tensor Z ⟶ Z.tensor Z}
  {J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space)} {n : ℕ}

/-- A projection on slots is in the algebra. -/
theorem slotProjection_mem : ∀ {σ : List (R × Option (I → ℤ))}, σ.length ≤ n →
    S.slotProjection n σ ∈ pathAlgebra J c n
  | [], _ => one_mem _
  | (r, o) :: σ, hσ => by
    simp only [List.length_cons] at hσ
    refine mul_mem (mul_mem ?_ ?_) (slotProjection_mem (by omega))
    · cases o with
      | none => exact one_mem _
      | some ν => exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨_, _, by omega, rfl⟩))
    · rw [dif_pos (by omega)]
      exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
variable (horth : ∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0)

include horth

open Classical in
/-- A projection on slots keeps the matching products of weight vectors and kills the others. -/
theorem slotProjection_powerVec : ∀ {σ : List (R × Option (I → ℤ))} {B xs : List Z.space}
    {σ' : List (R × (I → ℤ))}, n = B.length + xs.length → σ.length = xs.length →
      List.Forall₂ S.Fits xs σ' →
        S.slotProjection n σ (powerVec Z n (B ++ xs)) =
          if Matches 0 σ σ' then powerVec Z n (B ++ xs) else 0
  | [], B, [], [], _, _, _ => by simp [slotProjection, Matches]
  | [], B, _ :: _, _, _, hl, _ => by simp at hl
  | (r, o) :: σ, B, x :: xs, (r', ρ) :: σ', hn, hl, .cons hx h => by
    simp only [List.length_cons] at hn hl
    have hl' : xs.length = σ.length := by omega
    have ih := slotProjection_powerVec (σ := σ) (B := B ++ [x]) (xs := xs) (σ' := σ')
      (by simp; omega) (by omega) h
    simp only [List.append_assoc, List.singleton_append] at ih
    rw [slotProjection, Module.End.mul_apply, Module.End.mul_apply, dif_pos (by omega), ih]
    by_cases e : Matches 0 σ σ'
    swap
    · rw [if_neg e, map_zero, map_zero, if_neg fun e' => e e'.2.2]
    rw [if_pos e]
    have hg := powerSingle_powerVec (S.proj r ≫ S.incl r) xs x B (n := n) (by omega) (by omega)
    simp only [hl'] at hg
    rw [hg]
    obtain ⟨u, hu, rfl⟩ := hx
    have hz : powerVec Z n (B ++ (0 : Z.space) :: xs) = 0 := by
      have := powerVec_smul Z B xs 0 0
      rwa [show B.length + (xs.length + 1) = n by omega, zero_smul, zero_smul] at this
    by_cases er : r' = r
    swap
    · rw [show (S.proj r ≫ S.incl r).toLinearMap ((S.incl r').toLinearMap u) = 0 by
        simp [horth r r' (fun e => er e.symm)], hz, map_zero, if_neg fun e' => er e'.1]
    subst er
    rw [show (S.proj r' ≫ S.incl r').toLinearMap ((S.incl r').toLinearMap u) =
      (S.incl r').toLinearMap u by simp [S.proj_incl]]
    cases o with
    | none => simp [Matches, e]
    | some ν =>
      have hp := S.prefixProj_powerVec_append (List.Forall₂.cons (S.fits_incl hu) h) ν B (n := n)
        (by simp; omega)
      simp only [List.length_cons, hl', List.map_cons, List.sum_cons] at hp
      rw [Option.elim_some, hp]
      refine if_congr ⟨fun e' => ⟨rfl, fun ν' hν => ?_, e⟩, fun e' => ?_⟩ rfl rfl
      · obtain rfl : ν = ν' := Option.some.inj hν
        rw [zero_add, add_comm, e']
      · rw [add_comm, ← zero_add (σ'.map Prod.snd).sum, e'.2.1 ν rfl]

variable [Fintype R] (hD : D.IsFiniteType) (hq : ∀ j : ℕ, 0 < j → q ^ j ≠ 1)
  {L : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k}
  (h : IsHighest L l v φ) (hd : Z.IsDeep n l)
  {κ : (I → ℤ) → (I → ℤ) → kˣ} (hc : IsRMatrixBraiding κ c)
  (hJ : ∀ m < n, IsFusion L (Z.tensorPower m) Z l φ (J m))
  (htok : ∀ i, S.wt (tok i) i = 1)
  {η : List I} {V : Set R} {m : ℕ} {col : Fin m → I → ℤ} {μ : I → ℤ}
  (hη : μ + (η.map D.weightLattice.root).sum = ∑ j, col j)
  (hn : n = η.length + (m + η.length))

include hD hq h hd hc hJ htok hη hn

/-- The algebra in path coordinates restricts onto all endomorphisms of a sector. -/
theorem exists_forall_eq_on_sector (f : Module.End k (Z.tensorPower n).space)
    (hf : ∀ x ∈ S.sector tok n η V col μ, f x ∈ S.sector tok n η V col μ) :
    ∃ a ∈ pathAlgebra J c n, ∀ x ∈ S.sector tok n η V col μ, a x = f x := by
  classical
  let vec : ∀ (r : Fin m → R) (ν : Fin m → I → ℤ),
      (∀ j, (S.rep (r j)).weightSpace (ν j)) → (Z.tensorPower n).space := fun r ν u =>
    powerVec Z n (S.between tok η (List.ofFn fun j => (S.incl (r j)).toLinearMap (u j)))
  let Ok : (Fin m → R) → (Fin m → I → ℤ) → Prop := fun r ν =>
    (∀ j, r j ∈ V) ∧ ((List.ofFn r).map S.wt).Perm (List.ofFn col) ∧ ∑ j, ν j = μ
  -- the roots of the words sum to the word of the tokens
  have hcount : ∀ (r : Fin m → R) (ν : Fin m → I → ℤ) (s : Fin m → List I), Ok r ν →
      (∀ j, ν j + ((s j).map D.weightLattice.root).sum = S.wt (r j)) →
      ((List.ofFn s).flatten).Perm η := by
    rintro r ν s ⟨-, hperm, hsum⟩ hs
    refine perm_of_sum_root_eq hD (add_left_cancel (a := μ) ?_)
    rw [hη, List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    rw [← hsum, ← Finset.sum_add_distrib]
    have e := hperm.sum_eq
    rw [List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at e
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => hs j
  -- products of coefficients times products of monomials at the highest vectors
  have hgen : ∀ (r : Fin m → R) (ν : Fin m → I → ℤ), Ok r ν → ∀ y ∈ S.sector tok n η V col μ,
      ∀ s : Fin m → List I, (∀ j, ν j + ((s j).map D.weightLattice.root).sum = S.wt (r j)) →
        ∃ a ∈ pathAlgebra J c n, ∀ u, a (vec r ν u) =
          (∏ j, S.coeff (r j) ((S.rep (r j)).monomialE (s j) (u j))) • y := by
    intro r ν hr y hy s hs
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r', ν', u', hrV, hperm, hsum, rfl⟩ := hy
      let T : Submodule k (Z.tensorPower n).space :=
        { carrier := {y | ∃ a ∈ pathAlgebra J c n, ∀ u, a (vec r ν u) =
            (∏ j, S.coeff (r j) ((S.rep (r j)).monomialE (s j) (u j))) • y}
          zero_mem' := ⟨0, zero_mem _, fun u => by simp⟩
          add_mem' := fun {x y} ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ =>
            ⟨a + b, add_mem ha hb, fun u => by rw [LinearMap.add_apply, hax, hby, smul_add]⟩
          smul_mem' := fun t x ⟨a, ha, hax⟩ =>
            ⟨t • a, Subalgebra.smul_mem _ ha t,
              fun u => by rw [LinearMap.smul_apply, hax, smul_comm]⟩ }
      let G : Fin m → Set Z.space := fun j => {z | ∃ t : List I,
        ν' j + (t.map D.weightLattice.root).sum = S.wt (r' j) ∧
          z = Z.monomialF t (S.topVec (r' j))}
      have hG : ∀ j, (S.incl (r' j)).toLinearMap (u' j) ∈ Submodule.span k (G j) := fun j => by
        refine Submodule.span_mono ?_ ((Submodule.map_span (S.incl (r' j)).toLinearMap _).le
          (Submodule.mem_map_of_mem ((S.isHighest (r' j)).mem_span_monomialF (u' j).2)))
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, (map_monomial _ t _).2⟩
      have key := powerVec_mem_of_span (K := T) G (List.finRange m)
        (fun j => (S.incl (r' j)).toLinearMap (u' j)) (η.map fun i => S.topVec (tok i))
        (η.map fun i => S.topVec (tok i)) (by simp; omega) hG fun g hg => ?_
      · rw [← List.ofFn_eq_map] at key
        exact key
      obtain ⟨hlen, hg⟩ := List.forall₂_iff_get.1 hg
      have hlen' : g.length = m := by simpa using hlen
      choose t ht hgt using fun j : Fin m => hg (j : ℕ) (by omega) (by simp)
      simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at ht hgt
      have hg' : g = List.ofFn fun j => Z.monomialF (t j) (S.topVec (r' j)) :=
        List.ext_getElem (by simpa using hlen') fun j h₁ h₂ => by
          simpa using hgt ⟨j, by omega⟩
      obtain ⟨a, ha, hae⟩ := S.exists_rankOne tok hD hq h hd hc hJ htok r ν s hs r' t
        (hr.2.1.trans hperm.symm) (hcount r ν s hr hs)
        (hcount r' ν' t ⟨hrV, hperm, hsum⟩ ht) hn
      refine ⟨a, ha, fun u => ?_⟩
      rw [hg']
      exact hae u
    | zero => exact ⟨0, zero_mem _, fun u => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      exact ⟨a + b, add_mem ha hb, fun u => by rw [LinearMap.add_apply, hax, hby, smul_add]⟩
    | smul t x _ hx =>
      obtain ⟨a, ha, hax⟩ := hx
      exact ⟨t • a, Subalgebra.smul_mem _ ha t,
        fun u => by rw [LinearMap.smul_apply, hax, smul_comm]⟩
  -- any functionals on the weight spaces
  have hdual : ∀ (r : Fin m → R) (ν : Fin m → I → ℤ), Ok r ν → ∀ y ∈ S.sector tok n η V col μ,
      ∀ ψ : ∀ j, Module.Dual k ((S.rep (r j)).weightSpace (ν j)),
        ∃ a ∈ pathAlgebra J c n, ∀ u, a (vec r ν u) = (∏ j, ψ j (u j)) • y := by
    intro r ν hr y hy
    suffices H : ∀ (F : Finset (Fin m)) (ψ : ∀ j, Module.Dual k ((S.rep (r j)).weightSpace (ν j))),
        (∀ j ∉ F, ∃ s : List I, ν j + (s.map D.weightLattice.root).sum = S.wt (r j) ∧
          ψ j = S.coeff (r j) ∘ₗ (S.rep (r j)).monomialE s ∘ₗ
            ((S.rep (r j)).weightSpace (ν j)).subtype) →
        ∃ a ∈ pathAlgebra J c n, ∀ u, a (vec r ν u) = (∏ j, ψ j (u j)) • y by
      exact fun ψ => H Finset.univ ψ fun j hj => absurd (Finset.mem_univ j) hj
    intro F
    induction F using Finset.induction with
    | empty =>
      intro ψ hψ
      choose s hs hψ using fun j => hψ j (Finset.notMem_empty j)
      obtain ⟨a, ha, hae⟩ := hgen r ν hr y hy s hs
      exact ⟨a, ha, fun u => by simp only [hae, hψ]; rfl⟩
    | insert j₀ F _ ih =>
      intro ψ hψ
      have hχ : ψ j₀ ∈ (⊤ : Submodule k _) := trivial
      rw [← (S.isHighest (r j₀)).span_coeff_monomialE_eq_top (ν j₀)] at hχ
      suffices H : ∀ χ ∈ Submodule.span k {χ : Module.Dual k ((S.rep (r j₀)).weightSpace (ν j₀)) |
          ∃ s : List I, ν j₀ + (s.map D.weightLattice.root).sum = S.wt (r j₀) ∧
            χ = S.coeff (r j₀) ∘ₗ (S.rep (r j₀)).monomialE s ∘ₗ
              ((S.rep (r j₀)).weightSpace (ν j₀)).subtype}, ∃ a ∈ pathAlgebra J c n, ∀ u,
          a (vec r ν u) = (χ (u j₀) * ∏ j ∈ Finset.univ.erase j₀, ψ j (u j)) • y by
        obtain ⟨a, ha, hae⟩ := H _ hχ
        exact ⟨a, ha, fun u => by rw [hae, Finset.mul_prod_erase _ (fun j => ψ j (u j))
          (Finset.mem_univ j₀)]⟩
      intro χ hχ'
      induction hχ' using Submodule.span_induction with
      | mem χ hχm =>
        obtain ⟨a, ha, hae⟩ := ih (Function.update ψ j₀ χ) fun j hj => by
          rcases eq_or_ne j j₀ with rfl | hne
          · rw [Function.update_self]; exact hχm
          · rw [Function.update_of_ne hne]
            exact hψ j fun e => (Finset.mem_insert.1 e).elim hne hj
        refine ⟨a, ha, fun u => ?_⟩
        rw [hae, ← Finset.mul_prod_erase _ (fun j => Function.update ψ j₀ χ j (u j))
          (Finset.mem_univ j₀), Function.update_self,
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      | zero => exact ⟨0, zero_mem _, fun u => by simp⟩
      | add x z _ _ hx hz =>
        obtain ⟨a, ha, hax⟩ := hx
        obtain ⟨b, hb, hbz⟩ := hz
        exact ⟨a + b, add_mem ha hb, fun u => by
          rw [LinearMap.add_apply, hax, hbz, ← add_smul, ← add_mul, LinearMap.add_apply]⟩
      | smul t x _ hx =>
        obtain ⟨a, ha, hax⟩ := hx
        exact ⟨t • a, Subalgebra.smul_mem _ ha t, fun u => by
          rw [LinearMap.smul_apply, hax, smul_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]⟩
  -- one block at a time
  have hblock : ∀ (r : Fin m → R) (ν : Fin m → I → ℤ),
      ∃ a ∈ pathAlgebra J c n, Ok r ν → ∀ u, a (vec r ν u) = f (vec r ν u) := by
    intro r ν
    by_cases hr : Ok r ν
    swap
    · exact ⟨0, zero_mem _, fun h => absurd h hr⟩
    let b := fun j => Module.finBasis k ((S.rep (r j)).weightSpace (ν j))
    choose a ha hae using fun τ : ∀ j, Fin (Module.finrank k ((S.rep (r j)).weightSpace (ν j))) =>
      hdual r ν hr (f (vec r ν fun j => b j (τ j)))
        (hf _ (Submodule.subset_span ⟨r, ν, _, hr.1, hr.2.1, hr.2.2, rfl⟩))
        (fun j => (b j).coord (τ j))
    refine ⟨∑ τ, a τ, sum_mem fun τ _ => ha τ, fun _ u => ?_⟩
    let G : Fin m → Set Z.space := fun j =>
      Set.range fun t => (S.incl (r j)).toLinearMap (b j t)
    have hG : ∀ j, (S.incl (r j)).toLinearMap (u j) ∈ Submodule.span k (G j) := fun j => by
      conv => arg 2; rw [← (b j).sum_repr (u j)]
      simp only [Submodule.coe_sum, map_sum, Submodule.coe_smul, map_smul]
      exact sum_mem fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have key := powerVec_mem_of_span (K := LinearMap.ker ((∑ τ, a τ) - f)) G (List.finRange m)
      (fun j => (S.incl (r j)).toLinearMap (u j)) (η.map fun i => S.topVec (tok i))
      (η.map fun i => S.topVec (tok i)) (by simp; omega) hG fun g hg => ?_
    · rw [← List.ofFn_eq_map, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at key
      exact key
    obtain ⟨hlen, hg⟩ := List.forall₂_iff_get.1 hg
    have hlen' : g.length = m := by simpa using hlen
    have hg2 : ∀ j : Fin m, ∃ t, (S.incl (r j)).toLinearMap (b j t) = g[(j : ℕ)]'(by omega) :=
      fun j => by simpa [G] using hg (j : ℕ) (by omega) (by simp)
    choose τ hτ using hg2
    have hg' : g = List.ofFn fun j => (S.incl (r j)).toLinearMap (b j (τ j)) :=
      List.ext_getElem (by simpa using hlen') fun j h₁ h₂ => by
        simpa using (hτ ⟨j, by omega⟩).symm
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, hg']
    change (∑ τ, a τ) (vec r ν fun j => b j (τ j)) = f (vec r ν fun j => b j (τ j))
    simp only [LinearMap.sum_apply, hae]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro τ' _ hne
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_smul]
      simp [hj.symm]
    · simp
  let p := fun (r : Fin m → R) (ν : Fin m → I → ℤ) =>
    S.slotProjection n (cumulate 0 (S.slots tok η r ν))
  have hp : ∀ r ν, p r ν ∈ pathAlgebra J c n := fun r ν =>
    S.slotProjection_mem (by simp [length_cumulate, slots]; omega)
  choose A hA hAe using hblock
  obtain ⟨wts, hwts⟩ := Z.exists_weights
  let blocks : Finset ((Fin m → R) × (Fin m → I → ℤ)) :=
    Finset.univ ×ˢ Fintype.piFinset fun _ => wts
  refine ⟨∑ x ∈ blocks, A x.1 x.2 * p x.1 x.2,
    sum_mem fun x _ => mul_mem (hA _ _) (hp _ _), fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, ν, u, hrV, hperm, hsum, rfl⟩ := hx
    have hproj : ∀ r' ν', p r' ν' (vec r ν u) =
        if S.slots tok η r ν = S.slots tok η r' ν' then vec r ν u else 0 := fun r' ν' => by
      have := S.slotProjection_powerVec horth (σ := cumulate 0 (S.slots tok η r' ν')) (B := [])
        (n := n) (by simp [between]; omega) (by simp [length_cumulate, slots, between])
        (S.forall₂_between tok η r ν u)
      simp only [List.nil_append, matches_cumulate_iff] at this
      exact this
    simp only [LinearMap.sum_apply, Module.End.mul_apply]
    change ∑ x ∈ blocks, A x.1 x.2 (p x.1 x.2 (vec r ν u)) = f (vec r ν u)
    by_cases hb : (r, ν) ∈ blocks
    · rw [Finset.sum_eq_single (r, ν)]
      · rw [hproj, if_pos rfl, hAe r ν ⟨hrV, hperm, hsum⟩]
      · rintro ⟨r', ν'⟩ _ hne
        rw [hproj, if_neg fun e => hne ?_, map_zero]
        have := List.ofFn_inj.1 (List.append_cancel_right (List.append_cancel_left e))
        exact Prod.ext (funext fun j => (congrArg Prod.fst (congrFun this j)).symm)
          (funext fun j => (congrArg Prod.snd (congrFun this j)).symm)
      · exact fun h => absurd hb h
    · obtain ⟨j, hj⟩ : ∃ j, ν j ∉ wts := by
        simpa [blocks, Fintype.mem_piFinset] using hb
      have h0 : vec r ν u = 0 := by
        have huj : (S.incl (r j)).toLinearMap (u j) = 0 := by
          have := (S.incl (r j)).map_mem _ _ (u j).2
          rwa [hwts _ hj, Submodule.mem_bot] at this
        have key := powerVec_mem_of_span (K := (⊥ : Submodule k (Z.tensorPower n).space))
          (fun i => if i = j then ∅ else {(S.incl (r i)).toLinearMap (u i)}) (List.finRange m)
          (fun i => (S.incl (r i)).toLinearMap (u i)) (η.map fun i => S.topVec (tok i))
          (η.map fun i => S.topVec (tok i)) (by simp; omega) (fun i => by
            split_ifs with e
            · subst e; rw [huj]; exact zero_mem _
            · exact Submodule.mem_span_singleton_self _) fun g hg => ?_
        · rw [← List.ofFn_eq_map, Submodule.mem_bot] at key
          exact key
        obtain ⟨hlen, hg⟩ := List.forall₂_iff_get.1 hg
        have := hg (j : ℕ) (by simp at hlen; omega) (by simp)
        simp at this
      simp [h0]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul t x _ hx => rw [map_smul, map_smul, hx]

end Summands

end WeightRepresentation

end Canon
