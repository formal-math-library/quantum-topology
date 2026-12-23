import Canon.Lemmas.Checks.KirbyColours.LevelOneColours
import Canon.Lemmas.Links3.WRT.KirbyColourValue
import Canon.Lemmas.QuantumInvariant.ColourLinear

/-!
# Strong Kirby colours and the values of framed links

The value of a framed link is linear in the colour of each component.  So the conditions on closed
braids that define the strong Kirby colours are conditions on the values of all framed links, with
arbitrary root colours on the components other than the one over which a handle slides.

## Main results

* `WRT.Lie.isColouredValue_colouredValue`: the value of a coloured link is a state sum on a braid
  word whose closure is the link.
* `WRT.Lie.isStrongKirbyColor_iff_isKirbyColour`: the strong Kirby colours are the Kirby colours
  that are strong handle-slide colours.
-/

open scoped Manifold
open Metric QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue
open Published3.WRT.Lie (IsColour IsColouredValue IsKirbyColour IsStrongHandleSlideColour)

noncomputable section

namespace WRT.Lie

/-- A multilinear function of functions with finite supports is a sum over their terms; the
arguments outside `s` are kept. -/
private theorem map_eq_sum_single {α X K : Type*} [Fintype α] [DecidableEq α] [DecidableEq X]
    [CommRing K] (M : MultilinearMap K (fun _ : α => X → K) K) (s : Finset α) {κ : α → X → K}
    (hκ : ∀ a, (Function.support (κ a)).Finite) (x₀ : X) :
    M κ = ∑ μ ∈ Fintype.piFinset fun a => if a ∈ s then (hκ a).toFinset else {x₀},
      (∏ a, if a ∈ s then κ a (μ a) else 1) *
        M fun a => if a ∈ s then Pi.single (μ a) 1 else κ a := by
  have h : κ = fun a => ∑ x ∈ if a ∈ s then (hκ a).toFinset else {x₀},
      (if a ∈ s then κ a x else 1) • if a ∈ s then Pi.single x 1 else κ a := by
    funext a x
    by_cases ha : a ∈ s
    · simp only [ha, if_true, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      by_cases hx : κ a x = 0 <;> simp [hx]
    · simp [ha]
  conv_lhs => rw [h, MultilinearMap.map_sum_finset]
  exact Finset.sum_congr rfl fun μ _ => M.map_smul_univ _ _

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}
  {Ω : (I → ℤ) → RatFunc ℂ} {m n N : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I} {w : List (Fin (n - 1) × Bool)}
  {e : Fin m → ReshetikhinTuraev.Component w} {κ : Fin m → (I → ℤ) → RatFunc ℂ}

variable (ρ col w₀) in
/-- The state sum of a braid word, a multilinear function of the colours of the components. -/
private def stateSum (q : Fin m ≃ ReshetikhinTuraev.Component w) :
    MultilinearMap (RatFunc ℂ) (fun _ : Fin m => (I → ℤ) → RatFunc ℂ) (RatFunc ℂ) :=
  (MultilinearMap.mk' (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w)
    (braidValue_update_add C ratParam ρ col _ w)
    (braidValue_update_smul C ratParam ρ col _ w)).domDomCongr q.symm

private theorem stateSum_apply (q : Fin m ≃ ReshetikhinTuraev.Component w) :
    stateSum ρ col w₀ q κ =
      braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w fun k => κ (q.symm k) :=
  rfl

private theorem colouredValue_eq (q : Fin m ≃ ReshetikhinTuraev.Component w) :
    colouredValue C ζ ρ col w₀ w q κ = RatFunc.eval (RingHom.id ℂ) ζ (stateSum ρ col w₀ q κ) := by
  have h : (fun k μ => ∑ a, if q a = k then κ a μ else 0) = fun k => κ (q.symm k) := by
    funext k μ
    obtain ⟨a, rfl⟩ := q.surjective k
    simp
  rw [colouredValue, h, stateSum_apply]

/-- The state sum with single modules on the components. -/
private theorem stateSum_single (q : Fin m ≃ ReshetikhinTuraev.Component w) (μ : Fin m → I → ℤ) :
    stateSum ρ col w₀ q (fun a => Pi.single (μ a) 1) =
      braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w fun k ν =>
        if ∃ a, q a = k ∧ μ a = ν then 1 else 0 := by
  rw [stateSum_apply]
  congr 1
  funext k ν
  obtain ⟨a, rfl⟩ := q.surjective k
  simp [Pi.single_apply, eq_comm]

/-- **The value on a closed braid.**  The value of the closure of a braid word with the colours `κ`
on its components is the state sum of the word. -/
theorem isColouredValue_colouredValue (hρ : IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hw : Braid.IsFramedClosure w L e) (hζ : ζ ≠ 0)
    (hκ : ∀ a, IsColour C (κ a)) (hcol : ∀ a, Function.support (κ a) ⊆ Set.range col) :
    IsColouredValue C ζ L κ (colouredValue C ζ ρ col w₀ w e κ) := by
  obtain ⟨q, rfl⟩ : ∃ q : Fin m ≃ ReshetikhinTuraev.Component w, e = q :=
    ⟨Equiv.ofBijective e hw.bijective, rfl⟩
  refine ⟨hζ, hκ, fun μ => stateSum ρ col w₀ q fun a => Pi.single (μ a) 1, fun μ hμ =>
    ⟨not_isOfFinOrder_ratFuncX, n, w, q, hw, N, ρ, col, hρ, fun a => hcol a (hμ a), w₀, hw₀,
      stateSum_single q μ⟩, ?_⟩
  rw [colouredValue_eq, map_eq_sum_single _ Finset.univ (fun a => (hκ a).1) 0]
  simp only [Finset.mem_univ, if_true]
  refine congrArg _ (finsum_eq_sum_of_support_subset _ fun μ hμ => ?_).symm
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun a => (hκ a).1.mem_toFinset.2 fun h =>
    hμ (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a) h) _)

/-- A single module of dominant highest weight is a colour. -/
private theorem isColour_single {μ : I → ℤ} (hμ : C.IsDominant μ) : IsColour C (Pi.single μ 1) := by
  refine ⟨(Set.finite_singleton μ).subset Pi.support_single_subset,
    fun ν hν => Pi.support_single_subset hν ▸ hμ, fun ν => ?_⟩
  rw [Pi.single_apply]
  split_ifs
  exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]

/-- Two closed braids have equal values at `ζ` when they have equal values whenever the components
other than `j` carry single modules that occur in their colours. -/
private theorem colouredValue_eq_of_forall {n' m' : ℕ} {w' : List (Fin (n' - 1) × Bool)}
    {q : Fin m ≃ ReshetikhinTuraev.Component w} {q' : Fin m' ≃ ReshetikhinTuraev.Component w'}
    (hρ : IsHighestWeightSum C ratParam ρ col) (hw₀ : C.IsLongestWord w₀) (hζ : ζ ≠ 0)
    (hκ : ∀ a, IsColour C (κ a)) (f : Fin m ≃ Fin m') (j : Fin m)
    (h : ∀ μ : Fin m → I → ℤ, (∀ a, a ≠ j → κ a (μ a) ≠ 0) →
      colouredValue C ζ ρ col w₀ w q (fun a => if a = j then κ j else Pi.single (μ a) 1) =
        colouredValue C ζ ρ col w₀ w' q'
          (fun b => if f.symm b = j then κ j else Pi.single (μ (f.symm b)) 1)) :
    colouredValue C ζ ρ col w₀ w q κ = colouredValue C ζ ρ col w₀ w' q' (κ ∘ f.symm) := by
  obtain ⟨R, ev, hR, hev⟩ := Checks.KirbyColours.exists_evalHom ζ
  have hcoeff : ∀ {ψ : (I → ℤ) → RatFunc ℂ}, IsColour C ψ → ∀ μ, ψ μ ∈ R := fun hψ μ =>
    (hR _).2 (Checks.KirbyColours.regular_of_mem_coeffRing hζ (hψ.2.2 μ))
  have hreg : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} (q : Fin m ≃ ReshetikhinTuraev.Component w)
      {ψ : Fin m → (I → ℤ) → RatFunc ℂ}, (∀ a, IsColour C (ψ a)) → stateSum ρ col w₀ q ψ ∈ R :=
    fun q ψ hψ => by
      rw [map_eq_sum_single _ Finset.univ (fun a => (hψ a).1) 0]
      simp only [Finset.mem_univ, if_true, stateSum_single]
      refine R.sum_mem fun μ _ => R.mul_mem (R.prod_mem fun a _ => hcoeff (hψ a) _) ((hR _).2
        (eval₂_denom_ne_zero_of_mem_laurentRing (braidValue_mem_laurentRing hρ hw₀ _ _
          fun k ν => ?_) hζ))
      split_ifs
      exacts [Subring.one_mem _, Subring.zero_mem _]
  let J : Submodule R (RatFunc ℂ) :=
    Submodule.map (Algebra.linearMap R (RatFunc ℂ)) (RingHom.ker ev)
  have hJ : ∀ {ψ : Fin m → (I → ℤ) → RatFunc ℂ}, (∀ a, IsColour C (ψ a)) →
      (colouredValue C ζ ρ col w₀ w q ψ = colouredValue C ζ ρ col w₀ w' q' (ψ ∘ f.symm) ↔
        (stateSum ρ col w₀ q - stateSum ρ col w₀ (f.trans q')) ψ ∈ J) := fun {ψ} hψ => by
    rw [colouredValue_eq, colouredValue_eq, show stateSum ρ col w₀ q' (ψ ∘ f.symm) =
      stateSum ρ col w₀ (f.trans q') ψ from rfl, ← hev ⟨_, hreg q hψ⟩, ← hev ⟨_, hreg _ hψ⟩,
      ← sub_eq_zero, ← map_sub]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, h⟩ => (congrArg ev (Subtype.ext h)).symm.trans hy⟩
  rw [hJ hκ, map_eq_sum_single _ (Finset.univ.erase j) (fun a => (hκ a).1) 0]
  refine J.sum_mem fun μ hμ => ?_
  have hc : (∏ a, if a ∈ Finset.univ.erase j then κ a (μ a) else 1) ∈ R := R.prod_mem fun a _ => by
    split_ifs
    exacts [hcoeff (hκ a) _, R.one_mem]
  have hμ' : ∀ a, a ≠ j → κ a (μ a) ≠ 0 := fun a ha => by
    simpa [ha] using Fintype.mem_piFinset.1 hμ a
  have hψ : (fun a => if a ∈ Finset.univ.erase j then Pi.single (μ a) 1 else κ a) =
      fun a => if a = j then κ j else Pi.single (μ a) 1 :=
    funext fun a => by by_cases ha : a = j <;> simp [ha]
  rw [hψ]
  refine J.smul_mem ⟨_, hc⟩ ((hJ fun a => ?_).1 (h μ hμ'))
  split_ifs with ha
  exacts [hκ j, isColour_single ((hκ a).2.1 _ (hμ' a ha))]

/-- **The strong Kirby colours** are the Kirby colours that are strong handle-slide colours. -/
theorem isStrongKirbyColor_iff_isKirbyColour :
    IsStrongKirbyColor C ζ Ω ↔ IsKirbyColour C ζ Ω ∧ IsStrongHandleSlideColour C ζ Ω := by
  classical
  refine ⟨fun h => ?_, fun ⟨⟨⟨hC, hζ, hΩ, h⟩, hU⟩, _, hs⟩ => ⟨hC, hζ, hΩ,
    fun N ρ col w₀ hρ hw₀ hcol => ?_⟩⟩
  · have hK := Published3.WRT.Lie.isKirbyColour_of_isStrongKirbyColor h
    refine ⟨hK, hK.1, fun m n L L' f i j κ z z' hL hd hj hroot hz hz' => ?_⟩
    obtain ⟨hC, hζ, -, h⟩ := h
    subst hj
    have hκ := hz.2.1
    have hall : IsColour C fun μ => if ∃ a, κ a μ ≠ 0 then 1 else 0 := by
      refine ⟨(Set.finite_iUnion fun a => (hκ a).1).subset fun μ hμ => ?_, fun μ hμ => ?_,
        fun μ => ?_⟩
      · exact Set.mem_iUnion.2 (ite_ne_right_iff.1 hμ).1
      · obtain ⟨a, ha⟩ := (ite_ne_right_iff.1 hμ).1
        exact (hκ a).2.1 μ ha
      · beta_reduce
        split_ifs
        exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
    obtain ⟨N, ρ, col, w₀, hρ, hw₀, hcol⟩ := hall.exists_isHighestWeightSum hC.1
    have hcol' : ∀ a, Function.support (κ a) ⊆ Set.range col := fun a μ hμ =>
      hcol (ite_ne_right_iff.2 ⟨⟨a, hμ⟩, one_ne_zero⟩)
    obtain ⟨k, w, e, hw⟩ := L.exists_isFramedClosure
    obtain ⟨k', w', e', hw'⟩ := L'.exists_isFramedClosure
    obtain ⟨q, rfl⟩ : ∃ q : Fin m ≃ ReshetikhinTuraev.Component w, e = q :=
      ⟨Equiv.ofBijective e hw.bijective, rfl⟩
    obtain ⟨q', rfl⟩ : ∃ q' : Fin n ≃ ReshetikhinTuraev.Component w', e' = q' :=
      ⟨Equiv.ofBijective e' hw'.bijective, rfl⟩
    have hζ0 : ζ ≠ 0 := hζ.isUnit.ne_zero
    rw [hz.unique (isColouredValue_colouredValue hρ hw₀ hw hζ0 hκ hcol'),
      hz'.unique (isColouredValue_colouredValue hρ hw₀ hw' hζ0 (fun b => hκ _) fun b => hcol' _)]
    refine colouredValue_eq_of_forall hρ hw₀ hζ0 hκ f j fun μ hμ => ?_
    choose β hβ using fun a => show ∃ β, a ≠ j → C.toWeight β = μ a from
      if ha : a = j then ⟨0, fun h => absurd ha h⟩ else (hroot a ha (hμ a ha)).imp fun _ h _ => h
    have hψ : ∀ a, (if a = j then κ j else Pi.single (μ a) 1 : (I → ℤ) → RatFunc ℂ) =
        if a = j then κ j else Pi.single (C.toWeight (β a)) 1 := fun a => by
      split_ifs with ha
      exacts [rfl, by rw [hβ a ha]]
    simp only [hψ]
    exact ((h N ρ col w₀ hρ hw₀ (hcol' j)).2.2 k k' m n w w' L L' q q' hw hw').2.2 f i j β hL hd
      fun a ha => hβ a ha ▸ hcol' a (hμ a ha)
  · have hζ0 : ζ ≠ 0 := hζ.isUnit.ne_zero
    have hval : ∀ {k m : ℕ} {w : List (Fin (k - 1) × Bool)}
        {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
        {e : Fin m → ReshetikhinTuraev.Component w}, Braid.IsFramedClosure w L e → _ :=
      fun hw => Published3.WRT.Lie.isColouredValue_of_isFramedClosure hρ hw₀ hcol hζ0 hΩ hw
    refine ⟨fun h0 => hU 1 (h0 ▸ hval (Braid.isFramedClosure_singleton_unknot true)),
      fun h0 => hU (-1) (h0 ▸ hval (Braid.isFramedClosure_singleton_unknot false)),
      fun k k' m n w w' L L' e e' hw hw' =>
        ⟨fun hL => h m n L L' _ _ (Or.inl hL) (hval hw) (hval hw'),
          fun hL => h m n L L' _ _ (Or.inr hL) (hval hw) (hval hw'), fun f i j β hL hd hβ => ?_⟩⟩
    have hψ : ∀ a, IsColour C (if a = j then Ω else Pi.single (C.toWeight (β a)) 1) ∧
        Function.support (if a = j then Ω else Pi.single (C.toWeight (β a)) 1) ⊆ Set.range col :=
      fun a => by
        split_ifs with ha
        · exact ⟨hΩ, hcol⟩
        · obtain ⟨b, hb⟩ := hβ a ha
          rw [← hb]
          exact ⟨isColour_single fun i =>
            hρ.nonneg (pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX) b i,
            Pi.support_single_subset.trans (Set.singleton_subset_iff.2 ⟨b, rfl⟩)⟩
    refine hs m n L L' f i j (fun a => if a = j then Ω else Pi.single (C.toWeight (β a)) 1) _ _ hL
      hd (if_pos rfl) (fun a ha => ?_)
      (isColouredValue_colouredValue hρ hw₀ hw hζ0 (fun a => (hψ a).1) fun a => (hψ a).2)
      (isColouredValue_colouredValue hρ hw₀ hw' hζ0 (fun b => (hψ _).1) fun b => (hψ _).2)
    rw [if_neg ha]
    exact Pi.support_single_subset.trans (Set.singleton_subset_iff.2 ⟨β a, rfl⟩)

end WRT.Lie

end
