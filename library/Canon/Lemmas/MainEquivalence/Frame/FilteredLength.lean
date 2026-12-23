import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Length

/-!
# Lengths of filtered modules

The homology of a filtered complex is at most as long as that of the graded complex. In the top
degree the difference is bounded by the homology of the graded complex one degree below.

## Main results

* `Module.length_le_of_filtration`
* `Module.sum_length_le_of_filtration`
-/

noncomputable section

open Function

namespace Module

variable {k H H' : Type*} [Ring k] [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']

/-- The length of a directed union of submodules is bounded by that of the submodules. -/
theorem length_le_of_exists_mem {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    {W : ι → Submodule k H} (hW : Monotone W) (h : ∀ x, ∃ m, x ∈ W m) {N : ℕ∞}
    (hN : ∀ m, length k (W m) ≤ N) : length k H ≤ N := by
  rw [length_eq_height]
  refine Order.height_le fun p hp => ?_
  have h1 (i : Fin p.length) : ∃ x ∈ p i.succ, x ∉ p i.castSucc :=
    SetLike.exists_of_lt (p.step i)
  choose x hx hx' using h1
  choose m hm using fun i => h (x i)
  obtain ⟨M, hM⟩ := Finite.exists_le m
  refine le_trans ?_ (hN M)
  let q : LTSeries (Submodule k (W M)) :=
    { length := p.length
      toFun := fun i => (p i).submoduleOf (W M)
      step := fun i => SetLike.lt_iff_le_and_exists.2
        ⟨Submodule.comap_mono (p.step i).le, ⟨x i, hW (hM i) (hm i)⟩, hx i, hx' i⟩ }
  have h2 := Order.LTSeries.length_le_krullDim q
  rw [← coe_length] at h2
  exact_mod_cast h2

/-- The length of a module is the sum of those of a submodule and of the quotient. -/
theorem length_eq_add (U : Submodule k H) : length k H = length k U + length k (H ⧸ U) :=
  length_eq_add_of_exact U.subtype U.mkQ U.injective_subtype U.mkQ_surjective
    (LinearMap.exact_iff.2 (by rw [Submodule.range_subtype, Submodule.ker_mkQ]))

/-- The length of a module is the sum of those of the kernel and of the range of a map. -/
theorem length_eq_ker_add_range (f : H →ₗ[k] H') :
    length k H = length k (LinearMap.ker f) + length k (LinearMap.range f) := by
  rw [length_eq_add (LinearMap.ker f), f.quotKerEquivRange.length_eq]

/-- A quotient is at most as long as a module that determines its elements. -/
theorem length_le_of_ker_le {X : Type*} [AddCommGroup X] [Module k X] (f : X →ₗ[k] H)
    (hf : Surjective f) (g : X →ₗ[k] H') (h : LinearMap.ker g ≤ LinearMap.ker f) :
    length k H ≤ length k H' := by
  refine (length_le_of_surjective ((LinearMap.ker g).liftQ f h) fun y => ?_).trans
    (length_le_of_injective ((LinearMap.ker g).liftQ g le_rfl)
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)))
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨Submodule.mkQ _ x, rfl⟩

/-- Independent submodules are together at most as long as the module. -/
theorem sum_length_le {ι : Type*} {V : ι → Submodule k H} (hV : iSupIndep V) (s : Finset ι) :
    ∑ j ∈ s, length k (V j) ≤ length k H := by
  classical
  rw [← Finset.sum_coe_sort s fun j => length k (V j), ← length_pi_of_fintype]
  let e := (DFinsupp.linearEquivFunOnFintype (R := k) (M := fun j : s => V j)).symm
  refine length_le_of_injective (DFinsupp.lsum ℕ (fun j : s => (V j).subtype) ∘ₗ e.toLinearMap) ?_
  rw [LinearMap.coe_comp]
  exact Injective.comp (g := DFinsupp.lsum ℕ fun j : s => (V j).subtype)
    (hV.comp Subtype.val_injective).dfinsupp_lsum_injective e.injective

/-- **Lengths of filtered modules**: a quotient of a filtered module is bounded by a module with
independent submodules whose pieces determine the elements of each level up to lower ones. -/
theorem length_le_of_filtration {Z : Type*} [AddCommGroup Z] [Module k Z] (π : Z →ₗ[k] H)
    (hπ : Surjective π) {W : ℤ → Submodule k Z} (hW : Monotone W) (h : ∀ x, ∃ m, x ∈ W m) {q : ℤ}
    (hq : W q ≤ LinearMap.ker π) {V : ℤ → Submodule k H'} (hV : iSupIndep V)
    (φ : ∀ m, W m →ₗ[k] V m) (hφ : ∀ m x, φ m x = 0 → π x ∈ (W (m - 1)).map π) :
    length k H ≤ length k H' := by
  classical
  have h1 (m : ℤ) (hm : q ≤ m) : ∃ s : Finset ℤ, (∀ j ∈ s, j ≤ m) ∧
      length k ((W m).map π) ≤ ∑ j ∈ s, length k (V j) := by
    induction m, hm using Int.leInduction with
    | base => exact ⟨∅, by simp, by
        rw [LinearMap.le_ker_iff_map.1 hq, length_bot]
        exact bot_le⟩
    | succ m hm ih =>
      obtain ⟨s, hs, hsW⟩ := ih
      refine ⟨insert (m + 1) s, fun j hj => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · exact (hs j hj).trans (by omega)
      rw [Finset.sum_insert fun hj => absurd (hs _ hj) (by omega), add_comm (length k (V (m + 1))),
        length_eq_add (((W m).map π).submoduleOf ((W (m + 1)).map π))]
      refine add_le_add (le_trans ?_ hsW) ?_
      · exact (LinearEquiv.length_eq (Submodule.submoduleOfEquivOfLe
          (Submodule.map_mono (hW (by omega))))).le
      · refine length_le_of_ker_le (Submodule.mkQ _ ∘ₗ π.submoduleMap (W (m + 1)))
          ((Submodule.mkQ_surjective _).comp (LinearMap.submoduleMap_surjective π _)) (φ (m + 1))
          fun x hx => (Submodule.Quotient.mk_eq_zero _).2 ?_
        have h2 := hφ (m + 1) x hx
        rwa [add_sub_cancel_right] at h2
  have : Nonempty ℤ := ⟨0⟩
  refine length_le_of_exists_mem (W := fun m => (W m).map π)
    (fun _ _ hm => Submodule.map_mono (hW hm)) (fun y => ?_) fun m => ?_
  · obtain ⟨x, rfl⟩ := hπ y
    exact (h x).imp fun m hm => ⟨x, hm, rfl⟩
  obtain ⟨s, -, hs⟩ := h1 (max q m) (le_max_left _ _)
  exact (length_le_of_injective (Submodule.inclusion (Submodule.map_mono (hW (le_max_right q m))))
    (Submodule.inclusion_injective _)).trans (hs.trans (sum_length_le hV s))

section Cokernel

variable {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (f : A →ₗ[k] B)
  {F : ℤ → Submodule k A} {G : ℤ → Submodule k B} {V' : ℤ → Submodule k H'}
  (φ : ∀ m, ↥(F m ⊓ (G (m - 1)).comap f) →ₗ[k] V' m)

/-- The cokernel of a filtered map in one level. -/
abbrev LevelCoker (f : A →ₗ[k] B) (F : ℤ → Submodule k A) (G : ℤ → Submodule k B) (m : ℤ) :
    Type _ := G m ⧸ ((F m).map f).submoduleOf (G m)

theorem length_levelCoker_add_le (hF : Monotone F) (hG : Monotone G)
    (hφ : ∀ m a, φ m a = 0 → f a ∈ (F (m - 1)).map f)
    {V : Type*} [AddCommGroup V] [Module k V] {m : ℤ} (ψ : G m →ₗ[k] V) (hψ : Surjective ψ)
    (hψ0 : ∀ x : G m, (x : B) ∈ G (m - 1) ⊔ (F m).map f → ψ x = 0) :
    length k (LevelCoker f F G (m - 1)) + length k V ≤
      length k (LevelCoker f F G m) + length k (V' m) := by
  let ι : LevelCoker f F G (m - 1) →ₗ[k] LevelCoker f F G m :=
    Submodule.mapQ _ _ (Submodule.inclusion (hG (by omega))) fun x hx =>
      Submodule.map_mono (hF (by omega)) hx
  have h1 : length k (LinearMap.ker ι) ≤ length k (V' m) := by
    let θ : ↥(F m ⊓ (G (m - 1)).comap f) →ₗ[k] G (m - 1) :=
      LinearMap.codRestrict (G (m - 1)) (f ∘ₗ Submodule.subtype _) fun a => a.2.2
    refine length_le_of_ker_le (LinearMap.codRestrict (LinearMap.ker ι) (Submodule.mkQ _ ∘ₗ θ)
      fun a => (Submodule.Quotient.mk_eq_zero _).2 ⟨a, a.2.1, rfl⟩) ?_ (φ m) fun a ha =>
        Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (hφ m a ha))
    rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨a, ha, hay⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
    have hay' : f a = y := hay
    exact ⟨⟨a, ha, show f a ∈ G (m - 1) from hay' ▸ y.2⟩,
      Subtype.ext (congrArg (Submodule.mkQ _) (Subtype.ext hay))⟩
  have h2 : length k V ≤ length k (LevelCoker f F G m ⧸ LinearMap.range ι) := by
    refine length_le_of_ker_le ψ hψ (Submodule.mkQ _ ∘ₗ Submodule.mkQ _) fun x hx => hψ0 x ?_
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    have h3 := (Submodule.Quotient.eq _).1 hy.symm
    have h4 : (x : B) - y ∈ (F m).map f := h3
    rw [← add_sub_cancel (y : B) x]
    exact add_mem (Submodule.mem_sup_left y.2) (Submodule.mem_sup_right h4)
  calc
    _ = length k (LinearMap.range ι) + length k V + length k (LinearMap.ker ι) := by
      rw [length_eq_ker_add_range ι]
      ring
    _ ≤ length k (LinearMap.range ι) + length k (LevelCoker f F G m ⧸ LinearMap.range ι) +
        length k (V' m) := add_le_add (add_le_add le_rfl h2) h1
    _ = _ := by rw [← length_eq_add]

/-- **The cokernel of a filtered map** is at least as long as that of the symbols, up to the
homology of the symbols one degree below. -/
theorem sum_length_le_of_filtration (hF : Monotone F) (hG : Monotone G) (hA : ∀ a, ∃ m, a ∈ F m)
    (hV' : iSupIndep V') (hφ : ∀ m a, φ m a = 0 → f a ∈ (F (m - 1)).map f)
    {V : ℤ → Type*} [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)] (ψ : ∀ m, G m →ₗ[k] V m)
    (hψ : ∀ m, Surjective (ψ m))
    (hψ0 : ∀ m (x : G m), (x : B) ∈ G (m - 1) ⊔ (F m).map f → ψ m x = 0) (s : Finset ℤ) :
    ∑ j ∈ s, length k (V j) ≤ length k (B ⧸ LinearMap.range f) + length k H' := by
  classical
  by_cases htop : length k H' = ⊤
  · rw [htop, add_top]
    exact le_top
  have h1 := isFiniteLength_iff_isNoetherian_isArtinian.1 (length_ne_top_iff.1 htop)
  have := h1.1
  have h2 := WellFoundedGT.finite_ne_bot_of_iSupIndep hV'
  obtain ⟨M, hM⟩ := (h2.union s.finite_toSet).bddAbove
  obtain ⟨q, hq⟩ := s.finite_toSet.bddBelow
  have h3 (n : ℕ) : ∑ i ∈ Finset.range n, length k (V (q + i)) ≤
      length k (LevelCoker f F G (q - 1 + n)) + ∑ i ∈ Finset.range n, length k (V' (q + i)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h4 := length_levelCoker_add_le f φ hF hG hφ (ψ (q + n)) (hψ _) (hψ0 _)
      rw [show q + (n : ℤ) - 1 = q - 1 + n by ring] at h4
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        show q - 1 + ((n + 1 : ℕ) : ℤ) = q + n by push_cast; ring]
      calc
        _ ≤ length k (LevelCoker f F G (q - 1 + n)) + length k (V (q + n)) +
            ∑ i ∈ Finset.range n, length k (V' (q + i)) := by
          rw [add_right_comm]
          exact add_le_add ih le_rfl
        _ ≤ _ := by
          refine (add_le_add h4 le_rfl).trans_eq ?_
          ring
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M ≤ q - 1 + n := ⟨(M - (q - 1)).toNat, by omega⟩
  have h5 : length k (LevelCoker f F G (q - 1 + n)) ≤ length k (B ⧸ LinearMap.range f) := by
    have h6 (i : ℕ) : ∀ a ∈ F (q - 1 + n + i), f a ∈ G (q - 1 + n) →
        f a ∈ (F (q - 1 + n)).map f := by
      induction i with
      | zero => exact fun a ha _ => ⟨a, by simpa using ha, rfl⟩
      | succ i ih =>
        intro a ha hfa
        have h7 : V' (q - 1 + n + (i + 1 : ℕ)) = ⊥ := by
          by_contra h7
          have h8 := hM (Or.inl h7)
          push_cast at h8
          omega
        obtain ⟨a', ha', haa'⟩ := hφ _ ⟨a, ha, hG (by push_cast; omega) hfa⟩
          (Subtype.ext ((Submodule.mem_bot k).1 (h7.le (φ _ _).2)))
        rw [← haa'] at hfa ⊢
        exact ih a' (hF (by push_cast; omega) ha') hfa
    refine length_le_of_injective (Submodule.mapQ _ _ (Submodule.subtype _) fun x hx => ?_)
      (LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun y hy => ?_))
    · obtain ⟨a, -, ha⟩ := hx
      exact ⟨a, ha⟩
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
      have ha' : f a = y := ha
      obtain ⟨m, hm⟩ := hA a
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      show (y : B) ∈ (F (q - 1 + n)).map f
      rw [← ha']
      exact h6 (m - (q - 1 + n)).toNat a (hF (by omega) hm) (ha' ▸ y.2)
  have h11 : ∑ j ∈ s, length k (V j) ≤ ∑ i ∈ Finset.range n, length k (V (q + i)) := by
    rw [← Finset.sum_image (s := Finset.range n) (g := fun i : ℕ => q + (i : ℤ))
      (f := fun j => length k (V j)) fun i _ j _ h => by simpa using h]
    refine Finset.sum_le_sum_of_subset fun j hj => Finset.mem_image.2 ⟨(j - q).toNat, ?_, ?_⟩
    · have h12 := hM (Or.inr hj)
      have h13 := hq hj
      rw [Finset.mem_range]
      omega
    · have h13 := hq hj
      omega
  refine h11.trans ((h3 n).trans (add_le_add h5 ?_))
  exact sum_length_le (hV'.comp (f := fun i : ℕ => q + (i : ℤ)) fun i j h => by simpa using h) _

end Cokernel

end Module
