import Canon.Lemmas.LinearAlgebra.LeibnizMonomials
import Canon.Lemmas.RootDatum.HighestWeight.RootVectors
import Canon.Lemmas.RootDatum.HighestWeight.TensorProduct
import Mathlib.Data.Multiset.Sort

/-!
# A lower bound for the weight spaces of irreducible representations

For `l` with all values at the simple coroots large compared with `β`, the weight `l - β` of the
irreducible representation of highest weight `l` has multiplicity at least the number of ways of
writing `β` as a sum of positive roots. A representation with regular singular vector has a root
vector for each positive root; in the iterated tensor products the ordered monomials in these
applied to the singular vector are independent up to the number of factors; and the multiplicity
does not drop when a dominant weight is added to `l`.

## Main results

* `RootPairing.Base.WeightRep.finrank_wt_le`: the monotonicity.
* `RootPairing.Base.WeightRep.card_le_finrank_wt`: the lower bound.
-/

noncomputable section

open Function

open scoped TensorProduct

universe w

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] {b : P.Base} {V : Type w} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {W : Type*} [AddCommGroup W] [Module k W] (ρ : WeightRep k b V)
  (σ : WeightRep k b W)

/-- The brackets of lowering operators act on a tensor by the Leibniz rule. -/
theorem tensor_raiseBracket_tmul : ∀ (i : b.support) (u : List b.support) (x : V) (y : W),
    (tensor ρ σ).opposite.raiseBracket i u (x ⊗ₜ[k] y) =
      ρ.opposite.raiseBracket i u x ⊗ₜ y + x ⊗ₜ σ.opposite.raiseBracket i u y
  | _, [], _, _ => rfl
  | i, j :: u, x, y => by
    simp only [raiseBracket, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply]
    show (tensor ρ σ).f i ((tensor ρ σ).opposite.raiseBracket j u (x ⊗ₜ[k] y)) -
        (tensor ρ σ).opposite.raiseBracket j u ((tensor ρ σ).f i (x ⊗ₜ[k] y)) =
      (ρ.f i (ρ.opposite.raiseBracket j u x) - ρ.opposite.raiseBracket j u (ρ.f i x)) ⊗ₜ[k] y +
        x ⊗ₜ[k] (σ.f i (σ.opposite.raiseBracket j u y) - σ.opposite.raiseBracket j u (σ.f i y))
    rw [tensor_f_tmul, map_add, tensor_raiseBracket_tmul j u, tensor_raiseBracket_tmul j u,
      tensor_raiseBracket_tmul j u, map_add, tensor_f_tmul, tensor_f_tmul, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub]
    abel

omit [FiniteDimensional k V] in
/-- A bracket of lowering operators lowers the weight by the sum of its roots. -/
theorem raiseBracket_opposite_mem {μ : X} {x : V} (hx : x ∈ ρ.wt μ) (i : b.support)
    (u : List b.support) :
    ρ.opposite.raiseBracket i u x ∈ ρ.wt (μ - b.rootSum (i :: u)) := by
  rw [sub_eq_add_neg]
  exact (ρ.shift_opposite _).le (ρ.opposite.raiseBracket_mem_shift i u) μ x hx

omit [FiniteDimensional k V] in
/-- A stable subspace is stable under the brackets of lowering operators. -/
theorem raiseBracket_opposite_mem_of_isStable {S : Submodule k V} (hS : ρ.IsStable S) :
    ∀ (i : b.support) (u : List b.support), ∀ x ∈ S, ρ.opposite.raiseBracket i u x ∈ S
  | i, [], x, hx => hS.f_mem i x hx
  | i, j :: u, x, hx => by
    rw [raiseBracket, Ring.lie_def, LinearMap.sub_apply]
    exact sub_mem (hS.f_mem i _ (raiseBracket_opposite_mem_of_isStable hS j u x hx))
      (raiseBracket_opposite_mem_of_isStable hS j u _ (hS.f_mem i x hx))

variable {ρ σ}

omit [FiniteDimensional k V] in
/-- Brackets of lowering operators of distinct non-zero weights that do not kill a weight vector
have coordinates relative to it. -/
theorem exists_coordinates {J : Type*} [DecidableEq J] {l : X} {v : V} (hv : v ∈ ρ.wt l)
    (hv0 : v ≠ 0) (F : J → b.support × List b.support)
    (hinj : Injective fun j => b.rootSum ((F j).1 :: (F j).2))
    (hne : ∀ j, b.rootSum ((F j).1 :: (F j).2) ≠ 0)
    (hF : ∀ j, ρ.opposite.raiseBracket (F j).1 (F j).2 v ≠ 0) :
    ∃ ξ : J → V →ₗ[k] k, (∀ j, ξ j v = 0) ∧
      ∀ i j, ξ j (ρ.opposite.raiseBracket (F i).1 (F i).2 v) = if i = j then 1 else 0 := by
  classical
  set p : Option J → X := fun o => o.elim l fun j => l - b.rootSum ((F j).1 :: (F j).2)
  set x : Option J → V := fun o => o.elim v fun j => ρ.opposite.raiseBracket (F j).1 (F j).2 v
  have hp : Injective p := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (sub_eq_self.1 (Eq.symm h)) (hne j)
    · exact absurd (sub_eq_self.1 h) (hne i)
    · exact congrArg some (hinj (sub_right_injective h))
  have hx : LinearIndependent k x :=
    (ρ.iSupIndep_wt.comp hp).linearIndependent _
      (fun o => by cases o; exacts [hv, ρ.raiseBracket_opposite_mem hv _ _])
      (fun o => by cases o; exacts [hv0, hF _])
  have hex : ∀ j, ∃ φ : V →ₗ[k] k, ∀ o, φ (x o) = if o = some j then 1 else 0 := fun j => by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (Finsupp.lapply (some j) ∘ₗ hx.repr)
    refine ⟨φ, fun o => ?_⟩
    refine (LinearMap.congr_fun hφ ⟨_, Submodule.subset_span ⟨o, rfl⟩⟩).trans ?_
    rw [LinearMap.comp_apply, hx.repr_eq_single o _ rfl, Finsupp.lapply_apply,
      Finsupp.single_apply]
  choose ξ hξ using hex
  exact ⟨ξ, fun j => by simpa [x] using hξ j none, fun i j => by simpa [x] using hξ j (some i)⟩

omit [FiniteDimensional k V] in
/-- The ordered monomials lie in the weight spaces of a stable subspace. -/
theorem prod_map_raiseBracket_mem {J : Type*} {S : Submodule k V} (hS : ρ.IsStable S) {μ : X}
    {x : V} (hx : x ∈ ρ.wt μ) (hxS : x ∈ S) (F : J → b.support × List b.support) :
    ∀ u : List J, (u.map fun j => ρ.opposite.raiseBracket (F j).1 (F j).2).prod x ∈
      S ⊓ ρ.wt (μ - (u.map fun j => b.rootSum ((F j).1 :: (F j).2)).sum)
  | [] => by simpa using ⟨hxS, hx⟩
  | a :: u => by
    obtain ⟨h1, h2⟩ := prod_map_raiseBracket_mem hS hx hxS F u
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Module.End.mul_apply]
    rw [sub_add_eq_sub_sub, sub_right_comm]
    exact ⟨ρ.raiseBracket_opposite_mem_of_isStable hS _ _ _ h1,
      ρ.raiseBracket_opposite_mem h2 _ _⟩

variable [CharZero k]

/-- In iterated tensor products the monomials in the root vectors are independent. -/
theorem exists_linearIndependent_monomials {J : Type*} [LinearOrder J] {l : X} {v : V}
    (hv : ρ.IsSingular l v) (hv0 : v ≠ 0) (F : J → b.support × List b.support)
    (hinj : Injective fun j => b.rootSum ((F j).1 :: (F j).2))
    (hne : ∀ j, b.rootSum ((F j).1 :: (F j).2) ≠ 0)
    (hF : ∀ j, ρ.opposite.raiseBracket (F j).1 (F j).2 v ≠ 0) : ∀ M : ℕ,
    ∃ (U : Type w) (_ : AddCommGroup U) (_ : Module k U) (_ : FiniteDimensional k U)
      (τ : WeightRep k b U) (x : U), τ.IsSingular ((M + 1) • l) x ∧
        LinearIndependent k fun u : {u : List J // u.Pairwise (· ≤ ·) ∧ u.length ≤ M} =>
          (u.1.map fun j => τ.opposite.raiseBracket (F j).1 (F j).2).prod x
  | 0 => by
    have : Subsingleton {u : List J // u.Pairwise (· ≤ ·) ∧ u.length ≤ 0} :=
      ⟨fun u u' => Subtype.ext ((List.length_eq_zero_iff.1 (Nat.le_zero.1 u.2.2)).trans
        (List.length_eq_zero_iff.1 (Nat.le_zero.1 u'.2.2)).symm)⟩
    refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, v, by simpa using hv, ?_⟩
    refine (linearIndependent_subsingleton_index_iff _).2 fun u => ?_
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 u.2.2)]
    simpa using hv0
  | M + 1 => by
    obtain ⟨U, _, _, _, τ, x, hx, hind⟩ :=
      exists_linearIndependent_monomials hv hv0 F hinj hne hF M
    obtain ⟨ξ, hξv, hξ⟩ := exists_coordinates hv.mem hv0 F hinj hne hF
    refine ⟨V ⊗[k] U, inferInstance, inferInstance, inferInstance, tensor ρ τ, v ⊗ₜ[k] x, ?_,
      TensorProduct.linearIndependent_prod_map_tmul
        (A := fun j => ρ.opposite.raiseBracket (F j).1 (F j).2)
        (fun j => tensor_raiseBracket_tmul ρ τ _ _) hv0 ξ hξv hξ hind⟩
    rw [succ_nsmul' l (M + 1)]
    exact hv.tmul hx

variable [Fintype ι] [P.IsReduced]

/-- **The multiplicities grow with the highest weight.** -/
theorem finrank_wt_le {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [FiniteDimensional k W] {τ : WeightRep k b U} (hρ : ρ.IsSimple) (hσ : σ.IsSimple)
    (hτ : τ.IsSimple) {l m : X} {v : V} {x : W} {u : U} (hv : ρ.IsSingular l v) (hv0 : v ≠ 0)
    (hx : σ.IsSingular m x) (hx0 : x ≠ 0) (hu : τ.IsSingular (l + m) u) (hu0 : u ≠ 0) (β : X) :
    Module.finrank k (ρ.wt (l - β)) ≤ Module.finrank k (τ.wt (l + m - β)) := by
  classical
  obtain ⟨c, hcx, -, hcf⟩ := exists_topForm hσ hx hx0
  set p : V ⊗[k] W →ₗ[k] V := (TensorProduct.rid k V).toLinearMap ∘ₗ c.lTensor V with hp
  have hpe : ∀ a y, p (a ⊗ₜ[k] y) = c y • a := fun a y => by simp [hp]
  have hpf : ∀ i z, p ((tensor ρ σ).f i z) = ρ.f i (p z) := fun i z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a y => simp [tensor_f_tmul, hpe, hcf]
    | add a y ha hy => simp [ha, hy]
  set z := v ⊗ₜ[k] x
  have hz : (tensor ρ σ).IsSingular (l + m) z := hv.tmul hx
  have hz0 : z ≠ 0 := fun h => hv0 (by simpa [z, hpe, hcx] using congrArg p h)
  have hw : ∀ r, p ((tensor ρ σ).lowerVec z r) = ρ.lowerVec v r := fun r => by
    induction r with
    | nil => simp [lowerVec, z, hpe, hcx]
    | cons i r ih => rw [lowerVec, lowerVec, hpf, ih]
  set T := restrict hz.isStable_lowerSpan
  set q := p ∘ₗ ((tensor ρ σ).lowerSpan z).subtype
  have hle : ρ.wt (l - β) ≤ (T.wt (l + m - β)).map q := by
    intro a ha
    have hlow : a ∈ ρ.lowerSpan v := hρ.lowerSpan_eq_top hv hv0 ▸ Submodule.mem_top
    have h := (Submodule.span_le (p := ((T.wt (l + m - β)).map q).comap
        (ρ.component (l - β)))).2 (by
      rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap,
        ρ.component_apply_of_mem _ (ρ.lowerVec_mem hv.mem r)]
      split_ifs with hr
      · have hmem : (tensor ρ σ).lowerVec z r ∈ (tensor ρ σ).lowerSpan z :=
          Submodule.subset_span ⟨r, rfl⟩
        refine ⟨⟨_, hmem⟩, ?_, hw r⟩
        rw [← sub_right_injective hr]
        exact (tensor ρ σ).lowerVec_mem hz.mem r
      · exact zero_mem _) hlow
    rwa [Submodule.mem_comap, ρ.component_apply_of_mem _ ha, if_pos rfl] at h
  obtain ⟨G, hG⟩ := IsSimple.exists_equiv (hz.isSimple_lowerSpan hz0) hτ
    (v := ⟨z, (tensor ρ σ).self_mem_lowerSpan z⟩)
    ⟨hz.mem, fun i => Subtype.ext (hz.e_eq_zero i)⟩ (fun h => hz0 (congrArg Subtype.val h))
    hu hu0
  have hsub : (T.wt (l + m - β)).map G.toLinearMap ≤ τ.wt (l + m - β) := by
    rintro _ ⟨a, ha, rfl⟩
    exact hG.wt_mem _ a ha
  have h1 := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le q _)
  have h2 := Submodule.finrank_mono hsub
  rw [← (Submodule.equivMapOfInjective G.toLinearMap G.injective _).finrank_eq] at h2
  exact h1.trans h2

/-- **Lower bound**: if the values of `l` at the simple coroots exceed the height of `β` by two,
the weight `l - β` of the irreducible representation of highest weight `l` has multiplicity at
least the number of ways of writing `β` as a sum of positive roots. -/
theorem card_le_finrank_wt (hρ : ρ.IsSimple) {l : X} {v : V} (hv : ρ.IsSingular l v)
    (hv0 : v ≠ 0) (β : X) (hl : ∀ i ∈ b.support, height b β + 2 ≤ P.coroot' i l) :
    Nat.card {m : {j // b.IsPos j} → ℕ // ∑ᶠ j, m j • P.root j.1 = β} ≤
      Module.finrank k (ρ.wt (l - β)) := by
  classical
  rcases isEmpty_or_nonempty {m : {j // b.IsPos j} → ℕ // ∑ᶠ j, m j • P.root j.1 = β} with
    hE | ⟨⟨m₀, hm₀⟩⟩
  · simp
  set M := (height b β / 2).toNat
  have hroot : ∀ j : {j // b.IsPos j}, 2 ≤ height b (P.root j.1) := fun j => by
    obtain ⟨i, r, hr⟩ := b.exists_rootSum_eq_root j.2
    rw [height, ← hr, b.rootSum_height, List.length_cons]
    omega
  have hsum : ∀ m : {j // b.IsPos j} → ℕ, ∑ j, m j • P.root j.1 = β →
      2 * ((∑ j, m j : ℕ) : ℤ) ≤ height b β := fun m hm => by
    rw [← hm, height, map_sum, LinearMap.sum_apply, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hroot j) (Int.natCast_nonneg _)
  simp only [finsum_eq_sum_of_fintype] at hm₀ ⊢
  have hβ : 0 ≤ height b β := le_trans (by positivity) (hsum m₀ hm₀)
  -- a regular highest weight
  have hρ2 : ∀ i ∈ b.support, 0 ≤ P.coroot' i b.twoRho := fun i hi => by
    rw [b.coroot'_twoRho hi]; norm_num
  have : FiniteDimensional k (b.highestSubmodule k b.twoRho) :=
    b.finiteDimensional_highestSubmodule k hρ2
  have hs := isSingular_highestSubmodule (k := k) (b := b) b.twoRho
  have hs0 : (⟨Finsupp.single [] 1, Submodule.subset_span ⟨[], rfl⟩⟩ :
      b.highestSubmodule k b.twoRho) ≠ 0 := fun h => by
    simpa using DFunLike.congr_fun (congrArg Subtype.val h) []
  have hroots := fun j : {j // b.IsPos j} => hs.exists_raiseBracket_apply_ne_zero hs0
    (fun i hi => by rw [b.coroot'_twoRho hi]; norm_num) j.2
  choose a r hr hne using hroots
  let : LinearOrder {j // b.IsPos j} :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨U, _, _, _, τ, x, hx, hind⟩ := exists_linearIndependent_monomials hs hs0
    (fun j => (a j, r j))
    (fun i j h => Subtype.ext (P.root.injective (by simpa only [hr] using h)))
    (fun j => by simpa only [hr] using P.ne_zero j.1) hne M
  -- the monomials
  have hx0 : x ≠ 0 := by simpa using hind.ne_zero ⟨[], List.Pairwise.nil, Nat.zero_le M⟩
  set L := (M + 1) • b.twoRho with hL
  set T := restrict hx.isStable_lowerSpan
  let word : {m : {j // b.IsPos j} → ℕ // ∑ j, m j • P.root j.1 = β} →
      List {j // b.IsPos j} := fun m =>
    (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm m.1)).sort (· ≤ ·)
  have hword : ∀ m, (word m).Pairwise (· ≤ ·) ∧ (word m).length ≤ M := fun m => by
    refine ⟨Multiset.pairwise_sort _ _, ?_⟩
    have h1 := hsum m.1 m.2
    have h2 : (word m).length = ∑ j, m.1 j := by
      rw [Multiset.length_sort, Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ fun _ => rfl]
      rfl
    omega
  have hlin := hind.comp (fun m => ⟨word m, hword m⟩) fun m m' h => by
    have h1 : (word m : Multiset {j // b.IsPos j}) = word m' :=
      congrArg (fun u => ((u : List {j // b.IsPos j}) : Multiset {j // b.IsPos j}))
        (congrArg Subtype.val h)
    rw [Multiset.sort_eq, Multiset.sort_eq] at h1
    exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective
      ((Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp) h1))
  have hmem : ∀ m, ((word m).map fun j => τ.opposite.raiseBracket (a j) (r j)).prod x ∈
      τ.lowerSpan x ⊓ τ.wt (L - β) := fun m => by
    have h := prod_map_raiseBracket_mem hx.isStable_lowerSpan hx.mem (τ.self_mem_lowerSpan x)
      (fun j => (a j, r j)) (word m)
    have hw : ((word m).map fun j => b.rootSum (a j :: r j)).sum = β := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Finsupp.toMultiset_apply,
        Finsupp.sum_fintype _ (fun j n => n • ({j} : Multiset {j // b.IsPos j}))
          (fun _ => zero_nsmul _),
        ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.sum_sum]
      simp [Multiset.map_nsmul, Multiset.sum_nsmul, hr, m.2]
    rwa [hw] at h
  have hcard : Nat.card {m : {j // b.IsPos j} → ℕ // ∑ j, m j • P.root j.1 = β} ≤
      Module.finrank k (T.wt (L - β)) := by
    have hlin' : LinearIndependent k fun m =>
        (⟨⟨_, (hmem m).1⟩, (hmem m).2⟩ : T.wt (L - β)) :=
      LinearIndependent.of_comp ((τ.lowerSpan x).subtype ∘ₗ (T.wt (L - β)).subtype) hlin
    have := hlin'.finite
    let := Fintype.ofFinite {m : {j // b.IsPos j} → ℕ // ∑ j, m j • P.root j.1 = β}
    rw [Nat.card_eq_fintype_card]
    exact hlin'.fintype_card_le_finrank
  -- raise to `l`
  have hdom : ∀ i ∈ b.support, 0 ≤ P.coroot' i (l - L) := fun i hi => by
    rw [map_sub, hL, map_nsmul, b.coroot'_twoRho hi, nsmul_eq_mul]
    have := hl i hi
    push_cast
    omega
  have := b.finiteDimensional_highestSubmodule k hdom
  refine hcard.trans ?_
  have h := finrank_wt_le (ρ := T) (hx.isSimple_lowerSpan hx0) (isSimple_highestSubmodule hdom) hρ
    (v := ⟨x, τ.self_mem_lowerSpan x⟩) ⟨hx.mem, fun i => Subtype.ext (hx.e_eq_zero i)⟩
    (fun h => hx0 (congrArg Subtype.val h)) (isSingular_highestSubmodule (k := k) (l - L))
    (fun h => by simpa using DFunLike.congr_fun (congrArg Subtype.val h) [])
    (u := v) (by rwa [add_sub_cancel]) hv0 β
  rwa [add_sub_cancel] at h

end RootPairing.Base.WeightRep
