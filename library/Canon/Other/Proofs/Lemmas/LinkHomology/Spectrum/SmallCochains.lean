import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RelativeCochains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ChainsWithin

/-!
# Small cochains and excision modulo two

A chain homotopy from the identity to chains of small simplices, built from iterated barycentric
subdivision, shows that cochains relative to a family of open sets and to their union have the
same cohomology, and gives excision.
-/

noncomputable section

open Finset Filter

namespace Canon.ModTwoCochain

open Canon.LinkHomology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The chains made of small simplices. -/
def smallPart (𝒜 : Set (Set X)) (n : ℕ) : AddSubgroup (singularChains X n) :=
  smallChains (fun A : 𝒜 => (A : Set X)) n

theorem toChain_mem_smallPart {𝒜 : Set (Set X)} {σ : SingularSimplex X n} (h : IsSmall 𝒜 σ) :
    σ.toChain ∈ smallPart 𝒜 n := by
  obtain ⟨A, hA, hσ⟩ := h
  exact toChain_mem_chainsOf ⟨⟨A, hA⟩, hσ⟩

theorem evalChain_eq_zero {𝒜 : Set (Set X)} {g : Cochain X n} (hg : IsRelCochain 𝒜 g)
    {c : singularChains X n} (hc : c ∈ smallPart 𝒜 n) : evalChain g c = 0 := by
  refine AddSubgroup.mem_bot.1 (map_mem_of_mem_chainsOf (evalChain g) (H := ⊥) (fun σ hσ => ?_) hc)
  rw [evalChain_toChain]
  obtain ⟨⟨A, hA⟩, hσA⟩ := hσ
  exact AddSubgroup.mem_bot.2 (hg σ ⟨A, hA, hσA⟩)

/-- After `r` subdivisions a simplex and all the simplices of its boundary are small. -/
def IsFine (𝒜 : Set (Set X)) (r : ℕ) : {n : ℕ} → SingularSimplex X n → Prop
  | 0, σ => (subdivideChain X 0)^[r] σ.toChain ∈ smallPart 𝒜 0
  | n + 1, σ => (subdivideChain X (n + 1))^[r] σ.toChain ∈ smallPart 𝒜 (n + 1) ∧
      ∀ j, IsFine 𝒜 r (σ.face j)

variable {𝒜 : Set (Set X)}

theorem IsFine.mem {r : ℕ} {σ : SingularSimplex X n} (h : IsFine 𝒜 r σ) :
    (subdivideChain X n)^[r] σ.toChain ∈ smallPart 𝒜 n := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem isFine_zero_of_isSmall {σ : SingularSimplex X n} (h : IsSmall 𝒜 σ) : IsFine 𝒜 0 σ := by
  induction n with
  | zero => exact toChain_mem_smallPart h
  | succ n ih => exact ⟨toChain_mem_smallPart h, fun j => ih (h.face j)⟩

theorem eventually_iterate_mem_smallPart {U : Set X} (hopen : ∀ A ∈ 𝒜, IsOpen A)
    (hcover : U ⊆ ⋃₀ 𝒜) {σ : SingularSimplex X n} (hσ : Set.range σ ⊆ U) :
    ∀ᶠ r in atTop, (subdivideChain X n)^[r] σ.toChain ∈ smallPart 𝒜 n := by
  have hid := eventually_iterate_subdivideChain_toChain_mem
    (U := fun A : 𝒜 => σ ⁻¹' (A : Set X)) (fun A => (hopen A A.2).preimage σ.continuous)
    (fun t => by
      obtain ⟨A, hA, htA⟩ := hcover (hσ ⟨t, rfl⟩)
      exact ⟨⟨A, hA⟩, htA⟩) (ContinuousMap.id _ : SingularSimplex (ClosedSimplex n) n)
  filter_upwards [hid] with r hr
  have hpush : (subdivideChain X n)^[r] σ.toChain = pushChain σ n
      ((subdivideChain (ClosedSimplex n) n)^[r]
        (SingularSimplex.toChain (ContinuousMap.id (ClosedSimplex n)))) := by
    clear hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        subdivideChain_pushChain]
  rw [hpush]
  refine map_mem_of_mem_chainsOf _ (fun τ hτ => ?_) hr
  obtain ⟨A, hA⟩ := hτ
  rw [pushChain_toChain]
  exact toChain_mem_chainsOf ⟨A, Set.range_subset_iff.2 fun t => hA ⟨t, rfl⟩⟩

theorem range_face_subset {U : Set X} {σ : SingularSimplex X (n + 1)} (hσ : Set.range σ ⊆ U)
    (j : Fin (n + 2)) : Set.range (σ.face j) ⊆ U :=
  (Set.range_comp_subset_range _ σ).trans hσ

theorem eventually_isFine {U : Set X} (hopen : ∀ A ∈ 𝒜, IsOpen A) (hcover : U ⊆ ⋃₀ 𝒜)
    {σ : SingularSimplex X n} (hσ : Set.range σ ⊆ U) : ∀ᶠ r in atTop, IsFine 𝒜 r σ := by
  induction n with
  | zero => exact eventually_iterate_mem_smallPart hopen hcover hσ
  | succ n ih =>
    exact (eventually_iterate_mem_smallPart hopen hcover hσ).and
      (eventually_all.2 fun j => ih (range_face_subset hσ j))

open Classical in
/-- The least number of subdivisions after which a simplex is fine, or zero if there is none. -/
def depth (𝒜 : Set (Set X)) (σ : SingularSimplex X n) : ℕ :=
  if h : ∃ r, IsFine 𝒜 r σ then Nat.find h else 0

open Classical in
theorem depth_eq_zero {σ : SingularSimplex X n} (h : IsSmall 𝒜 σ) : depth 𝒜 σ = 0 := by
  rw [depth, dif_pos ⟨0, isFine_zero_of_isSmall h⟩, Nat.find_eq_zero]
  exact isFine_zero_of_isSmall h

/-- The chain between a simplex and its subdivision at its depth. -/
def shrink (𝒜 : Set (Set X)) (σ : SingularSimplex X n) : singularChains X (n + 1) :=
  ∑ i ∈ range (depth 𝒜 σ), chainHomotopy X n ((subdivideChain X n)^[i] σ.toChain)

theorem shrink_mem_chainsWithin {U : Set X} {σ : SingularSimplex X n} (hσ : Set.range σ ⊆ U) :
    shrink 𝒜 σ ∈ chainsWithin U (n + 1) :=
  sum_mem fun i _ => chainHomotopy_mem_chainsWithin
    (iterate_subdivideChain_mem_chainsWithin (toChain_mem_chainsOf hσ) i)

theorem shrink_eq_zero {σ : SingularSimplex X n} (h : IsSmall 𝒜 σ) : shrink 𝒜 σ = 0 := by
  simp [shrink, depth_eq_zero h]

/-- The homotopy from the identity to small chains, transposed to cochains. -/
def shrinkCochain (𝒜 : Set (Set X)) (g : Cochain X (n + 1)) : Cochain X n :=
  fun σ => evalChain g (shrink 𝒜 σ)

theorem shrinkCochain_isRelCochain (g : Cochain X (n + 1)) :
    IsRelCochain 𝒜 (shrinkCochain 𝒜 g) :=
  fun σ h => by rw [shrinkCochain, shrink_eq_zero h, map_zero]

theorem shrinkCochain_zero : shrinkCochain 𝒜 (0 : Cochain X (n + 1)) = 0 := by
  funext σ
  rw [shrinkCochain, show (evalChain (0 : Cochain X (n + 1))) = 0 from
    singularChains_addHom_ext fun σ => by simp]
  rfl

/-- On a simplex with eventually small subdivisions, a cochain vanishing on small simplices is the
sum of the two halves of the homotopy. -/
theorem add_shrink_eq_zero {U : Set X} (hopen : ∀ A ∈ 𝒜, IsOpen A) (hcover : U ⊆ ⋃₀ 𝒜)
    {g : Cochain X (n + 1)} (hg : IsRelCochain 𝒜 g) {σ : SingularSimplex X (n + 1)}
    (hσ : Set.range σ ⊆ U) :
    (g + modTwoCoboundary X n (shrinkCochain 𝒜 g)) σ +
      shrinkCochain 𝒜 (modTwoCoboundary X (n + 1) g) σ = 0 := by
  classical
  have hex := (eventually_isFine hopen hcover hσ).exists
  set M := depth 𝒜 σ with hM
  have hfine : IsFine 𝒜 M σ := by
    rw [hM, depth, dif_pos hex]; exact Nat.find_spec hex
  let T : ℕ → singularChains X (n + 1) := fun i =>
    chainHomotopy X n ((subdivideChain X n)^[i] (singularBoundary X n σ.toChain))
  have hstep : ∀ i, singularBoundary X (n + 1)
      (chainHomotopy X (n + 1) ((subdivideChain X (n + 1))^[i] σ.toChain)) + T i =
        (subdivideChain X (n + 1))^[i] σ.toChain -
          (subdivideChain X (n + 1))^[i + 1] σ.toChain := fun i => by
    have := singularBoundary_chainHomotopy ((subdivideChain X (n + 1))^[i] σ.toChain)
    rw [singularBoundary_iterate_subdivideChain] at this
    rw [Function.iterate_succ_apply']
    exact this
  have h1 : singularBoundary X (n + 1) (shrink 𝒜 σ) + ∑ i ∈ range M, T i =
      σ.toChain - (subdivideChain X (n + 1))^[M] σ.toChain := by
    rw [shrink, map_sum, ← hM, ← sum_add_distrib]
    simp only [hstep]
    exact sum_range_sub' (fun i => (subdivideChain X (n + 1))^[i] σ.toChain) M
  have hsplit : ∑ i ∈ range M, T i = ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
      (shrink 𝒜 (σ.face j) + ∑ i ∈ Ico (depth 𝒜 (σ.face j)) M,
        chainHomotopy X n ((subdivideChain X n)^[i] (σ.face j).toChain)) := by
    have hle : ∀ j, depth 𝒜 (σ.face j) ≤ M := fun j => by
      rw [depth, dif_pos ⟨M, hfine.2 j⟩]
      exact Nat.find_min' _ (hfine.2 j)
    have hlin : ∀ i, (subdivideChain X n)^[i] (singularBoundary X n σ.toChain) =
        ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • (subdivideChain X n)^[i] (σ.face j).toChain :=
      fun i => by
        induction i with
        | zero => exact singularBoundary_toChain σ
        | succ i ih => simp only [Function.iterate_succ_apply', ih, map_sum, map_zsmul]
    simp only [T, hlin, map_sum, map_zsmul, shrink, sum_range_add_sum_Ico _ (hle _)]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (map_sum (zsmulAddGroupHom (α := singularChains X (n + 1))
      ((-1 : ℤ) ^ (j : ℕ))) _ _).symm
  have hpad : ∀ j : Fin (n + 2), evalChain g (∑ i ∈ Ico (depth 𝒜 (σ.face j)) M,
      chainHomotopy X n ((subdivideChain X n)^[i] (σ.face j).toChain)) = 0 := fun j => by
    refine evalChain_eq_zero hg (sum_mem fun i hi => chainHomotopy_mem_smallChains ?_)
    have hex' : ∃ r, IsFine 𝒜 r (σ.face j) := ⟨M, hfine.2 j⟩
    have hd : IsFine 𝒜 (depth 𝒜 (σ.face j)) (σ.face j) := by
      rw [depth, dif_pos hex']; exact Nat.find_spec hex'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 hi).1
    rw [add_comm, Function.iterate_add_apply]
    exact iterate_subdivideChain_mem_smallChains hd.mem e
  have h2 := congrArg (evalChain g) h1
  rw [map_add, map_sub, evalChain_singularBoundary, evalChain_toChain,
    evalChain_eq_zero hg hfine.mem, sub_zero, hsplit, map_sum] at h2
  have h3 : modTwoCoboundary X n (shrinkCochain 𝒜 g) σ = ∑ j : Fin (n + 2),
      evalChain g ((-1 : ℤ) ^ (j : ℕ) • (shrink 𝒜 (σ.face j) + ∑ i ∈ Ico (depth 𝒜 (σ.face j)) M,
        chainHomotopy X n ((subdivideChain X n)^[i] (σ.face j).toChain))) := by
    rw [modTwoCoboundary_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_add, hpad, add_zero]
    rcases neg_one_pow_eq_or ℤ (j : ℕ) with h | h <;> rw [h]
    · exact (one_zsmul _).symm
    · rw [neg_one_zsmul, ZModModule.neg_eq_self]; rfl
  rw [Pi.add_apply, h3, ← h2, shrinkCochain]
  linear_combination (norm := abel)
    ZModModule.add_self (evalChain (modTwoCoboundary X (n + 1) g) (shrink 𝒜 σ)) +
      ZModModule.add_self (∑ j : Fin (n + 2), evalChain g ((-1 : ℤ) ^ (j : ℕ) •
        (shrink 𝒜 (σ.face j) + ∑ i ∈ Ico (depth 𝒜 (σ.face j)) M,
          chainHomotopy X n ((subdivideChain X n)^[i] (σ.face j).toChain))))

/-- A point of the union lies in a member, so that in degree zero nothing needs subdividing. -/
theorem apply_eq_zero_of_zero {U : Set X} (hcover : U ⊆ ⋃₀ 𝒜) {g : Cochain X 0}
    (hg : IsRelCochain 𝒜 g) {σ : SingularSimplex X 0} (hσ : Set.range σ ⊆ U) : g σ = 0 := by
  obtain ⟨A, hA, hA'⟩ := hcover (hσ ⟨stdSimplex.vertex 0, rfl⟩)
  refine hg σ ⟨A, hA, ?_⟩
  rintro _ ⟨t, rfl⟩
  rwa [Subsingleton.elim t (stdSimplex.vertex 0)]

/-- Cochains relative to a family of open subsets and relative to their union have the same
cohomology. -/
theorem isClassIso_union {U : Set X} (hopen : ∀ A ∈ 𝒜, IsOpen A) (hU : ⋃₀ 𝒜 = U) :
    IsClassIso (ContinuousMap.id X) 𝒜 {U} where
  mapsFamily A hA := ⟨U, rfl, fun _ hx => hU ▸ Set.mem_sUnion_of_mem hx hA⟩
  surjective {n} f hf := by
    cases n with
    | zero =>
      refine ⟨f, ⟨fun σ hσ => apply_eq_zero_of_zero hU.ge hf.1 (isSmall_singleton.1 hσ), hf.2⟩,
        ?_⟩
      rw [pullback_id, add_self_eq_zero]
      exact .zero
    | succ n =>
      refine ⟨f + modTwoCoboundary X n (shrinkCochain 𝒜 f), ⟨fun σ hσ => ?_, ?_⟩, ?_⟩
      · have := add_shrink_eq_zero hopen hU.ge hf.1 (isSmall_singleton.1 hσ)
        rwa [hf.2, shrinkCochain_zero, Pi.zero_apply, add_zero] at this
      · rw [map_add, hf.2, coboundary_coboundary, add_zero]
      · rw [pullback_id, add_comm (f + _) f, ← add_assoc, add_self_eq_zero, zero_add]
        exact ⟨_, shrinkCochain_isRelCochain f, rfl⟩
  injective {n} f hf h := by
    rw [pullback_id] at h
    cases n with
    | zero => exact h
    | succ n =>
      obtain ⟨g, hg, hgf⟩ := h
      cases n with
      | zero =>
        exact ⟨g, fun σ hσ => apply_eq_zero_of_zero hU.ge hg (isSmall_singleton.1 hσ), hgf⟩
      | succ n =>
        refine ⟨g + modTwoCoboundary X n (shrinkCochain 𝒜 g), fun σ hσ => ?_, ?_⟩
        · have := add_shrink_eq_zero hopen hU.ge hg (isSmall_singleton.1 hσ)
          rw [hgf, shrinkCochain, evalChain_eq_zero hf.1 ?_, add_zero] at this
          · exact this
          · exact chainsWithin_le_smallChains (fun A : ({U} : Set (Set X)) => (A : Set X))
              ⟨U, rfl⟩ (shrink_mem_chainsWithin (isSmall_singleton.1 hσ))
        · rw [map_add, hgf, coboundary_coboundary, add_zero]

open Classical in
/-- A cochain on a subspace, extended by zero. -/
def extend {B : Set X} (g : Cochain B n) : Cochain X n :=
  fun σ => if h : ∀ t, σ t ∈ B then g ⟨fun t => ⟨σ t, h t⟩, σ.continuous.subtype_mk _⟩ else 0

/-- The inclusion of a subspace. -/
def inclusion (B : Set X) : C(B, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem pullback_extend {B : Set X} (g : Cochain B n) : pullback (inclusion B) (extend g) = g := by
  funext τ
  unfold pullback extend
  split_ifs with h
  · rfl
  · exact absurd (fun t => (τ t).2) h

theorem extend_eq_zero {B : Set X} {g : Cochain B n} {ℬ : Set (Set B)} (hg : IsRelCochain ℬ g)
    {A : Set X} (hA : (Subtype.val ⁻¹' A : Set B) ∈ ℬ) {σ : SingularSimplex X n}
    (hσ : Set.range σ ⊆ A) : extend g σ = 0 := by
  unfold extend
  split_ifs with h
  · exact hg _ ⟨_, hA, Set.range_subset_iff.2 fun t => hσ ⟨t, rfl⟩⟩
  · rfl

theorem eq_zero_of_pullback {B : Set X} {f : Cochain X n} (h : pullback (inclusion B) f = 0)
    {σ : SingularSimplex X n} (hσ : Set.range σ ⊆ B) : f σ = 0 :=
  congrFun h ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩

/-- A cochain relative to a set whose pullback to `B` vanishes is relative to `B` as well. -/
theorem IsRelCochain.pair {A B : Set X} {f : Cochain X n} (hf : IsRelCochain {A} f)
    (h : ModTwoCochain.pullback (inclusion B) f = 0) : IsRelCochain {A, B} f := fun σ hσ => by
  rcases isSmall_pair.1 hσ with h' | h'
  · exact hf σ (isSmall_singleton.2 h')
  · exact eq_zero_of_pullback h h'

theorem extend_isRelCochain {A B : Set X} {g : Cochain B n}
    (hg : IsRelCochain {(Subtype.val ⁻¹' A : Set B)} g) : IsRelCochain {A} (extend g) :=
  fun _ hσ => extend_eq_zero hg rfl (isSmall_singleton.1 hσ)

/-- Excision. -/
theorem isClassIso_excision {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) :
    IsClassIso (inclusion B) {(Subtype.val ⁻¹' A : Set B)} {A} := by
  have hiso : IsClassIso (ContinuousMap.id X) {A, B} {Set.univ} := isClassIso_union
    (by simp [hA, hB]) (by simpa using hcover)
  have hmaps : MapsFamily (inclusion B) {(Subtype.val ⁻¹' A : Set B)} {A} :=
    mapsFamily_singleton fun _ h => h
  have hnull : ∀ {k : ℕ} (h : Cochain X k), IsRelCocycle {A, B} h →
      IsRelCoboundary {A, B} h := fun {k} h hh => by
    obtain ⟨g, hg, hgh⟩ := hiso.surjective h hh
    have : g = 0 := funext fun σ => hg.1 σ (isSmall_singleton.2 (Set.subset_univ _))
    rwa [this, pullback_id, zero_add] at hgh
  refine ⟨hmaps, fun {n} f hf => ?_, fun {n} g hg h => ?_⟩
  · have hw : IsRelCochain {A} (extend f) := extend_isRelCochain hf.1
    have hd : IsRelCocycle {A, B} (modTwoCoboundary X n (extend f)) :=
      ⟨hw.coboundary.pair (by rw [← coboundary_pullback, pullback_extend, hf.2]),
        coboundary_coboundary _⟩
    obtain ⟨k, hk, hkd⟩ := hnull _ hd
    refine ⟨extend f + k, ⟨hw.add fun σ hσ => hk σ (isSmall_pair.2
      (Or.inl (isSmall_singleton.1 hσ))), by rw [map_add, hkd, add_self_eq_zero]⟩, ?_⟩
    rw [pullback_add, pullback_extend,
      show pullback (inclusion B) k = 0 from funext fun τ => hk _ (isSmall_pair.2
        (Or.inr (Set.range_subset_iff.2 fun t => (τ t).2))), add_zero, add_self_eq_zero]
    exact .zero
  · cases n with
    | zero =>
      refine funext fun σ => ?_
      rcases (Set.eq_univ_iff_forall.1 hcover) (σ (stdSimplex.vertex 0)) with h' | h'
      · refine hg.1 σ (isSmall_singleton.2 ?_)
        rintro _ ⟨t, rfl⟩
        rwa [Subsingleton.elim t (stdSimplex.vertex 0)]
      · refine eq_zero_of_pullback (show pullback (inclusion B) g = 0 from h) ?_
        rintro _ ⟨t, rfl⟩
        rwa [Subsingleton.elim t (stdSimplex.vertex 0)]
    | succ n =>
      obtain ⟨a, ha, hag⟩ := h
      have hw : IsRelCochain {A} (extend a) := extend_isRelCochain ha
      have hd : IsRelCocycle {A, B} (g + modTwoCoboundary X n (extend a)) :=
        ⟨(hg.1.add hw.coboundary).pair (by
          rw [pullback_add, ← coboundary_pullback, pullback_extend, hag, add_self_eq_zero]),
          by rw [map_add, hg.2, coboundary_coboundary, add_zero]⟩
      obtain ⟨k, hk, hkd⟩ := hnull _ hd
      refine ⟨k + extend a, IsRelCochain.add (fun σ hσ => hk σ (isSmall_pair.2
        (Or.inl (isSmall_singleton.1 hσ)))) hw, ?_⟩
      rw [map_add, hkd, add_assoc, add_self_eq_zero, add_zero]

end Canon.ModTwoCochain

end
