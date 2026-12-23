/-
Properties of composition factor multiplicities of modules.
-/
import Mathlib.Order.JordanHolder
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Composition factors of modules

The number of factors isomorphic to a module `S` in a composition series of a module `M` depends
only on `M` and `S`. It is additive along submodules and is computed here on finite products of
simple modules.

## Main statements

* `CompositionMultiplicity.chainCount_eq`: any composition series may be used.
* `CompositionMultiplicity.chainCount_add`: the count for `M` is the sum of those for `N`
  and `M ⧸ N`.
* `CompositionMultiplicity.chainCount_of_pi`: the value on a finite product of simple modules.
-/

noncomputable section

namespace CompositionMultiplicity

variable {R M M' S : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup S] [Module R S]

variable (S) in
/-- The number of steps of a chain of submodules whose quotient is isomorphic to `S`. -/
def chainCount (s : CompositionSeries (Submodule R M)) : ℕ :=
  Nat.card {i : Fin s.length //
    Nonempty ((↥(s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[R] S)}

/-- By the Jordan–Hölder theorem two composition series with the same ends have as many factors
isomorphic to `S`. -/
theorem chainCount_eq (s t : CompositionSeries (Submodule R M)) (hb : s.head = t.head)
    (ht : s.last = t.last) : chainCount S s = chainCount S t := by
  obtain ⟨f, hf⟩ := CompositionSeries.jordan_holder s t hb ht
  refine Nat.card_congr (f.subtypeEquiv fun i => ⟨fun ⟨g⟩ => ?_, fun ⟨g⟩ => ?_⟩)
  · exact ⟨(JordanHolderLattice.Iso.linearEquiv (hf i)).symm.trans g⟩
  · exact ⟨(JordanHolderLattice.Iso.linearEquiv (hf i)).trans g⟩

/-- On a finite product of simple modules the multiplicity of `S` counts the factors isomorphic to `S`. -/
theorem chainCount_of_pi {n : ℕ} {L : Fin n → Type*} [∀ j, AddCommGroup (L j)]
    [∀ j, Module R (L j)] [∀ j, IsSimpleModule R (L j)] (e : M ≃ₗ[R] Π j, L j)
    (s₀ : CompositionSeries (Submodule R M)) (hb₀ : s₀.head = ⊥) (ht₀ : s₀.last = ⊤) :
    chainCount S s₀ = Nat.card {j // Nonempty (L j ≃ₗ[R] S)} := by
  classical
  let p : ∀ j, M →ₗ[R] L j := fun j => (LinearMap.proj j).comp e.toLinearMap
  let c : Fin (n + 1) → Submodule R M := fun i =>
    ⨅ j : Fin n, ⨅ _ : i ≤ j.castSucc, LinearMap.ker (p j)
  have hmem : ∀ i x, x ∈ c i ↔ ∀ j : Fin n, i ≤ j.castSucc → e x j = 0 := fun i x => by
    simp [c, p, Submodule.mem_iInf]
  have hle : ∀ i : Fin n, c i.castSucc ≤ c i.succ := fun i x hx => by
    rw [hmem] at hx ⊢
    exact fun j hj => hx j (le_trans (Fin.castSucc_lt_succ (i := i)).le hj)
  let φ : ∀ i : Fin n, c i.succ →ₗ[R] L i := fun i => (p i).comp (c i.succ).subtype
  have hφ : ∀ i, Function.Surjective (φ i) := fun i x => by
    refine ⟨⟨e.symm (Pi.single i x), ?_⟩, by simp [φ, p]⟩
    rw [hmem]
    intro j hj
    rw [e.apply_symm_apply, Pi.single_eq_of_ne]
    intro h
    subst h
    exact absurd hj (not_le.2 (Fin.castSucc_lt_succ (i := j)))
  have hker : ∀ i, LinearMap.ker (φ i) = (c i.castSucc).comap (c i.succ).subtype := fun i => by
    ext ⟨x, hx⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_ker, hmem]
    rw [hmem] at hx
    refine ⟨fun h j hj => ?_, fun h => h i le_rfl⟩
    rcases eq_or_lt_of_le hj with h' | h'
    · obtain rfl : i = j := Fin.castSucc_injective _ h'
      exact h
    · exact hx j (Fin.castSucc_lt_iff_succ_le.1 h')
  let q : ∀ i, (↥(c i.succ) ⧸ (c i.castSucc).comap (c i.succ).subtype) ≃ₗ[R] L i := fun i =>
    (Submodule.quotEquivOfEq _ _ (hker i).symm).trans ((φ i).quotKerEquivOfSurjective (hφ i))
  let s : CompositionSeries (Submodule R M) := ⟨n, c, fun i =>
    (covBy_iff_quot_is_simple (hle i)).2 (IsSimpleModule.congr (q i))⟩
  have hb : s.head = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => e.injective <| funext fun j => by
    rw [map_zero, Pi.zero_apply]
    exact (hmem 0 x).1 hx j (Fin.zero_le _)
  have ht : s.last = ⊤ := eq_top_iff.2 fun x _ => (hmem (Fin.last n) x).2 fun j hj =>
    absurd hj (not_le.2 (Fin.castSucc_lt_last j))
  rw [chainCount_eq s₀ s (hb₀.trans hb.symm) (ht₀.trans ht.symm)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
    ⟨fun ⟨g⟩ => ⟨(q i).symm.trans g⟩, fun ⟨g⟩ => ⟨(q i).trans g⟩⟩)

/-- The image of a composition series under an injective map, between the images of its ends. -/
def mapSeries (f : M →ₗ[R] M') (hf : Function.Injective f) (s : CompositionSeries (Submodule R M)) :
    CompositionSeries (Submodule R M') :=
  ⟨s.length, fun i => (s i).map f, fun i => Submodule.map_covBy_of_injective hf (s.step i)⟩

/-- An injective map keeps the factors, hence their count. -/
theorem chainCount_mapSeries (f : M →ₗ[R] M') (hf : Function.Injective f)
    (s : CompositionSeries (Submodule R M)) : chainCount S (mapSeries f hf s) = chainCount S s := by
  have q : ∀ i : Fin s.length, (↥(s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[R]
      (↥((s i.succ).map f) ⧸ ((s i.castSucc).map f).comap ((s i.succ).map f).subtype) := fun i =>
    Submodule.Quotient.equiv _ _ (Submodule.equivMapOfInjective f hf (s i.succ)) <| by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨⟨x, hx⟩, hxA, hxy⟩
        have h : f x = y := congrArg Subtype.val hxy
        exact ⟨x, hxA, h⟩
      · rintro ⟨x, hxA, hxy⟩
        exact ⟨⟨x, (CovBy.lt (s.step i)).le hxA⟩, hxA, Subtype.ext hxy⟩
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
    ⟨fun ⟨g⟩ => ⟨(q i).trans g⟩, fun ⟨g⟩ => ⟨(q i).symm.trans g⟩⟩)

/-- The preimage of a composition series of a quotient. -/
def comapSeries (N : Submodule R M) (s : CompositionSeries (Submodule R (M ⧸ N))) :
    CompositionSeries (Submodule R M) :=
  ⟨s.length, fun i => (s i).comap N.mkQ, fun i => Submodule.comap_covBy_of_surjective
    N.mkQ_surjective (s.step i)⟩

/-- Taking preimages in `M` keeps the factors, hence their count. -/
theorem chainCount_comapSeries (N : Submodule R M) (s : CompositionSeries (Submodule R (M ⧸ N))) :
    chainCount S (comapSeries N s) = chainCount S s := by
  have q : ∀ i : Fin s.length,
      (↥((s i.succ).comap N.mkQ) ⧸
          ((s i.castSucc).comap N.mkQ).comap ((s i.succ).comap N.mkQ).subtype) ≃ₗ[R]
        (↥(s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype) := fun i => by
    let g : ↥((s i.succ).comap N.mkQ) →ₗ[R] ↥(s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype :=
      (Submodule.mkQ _).comp (N.mkQ.restrict fun _ h => h)
    refine (Submodule.quotEquivOfEq _ (LinearMap.ker g) ?_).trans
      (g.quotKerEquivOfSurjective ?_)
    · ext ⟨x, hx⟩
      simp [g]
    · refine (Submodule.mkQ_surjective _).comp fun ⟨y, hy⟩ => ?_
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      exact ⟨⟨x, hy⟩, rfl⟩
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
    ⟨fun ⟨g⟩ => ⟨(q i).symm.trans g⟩, fun ⟨g⟩ => ⟨(q i).trans g⟩⟩)

/-- Isomorphic modules have the same counts. -/
theorem chainCount_congr (e : M ≃ₗ[R] M') (s : CompositionSeries (Submodule R M))
    (t : CompositionSeries (Submodule R M')) (hsb : s.head = ⊥) (hst : s.last = ⊤)
    (htb : t.head = ⊥) (htt : t.last = ⊤) : chainCount S s = chainCount S t := by
  rw [← chainCount_mapSeries e.toLinearMap e.injective s]
  refine chainCount_eq _ _ (Eq.trans ?_ htb.symm) (Eq.trans ?_ htt.symm)
  · show (s.head).map e.toLinearMap = ⊥
    rw [hsb, Submodule.map_bot]
  · show (s.last).map e.toLinearMap = ⊤
    rw [hst, Submodule.map_top]
    exact LinearEquiv.range e

/-- Composing two series adds the counts. -/
theorem chainCount_smash (s t : CompositionSeries (Submodule R M)) (h : s.last = t.head) :
    chainCount S (s.smash t h) = chainCount S s + chainCount S t := by
  let P : Submodule R M × Submodule R M → Prop := fun X =>
    Nonempty ((↥X.2 ⧸ X.1.comap X.2.subtype) ≃ₗ[R] S)
  let u := s.smash t h
  show Nat.card {i : Fin (s.length + t.length) // P (u i.castSucc, u i.succ)} =
    Nat.card {i : Fin s.length // P (s i.castSucc, s i.succ)} +
      Nat.card {i : Fin t.length // P (t i.castSucc, t i.succ)}
  rw [← Nat.card_sum]
  refine Nat.card_congr ((finSumFinEquiv.symm.subtypeEquiv
    (q := fun x => P (u (finSumFinEquiv x).castSucc, u (finSumFinEquiv x).succ))
    fun i => by rw [Equiv.apply_symm_apply]).trans (Equiv.subtypeSum.trans
      (Equiv.sumCongr (Equiv.subtypeEquivRight fun i => ?_)
        (Equiv.subtypeEquivRight fun i => ?_))))
  · simp only [finSumFinEquiv_apply_left]
    rw [show u (i.castAdd t.length).castSucc = s i.castSucc from RelSeries.smash_castAdd h i,
      show u (i.castAdd t.length).succ = s i.succ from RelSeries.smash_succ_castAdd h i]
  · simp only [finSumFinEquiv_apply_right]
    rw [show u (i.natAdd s.length).castSucc = t i.castSucc from RelSeries.smash_natAdd h i,
      show u (i.natAdd s.length).succ = t i.succ from RelSeries.smash_succ_natAdd h i]

/-- The count is additive along submodules. -/
theorem chainCount_add (N : Submodule R M) (u : CompositionSeries (Submodule R M))
    (hub : u.head = ⊥) (hut : u.last = ⊤) (s : CompositionSeries (Submodule R N))
    (hsb : s.head = ⊥) (hst : s.last = ⊤) (t : CompositionSeries (Submodule R (M ⧸ N)))
    (htb : t.head = ⊥) (htt : t.last = ⊤) :
    chainCount S u = chainCount S s + chainCount S t := by
  let s' := mapSeries N.subtype N.injective_subtype s
  let t' := comapSeries N t
  have hs'b : s'.head = ⊥ := by
    show (s.head).map N.subtype = ⊥
    rw [hsb, Submodule.map_bot]
  have hs't : s'.last = N := by
    show (s.last).map N.subtype = N
    rw [hst, Submodule.map_top, Submodule.range_subtype]
  have ht'b : t'.head = N := by
    show (t.head).comap N.mkQ = N
    rw [htb, Submodule.comap_bot, Submodule.ker_mkQ]
  have ht't : t'.last = ⊤ := by
    show (t.last).comap N.mkQ = ⊤
    rw [htt, Submodule.comap_top]
  rw [chainCount_eq u (s'.smash t' (hs't.trans ht'b.symm))
      (by rw [RelSeries.head_smash, hs'b, hub]) (by rw [RelSeries.last_smash, ht't, hut]),
    chainCount_smash, chainCount_mapSeries, chainCount_comapSeries]

/-- The count is additive on direct sums. -/
theorem chainCount_prod (u : CompositionSeries (Submodule R (M × M')))
    (hub : u.head = ⊥) (hut : u.last = ⊤) (s : CompositionSeries (Submodule R M))
    (hsb : s.head = ⊥) (hst : s.last = ⊤) (t : CompositionSeries (Submodule R M'))
    (htb : t.head = ⊥) (htt : t.last = ⊤) :
    chainCount S u = chainCount S s + chainCount S t := by
  let f := LinearEquiv.ofInjective (LinearMap.inl R M M') LinearMap.inl_injective
  let g : ((M × M') ⧸ LinearMap.range (LinearMap.inl R M M')) ≃ₗ[R] M' :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl R M M')).trans
      ((LinearMap.snd R M M').quotKerEquivOfSurjective LinearMap.snd_surjective)
  rw [chainCount_add _ u hub hut (mapSeries f.toLinearMap f.injective s) ?_ ?_
      (mapSeries g.symm.toLinearMap g.symm.injective t) ?_ ?_,
    chainCount_mapSeries, chainCount_mapSeries]
  · show (s.head).map f.toLinearMap = ⊥
    rw [hsb, Submodule.map_bot]
  · show (s.last).map f.toLinearMap = ⊤
    rw [hst, Submodule.map_top]
    exact LinearEquiv.range f
  · show (t.head).map g.symm.toLinearMap = ⊥
    rw [htb, Submodule.map_bot]
  · show (t.last).map g.symm.toLinearMap = ⊤
    rw [htt, Submodule.map_top]
    exact LinearEquiv.range g.symm

end CompositionMultiplicity
