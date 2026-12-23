/-
Without a coincidence of words the multiplicities of the unit are least.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.Chain

/-!
# The count of unit objects without a coincidence

The multiplicity of the unit in `((1 + τ) (1 + g)) ^ n` is computed by `WordData.boxCount`.  If no
two alternating words coincide, the words are the whole basis and the basis maps to the
nonnegative vectors of any other word data, compatibly with the two actions.  So the count of the
free data is the least one.

## Main definitions

* `FarTopology.Subfactor.WordData.boxCount`: the multiplicity of the unit.

## Main results

* `FarTopology.Subfactor.WordData.bijective_words`: without a coincidence the words are the basis.
* `FarTopology.Subfactor.WordData.boxCount_le`: the count of free data is the least.
-/

open scoped goldenRatio

namespace FarTopology.Subfactor

namespace WordData

variable {I I' : Type*} (W : WordData I) (W' : WordData I')

/-- The action of `g` on nonnegative vectors. -/
noncomputable def gVec : (I →₀ ℕ) →+ (I →₀ ℕ) :=
  Finsupp.mapDomain.addMonoidHom W.G

/-- The action of `τ` on nonnegative vectors. -/
noncomputable def tauVec : (I →₀ ℕ) →+ (I →₀ ℕ) :=
  Finsupp.liftAddHom fun x => multiplesHom _ (W.T x)

/-- The multiplicity of the unit in the `n`th power of `(1 + τ) (1 + g)`. -/
noncomputable def boxCount (n : ℕ) : ℕ :=
  (((fun v => v + W.tauVec v) ∘ fun v => v + W.gVec v)^[n] (Finsupp.single W.e 1)) W.e

/-- The action of `g` on a basis vector. -/
theorem gVec_single (x : I) (c : ℕ) : W.gVec (Finsupp.single x c) = Finsupp.single (W.G x) c :=
  Finsupp.mapDomain_single

/-- The action of `τ` on a multiple of a basis vector. -/
theorem tauVec_single (x : I) (c : ℕ) : W.tauVec (Finsupp.single x c) = c • W.T x := by
  rw [tauVec, Finsupp.liftAddHom_apply_single, multiplesHom_apply]

/-- The action of `g` is an involution. -/
theorem gVec_gVec (v : I →₀ ℕ) : W.gVec (W.gVec v) = v := by
  refine DFunLike.congr_fun (f := W.gVec.comp W.gVec) (g := AddMonoidHom.id _) ?_ v
  exact Finsupp.addHom_ext fun x c => by simp [gVec_single, W.G_G]

/-- Acting twice with `τ` adds the vector to its image. -/
theorem tauVec_tauVec (v : I →₀ ℕ) : W.tauVec (W.tauVec v) = v + W.tauVec v := by
  refine DFunLike.congr_fun (f := W.tauVec.comp W.tauVec) (g := AddMonoidHom.id _ + W.tauVec) ?_ v
  refine Finsupp.addHom_ext fun x c => ?_
  have h : W.tauVec (W.T x) = (W.T x).sum fun y d => d • W.T y := by
    rw [tauVec, Finsupp.liftAddHom_apply]
    rfl
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.id_apply, tauVec_single,
    map_nsmul, h, W.T_T, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The product with `g` on the right commutes with `τ` on the left. -/
theorem T_Rg_eq (x : I) : W.T (W.Rg x) = (W.T x).mapDomain W.Rg := by
  ext y
  rw [← W.Rg_Rg y, W.T_Rg,
    Finsupp.mapDomain_apply (Function.Involutive.injective W.Rg_Rg)]

/-- The action of `g` commutes with the product with `g` on the right. -/
theorem gVec_mapDomain_Rg (v : I →₀ ℕ) :
    W.gVec (v.mapDomain W.Rg) = (W.gVec v).mapDomain W.Rg := by
  refine DFunLike.congr_fun (f := W.gVec.comp (Finsupp.mapDomain.addMonoidHom W.Rg))
    (g := (Finsupp.mapDomain.addMonoidHom W.Rg).comp W.gVec) ?_ v
  exact Finsupp.addHom_ext fun x c => by simp [gVec_single, W.G_Rg]

/-- The action of `τ` commutes with the product with `g` on the right. -/
theorem tauVec_mapDomain_Rg (v : I →₀ ℕ) :
    W.tauVec (v.mapDomain W.Rg) = (W.tauVec v).mapDomain W.Rg := by
  refine DFunLike.congr_fun (f := W.tauVec.comp (Finsupp.mapDomain.addMonoidHom W.Rg))
    (g := (Finsupp.mapDomain.addMonoidHom W.Rg).comp W.tauVec) ?_ v
  exact Finsupp.addHom_ext fun x c => by
    simp [tauVec_single, W.T_Rg_eq, Finsupp.mapDomain_smul]

/-- The alternating product of length `l` that ends in `τ`, as a nonnegative vector. -/
noncomputable def wordVec : ℕ → (I →₀ ℕ)
  | 0 => Finsupp.single W.e 1
  | l + 1 => if Even l then W.tauVec (wordVec l) else W.gVec (wordVec l)

/-- A word of odd length is `τ` applied to the one before it. -/
theorem wordVec_odd (m : ℕ) : W.wordVec (2 * m + 1) = W.tauVec (W.wordVec (2 * m)) := by
  rw [wordVec, if_pos (by simp)]

/-- A word of positive even length is `g` applied to the one before it. -/
theorem wordVec_even (m : ℕ) : W.wordVec (2 * m + 2) = W.gVec (W.wordVec (2 * m + 1)) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, wordVec, if_neg (by simp)]

/-- **The words of data without a coincidence are the basis.** -/
theorem bijective_words (hW : ∀ k, W.NoCoincidence k) :
    Function.Bijective (Sum.elim W.a fun l => W.b (l + 1)) := by
  have hlow : ∀ m, ¬ W.IsHigh (W.a (2 * m)) := fun m => (W.step (hW (m + 1)) m (by omega)).1
  have hb : ∀ l, W.b (l + 1) = W.Rg (W.a l) := fun l => by rw [b]
  have hd : ∀ l, W.d (W.a l) = φ ^ ((l + 1) / 2) := by
    intro l
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · rw [show (2 * m + 1) / 2 = m by omega]
      exact (W.step (hW (m + 1)) m (by omega)).2.1
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
      exact (W.step (hW (m + 1)) m (by omega)).2.2.2.1
  have hhigh : ∀ l, W.IsHigh (W.a l) ↔ Odd l := by
    intro l
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · simp [hlow m]
    · simp [W.a_odd, (W.T_of_low (hlow m)).2.1]
  have hinj : ∀ l l', W.d (W.a l) = W.d (W.a l') →
      (W.IsHigh (W.a l) ↔ W.IsHigh (W.a l')) → l = l' := by
    intro l l' hdd hh
    rw [hd, hd] at hdd
    have he := pow_right_injective₀ Real.goldenRatio_pos Real.one_lt_goldenRatio.ne' hdd
    rw [hhigh, hhigh, Nat.odd_iff, Nat.odd_iff] at hh
    omega
  have hne : ∀ l l', W.a l ≠ W.b (l' + 1) := by
    intro l l' h
    obtain rfl : l = l' := hinj l l' (by rw [h, hb, W.d_Rg]) (by rw [h, hb, W.isHigh_Rg])
    exact W.a_ne_b_succ (hW (l + 1)) l (by omega) h
  refine ⟨?_, fun x => ?_⟩
  · rintro (l | l) (l' | l') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [hinj l l' (by rw [h]) (by rw [h])]
    · exact absurd h (hne l l')
    · exact absurd h.symm (hne l' l)
    · rw [hb, hb] at h
      have h' := Function.Involutive.injective W.Rg_Rg h
      rw [hinj l l' (by rw [h']) (by rw [h'])]
  · let S : Set I := Set.range (Sum.elim W.a fun l => W.b (l + 1))
    have ha : ∀ l, W.a l ∈ S := fun l => ⟨Sum.inl l, rfl⟩
    have hR : ∀ y ∈ S, W.Rg y ∈ S := by
      rintro y ⟨l | l, rfl⟩
      · exact ⟨Sum.inr l, by simp [hb]⟩
      · exact ⟨Sum.inl l, by simp [hb, W.Rg_Rg]⟩
    have hG : ∀ y ∈ S, W.G y ∈ S := by
      have hGa : ∀ l, W.G (W.a l) ∈ S := by
        intro l
        rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
        · rcases m with _ | m
          · exact ⟨Sum.inr 0, by simp [a, b, W.Rg_e]⟩
          · rw [show 2 * (m + 1) = 2 * m + 2 from rfl, W.G_a]
            exact ha _
        · rw [← W.a_even]
          exact ha _
      rintro y ⟨l | l, rfl⟩
      · exact hGa l
      · simpa only [Sum.elim_inr, hb, W.G_Rg] using hR _ (hGa l)
    have hT : ∀ y ∈ S, ∀ z, W.T y z ≠ 0 → z ∈ S := by
      have hTa : ∀ l z, W.T (W.a l) z ≠ 0 → z ∈ S := by
        intro l z hz
        rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
        · rw [(W.T_of_low (hlow m)).1, ← W.a_odd] at hz
          rw [Finsupp.single_apply_ne_zero] at hz
          exact hz.1 ▸ ha _
        · rw [W.a_odd, (W.T_of_low (hlow m)).2.2, ← W.a_odd] at hz
          by_contra hzS
          refine hz ?_
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by rintro rfl; exact hzS (ha _)),
            Finsupp.single_eq_of_ne (by rintro rfl; exact hzS (ha _)), add_zero]
      rintro y ⟨l | l, rfl⟩ z hz
      · exact hTa l z hz
      · have hz' : W.T (W.a l) (W.Rg z) ≠ 0 := by
          rwa [← W.T_Rg, W.Rg_Rg, ← hb]
        simpa [W.Rg_Rg] using hR _ (hTa l _ hz')
    exact (Set.eq_univ_iff_forall.1 (W.generated S (ha 0) hG hT) x : x ∈ S)

/-- Data without a coincidence map to the nonnegative vectors of any data, sending the unit to
the unit and commuting with both actions. -/
theorem exists_comparison (hW : ∀ k, W.NoCoincidence k) :
    ∃ π : (I →₀ ℕ) →+ (I' →₀ ℕ), π (Finsupp.single W.e 1) = Finsupp.single W'.e 1 ∧
      (∀ v, π (W.gVec v) = W'.gVec (π v)) ∧ ∀ v, π (W.tauVec v) = W'.tauVec (π v) := by
  let E := Equiv.ofBijective _ (W.bijective_words hW)
  let f : I → (I' →₀ ℕ) := fun x =>
    Sum.elim W'.wordVec (fun l => (W'.wordVec l).mapDomain W'.Rg) (E.symm x)
  have hfa : ∀ l, f (W.a l) = W'.wordVec l := fun l => by
    simp [f, show W.a l = E (Sum.inl l) from rfl]
  have hfb : ∀ l, f (W.Rg (W.a l)) = (W'.wordVec l).mapDomain W'.Rg := fun l => by
    rw [show W.Rg (W.a l) = E (Sum.inr l) by simp [E, b]]
    simp [f]
  have hfR : ∀ x, f (W.Rg x) = (f x).mapDomain W'.Rg := by
    intro x
    obtain ⟨l | l, rfl⟩ := E.surjective x
    · rw [show E (Sum.inl l) = W.a l from rfl, hfa, hfb]
    · rw [show E (Sum.inr l) = W.Rg (W.a l) by simp [E, b], W.Rg_Rg, hfa, hfb,
        ← Finsupp.mapDomain_comp, show W'.Rg ∘ W'.Rg = id from funext W'.Rg_Rg,
        Finsupp.mapDomain_id]
  let π : (I →₀ ℕ) →+ (I' →₀ ℕ) := Finsupp.liftAddHom fun x => multiplesHom _ (f x)
  have hπ : ∀ x c, π (Finsupp.single x c) = c • f x := fun x c => by simp [π]
  have hπR : ∀ v : I →₀ ℕ, π (v.mapDomain W.Rg) = (π v).mapDomain W'.Rg := by
    intro v
    refine DFunLike.congr_fun (f := π.comp (Finsupp.mapDomain.addMonoidHom W.Rg))
      (g := (Finsupp.mapDomain.addMonoidHom W'.Rg).comp π) ?_ v
    exact Finsupp.addHom_ext fun x c => by simp [hπ, hfR, Finsupp.mapDomain_smul]
  have hGa : ∀ l, f (W.G (W.a l)) = W'.gVec (W'.wordVec l) := by
    intro l
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · rw [show W.G (W.a (2 * 0)) = W.Rg (W.a 0) by simp [a, W.Rg_e], hfb]
        simp [wordVec, gVec_single, W'.Rg_e]
      · rw [show 2 * (m + 1) = 2 * m + 2 from rfl, W.G_a, hfa, wordVec_even, gVec_gVec]
    · rw [← W.a_even, hfa, wordVec_even]
  have hlow : ∀ m, ¬ W.IsHigh (W.a (2 * m)) := fun m => (W.step (hW (m + 1)) m (by omega)).1
  have hTa : ∀ l, π (W.T (W.a l)) = W'.tauVec (W'.wordVec l) := by
    intro l
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · rw [(W.T_of_low (hlow m)).1, ← W.a_odd, hπ, one_smul, hfa, wordVec_odd]
    · rw [W.a_odd, (W.T_of_low (hlow m)).2.2, ← W.a_odd, map_add, hπ, hπ, one_smul, one_smul,
        hfa, hfa, wordVec_odd, tauVec_tauVec]
  refine ⟨π, ?_, fun v => ?_, fun v => ?_⟩
  · rw [hπ, one_smul, show W.e = W.a 0 by simp [a], hfa, wordVec]
  · refine DFunLike.congr_fun (f := π.comp W.gVec) (g := W'.gVec.comp π) ?_ v
    refine Finsupp.addHom_ext fun x c => ?_
    obtain ⟨l | l, rfl⟩ := E.surjective x
    · simp [E, gVec_single, hπ, hGa, hfa]
    · simp only [AddMonoidHom.comp_apply, gVec_single, hπ, map_nsmul,
        show E (Sum.inr l) = W.Rg (W.a l) by simp [E, b], W.G_Rg, hfR, hGa,
        gVec_mapDomain_Rg]
      simp [hfa]
  · refine DFunLike.congr_fun (f := π.comp W.tauVec) (g := W'.tauVec.comp π) ?_ v
    refine Finsupp.addHom_ext fun x c => ?_
    obtain ⟨l | l, rfl⟩ := E.surjective x
    · simp [E, tauVec_single, hπ, hTa, hfa]
    · simp only [AddMonoidHom.comp_apply, tauVec_single, hπ, map_nsmul,
        show E (Sum.inr l) = W.Rg (W.a l) by simp [E, b], W.T_Rg_eq, hπR, hTa, hfb,
        tauVec_mapDomain_Rg]

/-- **The least count.** The multiplicities of the unit of data without a coincidence are at most
those of any data. -/
theorem boxCount_le (hW : ∀ k, W.NoCoincidence k) (n : ℕ) : W.boxCount n ≤ W'.boxCount n := by
  obtain ⟨π, he, hg, hτ⟩ := W.exists_comparison W' hW
  let S := fun v : I →₀ ℕ => v + W.gVec v + W.tauVec (v + W.gVec v)
  let S' := fun v : I' →₀ ℕ => v + W'.gVec v + W'.tauVec (v + W'.gVec v)
  have hS : ∀ v, π (S v) = S' (π v) := fun v => by simp only [S, S', map_add, hg, hτ]
  have hn : π (S^[n] (Finsupp.single W.e 1)) = S'^[n] (Finsupp.single W'.e 1) := by
    rw [Function.Semiconj.iterate_right (f := π) hS n, he]
  change (S^[n] (Finsupp.single W.e 1)) W.e ≤ (S'^[n] (Finsupp.single W'.e 1)) W'.e
  rw [← hn]
  generalize S^[n] (Finsupp.single W.e 1) = v
  calc v W.e = π (Finsupp.single W.e (v W.e)) W'.e := by
        rw [← Finsupp.smul_single_one, map_nsmul, he]
        simp
    _ ≤ π v W'.e := by
        conv_rhs => rw [← Finsupp.single_add_erase W.e v, map_add, Finsupp.add_apply]
        exact Nat.le_add_right _ _

end WordData

end FarTopology.Subfactor
