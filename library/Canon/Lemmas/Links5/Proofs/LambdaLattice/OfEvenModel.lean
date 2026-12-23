import Canon.Lemmas.Links5.Proofs.LambdaLattice.EvenModel
import Canon.Lemmas.Links5.Proofs.LambdaLattice.PartialTrace
import Canon.Lemmas.Links5.Proofs.LambdaLattice.PowerModel
import Mathlib.Data.Nat.EvenOddRec

/-!
# λ-lattices that are associated with an object of a module category
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

/-- Families over the even and over the odd numbers make up a family over all of them. -/
theorem exists_eq_even_odd {P : ℕ → Sort*} (a : ∀ n, P (2 * n)) (b : ∀ n, P (2 * n + 1)) :
    ∃ f : ∀ j, P j, (∀ n, f (2 * n) = a n) ∧ ∀ n, f (2 * n + 1) = b n :=
  ⟨fun j => Nat.evenOddRec (a 0) (fun n _ => a n) (fun n _ => b n) j,
    fun n => Nat.evenOddRec_even _ _ _ rfl n, fun n => Nat.evenOddRec_odd _ _ _ rfl n⟩

section Rows

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u}
  [Category.{v} M] [MonoidalLeftAction C M] {X : M} {conj : M ⥤ C} [conj.LeftLinear C]

/-- The rows of a λ-lattice whose first row consists of the endomorphisms of the alternating
products, from its second row and the passage from a row to the second one after it. -/
theorem alg_eq_image_altTailEnd {φ : ∀ j : ℕ, End (altObj C X conj j) → 𝔄}
    (hφ : ∀ j, Function.Injective (φ j))
    (hmap : ∀ j (f : End (altObj C X conj j)), φ (j + 1) ((altFactor C X conj j).map f) = φ j f)
    (hzero : ∀ j x, x ∈ L.alg 0 j ↔ ∃ f, φ j f = x)
    {r : ∀ m, m ⟶ conj.obj m ⊙ₗ X} {s : ∀ m, conj.obj m ⊙ₗ X ⟶ m} (h : IsSplitPair X conj r s)
    (hone : ∀ k (f : End (altObj C X conj (2 * k + 2))), φ (2 * k + 2) f ∈ L.alg 1 (2 * k + 2) ↔
      conj.obj X ⊴ₗ (f : altObj C X conj (2 * k + 2) ⟶ altObj C X conj (2 * k + 2)) ≫
        altAct (s X) (2 * k + 1) = altAct (s X) (2 * k + 1) ≫ f)
    (hleft : ∀ i k x, x ∈ L.alg (i + 2) (2 * k + 2) ↔ ∃ f : End (altObj C X conj (2 * k)),
      φ (2 * k) f ∈ L.alg i (2 * k) ∧ φ (2 * k + 2) (leftEnd C X conj (2 * k) f) = x)
    (i n : ℕ) : (L.alg i (i + n) : Set 𝔄) = φ (i + n) '' altTailEnd C X conj i n := by
  -- the columns with an even number
  have heven : ∀ i n : ℕ, Even (i + n) →
      (L.alg i (i + n) : Set 𝔄) = φ (i + n) '' altTailEnd C X conj i n := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero =>
      intro n _
      rw [altTailEnd_zero, Set.image_univ]
      exact Set.ext (hzero _)
    | one =>
      intro n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := by
        obtain ⟨m, hm⟩ := hn
        exact ⟨m - 1, by omega⟩
      rw [← endSet_altTail', (extends_altTail' C X conj 1 (2 * k + 1)).image_endSet φ
        (extends_firstTail (2 * k + 1)), endSet_firstTail h, Nat.add_comm 1 (2 * k + 1)]
      ext x
      constructor
      · intro hx
        obtain ⟨f, rfl⟩ := (hzero (2 * k + 2) x).1
          (L.alg_mono _ _ _ _ (Nat.zero_le 1) le_rfl hx)
        exact ⟨f, (hone k f).1 hx, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact (hone k f).2 hf
    | more i ih _ =>
      intro n hn
      have hn' : Even (i + n) := by
        obtain ⟨m, hm⟩ := hn
        exact ⟨m - 1, by omega⟩
      have h1 : ∀ (j : ℕ), Even j → ∀ x, x ∈ L.alg (i + 2) (j + 2) ↔
          ∃ f : End (altObj C X conj j), φ j f ∈ L.alg i j ∧
            φ (j + 2) (leftEnd C X conj j f) = x := by
        rintro j ⟨k, hk⟩ x
        obtain rfl : j = 2 * k := by omega
        exact hleft i k x
      have h2 : ∀ f : End (altObj C X conj (i + n)), φ (i + n) f ∈ L.alg i (i + n) ↔
          f ∈ altTailEnd C X conj i n := by
        intro f
        refine (Set.ext_iff.1 (ih n hn') (φ (i + n) f)).trans ⟨?_, fun hf => ⟨f, hf, rfl⟩⟩
        rintro ⟨g, hg, e⟩
        rwa [← hφ _ e]
      rw [image_altTailEnd_add_two φ i n, Nat.add_right_comm i 2 n]
      ext x
      refine (h1 (i + n) hn' x).trans (exists_congr fun f => ?_)
      rw [h2]
  rcases Nat.even_or_odd (i + n) with hn | hn
  · exact heven i n hn
  · obtain ⟨k, hk⟩ := hn
    have h1 : (L.alg i (i + n + 1) : Set 𝔄) = φ (i + n + 1) '' altTailEnd C X conj i (n + 1) :=
      heven i (n + 1) ⟨k + 1, by omega⟩
    obtain ⟨cup, cap, hc⟩ : ∃ cup cap, IsSplitCup X conj (i + n) cup cap := by
      rw [hk]
      exact h.exists_isSplitCup k
    ext x
    constructor
    · intro hx
      obtain ⟨f, rfl⟩ := (hzero (i + n) x).1 (L.alg_mono _ _ _ _ (Nat.zero_le i) le_rfl hx)
      obtain ⟨g, hg, e⟩ := (Set.ext_iff.1 h1 _).1 (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) hx)
      obtain rfl := hφ (i + n + 1) (e.trans (hmap (i + n) f).symm)
      exact ⟨f, hc.mem_altTailEnd hg, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      refine (mem_alg_iff_mem_alg_succ L ((hzero (i + n) _).2 ⟨f, rfl⟩)).2 ?_
      exact (Set.ext_iff.1 h1 _).2 ⟨_, map_mem_altTailEnd hf, hmap _ f⟩

end Rows

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C}
  [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
  {r : 𝟭 M ⟶ conj ⋙ actionRight C X}

/-- An endomorphism between two projections onto `κ` is its partial trace. -/
theorem comp_partialTrace {D D' : Type*} [Category* D] [Category* D'] {F : D ⥤ D'} {G : D' ⥤ D}
    {Y : D} (κ : Y ⟶ G.obj (F.obj Y)) (κ' : G.obj (F.obj Y) ⟶ Y) (f : F.obj Y ⟶ F.obj Y)
    (hκ : ∀ z : Y ⟶ Y, z ≫ κ = κ ≫ G.map (F.map z)) :
    (κ' ≫ κ) ≫ G.map f ≫ κ' ≫ κ = (κ' ≫ κ) ≫ G.map (F.map (κ ≫ G.map f ≫ κ')) := by
  rw [Category.assoc κ' κ (G.map (F.map (κ ≫ G.map f ≫ κ'))), ← hκ]
  simp only [Category.assoc]

section Trace

variable {φ : ∀ j : ℕ, End (altObj C X conj j) →ₐ[ℂ] 𝔄}
  (hmap : ∀ j (f : End (altObj C X conj j)), φ (j + 1) ((altFactor C X conj j).map f) = φ j f)
  (hzero : ∀ j x, x ∈ L.alg 0 j ↔ ∃ f, φ j f = x)
  (hproj : ∀ j, L.e (j + 1) = φ (j + 2) ((L.modulus : ℂ)⁻¹ •
    (dagger ((altCup rbar r j).app (altObj C X conj j)) ≫
      (altCup rbar r j).app (altObj C X conj j))))

include hmap hzero hproj

omit [conj.LeftLinear C] in
/-- The partial trace over the last factor is the conditional expectation, up to the modulus. -/
theorem map_altPartialTrace (j : ℕ) (f : End (altObj C X conj (j + 1))) :
    φ j (altPartialTrace rbar r j f) = (L.modulus : ℂ) • L.cond 0 j (φ (j + 1) f) := by
  have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  have h1 := L.e_mul_mul_e 0 (j + 1) (by omega) (φ (j + 1) f) ((hzero (j + 1) _).2 ⟨f, rfl⟩)
  have h2 : L.e (j + 1) * φ (j + 1) f * L.e (j + 1) =
      ((L.modulus : ℂ)⁻¹ • φ j (altPartialTrace rbar r j f)) * L.e (j + 1) := by
    have h0 := comp_partialTrace (F := altFactor C X conj j) (G := altFactor C X conj (j + 1))
      (Y := altObj C X conj j) ((altCup rbar r j).app (altObj C X conj j))
      (dagger ((altCup rbar r j).app (altObj C X conj j))) f
      (fun z => (altCup rbar r j).naturality z)
    have h3 : ∀ p x y : End (altObj C X conj (j + 2)), p * x * p = y * p →
        φ (j + 2) p * φ (j + 2) x * φ (j + 2) p = φ (j + 2) y * φ (j + 2) p := by
      intro p x y h
      rw [← map_mul, ← map_mul, ← map_mul, h]
    have h4 := h3 _ _ _ h0
    have h5 : φ (j + 2) ((altFactor C X conj (j + 1)).map f) = φ (j + 1) f := hmap (j + 1) f
    have h6 : φ (j + 2) ((altFactor C X conj (j + 1)).map ((altFactor C X conj j).map
      (altPartialTrace rbar r j f))) = φ j (altPartialTrace rbar r j f) :=
        (hmap (j + 1) _).trans (hmap j _)
    have h7 : L.e (j + 1) = (L.modulus : ℂ)⁻¹ • φ (j + 2) (dagger ((altCup rbar r j).app
      (altObj C X conj j)) ≫ (altCup rbar r j).app (altObj C X conj j)) :=
      (hproj j).trans (map_smul (φ (j + 2)) _ _)
    rw [h7, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, ← h5,
      ← h6]
    exact congrArg (fun t => (L.modulus : ℂ)⁻¹ • (L.modulus : ℂ)⁻¹ • t) h4
  have h3 : (L.cond 0 j (φ (j + 1) f) - (L.modulus : ℂ)⁻¹ • φ j (altPartialTrace rbar r j f)) *
      L.e (j + 1) = 0 := by
    rw [sub_mul, ← h2, h1, Nat.add_sub_cancel, sub_self]
  have h4 := L.eq_zero_of_mul_e_eq_zero (i := 0) (j := j + 1) (by omega) (sub_mem
    (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ j) (L.cond_mem 0 j _)) (SMulMemClass.smul_mem _
      (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ j) ((hzero j _).2 ⟨_, rfl⟩)))) h3
  rw [sub_eq_zero.1 h4, smul_smul, mul_inv_cancel₀ hd, one_smul]

omit [conj.LeftLinear C] in
/-- The categorical trace is the trace of the λ-lattice, up to a power of the modulus. -/
theorem altTrace_eq (hφ : Function.Injective (φ 0)) (j : ℕ) (f : End (altObj C X conj j)) :
    altTrace rbar r j f = ((L.modulus : ℂ) ^ j * L.tr (φ j f)) • 𝟙 (𝟙_ C) := by
  induction j with
  | zero =>
    have h1 : φ 0 f ∈ L.alg 0 0 := (hzero 0 _).2 ⟨f, rfl⟩
    rw [L.alg_eq_bot 0 0 le_rfl] at h1
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 h1
    have h2 : φ 0 f = φ 0 (c • 1) := by
      rw [map_smul, map_one, ← hc, Algebra.algebraMap_eq_smul_one]
    rw [pow_zero, one_mul, ← hc, L.tr_algebraMap]
    exact hφ h2
  | succ j ih =>
    refine (ih (altPartialTrace rbar r j f)).trans ?_
    rw [map_altPartialTrace hmap hzero hproj, map_smul, L.tr_cond, smul_eq_mul, ← mul_assoc,
      ← pow_succ]

end Trace

/-- A λ-lattice with maps from the endomorphisms of the products with an even and with an odd number
of factors is the one associated with `X`. -/
theorem IsEvenModel.isAssociated [ActionLinear ℂ C M] {U : Canon.UnitaryModuleStructure C M}
    (hU : HasDaggers U) (hs : IsStandardSolution C X conj rbar r L.modulus)
    {ψ : ∀ n, End (evenObj C X conj n) →ₐ[ℂ] 𝔄} {ψ' : ∀ n, End (evenObj C X conj n ⊙ₗ X) →ₐ[ℂ] 𝔄}
    (h : IsEvenModel L (fun c => rbar.app c) (fun m => r.app m) ψ ψ') :
    L.IsAssociated X conj rbar r := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_eq_even_odd (P := fun j => End (altObj C X conj j) →ₐ[ℂ] 𝔄)
    (fun n => (ψ n).comp (evenEquiv rbar r n).symm.toAlgHom)
    (fun n => (ψ' n).comp (oddEquiv rbar r n).symm.toAlgHom)
  have hinj : ∀ j, Function.Injective (φ j) := by
    intro j
    obtain ⟨n, rfl | rfl⟩ := j.even_or_odd'
    · rw [hφ]
      exact (h.injective n).comp (evenEquiv rbar r n).symm.injective
    · rw [hφ']
      exact (h.injective' n).comp (oddEquiv rbar r n).symm.injective
  have he : ∀ n f, φ (2 * n) (evenEquiv rbar r n f) = ψ n f := by
    intro n f
    rw [hφ]
    exact congrArg (ψ n) ((evenEquiv rbar r n).symm_apply_apply f)
  have ho : ∀ n f, φ (2 * n + 1) (oddEquiv rbar r n f) = ψ' n f := by
    intro n f
    rw [hφ']
    exact congrArg (ψ' n) ((oddEquiv rbar r n).symm_apply_apply f)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h0
    have h1 : ψ 0 1 = ψ 0 0 := congrArg (ψ 0) h0
    rw [map_one, map_zero] at h1
    exact LambdaLattice.one_ne_zero_of_lambdaLattice L h1
  have hmap : ∀ j (f : End (altObj C X conj j)),
      φ (j + 1) ((altFactor C X conj j).map f) = φ j f := by
    intro j f
    obtain ⟨n, rfl | rfl⟩ := j.even_or_odd'
    · obtain ⟨f, rfl⟩ := (evenEquiv rbar r n).surjective f
      rw [he, ← h.map_action, ← ho, oddEquiv_action]
      rfl
    · obtain ⟨f, rfl⟩ := (oddEquiv rbar r n).surjective f
      rw [ho, ← h.map_conj, ← he, evenEquiv_map]
      rfl
  have hzero : ∀ j x, x ∈ L.alg 0 j ↔ ∃ f, φ j f = x := by
    intro j x
    obtain ⟨n, rfl | rfl⟩ := j.even_or_odd'
    · refine (h.mem_alg_zero n x).trans ⟨fun ⟨f, hf⟩ => ⟨_, (he n f).trans hf⟩, ?_⟩
      rintro ⟨f, hf⟩
      obtain ⟨f, rfl⟩ := (evenEquiv rbar r n).surjective f
      exact ⟨f, (he n f).symm.trans hf⟩
    · refine (h.mem_alg_zero' n x).trans ⟨fun ⟨f, hf⟩ => ⟨_, (ho n f).trans hf⟩, ?_⟩
      rintro ⟨f, hf⟩
      obtain ⟨f, rfl⟩ := (oddEquiv rbar r n).surjective f
      exact ⟨f, (ho n f).symm.trans hf⟩
  have hproj : ∀ j, L.e (j + 1) = φ (j + 2) ((L.modulus : ℂ)⁻¹ •
      (dagger ((altCup rbar r j).app (altObj C X conj j)) ≫
        (altCup rbar r j).app (altObj C X conj j))) := by
    intro j
    refine Eq.trans ?_ (map_smul (φ (j + 2)) _ _).symm
    obtain ⟨n, rfl | rfl⟩ := j.even_or_odd'
    · rw [h.e_odd, ← he, evenEquiv_cup]
      rfl
    · rw [h.e_even, ← ho, oddEquiv_cup]
      rfl
  refine ⟨hs, φ, hinj, ?_, hmap, ?_, altTrace_eq hmap hzero hproj (hinj 0), hproj⟩
  · intro j f
    obtain ⟨n, rfl | rfl⟩ := j.even_or_odd'
    · obtain ⟨f, rfl⟩ := (evenEquiv rbar r n).surjective f
      rw [← evenEquiv_dagger, he, he, h.map_dagger]
    · obtain ⟨f, rfl⟩ := (oddEquiv rbar r n).surjective f
      rw [← oddEquiv_dagger, ho, ho, h.map_dagger']
  · refine alg_eq_image_altTailEnd hinj hmap hzero
      ((isSolution hs h1).isSplitPair hU L.modulus_pos.ne') (fun k f => ?_) (fun i k x => ?_)
    · obtain ⟨f, rfl⟩ := (evenEquiv rbar r (k + 1)).surjective f
      refine Iff.trans ?_ ((h.mem_alg_one k f).trans
        (evenEquiv_act rbar r (dagger (r.app X)) k f).symm)
      exact iff_of_eq (congrArg (· ∈ L.alg 1 (2 * k + 2)) (he (k + 1) f))
    · refine (h.mem_alg_add_two i k x).trans ⟨?_, ?_⟩
      · rintro ⟨f, hf, hx⟩
        refine ⟨evenEquiv rbar r k f, by rwa [he], Eq.trans ?_ hx⟩
        exact (congrArg (φ (2 * k + 2)) (evenEquiv_left rbar r k f)).symm.trans (he (k + 1) _)
      · rintro ⟨f, hf, hx⟩
        obtain ⟨f, rfl⟩ := (evenEquiv rbar r k).surjective f
        refine ⟨f, by rwa [he] at hf, Eq.trans ?_ hx⟩
        exact (he (k + 1) _).symm.trans (congrArg (φ (2 * k + 2)) (evenEquiv_left rbar r k f))

end Links5
