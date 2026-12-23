import Canon.Other.Proofs.Lemmas.Algebra.IrreducibleSurjective
import Canon.Other.Proofs.Lemmas.Algebra.Center.PrimeRing
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# A generic basis of a prime ring finite over its centre

Over the fraction field of its centre such a ring becomes central simple. Clearing denominators
gives finitely many elements spanning it up to one nonzero central factor, together with
two-sided combinations that separate them.
-/

open TensorProduct MulOpposite

namespace Canon

open Module (End)

section Algebra

variable {K B : Type*} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B] [IsPrimeRing B]

variable (K) in
include K in
/-- A finite-dimensional prime algebra has no two-sided ideals other than `0` and the whole. -/
theorem eq_bot_or_eq_top_of_isTwoSided (I : Ideal B) [I.IsTwoSided] : I = ⊥ ∨ I = ⊤ := by
  have : IsArtinianRing B := isArtinian_of_tower K inferInstance
  have hJ : Ring.jacobson B = ⊥ := by
    by_contra hne
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
    rw [Ideal.jacobson_bot] at hn
    induction n with
    | zero => simp [Submodule.pow_zero] at hn
    | succ n ih =>
      refine ih ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine (IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_eq_zero fun r => ?_).resolve_right hy0
      have : x * (r * y) ∈ Ring.jacobson B ^ n * Ring.jacobson B :=
        Submodule.mul_mem_mul hx (Ideal.mul_mem_left _ r hy)
      rw [← Submodule.pow_succ, hn] at this
      simpa [mul_assoc] using this
  have : IsSemisimpleRing B := IsArtinianRing.isSemisimpleRing_iff_jacobson.2 hJ
  obtain ⟨J, hIJ⟩ := exists_isCompl I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  refine Or.inr ?_
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hJ0 : J = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy =>
    (IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_eq_zero fun r =>
      (Submodule.disjoint_def.1 hIJ.disjoint) _
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hx))
        (Ideal.mul_mem_left _ (x * r) hy)).resolve_left hx0
  simpa [hJ0] using hIJ.sup_eq_top

/-- A finite-dimensional prime algebra whose centre is the field is spanned, as an algebra of
linear maps of itself, by left and right multiplications. -/
theorem mulLeftRight_surjective (hcent : ∀ z : B, (∀ b, b * z = z * b) → ∃ c : K, z = c • 1) :
    Function.Surjective (AlgHom.mulLeftRight K B) := by
  refine surjective_of_commute_scalar
    { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩
      eq_bot_or_eq_top := fun W => ?_ } fun f hf => ?_
  · have h1 : (1 : B) ∈ (⊤ : Submodule K B) := Submodule.mem_top
    rw [← show (⊥ : Submodule K B) = ⊤ from congrArg Subrepresentation.toSubmodule h] at h1
    exact one_ne_zero ((Submodule.mem_bot K).1 h1)
  · let I : Ideal B :=
      { carrier := W.toSubmodule
        add_mem' := W.toSubmodule.add_mem
        zero_mem' := W.toSubmodule.zero_mem
        smul_mem' := fun b x hx => by
          simpa using W.apply_mem_toSubmodule (b ⊗ₜ[K] op 1) hx }
    have : I.IsTwoSided := ⟨fun b hx => by
      simpa [I] using W.apply_mem_toSubmodule ((1 : B) ⊗ₜ[K] op b) hx⟩
    rcases eq_bot_or_eq_top_of_isTwoSided K I with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (SetLike.ext' (congrArg (fun J : Ideal B => (J : Set B)) h :)))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (SetLike.ext' (congrArg (fun J : Ideal B => (J : Set B)) h :)))
  · have hl : ∀ b x, f (b * x) = b * f x := fun b x => by
      simpa using LinearMap.congr_fun (hf (b ⊗ₜ op 1)) x
    have hr : ∀ b x, f (x * b) = f x * b := fun b x => by
      simpa using LinearMap.congr_fun (hf (1 ⊗ₜ op b)) x
    obtain ⟨c, hc⟩ := hcent (f 1) fun b => by rw [← hl b 1, ← hr b 1, mul_one, one_mul]
    refine ⟨c, LinearMap.ext fun x => ?_⟩
    have := hl x 1
    simpa [hc] using this

end Algebra

section Center

variable {A : Type*} [Ring A] [IsPrimeRing A]

theorem sum_map_smul {R M X : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (r : R)
    (f : X → M) (l : List X) : (l.map fun x => r • f x).sum = r • (l.map f).sum := by
  induction l <;> simp_all [smul_add]

/-- A prime ring that is finite over its centre has finitely many elements, as many as its rank,
spanning it up to a nonzero central factor `c`, such that for all `i`, `j` some sum of maps
`x ↦ u * x * w` sends the `i`-th to `c` times the `j`-th and the others to zero. -/
theorem exists_generic_basis [Module.Finite (Subring.center A) A] :
    ∃ (d : ℕ) (c : Subring.center A) (b : Fin d → A), 0 < d ∧ rankOverCenter A = d ∧ c ≠ 0 ∧
      (∀ a, c • a ∈ Submodule.span (Subring.center A) (Set.range b)) ∧
      ∀ i j, ∃ L : List (A × A),
        ∀ p, (L.map fun q => q.1 * b p * q.2).sum = if p = i then c • b j else 0 := by
  classical
  let ι := TensorProduct.mk (Subring.center A) (FractionRing (Subring.center A)) A 1
  have hι : Function.Injective ι := fun a a' h => by
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors (Subring.center A)) ι).1 h
    exact smul_right_injective A (nonZeroDivisors.ne_zero s.2) hs
  have hmul : ∀ a a', ι (a * a') = ι a * ι a' := fun a a' => by simp [ι]
  have hne : ∀ s : nonZeroDivisors (Subring.center A), (s : Subring.center A) ≠ 0 := fun s =>
    nonZeroDivisors.ne_zero s.2
  have hsurj := fun y => IsLocalizedModule.surj (nonZeroDivisors (Subring.center A)) ι y
  have hinj := fun s => IsLocalizedModule.smul_injective ι
    (S := nonZeroDivisors (Subring.center A)) s
  have : Nontrivial (FractionRing (Subring.center A) ⊗[Subring.center A] A) :=
    hι.nontrivial
  have : IsPrimeRing (FractionRing (Subring.center A) ⊗[Subring.center A] A) := ⟨fun {x y} h => by
    obtain ⟨⟨a, s⟩, ha⟩ := hsurj x
    obtain ⟨⟨a', t⟩, ha'⟩ := hsurj y
    rcases IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_eq_zero (a := a) (b := a') fun r => hι (by
      rw [map_zero, hmul, hmul, ← ha, ← ha']
      simp only [Submonoid.smul_def, smul_mul_assoc, mul_smul_comm, h, smul_zero]) with ha0 | ha0
    · exact Or.inl (hinj s (by simpa [ha0] using ha))
    · exact Or.inr (hinj t (by simpa [ha0] using ha'))⟩
  have hcent : ∀ z : FractionRing (Subring.center A) ⊗[Subring.center A] A, (∀ b, b * z = z * b) →
      ∃ q : FractionRing (Subring.center A), z = q • 1 := by
    intro z hz
    obtain ⟨⟨a, s⟩, ha⟩ := hsurj z
    have hac : a ∈ Subring.center A := Subring.mem_center_iff.2 fun g => hι (by
      rw [hmul, hmul, ← ha]
      simp only [Submonoid.smul_def, smul_mul_assoc, mul_smul_comm, hz (ι g)])
    refine ⟨IsLocalization.mk' _ (⟨a, hac⟩ : Subring.center A) s, hinj s ?_⟩
    simp only [ha, Submonoid.smul_def, ← smul_assoc, IsLocalization.smul_mk'_self]
    rw [algebraMap_smul]
    change ι a = (⟨a, hac⟩ : Subring.center A) • ι 1
    rw [← map_smul, Subring.smul_def, smul_eq_mul, mul_one]
  have hspan : ⊤ ≤ Submodule.span (FractionRing (Subring.center A)) (Set.range ι) := fun y _ => by
      obtain ⟨⟨a, s⟩, ha⟩ := hsurj y
      have : y = IsLocalization.mk' (FractionRing (Subring.center A)) 1 s • ι a := by
        rw [← ha, Submonoid.smul_def, ← algebraMap_smul (FractionRing (Subring.center A))
          (s : Subring.center A) y, smul_smul, IsLocalization.mk'_spec, map_one, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let bas := Module.Basis.ofSpan hspan
  have hbas : ∀ x, ∃ a, ι a = bas x := fun x => Module.Basis.ofSpan_subset hspan ⟨x, rfl⟩
  let e := (Module.finBasis (FractionRing (Subring.center A))
    (FractionRing (Subring.center A) ⊗[Subring.center A] A)).indexEquiv bas
  let bas' := bas.reindex e.symm
  choose b hb using fun p => hbas (e p)
  have hb' : ∀ p, ι (b p) = bas' p := fun p => by simp [bas', hb]
  have key : ∀ t, ∃ (s : Subring.center A) (L : List (A × A)), s ≠ 0 ∧
      ∀ x, ι (L.map fun q => q.1 * x * q.2).sum =
        s • AlgHom.mulLeftRight (FractionRing (Subring.center A))
          (FractionRing (Subring.center A) ⊗[Subring.center A] A) t (ι x) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨1, [], one_ne_zero, by simp⟩
    | tmul y w =>
      obtain ⟨⟨u, s⟩, hu⟩ := hsurj y
      obtain ⟨⟨u', s'⟩, hu'⟩ := hsurj w.unop
      refine ⟨s * s', [(u, u')], mul_ne_zero (hne s) (hne s'), fun x => ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmul, ← hu,
        ← hu', Submonoid.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul,
        AlgHom.mulLeftRight_apply]
      rw [mul_comm (s' : Subring.center A) s]
    | add t t' ih ih' =>
      obtain ⟨s, L, hs, hL⟩ := ih
      obtain ⟨s', L', hs', hL'⟩ := ih'
      refine ⟨s * s', L.map (fun q => (s' • q.1, q.2)) ++ L'.map (fun q => (s • q.1, q.2)),
        mul_ne_zero hs hs', fun x => ?_⟩
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, smul_mul_assoc,
        sum_map_smul, map_add, map_smul, LinearMap.add_apply, smul_add, hL, hL', smul_smul]
      rw [mul_comm s' s]
  have hij : ∀ i j, ∃ (s : Subring.center A) (L : List (A × A)), s ≠ 0 ∧
      ∀ p, (L.map fun q => q.1 * b p * q.2).sum = if p = i then s • b j else 0 := by
    intro i j
    obtain ⟨t, ht⟩ := mulLeftRight_surjective hcent
      (bas'.constr (FractionRing (Subring.center A)) fun p => if p = i then ι (b j) else 0)
    obtain ⟨s, L, hs, hL⟩ := key t
    refine ⟨s, L, hs, fun p => hι ?_⟩
    rw [hL, ht, hb' p, Module.Basis.constr_basis]
    split_ifs <;> simp [hb']
  choose s L hs hL using hij
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := Subring.center A) (M := A)
  have hden : ∀ g : A, ∃ t : Subring.center A, t ≠ 0 ∧
      t • g ∈ Submodule.span (Subring.center A) (Set.range b) := by
    intro g
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (Subring.center A)) fun p => bas'.repr (ι g) p
    choose z hz using ht
    refine ⟨t, hne t, ?_⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨z, hι ?_⟩
    rw [map_sum, map_smul, ← bas'.sum_repr (ι g), Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, ← algebraMap_smul (FractionRing (Subring.center A)) (z p), hz, hb']
    exact smul_assoc _ _ _
  choose t ht hts using hden
  refine ⟨_, (∏ g ∈ G, t g) * ∏ i, ∏ j, s i j, b, Module.finrank_pos,
    (Module.finrank_eq_rank _ _).symm, mul_ne_zero ?_ ?_, fun a => ?_, fun i j => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun g _ => ht g
  · exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => hs i j
  · rw [mul_comm, mul_smul]
    refine Submodule.smul_mem _ _ ?_
    have ha : a ∈ Submodule.span (Subring.center A) (G : Set A) := by
      rw [hG]; exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem g hg =>
      rw [← Finset.prod_erase_mul _ _ hg, mul_smul]
      exact Submodule.smul_mem _ _ (hts g)
    | zero => simp
    | add _ _ _ _ h h' => rw [smul_add]; exact Submodule.add_mem _ h h'
    | smul r _ _ h => rw [smul_comm]; exact Submodule.smul_mem _ r h
  · obtain ⟨r, hr⟩ : s i j ∣ (∏ g ∈ G, t g) * ∏ i, ∏ j, s i j :=
      (((Finset.dvd_prod_of_mem (fun j => s i j) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, s i j) (Finset.mem_univ i)))).mul_left _
    refine ⟨(L i j).map fun q => (r • q.1, q.2), fun p => ?_⟩
    simp only [List.map_map, Function.comp_def, smul_mul_assoc, sum_map_smul, hL, hr]
    split_ifs
    · rw [← mul_smul, mul_comm r]
    · simp

end Center

end Canon
