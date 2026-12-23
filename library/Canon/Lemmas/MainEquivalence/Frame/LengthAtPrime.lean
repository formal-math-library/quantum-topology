import Mathlib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Lengths of modules at a prime

The length of the localisation of a module at a prime is additive. Two linear maps `p` and `q` from
one module have images whose lengths differ from those of the smaller submodules `p (ker q)` and
`q (ker p)` by the same number.

## Main results

* `Module.lengthAt_eq_add_of_exact`
* `Module.exists_lengthAt_range_eq_add`
-/

noncomputable section

open Function

namespace Module

variable {S : Type*} [CommRing S] (θ : Ideal S) [θ.IsPrime]
  {P M N K : Type*} [AddCommGroup P] [Module S P] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup K] [Module S K]

variable (M) in
/-- The length of a module at a prime. -/
abbrev lengthAt : ℕ∞ :=
  Module.length (Localization.AtPrime θ) (LocalizedModule.AtPrime θ M)

/-- **Exact sequences**: lengths at a prime are additive. -/
theorem lengthAt_eq_add_of_exact (f : M →ₗ[S] N) (g : N →ₗ[S] K) (hf : Injective f)
    (hg : Surjective g) (h : Exact f g) : lengthAt θ N = lengthAt θ M + lengthAt θ K :=
  Module.length_eq_add_of_exact (LocalizedModule.map θ.primeCompl f)
    (LocalizedModule.map θ.primeCompl g) (LocalizedModule.map_injective _ _ hf)
    (LocalizedModule.map_surjective _ _ hg) (LocalizedModule.map_exact _ _ _ h)

/-- **Elements killed outside a prime**: then the length at the prime is zero. -/
theorem lengthAt_eq_zero (h : ∀ x : M, ∃ s ∉ θ, s • x = 0) : lengthAt θ M = 0 := by
  rw [Module.length_eq_zero_iff]
  refine subsingleton_of_forall_eq 0 fun y => ?_
  induction y using LocalizedModule.induction_on with
  | h x t =>
    obtain ⟨s, hs, hx⟩ := h x
    rw [← LocalizedModule.zero_mk t, LocalizedModule.mk_eq]
    exact ⟨⟨s, hs⟩, by rw [smul_zero, smul_zero, Submonoid.smul_def, Submonoid.smul_def,
      smul_comm, hx, smul_zero]⟩

/-- **Submodules**: the length of a submodule and of the quotient. -/
theorem lengthAt_eq_add (L : Submodule S M) : lengthAt θ M = lengthAt θ L + lengthAt θ (M ⧸ L) :=
  lengthAt_eq_add_of_exact θ L.subtype L.mkQ L.injective_subtype L.mkQ_surjective
    (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, Submodule.range_subtype]))

/-- **Isomorphic modules** have the same length at a prime. -/
theorem _root_.LinearEquiv.lengthAt_eq (e : M ≃ₗ[S] N) : lengthAt θ M = lengthAt θ N := by
  have h := lengthAt_eq_add_of_exact θ e.toLinearMap (0 : N →ₗ[S] PUnit.{1}) e.injective
    (fun x => ⟨0, Subsingleton.elim _ _⟩)
    (LinearMap.exact_iff.2 (by rw [LinearMap.ker_zero, LinearEquiv.range]))
  rw [h, lengthAt_eq_zero θ fun x : PUnit.{1} => ⟨1, fun h => Ideal.IsPrime.ne_top ‹_›
    ((Ideal.eq_top_iff_one θ).2 h), Subsingleton.elim _ _⟩, add_zero]

/-- **Two maps from one module**: the lengths of the image of `p` and of the quotient by the image
of `q` change by the same number if the image of the kernel of the other map is taken instead. -/
theorem exists_lengthAt_range_eq_add (p : P →ₗ[S] M) (q : P →ₗ[S] N) {L : Submodule S N}
    (hL : LinearMap.range q ≤ L) :
    ∃ δ : ℕ∞, lengthAt θ (LinearMap.range p) = lengthAt θ ((LinearMap.ker q).map p) + δ ∧
      lengthAt θ (L ⧸ ((LinearMap.ker p).map q).submoduleOf L) =
        lengthAt θ (L ⧸ (LinearMap.range q).submoduleOf L) + δ := by
  refine ⟨lengthAt θ (P ⧸ (LinearMap.ker p ⊔ LinearMap.ker q)), ?_, ?_⟩
  · have hle : (LinearMap.ker q).map p ≤ LinearMap.range p := LinearMap.map_le_range
    let g : P →ₗ[S] LinearMap.range p ⧸ ((LinearMap.ker q).map p).submoduleOf (LinearMap.range p) :=
      (Submodule.mkQ _).comp p.rangeRestrict
    have hg : LinearMap.ker g = LinearMap.ker p ⊔ LinearMap.ker q := by
      rw [sup_comm, ← Submodule.comap_map_eq]
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_comap]
      exact (Submodule.Quotient.mk_eq_zero _).trans Submodule.mem_comap
    rw [lengthAt_eq_add θ (((LinearMap.ker q).map p).submoduleOf (LinearMap.range p)),
      (Submodule.submoduleOfEquivOfLe hle).lengthAt_eq θ, ← hg,
      (g.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp
        p.surjective_rangeRestrict)).lengthAt_eq θ]
  · have hle : (LinearMap.ker p).map q ≤ LinearMap.range q := LinearMap.map_le_range
    let u : P →ₗ[S] L ⧸ ((LinearMap.ker p).map q).submoduleOf L :=
      (Submodule.mkQ _).comp (q.codRestrict L fun x => hL ⟨x, rfl⟩)
    have hu : LinearMap.ker u = LinearMap.ker p ⊔ LinearMap.ker q := by
      rw [← Submodule.comap_map_eq]
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_comap]
      exact (Submodule.Quotient.mk_eq_zero _).trans Submodule.mem_comap
    have hle' : ((LinearMap.ker p).map q).submoduleOf L ≤ (LinearMap.range q).submoduleOf L :=
      Submodule.comap_mono hle
    rw [← hu, u.quotKerEquivRange.lengthAt_eq θ, add_comm]
    refine lengthAt_eq_add_of_exact θ (LinearMap.range u).subtype (Submodule.factor hle')
      (Submodule.injective_subtype _) (Submodule.factor_surjective _) fun y => ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨_, x, rfl⟩, congrArg (Submodule.mkQ _) (Subtype.ext hx)⟩
    · rintro ⟨⟨_, x, rfl⟩, hx⟩
      have h := (Submodule.Quotient.eq _).1 (show Submodule.Quotient.mk _ = _ from hx)
      have h' := sub_mem (show q x ∈ LinearMap.range q from ⟨x, rfl⟩)
        (show q x - y ∈ LinearMap.range q from hle h)
      rwa [sub_sub_cancel] at h'

omit [θ.IsPrime] in
/-- If the image of `q` is that of the kernel of `p`, then the image of `p` is that of the kernel
of `q`. -/
theorem _root_.LinearMap.map_ker_eq_range_comm {p : P →ₗ[S] M} {q : P →ₗ[S] N}
    (h : (LinearMap.ker p).map q = LinearMap.range q) :
    (LinearMap.ker q).map p = LinearMap.range p := by
  have h1 : LinearMap.ker p ⊔ LinearMap.ker q = ⊤ := by
    rw [← Submodule.comap_map_eq, h, eq_top_iff]
    exact fun x _ => ⟨x, rfl⟩
  rw [LinearMap.range_eq_map, ← h1, Submodule.map_sup,
    LinearMap.le_ker_iff_map.1 (le_refl (LinearMap.ker p)), bot_sup_eq]

/-- **Increasing submodules** become stationary if the quotient by the first one is Noetherian. -/
theorem _root_.Monotone.exists_forall_submodule_eq {W : ℕ → Submodule S M} (hW : Monotone W)
    [IsNoetherian S (M ⧸ W 0)] : ∃ m, ∀ r, m ≤ r → W r = W m := by
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 ‹_›
    (⟨fun r => (W r).map (W 0).mkQ, fun _ _ h => Submodule.map_mono (hW h)⟩ :
      ℕ →o Submodule S (M ⧸ W 0))
  refine ⟨m, fun r hr => ?_⟩
  have h : ((W m).map (W 0).mkQ).comap (W 0).mkQ = ((W r).map (W 0).mkQ).comap (W 0).mkQ :=
    congrArg _ (hm r hr)
  rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
    sup_eq_right.2 (hW (Nat.zero_le _)), sup_eq_right.2 (hW (Nat.zero_le _))] at h
  exact h.symm

end Module
