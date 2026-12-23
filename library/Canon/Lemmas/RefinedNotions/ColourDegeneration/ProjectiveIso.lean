/-
Projective weight modules with the same irreducible quotients are isomorphic.
-/
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Composition
import Canon.Lemmas.QuantumGroup.UnrolledPeriodic

/-!
# Projective weight modules with the same irreducible quotients

Let `P` and `Q` be projective weight modules of the unrolled quantum group of `sl(2)` that have as
many homomorphisms to every irreducible weight module `S`, and let `T` be the largest weight module
that is a quotient of both.  Then every homomorphism from `P` or `Q` to an irreducible weight module
factors through `T`: otherwise the direct sum of `T` and `S` is a larger common quotient.  So a
homomorphism from `P` to `Q` over `T` is surjective, and so is one from `Q` to `P`.

## Main results

* `RefinedNotions.ColourDegeneration.exists_irreducible_quotient`: a proper submodule is killed by a
  homomorphism onto an irreducible weight module.
* `RefinedNotions.ColourDegeneration.nonempty_iso_of_finrank_hom_eq`: projective weight modules with
  the same irreducible quotients are isomorphic.
-/

open CategoryTheory QuantumGroup UnrolledSl2 WeightModuleB Module

namespace RefinedNotions.ColourDegeneration

variable {r : ℕ}

/-- A proper submodule is killed by a homomorphism onto an irreducible weight module. -/
theorem exists_irreducible_quotient {V : WeightModuleB r} {N : Submodule ℂ V.obj.V}
    (hN : V.obj.IsStable N) (h : N ≠ ⊤) : ∃ (S : WeightModuleB r) (p : V ⟶ S),
      Nontrivial S.obj.V ∧ (∀ q : Submodule ℂ S.obj.V, S.obj.IsStable q → q = ⊥ ∨ q = ⊤) ∧
      Function.Surjective p.hom.1 ∧ N ≤ LinearMap.ker p.hom.1 := by
  obtain ⟨M, ⟨hM, hNM, hM'⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
    (inferInstance : IsNoetherian ℂ V.obj.V) {M | V.obj.IsStable M ∧ N ≤ M ∧ M ≠ ⊤}
    ⟨N, hN, le_rfl, h⟩
  let A : WeightModuleB r := ⟨_, isWeightModule_sub V M hM⟩
  let i : A ⟶ V := ObjectProperty.homMk (Hopf.FDRep.subInclusion V.obj M hM)
  let S : WeightModuleB r := ⟨_, isWeightModule_cokernel i⟩
  let p : V ⟶ S := ObjectProperty.homMk ⟨(LinearMap.range i.hom.1).mkQ,
    Hopf.FDRep.mem_intertwiners fun _ => rfl⟩
  have hp : LinearMap.ker p.hom.1 = M := (Submodule.ker_mkQ _).trans M.range_subtype
  have hs : Function.Surjective p.hom.1 := Submodule.mkQ_surjective _
  refine ⟨S, p, ?_, fun q hq => ?_, hs, hNM.trans hp.ge⟩
  · by_contra hS
    rw [not_nontrivial_iff_subsingleton] at hS
    exact hM' (hp.symm.trans (LinearMap.ker_eq_top.2
      (LinearMap.ext fun _ => Subsingleton.elim _ _)))
  · have hq' : V.obj.IsStable (q.comap p.hom.1) := fun a v hv => by
      rw [Submodule.mem_comap, p.hom.2.apply a v]
      exact hq a _ hv
    have hMq : M ≤ q.comap p.hom.1 := hp ▸ LinearMap.ker_le_comap _
    rcases hMq.eq_or_lt with he | hlt
    · left
      rw [← Submodule.map_comap_eq_of_surjective hs q, ← he, ← hp]
      exact LinearMap.le_ker_iff_map.1 le_rfl
    · right
      have := not_not.1 fun h' => hmax _ ⟨hq', hNM.trans hMq, h'⟩ hlt
      rw [← Submodule.map_comap_eq_of_surjective hs q, this, Submodule.map_top]
      exact LinearMap.range_eq_top.2 hs

/-- A homomorphism that vanishes on the kernel of a surjective one factors through it. -/
theorem exists_comp_eq {P T S : WeightModuleB r} {f : P ⟶ T} (hf : Function.Surjective f.hom.1)
    {k : P ⟶ S} (h : LinearMap.ker f.hom.1 ≤ LinearMap.ker k.hom.1) : ∃ m : T ⟶ S, f ≫ m = k := by
  obtain ⟨s, hs⟩ := f.hom.1.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hm : ∀ x, k.hom.1 (s (f.hom.1 x)) = k.hom.1 x := fun x => by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
    refine h ?_
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hs _
  refine ⟨ObjectProperty.homMk ⟨k.hom.1 ∘ₗ s, Hopf.FDRep.mem_intertwiners fun a =>
    LinearMap.ext fun t => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := hf t
    change k.hom.1 (s (T.obj.ρ a (f.hom.1 x))) = S.obj.ρ a (k.hom.1 (s (f.hom.1 x)))
    rw [← f.hom.2.apply a x, hm, hm, k.hom.2.apply a x]
  · exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext hm))

/-- A surjective homomorphism and one to an irreducible weight module that does not factor through
it are jointly surjective. -/
theorem surjective_prod {P T S : WeightModuleB r}
    (hS : ∀ q : Submodule ℂ S.obj.V, S.obj.IsStable q → q = ⊥ ∨ q = ⊤) {f : P ⟶ T}
    (hf : Function.Surjective f.hom.1) {k : P ⟶ S} (h : ∀ m : T ⟶ S, f ≫ m ≠ k) :
    ∃ g : P ⟶ prod T S, Function.Surjective g.hom.1 := by
  have hk : (LinearMap.ker f.hom.1).map k.hom.1 = ⊤ := by
    refine (hS _ ?_).resolve_left fun h0 => ?_
    · rintro a _ ⟨x, hx, rfl⟩
      exact ⟨P.obj.ρ a x, Hopf.FDRep.isStable_ker f.hom a x hx, k.hom.2.apply a x⟩
    · obtain ⟨m, hm⟩ := exists_comp_eq hf (LinearMap.le_ker_iff_map.2 h0)
      exact h m hm
  refine ⟨ObjectProperty.homMk ⟨f.hom.1.prod k.hom.1, Hopf.FDRep.mem_intertwiners fun a =>
    LinearMap.ext fun x => Prod.ext (f.hom.2.apply a x) (k.hom.2.apply a x)⟩, ?_⟩
  rintro ⟨t, s⟩
  obtain ⟨x, rfl⟩ := hf t
  obtain ⟨y, hy, hy'⟩ := hk.ge (Submodule.mem_top (x := s - k.hom.1 x))
  exact ⟨x + y, Prod.ext ((map_add f.hom.1 x y).trans (by rw [LinearMap.mem_ker.1 hy, add_zero]))
    ((map_add k.hom.1 x y).trans (by rw [hy', add_sub_cancel]))⟩

/-- A projective weight module `P` maps onto `Q` if all irreducible quotients of `Q` factor through
a common quotient of `P` and `Q`. -/
theorem exists_surjective {P Q T : WeightModuleB r} (hP : Projective P) {f : P ⟶ T} {g : Q ⟶ T}
    (hf : Function.Surjective f.hom.1) (hg : Function.Surjective g.hom.1)
    (h : ∀ S : WeightModuleB r, Nontrivial S.obj.V →
      (∀ q : Submodule ℂ S.obj.V, S.obj.IsStable q → q = ⊥ ∨ q = ⊤) →
      ∀ k : Q ⟶ S, ∃ m : T ⟶ S, g ≫ m = k) : ∃ u : P ⟶ Q, Function.Surjective u.hom.1 := by
  have := epi_of_surjective g hg
  have := epi_of_surjective f hf
  have hu := Projective.factorThru_comp f g
  refine ⟨Projective.factorThru f g, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨S, p, hS, hS', hp, hle⟩ :=
    exists_irreducible_quotient (Hopf.FDRep.isStable_range (Projective.factorThru f g).hom) hne
  obtain ⟨m, rfl⟩ := h S hS hS' p
  have h0 : f ≫ m = f ≫ 0 := by
    rw [← hu, Category.assoc, Limits.comp_zero]
    exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext fun x => hle ⟨x, rfl⟩))
  rw [cancel_epi] at h0
  obtain ⟨s, hs⟩ := exists_ne (0 : S.obj.V)
  obtain ⟨x, rfl⟩ := hp s
  exact hs (by rw [h0]; rfl)

/-- **Projective weight modules with the same irreducible quotients are isomorphic.** -/
theorem nonempty_iso_of_finrank_hom_eq {P Q : WeightModuleB r} (hP : Projective P)
    (hQ : Projective Q) (h : ∀ S : WeightModuleB r, Nontrivial S.obj.V →
      (∀ p : Submodule ℂ S.obj.V, S.obj.IsStable p → p = ⊥ ∨ p = ⊤) →
      finrank ℂ (P ⟶ S) = finrank ℂ (Q ⟶ S)) : Nonempty (P ≅ Q) := by
  -- the largest common quotient
  let s : Set ℕ := {n | ∃ (T : WeightModuleB r) (f : P ⟶ T) (g : Q ⟶ T),
    Function.Surjective f.hom.1 ∧ Function.Surjective g.hom.1 ∧ finrank ℂ T.obj.V = n}
  have hs : BddAbove s := ⟨finrank ℂ P.obj.V, by
    rintro _ ⟨T, f, g, hf, -, rfl⟩
    exact LinearMap.finrank_le_finrank_of_surjective hf⟩
  have hs' : s.Nonempty := by
    let Z : WeightModuleB r := ⟨_, isWeightModule_sub P ⊥ fun a x hx => by
      rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
      exact Submodule.zero_mem _⟩
    have hZ : Subsingleton Z.obj.V := inferInstanceAs (Subsingleton (⊥ : Submodule ℂ P.obj.V))
    exact ⟨_, Z, 0, 0, fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => ⟨0, Subsingleton.elim _ _⟩,
      rfl⟩
  obtain ⟨T, f, g, hf, hg, hT⟩ := Nat.sSup_mem hs' hs
  have := epi_of_surjective f hf
  have := epi_of_surjective g hg
  have key (S : WeightModuleB r) (hS : Nontrivial S.obj.V)
      (hS' : ∀ q : Submodule ℂ S.obj.V, S.obj.IsStable q → q = ⊥ ∨ q = ⊤) :
      (∀ k : P ⟶ S, ∃ m : T ⟶ S, f ≫ m = k) ∧ ∀ k : Q ⟶ S, ∃ m : T ⟶ S, g ≫ m = k := by
    have hinj : Function.Injective (Linear.leftComp ℂ S f) := fun _ _ h => (cancel_epi f).1 h
    have hinj' : Function.Injective (Linear.leftComp ℂ S g) := fun _ _ h => (cancel_epi g).1 h
    by_cases hd : finrank ℂ (T ⟶ S) = finrank ℂ (P ⟶ S)
    · exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.trans (h S hS hS'))).1 hinj'⟩
    · exfalso
      have h1 : ∃ k : P ⟶ S, ∀ m : T ⟶ S, f ≫ m ≠ k := by
        by_contra! h1
        exact hd (LinearEquiv.ofBijective _ ⟨hinj, h1⟩).finrank_eq
      have h2 : ∃ k : Q ⟶ S, ∀ m : T ⟶ S, g ≫ m ≠ k := by
        by_contra! h2
        exact hd ((LinearEquiv.ofBijective _ ⟨hinj', h2⟩).finrank_eq.trans (h S hS hS').symm)
      obtain ⟨k, hk⟩ := h1
      obtain ⟨l, hl⟩ := h2
      obtain ⟨f', hf'⟩ := surjective_prod hS' hf hk
      obtain ⟨g', hg'⟩ := surjective_prod hS' hg hl
      have h3 := le_csSup hs ⟨_, f', g', hf', hg', rfl⟩
      have h4 : finrank ℂ (prod T S).obj.V = finrank ℂ T.obj.V + finrank ℂ S.obj.V :=
        finrank_prod
      have h5 := finrank_pos (R := ℂ) (M := S.obj.V)
      lia
  obtain ⟨u, hu⟩ := exists_surjective hP hf hg fun S hS hS' => (key S hS hS').2
  obtain ⟨v, hv⟩ := exists_surjective hQ hg hf fun S hS hS' => (key S hS hS').1
  have hd := (LinearMap.finrank_le_finrank_of_surjective hv).antisymm
    (LinearMap.finrank_le_finrank_of_surjective hu)
  exact ⟨(isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective u.hom.1
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hu, hu⟩) u.hom.2)⟩

end RefinedNotions.ColourDegeneration
