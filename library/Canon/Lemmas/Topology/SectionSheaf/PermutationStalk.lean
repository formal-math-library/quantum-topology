import Canon.Lemmas.Topology.SectionSheaf.CoverMap

/-!
# Maps to a locally constant sheaf whose stalk is permuted

Over the complement of a closed subset, let a sheaf `E` be locally constant, and let a covering
space `Z'` generate a sheaf that maps to `E`, isomorphically at a point `m`. Then the fundamental
group permutes a basis of the stalk of `E` at `m`. So the loops that fix a given nonzero element of
the stalk have a common power that fixes a point of the basis.

## Main results

* `TopCat.Sheaf.Microlocal.exists_linearCombination_hom`: maps from the sheaf of a simply connected
  covering space to the sheaf of another covering space.
* `TopCat.Sheaf.Microlocal.exists_monodromy_pow_eq`
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology

/-- The permutations that fix a given nonzero combination have a common power that fixes a point. -/
theorem Finsupp.exists_pow_apply_eq {α R : Type*} [AddCommMonoid R] {c : α →₀ R} (hc : c ≠ 0) :
    ∃ (a : α) (n : ℕ), n ≠ 0 ∧ ∀ σ : Equiv.Perm α, c.mapDomain σ = c → (σ ^ n) a = a := by
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 hc
  refine ⟨a, Nat.card (Equiv.Perm c.support), Nat.card_pos.ne', fun σ h => ?_⟩
  have hσ (b : α) : σ b ∈ c.support ↔ b ∈ c.support := by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, ← Finsupp.mapDomain_apply σ.injective c b,
      h]
  have h' := DFunLike.congr_fun (pow_card_eq_one' (x := σ.subtypePerm hσ)) ⟨a, ha⟩
  rw [Equiv.Perm.subtypePerm_pow] at h'
  exact congrArg Subtype.val h'

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {M : TopCat.{u}} {k : Type u} [Ring k]

/-- Multiplication of the sections of a local homeomorphism by a scalar. -/
theorem exists_smul_hom {Z : Type u} [TopologicalSpace Z] {f : C(Z, M)} (hf : IsLocalHomeomorph f)
    (c : k) : ∃ ρ : sectionSheaf k f ⟶ sectionSheaf k f, ∀ (x : M) (z : f ⁻¹' {x}),
      (moduleStalk k x).map ρ (sectionGerm hf x z) = c • sectionGerm hf x z := by
  obtain ⟨ρ, hρ⟩ := exists_sectionSheaf_hom_app (A := sectionSheaf k f)
    (fun U s => c • sectionOf k s) fun i s => by rw [map_smul, map_sectionOf]
  refine ⟨ρ, fun x z => ?_⟩
  obtain ⟨U, hx, s, hs⟩ := exists_localSection hf z
  obtain rfl : (⟨s.1 ⟨x, hx⟩, s.2 _⟩ : f ⁻¹' {x}) = z := Subtype.ext hs
  rw [← germ_sectionOf hf s hx]
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx ρ.hom _).trans ?_
  exact (congrArg _ (hρ U s)).trans (map_smul _ _ _)

variable {K : Set M} {Z Z' : Type u} [TopologicalSpace Z] [TopologicalSpace Z'] {p : Z → ↥Kᶜ}
  {q : Z' → ↥Kᶜ} [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]

/-- A combination of points of a covering space is the image of a point of the simply connected
covering space. -/
theorem exists_linearCombination_hom (hK : IsClosed K) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {m : ↥Kᶜ} (z₀ : p ⁻¹' {m}) (c : (q ⁻¹' {m}) →₀ k) :
    ∃ φ : sectionSheaf k (coverMap hp) ⟶ sectionSheaf k (coverMap hq),
      ∀ g : FundamentalGroup ↥Kᶜ m, (moduleStalk k m.1).map φ
        (sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1 (coverFibre hp (hp.monodromy g z₀))) =
        Finsupp.linearCombination k
          (sectionGerm (isLocalHomeomorph_coverMap hK hq) m.1 ∘ coverFibre hq)
          (c.mapDomain (hq.monodromy g)) := by
  have : (moduleStalk k m.1).Additive := Functor.additive_of_preserves_binary_products _
  induction c using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, fun g => ?_⟩
    rw [Functor.map_zero, Finsupp.mapDomain_zero, map_zero]
    rfl
  | add c d hc hd =>
    obtain ⟨φ, hφ⟩ := hc
    obtain ⟨ψ, hψ⟩ := hd
    refine ⟨φ + ψ, fun g => ?_⟩
    rw [Functor.map_add, Finsupp.mapDomain_add, map_add, ← hφ, ← hψ]
    rfl
  | single y c =>
    obtain ⟨r, ⟨hr, hr'⟩, -⟩ := hq.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ z₀.1 y.1
      (y.2.trans z₀.2.symm)
    have hqr (z : Z) : q (r z) = p z := congrFun hr' z
    obtain ⟨φ, hφ⟩ := exists_sectionSheaf_hom (k := k) (isLocalHomeomorph_coverMap hK hp)
      (isLocalHomeomorph_coverMap hK hq) r fun z => congrArg Subtype.val (hqr z)
    obtain ⟨ρ, hρ⟩ := exists_smul_hom (k := k) (isLocalHomeomorph_coverMap hK hq) c
    refine ⟨φ ≫ ρ, fun g => ?_⟩
    rw [Functor.map_comp, ModuleCat.comp_apply, hφ, hρ, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, Function.comp_apply]
    refine congrArg (fun z => c • sectionGerm _ m.1 z) (Subtype.ext ?_)
    refine (hp.map_monodromy hq r.continuous hqr g z₀).trans ?_
    exact congrArg (fun z => (hq.monodromy g z).1) (Subtype.ext hr)

/-- Let the points of a connected covering space be a basis of a stalk of a locally constant sheaf.
The loops that fix the image of a point under a nonzero map have a common power that fixes a given
point of the basis, up to conjugation. -/
theorem exists_monodromy_pow_eq [PathConnectedSpace Z'] (hK : IsClosed K) (hp : IsCoveringMap p)
    (hq : IsCoveringMap q) {E : TopCat.Sheaf (ModuleCat.{u} k) M} (hE : IsLocallyConstantOn E Kᶜ)
    (j : sectionSheaf k (coverMap hq) ⟶ E) {m : ↥Kᶜ}
    (hj : Function.Bijective ((moduleStalk k m.1).map j)) (z₀ : p ⁻¹' {m}) (y₀ : q ⁻¹' {m})
    (ψ : sectionSheaf k (coverMap hp) ⟶ E) (hψ : ψ ≠ 0) :
    ∃ (h : FundamentalGroup ↥Kᶜ m) (n : ℕ), n ≠ 0 ∧ ∀ g : FundamentalGroup ↥Kᶜ m,
      (moduleStalk k m.1).map ψ (sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1
          (coverFibre hp (hp.monodromy g z₀))) =
        (moduleStalk k m.1).map ψ (sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1
          (coverFibre hp z₀)) →
      hq.monodromy (h * g ^ n * h⁻¹) y₀ = y₀ := by
  have hb := bijective_linearCombination_comp
    (bijective_sectionGerm (k := k) (isLocalHomeomorph_coverMap hK hq) m.1)
    (bijective_coverFibre hq m)
  obtain ⟨e, he⟩ := hj.2 ((moduleStalk k m.1).map ψ
    (sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1 (coverFibre hp z₀)))
  obtain ⟨c, rfl⟩ := hb.2 e
  obtain ⟨φ, hφ⟩ := exists_linearCombination_hom hK hp hq z₀ c
  have h1 : hp.monodromy (1 : FundamentalGroup ↥Kᶜ m) z₀ = z₀ := congrFun hp.monodromy_refl z₀
  have h2 : hq.monodromy (1 : FundamentalGroup ↥Kᶜ m) = id := hq.monodromy_refl
  obtain rfl : φ ≫ j = ψ := (bijective_coverMap_hom hK hp hE z₀).1 <| by
    have h := hφ 1
    rw [h1, h2, Finsupp.mapDomain_id] at h
    change (moduleStalk k m.1).map (φ ≫ j) _ = _
    rw [Functor.map_comp, ModuleCat.comp_apply, h, he]
  have hc : c ≠ 0 := by
    rintro rfl
    refine hψ ((bijective_coverMap_hom hK hp hE z₀).1 (he.symm.trans ?_))
    rw [map_zero, map_zero]
    have : (moduleStalk k m.1).Additive := Functor.additive_of_preserves_binary_products _
    change _ = (moduleStalk k m.1).map (0 : sectionSheaf k (coverMap hp) ⟶ E) _
    rw [Functor.map_zero]
    rfl
  obtain ⟨a, n, hn, ha⟩ := Finsupp.exists_pow_apply_eq hc
  obtain ⟨h, rfl⟩ : ∃ h : FundamentalGroup ↥Kᶜ m, hq.monodromy h a = y₀ :=
    hq.monodromy_surjective_of_pathConnected a y₀
  refine ⟨h, n, hn, fun g hg => ?_⟩
  have h3 := ha (hq.monodromyPerm m g) <| hb.1 <| hj.1 <| by
    rw [he, ← hg, Functor.map_comp, ModuleCat.comp_apply, hφ]
    rfl
  change hq.monodromyPerm m (h * g ^ n * h⁻¹) (hq.monodromyPerm m h a) = hq.monodromyPerm m h a
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Equiv.Perm.mul_apply,
    map_pow, h3]

end TopCat.Sheaf.Microlocal

end
