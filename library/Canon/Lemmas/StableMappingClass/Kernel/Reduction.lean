/-
The kernel of the Johnson homomorphism for three or more handles.
-/
import Canon.Lemmas.StableMappingClass.Kernel.WindowInvariance
import Canon.Lemmas.StableMappingClass.Kernel.RankCount
import Canon.Lemmas.StableMappingClass.Kernel.GenusThree

/-!
# From three handles to every number of them

Modulo the separating twists the image of the Torelli group is commutative and spanned by the
classes of three handles, hence by one class for each wedge of three distinct basis classes.
There are as many of these as the rank of the exterior cube, so `tau` detects the image.

## Main results

* `StableMappingClass.Kernel.mem_of_tau_eq_one`
-/

open Surface Surface.Johnson
open StableMappingClass.Johnson (wordTorelli tau)

noncomputable section

namespace StableMappingClass.Kernel

variable {g : ℕ} {K : Subgroup (wordStabilizer g)} [K.Normal]

/-- A choice of one class for each three-element set of basis classes, through which every class
of three handles factors. -/
theorem WindowData.exists_generators (D : WindowData K) :
    ∃ v : Fin ((2 * g).choose 3) → wordStabilizer g ⧸ K,
      (∀ i, v i ∈ windowSpan K) ∧ windowSpan K ≤ Subgroup.closure (Set.range v) := by
  classical
  let ι := {s : Finset (Fin g ⊕ Fin g) // s.card = 3}
  have hι : Fintype.card ι = (2 * g).choose 3 := by
    rw [Fintype.card_finset_len, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hex : ∀ s : ι, ∃ (T : Fin 3 ↪o Fin g) (p : Fin 3 → Fin 3 ⊕ Fin 3) (z : wordTorelli 3),
      Finset.univ.image (Sum.map T T ∘ p) = s.1 ∧ (tau 3 z).toAdd = wedgeBasis p := fun s => by
    obtain ⟨T, hT⟩ := exists_window D.three_le (s.1.image (Sum.elim id id))
      (Finset.card_image_le.trans s.2.le)
    set q : Fin 3 → Fin g ⊕ Fin g := fun j => ((s.1.equivFinOfCardEq s.2).symm j).1
    obtain ⟨p, hp⟩ := exists_sumMap_eq T q fun j =>
      hT _ (Finset.mem_image_of_mem _ (Subtype.coe_prop _))
    obtain ⟨z, hz⟩ := Johnson.tau_surjective (g := 3) (Multiplicative.ofAdd (wedgeBasis p))
    refine ⟨T, p, z, ?_, by rw [hz, toAdd_ofAdd]⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rw [hp, Finset.image_subset_iff]
      exact fun j _ => Subtype.coe_prop _
    · rw [hp, Finset.card_image_of_injective _ (show Function.Injective q from
        Subtype.val_injective.comp (Equiv.injective _)), s.2, Finset.card_univ, Fintype.card_fin]
  choose T p z himg hz using hex
  let e : Fin ((2 * g).choose 3) ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  refine ⟨fun i => windowHom K (T (e i)) (z (e i)), fun i => windowHom_mem_windowSpan _ _,
    (Subgroup.closure_le _).2 ?_⟩
  rintro _ ⟨S, y, rfl⟩
  refine (Subgroup.closure_le _).2 ?_ (D.mem_closure_of_tau_mem_span S (P := Set.univ) (y := y)
    (by rw [Set.image_univ, span_wedgeBasis]; exact Submodule.mem_top))
  rintro _ ⟨r, -, x, hx, rfl⟩
  by_cases hr : Function.Injective r
  swap
  · rw [wedgeBasis_eq_zero hr] at hx
    rw [D.windowHom_congr S (y' := 1) (Multiplicative.toAdd.injective (by simpa using hx)),
      map_one]
    exact one_mem _
  have hinj : Function.Injective (Sum.map S S ∘ r) :=
    (Sum.map_injective.2 ⟨S.injective, S.injective⟩).comp hr
  set s : ι := ⟨Finset.univ.image (Sum.map S S ∘ r), by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
  -- the chosen classes of `s` are the same in another order
  have hmem : ∀ j, ∃ i, Sum.map (T s) (T s) (p s i) = Sum.map S S (r j) := fun j => by
    have h : Sum.map S S (r j) ∈ s.1 := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [← himg s] at h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact ⟨i, hi⟩
  choose f hf using hmem
  have hfi : Function.Injective f := fun a b h => hinj (by
    rw [Function.comp_apply, Function.comp_apply, ← hf, ← hf, h])
  set σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  obtain ⟨x', hx'⟩ := Johnson.tau_surjective (g := 3)
    (Multiplicative.ofAdd (wedgeBasis (p s ∘ σ)))
  have hsign : (tau 3 x').toAdd = (Equiv.Perm.sign σ : ℤ) • wedgeBasis (p s) := by
    rw [hx', toAdd_ofAdd]
    exact ((exteriorPower.ιMulti ℤ 3).map_perm (fun j => Finsupp.single (p s j) (1 : ℤ)) σ).trans
      (Units.smul_def _ _)
  rw [D.windowHom_eq_of_wedge (y' := x') (funext fun j => (hf j).symm) hx
      (p' := p s ∘ σ) (by rw [hx', toAdd_ofAdd]),
    D.windowHom_congr (T s) (y' := z s ^ (Equiv.Perm.sign σ : ℤ))
      (Multiplicative.toAdd.injective (by rw [map_zpow, toAdd_zpow, hsign, hz])), map_zpow]
  refine Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) _
  exact ⟨e.symm s, congrArg (fun t => windowHom K (T t) (z t)) (e.apply_symm_apply s)⟩

/-- **The kernel of `tau`.** For three or more handles a normal subgroup of the stabiliser with
the separating twists contains the kernel of `tau`. -/
theorem mem_of_tau_eq_one (hg : 3 ≤ g) (K : Subgroup (wordStabilizer g)) (hK : K.Normal)
    (hsep : ∀ p q (hq : q ≤ g), Torelli.sepTwist p q hq ∈ K) (α : wordTorelli g)
    (hα : tau g α = 1) : (⟨α, α.2.1⟩ : wordStabilizer g) ∈ K := by
  let M := (tau g).ker.map (torelliIncl g)
  have hM : M.Normal := ⟨by
    rintro _ ⟨a, ha, rfl⟩ σ
    exact ⟨Johnson.conjTorelli σ a, Johnson.conjTorelli_mem_ker_tau σ ha, rfl⟩⟩
  have D : WindowData (K ⊓ M) :=
    ⟨hg, fun p q hq => ⟨hsep p q hq, _, Johnson.sepTwist_mem_ker_tau p q hq, rfl⟩,
      mem_of_tau_eq_one_three⟩
  obtain ⟨v, hv, hspan⟩ := D.exists_generators
  have h := mem_of_tau_eq_one_of_generators rfl
    ((QuotientGroup.mk' (K ⊓ M)).comp (torelliIncl g))
    (fun a ha => by
      obtain ⟨b, hb, e⟩ := ((QuotientGroup.eq_one_iff _).1 ha).2
      rw [← Subgroup.inclusion_injective _ e]
      exact hb)
    v (fun i j => D.commute_windowSpan (hv i) (hv j)) (D.windowSpan_eq_range ▸ hspan)
    (fun i => D.windowSpan_eq_range ▸ hv i) hα
  exact ((QuotientGroup.eq_one_iff _).1 h).1

end StableMappingClass.Kernel
