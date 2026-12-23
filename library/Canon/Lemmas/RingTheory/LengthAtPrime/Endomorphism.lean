import Canon.Lemmas.RingTheory.LengthAtPrime
import Mathlib.RingTheory.Support

/-!
# Endomorphisms and lengths at a prime

The kernel and the cokernel of an endomorphism have the same length at a prime, except for the
cokernel off the part where the endomorphism is nilpotent.

## Main results

* `Module.lengthAt_le_of_exists_pow`: unions of preimages of an image.
* `Module.lengthAt_quotient_range`: the length of the cokernel of an endomorphism.
-/

noncomputable section

namespace Module

variable {S : Type*} [CommRing S] (θ : Ideal S) [hθ : θ.IsPrime]
  {M M' M'' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
  [AddCommGroup M''] [Module S M'']

theorem lengthAt_eq_zero_iff : lengthAt θ M = 0 ↔ ∀ m : M, ∃ r ∉ θ, r • m = 0 := by
  refine ⟨fun h => notMem_support_iff'.1 (notMem_support_iff.2 ?_ : ⟨θ, hθ⟩ ∉ support S M),
    lengthAt_eq_zero θ⟩
  exact length_eq_zero_iff.1 h

theorem lengthAt_le_of_injective (f : M →ₗ[S] M') (hf : Function.Injective f) :
    lengthAt θ M ≤ lengthAt θ M' :=
  length_le_of_injective (LocalizedModule.map θ.primeCompl f)
    (LocalizedModule.map_injective _ _ hf)

theorem lengthAt_le_of_surjective (f : M →ₗ[S] M') (hf : Function.Surjective f) :
    lengthAt θ M' ≤ lengthAt θ M :=
  length_le_of_surjective (LocalizedModule.map θ.primeCompl f)
    (LocalizedModule.map_surjective _ _ hf)

theorem lengthAt_eq_ker_add_range (f : M →ₗ[S] M') :
    lengthAt θ M = lengthAt θ (LinearMap.ker f) + lengthAt θ (LinearMap.range f) :=
  lengthAt_eq_add_of_exact θ (LinearMap.ker f).subtype f.rangeRestrict
    (Submodule.subtype_injective _) f.surjective_rangeRestrict
    (LinearMap.exact_iff.2 (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]))

theorem lengthAt_prod : lengthAt θ (M × M') = lengthAt θ M + lengthAt θ M' :=
  lengthAt_eq_add_of_exact θ _ _ LinearMap.inl_injective LinearMap.snd_surjective .inl_snd

theorem lengthAt_le_add_of_exact {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''} (h : Function.Exact f g) :
    lengthAt θ M' ≤ lengthAt θ M + lengthAt θ M'' := by
  rw [lengthAt_eq_ker_add_range θ g, LinearMap.exact_iff.1 h]
  exact add_le_add (lengthAt_le_of_surjective θ _ f.surjective_rangeRestrict)
    (lengthAt_le_of_injective θ _ (Submodule.subtype_injective _))

/-- A union of preimages of the image of a module of finite length is not longer, at a prime. -/
theorem lengthAt_le_of_exists_pow {f : M →ₗ[S] M'} {t : End S M'} (ht : Function.Bijective t)
    (htf : ∀ m, t (f m) ∈ LinearMap.range f) (h : ∀ y, ∃ i : ℕ, (t ^ i) y ∈ LinearMap.range f)
    (hM : lengthAt θ M ≠ ⊤) : lengthAt θ M' ≤ lengthAt θ M := by
  set I := LinearMap.range f with hI
  have hIM : lengthAt θ I ≤ lengthAt θ M :=
    lengthAt_le_of_surjective θ _ f.surjective_rangeRestrict
  set J := I.comap t with hJ
  have hIJ : I ≤ J := fun y hy => by
    obtain ⟨m, rfl⟩ := hy
    exact htf m
  have hJI : lengthAt θ J = lengthAt θ I := by
    rw [(J.equivMapOfInjective t ht.1).lengthAt_eq θ, hJ,
      Submodule.map_comap_eq_of_surjective ht.2]
  have h0 : lengthAt θ (J ⧸ I.submoduleOf J) = 0 := by
    have h1 := lengthAt_eq_add θ (I.submoduleOf J)
    rw [hJI, (Submodule.submoduleOfEquivOfLe hIJ).lengthAt_eq θ] at h1
    exact ENat.add_right_injective_of_ne_top (ne_top_of_le_ne_top hM hIM)
      (h1.symm.trans (add_zero _).symm)
  have h1 : ∀ z, t z ∈ I → ∃ r ∉ θ, r • z ∈ I := fun z hz => by
    obtain ⟨r, hr, h⟩ := (lengthAt_eq_zero_iff θ).1 h0 (Submodule.Quotient.mk ⟨z, hz⟩)
    exact ⟨r, hr, (Submodule.Quotient.mk_eq_zero (I.submoduleOf J)).1 h⟩
  have h2 : ∀ (i : ℕ) (y : M'), (t ^ i) y ∈ I → ∃ r ∉ θ, r • y ∈ I := by
    intro i
    induction i with
    | zero => exact fun y hy => ⟨1, hθ.one_notMem, by simpa using hy⟩
    | succ i ih =>
      intro y hy
      obtain ⟨r, hr, h⟩ := ih (t y) (by rwa [pow_succ] at hy)
      obtain ⟨r', hr', h'⟩ := h1 (r • y) (by rwa [map_smul])
      exact ⟨r' * r, fun h => (hθ.mem_or_mem h).elim hr' hr, by rwa [mul_smul]⟩
  have h3 : lengthAt θ (M' ⧸ I) = 0 := lengthAt_eq_zero θ fun y => by
    obtain ⟨y, rfl⟩ := I.mkQ_surjective y
    obtain ⟨i, hi⟩ := h y
    obtain ⟨r, hr, h⟩ := h2 i y hi
    exact ⟨r, hr, (Submodule.Quotient.mk_eq_zero _).2 h⟩
  rw [lengthAt_eq_add θ I, h3, add_zero]
  exact hIM

variable {x : End S M}

theorem lengthAt_ker_pow_ne_top (hx : lengthAt θ (LinearMap.ker x) ≠ ⊤) (n : ℕ) :
    lengthAt θ (LinearMap.ker (x ^ n)) ≠ ⊤ := by
  induction n with
  | zero =>
    rw [pow_zero, End.one_eq_id, LinearMap.ker_id, lengthAt_eq_zero θ fun m =>
      ⟨1, hθ.one_notMem, Subsingleton.elim _ _⟩]
    exact ENat.zero_ne_top
  | succ n ih =>
    have hle : LinearMap.ker (x ^ n) ≤ LinearMap.ker (x ^ (n + 1)) := fun m hm => by
      rw [LinearMap.mem_ker] at hm ⊢
      rw [pow_succ', End.mul_apply, hm, map_zero]
    refine ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨ih, hx⟩) (lengthAt_le_add_of_exact θ
      (f := Submodule.inclusion hle) (g := (x ^ n).restrict (q := LinearMap.ker x) fun m hm => by
        rwa [LinearMap.mem_ker, ← End.mul_apply, ← pow_succ', ← LinearMap.mem_ker]) ?_)
    refine LinearMap.exact_iff.2 ?_
    ext m
    simp [Submodule.range_inclusion, Subtype.ext_iff]

/-- The kernel and the cokernel of an endomorphism differ, at a prime, by the cokernel off the part
where it is nilpotent. -/
theorem lengthAt_quotient_range {n : ℕ} (hn : LinearMap.ker (x ^ (n + 1)) ≤ LinearMap.ker (x ^ n))
    (hx : lengthAt θ (LinearMap.ker x) ≠ ⊤) :
    lengthAt θ (M ⧸ LinearMap.range x) = lengthAt θ (LinearMap.ker x) +
      lengthAt θ (M ⧸ LinearMap.range x ⊔ LinearMap.ker (x ^ n)) := by
  set Γ := LinearMap.ker (x ^ n) with hΓ
  have hΓt := lengthAt_ker_pow_ne_top θ hx n
  have hle : LinearMap.ker x ≤ Γ := fun m hm => hn <| by
    rw [LinearMap.mem_ker] at hm ⊢
    rw [pow_succ, End.mul_apply, hm, map_zero]
  have hmem : ∀ m, x m ∈ Γ ↔ m ∈ Γ := fun m => by
    rw [hΓ, LinearMap.mem_ker, ← End.mul_apply, ← pow_succ]
    refine ⟨fun h => hn h, fun h => ?_⟩
    rw [pow_succ', End.mul_apply, LinearMap.mem_ker.1 h, map_zero]
  let y : End S Γ := x.restrict fun m hm => (hmem m).2 hm
  have h1 := lengthAt_eq_ker_add_range θ y
  have h2 := lengthAt_eq_ker_add_range θ ((LinearMap.range x).mkQ ∘ₗ Γ.subtype)
  have h3 : LinearMap.ker ((LinearMap.range x).mkQ ∘ₗ Γ.subtype) = LinearMap.range y := by
    ext m
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Subtype.ext_iff]
    exact ⟨fun ⟨a, ha⟩ => ⟨⟨a, (hmem a).1 (ha ▸ m.2)⟩, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha⟩⟩
  have h4 : lengthAt θ (LinearMap.ker y) = lengthAt θ (LinearMap.ker x) := by
    rw [← (Submodule.comapSubtypeEquivOfLe hle).lengthAt_eq θ, x.ker_restrict]
  have h5 := lengthAt_eq_add θ (Γ.map (LinearMap.range x).mkQ)
  rw [(Submodule.quotientQuotientEquivQuotientSup _ _).lengthAt_eq θ] at h5
  rw [LinearMap.range_comp, Submodule.range_subtype, h3] at h2
  rw [h1, h4, add_comm] at h2
  have h6 : lengthAt θ (LinearMap.range y) ≠ ⊤ :=
    ne_top_of_le_ne_top hΓt (lengthAt_le_of_injective θ _ (Submodule.subtype_injective _))
  rw [h5, ← ENat.add_right_injective_of_ne_top h6 h2]

end Module
