import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.MainEquivalence.Groups.Presentation
import Canon.MainEquivalence.Isogeny

/-!
# Isogenies exist

Let a map between the character lattices of two pinned connected reductive groups be injective of
finite index, and let it match the simple roots and their coroots.  Then it comes from an isogeny of
the pinned groups.

## Main results

* `MainEquivalence.exists_isIsogeny`
-/

noncomputable section

open Set HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {f : X₂ →+ X₁}

/-- A pinned connected reductive group has a based root datum and a frame of root vectors with the
pinning vectors, which generate its Borel subgroup. -/
theorem exists_triangularFrame [ConnectedSpace (PrimeSpectrum H₁)] (h₁ : IsReductive k H₁)
    (P₁ : Pinning k H₁ X₁) : ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X₁ (Module.Dual ℤ X₁))
      (b : R.Base), R.IsReduced ∧ P₁.HasBasedRootDatum R b ∧ ∃ T : TriangularFrame P₁.torus b,
        (T.e = fun i : b.support ↦ P₁.rootVector (R.root i)) ∧ P₁.borel = generatedIdeal
          (LieSubalgebra.lieSpan k (PointDerivation k H₁)
            (range (torusLie P₁.torus) ∪ range T.e)).toSubmodule := by
  have : Algebra.Smooth k H₁ := h₁.1
  obtain ⟨ι, _, R, -, hred, ⟨F⟩⟩ := h₁.exists_rootDecomposition P₁.torus_surjective fun ξ hξ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P₁.torus_surjective P₁.isMaximalTorus
      h₁ hξ
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum
  exact ⟨ι, ‹_›, R, b, hred, hb, P₁.exists_triangularFrame_borel F hb⟩

omit [IsAlgClosed k] [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [Module.Free ℤ X₂]
  [Module.Finite ℤ X₂] in
/-- Additive maps to a field of characteristic zero extend from a subgroup of finite index. -/
theorem surjective_comp (hf : Function.Injective f) [Finite (X₁ ⧸ f.range)] :
    Function.Surjective fun l : X₁ →+ k ↦ l.comp f := fun l ↦ by
  have hn : (f.range.index : k) ≠ 0 := Nat.cast_ne_zero.2 AddSubgroup.index_ne_zero_of_finite
  let e := AddMonoidHom.ofInjective hf
  let g : X₁ →+ f.range := (nsmulAddMonoidHom f.range.index).codRestrict f.range
    fun x ↦ f.range.nsmul_index_mem x
  have hg (x : X₂) : e.symm (g (f x)) = f.range.index • x :=
    e.symm_apply_eq.2 (Subtype.ext (map_nsmul f _ _).symm)
  refine ⟨(AddMonoidHom.mulLeft (f.range.index : k)⁻¹).comp
    (l.comp (e.symm.toAddMonoidHom.comp g)), AddMonoidHom.ext fun x ↦ ?_⟩
  change (f.range.index : k)⁻¹ * l (e.symm (g (f x))) = l x
  rw [hg, map_nsmul, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- **Isogenies exist**: a map of finite index between the character lattices that matches the
simple roots and their coroots comes from an isogeny of the pinned groups. -/
theorem exists_isIsogeny [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
    (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (hf : Function.Injective f)
    (hfin : Finite (X₁ ⧸ f.range)) (hroot : f '' P₂.simpleRoots = P₁.simpleRoots)
    (hcoroot : ∀ α ∈ P₂.simpleRoots, ∀ c, P₁.IsCoroot (f α) c → P₂.IsCoroot α (c.comp f)) :
    ∃ φ, IsIsogeny P₁ P₂ φ f := by
  classical
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  obtain ⟨ι₁, _, R₁, b₁, _, hb₁, T₁, hT₁, hB₁⟩ := exists_triangularFrame h₁ P₁
  obtain ⟨ι₂, _, R₂, b₂, _, hb₂, T₂, hT₂, hB₂⟩ := exists_triangularFrame h₂ P₂
  -- the simple roots
  have h (i : b₁.support) : ∃ j : b₂.support, f (R₂.root j) = R₁.root i := by
    have h : R₁.root i ∈ P₁.simpleRoots := hb₁.image_support ▸ mem_image_of_mem _ i.2
    rw [← hroot, ← hb₂.image_support] at h
    obtain ⟨_, ⟨j, hj, rfl⟩, h⟩ := h
    exact ⟨⟨j, hj⟩, h⟩
  choose σ hσ using h
  have hσi : Function.Injective σ := fun i j h ↦
    Subtype.ext (R₁.root.injective (by rw [← hσ, h, hσ]))
  have hσs : Function.Surjective σ := fun j ↦ by
    have h : f (R₂.root j) ∈ P₁.simpleRoots :=
      hroot ▸ mem_image_of_mem f (hb₂.image_support ▸ mem_image_of_mem _ j.2)
    rw [← hb₁.image_support] at h
    obtain ⟨i, hi, h⟩ := h
    exact ⟨⟨i, hi⟩, Subtype.ext (R₂.root.injective (hf ((hσ _).trans h)))⟩
  have hc (i : b₁.support) : corootMap k R₂ (σ i) = (corootMap k R₁ i).comp f := by
    have h := hb₁.isCoroot i
    rw [← hσ] at h
    have h' := (hb₂.isCoroot (σ i)).unique P₂.toBorelTorus
      (hcoroot _ (hb₂.image_support ▸ mem_image_of_mem _ (σ i).2) _ h)
    exact AddMonoidHom.ext fun x ↦ congrArg (Int.cast : ℤ → k) (DFunLike.congr_fun h' x)
  -- the homomorphism
  let ψ := (AddMonoidAlgebra.mapDomainBialgHom k f).comp P₂.torus
  have hψ (l) : torusLie ψ l = torusLie P₂.torus (l.comp f) := PointDerivation.ext fun a ↦ by
    rw [toForm_torusLie, toForm_torusLie]
    exact characterForm_mapDomainBialgHom f l _
  obtain ⟨φ, ⟨hφt, hφe, -⟩, -⟩ := existsUnique_bialgHom h₁ T₁ ψ (T₂.e ∘ σ) (T₂.f ∘ σ)
    (fun l i ↦ by
      rw [hψ, ← hσ]
      exact T₂.lie_torus_e _ _)
    (fun l i ↦ by
      rw [hψ, ← hσ]
      exact T₂.lie_torus_f _ _)
    fun i j ↦ by
      rw [hψ, ← hc]
      exact (T₂.lie_e_f _ _).trans (if_congr hσi.eq_iff rfl rfl)
  have ht (l) : PointDerivation.map φ (torusLie P₁.torus l) = torusLie P₂.torus (l.comp f) :=
    PointDerivation.ext fun a ↦ (PointDerivation.toForm_map _ _ _).trans <| by
      rw [toForm_torusLie, toForm_torusLie, ← characterForm_mapDomainBialgHom]
      exact congrArg (characterForm l) (DFunLike.congr_fun hφt a)
  refine ⟨φ, hf, hfin, hroot ▸ image_subset_range _ _, fun a ↦ DFunLike.congr_fun hφt a,
    fun a ↦ ?_, fun α a ↦ ?_⟩
  · let v := Sum.elim (torusLie P₁.torus) T₁.e
    let v' := Sum.elim (fun l : X₁ →+ k ↦ torusLie P₂.torus (l.comp f)) (T₂.e ∘ σ)
    have hv : range v = range (torusLie P₁.torus) ∪ range T₁.e := Set.Sum.elim_range _ _
    have hv' : range v' = range (torusLie P₂.torus) ∪ range T₂.e := by
      rw [Set.Sum.elim_range, hσs.range_comp, ← (surjective_comp hf).range_comp]
      rfl
    have hm : ∀ s, PointDerivation.map φ (v s) = v' s := by
      rintro (l | i)
      exacts [ht l, hφe i]
    have hvv (s c) : PointDerivation.toForm k H₁ (v s) (φ c) =
        PointDerivation.toForm k H₂ (v' s) c := by rw [← hm, PointDerivation.toForm_map]
    rw [hB₁, hB₂, ← hv, ← hv', mem_generatedIdeal_lieSpan_range, mem_generatedIdeal_lieSpan_range]
    exact forall_congr' fun w ↦ by rw [wordDistribution_map v v' _ hvv]
  · by_cases hα : α ∈ P₂.simpleRoots
    · rw [← hb₂.image_support] at hα
      obtain ⟨j, hj, rfl⟩ := hα
      obtain ⟨i, hi⟩ := hσs ⟨j, hj⟩
      have h := hφe i
      rw [hT₁, Function.comp_apply, hT₂, hi] at h
      rw [← show (σ i : ι₂) = j from congrArg Subtype.val hi, hσ]
      exact (PointDerivation.toForm_map _ _ _).symm.trans (by rw [h, hi])
    · have h' : f α ∉ P₁.simpleRoots := fun h ↦ by
        rw [← hroot] at h
        obtain ⟨β, hβ, h⟩ := h
        exact hα (hf h ▸ hβ)
      rw [of_not_not fun h ↦ h' ((P₁.rootVector_ne_zero_iff _).1 h),
        of_not_not fun h ↦ hα ((P₂.rootVector_ne_zero_iff _).1 h)]
      simp

end MainEquivalence

end
