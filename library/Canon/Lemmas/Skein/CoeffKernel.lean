/-
The kernel of a change of coefficients of a skein module.
-/
import Canon.Lemmas.Skein.ModuleCoeffChange

/-!
# The kernel of a change of coefficients

Along a surjective homomorphism of rings `f : R → R'` whose kernel is the ideal of the multiples
of `t`, the change of coefficients of a skein module is surjective and its kernel consists of the
multiples of `t`: the skein relations over `R'` are images of skein relations over `R`.

## Main results

* `Skein.SkeinModule.coeffChange_surjective`
* `Skein.SkeinModule.coeffChange_eq_zero_iff`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) {R : Type*} [CommRing R] {R' : Type*}
  [CommRing R'] {A : Rˣ} {A' : R'ˣ}

/-- The change of coefficients along a surjective homomorphism is surjective. -/
theorem coeffChange_surjective [T2Space M] (f : R →+* R') (hA : f (A : R) = (A' : R'))
    (hf : Function.Surjective f) : Function.Surjective (coeffChange o f hA) := by
  intro y
  induction y using induction_on with
  | hmk L => exact ⟨mk o R A L, coeffChange_mk o f hA L⟩
  | hadd y y' hy hy' =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hy'
    exact ⟨x + x', map_add _ _ _⟩
  | hsmul r y hy =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨r, rfl⟩ := hf r
    exact ⟨r • x, map_smulₛₗ _ _ _⟩

/-- The skein relations over the target are images of the skein relations over the source. -/
theorem exists_mem_skeinSubmodule_mapRange_eq (f : R →+* R') (hA : f (A : R) = (A' : R'))
    (hf : Function.Surjective f) {w' : LinkClass I M →₀ R'}
    (hw : w' ∈ skeinSubmodule o R' A') :
    ∃ w ∈ skeinSubmodule o R A, Finsupp.mapRange.linearMap f.toSemilinearMap w = w' := by
  have hinv := map_units_inv_of_map_eq f hA
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩
    · exact ⟨_, Submodule.subset_span (Or.inl ⟨Lp, L0, Li, h, rfl⟩),
        mapRange_single_sub_smul_sub_smul f _ _ _ hA hinv⟩
    · exact ⟨_, Submodule.subset_span (Or.inr ⟨L, L', h, rfl⟩),
        mapRange_single_add_smul f _ _ (by rw [map_add, map_mul, map_mul, hA, hinv])⟩
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Submodule.add_mem _ ha hb, map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := hf r
    exact ⟨r • a, Submodule.smul_mem _ _ ha, map_smulₛₗ _ _ _⟩

/-- **The kernel of a change of coefficients** along a surjective homomorphism with kernel `(t)`
consists of the multiples of `t`. -/
theorem coeffChange_eq_zero_iff (f : R →+* R') (hA : f (A : R) = (A' : R'))
    (hf : Function.Surjective f) {t : R} (ht : ∀ r, f r = 0 ↔ ∃ s, r = t * s)
    (x : SkeinModule o R A) : coeffChange o f hA x = 0 ↔ ∃ y, t • y = x := by
  classical
  constructor
  · intro hx
    obtain ⟨v, rfl⟩ := ofFree_surjective o R A x
    obtain ⟨w, hw, hwe⟩ := exists_mem_skeinSubmodule_mapRange_eq o f hA hf
      ((Submodule.Quotient.mk_eq_zero _).1 hx)
    have hc : ∀ c, ∃ s, (v - w) c = t * s := fun c => (ht _).1 <| by
      have := DFunLike.congr_fun hwe c
      rw [Finsupp.sub_apply, map_sub, sub_eq_zero]
      exact this.symm
    choose s hs using hc
    let u : LinkClass I M →₀ R := Finsupp.onFinset (v - w).support
      (fun c => if (v - w) c = 0 then 0 else s c) fun c hc => by
        rw [Finsupp.mem_support_iff]
        exact fun h => hc (if_pos h)
    refine ⟨ofFree o R A u, ?_⟩
    have hu : t • u = v - w := by
      ext c
      simp only [Finsupp.smul_apply, smul_eq_mul, u, Finsupp.onFinset_apply]
      split_ifs with h
      · rw [h, mul_zero]
      · exact (hs c).symm
    rw [← map_smul, hu, map_sub, sub_eq_self]
    exact (Submodule.Quotient.mk_eq_zero _).2 hw
  · rintro ⟨y, rfl⟩
    rw [map_smulₛₗ, (ht t).2 ⟨1, (mul_one t).symm⟩, zero_smul]

end Skein.SkeinModule
