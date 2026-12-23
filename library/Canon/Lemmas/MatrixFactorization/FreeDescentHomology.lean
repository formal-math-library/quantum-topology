import Canon.Lemmas.MatrixFactorization.FreeDescent

/-!
# Complexes with a free action and their fixed part

Let a group act semilinearly on the modules over a ring `R`, and let there be an equivariant point
of the group over `R`, as in descent along a free action.

## Main results

* `MatrixFactorization.FreeDescent.quasiIso_iff_fixed`: an equivariant map of complexes is a
  quasi-isomorphism if and only if it is one on the fixed elements.
* `MatrixFactorization.FreeDescent.forall_eq_iff_of_isBaseChange`: the fixed elements of a base
  change of a module over the fixed functions are this module.
-/

noncomputable section

namespace MatrixFactorization.FreeDescent

/-! ### Complexes and their fixed part -/

section Homology

variable {G : Type*} [Group G] {E : Subalgebra ℂ (G → ℂ)} {R : Type*} [CommRing R] [Algebra ℂ R]
  {M : Type*} [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]
  {M' : Type*} [AddCommGroup M'] [Module ℂ M'] [Module R M'] [IsScalarTower ℂ R M']
  {τ : Representation ℂ G R} {c : E →ₐ[ℂ] R} (hc : IsEquivariantPoint τ c)
  {ρ : Representation ℂ G M} (hρ : IsSemilinear E τ ρ)
  {ρ' : Representation ℂ G M'} (hρ' : IsSemilinear E τ ρ')

include hc hρ in
/-- A stable submodule lies in another submodule if its fixed elements do. -/
theorem le_of_fixed {U V : Submodule R M} (hU : ∀ g, ∀ m ∈ U, ρ g m ∈ U)
    (h : ∀ m ∈ U, (∀ g, ρ g m = m) → m ∈ V) : U ≤ V := by
  let κ : Representation ℂ G U :=
    { toFun := fun g =>
        { toFun := fun m => ⟨ρ g m, hU g m m.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add (ρ g) _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul (ρ g) _ _) }
      map_one' := LinearMap.ext fun m => Subtype.ext (by simp)
      map_mul' := fun g h => LinearMap.ext fun m => Subtype.ext (by simp) }
  have hκ : IsSemilinear E τ κ :=
    ⟨fun m => codRestrict_mem_regularMaps (U := U.restrictScalars ℂ) (hρ.regular m)
      fun g => hU g m m.2, fun g r m => Subtype.ext (hρ.rep_smul g r m)⟩
  have hV : Submodule.span R {m : U | ∀ g, κ g m = m} ≤ V.comap U.subtype :=
    Submodule.span_le.2 fun m hm => h m m.2 fun g => congrArg Subtype.val (hm g)
  rw [span_fixed hc hκ] at hV
  exact fun m hm => hV (x := ⟨m, hm⟩) Submodule.mem_top

variable {N N' : Type*} [AddCommGroup N] [AddCommGroup N'] {ι : N →+ M} {ι' : N' →+ M'}
  {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'} {f : M →ₗ[R] M'} {e : N → N} {e' : N' → N'} {k : N → N'}

include hc hρ hρ' in
/-- **A map is a quasi-isomorphism if and only if it is one on the fixed elements.** -/
theorem quasiIso_iff_fixed (hι : Function.Injective ι) (hι' : Function.Injective ι')
    (hN : ∀ m, (∀ g, ρ g m = m) ↔ m ∈ Set.range ι)
    (hN' : ∀ m, (∀ g, ρ' g m = m) ↔ m ∈ Set.range ι')
    (hd : ∀ g m, d (ρ g m) = ρ g (d m)) (hd' : ∀ g m, d' (ρ' g m) = ρ' g (d' m))
    (hf : ∀ g m, f (ρ g m) = ρ' g (f m))
    (he : ∀ x, ι (e x) = d (ι x)) (he' : ∀ x, ι' (e' x) = d' (ι' x))
    (hk : ∀ x, ι' (k x) = f (ι x)) :
    ((∀ x z, d x = 0 → f x = d' z → ∃ w, d w = x) ∧
        ∀ y, d' y = 0 → ∃ x z, d x = 0 ∧ y = f x + d' z) ↔
      (∀ x z, e x = 0 → k x = e' z → ∃ w, e w = x) ∧
        ∀ y, e' y = 0 → ∃ x z, e x = 0 ∧ y = k x + e' z := by
  have h0 : ∀ x, e x = 0 ↔ d (ι x) = 0 := fun x => by rw [← he, map_eq_zero_iff ι hι]
  have h0' : ∀ x, e' x = 0 ↔ d' (ι' x) = 0 := fun x => by rw [← he', map_eq_zero_iff ι' hι']
  have hr : ∀ m, ∃ x, ι x = retract c hρ m := fun m => (hN _).1 fun g => rep_retract hc hρ g m
  have hr' : ∀ m, ∃ x, ι' x = retract c hρ' m := fun m => (hN' _).1 fun g => rep_retract hc hρ' g m
  have hfix : ∀ x, retract c hρ (ι x) = ι x := fun x => retract_of_fixed hρ ((hN _).2 ⟨x, rfl⟩)
  have hfix' : ∀ x, retract c hρ' (ι' x) = ι' x := fun x =>
    retract_of_fixed hρ' ((hN' _).2 ⟨x, rfl⟩)
  refine ⟨fun ⟨hi, hs⟩ => ⟨fun x z hx hz => ?_, fun y hy => ?_⟩,
    fun ⟨hi, hs⟩ => ⟨fun x z hx hz => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨w, hw⟩ := hi (ι x) (ι' z) ((h0 x).1 hx) (by rw [← hk, hz, he'])
    obtain ⟨v, hv⟩ := hr w
    exact ⟨v, hι (by rw [he, hv, map_retract hρ hρ d hd, hw, hfix])⟩
  · obtain ⟨x, z, hx, hz⟩ := hs (ι' y) ((h0' y).1 hy)
    obtain ⟨u, hu⟩ := hr x
    obtain ⟨v, hv⟩ := hr' z
    refine ⟨u, v, (h0 u).2 (by rw [hu, map_retract hρ hρ d hd, hx, map_zero]), hι' ?_⟩
    rw [map_add, hk, he', hu, hv, map_retract hρ hρ' f hf, map_retract hρ' hρ' d' hd', ← map_add,
      ← hz, hfix']
  · refine le_of_fixed hc hρ (U := LinearMap.ker d ⊓ (LinearMap.range d').comap f)
      (V := LinearMap.range d) (fun g m hm => ?_) (fun m hm hg => ?_) ⟨hx, z, hz.symm⟩
    · obtain ⟨hm, z, hz⟩ := hm
      refine ⟨?_, ρ' g z, ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker, hd, LinearMap.mem_ker.1 hm, map_zero]
      · rw [hd', hz, hf]
    · obtain ⟨x, rfl⟩ := (hN m).1 hg
      obtain ⟨hm, z, hz⟩ := hm
      obtain ⟨v, hv⟩ := hr' z
      obtain ⟨w, hw⟩ := hi x v ((h0 x).2 hm) (hι' (by
        rw [hk, he', hv, map_retract hρ' hρ' d' hd', hz, ← hk, hfix']))
      exact ⟨ι w, by rw [← he, hw]⟩
  · have := le_of_fixed hc hρ' (U := LinearMap.ker d')
      (V := (LinearMap.ker d).map f ⊔ LinearMap.range d') (fun g m hm => ?_) (fun m hm hg => ?_) hy
    · obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, rfl⟩, hxz⟩ := Submodule.mem_sup.1 this
      exact ⟨x, z, hx, hxz.symm⟩
    · rw [LinearMap.mem_ker, hd', LinearMap.mem_ker.1 hm, map_zero]
    · obtain ⟨y, rfl⟩ := (hN' m).1 hg
      obtain ⟨x, z, hx, hz⟩ := hs y ((h0' y).2 hm)
      exact Submodule.mem_sup.2 ⟨_, ⟨ι x, (h0 x).1 hx, rfl⟩, _, ⟨ι' z, rfl⟩, by
        rw [← hk, ← he', ← map_add, ← hz]⟩

end Homology

/-! ### The fixed part of a base change -/

section BaseChange

variable {G : Type*} [Group G] {E : Subalgebra ℂ (G → ℂ)} {A R : Type*} [CommRing A] [CommRing R]
  [Algebra ℂ R] [Algebra A R] {N : Type*} [AddCommGroup N] [Module A N]
  {M : Type*} [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] [Module A M]
  [IsScalarTower A R M] {τ : Representation ℂ G R} {c : E →ₐ[ℂ] R} (hc : IsEquivariantPoint τ c)
  (hτ : IsSemilinear E τ τ) {ρ : Representation ℂ G M} (hρ : IsSemilinear E τ ρ)
  (hA : ∀ r : R, (∀ g, τ g r = r) ↔ r ∈ Set.range (algebraMap A R))
  {ι : N →ₗ[A] M} (hι : IsBaseChange R ι)

include hc hτ hρ hA hι in
/-- The fixed elements of a base change are the given module. -/
theorem forall_eq_iff_of_isBaseChange (h : ∀ g x, ρ g (ι x) = ι x) (m : M) :
    (∀ g, ρ g m = m) ↔ m ∈ Set.range ι := by
  refine ⟨fun hm => ?_, fun ⟨x, hx⟩ g => hx ▸ h g x⟩
  suffices H : ∀ r : R, retract c hρ (r • m) ∈ Set.range ι by
    simpa [retract_of_fixed (c := c) hρ hm] using H 1
  clear hm
  refine hι.inductionOn m (fun m => ∀ r : R, retract c hρ (r • m) ∈ Set.range ι) (fun r => ?_)
    (fun x r => ?_) (fun s m hm r => ?_) fun m m' hm hm' r => ?_
  · exact ⟨0, by simp⟩
  · obtain ⟨a, ha⟩ := (hA _).1 fun g => rep_retract hc hτ g r
    exact ⟨a • x, by
      rw [retract_smul hρ hτ, ← ha, retract_of_fixed hρ fun g => h g x, algebraMap_smul, map_smul]⟩
  · rw [smul_smul]
    exact hm _
  · obtain ⟨x, hx⟩ := hm r
    obtain ⟨x', hx'⟩ := hm' r
    exact ⟨x + x', by rw [map_add, hx, hx', smul_add, map_add]⟩

omit [Module ℂ M] [IsScalarTower ℂ R M] in
include hc hτ hA hι in
/-- A module over the fixed functions embeds in its base change. -/
theorem injective_of_isBaseChange (hinj : Function.Injective (algebraMap A R)) :
    Function.Injective ι := fun x y h => by
  refine injective_one_tmul hc hτ hA hinj (hι.equiv.injective ?_)
  simpa using h

end BaseChange

end MatrixFactorization.FreeDescent
