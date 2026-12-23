import Canon.Lemmas.MainEquivalence.Groups.IsogenyCoweights
import Canon.Lemmas.MainEquivalence.Groups.ProductPositiveRoots

/-!
# The projections of a product of pinned groups

The projection of a product of pinned groups to a factor maps root vectors to root vectors or zero.
The roots of the factor are the roots of the product that do not map to zero, and the sum of the
positive coroots of the factor is that of the product on its characters.

## Main definitions

* `MainEquivalence.IsFactor`: projections of pinned groups.

## Main results

* `MainEquivalence.IsFactor.finsum_positiveCoroots`: sums of positive coroots.
* `MainEquivalence.IsProduct.isFactor_left`, `MainEquivalence.IsProduct.isFactor_right`: the two
  projections of a product.
-/

noncomputable section

open HopfAlgebra TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- **A projection of pinned groups** `G → G'`, given by `φ` on functions and by `f` on characters:
the map `g` restricts characters to the factor `G'`, the roots of the factor are those roots whose
root vectors do not map to zero, and they have the same coroots. -/
structure IsFactor {H H' X X' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
    [HopfAlgebra k H'] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X']
    [Module.Free ℤ X'] [Module.Finite ℤ X'] (P : Pinning k H X) (P' : Pinning k H' X')
    (φ : H' →ₐc[k] H) (f : X' →+ X) (g : X →+ X') : Prop where
  apply_apply : ∀ x, g (f x) = x
  torus_apply : ∀ a, P.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P'.torus a)
  mem_positiveRoots_iff : ∀ α, f α ∈ P.positiveRoots ↔ α ∈ P'.positiveRoots
  mem_simpleRoots_iff : ∀ α, f α ∈ P.simpleRoots ↔ α ∈ P'.simpleRoots
  isCoroot : ∀ α c, P'.IsCoroot α c → P.IsCoroot (f α) (c.comp g)
  eq_zero_of_map : ∀ α ≠ 0, ∀ ξ ∈ P.weightSpace (f α), PointDerivation.map φ ξ = 0 → ξ = 0
  map_eq_zero : ∀ β ∈ P.roots, β ∉ Set.range f → ∀ ξ ∈ P.weightSpace β,
    PointDerivation.map φ ξ = 0

namespace IsFactor

variable {H H' X X' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X'] [Module.Free ℤ X']
  [Module.Finite ℤ X'] {P : Pinning k H X} {P' : Pinning k H' X'} {φ : H' →ₐc[k] H} {f : X' →+ X}
  {g : X →+ X'} (h : IsFactor P P' φ f g)

include h

theorem map_torusLie (l : X →+ k) :
    PointDerivation.map φ (torusLie P.torus l) = torusLie P'.torus (l.comp f) :=
  PointDerivation.ext fun a => by
    rw [PointDerivation.toForm_map, toForm_torusLie, toForm_torusLie, h.torus_apply,
      characterForm_mapDomainBialgHom]

/-- Root vectors of the factor are images of root vectors. -/
theorem map_mem_weightSpace [Algebra.FiniteType k H] [Algebra.FiniteType k H'] {α : X'}
    {ξ : PointDerivation k H} (hξ : ξ ∈ P.weightSpace (f α)) :
    PointDerivation.map φ ξ ∈ P'.weightSpace α := by
  refine P'.mem_weightSpace_iff_forall_lie.2 fun l => ?_
  have hl : (l.comp g).comp f = l := AddMonoidHom.ext fun x => congrArg l (h.apply_apply x)
  have := congrArg (PointDerivation.map φ) (P.mem_weightSpace_iff_forall_lie.1 hξ (l.comp g))
  rwa [LieHom.map_lie, h.map_torusLie, map_smul, hl, AddMonoidHom.comp_apply, h.apply_apply] at this

/-- The coroots of the other roots vanish on the characters of the factor. -/
theorem comp_eq_zero [Algebra.FiniteType k H] {β : X} {c : X →+ ℤ} (hc : P.IsCoroot β c)
    (hβ : β ∉ Set.range f) : c.comp f = 0 := by
  have hc' : PointDerivation.map φ (P.cocharacterDerivation c) = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker (PointDerivation.map φ).toLinearMap)).2 ?_ hc.2.2
    rintro _ ⟨x, hx, y, -, rfl⟩
    exact (LieHom.map_lie _ x y).trans (by rw [h.map_eq_zero _ hc.1 hβ x hx, zero_lie])
  rw [P.cocharacterDerivation_eq_torusLie, torusLieHom_apply, h.map_torusLie] at hc'
  have h0 := torusLieHom_injective P'.torus P'.torus_surjective
    (hc'.trans (map_zero (torusLieHom P'.torus)).symm)
  exact AddMonoidHom.ext fun t ↦ Int.cast_injective (α := k)
    ((DFunLike.congr_fun h0 t).trans Int.cast_zero.symm)

/-- **The sum of the positive coroots of a factor** is that of the group on its characters. -/
theorem finsum_positiveCoroots [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H')]
    (h' : IsReductive k H') (x : X') :
    ∑ᶠ c ∈ P.positiveCoroots, c (f x) = ∑ᶠ c ∈ P'.positiveCoroots, c x := by
  have : Algebra.Smooth k H' := h'.1
  have hinj : Function.Injective fun c : X' →+ ℤ => c.comp g := fun c d hcd =>
    AddMonoidHom.ext fun x => by
      have := DFunLike.congr_fun hcd (f x)
      simpa only [AddMonoidHom.comp_apply, h.apply_apply] using this
  have hS : P.positiveCoroots ∩ Function.support (fun c => c (f x)) =
      (fun c : X' →+ ℤ => c.comp g) '' P'.positiveCoroots ∩
        Function.support (fun c => c (f x)) := by
    ext c
    refine and_congr_left fun hx => ⟨?_, ?_⟩
    · rintro ⟨β, hβ, hc⟩
      by_cases hf : β ∈ Set.range f
      · obtain ⟨α, rfl⟩ := hf
        have hα := (h.mem_positiveRoots_iff α).1 hβ
        obtain ⟨d, hd⟩ := exists_isCoroot h' (P'.positiveRoots_subset hα)
        exact ⟨d, ⟨α, hα, hd⟩, BorelTorus.IsCoroot.unique _ (h.isCoroot _ _ hd) hc⟩
      · exact (hx (DFunLike.congr_fun (h.comp_eq_zero hc hf) x)).elim
    · rintro ⟨d, ⟨α, hα, hd⟩, rfl⟩
      exact ⟨f α, (h.mem_positiveRoots_iff α).2 hα, h.isCoroot _ _ hd⟩
  rw [finsum_mem_inter_support_eq _ _ _ hS, finsum_mem_image hinj.injOn]
  exact finsum_congr fun c => finsum_congr fun _ => congrArg c (h.apply_apply x)

end IsFactor

namespace IsProduct

variable {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ X : Type u} [AddCommGroup X₁]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P₁ : Pinning k H₁ X₁}
  {P₂ : Pinning k H₂ X₂} {P : Pinning k (H₁ ⊗[k] H₂) X} {j₁ : X₁ →+ X} {j₂ : X₂ →+ X}
  (h : IsProduct P₁ P₂ P j₁ j₂)

include h

variable [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]

/-- A root vector of the first factor has no component in the second one. -/
theorem map_includeRight_eq_zero {α : X₁} (hα : α ≠ 0) {ξ : PointDerivation k (H₁ ⊗[k] H₂)}
    (hξ : ξ ∈ P.weightSpace (j₁ α)) :
    PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂) ξ = 0 := by
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  obtain ⟨m, hm⟩ := FDComod.exists_apply_ne (k := k) hα
  obtain ⟨l, hl₁, hl₂⟩ := h.exists_comp_eq m 0
  have hl := congrArg (PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂))
    (P.mem_weightSpace_iff_forall_lie.1 hξ l)
  rw [LieHom.map_lie, h.map_includeRight_torusLie, hl₂, ← torusLieHom_apply, map_zero, zero_lie,
    map_smul] at hl
  exact (smul_eq_zero.1 hl.symm).resolve_left fun h0 ↦
    hm (((DFunLike.congr_fun hl₁ α).symm.trans h0).trans (map_zero m).symm)

/-- A root vector of the second factor has no component in the first one. -/
theorem map_includeLeft_eq_zero {α : X₂} (hα : α ≠ 0) {ξ : PointDerivation k (H₁ ⊗[k] H₂)}
    (hξ : ξ ∈ P.weightSpace (j₂ α)) :
    PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂) ξ = 0 := by
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  obtain ⟨m, hm⟩ := FDComod.exists_apply_ne (k := k) hα
  obtain ⟨l, hl₁, hl₂⟩ := h.exists_comp_eq 0 m
  have hl := congrArg (PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂))
    (P.mem_weightSpace_iff_forall_lie.1 hξ l)
  rw [LieHom.map_lie, h.map_includeLeft_torusLie, hl₁, ← torusLieHom_apply, map_zero, zero_lie,
    map_smul] at hl
  exact (smul_eq_zero.1 hl.symm).resolve_left fun h0 ↦
    hm (((DFunLike.congr_fun hl₂ α).symm.trans h0).trans (map_zero m).symm)

/-- The positive roots of the first factor are those that are positive for the product. -/
theorem mem_positiveRoots_left_iff {α : X₁} : j₁ α ∈ P.positiveRoots ↔ α ∈ P₁.positiveRoots := by
  refine ⟨fun hα => ?_, h.mem_positiveRoots_left⟩
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  have hα₀ : α ≠ 0 := fun h0 => hα.1 (by rw [h0, map_zero])
  obtain ⟨ξ, ⟨hξ, hb⟩, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  refine ⟨hα₀, (Submodule.ne_bot_iff _).2
    ⟨PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂) ξ, ⟨?_, ?_⟩, fun h0' => h0 ?_⟩⟩
  · refine P₁.mem_weightSpace_iff_forall_lie.2 fun l => ?_
    obtain ⟨l', hl, -⟩ := h.exists_comp_eq l 0
    have := congrArg (PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂))
      (P.mem_weightSpace_iff_forall_lie.1 hξ l')
    rwa [LieHom.map_lie, h.map_includeLeft_torusLie, map_smul, hl,
      show l' (j₁ α) = l α from DFunLike.congr_fun hl α] at this
  · refine P₁.mem_borelLie.2 fun a ha => P.mem_borelLie.1 hb _ ?_
    rw [h.borel_eq]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)
  · exact eq_of_map_include_eq (h0'.trans (map_zero _).symm)
      ((h.map_includeRight_eq_zero hα₀ hξ).trans (map_zero _).symm)

/-- The positive roots of the second factor are those that are positive for the product. -/
theorem mem_positiveRoots_right_iff {α : X₂} : j₂ α ∈ P.positiveRoots ↔ α ∈ P₂.positiveRoots := by
  refine ⟨fun hα => ?_, h.mem_positiveRoots_right⟩
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  have hα₀ : α ≠ 0 := fun h0 => hα.1 (by rw [h0, map_zero])
  obtain ⟨ξ, ⟨hξ, hb⟩, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  refine ⟨hα₀, (Submodule.ne_bot_iff _).2
    ⟨PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂) ξ, ⟨?_, ?_⟩, fun h0' => h0 ?_⟩⟩
  · refine P₂.mem_weightSpace_iff_forall_lie.2 fun l => ?_
    obtain ⟨l', -, hl⟩ := h.exists_comp_eq 0 l
    have := congrArg (PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂))
      (P.mem_weightSpace_iff_forall_lie.1 hξ l')
    rwa [LieHom.map_lie, h.map_includeRight_torusLie, map_smul, hl,
      show l' (j₂ α) = l α from DFunLike.congr_fun hl α] at this
  · refine P₂.mem_borelLie.2 fun a ha => P.mem_borelLie.1 hb _ ?_
    rw [h.borel_eq]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha)
  · exact eq_of_map_include_eq ((h.map_includeLeft_eq_zero hα₀ hξ).trans (map_zero _).symm)
      (h0'.trans (map_zero _).symm)

/-- **The projection to the first factor.** -/
theorem isFactor_left : IsFactor P P₁ (FDComod.includeLeftBialgHom k H₁ H₂) j₁
    ((AddMonoidHom.fst X₁ X₂).comp (AddEquiv.ofBijective _ h.bijective).symm.toAddMonoidHom) := by
  have he (x y) : (AddEquiv.ofBijective _ h.bijective).symm (j₁ x + j₂ y) = (x, y) :=
    (AddEquiv.ofBijective _ h.bijective).symm_apply_apply (x, y)
  have he₁ (x) : (AddEquiv.ofBijective _ h.bijective).symm (j₁ x) = (x, 0) := by simpa using he x 0
  have he₂ (y) : (AddEquiv.ofBijective _ h.bijective).symm (j₂ y) = (0, y) := by simpa using he 0 y
  refine ⟨fun x => congrArg Prod.fst (he₁ x), fun a => ?_, fun α => h.mem_positiveRoots_left_iff,
    fun α => ?_, fun α c hc => h.isCoroot_left hc ?_ ?_, fun α hα ξ hξ h0 => ?_,
    fun β hβ hr ξ hξ => ?_⟩
  · exact (h.torus_tmul a 1).trans (by rw [map_one, map_one, mul_one])
  · rw [← P.rootVector_ne_zero_iff, ← P₁.rootVector_ne_zero_iff, h.rootVector_left_eq,
      map_ne_zero_iff _ injective_map_leftFactor]
  · exact AddMonoidHom.ext fun x => congrArg (fun p => c p.1) (he₁ x)
  · exact AddMonoidHom.ext fun y => (congrArg (fun p => c p.1) (he₂ y)).trans (map_zero c)
  · exact eq_of_map_include_eq (h0.trans (map_zero _).symm)
      ((h.map_includeRight_eq_zero hα hξ).trans (map_zero _).symm)
  · obtain ⟨α, rfl⟩ | ⟨α, rfl⟩ := h.exists_eq_of_mem_roots hβ
    · exact (hr ⟨α, rfl⟩).elim
    · exact h.map_includeLeft_eq_zero (fun h0 => hβ.1 (by rw [h0, map_zero])) hξ

/-- **The projection to the second factor.** -/
theorem isFactor_right : IsFactor P P₂ (FDComod.includeRightBialgHom k H₁ H₂) j₂
    ((AddMonoidHom.snd X₁ X₂).comp (AddEquiv.ofBijective _ h.bijective).symm.toAddMonoidHom) := by
  have he (x y) : (AddEquiv.ofBijective _ h.bijective).symm (j₁ x + j₂ y) = (x, y) :=
    (AddEquiv.ofBijective _ h.bijective).symm_apply_apply (x, y)
  have he₁ (x) : (AddEquiv.ofBijective _ h.bijective).symm (j₁ x) = (x, 0) := by simpa using he x 0
  have he₂ (y) : (AddEquiv.ofBijective _ h.bijective).symm (j₂ y) = (0, y) := by simpa using he 0 y
  refine ⟨fun x => congrArg Prod.snd (he₂ x), fun a => ?_, fun α => h.mem_positiveRoots_right_iff,
    fun α => ?_, fun α c hc => h.isCoroot_right hc ?_ ?_, fun α hα ξ hξ h0 => ?_,
    fun β hβ hr ξ hξ => ?_⟩
  · exact (h.torus_tmul 1 a).trans (by rw [map_one, map_one, one_mul])
  · rw [← P.rootVector_ne_zero_iff, ← P₂.rootVector_ne_zero_iff, h.rootVector_right_eq,
      map_ne_zero_iff _ injective_map_rightFactor]
  · exact AddMonoidHom.ext fun x => (congrArg (fun p => c p.2) (he₁ x)).trans (map_zero c)
  · exact AddMonoidHom.ext fun y => congrArg (fun p => c p.2) (he₂ y)
  · exact eq_of_map_include_eq ((h.map_includeLeft_eq_zero hα hξ).trans (map_zero _).symm)
      (h0.trans (map_zero _).symm)
  · obtain ⟨α, rfl⟩ | ⟨α, rfl⟩ := h.exists_eq_of_mem_roots hβ
    · exact h.map_includeRight_eq_zero (fun h0 => hβ.1 (by rw [h0, map_zero])) hξ
    · exact (hr ⟨α, rfl⟩).elim

end IsProduct

end MainEquivalence

end
