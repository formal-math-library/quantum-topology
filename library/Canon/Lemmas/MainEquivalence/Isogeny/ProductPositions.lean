import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitWeight
import Canon.Lemmas.MainEquivalence.Groups.DiagonalExchange
import Canon.Lemmas.MainEquivalence.Groups.IsogenyCoweights
import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.Isogeny.KeptPositions

/-!
# The inclusion of a factor of a product keeps positions

The points of a product of two groups are products of points of the factors, which commute. The
simple coroots of a product of pinned reductive groups are those of the factors. So the inclusion of
a factor keeps positions.

## Main results

* `HopfAlgebra.BorelTorus.dominanceLE_iff_mem_closure`: the dominance order and simple coroots.
* `MainEquivalence.exists_mul_factors`, `MainEquivalence.commute_imagePoint_factors`: points of a
  product.
* `MainEquivalence.IsProduct.keepsPositions_left`, `MainEquivalence.IsProduct.keepsPositions_right`:
  the inclusions of the factors keep positions.
-/

noncomputable section

universe u

open AlgebraicGeometry Coalgebra HopfAlgebra ClassicalLanglands LanglandsStatement LanglandsTheory
  TensorProduct
open FDComod (includeLeftBialgHom includeRightBialgHom)
open scoped PowerSeries LaurentSeries

/-- The dominance order is given by the sums of simple coroots. -/
theorem HopfAlgebra.BorelTorus.dominanceLE_iff_mem_closure {k H Λ : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
    (B : BorelTorus k H Λ) {l m : Λ →+ ℤ} : B.DominanceLE l m ↔
      m - l ∈ AddSubmonoid.closure {c | ∃ α ∈ B.simpleRoots, B.IsCoroot α c} := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, -, -, -, _, hev, -, -, -, hb, hpos⟩ := B.exists_cellDatum hH
  refine ⟨fun h => AddSubmonoid.closure_mono ?_ ((BorelTorus.dominanceLE_iff hev hb hpos).1 h),
    fun h => AddSubmonoid.closure_mono
      (fun c hc => hc.imp fun α hα => ⟨B.simpleRoots_subset hα.1, hα.2⟩) h⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨_, hb.image_support ▸ Set.mem_image_of_mem _ hi, BorelTorus.isCoroot_coroot hev hb i⟩

namespace MainEquivalence

section Points

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {R : Type u} [CommRing R] [Algebra k R]

/-- Points of a product are determined by their components. -/
theorem eq_of_imagePoint_include {p q : Points k (H₁ ⊗[k] H₂) R}
    (h₁ : imagePoint (includeLeftBialgHom k H₁ H₂) R p =
      imagePoint (includeLeftBialgHom k H₁ H₂) R q)
    (h₂ : imagePoint (includeRightBialgHom k H₁ H₂) R p =
      imagePoint (includeRightBialgHom k H₁ H₂) R q) : p = q :=
  Points.toAlgHom_injective (Algebra.TensorProduct.ext (congrArg Points.toAlgHom h₁)
    (congrArg Points.toAlgHom h₂))

/-- The first component of a point of the first factor. -/
theorem imagePoint_includeLeft_leftFactor (p : Points k H₁ R) :
    imagePoint (includeLeftBialgHom k H₁ H₂) R (imagePoint (leftFactor k H₁ H₂) R p) = p :=
  Points.toAlgHom_injective (AlgHom.ext fun a => by
    change p.toAlgHom (leftFactor k H₁ H₂ (a ⊗ₜ 1)) = p.toAlgHom a
    rw [leftFactor_tmul, Bialgebra.counit_one, one_smul])

/-- The second component of a point of the first factor. -/
theorem imagePoint_includeRight_leftFactor (p : Points k H₁ R) :
    imagePoint (includeRightBialgHom k H₁ H₂) R (imagePoint (leftFactor k H₁ H₂) R p) = 1 :=
  Points.toAlgHom_injective (AlgHom.ext fun a => by
    change p.toAlgHom (leftFactor k H₁ H₂ (1 ⊗ₜ a)) = _
    rw [leftFactor_tmul, map_smul, map_one]
    exact (Algebra.algebraMap_eq_smul_one _).symm)

/-- The second component of a point of the second factor. -/
theorem imagePoint_includeRight_rightFactor (p : Points k H₂ R) :
    imagePoint (includeRightBialgHom k H₁ H₂) R (imagePoint (rightFactor k H₁ H₂) R p) = p :=
  Points.toAlgHom_injective (AlgHom.ext fun a => by
    change p.toAlgHom (rightFactor k H₁ H₂ (1 ⊗ₜ a)) = p.toAlgHom a
    rw [rightFactor_tmul, Bialgebra.counit_one, one_smul])

/-- The first component of a point of the second factor. -/
theorem imagePoint_includeLeft_rightFactor (p : Points k H₂ R) :
    imagePoint (includeLeftBialgHom k H₁ H₂) R (imagePoint (rightFactor k H₁ H₂) R p) = 1 :=
  Points.toAlgHom_injective (AlgHom.ext fun a => by
    change p.toAlgHom (rightFactor k H₁ H₂ (a ⊗ₜ 1)) = _
    rw [rightFactor_tmul, map_smul, map_one]
    exact (Algebra.algebraMap_eq_smul_one _).symm)

/-- Points of the factors commute in the product. -/
theorem commute_imagePoint_factors (a : Points k H₁ R) (b : Points k H₂ R) :
    Commute (imagePoint (leftFactor k H₁ H₂) R a) (imagePoint (rightFactor k H₁ H₂) R b) :=
  eq_of_imagePoint_include
    (by simp only [map_mul, imagePoint_includeLeft_rightFactor, mul_one, one_mul])
    (by simp only [map_mul, imagePoint_includeRight_leftFactor, mul_one, one_mul])

/-- **The points of a product** are products of points of the factors. -/
theorem exists_mul_factors (p : Points k (H₁ ⊗[k] H₂) R) :
    ∃ (a : Points k H₁ R) (b : Points k H₂ R),
      imagePoint (leftFactor k H₁ H₂) R a * imagePoint (rightFactor k H₁ H₂) R b = p :=
  ⟨imagePoint (includeLeftBialgHom k H₁ H₂) R p, imagePoint (includeRightBialgHom k H₁ H₂) R p,
    eq_of_imagePoint_include
      (by rw [map_mul, imagePoint_includeLeft_leftFactor, imagePoint_includeLeft_rightFactor,
        mul_one])
      (by rw [map_mul, imagePoint_includeRight_leftFactor, imagePoint_includeRight_rightFactor,
        one_mul])⟩

end Points

section Factor

variable {k H₁ H₂ H Λ₁ Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P₁ : Pinning k H₁ Λ₁} {P : Pinning k H Λ}
  {φ : H →ₐc[k] H₁} {ψ : H →ₐc[k] H₂} {f : Λ →+ Λ₁} {j : Λ₁ →+ Λ}

/-- A group whose points are products with points of a second group that commute with it keeps
positions, if its simple coroots are simple coroots and the other ones vanish on its characters. -/
theorem keepsPositions_of_factor (h₁ : IsReductive k H₁) (hH : IsReductive k H)
    (ht : ∀ a, P₁.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P.torus a))
    (hf : f.comp j = .id _) (hj : ∀ α ∈ P₁.simpleRoots, j α ∈ P.simpleRoots)
    (hs : ∀ α ∈ P.simpleRoots, (∃ β ∈ P₁.simpleRoots, j β = α) ∨
      f α = 0 ∧ ∃ c, P.IsCoroot α c ∧ c.comp j = 0)
    (hc : ∀ α c, P₁.IsCoroot α c → P.IsCoroot (j α) (c.comp f))
    (hp : ∀ {R : Type u} [CommRing R] [Algebra k R] (p : Points k H R),
      ∃ (a : Points k H₁ R) (b : Points k H₂ R), imagePoint φ R a * imagePoint ψ R b = p)
    (hp' : ∀ {R : Type u} [CommRing R] [Algebra k R] (a : Points k H₁ R) (b : Points k H₂ R),
      Commute (imagePoint φ R a) (imagePoint ψ R b)) :
    KeepsPositions P₁ P φ f := by
  have hfj (x) : f (j x) = x := DFunLike.congr_fun hf x
  have hd {l : Λ₁ →+ ℤ} : P.IsDominant (l.comp f) ↔ P₁.IsDominant l := by
    refine ⟨fun h => BorelTorus.isDominant_of_forall_simpleRoots h₁ _ fun β hβ => ?_, fun h =>
      BorelTorus.isDominant_of_forall_simpleRoots hH _ fun α hα => ?_⟩
    · have := h _ (P.simpleRoots_subset (hj β hβ))
      rwa [AddMonoidHom.comp_apply, hfj] at this
    · obtain ⟨β, hβ, rfl⟩ | ⟨h0, -⟩ := hs α hα
      · rw [AddMonoidHom.comp_apply, hfj]
        exact h _ (P₁.simpleRoots_subset hβ)
      · rw [AddMonoidHom.comp_apply, h0, map_zero]
  have hco {α c} (hα : α ∈ P.simpleRoots) (h : P.IsCoroot α c) :
      (∃ β ∈ P₁.simpleRoots, P₁.IsCoroot β (c.comp j) ∧ (c.comp j).comp f = c) ∨
        c.comp j = 0 := by
    obtain ⟨β, hβ, rfl⟩ | ⟨-, d, hd, hd'⟩ := hs α hα
    · obtain ⟨d, hd⟩ := exists_isCoroot h₁ (P₁.positiveRoots_subset (P₁.simpleRoots_subset hβ))
      obtain rfl := (hc _ _ hd).unique _ h
      rw [AddMonoidHom.comp_assoc, hf, AddMonoidHom.comp_id]
      exact .inl ⟨β, hβ, hd, rfl⟩
    · exact .inr (hd.unique _ h ▸ hd')
  let J : (Λ →+ ℤ) →+ Λ₁ →+ ℤ := AddMonoidHom.compHom' j
  let F : (Λ₁ →+ ℤ) →+ Λ →+ ℤ := AddMonoidHom.compHom' f
  have hJF (l) : J (F l) = l := by
    change (l.comp f).comp j = l
    rw [AddMonoidHom.comp_assoc, hf, AddMonoidHom.comp_id]
  let S := AddSubmonoid.closure {c | ∃ α ∈ P.simpleRoots, P.IsCoroot α c}
  let S₁ := AddSubmonoid.closure {c | ∃ α ∈ P₁.simpleRoots, P₁.IsCoroot α c}
  have hJ : S ≤ S₁.comap J := AddSubmonoid.closure_le.2 fun c ⟨α, hα, h⟩ => by
    obtain ⟨β, hβ, h, -⟩ | h := hco hα h
    · exact AddSubmonoid.subset_closure ⟨β, hβ, h⟩
    · exact (congrArg (· ∈ S₁) h).mpr (zero_mem _)
  have hF : S₁ ≤ S.comap F := AddSubmonoid.closure_le.2 fun c ⟨β, hβ, h⟩ =>
    AddSubmonoid.subset_closure ⟨_, hj β hβ, hc _ _ h⟩
  have hI : S ≤ S.comap (.id _ - F.comp J) := AddSubmonoid.closure_le.2 fun c ⟨α, hα, h⟩ => by
    change c - F (J c) ∈ S
    obtain ⟨-, -, -, h⟩ | h' := hco hα h
    · rw [show F (J c) = c from h, sub_self]
      exact zero_mem _
    · rw [show J c = 0 from h', map_zero, sub_zero]
      exact AddSubmonoid.subset_closure ⟨α, hα, h⟩
  refine ⟨ht, fun l m h => (hJF l).symm.trans ((congrArg J h).trans (hJF m)), hd, fun {l m} => ?_,
    fun {l m} hl h => ⟨J l, ?_⟩, fun K _ _ _ l p => ?_⟩
  · rw [BorelTorus.dominanceLE_iff_mem_closure hH, BorelTorus.dominanceLE_iff_mem_closure h₁]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : J (F m - F l) ∈ S₁ := hJ h
      rwa [map_sub, hJF, hJF] at this
    · have : F (m - l) ∈ S := hF h
      rwa [map_sub] at this
  · have h₀ : P.IsDominant (l - F (J l)) :=
      BorelTorus.isDominant_of_forall_simpleRoots hH _ fun α hα => by
        change 0 ≤ l α - l (j (f α))
        obtain ⟨β, -, rfl⟩ | ⟨h0, -⟩ := hs α hα
        · rw [hfj, sub_self]
        · rw [h0, map_zero, map_zero, sub_zero]
          exact hl α (P.simpleRoots_subset hα)
    refine (sub_eq_zero.1 (Grassmannian.eq_zero_of_dominanceLE_zero _ hH h₀ ?_)).symm
    rw [BorelTorus.dominanceLE_iff_mem_closure hH] at h ⊢
    have : F m - l - F (J (F m - l)) ∈ S := hI h
    rw [map_sub, map_sub, hJF] at this
    convert this using 1
    abel
  · obtain ⟨a, b, rfl⟩ := hp p
    have hl : imagePoint φ K⸨X⸩ (loopTranslation P₁.toBorelTorus l K) =
        loopTranslation P.toBorelTorus (l.comp f) K := by
      refine Points.toAlgHom_injective (AlgHom.ext fun a => ?_)
      have hl : AddMonoidAlgebra.mapDomainBialgHom k l (P₁.torus (φ a)) =
          AddMonoidAlgebra.mapDomainBialgHom k (l.comp f) (P.torus a) := by
        rw [ht, AddMonoidAlgebra.mapDomainBialgHom_comp]
        rfl
      exact congrArg (AddMonoidAlgebra.lift k K⸨X⸩ ℤ ((Units.coeHom _).comp (zpowersHom _ _))) hl
    refine ⟨ArcGroup.toLoopGroup k H₁ K a * loopTranslation P₁.toBorelTorus l K,
      (imagePoint ψ _ b)⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, ← hl, mul_assoc, mul_assoc]
    exact congrArg₂ _ (imagePoint_pointsMap φ _ a) ((eq_mul_inv_of_mul_eq
      (hp' (loopTranslation P₁.toBorelTorus l K) (ArcGroup.toLoopGroup k H₂ K b)).eq).trans
      (mul_assoc _ _ _))

end Factor

section Product

variable {k H₁ H₂ Λ₁ Λ₂ Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {P : Pinning k (H₁ ⊗[k] H₂) Λ} {j₁ : Λ₁ →+ Λ}
  {j₂ : Λ₂ →+ Λ}

/-- **The inclusion of the first factor keeps positions.** -/
theorem IsProduct.keepsPositions_left (h : IsProduct P₁ P₂ P j₁ j₂) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) {f : Λ →+ Λ₁} (hf₁ : f.comp j₁ = .id _) (hf₂ : f.comp j₂ = 0) :
    KeepsPositions P₁ P (leftFactor k H₁ H₂) f := by
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  obtain ⟨hH, _⟩ := isReductive_tensorProduct h₁ h₂
  obtain ⟨q₁, q₂, h₁₁, h₂₁, h₁₂, h₂₂, -⟩ := exists_projections h.bijective
  refine keepsPositions_of_factor h₁ hH (fun a => ?_) hf₁
    (fun β hβ => h.simpleRoots_eq ▸ .inl ⟨β, hβ, rfl⟩) (fun α hα => ?_)
    (fun α c hc => h.isCoroot_left hc ?_ ?_) exists_mul_factors commute_imagePoint_factors
  · induction a using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [leftFactor_tmul, h.torus_tmul, map_mul, map_smul,
        AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom,
        AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, hf₁, hf₂, mapDomainBialgHom_zero,
        CoalgHomClass.counit_comp_apply, mul_comm, ← Algebra.smul_def]
      simp
  · obtain ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ := h.simpleRoots_eq ▸ hα
    · exact .inl ⟨β, hβ, rfl⟩
    · obtain ⟨c, hc⟩ := exists_isCoroot h₂ (P₂.positiveRoots_subset (P₂.simpleRoots_subset hβ))
      have h0 : (c.comp q₂).comp j₁ = 0 := AddMonoidHom.ext fun x => by simp [h₂₁]
      exact .inr ⟨DFunLike.congr_fun hf₂ β, c.comp q₂, h.isCoroot_right hc h0
        (AddMonoidHom.ext fun x => by simp [h₂₂]), h0⟩
  · rw [AddMonoidHom.comp_assoc, hf₁, AddMonoidHom.comp_id]
  · rw [AddMonoidHom.comp_assoc, hf₂, AddMonoidHom.comp_zero]

/-- **The inclusion of the second factor keeps positions.** -/
theorem IsProduct.keepsPositions_right (h : IsProduct P₁ P₂ P j₁ j₂) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) {f : Λ →+ Λ₂} (hf₁ : f.comp j₁ = 0) (hf₂ : f.comp j₂ = .id _) :
    KeepsPositions P₂ P (rightFactor k H₁ H₂) f := by
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  obtain ⟨hH, _⟩ := isReductive_tensorProduct h₁ h₂
  obtain ⟨q₁, q₂, h₁₁, h₂₁, h₁₂, h₂₂, -⟩ := exists_projections h.bijective
  refine keepsPositions_of_factor h₂ hH (fun a => ?_) hf₂
    (fun β hβ => h.simpleRoots_eq ▸ .inr ⟨β, hβ, rfl⟩) (fun α hα => ?_)
    (fun α c hc => h.isCoroot_right hc ?_ ?_)
    (fun p => have ⟨a, b, h⟩ := exists_mul_factors p
      ⟨b, a, (commute_imagePoint_factors a b).eq.symm.trans h⟩)
    fun a b => (commute_imagePoint_factors b a).symm
  · induction a using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [rightFactor_tmul, h.torus_tmul, map_mul, map_smul,
        AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom,
        AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, hf₁, hf₂, mapDomainBialgHom_zero,
        CoalgHomClass.counit_comp_apply, ← Algebra.smul_def]
      simp
  · obtain ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ := h.simpleRoots_eq ▸ hα
    · obtain ⟨c, hc⟩ := exists_isCoroot h₁ (P₁.positiveRoots_subset (P₁.simpleRoots_subset hβ))
      have h0 : (c.comp q₁).comp j₂ = 0 := AddMonoidHom.ext fun x => by simp [h₁₂]
      exact .inr ⟨DFunLike.congr_fun hf₁ β, c.comp q₁, h.isCoroot_left hc
        (AddMonoidHom.ext fun x => by simp [h₁₁]) h0, h0⟩
    · exact .inl ⟨β, hβ, rfl⟩
  · rw [AddMonoidHom.comp_assoc, hf₁, AddMonoidHom.comp_zero]
  · rw [AddMonoidHom.comp_assoc, hf₂, AddMonoidHom.comp_id]

end Product

end MainEquivalence

end
