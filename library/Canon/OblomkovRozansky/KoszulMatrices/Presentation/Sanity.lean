import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ColumnSwap
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.InvariantColumns
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PresentationIso
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictEquivariance
import Canon.Lemmas.OblomkovRozansky.GeneratorUniqueness
import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixStabilisation
import Canon.Lemmas.StatementNotions.OblomkovRozansky.PointMatrix
import Canon.Models.FurtherTheory.OblomkovRozansky.TwoStrands
import Canon.OblomkovRozansky.Generators.Sanity
import Canon.OblomkovRozansky.KoszulMatrices.Presentation
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Tests of the presentations by Koszul matrices

* **The matrix.**  A representation and two columns have a Koszul matrix factorization exactly if
  they are an equivariant free module with two invariant elements, of it and of its dual, that pair
  to the potential; they determine it.  The rows have degree `t`.  Other generators change the
  matrix by row operations, and exchanging the entries of a row shifts the parity and twists by its
  weight.  On the configuration spaces the equations of a complete intersection as first column
  determine the factorization up to homotopy, whatever the second column and the corrections are.
* **Corrections.**  The functor `♯` forgets these and the action of the unipotent radicals.  The
  matrix of zeros presents factorizations that differ in their corrections alone.  One of these
  corrections is no change of the generators.
* **Functions as coefficients.**  With these a root changes the two columns as it does the
  generators and their duals.  The unit, the crossing and the blob on two strands are strictly
  equivariant with the matrices and the changes that pp.77 and 78 print.
* **The order of the columns.**  On the plane `[y | x]` presents a factorization of `x y` that
  `[x | y]` does not.
-/

noncomputable section

open CategoryTheory MatrixFactorization FurtherTheory FurtherNotions

namespace OblomkovRozansky.KoszulPresentationSanity

open GeneratorsSanity PointMatrix

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] {a b : ι → S.Point → ℂ}
  {ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {X : MixedFactorization S F}

/-- The family `D` is an odd differential with regular coefficients and the square `F` that commutes
with the whole group, up to its degree `t`. -/
def IsStrictDifferential {W : Type} [AddCommGroup W] [Module ℂ W] (F : S.Point → ℂ)
    (π : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W) (D : S.Point → W →ₗ[ℂ] W) : Prop :=
  (∀ w, (fun z => D z w) ∈ regularMaps S.ring W) ∧ (∀ z w, σ (D z w) = -D z (σ w)) ∧
    (∀ h z w, D (h • z) (π h w) = (h.2.2.2 : ℂ) • π h (D z w)) ∧ ∀ z w, D z (D z w) = F z • w

/-- **The strict category.**  The strictly equivariant factorizations are the free modules `M` on a
rational representation with a parity, with such a differential `D`. -/
theorem exists_strict_iff {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} {D : S.Point → W →ₗ[ℂ] W} :
    (∃ (K : StrictFactorization S F) (e : W ≃ₗ[ℂ] K.1.carrier),
      (∀ h w, K.1.rep h (e w) = e (π h w)) ∧ (∀ w, K.1.sign (e w) = e (σ w)) ∧
        ∀ z w, K.1.diff ∅ z (e w) = e (D z w)) ↔
      (IsRationalRep R₀ π ∧ (∀ w, σ (σ w) = w) ∧ ∀ h w, σ (π h w) = π h (σ w)) ∧
        IsStrictDifferential F π σ D := by
  refine ⟨?_, fun ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ => ⟨⟨.ofStrict S F π h1 σ h2 h3 D h4 h5
    (fun s => h6 (strongIncl G n ℓ s))
    (fun r t z w => (h6 (rootSubgroup r t) z w).trans (one_smul ℂ _)) h7,
    fun _ hT => Forms.single_apply_ne hT _⟩, .refl ℂ W, fun _ _ => rfl, fun _ => rfl,
    fun z w => ?_⟩⟩
  · rintro ⟨K, e, hπ, hσ, hD⟩
    have key : ∀ {Z : Type} {R : Subalgebra ℂ (Z → ℂ)} {f : Z → W},
        (fun z => e (f z)) ∈ regularMaps R K.1.carrier → f ∈ regularMaps R W := fun h => by
      simpa using linearMap_comp_mem_regularMaps e.symm.toLinearMap h
    refine ⟨⟨fun w => key ?_, fun w => e.injective ?_, fun h w => e.injective ?_⟩,
      fun w => key ?_, fun z w => e.injective ?_, fun h z w => e.injective ?_,
      fun z w => e.injective ?_⟩
    · simpa only [hπ] using K.1.rational (e w)
    · rw [← hσ, ← hσ, K.1.sign_sign]
    · rw [← hσ, ← hπ, ← hπ, ← hσ, K.1.sign_rep]
    · simpa only [hD] using K.1.homogeneous.regular ∅ (e w)
    · rw [← hσ, ← hD, map_neg, ← hD, ← hσ, sign_diff_empty]
    · rw [← hD, ← hπ, map_smul, ← hπ, ← hD]
      simpa using EquivariantFactorization.diff_smul_of_strict K.2 h z (e w)
    · rw [← hD, ← hD, map_smul, diff_diff_empty K.1 (const_mem_regularMaps (e w))]
  · exact LinearMap.congr_fun (congrFun
      (Forms.single_apply_self (∅ : Finset (Root n ℓ)) fun z => D z) z) w

/-- A matrix presents a strictly equivariant factorization exactly if this is the Koszul matrix
factorization of the matrix. -/
theorem nonempty_presentation_iff {K : StrictFactorization S F} :
    Nonempty (KoszulPresentation a b ρ K.1) ↔ ∃ g, IsKoszulFactorization a b ρ K g :=
  ⟨fun ⟨P⟩ => ⟨P.gens, P.left_mem, P.right_mem, P.sum_mul, P.rep_gens, P.sign_gens, P.diff_gens⟩,
    fun ⟨g, h⟩ => ⟨.ofDiff g h.rep_gens h.sign_gens h.diff_gens⟩⟩

/-- The matrix and the action on the generators determine the Koszul matrix factorization. -/
theorem nonempty_strict_iso {K K' : StrictFactorization S F}
    {g : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] K.1.carrier}
    {g' : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] K'.1.carrier} (h : IsKoszulFactorization a b ρ K g)
    (h' : IsKoszulFactorization a b ρ K' g') : Nonempty (K ≅ K') := by
  have he : EquivariantFactorization.IsConstantMap K.1 K'.1 (g.symm.trans g').toLinearMap := by
    refine isConstantMap_of_diff (fun x v => ?_) (fun v => ?_) fun T z v => ?_ <;>
      obtain ⟨v, rfl⟩ := g.surjective v
    · simp [h.rep_gens, h'.rep_gens]
    · simp [h.sign_gens, h'.sign_gens]
    · rcases eq_or_ne T ∅ with rfl | hT
      · simp [h.diff_gens, h'.diff_gens]
      · simp [K.2 T hT, K'.2 T hT]
  exact ⟨{
    hom := ⟨he.hom, fun _ hT => Forms.single_apply_ne hT _⟩
    inv := ⟨he.symm.hom, fun _ hT => Forms.single_apply_ne hT _⟩
    hom_inv_id := Subtype.ext he.iso.hom_inv_id
    inv_hom_id := Subtype.ext he.iso.inv_hom_id }⟩

theorem torusProj_strongIncl (s : StrongGroup G n ℓ) :
    EquivariantSplitting.torusProj (strongIncl G n ℓ s) = strongIncl G n ℓ s :=
  congrArg (strongIncl G n ℓ) (EquivariantSplitting.torusPart_strongIncl s)

theorem torusProj_rootSubgroup (r : Root n ℓ) (t : ℂ) :
    EquivariantSplitting.torusProj (rootSubgroup (G := G) r t) = 1 :=
  (congrArg (strongIncl G n ℓ) (EquivariantSplitting.torusPart_rootSubgroup r t)).trans (map_one _)

/-- The space of `X^♯`: the group `G × T^ℓ × T_sc` acts as before, and the unipotent radicals act
trivially. -/
theorem strongSpace_smul (z : S.Point) :
    (∀ s, (strongSpace S).action.smul (strongIncl G n ℓ s) z = strongIncl G n ℓ s • z) ∧
      ∀ r t, (strongSpace S).action.smul (rootSubgroup r t) z = z :=
  ⟨fun s => congrArg (· • z) (torusProj_strongIncl s), fun r t => by
    show EquivariantSplitting.torusProj (rootSubgroup (G := G) r t) • z = z
    rw [torusProj_rootSubgroup, one_smul]⟩

/-- **The functor `♯`.**  It keeps the module with its parity, the differential and the action of
`G × T^ℓ × T_sc`.  It forgets the corrections, and with them the unipotent radicals. -/
theorem sharp_spec (X : MixedFactorization S F) :
    ∃ e : X.carrier ≃ₗ[ℂ] (sharp X).1.carrier, (∀ w, (sharp X).1.sign (e w) = e (X.sign w)) ∧
      (∀ z w, (sharp X).1.diff ∅ z (e w) = e (X.diff ∅ z w)) ∧
      (∀ s w, (sharp X).1.rep (strongIncl G n ℓ s) (e w) = e (X.rep (strongIncl G n ℓ s) w)) ∧
      ∀ r t w, (sharp X).1.rep (rootSubgroup r t) (e w) = e w :=
  ⟨.refl ℂ X.carrier, fun _ => rfl, fun z w => by rw [sharp_diff]; rfl,
    fun s w => congrArg (X.rep · w) (torusProj_strongIncl s), fun r t w =>
      (congrArg (X.rep · w) (torusProj_rootSubgroup r t)).trans
        (congrArg (· w) (map_one X.rep))⟩

/-- The matrix and the action on the generators determine `X^♯`. -/
theorem nonempty_sharp_iso {X' : MixedFactorization S F} (P : KoszulPresentation a b ρ X)
    (P' : KoszulPresentation a b ρ X') : Nonempty (sharp X ≅ sharp X') :=
  nonempty_strict_iso P.isKoszul P'.isKoszul

/-- The laws of the columns follow from the differential, which is regular and has the square
`F`. -/
theorem presentation_of_diff (g : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] X.carrier)
    (hrep : ∀ h v, X.rep h (g v) = g (ExteriorAlgebra.map (ρ h) v))
    (hsign : ∀ v, X.sign (g v) = g (CliffordAlgebra.involute v))
    (hdiff : ∀ z v, X.diff ∅ z (g v) = g (ExteriorAlgebra.ι ℂ (fun k => a k z) * v +
      CliffordAlgebra.contractLeft (∑ k, b k z • LinearMap.proj k) v)) :
    ∃ P : KoszulPresentation a b ρ X, P.gens = g :=
  ⟨.ofDiff g hrep hsign hdiff, rfl⟩

/-- At each point the differential is that of the Koszul factorization of the two columns. -/
theorem diff_koszulFactorization (P : KoszulPresentation a b ρ X) (z : S.Point) :
    let K := Duplex.exteriorKoszulFactorization
      (LinearMap.toSpanSingleton ℂ (ι → ℂ) fun k => a k z) (∑ k, b k z • LinearMap.proj k)
    (∀ v, X.diff ∅ z (P.gens v.1) = P.gens (K.d₀ v).1) ∧
      ∀ v, X.diff ∅ z (P.gens v.1) = P.gens (K.d₁ v).1 :=
  have h := exteriorKoszul_apply (fun k => a k z) fun k => b k z
  ⟨fun v => (P.diff_gens z v.1).trans (congrArg P.gens (h.1 v).symm),
    fun v => (P.diff_gens z v.1).trans (congrArg P.gens (h.2 v).symm)⟩

/-- A matrix with `m` rows has a factorization of rank `2 ^ m`. -/
theorem finrank_presentation [LinearOrder ι] (P : KoszulPresentation a b ρ X) :
    Module.finrank ℂ X.carrier = 2 ^ Fintype.card ι := by
  rw [← P.gens.finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun ℂ ι).ExteriorAlgebra,
    Fintype.card_finset]

/-- Without corrections the matrix and the action on the generators determine the factorization. -/
theorem presentation_unique {X' : MixedFactorization S F} (P : KoszulPresentation a b ρ X)
    (P' : KoszulPresentation a b ρ X') (hX : ∀ T ≠ ∅, X.diff T = 0)
    (hX' : ∀ T ≠ ∅, X'.diff T = 0) : Nonempty (X ≅ X') :=
  P.nonempty_iso P' fun T hT z v => by simp [hX T hT, hX' T hT]

omit [Fintype ι] in
theorem algebraMapInv_ι (x : ι → ℂ) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ x) = 0 := by
  simp [ExteriorAlgebra.algebraMapInv]

/-- The first column is the value at `1` of the differential, the second one its part without
generators at the generators. -/
theorem columns_values (P : KoszulPresentation a b ρ X) (z : S.Point) (x : ι → ℂ) :
    X.diff ∅ z (P.gens 1) = P.gens (ExteriorAlgebra.ι ℂ fun k => a k z) ∧
      ExteriorAlgebra.algebraMapInv (P.gens.symm (X.diff ∅ z (P.gens (ExteriorAlgebra.ι ℂ x)))) =
        ∑ k, b k z * x k := by
  have h : ∀ β : (ι → ℂ) →ₗ[ℂ] ℂ, CliffordAlgebra.contractLeft β (ExteriorAlgebra.ι ℂ x) =
      algebraMap ℂ _ (β x) := fun β => CliffordAlgebra.contractLeft_ι _ β x
  refine ⟨?_, ?_⟩
  · rw [P.diff_gens]
    simp
  · rw [P.diff_gens, LinearEquiv.symm_apply_apply, map_add, map_mul, algebraMapInv_ι,
      zero_mul, zero_add, h, ExteriorAlgebra.algebraMap_leftInverse]
    simp

/-- An element of the group for which the differential is equivariant fixes both columns, up to
the degree `t`. -/
theorem columns_equivariant (P : KoszulPresentation a b ρ X) {h : EquivGroup G n ℓ}
    {z : S.Point}
    (hD : ∀ v, X.diff ∅ (h • z) (X.rep h v) = (h.2.2.2 : ℂ) • X.rep h (X.diff ∅ z v)) :
    (fun k => a k (h • z)) = (h.2.2.2 : ℂ) • ρ h (fun k => a k z) ∧
      ∀ x, ∑ k, b k (h • z) * ρ h x k = h.2.2.2 * ∑ k, b k z * x k := by
  refine ⟨?_, fun x => ?_⟩
  · have h1 := hD (P.gens 1)
    rw [P.rep_gens, map_one, (columns_values P _ 0).1, (columns_values P _ 0).1, P.rep_gens,
      ExteriorAlgebra.map_apply_ι, ← map_smul, ← map_smul] at h1
    exact ExteriorAlgebra.ι_leftInverse.injective (P.gens.injective h1)
  · have h1 : ∀ v, ExteriorAlgebra.algebraMapInv (P.gens.symm (X.rep h v)) =
        ExteriorAlgebra.algebraMapInv (P.gens.symm v) := fun v => by
      obtain ⟨v, rfl⟩ := P.gens.surjective v
      rw [P.rep_gens, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      exact AlgHom.congr_fun (ExteriorAlgebra.hom_ext (f := ExteriorAlgebra.algebraMapInv.comp
        (ExteriorAlgebra.map (ρ h))) (g := ExteriorAlgebra.algebraMapInv)
        (LinearMap.ext fun x => by simp [algebraMapInv_ι])) v
    have h2 := congrArg (fun v => ExteriorAlgebra.algebraMapInv (P.gens.symm v))
      (hD (P.gens (ExteriorAlgebra.ι ℂ x)))
    rw [P.rep_gens, ExteriorAlgebra.map_apply_ι] at h2
    simpa only [map_smul, h1, (columns_values P _ _).2, smul_eq_mul] using h2

/-- The group acts on the generators by a rational representation. -/
theorem generators_rational (P : KoszulPresentation a b ρ X) :
    ∃ π : Representation ℂ (EquivGroup G n ℓ) (ι → ℂ), IsRationalRep R₀ π ∧ ∀ h, π h = ρ h := by
  have hι : ∀ {x y : ι → ℂ}, P.gens (ExteriorAlgebra.ι ℂ x) = P.gens (ExteriorAlgebra.ι ℂ y) →
      x = y := fun h => ExteriorAlgebra.ι_leftInverse.injective (P.gens.injective h)
  have hρ : ∀ h x, X.rep h (P.gens (ExteriorAlgebra.ι ℂ x)) =
      P.gens (ExteriorAlgebra.ι ℂ (ρ h x)) := fun h x => by
    rw [P.rep_gens, ExteriorAlgebra.map_apply_ι]
  refine ⟨⟨⟨ρ, LinearMap.ext fun x => hι ?_⟩, fun g h => LinearMap.ext fun x => hι ?_⟩,
    fun x => ?_, fun _ => rfl⟩
  · rw [← hρ, map_one]
    rfl
  · rw [← hρ, map_mul, Module.End.mul_apply, hρ, hρ]
    rfl
  · have h := linearMap_comp_mem_regularMaps (ExteriorAlgebra.ιInv ∘ₗ P.gens.symm.toLinearMap)
      (X.rational (P.gens (ExteriorAlgebra.ι ℂ x)))
    convert h using 2 with h
    rw [hρ]
    exact ((congrArg ExteriorAlgebra.ιInv (P.gens.symm_apply_apply _)).trans
      (ExteriorAlgebra.ι_leftInverse _)).symm

/-- **The Koszul matrices of the source.**  A representation on the generators and two columns have
a Koszul matrix factorization exactly if the representation is rational, the columns are regular and
invariant elements of the free module on the generators and of its dual, up to the degree `t`, and
they pair to the potential. -/
theorem exists_koszul_iff {π : Representation ℂ (EquivGroup G n ℓ) (ι → ℂ)} :
    (∃ (K : StrictFactorization S F) (g : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] K.1.carrier),
      IsKoszulFactorization a b (fun h => π h) K g) ↔
      IsRationalRep R₀ π ∧ (∀ k, a k ∈ S.ring) ∧ (∀ k, b k ∈ S.ring) ∧
        (∀ h z, (fun k => a k (h • z)) = (h.2.2.2 : ℂ) • π h fun k => a k z) ∧
        (∀ h z x, ∑ k, b k (h • z) * π h x k = h.2.2.2 * ∑ k, b k z * x k) ∧
        ∀ z, ∑ k, a k z * b k z = F z := by
  refine ⟨fun ⟨K, hK⟩ => ?_, fun ⟨hπ, ha, hb, hπa, hπb, hsum⟩ =>
    ⟨⟨strictKoszul hπ ha hb hπa hπb hsum, fun T => strictKoszul_correction hπ ha hb hπa hπb hsum⟩,
      .refl _ _, .of_diff (fun _ _ => rfl) (fun _ => rfl)
        (strictKoszul_diff hπ ha hb hπa hπb hsum)⟩⟩
  obtain ⟨P⟩ := nonempty_presentation_iff.2 hK
  obtain ⟨π', hπ', e⟩ := generators_rational P
  obtain rfl : π' = π := MonoidHom.ext e
  have h h z := columns_equivariant P (h := h) (z := z)
    (EquivariantFactorization.diff_smul_of_strict K.2 h z)
  exact ⟨hπ', P.left_mem, P.right_mem, fun g z => (h g z).1, fun g z => (h g z).2, P.sum_mul⟩

/-- Other generators change the rows linearly. -/
theorem change_generators [DecidableEq ι] (P : KoszulPresentation a b ρ X)
    (g : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    Nonempty (KoszulPresentation (fun k z => g (fun j => a j z) k)
      (fun k z => ∑ j, b j z * g.symm (Pi.single k 1) j)
      (fun h => g.toLinearMap ∘ₗ ρ h ∘ₗ g.symm.toLinearMap) X) := by
  let m := ExteriorAlgebra.map g.symm.toLinearMap
  have hm : ∀ (f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) v, m (ExteriorAlgebra.map f v) =
      ExteriorAlgebra.map (g.symm.toLinearMap ∘ₗ f) v := fun f v => by
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  have hm' : ∀ v, m (ExteriorAlgebra.map g.toLinearMap v) = v := fun v => (hm _ v).trans (by simp)
  let φ : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] ExteriorAlgebra ℂ (ι → ℂ) :=
    LinearEquiv.ofLinearMap m.toLinearMap (ExteriorAlgebra.map g.toLinearMap).toLinearMap
      (LinearMap.ext hm')
      (LinearMap.ext fun v => (AlgHom.congr_fun (ExteriorAlgebra.map_comp_map
        g.symm.toLinearMap g.toLinearMap) v).trans (by simp))
  have hφ : ∀ v, (φ.trans P.gens) v = P.gens (m v) := fun v => rfl
  have hD : ∀ z v, X.diff ∅ z (P.gens (m v)) = P.gens (m (ExteriorAlgebra.ι ℂ
      (fun k => g (fun j => a j z) k) * v + CliffordAlgebra.contractLeft
        (∑ k, (∑ j, b j z * g.symm (Pi.single k 1) j) • LinearMap.proj k) v)) := fun z v => by
    have h1 : m (ExteriorAlgebra.ι ℂ fun k => g (fun j => a j z) k) =
        ExteriorAlgebra.ι ℂ fun k => a k z :=
      (ExteriorAlgebra.map_apply_ι _ _).trans (congrArg _ (g.symm_apply_apply _))
    rw [P.diff_gens, map_add m, map_mul m, h1, contractLeft_map]
    congr 4
    refine congrArg _ (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_)
    simp [Pi.single_apply]
  refine ⟨.ofDiff (φ.trans P.gens) (fun h v => ?_) (fun v => ?_) hD⟩
  · rw [hφ, hφ, P.rep_gens, hm, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 3
    ext
    simp
  · rw [hφ, hφ, P.sign_gens]
    congr 1
    exact involute_map _ v

/-- The row operation of p.14: with a multiple of the row of `j` added to the first entry of that of
`i` goes the opposite change of the second entry of that of `j`. -/
theorem row_operation [DecidableEq ι] (P : KoszulPresentation a b ρ X) {i j : ι} (hij : i ≠ j)
    (c : ℂ) :
    ∃ ρ', Nonempty (KoszulPresentation (fun k z => if k = i then a i z + c * a j z else a k z)
      (fun k z => if k = j then b j z - c * b i z else b k z) ρ' X) := by
  have h : (LinearMap.proj j : (ι → ℂ) →ₗ[ℂ] ℂ) (Pi.single i c) = 0 := by simp [hij.symm]
  have hQ := change_generators P (LinearEquiv.transvection h)
  refine ⟨fun g => (LinearEquiv.transvection h).toLinearMap ∘ₗ ρ g ∘ₗ
    (LinearEquiv.transvection h).symm.toLinearMap, ?_⟩
  convert hQ using 2
  · funext k z
    by_cases hk : k = i
    · subst hk; simp [LinearMap.transvection.apply, mul_comm]
    · simp [LinearMap.transvection.apply, hk]
  · funext k z
    rw [LinearEquiv.transvection.symm_eq h (by rw [map_neg, h, neg_zero])]
    by_cases hk : k = j
    · subst hk
      simp [LinearMap.transvection.apply, mul_add, Finset.sum_add_distrib, Pi.single_apply]
      ring
    · simp [LinearMap.transvection.apply, hk, Pi.single_apply, Ne.symm hk]

/-- **Exchange of the columns.**  With the two entries of the rows in `R` exchanged, so that their
generators become the dual ones, the matrix presents the same factorization up to a shift of the
parity by the number of these rows and a twist by the product of their weights. -/
theorem exchange_columns [LinearOrder ι] {χ : ι → StrongGroup G n ℓ → ℂˣ}
    (P : KoszulPresentation a b (weightAction χ) X) (R : Finset ι)
    (h : ∀ k ∈ R, ∃ ψ ∈ regularCharacters R₀ n ℓ, ∀ s, χ k s = ψ s) :
    ∃ (ψ : EquivGroup G n ℓ →* ℂˣ) (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ),
      (∀ h, ψ h = ∏ k ∈ R, χ k (strongProj G n ℓ h)) ∧
      Nonempty (KoszulPresentation (fun k => if k ∈ R then b k else a k)
        (fun k => if k ∈ R then a k else b k)
        (weightAction fun k => if k ∈ R then (χ k)⁻¹ else χ k)
        (if Odd R.card then EquivariantTensor.parityShift.obj ((characterTwist ψ hψ).obj X)
          else (characterTwist ψ hψ).obj X)) :=
  P.exists_exchange R h

/-- **Other second columns and corrections.**  On a configuration space let the first column be the
equations of a complete intersection that are invariant under `GL_n`, for generators of the weight
`μ` that `GL_n` fixes.  Then all second columns and corrections give homotopy equivalent
factorizations. -/
theorem nonempty_homotopy_iso {n ℓ : ℕ} {F : (configurationSpace n ℓ).Point → ℂ}
    (hF : F ∈ (configurationSpace n ℓ).leftInvariants) {ι : Type} [Fintype ι] [LinearOrder ι]
    {a : ι → (configurationSpace n ℓ).leftInvariants}
    {b b' : ι → (configurationSpace n ℓ).Point → ℂ} {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
    {X X' : MixedFactorization (configurationSpace n ℓ) F}
    (P : KoszulPresentation (fun k => (a k : (configurationSpace n ℓ).Point → ℂ)) b
      (weightAction χ) X)
    (P' : KoszulPresentation (fun k => (a k : (configurationSpace n ℓ).Point → ℂ)) b'
      (weightAction χ) X')
    (hχ : ∀ k μ, χ k (scalingElement n ℓ μ) = μ) (hG : ∀ k g, χ k (g, 1, 1) = 1)
    {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n ℓ) (configurationSpace n ℓ).Point} {l : List ι}
    {i : Fin ℓ}
    (ha : IsInvariantPresentation (configurationSpace n ℓ) Z a l (coordinateSection i).retraction) :
    Nonempty ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X') := by
  have h := P.isKoszulStabilisation Finset.univ (by simpa using hχ)
  have h' := P'.isKoszulStabilisation Finset.univ (by simpa using hχ)
  simp only [Finset.mem_univ, if_true] at h h'
  exact h.nonempty_iso h' hχ (fun g => by simp [hG]) hG ha hF

/-- The rows have degree `t` and are invariant under the tori. -/
theorem rows_weight [DecidableEq ι] {χ : ι → StrongGroup G n ℓ → ℂˣ}
    (P : KoszulPresentation a b (weightAction χ) X) (k : ι) (s : StrongGroup G n ℓ)
    (z : S.Point) :
    (χ k s : ℂ) * a k (strongIncl G n ℓ s • z) = s.2.2.2 * a k z ∧
      b k (strongIncl G n ℓ s • z) = χ k s * s.2.2.2 * b k z := by
  have hc : (χ k s : ℂ) ≠ 0 := Units.ne_zero _
  have hs : (strongIncl G n ℓ s).2.2 = s.2.2 := rfl
  obtain ⟨h1, h2⟩ := columns_equivariant P (h := strongIncl G n ℓ s) (z := z) fun v => by
    have h := X.homogeneous.equivariant s ∅ z v
    rwa [monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_mul, zpow_one] at h
  have h3 : a k (strongIncl G n ℓ s • z) = s.2.2.2 * ((χ k s : ℂ)⁻¹ * a k z) := by
    simpa [weightAction, strongProj_strongIncl, hs] using congrFun h1 k
  have h4 : b k (strongIncl G n ℓ s • z) * (χ k s : ℂ)⁻¹ = s.2.2.2 * b k z := by
    simpa [weightAction, strongProj_strongIncl, hs, Pi.single_apply] using h2 (Pi.single k 1)
  refine ⟨?_, ?_⟩
  · rw [h3]
    field_simp
  · rw [← div_eq_mul_inv, div_eq_iff hc] at h4
    rw [h4]
    ring

/-- The product of no generators is even and invariant. -/
theorem presentation_vector (P : KoszulPresentation a b ρ X) :
    ∃ v : X.carrier, v ≠ 0 ∧ X.sign v = v ∧ ∀ h, X.rep h v = v :=
  ⟨P.gens 1, fun h => one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h),
    (P.sign_gens 1).trans (congrArg P.gens (map_one _)),
    fun h => (P.rep_gens h 1).trans (congrArg P.gens (map_one _))⟩

/-- On the plane, with `y` of degree `t²`, the row `[y | x]` presents a factorization of `x y` that
`[x | y]` does not, with a generator of the same weight `t⁻¹`. -/
theorem plane_presentation :
    ∃ X : MixedFactorization plane fun z => first z * second z,
      Nonempty (KoszulPresentation (fun (_ : Fin 1) => second) (fun _ => first)
        (weightAction fun _ s => s.2.2.2⁻¹) X) ∧
      IsEmpty (KoszulPresentation (fun (_ : Fin 1) => first) (fun _ => second)
        (weightAction fun _ s => s.2.2.2⁻¹) X) := by
  let μ : EquivGroup Unit 0 0 →* ℂˣ :=
    (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))
  have hμ : (fun h => (μ h : ℂ)) ∈ equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0 :=
    Algebra.subset_adjoin (Or.inr (by simp [μ]))
  have hP : ∃ (K : StrictFactorization plane fun z => first z * second z) (g : _ ≃ₗ[ℂ] K.1.carrier),
      IsKoszulFactorization (fun (_ : Fin 1) => second) (fun _ => first)
        (fun h => characterAction (fun _ => μ) h) K g := by
    refine exists_koszul_iff.2 ⟨characterAction_rational fun _ => hμ,
      fun _ => show second ∈ Algebra.adjoin ℂ {Prod.fst, Prod.snd} from
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl),
      fun _ => show first ∈ Algebra.adjoin ℂ {Prod.fst, Prod.snd} from
        Algebra.subset_adjoin (Set.mem_insert _ _),
      fun h z => funext fun _ => ?_, fun h z x => ?_, fun z => by simp [mul_comm]⟩
    · rw [second_smul, pow_two]
      exact mul_assoc _ _ _
    · show ∑ k, first z * (h.2.2.2 * x k) = h.2.2.2 * ∑ k, first z * x k
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  obtain ⟨X, hX⟩ := hP
  obtain ⟨P⟩ := nonempty_presentation_iff.2 hX
  have hρ : (fun h => characterAction (fun (_ : Fin 1) => μ) h) =
      weightAction fun _ s => s.2.2.2⁻¹ := by
    funext h
    simp [weightAction, strongProj_apply, μ, characterAction]
  refine ⟨X.1, ⟨hρ ▸ P⟩, ⟨fun P => ?_⟩⟩
  have h := (rows_weight P 0 (1, 1, 1, Units.mk0 2 two_ne_zero) ((1, 0) : ℂ × ℂ)).1
  have h' : ((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ).val * 1 = 2 * 1 := h
  norm_num at h'

/-- The unipotent radicals act on the generators with functions `c` as coefficients, and there are
no other corrections. -/
def HasChanges (P : KoszulPresentation a b ρ X) (c : Root n ℓ → S.Point → ι → ι → ℂ) : Prop :=
  (∀ r z v, X.diff {r} z (P.gens v) = P.gens (generatorDerivation (c r z) v)) ∧
    ∀ T, 1 < T.card → X.diff T = 0

/-- **Functions as coefficients.**  The two columns change along the unipotent radicals as the
generators and their duals do. -/
theorem columns_invariant {χ : ι → StrongGroup G n ℓ → ℂˣ}
    (P : KoszulPresentation a b (weightAction χ) X) {c : Root n ℓ → S.Point → ι → ι → ℂ}
    (h : HasChanges P c) (r : Root n ℓ) (z : S.Point) (k : ι) :
    S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (a k) z = -∑ j, c r z j k * a j z ∧
      S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (b k) z = ∑ j, c r z k j * b j z :=
  ⟨P.lie_left weightAction_rootSubgroup (h.1 r z) k,
    P.lie_right weightAction_rootSubgroup (h.1 r z) k⟩

/-- The root of one copy of the Borel subgroup of rank two. -/
abbrev oneRoot : Root 2 1 := ⟨0, 0, 1, by decide⟩

/-- **Corrections.**  The matrix of zeros presents the factorizations of zero with the correction
`θ₀θ₂ ↦ θ₁θ₂`, `θ₀ ↦ ε θ₁`. -/
theorem corrected_presentation (ε : ℂ) :
    ∃ P : KoszulPresentation 0 0 correctedAction (corrected ε), P.gens = correctedGens ε :=
  ⟨.ofDiff (correctedGens ε) corrected_rep corrected_sign corrected_koszul, rfl⟩

/-- These factorizations differ in their corrections alone: `♯` takes them to the same one. -/
theorem nonempty_sharp_corrected (ε ε' : ℂ) :
    Nonempty (sharp (corrected ε) ≅ sharp (corrected ε')) :=
  nonempty_sharp_iso (corrected_presentation ε).choose (corrected_presentation ε').choose

/-- For `ε = 1` the radical takes the first generator to the second one.  For `ε = 0` it acts by no
change of the generators, whatever the presentation. -/
theorem corrected_changes :
    (∃ P : KoszulPresentation 0 0 correctedAction (corrected 1),
      HasChanges P fun _ _ => Pi.single 0 (Pi.single 1 1)) ∧
      ∀ (P : KoszulPresentation 0 0 correctedAction (corrected 0)) c, ¬ HasChanges P c := by
  refine ⟨?_, fun P c h => ?_⟩
  · obtain ⟨P, hP⟩ := corrected_presentation 1
    refine ⟨P, fun r z v => ?_, fun T hT => absurd (T.card_le_univ.trans_lt' hT) (by decide)⟩
    rw [hP]
    refine (corrected_root_gens r z v).trans (congrArg _ ?_)
    simp [generatorDerivation, Fin.sum_univ_three]
  · have key (z : (ChangeExamples.pointSpace 2).Point) : (corrected 0).diff {oneRoot} z = 0 := by
      have hc : c oneRoot z = 0 := funext fun k => by
        have h0 : CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ (Pi.single k 1 : Fin 3 → ℂ)) =
          -ExteriorAlgebra.ι ℂ (Pi.single k 1) := CliffordAlgebra.involute_ι _
        have h1 := corrected_zero_root oneRoot z (P.gens (ExteriorAlgebra.ι ℂ (Pi.single k 1)))
          (by rw [P.sign_gens, h0, map_neg])
        rw [h.1, LinearEquiv.map_eq_zero_iff, generatorDerivation_ι] at h1
        simpa [Pi.single_apply] using (ExteriorAlgebra.ι_eq_zero_iff _).1 h1
      refine LinearMap.ext fun v => ?_
      obtain ⟨v, rfl⟩ := P.gens.surjective v
      rw [h.1, hc, generatorDerivation_zero]
      exact map_zero _
    exact corrected_root_ne_zero oneRoot () (key ())

/-- The changes of the generators have the coefficients of `IsKoszulMatrixFactorization`. -/
theorem repr_generatorDerivation [LinearOrder ι] (c : ι → ι → S.Point → ℂ) (z : S.Point)
    (A A' : Finset ι) :
    (Pi.basisFun ℂ ι).ExteriorAlgebra.repr (generatorDerivation (fun k j => c k j z)
      ((Pi.basisFun ℂ ι).ExteriorAlgebra A)) A' =
        OblomkovRozansky.FurtherTheory.derivationCoeff c z A A' := by
  have h1 k : CliffordAlgebra.contractLeft (LinearMap.proj k)
      ((Pi.basisFun ℂ ι).ExteriorAlgebra A) = _ :=
    ExteriorMonomial.contractLeft_basis (Pi.basisFun ℂ ι) k A
  have h2 k : ExteriorAlgebra.ι ℂ (fun j => c k j z) =
      ∑ j, c k j z • ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ ι j) := by
    simp only [← map_smul, ← map_sum]
    congr 1
    funext j
    simp [Pi.single_apply]
  simp only [generatorDerivation, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, h1, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, map_sum,
    Finsupp.finsetSum_apply, OblomkovRozansky.FurtherTheory.derivationCoeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h2, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, ExteriorMonomial.ι_mul_basis, ExteriorMonomial.shuffle_erase]
  split_ifs <;> simp_all
  ring

/-- A strictly equivariant factorization that a matrix presents is the factorization of the matrix
on the dual generators, where the columns stand the other way round. -/
theorem isKoszulMatrixFactorization [LinearOrder ι] {χ : ι → StrongGroup G n ℓ → ℂˣ}
    (P : KoszulPresentation a b (weightAction χ) X) {c : Root n ℓ → S.Point → ι → ι → ℂ}
    (h : HasChanges P c) :
    IsKoszulMatrixFactorization b a (fun k => (χ k)⁻¹) (fun _ => 1) 0 X := by
  obtain ⟨e, he, hr, hs, hd, -⟩ := P.exists_basis ∅
  have he A : e A = P.gens ((Pi.basisFun ℂ ι).ExteriorAlgebra A) := by
    rw [he, Forms.shuffle_empty_right, one_smul]
    exact congrArg _ (congrArg _ (bot_symmDiff A))
  have he' v : e.repr (P.gens v) = (Pi.basisFun ℂ ι).ExteriorAlgebra.repr v := by
    rw [show e = (Pi.basisFun ℂ ι).ExteriorAlgebra.map P.gens from
      Module.Basis.eq_of_apply_eq fun A => he A]
    simp
  refine ⟨fun z => ?_, e, fun h A => ?_, fun A => ?_, fun z A A' => ?_, fun r k j z => c r z k j,
    fun r z A A' _ => ?_, fun T hT z A A' _ => ?_⟩
  · rw [← P.sum_mul z]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simpa using hr h A
  · simpa using hs A
  · simpa using hd z A A'
  · rw [← repr_generatorDerivation, he, h.1, he']
  · rw [h.2 T hT]
    simp

section TwoStrands

open TwoStrands

/-- The root of `X̃` takes its generator `θ₁` to `f θ₂`. -/
def firstChange (f : (configurationSpace 2 2).Point → ℂ) (r : Root 2 2)
    (z : (configurationSpace 2 2).Point) : Root 2 2 → Root 2 2 → ℂ :=
  if r = matrixRoot then Pi.single matrixRoot (Pi.single ownRoot (f z)) else 0

/-- The derivation with one coefficient is a multiple of the change of one generator. -/
theorem generatorDerivation_single [DecidableEq ι] (p q : ι) (x : ℂ) :
    generatorDerivation (Pi.single p (Pi.single q x)) = x • generatorChange p q := by
  refine (Finset.sum_eq_single p (fun k _ hk => ?_) (by simp)).trans ?_
  · rw [Pi.single_eq_of_ne hk, map_zero, LinearMap.mulLeft_zero_eq_zero, LinearMap.zero_comp]
  · refine LinearMap.ext fun v => ?_
    have h : (Pi.single q x : ι → ℂ) = x • Pi.single q 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [Pi.single_eq_same, h]
    simp [generatorChange_apply]

theorem hasChanges_firstChange {a b : Root 2 2 → (configurationSpace 2 2).Point → ℂ}
    {ρ : EquivGroup (GL (Fin 2) ℂ) 2 2 → (Root 2 2 → ℂ) →ₗ[ℂ] (Root 2 2 → ℂ)}
    {X : MixedFactorization (configurationSpace 2 2) (potential 2)}
    {f : (configurationSpace 2 2).Point → ℂ}
    (h : ∃ P : KoszulPresentation a b ρ X, P.HasCorrections (change f)) :
    ∃ P : KoszulPresentation a b ρ X, HasChanges P (firstChange f) := by
  obtain ⟨P, h⟩ := h
  refine ⟨P, fun r z v => (h _ (Finset.singleton_ne_empty r) z v).trans (congrArg P.gens ?_),
    fun T hT => funext fun z => LinearMap.ext fun v => ?_⟩
  · by_cases hr : r = matrixRoot
    · subst hr
      rw [change, Forms.single_apply_self, firstChange, if_pos rfl, generatorDerivation_single]
    · rw [change, Forms.single_apply_ne (by simpa using hr), firstChange, if_neg hr,
        generatorDerivation_zero]
      rfl
  · obtain ⟨v, rfl⟩ := P.gens.surjective v
    rw [h T (by rintro rfl; simp at hT), change,
      Forms.single_apply_ne (by rintro rfl; simp at hT)]
    exact map_zero _

/-- **The matrices of two strands.**  The unit is strictly equivariant with the matrix of p.77, for
the printed change of `θ₁`. -/
theorem unit_two : ∃ P : KoszulPresentation
    (column (fun z => framedX z 1 0) fun z => z.Y 1 0 1 * tildeX z / (transition z).det)
    (column yEntry fun z => transition z 1 0) (weightAction unitWeight) isRow_unit.factorization,
    HasChanges P
      (firstChange fun z => 2 * z.Y 1 0 1 * transition z 0 0 / (transition z).det) :=
  hasChanges_firstChange hasUnitMatrix_and_isPrintedUnit.2

/-- So is the positive crossing, with the matrix of p.78. -/
theorem crossing_two : ∃ P : KoszulPresentation (column (fun z => framedX z 1 0) tildeX)
    (column yEntry fun z => transition z 1 0 * z.Y 1 0 1 / (transition z).det)
    (weightAction (crossingWeight (n := 2) ⟨0, by decide⟩)) isRow_crossing.factorization,
    HasChanges P (firstChange fun z => 2 * transition z 0 0) :=
  hasChanges_firstChange hasCrossingMatrix_and_isPrintedCrossing.2

/-- So is the blob. -/
theorem blob_two : ∃ P : KoszulPresentation
    (column (fun z => framedX z 1 0) fun z => transition z 1 0 * tildeX z)
    (column yEntry fun z => z.Y 1 0 1 / (transition z).det) (weightAction blobWeight)
    isRow_blob.factorization,
    HasChanges P (firstChange fun z => 2 * transition z 1 0 * transition z 0 0) :=
  hasChanges_firstChange isPrintedBlob_factorization

end TwoStrands

end OblomkovRozansky.KoszulPresentationSanity

end
