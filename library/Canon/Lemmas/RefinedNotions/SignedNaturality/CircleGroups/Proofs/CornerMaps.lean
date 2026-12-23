/-
Maps of signed complexes by cycles in a corner of triangles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.JoinedCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.PathComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.HatSettings
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.Tops

/-!
# Cycles in a corner

Signed triangles with a cycle of torsion generators in the second corner make maps of class
complexes, and so do those with such a cycle in the first corner after any number of sign changes of
the odd points.

## Main definitions

* `RefinedNotions.SignedNaturality.IsUpperCorner`, `RefinedNotions.SignedNaturality.IsLowerCorner`: what
  the maps need.
* `RefinedNotions.SignedNaturality.SignRule.pathComplex`: the complex of a path.
* `RefinedNotions.SignedNaturality.SignRule.upperMap`,
  `RefinedNotions.SignedNaturality.SignRule.lowerMap`: the maps.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsLawful.isMap_upperMap`,
  `RefinedNotions.SignedNaturality.SignRule.IsLawful.isMap_lowerMap`: they are maps of class complexes.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N}

/-- The triangles with a torsion corner of the families `j` and `l` have antichains of domains
between `S₁` and `S₃`, and they lead from joined points to joined points in `S₃`. -/
structure IsUpperCorner (D : MultiDiagram N) (m : Fin D.k) {i j l : Fin N}
    (S₁ : Set (D.Generator i j)) (S₃ : Set (D.Generator i l)) : Prop where
  /-- The antichains. -/
  product : IsProductSetting D m .hat .hat .hat S₁ (torsionGenerators D m j l) S₃
  /-- Joined points. -/
  joined {x x' : D.Generator i j} {y y' : D.Generator j l} {v v' : D.Generator i l} : v ∈ S₃ →
    v' ∈ S₃ → joinedPoints (D.curve j) (D.curve l) y y' → D.TriClass x y v → D.TriClass x' y' v' →
      joinedPoints (D.curve i) (D.curve j) x x' → joinedPoints (D.curve i) (D.curve l) v v'

/-- The triangles with a torsion corner of the families `i` and `j` have antichains of domains
between `S₂` and `S₃`, and they lead from joined points to joined points in `S₃`. -/
structure IsLowerCorner (D : MultiDiagram N) (m : Fin D.k) {i j l : Fin N}
    (S₂ : Set (D.Generator j l)) (S₃ : Set (D.Generator i l)) : Prop where
  /-- The antichains. -/
  product : IsProductSetting D m .hat .hat .hat (torsionGenerators D m i j) S₂ S₃
  /-- Joined points. -/
  joined {x x' : D.Generator i j} {y y' : D.Generator j l} {v v' : D.Generator i l} : v ∈ S₃ →
    v' ∈ S₃ → joinedPoints (D.curve i) (D.curve j) x x' → D.TriClass x y v → D.TriClass x' y' v' →
      joinedPoints (D.curve j) (D.curve l) y y' → joinedPoints (D.curve i) (D.curve l) v v'

/-- Torsion generators in one structure are joined. -/
theorem joinedPoints_of_hasOneTorsionClass (h : HasOneTorsionClass D m i j)
    (x y : torsionGenerators D m i j) : joinedPoints (D.curve i) (D.curve j) x.1 y.1 :=
  have ⟨φ, _⟩ := h x.1 y.1 x.2 y.2
  ⟨φ⟩

/-- The support of a multiple of a basis vector. -/
theorem eq_of_single_apply_ne_zero {V : Type*} {r : ℤ} {x y : V}
    (h : Finsupp.single x r y ≠ 0) : x = y := by
  classical
  rw [Finsupp.single_apply] at h
  exact (ite_ne_right_iff.1 h).1

namespace SignRule

/-- The complex of the signed discs of the path `P` between the points of `S`. -/
abbrev pathComplex (σ : SignRule D.Surface D.d) (m : Fin D.k) (P : D.PathOn)
    (S : Set (D.Generator i j)) : ClassComplex :=
  σ.discComplex (a := D.curve i) (b := D.curve j) (D.w m) P (Subtype.val : S → D.Generator i j)

/-- The map of the triangles with the chain `θ` in the second corner. -/
def upperMap (σ : SignRule D.Surface D.d) (m : Fin D.k) (K : D.FamilyOn)
    (S₁ : Set (D.Generator i j)) (S₃ : Set (D.Generator i l))
    (θ : torsionGenerators D m j l →₀ ℤ) : (S₁ →₀ ℤ) →ₗ[ℤ] (S₃ →₀ ℤ) :=
  (σ.product m K S₁ _ S₃).flip θ

/-- The map of the triangles with the chain `θ` in the first corner, after `n` sign changes of the
odd points.  For chains of parity `n` composites agree up to one sign, and the directions of the
circles do not matter. -/
def lowerMap (σ : SignRule D.Surface D.d) (m : Fin D.k) (K : D.FamilyOn)
    (S₂ : Set (D.Generator j l)) (S₃ : Set (D.Generator i l)) (n : ℕ)
    (θ : torsionGenerators D m i j →₀ ℤ) : (S₂ →₀ ℤ) →ₗ[ℤ] (S₃ →₀ ℤ) :=
  σ.product m K _ S₂ S₃ θ ∘ₗ σ.involution S₂ ^ n

variable {σ : SignRule D.Surface D.d} {K : D.FamilyOn}

/-- Corners of a triangle that counts in a product. -/
theorem exists_triClass_of_product_ne_zero [Finite (D.Generator i j)] [Finite (D.Generator j l)]
    [Finite (D.Generator i l)] {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} {s : S₁ →₀ ℤ} {t : S₂ →₀ ℤ} {v : S₃}
    (h : σ.product m K S₁ S₂ S₃ s t v ≠ 0) :
    ∃ x y, s x ≠ 0 ∧ t y ≠ 0 ∧ Nonempty (D.TriClass x.1 y.1 v.1) := by
  by_contra! h0
  rw [product, productMap_apply] at h
  refine h (finsum_eq_zero_of_forall_eq_zero fun x => ?_)
  by_cases hx : s x = 0
  · rw [hx, zero_mul]
  rw [matrixMap_apply, finsum_eq_zero_of_forall_eq_zero fun y => ?_, mul_zero]
  by_cases hy : t y = 0
  · rw [hy, zero_mul]
  by_contra hne
  exact (h0 x y hx hy).elim
    (nonempty_triClass_of_triangles_ne_zero (right_ne_zero_of_mul hne)).some

/-- Points that the triangles with a chain in the second corner join. -/
theorem exists_triClass_of_upperMap_ne_zero [Finite (D.Generator i j)] [Finite (D.Generator j l)]
    [Finite (D.Generator i l)] {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    {θ : torsionGenerators D m j l →₀ ℤ} {x : S₁} {v : S₃}
    (h : σ.upperMap m K S₁ S₃ θ (.single x 1) v ≠ 0) :
    ∃ y : torsionGenerators D m j l, Nonempty (D.TriClass x.1 y.1 v.1) := by
  obtain ⟨x', y, hx, -, ψ⟩ := exists_triClass_of_product_ne_zero h
  exact ⟨y, eq_of_single_apply_ne_zero hx ▸ ψ⟩

/-- Points that the triangles with a chain in the first corner join. -/
theorem exists_triClass_of_lowerMap_ne_zero [Finite (D.Generator i j)] [Finite (D.Generator j l)]
    [Finite (D.Generator i l)] {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    {n : ℕ} {θ : torsionGenerators D m i j →₀ ℤ} {x : S₂} {v : S₃}
    (h : σ.lowerMap m K S₂ S₃ n θ (.single x 1) v ≠ 0) :
    ∃ y : torsionGenerators D m i j, Nonempty (D.TriClass y.1 x.1 v.1) := by
  rw [lowerMap, LinearMap.comp_apply, involution_pow_single] at h
  obtain ⟨y, x', -, hx, ψ⟩ := exists_triClass_of_product_ne_zero h
  exact ⟨y, eq_of_single_apply_ne_zero hx ▸ ψ⟩

namespace IsLawful

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {J : Fin N → Fin N → D.PathOn}
  (hσ : σ.IsLawful m)

include hσ

/-- The map of a cycle in the second corner commutes with the differentials. -/
theorem differential_upperMap {f₁ f₂ f₃ : Flavour} {S₁ : Set (D.Generator i j)}
    {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f₃ S₁ (torsionGenerators D m j l) S₃)
    (h₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (h₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    {θ : torsionGenerators D m j l →₀ ℤ} (hθ : σ.differential m (J j l) _ θ = 0) (s : S₁ →₀ ℤ) :
    σ.differential m (J i l) S₃ (σ.upperMap m K S₁ S₃ θ s) =
      σ.upperMap m K S₁ S₃ θ (σ.differential m (J i j) S₁ s) := by
  rw [upperMap, LinearMap.flip_apply, hσ.differential_product H h₁ h₂ h₃ hK, hθ, map_zero, add_zero,
    LinearMap.flip_apply]

/-- The map of a cycle in the first corner and that of its sign change commute with the
differentials. -/
theorem differential_lowerMap {f₁ f₂ f₃ : Flavour} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f₃ (torsionGenerators D m i j) S₂ S₃)
    (h₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (h₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    {θ : torsionGenerators D m i j →₀ ℤ} (hθ : σ.differential m (J i j) _ θ = 0) (n : ℕ)
    (t : S₂ →₀ ℤ) :
    σ.differential m (J i l) S₃ ((-1 : ℤ) ^ n • σ.lowerMap m K S₂ S₃ n (σ.involution _ θ) t) =
      σ.lowerMap m K S₂ S₃ n θ (σ.differential m (J j l) S₂ t) := by
  rw [lowerMap, lowerMap, LinearMap.comp_apply, LinearMap.comp_apply, map_smul,
    hσ.differential_product H h₁ h₂ h₃ hK, hσ.differential_involution h₁, hθ,
    involution_involution, hσ.differential_involution_pow h₂, map_smul, smul_add, smul_smul,
    ← mul_pow]
  simp

/-- **Cycles in the second corner** give maps of class complexes. -/
theorem isMap_upperMap {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (H : IsUpperCorner D m S₁ S₃) (h₁ : Δ.IsRegularPath 3 i j H.product.ne.1 (J i j))
    (h₂ : Δ.IsRegularPath 3 j l H.product.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.product.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (hone : HasOneTorsionClass D m j l) {θ : torsionGenerators D m j l →₀ ℤ}
    (hθ : σ.differential m (J j l) _ θ = 0) :
    (σ.pathComplex m (J i j) S₁).IsMap (σ.pathComplex m (J i l) S₃) (σ.upperMap m K S₁ S₃ θ) := by
  have : Finite (D.Generator i j) := (D.pair i j H.product.ne.1).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l H.product.ne.2.1).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l H.product.ne.2.2).finite_generator
  have hd := hσ.differential_upperMap H.product h₁ h₂ h₃ hK hθ
  refine ⟨⟨fun _ _ => trivial, fun _ hs => ?_, ?_⟩, fun {x x' v v'} hx hv hv' => ?_⟩
  · exact (hd _).trans ((congrArg _ hs).trans (map_zero _))
  · rintro _ - - ⟨b, rfl⟩
    exact ⟨_, hd b⟩
  · obtain ⟨y, ⟨ψ⟩⟩ := exists_triClass_of_upperMap_ne_zero hv
    obtain ⟨y', ⟨ψ'⟩⟩ := exists_triClass_of_upperMap_ne_zero hv'
    exact H.joined v.2 v'.2 (joinedPoints_of_hasOneTorsionClass hone y y') ψ ψ' hx

/-- **Cycles in the first corner** give maps of class complexes. -/
theorem isMap_lowerMap {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsLowerCorner D m S₂ S₃) (h₁ : Δ.IsRegularPath 3 i j H.product.ne.1 (J i j))
    (h₂ : Δ.IsRegularPath 3 j l H.product.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.product.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (hone : HasOneTorsionClass D m i j) {θ : torsionGenerators D m i j →₀ ℤ}
    (hθ : σ.differential m (J i j) _ θ = 0) (n : ℕ) :
    (σ.pathComplex m (J j l) S₂).IsMap (σ.pathComplex m (J i l) S₃)
      (σ.lowerMap m K S₂ S₃ n θ) := by
  have : Finite (D.Generator i j) := (D.pair i j H.product.ne.1).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l H.product.ne.2.1).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l H.product.ne.2.2).finite_generator
  have hcyc : ∀ t : S₂ →₀ ℤ, σ.differential m (J j l) S₂ t = 0 →
      σ.differential m (J i l) S₃ (σ.lowerMap m K S₂ S₃ n θ t) = 0 := fun t ht => by
    rw [lowerMap, LinearMap.comp_apply, hσ.differential_product H.product h₁ h₂ h₃ hK, hθ,
      hσ.differential_involution_pow h₂, ht]
    simp
  refine ⟨⟨fun _ _ => trivial, fun _ hs => hcyc _ hs, ?_⟩, fun {x x' v v'} hx hv hv' => ?_⟩
  · rintro _ - - ⟨b, rfl⟩
    exact ⟨_, hσ.differential_lowerMap H.product h₁ h₂ h₃ hK hθ n b⟩
  · obtain ⟨y, ⟨ψ⟩⟩ := exists_triClass_of_lowerMap_ne_zero hv
    obtain ⟨y', ⟨ψ'⟩⟩ := exists_triClass_of_lowerMap_ne_zero hv'
    exact H.joined v.2 v'.2 (joinedPoints_of_hasOneTorsionClass hone y y') ψ ψ' hx

end IsLawful

end SignRule

end RefinedNotions.SignedNaturality
