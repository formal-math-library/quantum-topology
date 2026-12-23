/-
The homology of circles at a short step or a handleslide of them.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.FreeHomology
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.BlockProducts

/-!
# The homology at a move

In the model of a short step or of a handleslide the top corners of the three translate pairs are
cycles, the product of the first two is the third up to its sign, and the triangles through the
third have a triangular matrix with units on the diagonal.  So the product with the first corner has
a left inverse on homology: the old circles have free homology when the new ones have, and the
products with a pair of them take free tops to free tops.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.HasFreeHomology`: pairs whose homology has no torsion.
* `RefinedNotions.SignedNaturality.SignRule.IsMoveModel`: the model.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsMoveModel.hasFreeHomology`: free homology.
* `RefinedNotions.SignedNaturality.SignRule.IsMoveModel.isPerfect`: free tops and products.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality (HasProductDegree)
open FloerTheory.AbsoluteGrading (PointedDegree)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Matrix

variable {R G G₁ G₂ G' : Type*} [CommRing R]

/-- Products with a basis vector in the second factor. -/
theorem productMap_flip_single [Finite G₁] [Finite G'] (c : G₁ → G₂ → G' → R) (y : G₂) :
    (productMap c).flip (Finsupp.single y 1) = matrixMap fun x v => c x y v := by
  refine LinearMap.ext fun s => Finsupp.ext fun v => ?_
  rw [LinearMap.flip_apply, productMap_apply, matrixMap_apply]
  exact finsum_congr fun x => by rw [matrixMap_single_apply, one_mul]

/-- **An injective map whose entries respect two sets** of basis vectors respects their chains. -/
theorem matrixMap_mem_supported_iff [Finite G] [Finite G'] {c : G → G' → R}
    (hc : Function.Injective (matrixMap c)) {A : Set G} {A' : Set G'}
    (hA : ∀ x v, c x v ≠ 0 → (x ∈ A ↔ v ∈ A')) {s : G →₀ R} :
    matrixMap c s ∈ Finsupp.supported R R A' ↔ s ∈ Finsupp.supported R R A := by
  classical
  have key : ∀ {A : Set G} {A' : Set G'}, (∀ x v, c x v ≠ 0 → (x ∈ A ↔ v ∈ A')) → ∀ {s},
      s ∈ Finsupp.supported R R A → matrixMap c s ∈ Finsupp.supported R R A' := by
    refine fun {A A'} hA s hs => (Finsupp.mem_supported' _ _).2 fun v hv => ?_
    rw [matrixMap_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    by_cases hx : x ∈ A
    · exact mul_eq_zero_of_right _ (by_contra fun hne => hv ((hA x v hne).1 hx))
    · rw [(Finsupp.mem_supported' _ _).1 hs x hx, zero_mul]
  refine ⟨fun h => ?_, key hA⟩
  have hs := Finsupp.filter_add_filter_not s (· ∈ A)
  have h₁ : s.filter (· ∈ A) ∈ Finsupp.supported R R A :=
    (Finsupp.mem_supported' _ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
  have h₂ : s.filter (¬ · ∈ A) ∈ Finsupp.supported R R Aᶜ :=
    (Finsupp.mem_supported' _ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
  have h0 : s.filter (¬ · ∈ A) = 0 := hc ((Submodule.disjoint_def.1
    (Finsupp.disjoint_supported_supported (disjoint_compl_right (a := A'))) _
      (by rw [← hs, map_add] at h; exact (Submodule.add_mem_iff_right _ (key hA h₁)).1 h)
      (key (fun x v hne => not_congr (hA x v hne)) h₂)).trans (map_zero _).symm)
  rw [← hs, h0, add_zero]
  exact h₁

end Matrix

section Block

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {σ : SignRule D.Surface D.d} {i j l : Fin N}

/-- A point without discs is a cycle. -/
theorem SignRule.differential_single_eq_zero (hij : i ≠ j) {P : D.PathOn}
    {S : Set (D.Generator i j)} {x : S} (h : ∀ y, σ.discs m P x.1 y = 0) (r : ℤ) :
    σ.differential m P S (Finsupp.single x r) = 0 := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  refine Finsupp.ext fun y => ?_
  rw [differential, matrixMap_single_apply, h, mul_zero, Finsupp.zero_apply]

/-- The homology of the torsion generators of the families `i` and `j` has no torsion. -/
def SignRule.HasFreeHomology (σ : SignRule D.Surface D.d) (m : Fin D.k) (i j : Fin N)
    (P : D.PathOn) : Prop :=
  Module.IsTorsionFree ℤ ((torsionGenerators D m i j →₀ ℤ) ⧸
    LinearMap.range (σ.differential m P (torsionGenerators D m i j)))

variable {δ : PointedDegree} (hB : IsBlock D) {K : D.FamilyOn} {y : torsionGenerators D m j l}

include hB

/-- **The product with a point** whose triangles have a triangular matrix is bijective. -/
theorem bijective_product_right (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hs : HasUnitDiagonal fun (x : D.Generator i j) (v : D.Generator i l) =>
      σ.triangles m K x y.1 v) :
    Function.Bijective ((σ.product m K (torsionGenerators D m i j) _
      (torsionGenerators D m i l)).flip (.single y 1)) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hT : FurtherTheory.FloerNaturality.IsBlock D univ := fun a _ b _ =>
    windingSpan_eq_of_systemsJoined (hB.joined a b)
  rw [SignRule.product, productMap_flip_single]
  refine (hs.restrict (S := torsionGenerators D m i j) (S' := torsionGenerators D m i l)
    fun x v hne => ?_).bijective
  obtain ⟨ψ⟩ := SignRule.nonempty_triClass_of_triangles_ne_zero hne
  exact mem_torsionGenerators_iff hB.k_eq m hij hjl hil hT (mem_univ _) (mem_univ _) y.2 ψ

/-- The product with such a point keeps the degree. -/
theorem mem_degreeChains_product_iff (hp : HasProductDegree δ) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hs : HasUnitDiagonal fun (x : D.Generator i j) (v : D.Generator i l) =>
      σ.triangles m K x y.1 v) (hy : δ (D.pair j l hjl) y.1 = (D.d : ℚ) / 2) (e : ℚ)
    (s : torsionGenerators D m i j →₀ ℤ) : (σ.product m K (torsionGenerators D m i j) _
      (torsionGenerators D m i l)).flip (.single y 1) s ∈ degreeChains δ m hil e ↔
        s ∈ degreeChains δ m hij e := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hb := (bijective_product_right hB hij hjl hil hs).1
  rw [SignRule.product, productMap_flip_single] at hb ⊢
  refine matrixMap_mem_supported_iff hb fun x v hne => ?_
  have := (SignRule.degree_of_triangles_ne_zero (hij := hij) (hjl := hjl) (hil := hil) hB hp x.2 y.2
    hne).2
  rw [hy, sub_self, add_zero] at this
  rw [mem_ofPred_eq, mem_ofPred_eq, this]

end Block

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Q : MultiDiagram 4} {m : Fin Q.k} {σ : SignRule Q.Surface Q.d}
  {Δ : MultiAnalyticData Q} {J : Fin 4 → Fin 4 → Q.PathOn} {θ : Q.Generator 1 2}
  {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}

namespace SignRule

/-- The signed counts of the model of a short step or of a handleslide at regular paths `J`: `θ`,
`θ'`, `θ''` are the top corners of the three translate pairs. -/
structure IsMoveModel (σ : SignRule Q.Surface Q.d) (m : Fin Q.k) (Δ : MultiAnalyticData Q)
    (J : Fin 4 → Fin 4 → Q.PathOn) (θ : Q.Generator 1 2) (θ' : Q.Generator 2 3)
    (θ'' : Q.Generator 1 3) : Prop where
  /-- The paths are regular. -/
  path (i j : Fin 4) (h : i < j) : Δ.IsRegularPath 3 i j h.ne (J i j)
  /-- The first top corner is a cycle. -/
  cycle₁₂ (x : Q.Generator 1 2) : σ.discs m (J 1 2) θ x = 0
  /-- The second top corner is a cycle. -/
  cycle₂₃ (x : Q.Generator 2 3) : σ.discs m (J 2 3) θ' x = 0
  /-- The third top corner is a cycle. -/
  cycle₁₃ (x : Q.Generator 1 3) : σ.discs m (J 1 3) θ'' x = 0
  /-- The product of the first two top corners is the third one. -/
  product : ∃ K, Δ.IsRegularFamily 3 J 1 2 3 K ∧ IsUnit (σ.triangles m K θ θ' θ'') ∧
    ∀ v ≠ θ'', σ.triangles m K θ θ' v = 0
  /-- The triangles through the third top corner. -/
  small : ∃ K, Δ.IsRegularFamily 3 J 0 1 3 K ∧
    HasUnitDiagonal fun (x : Q.Generator 0 1) (v : Q.Generator 0 3) => σ.triangles m K x θ'' v

namespace IsMoveModel

variable (M : σ.IsMoveModel m Δ J θ θ' θ'') (hσ : σ.IsLawful m) (hB : IsBlock Q)
  (hθ : θ ∈ torsionGenerators Q m 1 2) (hθ' : θ' ∈ torsionGenerators Q m 2 3)
  {K : Q.FamilyOn} (hK : Δ.IsRegularFamily 3 J 0 1 2 K)

include M hσ hB hθ hθ' hK

/-- **The products with the two corners** are up to a sign the bijective product with the third one,
on homology. -/
theorem exists_factor : ∃ (K₂ K₄ : Q.FamilyOn) (hv : θ'' ∈ torsionGenerators Q m 1 3) (u : ℤˣ),
    Δ.IsRegularFamily 3 J 0 2 3 K₂ ∧ Δ.IsRegularFamily 3 J 0 1 3 K₄ ∧
      (∃ K₃, σ.triangles m K₃ θ θ' θ'' ≠ 0) ∧
      (HasUnitDiagonal fun (x : Q.Generator 0 1) (v : Q.Generator 0 3) =>
        σ.triangles m K₄ x θ'' v) ∧
      ∀ s, σ.differential m (J 0 1) (torsionGenerators Q m 0 1) s = 0 →
        (σ.product m K₂ (torsionGenerators Q m 0 2) _ (torsionGenerators Q m 0 3)).flip
            (.single ⟨θ', hθ'⟩ 1) ((σ.product m K _ _ _).flip (.single ⟨θ, hθ⟩ 1) s) -
          u • (σ.product m K₄ _ _ _).flip (.single ⟨θ'', hv⟩ 1) s ∈
            LinearMap.range (σ.differential m (J 0 3) _) := by
  have h01 := M.path 0 1 (by decide)
  have h12 := M.path 1 2 (by decide)
  have h02 := M.path 0 2 (by decide)
  have h23 := M.path 2 3 (by decide)
  have h13 := M.path 1 3 (by decide)
  have h03 := M.path 0 3 (by decide)
  obtain ⟨K₃, hK₃, hu, h0⟩ := M.product
  obtain ⟨K₄, hK₄, hs⟩ := M.small
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ (by decide) (by decide) (by decide) h02 h23 h03
  obtain ⟨ψ⟩ := nonempty_triClass_of_triangles_ne_zero hu.ne_zero
  have hv := (mem_torsionGenerators_iff hB.k_eq m (i := 1) (j := 2) (l := 3) (by decide)
    (by decide) (by decide) (fun a _ b _ => windingSpan_eq_of_systemsJoined (hB.joined a b))
    (mem_univ _) (mem_univ _) hθ' ψ).1 hθ
  obtain ⟨μ, hμ⟩ := hσ.exists_assoc hB h01 h12 h23 h02 h13 h03 hK hK₂ hK₃ hK₄
  have hne := hu.ne_zero
  obtain ⟨u, hu⟩ := hu
  refine ⟨K₂, K₄, hv, -(μ * u * (-1) ^ (Q.d * σ.parity _ _ θ').val), hK₂, hK₄, ⟨K₃, hne⟩, hs,
    fun s ds => ?_⟩
  have key := hμ s _ _ ds
    (differential_single_eq_zero (by decide) (x := ⟨θ, hθ⟩) M.cycle₁₂ 1)
    (differential_single_eq_zero (by decide) (x := ⟨θ', hθ'⟩) M.cycle₂₃ 1)
  have : Finite (Q.Generator 1 3) := (Q.pair 1 3 (by decide)).finite_generator
  have hv' : σ.product m K₃ (torsionGenerators Q m 1 2) (torsionGenerators Q m 2 3)
      (torsionGenerators Q m 1 3) (.single ⟨θ, hθ⟩ 1)
        ((σ.involution _ ^ Q.d) (.single ⟨θ', hθ'⟩ 1)) =
        ((-1) ^ (Q.d * σ.parity _ _ θ').val * (u : ℤ)) • .single ⟨θ'', hv⟩ 1 := by
    classical
    refine Finsupp.ext fun w => ?_
    rw [involution_pow_single, SignRule.product, productMap_single, one_smul,
      matrixMap_single_apply, Finsupp.smul_apply, Finsupp.single_apply, one_mul]
    split_ifs with h
    · rw [← h, hu, smul_eq_mul, mul_one]
    · rw [h0 _ fun h' => h (Subtype.ext h').symm, mul_zero, smul_zero]
  rw [hv', map_smul] at key
  convert key using 1
  rw [LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply, sub_eq_add_neg,
    Units.smul_def, Units.smul_def, Units.val_neg, neg_smul, neg_neg, smul_smul]
  push_cast
  ring_nf

omit hK

/-- **The old circles have free homology** when the new ones have. -/
theorem hasFreeHomology (h : σ.HasFreeHomology m 0 2 (J 0 2)) :
    σ.HasFreeHomology m 0 1 (J 0 1) := by
  have h01 := M.path 0 1 (by decide)
  have h12 := M.path 1 2 (by decide)
  have h02 := M.path 0 2 (by decide)
  have h23 := M.path 2 3 (by decide)
  have h13 := M.path 1 3 (by decide)
  have h03 := M.path 0 3 (by decide)
  have cl := fun {i j : Fin 4} (hij : i ≠ j) => isClassClosed_torsionGenerators (D := Q) m hij
  obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver Δ (by decide) (by decide) (by decide) h01 h12 h02
  obtain ⟨K₂, K₄, hv, u, hK₂, hK₄, -, hs, hu⟩ := M.exists_factor hσ hB hθ hθ' hK
  refine isTorsionFree_of_comp (hσ.differential_differential hB.k_eq h01
    (isDiscSetting_hat hB.isAdmissible (cl (by decide))))
    (fun s => ⟨_, hσ.differential_product_right hB.k_eq hB.isAdmissible h01 h12 h02 hK
      (cl (by decide)) (cl (by decide)) (cl (by decide)) s
      (differential_single_eq_zero (by decide) (x := ⟨θ, hθ⟩) M.cycle₁₂ 1)⟩)
    (fun s => ⟨_, hσ.differential_product_right hB.k_eq hB.isAdmissible h02 h23 h03 hK₂
      (cl (by decide)) (cl (by decide)) (cl (by decide)) s
      (differential_single_eq_zero (by decide) (x := ⟨θ', hθ'⟩) M.cycle₂₃ 1)⟩)
    (bijective_product_right hB (y := ⟨θ'', hv⟩) (by decide) (by decide) (by decide) hs)
    (fun s => hσ.differential_product_right hB.k_eq hB.isAdmissible h01 h13 h03 hK₄
      (cl (by decide)) (cl (by decide)) (cl (by decide)) s
      (differential_single_eq_zero (by decide) (x := ⟨θ'', hv⟩) M.cycle₁₃ 1)) hu h

include hK

/-- **Products with the new circles** take free tops to free tops. -/
theorem isPerfect {δ : PointedDegree} (hp : HasProductDegree δ)
    (e : δ (Q.pair 1 2 (by decide)) θ = (Q.d : ℚ) / 2)
    (e' : δ (Q.pair 2 3 (by decide)) θ' = (Q.d : ℚ) / 2)
    (h : ∃ t, IsFreeTop (σ.differential m (J 0 2) _)
      (degreeChains δ m (i := 0) (j := 2) (by decide) (Q.d / 2)) t) :
    IsPerfect (σ.differential m (J 0 1) _)
      (degreeChains δ m (i := 0) (j := 1) (by decide) (Q.d / 2)) (σ.differential m (J 1 2) _)
      (degreeChains δ m (i := 1) (j := 2) (by decide) (Q.d / 2)) (σ.differential m (J 0 2) _)
      (degreeChains δ m (i := 0) (j := 2) (by decide) (Q.d / 2))
      (σ.product m K _ _ (torsionGenerators Q m 0 2)) := by
  have h01 := M.path 0 1 (by decide)
  have h12 := M.path 1 2 (by decide)
  have h02 := M.path 0 2 (by decide)
  have h23 := M.path 2 3 (by decide)
  have h13 := M.path 1 3 (by decide)
  have h03 := M.path 0 3 (by decide)
  have cl := fun {i j : Fin 4} (hij : i ≠ j) => isClassClosed_torsionGenerators (D := Q) m hij
  obtain ⟨K₂, K₄, hv, u, hK₂, hK₄, ⟨K₃, hne⟩, hs, hu⟩ := M.exists_factor hσ hB hθ hθ' hK
  have ev := (degree_of_triangles_ne_zero (i := 1) (j := 2) (l := 3) (hij := by decide)
    (hjl := by decide) (hil := by decide) hB hp hθ hθ' hne).2
  rw [e, e', sub_self, add_zero] at ev
  have m₁ : (.single ⟨θ, hθ⟩ 1 : torsionGenerators Q m 1 2 →₀ ℤ) ∈
      degreeChains δ m (i := 1) (j := 2) (by decide) (Q.d / 2) :=
    Finsupp.single_mem_supported _ _ e
  have m₂ : (.single ⟨θ', hθ'⟩ 1 : torsionGenerators Q m 2 3 →₀ ℤ) ∈
      degreeChains δ m (i := 2) (j := 3) (by decide) (Q.d / 2) :=
    Finsupp.single_mem_supported _ _ e'
  have c₁ := differential_single_eq_zero (by decide) (x := (⟨θ, hθ⟩ : torsionGenerators Q m 1 2))
    M.cycle₁₂ 1
  have c₂ := differential_single_eq_zero (by decide) (x := (⟨θ', hθ'⟩ : torsionGenerators Q m 2 3))
    M.cycle₂₃ 1
  have c₃ := differential_single_eq_zero (by decide) (x := (⟨θ'', hv⟩ : torsionGenerators Q m 1 3))
    M.cycle₁₃ 1
  exact (hσ.isMarkedProduct hB hp h01 h12 h02 hK).isPerfect_of_bijective m₁ c₁
    (hσ.isMarkedMap_right hB hp h02 h23 h03 hK₂ m₂ c₂ _)
    (bijective_product_right hB (by decide) (by decide) (by decide) hs)
    (fun s => hσ.differential_product_right hB.k_eq hB.isAdmissible h01 h13 h03 hK₄
      (cl (by decide)) (cl (by decide)) (cl (by decide)) s c₃)
    (mem_degreeChains_product_iff hB hp (by decide) (by decide) (by decide) hs ev _) u hu h

end IsMoveModel

end SignRule

end RefinedNotions.SignedNaturality
