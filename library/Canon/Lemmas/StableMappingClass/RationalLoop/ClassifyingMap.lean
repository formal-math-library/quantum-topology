import Canon.Lemmas.StableMappingClass.RationalLoop.ComponentMap
import Canon.Lemmas.StableMappingClass.RationalLoop.EvenModel
import Canon.Lemmas.StableMappingClass.RationalLoop.RelativeCycle

/-!
# The map to the product of the models

A monoid with small spheres maps additively to the product of the models of those degrees
`2, 4, …, 2N` in which it has a non-zero sphere, detecting and realising the spheres.

## Main definitions

* `StableMappingClass.RationalLoop.IsModelMap`: the properties of the map.

## Main results

* `StableMappingClass.RationalLoop.exists_isModelMap`: the map.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {L L' X : SSet.{0}} {V W : SMod}

/-- The map to a product of two maps. -/
def prodLift (f : L ⟶ underlying V) (g : L ⟶ underlying W) : L ⟶ underlying (prodMod V W) :=
  lift f g ≫ (underlyingProdIso V W).hom

/-- The first projection of a product. -/
def prodFst (V W : SMod) : underlying (prodMod V W) ⟶ underlying V :=
  (underlyingProdIso V W).inv ≫ fst _ _

/-- The second projection of a product. -/
def prodSnd (V W : SMod) : underlying (prodMod V W) ⟶ underlying W :=
  (underlyingProdIso V W).inv ≫ snd _ _

/-- Composing a map to a product with the projections. -/
theorem prodLift_proj (f : L ⟶ underlying V) (g : L ⟶ underlying W) :
    prodLift f g ≫ prodFst V W = f ∧ prodLift f g ≫ prodSnd V W = g := by
  constructor <;> simp [prodLift, prodFst, prodSnd]

/-- A map to a product is the pair of its components. -/
theorem prodLift_eta (y : L ⟶ underlying (prodMod V W)) :
    prodLift (y ≫ prodFst V W) (y ≫ prodSnd V W) = y := by
  ext n x
  rfl

/-- Composing before a pair composes both components. -/
theorem comp_prodLift (k : L' ⟶ L) (f : L ⟶ underlying V) (g : L ⟶ underlying W) :
    k ≫ prodLift f g = prodLift (k ≫ f) (k ≫ g) := by
  simp [prodLift, ← Category.assoc]

/-- Sums of pairs are componentwise. -/
theorem prodLift_add (f f' : L ⟶ underlying V) (g g' : L ⟶ underlying W) :
    prodLift f g + prodLift f' g' = prodLift (f + f') (g + g') := by
  ext n x
  exact (add_app _ _ n x).trans (Prod.ext (add_app f f' n x).symm (add_app g g' n x).symm)

/-- Scalar multiples of pairs are componentwise. -/
theorem smul_prodLift (r : ℚ) (f : L ⟶ underlying V) (g : L ⟶ underlying W) :
    r • prodLift f g = prodLift (r • f) (r • g) := by
  ext n x
  exact (smul_app r _ n x).trans (Prod.ext (smul_app r f n x).symm (smul_app r g n x).symm)

/-- The zero pair. -/
theorem prodLift_zero : prodLift (0 : L ⟶ underlying V) (0 : L ⟶ underlying W) = 0 := rfl

/-- The cocycle of a scalar multiple. -/
theorem modelCochain_smul {n : ℕ} (r : ℚ) (f : L ⟶ underlying (cocycleMod n)) :
    modelCochain (r • f) = r • modelCochain f := by
  funext x
  exact congrArg (fun v : (cocycleMod n).obj (op ⦋n⦌) =>
    v.1 (SSet.stdSimplex.objEquiv.symm (𝟙 _))) (smul_app r f _ x)

/-- Every relative cycle of dimension `n` is null. -/
def IsRelAcyclic (V : SMod) (n : ℕ) : Prop :=
  ∀ y : Δ[n] ⟶ underlying V, (∂Δ[n]).ι ≫ y = 0 → ∃ w : Δ[n + 1] ⟶ underlying V,
    (∀ i : Fin (n + 1), SSet.stdSimplex.δ i.succ ≫ w = 0) ∧ SSet.stdSimplex.δ 0 ≫ w = y

/-- An additive map to a product of models of degrees among `2, 4, …, 2N`, detecting the spheres
of these degrees and realising relative cycles. -/
structure IsModelMap (A : HMonoid X) (N : ℕ) (φ : X ⟶ underlying V) : Prop where
  rank : ∀ d, Module.rank ℚ (homol (freeS.obj (underlying V)) d) ≤
    (Nat.card (monomials N d) : Cardinal)
  mul_comp : Homotopic (A.mul ≫ φ) (fst X X ≫ φ + snd X X ≫ φ)
  one_comp : φ.app (op ⦋0⦌) A.one = 0
  detect : ∀ m < N, ∀ b : (∂Δ[2 * m + 3] : SSet.{0}) ⟶ X,
    (∃ c, (∂Δ[2 * m + 3]).ι ≫ c = b ≫ φ) → mapH b (2 * m + 2) = 0
  realise : ∀ (n : ℕ) (y : Δ[n] ⟶ underlying V), (∂Δ[n]).ι ≫ y = 0 → ∃ k > 0, ∀ j : ℕ,
    ∃ e : Δ[n] ⟶ X, (∂Δ[n]).ι ≫ e = A.unit _ ∧ ∃ w : Δ[n + 1] ⟶ underlying V,
      (∀ i : Fin (n + 1), SSet.stdSimplex.δ i.succ ≫ w = 0) ∧
        SSet.stdSimplex.δ 0 ≫ w = e ≫ φ - ((j * k : ℕ) : ℚ) • y
  acyclic : ∀ n, (∀ m < N, n ≠ 2 * m + 2) → IsRelAcyclic V n

/-- The models have only null relative cycles outside their degree. -/
theorem isRelAcyclic_cocycleMod {q n : ℕ} (h : n ≠ q) : IsRelAcyclic (cocycleMod q) n :=
  fun y hy => exists_cone_of_homol_eq_zero (homol_cocycleMod_eq_zero h) y hy

/-- The point has only null relative cycles. -/
theorem isRelAcyclic_pointMod (n : ℕ) : IsRelAcyclic pointMod n := fun y _ =>
  ⟨0, fun _ => rfl, by ext m x; exact Subsingleton.elim (α := PUnit) _ _⟩

/-- A map fixing the unit sends the constant map at it to zero. -/
theorem unit_comp_eq_zero {A : HMonoid X} {φ : X ⟶ underlying V}
    (h : φ.app (op ⦋0⦌) A.one = 0) (L : SSet.{0}) : A.unit L ≫ φ = 0 := by
  rw [HMonoid.unit, SSet.const_comp, h, const_zero]

/-- The empty product. -/
theorem isModelMap_zero (A : HMonoid X) : IsModelMap A 0 (0 : X ⟶ underlying pointMod) where
  rank := rank_homol_pointMod_le
  mul_comp := Homotopic.of_eq (by ext k x; exact Subsingleton.elim (α := PUnit) _ _)
  one_comp := rfl
  detect m hm := absurd hm (Nat.not_lt_zero m)
  realise n y _ := ⟨1, one_pos, fun j => ⟨A.unit _, A.comp_unit _, 0, fun _ => rfl, by
    ext m x; exact Subsingleton.elim (α := PUnit) _ _⟩⟩
  acyclic n _ := isRelAcyclic_pointMod n

/-- A degree without non-zero spheres adds nothing. -/
theorem IsModelMap.skip {A : HMonoid X} {N : ℕ} {φ : X ⟶ underlying V} (h : IsModelMap A N φ)
    (hN : ∀ b : (∂Δ[2 * N + 3] : SSet.{0}) ⟶ X, mapH b (2 * N + 2) = 0) :
    IsModelMap A (N + 1) φ where
  rank d := (h.rank d).trans (Nat.cast_le.2 (card_monomials_mono N d))
  mul_comp := h.mul_comp
  one_comp := h.one_comp
  detect m hm b hb := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact h.detect m hm b hb
    · exact hN b
  realise := h.realise
  acyclic n hn := h.acyclic n fun m hm => hn m (Nat.lt_succ_of_lt hm)

/-- One more factor. -/
theorem IsModelMap.prod {A : HMonoid X} {N : ℕ} {φ : X ⟶ underlying V} (h : IsModelMap A N φ)
    {ψ : X ⟶ underlying (cocycleMod (2 * N + 2))}
    (hmul : Homotopic (A.mul ≫ ψ) (fst X X ≫ ψ + snd X X ≫ ψ))
    (hone : ψ.app (op ⦋0⦌) A.one = 0)
    (hdet : ∀ b : (∂Δ[2 * N + 3] : SSet.{0}) ⟶ X, (∃ c, (∂Δ[2 * N + 3]).ι ≫ c = b ≫ ψ) →
      mapH b (2 * N + 2) = 0)
    (hreal : ∀ r : ℚ, ∃ k > 0, ∀ j : ℕ, ∃ e : Δ[2 * N + 2] ⟶ X,
      (∂Δ[2 * N + 2]).ι ≫ e = A.unit _ ∧
        modelCochain (e ≫ ψ) (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = ((j * k : ℕ) : ℚ) * r) :
    IsModelMap A (N + 1) (prodLift φ ψ) where
  rank := rank_homol_prodMod_le h.rank
  mul_comp := by
    rw [comp_prodLift, comp_prodLift, comp_prodLift, prodLift_add]
    exact ((h.mul_comp.lift_left _).trans (Homotopic.lift_right _ hmul)).comp_right _
  one_comp := Prod.ext h.one_comp hone
  detect m hm b := by
    rintro ⟨c, hc⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact h.detect m hm b ⟨c ≫ prodFst V _, by
        rw [← Category.assoc, hc, Category.assoc, (prodLift_proj φ ψ).1]⟩
    · exact hdet b ⟨c ≫ prodSnd V _, by
        rw [← Category.assoc, hc, Category.assoc, (prodLift_proj φ ψ).2]⟩
  realise n y hy := by
    have hy₁ : (∂Δ[n]).ι ≫ y ≫ prodFst V _ = 0 := by rw [← Category.assoc, hy]; rfl
    have hy₂ : (∂Δ[n]).ι ≫ y ≫ prodSnd V _ = 0 := by rw [← Category.assoc, hy]; rfl
    have hrel : ∀ {U : SMod} (χ : X ⟶ underlying U) (hχ : χ.app (op ⦋0⦌) A.one = 0)
        (e : Δ[n] ⟶ X), (∂Δ[n]).ι ≫ e = A.unit _ → ∀ (c : ℚ) (z : Δ[n] ⟶ underlying U),
          (∂Δ[n]).ι ≫ z = 0 → (∂Δ[n]).ι ≫ (e ≫ χ - c • z) = 0 := fun χ hχ e he c z hz => by
      rw [comp_sub, comp_smul, hz, smul_zero, sub_zero, ← Category.assoc, he,
        unit_comp_eq_zero hχ]
    have heq : ∀ (e : Δ[n] ⟶ X) (c : ℚ),
        e ≫ prodLift φ ψ - c • y = prodLift (e ≫ φ - c • (y ≫ prodFst V _))
          (e ≫ ψ - c • (y ≫ prodSnd V _)) := fun e c => by
      rw [sub_eq_iff_eq_add]
      conv_rhs => rw [← prodLift_eta y, smul_prodLift, prodLift_add, (prodLift_proj _ _).1,
        (prodLift_proj _ _).2, sub_add_cancel, sub_add_cancel]
      exact comp_prodLift e φ ψ
    by_cases hn : n = 2 * N + 2
    · subst hn
      obtain ⟨k, hk, hk'⟩ := hreal (modelCochain (y ≫ prodSnd V _)
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      refine ⟨k, hk, fun j => ?_⟩
      obtain ⟨e, he, hev⟩ := hk' j
      obtain ⟨w, hw, hw₀⟩ := h.acyclic (2 * N + 2) (fun m hm => by omega) _
        (hrel φ h.one_comp e he ((j * k : ℕ) : ℚ) _ hy₁)
      refine ⟨e, he, prodLift w 0, fun i => ?_, ?_⟩
      · rw [comp_prodLift, hw i, comp_zero', prodLift_zero]
      · rw [comp_prodLift, hw₀, comp_zero', heq]
        refine congrArg (prodLift _) (sub_eq_zero.2 (eq_of_boundary_eq_zero ?_ ?_ ?_)).symm
        · rw [← Category.assoc, he, unit_comp_eq_zero hone]
        · rw [comp_smul, hy₂, smul_zero]
        · rw [hev, modelCochain_smul]
          rfl
    · obtain ⟨k, hk, hk'⟩ := h.realise n _ hy₁
      refine ⟨k, hk, fun j => ?_⟩
      obtain ⟨e, he, w, hw, hw₀⟩ := hk' j
      obtain ⟨v, hv, hv₀⟩ := isRelAcyclic_cocycleMod hn _
        (hrel ψ hone e he ((j * k : ℕ) : ℚ) _ hy₂)
      refine ⟨e, he, prodLift w v, fun i => ?_, ?_⟩
      · rw [comp_prodLift, hw i, hv i, prodLift_zero]
      · rw [comp_prodLift, hw₀, hv₀, heq]
  acyclic n hn y hy := by
    obtain ⟨w, hw, hw₀⟩ := h.acyclic n (fun m hm => hn m (Nat.lt_succ_of_lt hm))
      (y ≫ prodFst V _) (by rw [← Category.assoc, hy]; rfl)
    obtain ⟨v, hv, hv₀⟩ := isRelAcyclic_cocycleMod (hn N (Nat.lt_succ_self N))
      (y ≫ prodSnd V _) (by rw [← Category.assoc, hy]; rfl)
    exact ⟨prodLift w v, fun i => by rw [comp_prodLift, hw i, hv i, prodLift_zero],
      by rw [comp_prodLift, hw₀, hv₀, prodLift_eta]⟩

/-- A monoid with small spheres and strict unit has a map to a product of models. -/
theorem exists_isModelMap [SSet.KanComplex X] {A : HMonoid X} (hA : HasSmallSpheres A)
    (h1 : A.mul.app (op ⦋0⦌) (A.one, A.one) = A.one) :
    ∀ N, ∃ (V : SMod) (φ : X ⟶ underlying V), IsModelMap A N φ
  | 0 => ⟨_, _, isModelMap_zero A⟩
  | N + 1 => by
    obtain ⟨V, φ, h⟩ := exists_isModelMap hA h1 N
    by_cases hs : ∃ (s : X _⦋2 * N + 2⦌) (hs : IsBased A.one s), sphereClass A.one s hs ≠ 0
    · obtain ⟨s, hs, hne⟩ := hs
      obtain ⟨ψ, hmul, hone, hdet, hreal⟩ := exists_componentMap hA h1 hs hne
      exact ⟨_, _, h.prod hmul hone hdet hreal⟩
    · refine ⟨V, φ, h.skip fun b => LinearMap.ext fun x => ?_⟩
      obtain ⟨s, hs', hb⟩ := exists_based_homotopic (n := 2 * N + 1) hA.edge b
      have hz : sphereClass A.one s hs' = 0 := not_not.1 fun hne => hs ⟨s, hs', hne⟩
      have := mapH_faceSphere_mem_span hs' x
      rw [hz, Submodule.span_zero_singleton, Submodule.mem_bot] at this
      rw [hb.mapH_eq]
      exact this

end StableMappingClass.RationalLoop
