import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RowBend
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Semisimplification

/-!
# Bands on a row of petals

A petal of `a` strands meets a line in two bundles of `a` points, side by side. For petals in a
row, the band sums over the matchings of each of the two bundles of a petal with those of another
colour, weighted by the entry of the inverse Gram matrix at their two bends: this is the weight
left by the polynomial in loops round a bundle. Between the Jones–Wenzl idempotents of two
colourings the band is zero unless they agree, and then the product of the inverse traces.

Morphisms into the idempotent of a colouring pair through the closure trace with a rank equal to
the multiplicity of the unit object in its image in the semisimplification.

## Main results

* `Canon.TL.petalIdem_comp_petalBand_comp`
* `Canon.TL.exists_linearIndependent_closureTrace`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Idempotents Module Polynomial
open Canon.PlanarMatching (rightBend leftBend)

namespace Canon

/-- The number of points of a row of petals with the given numbers of strands, each petal meeting
the row twice. -/
def PlanarMatching.petalSize : ∀ {g : ℕ}, (Fin g → ℕ) → ℕ
  | 0, _ => 0
  | g + 1, a => petalSize (fun j => a j.castSucc) + a (Fin.last g) + a (Fin.last g)

open PlanarMatching (petalSize)

/-- The diagram made of a pair of diagrams for each petal, side by side. -/
def PlanarMatching.petalMatching : ∀ {g : ℕ} {a b : Fin g → ℕ},
    (∀ j, PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j)) →
      PlanarMatching (petalSize a) (petalSize b)
  | 0, _, _, _ => PlanarMatching.id 0
  | g + 1, _, _, X =>
      ((petalMatching fun j => X j.castSucc).tensor (X (Fin.last g)).1).tensor (X (Fin.last g)).2

namespace TL

open PlanarMatching (petalMatching)

variable {K : Type u} [Field K] (δ : K) {g : ℕ}

/-- The Jones–Wenzl idempotents on all the bundles of a row of petals. -/
def petalIdem : ∀ {g : ℕ} (a : Fin g → ℕ),
    TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)
  | 0, _ => 𝟙 (TLCat.of δ 0)
  | g + 1, a => tensorHom δ (tensorHom δ (petalIdem fun j => a j.castSucc)
      (jonesWenzl δ (a (Fin.last g))).asHom) (jonesWenzl δ (a (Fin.last g))).asHom

/-- The band of a row of petals: pairs of diagrams between the bundles of each petal, weighted by
the inverse Gram matrices at their bends. -/
def petalBand (a b : Fin g → ℕ) : TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize b) :=
  ∑ X : ∀ j, PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j),
    (∏ j, (gramMatrix δ (a j + b j))⁻¹ (rightBend (X j).2) (leftBend (X j).1)) •
      diagram δ (petalMatching X)

variable {δ}

/-- Straight strands in every bundle are straight strands. -/
theorem diagram_petalMatching_id : ∀ {g : ℕ} (a : Fin g → ℕ),
    diagram δ (petalMatching fun j => (PlanarMatching.id (a j), PlanarMatching.id (a j))) =
      𝟙 (TLCat.of δ (petalSize a))
  | 0, _ => diagram_id δ 0
  | g + 1, a => by
    refine (tensorHom_diagram _ _).symm.trans ?_
    refine (congrArg (tensorHom δ · _) (tensorHom_diagram _ _).symm).trans ?_
    refine (congrArg₂ (tensorHom δ) (congrArg₂ (tensorHom δ)
      (diagram_petalMatching_id fun j => a j.castSucc) (diagram_id δ _)) (diagram_id δ _)).trans ?_
    exact (congrArg (tensorHom δ · _) tensorHom_id_id).trans tensorHom_id_id

variable {k : ℕ} (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Chebyshev.S K j).eval δ ≠ 0)
include hu

/-- The idempotent of a row of petals is idempotent. -/
theorem petalIdem_comp_self : ∀ {g : ℕ} {a : Fin g → ℕ}, (∀ j, a j ≤ k) →
    petalIdem δ a ≫ petalIdem δ a = petalIdem δ a
  | 0, _, _ => Category.id_comp _
  | g + 1, a, ha => by
    have hJ : (jonesWenzl δ (a (Fin.last g))).asHom ≫ (jonesWenzl δ (a (Fin.last g))).asHom =
        (jonesWenzl δ (a (Fin.last g))).asHom :=
      (isJonesWenzl_jonesWenzl_of_le hu (show a (Fin.last g) ≤ k + 1 by
        have := ha (Fin.last g); omega)).isIdempotentElem
    exact ((tensorHom_comp _ _ _ _).trans (congrArg₂ (tensorHom δ)
      ((tensorHom_comp _ _ _ _).trans (congrArg₂ (tensorHom δ)
        (petalIdem_comp_self fun j => ha j.castSucc) hJ)) hJ))

/-- A row of diagrams between idempotents vanishes as soon as one bundle does. -/
theorem petalIdem_comp_petalMatching_comp : ∀ {g : ℕ} {a b : Fin g → ℕ}, (∀ j, a j ≤ k) →
    (∀ j, b j ≤ k) → ∀ X : (∀ j, PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j)),
    (∃ j, a j ≠ b j ∨ ∃ h : b j = a j, (X j).1.cast rfl h ≠ PlanarMatching.id (a j) ∨
      (X j).2.cast rfl h ≠ PlanarMatching.id (a j)) →
    petalIdem δ a ≫ diagram δ (petalMatching X) ≫ petalIdem δ b = 0
  | 0, _, _, _, _, _, ⟨j, _⟩ => j.elim0
  | g + 1, a, b, ha, hb, X, ⟨j, hj⟩ => by
    have key : ∀ {n₁ n₂ n₃ m₁ m₂ m₃ : ℕ} (f₁ : TLCat.of δ n₁ ⟶ TLCat.of δ n₁)
        (f₂ : TLCat.of δ n₂ ⟶ TLCat.of δ n₂) (f₃ : TLCat.of δ n₃ ⟶ TLCat.of δ n₃)
        (D₁ : PlanarMatching n₁ m₁) (D₂ : PlanarMatching n₂ m₂) (D₃ : PlanarMatching n₃ m₃)
        (h₁ : TLCat.of δ m₁ ⟶ TLCat.of δ m₁) (h₂ : TLCat.of δ m₂ ⟶ TLCat.of δ m₂)
        (h₃ : TLCat.of δ m₃ ⟶ TLCat.of δ m₃),
        tensorHom δ (tensorHom δ f₁ f₂) f₃ ≫ diagram δ ((D₁.tensor D₂).tensor D₃) ≫
          tensorHom δ (tensorHom δ h₁ h₂) h₃ =
        tensorHom δ (tensorHom δ (f₁ ≫ diagram δ D₁ ≫ h₁) (f₂ ≫ diagram δ D₂ ≫ h₂))
          (f₃ ≫ diagram δ D₃ ≫ h₃) := fun f₁ f₂ f₃ D₁ D₂ D₃ h₁ h₂ h₃ => by
      rw [← tensorHom_diagram, ← tensorHom_diagram, tensorHom_comp, tensorHom_comp,
        tensorHom_comp, tensorHom_comp]
    refine (key _ _ _ _ _ _ _ _ _).trans ?_
    have hzero : ∀ {n m : ℕ}, n ≤ k → m ≤ k → ∀ D : PlanarMatching n m,
        (n ≠ m ∨ ∃ h : m = n, D.cast rfl h ≠ PlanarMatching.id n) →
        (jonesWenzl δ n).asHom ≫ diagram δ D ≫ (jonesWenzl δ m).asHom = 0 := by
      intro n m hn hm D hD
      rcases hD with hne | ⟨rfl, hD⟩
      · exact jonesWenzl_comp_comp_eq_zero (N := k + 1) hu (by omega) (by omega) hne _
      · have h0 := (isJonesWenzl_jonesWenzl_of_le hu (show m ≤ k + 1 by
            omega)).isInternalClasp.diagram_mul
          (D := D) hD
        change (jonesWenzl δ m).asHom ≫ diagram δ D = 0 at h0
        rw [← Category.assoc, h0, Limits.zero_comp]
    rcases j.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
    · rw [petalIdem_comp_petalMatching_comp (fun i => ha i.castSucc) (fun i => hb i.castSucc)
        (fun i => X i.castSucc) ⟨i, hj⟩, zero_tensorHom, zero_tensorHom]
      rfl
    · rcases hj with hne | ⟨h, h1 | h2⟩
      · rw [hzero (ha _) (hb _) (X _).1 (.inl hne), tensorHom_zero, zero_tensorHom]
        rfl
      · rw [hzero (ha _) (hb _) (X _).1 (.inr ⟨h, h1⟩), tensorHom_zero, zero_tensorHom]
        rfl
      · rw [hzero (ha _) (hb _) (X _).2 (.inr ⟨h, h2⟩), tensorHom_zero]
        rfl

open Classical in
/-- Between two colourings the band is zero unless they agree, and then a multiple of the
idempotent. -/
theorem petalIdem_comp_petalBand_comp {a b : Fin g → ℕ} (ha : ∀ j, a j ≤ k) (hb : ∀ j, b j ≤ k)
    (hG : ∀ n ≤ 2 * k, IsUnit (gramMatrix δ n).det) :
    petalIdem δ a ≫ petalBand δ a b ≫ petalIdem δ b =
      if h : a = b then (∏ j, (closureTrace (jonesWenzl δ (a j)).asHom)⁻¹) •
        (petalIdem δ a ≫ eqToHom (of_congr (congrArg petalSize h))) else 0 := by
  split_ifs with h
  · subst h
    rw [petalBand, Preadditive.sum_comp, Preadditive.comp_sum,
      Finset.sum_eq_single (fun j => (PlanarMatching.id (a j), PlanarMatching.id (a j)))]
    · rw [eqToHom_refl, Category.comp_id, Linear.smul_comp, Linear.comp_smul,
        diagram_petalMatching_id, Category.id_comp, petalIdem_comp_self hu ha]
      congr 1
      exact Finset.prod_congr rfl fun j _ => eq_inv_of_mul_eq_one_right
        (closureTrace_jonesWenzl_mul_gramMatrix_inv
          (isJonesWenzl_jonesWenzl_of_le hu (show a j ≤ k + 1 by have := ha j; omega))
          (hG _ (by have := ha j; omega)))
    · intro X _ hX
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hX
      rw [Linear.smul_comp, Linear.comp_smul, petalIdem_comp_petalMatching_comp hu ha hb X
        ⟨j, .inr ⟨rfl, not_and_or.1 fun e => hj (Prod.ext e.1 e.2)⟩⟩, smul_zero]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [petalBand, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun X _ => by
      rw [Linear.smul_comp, Linear.comp_smul,
        petalIdem_comp_petalMatching_comp hu ha hb X ⟨j, .inl hj⟩, smul_zero]

omit hu in
/-- Morphisms from no points through an idempotent pair with rank the multiplicity of the unit
object in the semisimplification. -/
theorem exists_linearIndependent_closureTrace {n : ℕ} (e : TLCat.of δ n ⟶ TLCat.of δ n)
    (he : e ≫ e = e) :
    ∃ x : Fin (finrank K ((imageFunctor δ).obj ((toKaroubi (TLCat δ)).obj (TLCat.of δ 0)) ⟶
        (imageFunctor δ).obj ⟨TLCat.of δ n, e, he⟩)) → (TLCat.of δ 0 ⟶ TLCat.of δ n),
      LinearIndependent K fun i => fun y : TLCat.of δ n ⟶ TLCat.of δ 0 =>
        closureTrace (x i ≫ e ≫ y) := by
  set S := (imageFunctor δ).obj ((toKaroubi (TLCat δ)).obj (TLCat.of δ 0))
  set T := (imageFunctor δ).obj ⟨TLCat.of δ n, e, he⟩
  let lift : (TLCat.of δ 0 ⟶ TLCat.of δ n) →ₗ[K] (S ⟶ T) :=
    { toFun := fun x => (imageFunctor δ).map ⟨x ≫ e, by
        simp only [toKaroubi_obj_p, Category.assoc, he]
        exact Category.id_comp _⟩
      map_add' := fun x y => by
        rw [← Functor.map_add]
        exact congrArg _ (Karoubi.hom_ext _ _ (Preadditive.add_comp _ _ _ x y e))
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← Functor.map_smul]
        exact congrArg _ (Karoubi.hom_ext _ _ (Linear.smul_comp _ _ _ r x e)) }
  have hsurj : Function.Surjective lift := fun f => by
    obtain ⟨f, rfl⟩ := (imageFunctor δ).map_surjective f
    exact ⟨f.f, congrArg (imageFunctor δ).map (Karoubi.hom_ext _ _ (Karoubi.comp_p f))⟩
  let pair : (TLCat.of δ 0 ⟶ TLCat.of δ n) →ₗ[K] (TLCat.of δ n ⟶ TLCat.of δ 0) → K :=
    LinearMap.pi fun y => closureTrace.comp (Linear.rightComp K (TLCat.of δ 0) (e ≫ y))
  have hker : LinearMap.ker pair = LinearMap.ker lift := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine Iff.trans ?_ (imageFunctor_map_eq_zero_iff _).symm
    refine ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
    · rw [closureTrace_comp_comm]
      simpa [pair] using congrFun h y
    · have := h y
      rw [closureTrace_comp_comm] at this
      simpa [pair] using this
  have hfin : finrank K (S ⟶ T) = finrank K (LinearMap.range pair) := by
    rw [← (pair.quotKerEquivRange).finrank_eq, hker,
      (LinearMap.quotKerEquivOfSurjective lift hsurj).finrank_eq]
  have : Module.Finite K (TLCat.of δ 0 ⟶ TLCat.of δ n) := .of_basis (basis δ 0 n)
  let b := Module.finBasisOfFinrankEq K (LinearMap.range pair) hfin.symm
  choose x hx using fun i => (b i).2
  refine ⟨x, ?_⟩
  have := b.linearIndependent.map' (LinearMap.range pair).subtype (Submodule.ker_subtype _)
  have hfun : (fun i => pair (x i)) = (LinearMap.range pair).subtype ∘ b := funext hx
  exact hfun.symm ▸ this

end TL

end Canon

end
