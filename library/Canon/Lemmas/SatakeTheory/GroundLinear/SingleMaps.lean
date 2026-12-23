import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary
import Canon.Lemmas.SatakeTheory.GroundLinear.TotalQuasiIso

/-!
# Maps between single complexes of modules

The maps of the operator category between single complexes of `A`-modules are the chain maps of
complexes of `A`-modules.

## Main results

* `SatakeTheory.ActionTuple.bijective_single_map`
-/

universe u

open CategoryTheory DirectSum InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {K L : ChainComplex (ModuleCat.{u} A) ℤ}

lemma term_injective (K : ChainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    Function.Injective (term K n) :=
  DirectSum.of_injective (β := fun n => K.X n) n

/-- An `A`-linear map of complexes of `k`-modules is a chain map of complexes of `A`-modules. -/
theorem exists_totalMap_eq (g : total k K ⟶ total k L)
    (hg : ∀ (b : A) (x : ⨁ n, K.X n), g.toLinearMap (b • x) =
      (b • (show ⨁ n, L.X n from g.toLinearMap x) : ⨁ n, L.X n)) :
    ∃ f : K ⟶ L, ∀ x, totalMap f x = g.toLinearMap x := by
  have hmem : ∀ n (y : K.X n), ∃ z : L.X n, term L n z = g.toLinearMap (term K n y) := fun n y =>
    g.map_mem ⟨y, rfl⟩
  choose φ hφ using hmem
  let f₀ : ∀ n, K.X n ⟶ L.X n := fun n => ModuleCat.ofHom
    { toFun := φ n
      map_add' := fun x y => term_injective L n (by
        rw [map_add, hφ, hφ, hφ, map_add]
        exact map_add g.toLinearMap _ _)
      map_smul' := fun b x => term_injective L n (by
        rw [RingHom.id_apply, map_smul, hφ, hφ, map_smul]
        exact hg b _) }
  refine ⟨{ f := f₀, comm' := fun i j hij => ModuleCat.hom_ext (LinearMap.ext fun x =>
    term_injective L j ?_) }, fun x => ?_⟩
  · have hij' : j + 1 = i := hij
    change term L j (L.d i j (φ i x)) = term L j (φ j (K.d i j x))
    rw [← totalDifferential_term' hij', hφ, hφ, ← totalDifferential_term' hij']
    exact (g.map_d _).symm
  · induction x using total_induction with
    | h₀ => exact (map_zero _).trans (map_zero g.toLinearMap).symm
    | h₂ y z hy hz => exact (map_add _ y z).trans ((congrArg₂ (· + ·) hy hz).trans
        (map_add g.toLinearMap y z).symm)
    | h₁ n y => exact (totalMap_term _ n y).trans (hφ n y)

/-- **The single complexes of `A`-modules form a full subcategory.** -/
theorem ActionTuple.bijective_single_map (K L : ChainComplex (ModuleCat.{u} A) ℤ) :
    Function.Bijective ((ActionTuple.single k A).map : (K ⟶ L) → _) := by
  refine ⟨fun f g h => ?_, fun ⟨⟨φ, α, F⟩, hF⟩ => ?_⟩
  · ext n x
    refine term_injective L n ?_
    rw [← totalMap_term, ← totalMap_term]
    exact congrArg (fun H => (H.1.maps (0 : Fin 1)).toFun fun _ => ⟨n, term K n x, ⟨x, rfl⟩⟩) h
  · obtain rfl : φ = 𝟙 _ := groundAlgebra_hom_ext _ _
    have h₁ : ∀ a : Fin 1, a = 0 := fun a => Subsingleton.elim a 0
    have hcount : ∑ a ∈ fibre α (0 : Fin 1), 1 = 1 := (hF (0 : Fin 1)).1
    have hα₀ : fibre α (0 : Fin 1) = {(0 : Fin 1)} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((Finset.card_eq_sum_ones _).trans hcount)
      exact ha.trans (congrArg _ (h₁ a))
    obtain rfl : α = 𝟙 _ := funext fun a => by
      obtain rfl : a = (0 : Fin 1) := h₁ a
      exact mem_fibre.1 (hα₀ ▸ Finset.mem_singleton_self _)
    obtain ⟨g, hg⟩ := MultilinearMap.exists_hom_eq (F (0 : Fin 1)) hα₀
    let g' : (⨁ n, K.X n) →+ ⨁ n, L.X n := g.toLinearMap.toAddMonoidHom
    have hlin : ∀ (b : A) (x : ⨁ n, K.X n), g' (b • x) = b • g' x := fun b x => by
      induction x using total_induction with
      | h₀ => simp only [smul_zero, map_zero]
      | h₂ y z hy hz => simp only [smul_add, map_add, hy, hz]
      | h₁ n y =>
        let x : ∀ a : Fin 1, (total k K).Homog := fun _ => ⟨n, term K n y, ⟨y, rfl⟩⟩
        exact (hg fun a => ActionEntry.scale b (e := .inr K) (x a)).symm.trans
          (((hF (0 : Fin 1)).2 b x).trans (congrArg (ActionEntry.scalar b (.inr L)) (hg x)))
    obtain ⟨f, hf⟩ := exists_totalMap_eq g hlin
    refine ⟨f, Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun j x => ?_)⟩
    obtain rfl : j = (0 : Fin 1) := h₁ j
    exact (hf _).trans (hg x).symm

end SatakeTheory
