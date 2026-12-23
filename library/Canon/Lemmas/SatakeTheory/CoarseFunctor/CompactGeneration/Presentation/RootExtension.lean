import Canon.Lemmas.ClassicalLanglands.Picard.Infinitesimal.Reduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootLift

/-!
# Square roots extend over thickenings

An invertible module is the reduction of one over a thickening of square zero, and a pairing that
gives a square root of a line extends, too.

* `SatakeTheory.CoarseFunctor.Presentation.exists_root_of_thickening`
-/

noncomputable section

universe u

open DerivedGeometry LanglandsStatement LanglandsSpectral TensorProduct

namespace SatakeTheory.CoarseFunctor.Presentation

/-- A submodule of an invertible module that maps onto the reduction along a thickening of square
zero is everything. -/
theorem eq_top_of_forall_exists {R S M N : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module.Invertible R M]
    [Module.Invertible S N] {f : M →+ N} (hf : ∀ r x, f (r • x) = σ r • f x)
    (hspan : Submodule.span S (Set.range f) = ⊤) (hz : ∀ x y, σ x = 0 → σ y = 0 → x * y = 0)
    {U : Submodule R M} (hU : ∀ x, ∃ y ∈ U, f y = f x) : U = ⊤ := by
  obtain ⟨n, e, ψ, h⟩ := exists_invertible_coordinates (R := R) (M := M)
  choose y hy hye using fun i ↦ hU (e i)
  have h1 : σ (∑ i, ψ i (y i) - 1) = 0 := by
    rw [← h, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨Ψ, hΨ⟩ := exists_dual_extension f hf hspan (ψ i)
    rw [map_sub, ← hΨ, ← hΨ, hye, sub_self]
  refine Submodule.eq_top_iff'.2 fun z ↦ ?_
  have h2 : (2 - ∑ i, ψ i (y i)) * ∑ i, ψ i (y i) = 1 := by linear_combination -(hz _ _ h1 h1)
  rw [← one_smul R z, ← h2, mul_smul, Finset.sum_smul]
  refine U.smul_mem _ (U.sum_mem fun i _ ↦ ?_)
  rw [Module.Invertible.apply_smul_eq_swap]
  exact U.smul_mem _ (hy i)

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Square roots extend over thickenings** of square zero. -/
theorem exists_root_of_thickening (P : SquareRootPoint L) {t : X.obj} (p : t ⟶ P.point)
    (hs : Function.Surjective (X.p.map p).hom)
    (hz : ∀ x y, (X.p.map p).hom x = 0 → (X.p.map p).hom y = 0 → x * y = 0) :
    ∃ (N : ModuleCat.{u} (X.p.obj t)) (hN : Module.Invertible (X.p.obj t) N)
      (sq : N →ₗ[X.p.obj t] N →ₗ[X.p.obj t] L.module t)
      (hs : Function.Surjective (TensorProduct.lift sq)),
      ∃ q : (⟨t, N, hN, sq, hs⟩ : SquareRootPoint L) ⟶ P, q.point = p := by
  let φ := (X.p.map p).hom.toRingHom
  obtain ⟨N, _, _, hN, q, hq⟩ := ClassicalLanglands.Picard.exists_isReduction (φ := φ) hs
    (fun x hx ↦ mem_nilradical.2 ⟨2, (pow_two x).trans (hz _ _ hx hx)⟩) P.root
  let _ : Module (X.p.obj t) (L.module P.point) := Module.compHom _ φ
  let Lp : L.module t →ₗ[X.p.obj t] L.module P.point :=
    { toFun := L.map p, map_add' := (L.map p).map_add, map_smul' := L.map_smul p }
  let B : N ⊗[X.p.obj t] N →ₗ[X.p.obj t] L.module P.point :=
    TensorProduct.lift (LinearMap.mk₂ _ (fun x y ↦ P.square (q x) (q y)) (by simp)
      (fun r x y ↦ by rw [q.map_smulₛₗ, LinearMap.map_smul₂]; rfl) (by simp)
      fun r x y ↦ by rw [q.map_smulₛₗ, map_smul]; rfl)
  obtain ⟨β, hβ⟩ := Module.projective_lifting_property Lp B
    (surjective_of_span_range hs (L.map_smul p) (L.span_range_map p))
  have hLβ (x y) : L.map p (β (x ⊗ₜ y)) = P.square (q x) (q y) := LinearMap.congr_fun hβ (x ⊗ₜ y)
  have hlift : TensorProduct.lift (TensorProduct.curry β) = β :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hβ' : Function.Surjective (TensorProduct.lift (TensorProduct.curry β)) := by
    refine LinearMap.range_eq_top.1 (eq_top_of_forall_exists (L.map_smul p) (L.span_range_map p) hz
      fun x ↦ ?_)
    obtain ⟨τ, hτ⟩ := P.square_surjective (L.map p x)
    rw [← hτ, hlift]
    clear hτ
    induction τ using TensorProduct.induction_on with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | tmul a b =>
      obtain ⟨a, rfl⟩ := hq.surjective a
      obtain ⟨b, rfl⟩ := hq.surjective b
      exact ⟨β (a ⊗ₜ b), ⟨_, rfl⟩, hLβ a b⟩
    | add a b ha hb =>
      obtain ⟨a', ha, ha'⟩ := ha
      obtain ⟨b', hb, hb'⟩ := hb
      exact ⟨a' + b', Submodule.add_mem _ ha hb, by rw [map_add, map_add, ha', hb']⟩
  obtain ⟨m, hm, -⟩ := exists_squareRootPoint_hom
    (P := ⟨t, ModuleCat.of _ N, hN, TensorProduct.curry β, hβ'⟩) (Q := P) p q.toAddMonoidHom
    q.map_smulₛₗ hLβ
  exact ⟨_, hN, _, hβ', m, hm⟩

end SatakeTheory.CoarseFunctor.Presentation

end
