/-
The first Stiefel–Whitney class of a plane bundle with a loop that reverses the fibre.
-/
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareBockstein
import Canon.Lemmas.RelativeCohomology.EulerClassModTwo
import Canon.Lemmas.RelativeCohomology.PlaneReflection
import Canon.AlgebraicTopology.StiefelWhitneyClass

/-!
# A loop that reverses the fibre makes `w₁` nonzero

Let a plane bundle have a continuous family of maps `(ℝ², ℝ² ∖ 0) → (E, E₀)` that starts at the
inclusion of a fibre and ends at the same inclusion after a reflection.  If `w₁` were zero, then
`Sq¹ u = 0` for the fundamental class `u`, so `u` would be the reduction of a class modulo 4.  The
restriction of that class to the fibre would be equal to its opposite, so twice a class, and its
reduction would vanish; but `u` vanishes on no fibre.

* `AlgebraicTopology.exists_lift_of_steenrodSq_one_eq_zero`: a class with `Sq¹ = 0` is the
  reduction of a class modulo 4.
* `Bundle.IsStiefelWhitneyClass.ne_zero_of_reversingLoop`: the statement on `w₁`.
-/

universe u

namespace AlgebraicTopology

/-- A class modulo 2 that `Sq¹`, the Bockstein homomorphism, sends to zero is the reduction of a
class modulo 4. -/
theorem exists_lift_of_steenrodSq_one_eq_zero {X : Type u} [TopologicalSpace X] {S : Set X}
    {n : ℕ} {c : relativeCohomology (ZMod 2) X (ZMod 2) S n} (hc : steenrodSq 1 S rfl c = 0) :
    ∃ a : relativeCocycles (ZMod 4) X (ZMod 4) S n,
      ∃ h : (fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a.1 τ)) ∈
        relativeCocycles (ZMod 2) X (ZMod 2) S n, c = Submodule.Quotient.mk ⟨_, h⟩ := by
  obtain ⟨a, ha, y, h, rfl, hy⟩ := exists_steenrodSq_one_eq S n c
  rw [hy, relativeCohomology.mk_eq_zero_iff] at hc
  obtain ⟨η, hη, hηy⟩ := mem_relativeCoboundaries_succ_iff.1 hc
  let two : ZMod 2 →+ ZMod 4 :=
    { toFun := fun t => 2 * (t.cast : ZMod 4)
      map_zero' := by decide
      map_add' := by decide }
  have hred : ∀ τ, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ - two (η τ)) =
      ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ) := fun τ => by
    rw [map_sub, sub_eq_self]
    exact (by decide : ∀ t : ZMod 2, ((2 * (t.cast : ZMod 4) : ZMod 4).cast : ZMod 2) = 0) (η τ)
  have ha' : (fun τ => a τ - two (η τ)) ∈ relativeCocycles (ZMod 4) X (ZMod 4) S n := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun τ hτ => ?_, ?_⟩
    · rw [mem_relativeCochains_iff_forall.1 ha τ hτ, mem_relativeCochains_iff_forall.1 hη τ hτ,
        map_zero, sub_zero]
    · funext σ
      have h2 := singularCoboundary_map_apply (R := ZMod 2) (R' := ZMod 4) two n η σ
      rw [hηy] at h2
      change singularCoboundary (ZMod 4) X (ZMod 4) n (a - fun τ => two (η τ)) σ = 0
      rw [map_sub, Pi.sub_apply, h, h2]
      exact sub_self _
  refine ⟨⟨_, ha'⟩, ?_, ?_⟩
  · simp only [hred]
    exact castHom_comp_mem_relativeCocycles ha h
  · exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun τ => (hred τ).symm))

end AlgebraicTopology

namespace Bundle

open AlgebraicTopology AlgebraicTopology.relativeCohomology

/-- **A loop that reverses the fibre.**  If a plane bundle has a continuous family `G t` of maps
`(ℝ², ℝ² ∖ 0) → (E, E₀)` with `G 0` the inclusion of a fibre, by a linear isomorphism, and
`G 1 = G 0 ∘ r` for the reflection `r (x, y) = (x, -y)`, then its class `w₁` is not zero. -/
theorem IsStiefelWhitneyClass.ne_zero_of_reversingLoop {B : Type} [TopologicalSpace B] {F : Type}
    {E : B → Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {x : singularCohomologyB (ZMod 2) B (ZMod 2) 1}
    (G : C(unitInterval × (ℝ × ℝ), TotalSpace F E))
    (hG : ∀ t v, v ≠ 0 → G (t, v) ∈ deletedSpace F E)
    (h1 : ∀ v, G (1, v) = G (0, planeReflection v)) (b : B) (L : (ℝ × ℝ) ≃L[ℝ] E b)
    (h0 : ∀ v, G (0, v) = fiberInclusion F E b (L v))
    (h : IsStiefelWhitneyClass 2 F E 1 x) : x ≠ 0 := by
  intro hx
  obtain ⟨u, y, hu, -, hy, -, hyx⟩ := h
  rw [hx, ← map_zero (forget (ZMod 2) B (ZMod 2) ∅ 1)] at hyx
  rw [forget_injective_of_eq_empty (ZMod 2) (ZMod 2) rfl 1 hyx, map_zero] at hy
  obtain ⟨a, ha, rfl⟩ := exists_lift_of_steenrodSq_one_eq_zero hy.symm
  set j : C(ℝ × ℝ, TotalSpace F E) :=
    (fiberInclusion F E b).comp ⟨L, L.continuous⟩ with hjdef
  have hj : Set.MapsTo j ({0}ᶜ : Set (ℝ × ℝ)) (deletedSpace F E) :=
    (mapsTo_fiberInclusion F E b).comp L.mapsTo_compl_zero
  have hjr : Set.MapsTo (j.comp planeReflection) ({0}ᶜ : Set (ℝ × ℝ)) (deletedSpace F E) :=
    hj.comp mapsTo_planeReflection
  -- the restriction of the class modulo 4 to the fibre is invariant under the reflection
  have hr : map (ZMod 4) (ZMod 4) 2 planeReflection mapsTo_planeReflection
      (map (ZMod 4) (ZMod 4) 2 j hj (Submodule.Quotient.mk a)) =
        map (ZMod 4) (ZMod 4) 2 j hj (Submodule.Quotient.mk a) := by
    rw [map_map (ZMod 4) (ZMod 4) 2 j planeReflection hj mapsTo_planeReflection _ hjr,
      map_eq_of_homotopy (ZMod 4) (ZMod 4) 2 hj hjr G h0
        (fun v => (h1 v).trans (h0 _)) hG]
  -- hence it is twice a class
  obtain ⟨e, he⟩ := exists_linearEquiv_planeReflection (ZMod 4)
  have h2 := he (map (ZMod 4) (ZMod 4) 2 j hj (Submodule.Quotient.mk a))
  rw [hr] at h2
  obtain ⟨s, hs⟩ := (by decide : ∀ t : ZMod 4, t = -t → ∃ s, t = s + s) _ h2
  obtain ⟨b', hb'⟩ := Submodule.Quotient.mk_surjective _ (e.symm s)
  have h3 : map (ZMod 4) (ZMod 4) 2 j hj (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (b' + b') := by
    rw [Submodule.Quotient.mk_add, hb', ← map_add, ← hs, e.symm_apply_apply]
  rw [map_mk, mk_eq_mk_iff, mem_relativeCoboundaries_succ_iff] at h3
  obtain ⟨ζ, hζ, hζa⟩ := h3
  -- so the restriction of its reduction vanishes
  have h4 : map (ZMod 2) (ZMod 2) 2 j hj (Submodule.Quotient.mk
      ⟨fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a.1 τ), ha⟩) = 0 := by
    rw [map_mk, mk_eq_zero_iff, mem_relativeCoboundaries_succ_iff]
    refine ⟨fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (ζ τ),
      mem_relativeCochains_iff_forall.2 fun τ hτ => by
        rw [mem_relativeCochains_iff_forall.1 hζ τ hτ, map_zero], funext fun σ => ?_⟩
    rw [singularCoboundary_map_apply (R := ZMod 4), hζa]
    change ZMod.castHom _ (ZMod 2)
        (singularCochainMap (ZMod 4) (ZMod 4) 2 j a.1 σ - (b'.1 σ + b'.1 σ)) =
      singularCochainMap (ZMod 2) (ZMod 2) 2 j
        (fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a.1 τ)) σ
    rw [map_sub, map_add, CharTwo.add_self_eq_zero, sub_zero, singularCochainMap_apply,
      singularCochainMap_apply]
  refine hu b ?_
  have hL : Set.MapsTo (j.comp ⟨L.symm, L.symm.continuous⟩) ({0}ᶜ : Set (E b))
      (deletedSpace F E) := hj.comp L.symm.mapsTo_compl_zero
  have h5 := congrArg (map (ZMod 2) (ZMod 2) 2 (⟨L.symm, L.symm.continuous⟩ : C(E b, ℝ × ℝ))
    L.symm.mapsTo_compl_zero) h4
  rw [map_zero, map_map (ZMod 2) (ZMod 2) 2 j _ hj _ _ hL] at h5
  refine Eq.trans ?_ h5
  have hf : j.comp (⟨L.symm, L.symm.continuous⟩ : C(E b, ℝ × ℝ)) = fiberInclusion F E b :=
    ContinuousMap.ext fun v => congrArg (fiberInclusion F E b) (L.apply_symm_apply v)
  have key : ∀ (f g : C(E b, TotalSpace F E)) (_ : f = g)
      (hf : Set.MapsTo f ({0}ᶜ : Set (E b)) (deletedSpace F E))
      (hg : Set.MapsTo g ({0}ᶜ : Set (E b)) (deletedSpace F E)) c,
      map (ZMod 2) (ZMod 2) 2 f hf c = map (ZMod 2) (ZMod 2) 2 g hg c := by
    rintro f g rfl hf hg c
    rfl
  exact key _ _ hf.symm _ hL _

end Bundle
