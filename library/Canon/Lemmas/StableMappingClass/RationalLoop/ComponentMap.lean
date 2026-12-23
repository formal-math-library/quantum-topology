import Canon.Lemmas.StableMappingClass.RationalLoop.CocycleEval
import Canon.Lemmas.StableMappingClass.RationalLoop.StrictUnit

/-!
# The map to a model of a degree with a non-zero sphere

If a sphere of degree `2m + 2` of a monoid with small spheres is non-zero in rational homology,
a functional that sees it, precomposed with the linear part of the identity, is additive. Its
cocycle is a map to the model which detects and realises the spheres of that degree.

## Main results

* `StableMappingClass.RationalLoop.exists_componentMap`: the map.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {X : SSet.{0}}

/-- The simplex of a based simplex is the unit on the boundary. -/
theorem boundary_ι_comp_based (A : HMonoid X) {n : ℕ} {s : X _⦋n + 1⦌} (hs : IsBased A.one s) :
    (∂Δ[n + 1]).ι ≫ SSet.yonedaEquiv.symm s = A.unit _ := by
  refine SSet.boundary.hom_ext fun i => SSet.yonedaEquiv.injective ?_
  rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hs i]
  rfl

/-- Constant cochains of positive even degree are coboundaries. -/
theorem coboundary_const (a : ℚ) (m : ℕ) :
    SSet.coboundary (fun _ : X _⦋2 * m + 1⦌ => a) = (fun _ : X _⦋2 * m + 2⦌ => a) ∧
      SSet.coboundary (fun _ : X _⦋2 * m + 2⦌ => a) = 0 := by
  have h : ∀ k : ℕ, ∑ j : Fin k, (-1 : ℤ) ^ (j : ℕ) = if Even k then 0 else 1 := fun k => by
    simp [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℤ) ^ j), neg_one_geom_sum]
  constructor <;>
  · funext x
    show ∑ j : Fin _, (-1 : ℤ) ^ (j : ℕ) • a = _
    rw [← Finset.sum_smul, h]
    simp [parity_simps]

/-- A functional on the classes of a degree has a cocycle vanishing at the base. -/
theorem exists_normalised_cocycle (e : X _⦋0⦌) (m : ℕ)
    (lam : homol (freeS.obj X) (2 * m + 2) →ₗ[ℚ] ℚ) :
    ∃ c : X _⦋2 * m + 2⦌ → ℚ, SSet.coboundary c = 0 ∧ c (basePoint e (2 * m + 2)) = 0 ∧
      ∀ z : cycles (freeS.obj X) (2 * m + 1), cochainEval c z.1 = lam (classOf _ _ z) := by
  obtain ⟨c, hc, hev⟩ := exists_cochainEval_eq (n := 2 * m + 1) lam
  let a := c (basePoint e (2 * m + 2))
  refine ⟨c - fun _ => a, ?_, sub_self a, fun z => ?_⟩
  · refine (map_sub (SSet.coboundaryHom (A := ℚ) _ _) _ _).trans ?_
    rw [SSet.coboundaryHom_apply, SSet.coboundaryHom_apply, hc, (coboundary_const a m).2, sub_zero]
  · have e₁ : cochainEval (c - fun _ => a) = cochainEval c - cochainEval fun _ => a :=
      cochainEval_ext fun x => by
        rw [LinearMap.sub_apply, cochainEval_simplexElt, cochainEval_simplexElt,
          cochainEval_simplexElt]
        rfl
    rw [e₁, LinearMap.sub_apply, hev, ← (coboundary_const a m).1, cochainEval_coboundary,
      show boundaryMap (freeS.obj X) (2 * m + 1) z.1 = 0 from z.2, map_zero, sub_zero]

/-- The map to the model of a cocycle of the composite of a functional with the linear part of the
identity is additive. -/
theorem homotopic_modelMap_mul {A : HMonoid X} (hA : HasSmallSpheres A)
    {m : ℕ} (l : homol (freeS.obj X) (2 * m + 2) →ₗ[ℚ] ℚ)
    {c : X _⦋2 * m + 2⦌ → ℚ} (hc : SSet.coboundary c = 0)
    (hev : ∀ z : cycles (freeS.obj X) (2 * m + 1),
      cochainEval c z.1 = l (A.linearPart (𝟙 X) (2 * m + 2) (classOf _ _ z))) :
    Homotopic (A.mul ≫ modelMap c hc)
      (fst X X ≫ modelMap c hc + snd X X ≫ modelMap c hc) := by
  let lam := l ∘ₗ A.linearPart (𝟙 X) (2 * m + 2)
  obtain ⟨a, ha⟩ := exists_coboundary_eq (X := X ⊗ X) (n := 2 * m + 1)
    (SSet.pullCochain A.mul c - (SSet.pullCochain (fst X X) c + SSet.pullCochain (snd X X) c))
    fun z => by
      have hpull : ∀ f : X ⊗ X ⟶ X,
          cochainEval (SSet.pullCochain f c) z.1 = lam (mapH f _ (classOf _ _ z)) := fun f => by
        rw [cochainEval_pullCochain, mapH, homolMap_classOf]
        exact hev (cyclesMap (freeS.map f) _ z)
      have e : cochainEval (SSet.pullCochain A.mul c -
          (SSet.pullCochain (fst X X) c + SSet.pullCochain (snd X X) c)) =
        cochainEval (SSet.pullCochain A.mul c) - (cochainEval (SSet.pullCochain (fst X X) c) +
          cochainEval (SSet.pullCochain (snd X X) c)) := cochainEval_ext fun x => by
        simp only [LinearMap.sub_apply, LinearMap.add_apply, cochainEval_simplexElt]
        rfl
      rw [e, LinearMap.sub_apply, LinearMap.add_apply, hpull, hpull, hpull, sub_eq_zero]
      have hmul : A.mul = A.prod (fst X X) (snd X X) := by
        rw [HMonoid.prod, lift_fst_snd, Category.id_comp]
      show l (A.linearPart (𝟙 X) _ (mapH A.mul _ _)) =
        l (A.linearPart (𝟙 X) _ (mapH (fst X X) _ _)) +
          l (A.linearPart (𝟙 X) _ (mapH (snd X X) _ _))
      rw [← map_add, ← LinearMap.comp_apply (A.linearPart (𝟙 X) _), ← A.linearPart_comp,
        ← LinearMap.comp_apply (A.linearPart (𝟙 X) _), ← A.linearPart_comp,
        ← LinearMap.comp_apply (A.linearPart (𝟙 X) _), ← A.linearPart_comp, Category.comp_id,
        Category.comp_id, Category.comp_id, ← LinearMap.add_apply,
        ← A.linearPart_prod hA.isConnected, ← hmul]
  refine (homotopic_of_coboundary a ?_).symm
  rw [modelCochain_add, modelCochain_comp, modelCochain_comp, modelCochain_comp,
    modelCochain_modelMap, ha, add_sub_cancel]

/-- The map to the model detects the spheres of its degree. -/
theorem mapH_eq_zero_of_modelMap_extends {A : HMonoid X} (hA : HasSmallSpheres A) {m : ℕ} {s : X _⦋2 * m + 2⦌} (hs : IsBased A.one s)
    (hne : sphereClass A.one s hs ≠ 0) {lam : homol (freeS.obj X) (2 * m + 2) →ₗ[ℚ] ℚ}
    (hlam : lam (sphereClass A.one s hs) = 1) {c : X _⦋2 * m + 2⦌ → ℚ} (hc : SSet.coboundary c = 0)
    (hev : ∀ z : cycles (freeS.obj X) (2 * m + 1), cochainEval c z.1 = lam (classOf _ _ z))
    {b : (∂Δ[2 * m + 3] : SSet.{0}) ⟶ X}
    {c₁ : Δ[2 * m + 3] ⟶ underlying (cocycleMod (2 * m + 2))}
    (hc₁ : (∂Δ[2 * m + 3]).ι ≫ c₁ = b ≫ modelMap c hc) : mapH b (2 * m + 2) = 0 := by
  obtain ⟨u, hu⟩ := hA.even m
  have hline : ∀ x, ∃ q : ℚ, mapH b (2 * m + 2) x = q • sphereClass A.one s hs := fun x => by
    obtain ⟨w, hw⟩ := exists_mapH_faceSphere_eq hs
    obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1 (hu (faceSphere A.one s hs) w)
    rw [hw] at hp
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (hu b x)
    have hp0 : p ≠ 0 := fun h => hne (by rw [← hp, h, zero_smul])
    exact ⟨q / p, by rw [← hp, smul_smul, div_mul_cancel₀ q hp0, hq]⟩
  refine LinearMap.ext fun x => ?_
  obtain ⟨q, hq⟩ := hline x
  obtain ⟨z, rfl⟩ := classOf_surjective (n := 2 * m + 1) x
  have hθ : SSet.pullCochain b c = SSet.coboundary (SSet.pullCochain (∂Δ[2 * m + 3]).ι
      fun y => modelCochain c₁ (coneSimplex y)) := by
    rw [SSet.coboundary_pullCochain, coboundary_cone _ (coboundary_modelCochain c₁),
      ← modelCochain_comp, hc₁, modelCochain_comp, modelCochain_modelMap]
  have hz : lam (mapH b (2 * m + 2) (classOf _ _ z)) = 0 := by
    rw [mapH, homolMap_classOf, ← hev]
    show cochainEval c (((freeS.map b).app _).hom z.1) = 0
    rw [← cochainEval_pullCochain, hθ, cochainEval_coboundary,
      show boundaryMap _ (2 * m + 1) z.1 = 0 from z.2, map_zero]
  rw [hq, map_smul, hlam, smul_eq_mul, mul_one] at hz
  rw [LinearMap.zero_apply, hq, hz, zero_smul]

/-- The integral multiples of a sphere class are sphere classes. -/
theorem exists_sphereClass_eq_intCast_smul [SSet.KanComplex X] (A : HMonoid X)
    (h1 : A.mul.app (op ⦋0⦌) (A.one, A.one) = A.one) {m : ℕ} {s : X _⦋2 * m + 2⦌}
    (hs : IsBased A.one s) (i : ℤ) :
    ∃ (t : X _⦋2 * m + 2⦌) (ht : IsBased A.one t),
      sphereClass A.one t ht = (i : ℚ) • sphereClass A.one s hs := by
  obtain ⟨ht, ht'⟩ := A.exists_sphereClass_power h1 hs i.natAbs
  rcases Int.natAbs_eq i with hi | hi
  · exact ⟨_, ht, ht'.trans (by conv_rhs => rw [hi, Int.cast_natCast])⟩
  · obtain ⟨y, hy, hy'⟩ := exists_sphereClass_neg ht
    exact ⟨y, hy, hy'.trans (by
      conv_rhs => rw [hi, Int.cast_neg, Int.cast_natCast, neg_smul, ← ht'])⟩

/-- A degree with a non-zero sphere has an additive map to its model which detects the spheres of
that degree and realises every value. -/
theorem exists_componentMap [SSet.KanComplex X] {A : HMonoid X} (hA : HasSmallSpheres A)
    (h1 : A.mul.app (op ⦋0⦌) (A.one, A.one) = A.one) {m : ℕ} {s : X _⦋2 * m + 2⦌}
    (hs : IsBased A.one s) (hne : sphereClass A.one s hs ≠ 0) :
    ∃ φ : X ⟶ underlying (cocycleMod (2 * m + 2)),
      Homotopic (A.mul ≫ φ) (fst X X ≫ φ + snd X X ≫ φ) ∧ φ.app (op ⦋0⦌) A.one = 0 ∧
      (∀ b : (∂Δ[2 * m + 3] : SSet.{0}) ⟶ X, (∃ c, (∂Δ[2 * m + 3]).ι ≫ c = b ≫ φ) →
        mapH b (2 * m + 2) = 0) ∧
      ∀ r : ℚ, ∃ k > 0, ∀ j : ℕ, ∃ e : Δ[2 * m + 2] ⟶ X, (∂Δ[2 * m + 2]).ι ≫ e = A.unit _ ∧
        modelCochain (e ≫ φ) (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = ((j * k : ℕ) : ℚ) * r := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend
    (LinearEquiv.toSpanNonzeroSingleton ℚ _ (sphereClass A.one s hs) hne).symm.toLinearMap
  have hls : l (sphereClass A.one s hs) = 1 := by
    have := LinearMap.congr_fun hl ⟨_, Submodule.mem_span_singleton_self (sphereClass A.one s hs)⟩
    refine this.trans ?_
    exact (LinearEquiv.symm_apply_eq _).2
      (LinearEquiv.toSpanNonzeroSingleton_one ℚ _ _ hne).symm
  let lam := l ∘ₗ A.linearPart (𝟙 X) (2 * m + 2)
  have hlam : lam (sphereClass A.one s hs) = 1 :=
    (congrArg l (A.linearPart_sphereClass h1 hs)).trans hls
  obtain ⟨c, hc, hc0, hev⟩ := exists_normalised_cocycle A.one m lam
  have hval : ∀ (t : X _⦋2 * m + 2⦌) (ht : IsBased A.one t),
      c t = lam (sphereClass A.one t ht) := fun t ht => by
    refine Eq.trans ?_ (hev (sphereCycle A.one t ht))
    show c t = cochainEval c (simplexElt t - simplexElt _)
    rw [map_sub, cochainEval_simplexElt, cochainEval_simplexElt, hc0, sub_zero]
  refine ⟨modelMap c hc, ?_, ?_, fun b hb => ?_, fun r => ?_⟩
  · exact homotopic_modelMap_mul hA l hc hev
  · have h0 : A.unit (Δ[0] : SSet.{0}) ≫ modelMap c hc = 0 := modelCochain_injective (by
      rw [modelCochain_comp, modelCochain_modelMap, modelCochain_zero]
      exact funext fun _ => hc0)
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv h0)
    rw [SSet.yonedaEquiv_comp]
    exact congrArg _ (basePoint_zero A.one).symm
  · obtain ⟨c₁, hc₁⟩ := hb
    exact mapH_eq_zero_of_modelMap_extends hA hs hne hlam hc hev hc₁
  · refine ⟨r.den, r.den_pos, fun j => ?_⟩
    obtain ⟨t, ht, ht'⟩ := exists_sphereClass_eq_intCast_smul A h1 hs (j * r.num)
    refine ⟨SSet.yonedaEquiv.symm t, boundary_ι_comp_based A ht, ?_⟩
    rw [modelCochain_comp, modelCochain_modelMap]
    refine (congrArg c (show (SSet.yonedaEquiv.symm t).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = t by
        rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]; exact Functor.map_id_apply X _ t)).trans ?_
    rw [hval t ht, ht', map_smul, hlam, smul_eq_mul, mul_one, Int.cast_mul, Int.cast_natCast,
      Nat.cast_mul, mul_assoc, mul_comm (r.den : ℚ), Rat.mul_den_eq_num]

end StableMappingClass.RationalLoop
