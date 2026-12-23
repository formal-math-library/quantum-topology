import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.IntegralSummands

/-!
# Integral summands and shifts

Let `C` be a triangulated category that is linear over a ring `R`, and `A` a field that is algebraic
over `R`. An object `K` of the idempotent completion of the extension of scalars of `C` to `A` is a
direct summand of an object `L` of `C`. This version bounds the values of functors on `L` by those
on `K` and on the shift of `K` in the direction opposite to that of
`WebsterWilliamson.ScalarExtension.exists_lattice`.

## Main results

* `WebsterWilliamson.ScalarExtension.exists_lattice_shift`
-/

open CategoryTheory Idempotents Limits Pretriangulated

noncomputable section

namespace WebsterWilliamson.ScalarExtension

/-- Let `H u` be families of functors on a triangulated category that the shift permutes. If the
values on an object `K` of the idempotent completion of an extension of scalars are direct summands
of objects with the properties `P u j`, then `K` is a direct summand of an object `L` of the
category whose values are such direct summands. -/
theorem exists_lattice_shift {R A C ι : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [Category* C] [Preadditive C] [Linear R C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear R] [Pretriangulated C] {D : ι → Type*}
    [∀ u, Category* (D u)] [∀ u, Preadditive (D u)] [∀ u, Linear R (D u)]
    [∀ u, HasBinaryBiproducts (D u)] (H : ∀ u, ℤ → C ⥤ D u) [∀ u j, (H u j).Additive]
    [∀ u j, (H u j).Linear R] (i : ∀ u (d j : ℤ), shiftFunctor C d ⋙ H u j ≅ H u (d + j))
    {P : ∀ u, ℤ → ObjectProperty (D u)} (hP : ∀ u j V W, P u j V → P u j W → P u j (V ⊞ W))
    (hP' : ∀ u j V, P u (1 + j) V → P u j V) (K : Karoubi (ScalarExtension R A C))
    (hK : ∀ u j, ∃ V, P u j V ∧
      Nonempty (Retract ((mapKaroubi R A (H u j)).obj K) ((of R A (D u) ⋙ toKaroubi _).obj V))) :
    ∃ L : C, Nonempty (Retract K ((of R A C ⋙ toKaroubi _).obj L)) ∧ ∀ u j, ∃ V, P u j V ∧
      Nonempty (Retract ((of R A (D u) ⋙ toKaroubi _).obj ((H u j).obj L))
        ((of R A (D u) ⋙ toKaroubi _).obj V)) := by
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨Q, N, g, K', u, v, hN, huv, hg, ⟨r⟩, h⟩ := exists_integral_summand K
  obtain ⟨L, a, d, hL⟩ := distinguished_cocone_triangle₁ (N • 𝟙 Q - g)
  let T := of R A C ⋙ toKaroubi _
  let c := algebraMap R A N
  have hT : Triangle.mk (T.map a) (T.map (N • 𝟙 Q - g))
      (T.map d ≫ (T.commShiftIso (1 : ℤ)).hom.app L) ∈ distTriang _ := T.map_distinguished _ hL
  have hγ : T.map (N • 𝟙 Q - g) = c • (𝟙 _ - v ≫ u) := by
    rw [Functor.map_sub, hg, smul_sub]
    exact congrArg (· - _) (Karoubi.hom_ext _ _ ((of_map_smul N (𝟙 Q)).trans
      (congrArg (c • ·) ((of R A C).map_id Q))))
  have hu : u ≫ T.map (N • 𝟙 Q - g) = 0 := by
    rw [hγ, Linear.comp_smul, Preadditive.comp_sub, Category.comp_id, reassoc_of% huv, sub_self,
      smul_zero]
  have hv : T.map (N • 𝟙 Q - g) ≫ v = 0 := by
    rw [hγ, Linear.smul_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc, huv,
      Category.comp_id, sub_self, smul_zero]
  have h₁ : T.map (N • 𝟙 Q - g) ≫ (c⁻¹ • 𝟙 (T.obj Q)) = 𝟙 _ - v ≫ u := by
    rw [hγ, Linear.comp_smul, Category.comp_id, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have h₂ : (c⁻¹ • 𝟙 (T.obj Q)) ≫ T.map (N • 𝟙 Q - g) = 𝟙 _ - v ≫ u := by
    rw [hγ, Linear.smul_comp, Category.id_comp, smul_smul, inv_mul_cancel₀ hN, one_smul]
  obtain ⟨-, ⟨r₂⟩⟩ := nonempty_retract_of_distinguished hT huv hu h₁ h₂
  obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₃ _ hT v hv
  let r₁ : Retract K' (T.obj (L⟦(1 : ℤ)⟧)) :=
    ⟨u ≫ T.map d, (T.commShiftIso (1 : ℤ)).hom.app L ≫ φ, (Category.assoc _ _ _).trans
      ((congrArg (u ≫ ·) ((Category.assoc _ _ _).symm.trans hφ.symm)).trans huv)⟩
  refine ⟨L⟦(1 : ℤ)⟧, ⟨r.trans r₁⟩, fun x j ↦ ?_⟩
  obtain ⟨V, hV, hr⟩ := hK x (1 + j)
  obtain ⟨V', hV', ⟨s⟩⟩ := h (H x (1 + j)) (hP x (1 + j)) V hV hr
  obtain ⟨W, hW, hr⟩ := hK x (-1 + (1 + j))
  obtain ⟨W', hW', ⟨t⟩⟩ := h (H x (-1 + (1 + j))) (hP x (-1 + (1 + j))) W hW hr
  have e := karoubiShiftIso (ofKaroubiIso (R := R) A (H x (1 + j)))
    (ofKaroubiIso (R := R) A (H x (-1 + (1 + j)))) (n := -1)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (i x (-1) (1 + j)) _)
  obtain ⟨r₃⟩ := nonempty_retract_biprod (mapKaroubi R A (H x (1 + j)))
    (of R A (D x) ⋙ toKaroubi _) s ((Retract.ofIso (e.app K')).trans t)
  rw [neg_add_cancel_left] at hW'
  exact ⟨_, hP x j _ _ (hP' x j _ hV') hW', ⟨((Retract.ofIso
    ((of R A (D x) ⋙ toKaroubi _).mapIso ((i x 1 j).app L))).trans (Retract.ofIso
      ((ofKaroubiIso (R := R) A (H x (1 + j))).symm.app L))).trans ((r₂.map _).trans r₃)⟩⟩

end WebsterWilliamson.ScalarExtension
