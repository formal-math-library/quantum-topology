import Canon.Lemmas.MainEquivalence.ConstantRank.ClosedPoints
import Canon.Lemmas.MainEquivalence.Slice.HomologicalFunctors

/-!
# Summands of localisations

Let a commutative ring act on a triangulated category. A map between homological functors is
bijective at a closed point as soon as it is invertible at a cone of a scalar that vanishes there.
This passes from the cone of an endomorphism to the summands of the localisation at the scalar on
which the endomorphism is zero.

## Main results

* `SatakeTheory.MainEquivalence.isBijectiveAt_of_retract`
-/

universe w

open CategoryTheory Limits Pretriangulated ZeroObject

namespace SatakeTheory.MainEquivalence

variable {R C : Type*} [CommRing R] [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Torsion

variable (H : C ⥤ ModuleCat.{w} R) (t : R)

/-- The objects on whose shifts a functor has values where every element is killed by a power of a
scalar. -/
def powerTorsion : ObjectProperty C := fun X => ∀ (i : ℤ) (x : H.obj (X⟦i⟧)), ∃ n : ℕ, t ^ n • x = 0

instance isStableUnderRetracts_powerTorsion : (powerTorsion H t).IsStableUnderRetracts where
  of_retract r h i x := by
    obtain ⟨n, hn⟩ := h i (H.map (r.i⟦i⟧' ) x)
    refine ⟨n, ?_⟩
    have h1 : H.map (r.r⟦i⟧' ) (H.map (r.i⟦i⟧' ) x) = x :=
      congr($(((r.map (shiftFunctor C i)).map H).retract) x)
    rw [← h1, ← map_smul, hn, map_zero]

variable [H.IsHomological]

omit t in
/-- Exactness of a homological functor on the shifts of a triangle. -/
theorem exists_map_shift_eq {T : Triangle C} (hT : T ∈ distTriang C) (i : ℤ)
    (y : H.obj (T.obj₂⟦i⟧)) (hy : H.map (T.mor₂⟦i⟧' ) y = 0) : ∃ x, H.map (T.mor₁⟦i⟧' ) x = y := by
  let _ := Functor.ShiftSequence.tautological H ℤ
  exact (ShortComplex.moduleCat_exact_iff _).1 (H.homologySequence_exact₂ T hT i) y hy

/-- They form a triangulated subcategory. -/
instance isTriangulated_powerTorsion : (powerTorsion H t).IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun i x => ⟨0,
        have := ModuleCat.isZero_iff_subsingleton.1
          (H.map_isZero ((shiftFunctor C i).map_isZero (isZero_zero C)))
        Subsingleton.elim _ _⟩⟩
      isStableUnderShiftBy := fun m =>
        { le_shift := fun X h i x => by
            let e := (H.mapIso ((shiftFunctorAdd C m i).app X)).toLinearEquiv
            obtain ⟨n, hn⟩ := h (m + i) (e.symm x)
            exact ⟨n, e.symm.injective (by rw [map_smul, hn, map_zero])⟩ }
      ext₂' := fun T hT h₁ h₃ => ObjectProperty.le_isoClosure _ _ fun i x => by
        obtain ⟨n, hn⟩ := h₃ i (H.map (T.mor₂⟦i⟧' ) x)
        obtain ⟨y, hy⟩ := exists_map_shift_eq H hT i (t ^ n • x) ((map_smul _ _ _).trans hn)
        obtain ⟨n', hn'⟩ := h₁ i y
        exact ⟨n' + n, by rw [pow_add, mul_smul, ← hy, ← map_smul, hn', map_zero]⟩ }

variable {H t}

/-- Values at the second object of a triangle are values at the first one up to powers of a scalar,
if those at the third are killed by such powers. -/
theorem exists_map_eq_pow_smul {T : Triangle C} (hT : T ∈ distTriang C)
    (h : powerTorsion H t T.obj₃) (i : ℤ) (y : H.obj (T.obj₂⟦i⟧)) :
    ∃ (n : ℕ) (x : H.obj (T.obj₁⟦i⟧)), H.map (T.mor₁⟦i⟧' ) x = t ^ n • y := by
  obtain ⟨n, hn⟩ := h i (H.map (T.mor₂⟦i⟧' ) y)
  exact ⟨n, exists_map_shift_eq H hT i (t ^ n • y) ((map_smul _ _ _).trans hn)⟩

/-- Values at the first object of a triangle that vanish at the second one are killed by a power of
a scalar, if those at the third are. -/
theorem exists_pow_smul_eq_zero_of_map_eq_zero {T : Triangle C} (hT : T ∈ distTriang C)
    (h : powerTorsion H t T.obj₃) (i : ℤ) (x : H.obj (T.obj₁⟦i⟧)) (hx : H.map (T.mor₁⟦i⟧' ) x = 0) :
    ∃ n : ℕ, t ^ n • x = 0 := by
  let _ := Functor.ShiftSequence.tautological H ℤ
  obtain ⟨z, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (H.homologySequence_exact₁ T hT (i - 1) i (by omega)) x hx
  obtain ⟨n, hn⟩ := h (i - 1) z
  exact ⟨n, (map_smul _ _ _).symm.trans ((congrArg _ hn).trans (map_zero _))⟩

end Torsion

section Retract

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

variable {G F : C ⥤ ModuleCat.{w} R} {u : G ⟶ F} {m : Ideal R} {X Y : C}

theorem IsInjectiveAt.of_retract (r : Retract X Y) (h : IsInjectiveAt u m Y) :
    IsInjectiveAt u m X := fun x hx => by
  obtain ⟨s, hs, h₀⟩ := h (G.map r.i x) (by rw [NatTrans.naturality_apply, hx, map_zero])
  refine ⟨s, hs, ?_⟩
  have h1 : G.map r.r (G.map r.i x) = x := congr($((r.map G).retract) x)
  rw [← h1, ← map_smul, h₀, map_zero]

theorem IsSurjectiveAt.of_retract (r : Retract X Y) (h : IsSurjectiveAt u m Y) :
    IsSurjectiveAt u m X := fun y => by
  obtain ⟨s, hs, x, hx⟩ := h (F.map r.i y)
  have h1 : F.map r.r (F.map r.i y) = y := congr($((r.map F).retract) y)
  exact ⟨s, hs, G.map r.r x, by rw [NatTrans.naturality_apply, hx, map_smul, h1]⟩

end Retract

variable [Linear R C] [∀ n : ℤ, (shiftFunctor C n).Linear R] {t : R}

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- A scalar that is invertible on an object is so on the values at its shifts. -/
theorem bijective_pow_smul (H : C ⥤ ModuleCat.{w} R) [H.Additive] [H.Linear R] {N : C}
    (ht : IsIso (t • 𝟙 N)) (i : ℤ) (n : ℕ) :
    Function.Bijective fun x : H.obj (N⟦i⟧) => t ^ n • x := by
  have h1 : H.map ((t • 𝟙 N)⟦i⟧' ) = t • 𝟙 _ := by simp
  have h2 : Function.Bijective fun x : H.obj (N⟦i⟧) => t • x := by
    have := (ConcreteCategory.isIso_iff_bijective (H.map ((t • 𝟙 N)⟦i⟧' ))).1 inferInstance
    rwa [h1] at this
  rw [← smul_iterate]
  exact h2.iterate n

variable {G F : C ⥤ ModuleCat.{w} R} [G.IsHomological] [F.IsHomological] [G.Linear R] [F.Linear R]
  {u : G ⟶ F} {m : Ideal R}

/-- **Localisation**: bijectivity at a closed point passes along maps that are isomorphisms up to
powers of a scalar which is invertible on the target. -/
theorem isBijectiveAt_of_powerTorsion {T : Triangle C} (hT : T ∈ distTriang C)
    (hG : powerTorsion G t T.obj₃) (hF : powerTorsion F t T.obj₃) (ht : IsIso (t • 𝟙 T.obj₂))
    {i : ℤ} (h : IsInjectiveAt u m (T.obj₁⟦i⟧) ∧ IsSurjectiveAt u m (T.obj₁⟦i⟧)) :
    IsInjectiveAt u m (T.obj₂⟦i⟧) ∧ IsSurjectiveAt u m (T.obj₂⟦i⟧) := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨n, x', hx'⟩ := exists_map_eq_pow_smul hT hG i x
    obtain ⟨n', hn'⟩ := exists_pow_smul_eq_zero_of_map_eq_zero hT hF i (u.app _ x') (by
      rw [← NatTrans.naturality_apply, hx', map_smul, hx, smul_zero])
    obtain ⟨s, hs, h₀⟩ := h.1 (t ^ n' • x') (by rw [map_smul, hn'])
    refine ⟨s, hs, (bijective_pow_smul G ht i (n' + n)).1 ?_⟩
    have h1 := congrArg (G.map (T.mor₁⟦i⟧' )) h₀
    rw [map_smul, map_smul, hx', map_zero, smul_smul (t ^ n'), ← pow_add, smul_comm] at h1
    exact h1.trans (smul_zero _).symm
  · obtain ⟨n, y', hy'⟩ := exists_map_eq_pow_smul hT hF i y
    obtain ⟨s, hs, x', hx'⟩ := h.2 y'
    obtain ⟨x, hx⟩ := (bijective_pow_smul G ht i n).2 (G.map (T.mor₁⟦i⟧' ) x')
    refine ⟨s, hs, x, (bijective_pow_smul F ht i n).1 ?_⟩
    refine (map_smul (u.app _).hom _ x).symm.trans ((congrArg (u.app _) hx).trans ?_)
    rw [NatTrans.naturality_apply, hx', map_smul, hy', smul_comm]

/-- **Summands of localisations.** Let `φ` be an endomorphism of `E` whose cone `N` has finite
values, and `t` a scalar that vanishes at a closed point, such that `u` is invertible at the cone of
`t` on `E`. Then `u` is bijective at this point on the summands of the localisation of `E` at `t` on
which `φ` is zero. -/
theorem isBijectiveAt_of_retract [IsNoetherianRing R] [IsTriangulated C] (hm : m.IsMaximal)
    (ht : t ∈ m) {E N M E' L P : C} {φ : E ⟶ E} {q : E ⟶ N} {d : N ⟶ E⟦(1 : ℤ)⟧}
    (hN : Triangle.mk φ q d ∈ distTriang C) {p : E ⟶ M} {p' : M ⟶ E⟦(1 : ℤ)⟧}
    (hM : Triangle.mk (t • 𝟙 E) p p' ∈ distTriang C) (hu : ∀ i : ℤ, IsIso (u.app (M⟦i⟧)))
    (hG : ∀ i : ℤ, Module.Finite R (G.obj (N⟦i⟧)))
    (hF : ∀ i : ℤ, Module.Finite R (F.obj (N⟦i⟧)))
    {l : E ⟶ E'} {l' : E' ⟶ L} {l'' : L ⟶ E⟦(1 : ℤ)⟧} (hL : Triangle.mk l l' l'' ∈ distTriang C)
    (hLG : ∀ (i : ℤ) (x : G.obj (L⟦i⟧)), ∃ n : ℕ, t ^ n • x = 0)
    (hLF : ∀ (i : ℤ) (x : F.obj (L⟦i⟧)), ∃ n : ℕ, t ^ n • x = 0) (ht' : IsIso (t • 𝟙 E'))
    {φ' : E' ⟶ E'} (hφ : φ ≫ l = l ≫ φ') {s : P ⟶ E'} {r : E' ⟶ P} (hr : s ≫ r = 𝟙 P)
    (hs : s ≫ φ' = 0) (i : ℤ) : IsInjectiveAt u m (P⟦i⟧) ∧ IsSurjectiveAt u m (P⟦i⟧) := by
  obtain ⟨N₁, n, n', hN₁⟩ := distinguished_cocone_triangle (t • 𝟙 N)
  have h1 := isIso_app_of_triangle u t hN hM hM hN₁ hu hu
  have h2 : (1 : R) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have h3 (j : ℤ) : IsInjectiveAt u m (N₁⟦j⟧) ∧ IsSurjectiveAt u m (N₁⟦j⟧) := by
    have h4 := (ConcreteCategory.isIso_iff_bijective _).1 (h1 j)
    refine ⟨fun x hx => ⟨1, h2, ?_⟩, fun y => ?_⟩
    · rw [one_smul]
      exact h4.1 (hx.trans (map_zero _).symm)
    · obtain ⟨x, hx⟩ := h4.2 y
      exact ⟨1, h2, x, hx.trans (one_smul R y).symm⟩
  have h5 := isBijectiveAt_of_cone (φ := u) hm ht hN₁ hG hF h3
  obtain ⟨N', q', d', hN'⟩ := distinguished_cocone_triangle φ'
  let ψ := completeDistinguishedTriangleMorphism _ _ hN hN' l l hφ
  obtain ⟨K, k, k', hK⟩ := distinguished_cocone_triangle ψ.hom₃
  have h6 (H : C ⥤ ModuleCat.{w} R) [H.IsHomological] (hH : powerTorsion H t L) :
      powerTorsion H t K := by
    let Q := powerTorsion H t
    have h7 : IsIso (Q.trW.Q.map l) :=
      Localization.inverts Q.trW.Q Q.trW _ (ObjectProperty.trW.mk Q hL hH)
    exact Q.prop_obj₃_of_isIso_map hK (isIso₃_of_isIso₁₂ (Q.trW.Q.mapTriangle.map ψ)
      (Q.trW.Q.map_distinguished _ hN) (Q.trW.Q.map_distinguished _ hN') h7 h7)
  have h7 : IsIso (t • 𝟙 N') := isIso₃_of_isIso₁₂ (smulTriangle t _) hN' hN' ht' ht'
  have h8 := isBijectiveAt_of_powerTorsion hK (h6 G hLG) (h6 F hLF) h7 (h5 (i - 1))
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hN' (s⟦(1 : ℤ)⟧' )
    ((Functor.map_comp _ _ _).symm.trans ((congrArg _ hs).trans (Functor.map_zero _ _ _)))
  let ρ : Retract (P⟦(1 : ℤ)⟧) N' :=
    { i := g
      r := d' ≫ r⟦(1 : ℤ)⟧'
      retract := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg.symm).trans
        ((Functor.map_comp _ _ _).symm.trans
          ((congrArg _ hr).trans (CategoryTheory.Functor.map_id _ _)))) }
  let e := (shiftFunctorAdd' C 1 (i - 1) i (by omega)).app P
  exact ⟨(h8.1.of_retract (ρ.map (shiftFunctor C (i - 1)))).of_iso e.symm,
    (h8.2.of_retract (ρ.map (shiftFunctor C (i - 1)))).of_iso e.symm⟩

end SatakeTheory.MainEquivalence
