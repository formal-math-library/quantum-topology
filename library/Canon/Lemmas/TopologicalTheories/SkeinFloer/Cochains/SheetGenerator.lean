/-
The local class of a coordinate in which the function is a sum of squares.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.ConeClassEmpty
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Transition

/-!
# The generator of a sheet and a coordinate

For an open `W` with a square root `r` of `φ` and `y : W → ℂ^m` with `∑ yᵢ² = f` the local cone
has a class in degree `m - 1`: for `m = 0` that of the unit class of `W`, for `m = d + 1` that
of the vanishing class of `y`.  It restricts and pulls back, changes its sign with `r`, follows
the vanishing class under a change of `y`, and generates when `W` is a box for `y`.

## Main results

* `FarTopology.SkeinFloer.sheetGenerator`.
* `FarTopology.SkeinFloer.localConeRes_sheetGenerator`, `map_sheetGenerator`: naturality.
* `FarTopology.SkeinFloer.sheetGenerator_neg`, `sheetGenerator_of_related`: the signs.
* `FarTopology.SkeinFloer.bijective_smul_sheetGenerator`, `isZero_homology_localCone_of_ne`: the
  local homology at a box.
-/

open CategoryTheory Limits Opposite AlgebraicTopology TopologicalSpace CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

variable {k : Type} [Field k] {U : TopCat.{0}} {f φ : U → ℂ}

/-- The homology of a complex in equal degrees. -/
def homologyDegreeCast (K : CochainComplex (ModuleCat.{0} k) ℤ) {a b : ℤ} (h : a = b) :
    ↥(K.homology a) ≃ₗ[k] ↥(K.homology b) :=
  h ▸ LinearEquiv.refl k _

/-- Maps commute with the change of degree. -/
theorem homologyMap_homologyDegreeCast {K L : CochainComplex (ModuleCat.{0} k) ℤ} (g : K ⟶ L)
    {a b : ℤ} (h : a = b) (c : ↥(K.homology a)) :
    HomologicalComplex.homologyMap g b (homologyDegreeCast K h c) =
      homologyDegreeCast L h (HomologicalComplex.homologyMap g a c) := by
  subst h
  rfl

variable (k) in
/-- The unit class of a space. -/
def unitCohomologyClass (S : Type) [TopologicalSpace S] : singularCohomologyB k S k 0 :=
  singularCohomologyB.map k k 0 (ContinuousMap.const S PUnit.unit)
    ((singularCohomologyZeroEquivOfPathConnected k PUnit k).symm 1)

/-- The unit class pulls back to the unit class. -/
theorem map_unitCohomologyClass {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (g : C(S, T)) :
    singularCohomologyB.map k k 0 g (unitCohomologyClass k T) = unitCohomologyClass k S := by
  rw [unitCohomologyClass, singularCohomologyB.map_map]
  rfl

variable {W : Opens U} {m : ℕ} {d : ℕ}

/-- Without coordinates the function vanishes, so it has no logarithm. -/
theorem isEmpty_logLocus_of_coord (y : C(W, Fin 0 → ℂ)) (hy : ∀ u, ∑ i, y u i ^ 2 = f u.1) :
    IsEmpty (logLocus f (W : Set U)) :=
  ⟨fun p => Complex.exp_ne_zero p.1.2 (p.2.2.trans
    ((hy ⟨p.1.1, p.2.1⟩).symm.trans (Fintype.sum_empty _)))⟩

/-- The coordinate as pairs of real vectors. -/
def splitCoordMap (y : C(W, Fin (d + 1) → ℂ)) : C(W, SplitCoord d) :=
  ⟨fun u => splitOfComplex (y u), continuous_splitOfComplex.comp y.continuous⟩

/-- The square of the pair is the function. -/
theorem splitSquare_splitCoordMap (y : C(W, Fin (d + 1) → ℂ))
    (hy : ∀ u, ∑ i, y u i ^ 2 = f u.1) (u : (W : Set U)) :
    splitSquare (splitCoordMap y u) = f u :=
  (splitSquare_splitOfComplex _).trans (hy u)

variable (k) in
/-- The vanishing class of a coordinate. -/
abbrev coordClass (y : C(W, Fin (d + 1) → ℂ)) (hy : ∀ u, ∑ i, y u i ^ 2 = f u.1) :
    singularCohomologyB k (logLocus f (W : Set U)) k d :=
  vanishingClass k (splitCoordMap y) (splitSquare_splitCoordMap y hy)

variable (k) in
/-- `y₂` differs from `y` by the sign `ε`: for no coordinate `ε = 1`, else the vanishing classes
differ by `ε` modulo the classes of a point. -/
def IsCoordSign : ∀ {m : ℕ} (y y₂ : C(W, Fin m → ℂ)), (∀ u, ∑ i, y u i ^ 2 = f u.1) →
    (∀ u, ∑ i, y₂ u i ^ 2 = f u.1) → k → Prop
  | 0, _, _, _, _, ε => ε = 1
  | d + 1, y, y₂, hy, hy₂, ε =>
      coordClass k y₂ hy₂ - ε • coordClass k y hy ∈ pointClasses k (logLocus f (W : Set U)) d

variable (k) in
/-- The open set is a box for `y`: the logarithms are not empty and have only the vanishing class
of `y` beside the classes of a point. -/
def IsCoordBox : ∀ {m : ℕ} (y : C(W, Fin m → ℂ)), (∀ u, ∑ i, y u i ^ 2 = f u.1) → Prop
  | 0, _, _ => True
  | d + 1, y, hy => Nonempty (logLocus f (W : Set U)) ∧ IsReducedGenerator k (coordClass k y hy) ∧
      ∀ n, n ≠ d → pointClasses k (logLocus f (W : Set U)) n = ⊤

variable [T2Space U] (r : C(W, ℂ)) (hr : ∀ u, r u ^ 2 = φ u.1) (h0 : ∀ u, r u ≠ 0)

variable (k f) in
/-- **The class of the local cone given by a root and a coordinate**, in degree `m - 1`. -/
def sheetGenerator : ∀ {m : ℕ} (y : C(W, Fin m → ℂ)), (∀ u, ∑ i, y u i ^ 2 = f u.1) →
    ↥((localCone k f φ W).homology ((m : ℤ) - 1))
  | 0, y, hy => @emptyConeClass k _ U _ f φ W (isEmpty_logLocus_of_coord y hy) r hr h0 0
      (unitCohomologyClass k W)
  | d + 1, y, hy => homologyDegreeCast _ (show (d : ℤ) = ((d + 1 : ℕ) : ℤ) - 1 by simp)
      (coneClass k f r hr h0 d (coordClass k y hy))

/-- The opposite root gives the opposite generator. -/
theorem sheetGenerator_neg (hr' : ∀ u, (-r) u ^ 2 = φ u.1) (h0' : ∀ u, (-r) u ≠ 0)
    (y : C(W, Fin m → ℂ)) (hy : ∀ u, ∑ i, y u i ^ 2 = f u.1) :
    sheetGenerator k f (-r) hr' h0' y hy = -sheetGenerator k f r hr h0 y hy := by
  cases m with
  | zero =>
    have := isEmpty_logLocus_of_coord y hy
    exact emptyConeClass_neg r hr h0 hr' h0' 0 _
  | succ d =>
    simp only [sheetGenerator, coneClass_neg r hr h0 hr' h0', map_neg]

/-- **Changing the coordinate** multiplies the generator by the sign. -/
theorem sheetGenerator_of_related (hW : ∀ n, pointClasses k W n = ⊤) {y y₂ : C(W, Fin m → ℂ)}
    {hy : ∀ u, ∑ i, y u i ^ 2 = f u.1} {hy₂ : ∀ u, ∑ i, y₂ u i ^ 2 = f u.1} {ε : k}
    (h : IsCoordSign k y y₂ hy hy₂ ε) :
    sheetGenerator k f r hr h0 y₂ hy₂ = ε • sheetGenerator k f r hr h0 y hy := by
  cases m with
  | zero =>
    rw [show ε = 1 from h, one_smul]
    rfl
  | succ d =>
    simp only [sheetGenerator]
    rw [← map_smul, ← map_smul]
    refine congrArg _ (sub_eq_zero.1 ?_)
    rw [← map_sub]
    exact (coneClass_eq_zero_iff r hr h0 (hW d) _).2 h

/-- **The generator generates on a box.** -/
theorem bijective_smul_sheetGenerator [Nonempty W] (hW : ∀ n, pointClasses k W n = ⊤)
    {y : C(W, Fin m → ℂ)} {hy : ∀ u, ∑ i, y u i ^ 2 = f u.1} (h : IsCoordBox k y hy) :
    Function.Bijective fun a : k => a • sheetGenerator k f r hr h0 y hy := by
  cases m with
  | zero =>
    have := isEmpty_logLocus_of_coord y hy
    let e : k ≃ₗ[k] ↥((localCone k f φ W).homology ((0 : ℕ) - 1 : ℤ)) :=
      (singularCohomologyZeroEquivOfPathConnected k PUnit k).symm.trans
        ((LinearEquiv.ofBijective (singularCohomologyB.map k k 0
          (ContinuousMap.const W PUnit.unit))
            (bijective_map_const_of_pointClasses_eq_top (hW 0))).trans
          (emptyConeClass k f r hr h0 0))
    have he : (fun a : k => a • sheetGenerator k f r hr h0 y hy) = e := funext fun a => by
      refine Eq.trans ?_ (congrArg e (mul_one a))
      rw [← smul_eq_mul, map_smul]
      rfl
    rw [he]
    exact e.bijective
  | succ d =>
    obtain ⟨hne, hgen, -⟩ := h
    have hb := bijective_smul_coneClass r hr h0 (hW d) (hW (d + 1)) hgen
    simp only [sheetGenerator, ← map_smul (homologyDegreeCast _ _)]
    exact (homologyDegreeCast _ _).bijective.comp hb

include r hr h0 in
/-- **A box has no other classes.** -/
theorem isZero_homology_localCone_of_ne [Nonempty W] (hW : ∀ n, pointClasses k W n = ⊤)
    {y : C(W, Fin m → ℂ)} {hy : ∀ u, ∑ i, y u i ^ 2 = f u.1} (h : IsCoordBox k y hy) {j : ℤ}
    (hj : j ≠ (m : ℤ) - 1) : IsZero ((localCone k f φ W).homology j) := by
  cases m with
  | zero =>
    have := isEmpty_logLocus_of_coord y hy
    have := isIso_coneHomologyConnecting (localComparison k f φ W) j (j + 1) rfl
      (isZero_homology_oddLog r hr h0 _) (isZero_homology_oddLog r hr h0 _)
    refine IsZero.of_iso ?_ (asIso (coneHomologyConnecting (localComparison k f φ W) j (j + 1) rfl))
    rcases lt_or_ge (j + 1) 0 with h1 | h1
    · exact (isSheet_sqrtSection r hr h0).isZero_homology_of_neg
        (isOddPartInclusion_oddInclusion _ _ W) h1
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h1
      rw [hn]
      cases n with
      | zero => exact absurd (by simpa using eq_sub_of_add_eq hn) hj
      | succ l =>
        have := subsingleton_singularCohomology_of_subsingleton k PUnit.{1} k l.succ_ne_zero
        have : Subsingleton (singularCohomologyB k W k (l + 1)) :=
          (bijective_map_const_of_pointClasses_eq_top (hW (l + 1))).2.subsingleton
        have := (sqrtSheet k r hr h0 (l + 1)).symm.toEquiv.subsingleton
        exact ModuleCat.isZero_of_subsingleton _
  | succ d =>
    obtain ⟨hne, -, htop⟩ := h
    rcases lt_or_ge j 0 with h1 | h1
    · exact isZero_homology_localCone_of_lt r hr h0 (hW 0) h1
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      have := subsingleton_homology_localCone r hr h0 (hW n) (hW (n + 1))
        (htop n fun e => hj (by simp [e]))
      exact ModuleCat.isZero_of_subsingleton _

section Natural

variable {U' : TopCat.{0}} [T2Space U'] {f' φ' : U' → ℂ} {W' : Opens U'} (r' : C(W', ℂ))
  (hr' : ∀ u, r' u ^ 2 = φ' u.1) (h0' : ∀ u, r' u ≠ 0)

/-- **Naturality**: maps of odd parts induced by maps of covers over `G` carry the generator to
that of the composed root and coordinate. -/
theorem map_sheetGenerator (G : U' ⟶ U) (hW : Set.MapsTo G W' W) (hf : ∀ u, f' u = f (G u))
    (hφ : ∀ u, φ' u = φ (G u)) (hrr : ∀ u : W', r' u = r ⟨G u.1, hW u.2⟩)
    (a : oddPart (cochainsOver k W) (sqrtCover φ) (sqrtDeck φ) ⟶
      oddPart (cochainsOver k W') (sqrtCover φ') (sqrtDeck φ'))
    (ha : a ≫ oddInclusion k _ _ W' = oddInclusion k _ _ W ≫
      (cochainFunctor k).map (spaceOverMap G hW (sqrtCoverMap G hφ)).op)
    (b : oddPart (cochainsOver k W) (logSqrtCover f φ) (logSqrtDeck f φ) ⟶
      oddPart (cochainsOver k W') (logSqrtCover f' φ') (logSqrtDeck f' φ'))
    (hb : b ≫ oddInclusion k _ _ W' = oddInclusion k _ _ W ≫
      (cochainFunctor k).map (spaceOverMap G hW (logSqrtCoverMap G hf hφ)).op)
    (w : localComparison k f φ W ≫ b = a ≫ localComparison k f' φ' W')
    (y : C(W, Fin m → ℂ)) (hy : ∀ u, ∑ i, y u i ^ 2 = f u.1)
    (y' : C(W', Fin m → ℂ)) (hy' : ∀ u, ∑ i, y' u i ^ 2 = f' u.1)
    (hyy : ∀ u : W', y' u = y ⟨G u.1, hW u.2⟩) :
    HomologicalComplex.homologyMap (mappingCone.map _ _ a b w) ((m : ℤ) - 1)
        (sheetGenerator k f r hr h0 y hy) =
      sheetGenerator k f' r' hr' h0' y' hy' := by
  cases m with
  | zero =>
    have := isEmpty_logLocus_of_coord y hy
    have := isEmpty_logLocus_of_coord y' hy'
    refine map_emptyConeClass r hr h0 r' hr' h0' a b w 0 _ _ ?_
    rw [baseChange_sqrtSheet G hW hφ r hr h0 r' hr' h0' hrr a ha, map_unitCohomologyClass]
  | succ d =>
    simp only [sheetGenerator]
    rw [homologyMap_homologyDegreeCast, baseChange_coneClass r hr h0 G hW hf hφ r' hr' h0' hrr b hb
      (mappingCone.map _ _ a b w) (by simp [mappingCone.map])]
    refine congrArg _ (congrArg _ (map_vanishingClass G.hom hW (fun u _ => hf u) _ _ _ _ ?_))
    intro u
    exact congrArg splitOfComplex (hyy u)

end Natural

/-- **The generator restricts.** -/
theorem localConeRes_sheetGenerator {W' : Opens U} (h : W' ≤ W) (r' : C(W', ℂ))
    (hr' : ∀ u, r' u ^ 2 = φ u.1) (h0' : ∀ u, r' u ≠ 0)
    (hrr : ∀ u : W', r' u = r ⟨u.1, h u.2⟩) (y : C(W, Fin m → ℂ))
    (hy : ∀ u, ∑ i, y u i ^ 2 = f u.1) (y' : C(W', Fin m → ℂ))
    (hy' : ∀ u, ∑ i, y' u i ^ 2 = f u.1) (hyy : ∀ u : W', y' u = y ⟨u.1, h u.2⟩) :
    HomologicalComplex.homologyMap (localConeRes k f φ h) ((m : ℤ) - 1)
        (sheetGenerator k f r hr h0 y hy) =
      sheetGenerator k f r' hr' h0' y' hy' :=
  map_sheetGenerator r hr h0 r' hr' h0' (𝟙 U) h (fun _ => rfl) (fun _ => rfl) hrr _
    (oddPartRes_comp_oddInclusion k _ _ h) _ (oddPartRes_comp_oddInclusion k _ _ h)
    (oddPartNat_oddPartMap (cochainsOverRes k h) (logProjection f φ)
      (logSqrtDeck_comp_logProjection f φ)).symm y hy y' hy' hyy

end FarTopology.SkeinFloer
