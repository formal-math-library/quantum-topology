import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.FactorizationSums
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.StateChain

/-!
# Morphisms of the complexes of marked tangle diagrams as linear maps

A linear map of the chains that is a map of complexes of factorizations up to homotopy, of parity
`p` and quantum degree `q`, is a morphism of `C(D)` into the shift `⟨p⟩{-q}` of `C(D')` in the
homotopy category; every morphism comes from one, and exactly the null-homotopic maps give zero.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- The differential of a shift is that of the factorization up to the sign of the parity. -/
lemma shift_differential_eq_zsmul (M : MatrixFactorization n w) (p : ZMod 2) (q : ℤ) :
    (M.shift p q).differential = (-1 : ℤ) ^ p.val • M.differential := by
  rw [shift_differential]
  obtain rfl | rfl : p = 0 ∨ p = 1 := by revert p; decide
  · rw [if_pos rfl, ZMod.val_zero, pow_zero, one_zsmul]
  · rw [if_neg one_ne_zero, show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_zsmul]

/-- Two maps are equal up to homotopy if and only if their difference is null-homotopic. -/
lemma quotient_map_eq_iff {M N : MatrixFactorization n w} (f g : M ⟶ N) :
    (CategoryTheory.Quotient.functor (homotopic n w)).map f =
      (CategoryTheory.Quotient.functor (homotopic n w)).map g ↔ IsNullHomotopic (f - g) :=
  CategoryTheory.Quotient.functor_map_eq_iff _ f g

end MatrixFactorization

/-- The square of the sign of a parity is one. -/
lemma neg_one_pow_val_mul_self {R : Type*} [CommRing R] (p : ZMod 2) :
    (-1 : R) ^ p.val * (-1) ^ p.val = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

namespace Marking

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {μ : Marking D} {μ' : Marking D'} {n : ℕ}
  {ε : Fin b → Bool} (hε : D.isInward = ε) (hε' : D'.isInward = ε)
  [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] {p : ZMod 2} {q : ℤ}

variable (n μ' p q) in
/-- The shift of a term of `C(D')` into which maps of parity `p` and degree `q` go. -/
abbrev shiftedTerm (i : ℤ) : MatrixFactorization n (boundaryPotential n ε) :=
  (μ'.chains n hε' i).shift p (-q)

variable (n μ' p q) in
/-- The shift of `C(D')` into which maps of parity `p` and degree `q` go. -/
abbrev shiftedComplex : CochainComplex (HMF n (boundaryPotential n ε)) ℤ :=
  ((MatrixFactorization.shiftFunctor n (boundaryPotential n ε) p (-q)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (μ'.cubeComplex n hε')

omit [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] in
lemma isHomogeneousMap_into_shift {i i' : ℤ}
    {f : (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ] (μ'.chains n hε' i').Carrier}
    {k : ℤ} {a : ZMod 2} :
    IsHomogeneousMap (M := (μ.chains n hε i).toGradedFreeModule)
        (N := (shiftedTerm μ' n hε' p q i').toGradedFreeModule) f (k - q) (a + p) ↔
      IsHomogeneousMap (M := (μ.chains n hε i).toGradedFreeModule)
        (N := (μ'.chains n hε' i').toGradedFreeModule) f k a := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun m =>
    imp_congr Iff.rfl (and_congr ?_ ?_)
  · show (μ'.chains n hε' i').parity y + p = _ + (a + p) ↔ _
    rw [← add_assoc, add_left_inj]
  · show 2 * (m.degree : ℤ) + ((μ'.chains n hε' i').degree y + -q) = _ + (k - q) ↔ _
    omega

lemma differential_comp_levelComponent
    {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    {s : ℤ} (hg : μ'.stateTotal n ∘ₗ g = s • g ∘ₗ μ.stateTotal n) (i i' : ℤ) :
    (μ'.chains n hε' i').differential ∘ₗ μ.levelComponent μ' n hε hε' g i i' =
      s • μ.levelComponent μ' n hε hε' g i i' ∘ₗ (μ.chains n hε i).differential := by
  refine LinearMap.ext fun v => ?_
  show (μ'.chains n hε' i').differential (μ'.takeLevel n hε' i' (g (μ.putLevel n hε i v))) =
    s • μ'.takeLevel n hε' i' (g (μ.putLevel n hε i ((μ.chains n hε i).differential v)))
  rw [← μ'.takeLevel_stateTotal, μ.putLevel_differential, ← map_zsmul]
  exact congrArg _ (LinearMap.congr_fun hg _)

/-- A component of a map that commutes with the factorizations, as a map of factorizations. -/
def componentHom {k : ℤ} {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMap μ' n p k q g)
    (hd : μ'.stateTotal n ∘ₗ g = (-1 : ℤ) ^ p.val • g ∘ₗ μ.stateTotal n)
    (i i' : ℤ) (hi : i + k = i') : μ.chains n hε i ⟶ shiftedTerm μ' n hε' p q i' :=
  ⟨μ.levelComponent μ' n hε hε' g i i', by
    have h := (isHomogeneousMap_into_shift hε hε' (q := q) (p := p)).2
      (hg.isHomogeneousMap_levelComponent μ μ' n hε hε' i i' hi)
    rwa [sub_self, show p + p = 0 from CharTwo.add_self_eq_zero p] at h, by
    refine LinearMap.ext fun v => ?_
    show (shiftedTerm μ' n hε' p q i').differential (μ.levelComponent μ' n hε hε' g i i' v) = _
    rw [MatrixFactorization.shift_differential_eq_zsmul]
    show (-1 : ℤ) ^ p.val • ((μ'.chains n hε' i').differential
      ∘ₗ μ.levelComponent μ' n hε hε' g i i') v = _
    rw [differential_comp_levelComponent hε hε' hd, LinearMap.smul_apply, smul_smul,
      neg_one_pow_val_mul_self, one_smul]
    rfl⟩

/-- A homotopy of factorizations between the terms, from one between the chains. -/
lemma isNullHomotopic_of_stateMap {k : ℤ}
    {K : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hK : μ.IsStateMap μ' n (p + 1) k (q - (n + 1)) K) {i i' : ℤ} (hi : i + k = i')
    (f : μ.chains n hε i ⟶ shiftedTerm μ' n hε' p q i')
    (hf : f.1 = μ.levelComponent μ' n hε hε'
      (μ'.stateTotal n ∘ₗ K + (-1 : ℤ) ^ p.val • K ∘ₗ μ.stateTotal n) i i') :
    MatrixFactorization.IsNullHomotopic f := by
  refine ⟨(-1 : ℤ) ^ p.val • μ.levelComponent μ' n hε hε' K i i', ?_, ?_⟩
  · have h := (isHomogeneousMap_into_shift hε hε' (q := q) (p := p)).2
      (hK.isHomogeneousMap_levelComponent μ μ' n hε hε' i i' hi)
    rw [show q - ((n : ℤ) + 1) - q = -((n : ℤ) + 1) by ring,
      show p + 1 + p = 1 by rw [add_comm p, add_assoc, CharTwo.add_self_eq_zero, add_zero]] at h
    rcases neg_one_pow_eq_or ℤ p.val with hs | hs <;> rw [hs]
    · rw [one_smul]
      exact h
    · rw [neg_one_smul]
      exact h.neg
  · refine hf.trans (LinearMap.ext fun v => ?_)
    rw [MatrixFactorization.shift_differential_eq_zsmul]
    show μ'.takeLevel n hε' i' (μ'.stateTotal n (K (μ.putLevel n hε i v)) +
        (-1 : ℤ) ^ p.val • K (μ.stateTotal n (μ.putLevel n hε i v))) =
      (-1 : ℤ) ^ p.val • (μ'.chains n hε' i').differential ((-1 : ℤ) ^ p.val •
          μ'.takeLevel n hε' i' (K (μ.putLevel n hε i v))) +
        (-1 : ℤ) ^ p.val •
          μ'.takeLevel n hε' i' (K (μ.putLevel n hε i ((μ.chains n hε i).differential v)))
    rw [map_zsmul, smul_smul, neg_one_pow_val_mul_self, one_smul, map_add, map_zsmul,
      μ'.takeLevel_stateTotal, μ.putLevel_differential]

omit [IsEmpty μ'.MarklessCircle] in
/-- The differential of the shifted complex is that of the cube. -/
lemma shiftedComplex_d (i : ℤ) :
    ((shiftedComplex μ' n hε' p q).d i (i + 1)).hom =
      (CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n ε))).map
        (⟨μ'.cubeMap n hε' i,
          MatrixFactorization.isHomogeneousMap_shift (μ'.cubeDifferential n hε' i).2.1 p (-q),
          MatrixFactorization.shift_comp (μ'.cubeDifferential n hε' i).2.2 p (-q)⟩ :
          shiftedTerm μ' n hε' p q i ⟶ shiftedTerm μ' n hε' p q (i + 1)) := by
  show ((MatrixFactorization.shiftFunctor n _ p (-q)).map
      ((μ'.cubeComplex n hε').d i (i + 1))).hom =
    _
  simp only [cubeComplex, CochainComplex.of_d]
  rfl

omit [IsEmpty μ.MarklessCircle] in
lemma cubeComplex_d (i : ℤ) :
    ((μ.cubeComplex n hε).d i (i + 1)).hom =
      (CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n ε))).map
        (μ.cubeDifferential n hε i) := by
  simp only [cubeComplex, CochainComplex.of_d]
  rfl

/-- The shifted cube differential after a component is a component of the product. -/
lemma cubeMap_comp_levelComponent
    (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) (i i' : ℤ) :
    μ'.cubeMap n hε' i' ∘ₗ μ.levelComponent μ' n hε hε' g i i' =
      μ.levelComponent μ' n hε hε' (μ'.stateEdgeSum n ∘ₗ g) i (i' + 1) :=
  LinearMap.ext fun _ => (μ'.takeLevel_stateEdge n hε' i' _).symm

omit [IsEmpty μ'.MarklessCircle] in
lemma levelComponent_comp_cubeMap {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (i i' : ℤ) :
    μ.levelComponent μ' n hε hε' g (i + 1) i' ∘ₗ μ.cubeMap n hε i =
      μ.levelComponent μ' n hε hε' (g ∘ₗ μ.stateEdgeSum n) i i' := by
  refine LinearMap.ext fun v => ?_
  show μ'.takeLevel n hε' i' (g (μ.putLevel n hε (i + 1) (μ.cubeMap n hε i v))) = _
  rw [μ.putLevel_cubeMap]
  rfl

omit [IsEmpty μ'.MarklessCircle] in
lemma levelComponent_sub (g g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain)
    (i i' : ℤ) :
    μ.levelComponent μ' n hε hε' (g - g') i i' =
      μ.levelComponent μ' n hε hε' g i i' - μ.levelComponent μ' n hε hε' g' i i' :=
  LinearMap.ext fun _ => map_sub (μ'.takeLevel n hε' i') _ _

omit [IsEmpty μ'.MarklessCircle] in
lemma levelComponent_add (g g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain)
    (i i' : ℤ) :
    μ.levelComponent μ' n hε hε' (g + g') i i' =
      μ.levelComponent μ' n hε hε' g i i' + μ.levelComponent μ' n hε hε' g' i i' :=
  LinearMap.ext fun _ => map_add (μ'.takeLevel n hε' i') _ _

/-- A map of complexes up to homotopy as a map of the complexes over `hmf`. -/
def stateComplexHom {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) :
    μ.cubeComplex n hε ⟶ shiftedComplex μ' n hε' p q where
  f i := ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map
    (componentHom hε hε' hg.1 hg.2.1 i i (add_zero i)))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    obtain ⟨K, hK, heq⟩ := hg.2.2
    set g₀ := componentHom hε hε' hg.1 hg.2.1 i i (add_zero i) with hg₀
    set g₁ := componentHom hε hε' hg.1 hg.2.1 (i + 1) (i + 1) (add_zero (i + 1)) with hg₁
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      shiftedComplex_d, cubeComplex_d]
    refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
      (Eq.trans ((quotient_map_eq_iff _ _).2 ?_) ((CategoryTheory.Quotient.functor _).map_comp _ _))
    refine isNullHomotopic_of_stateMap hε hε' hK rfl _ ?_
    rw [← heq, levelComponent_sub, ← cubeMap_comp_levelComponent hε hε' g i i,
      ← levelComponent_comp_cubeMap hε hε']
    rfl

/-- The morphism in the homotopy category of a map of complexes up to homotopy. -/
def stateHom {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) :
    μ.tangleComplex n hε ⟶
      ((MatrixFactorization.shiftFunctor n (boundaryPotential n ε) p (-q)).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj (μ'.tangleComplex n hε') :=
  (HomotopyCategory.quotient _ _).map (stateComplexHom hε hε' hg)

/-! ### Sums and multiples -/

omit [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] in
lemma IsStateMap.add {k : ℤ} {g g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMap μ' n p k q g) (hg' : μ.IsStateMap μ' n p k q g') :
    μ.IsStateMap μ' n p k q (g + g') := fun p₀ i j v hv s S a e h => by
  by_cases h₁ : ((g v s S).coeff a).coeff e = 0
  · refine hg' p₀ i j v hv s S a e fun h₂ => h ?_
    rw [LinearMap.add_apply, Pi.add_apply, Pi.add_apply, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, h₁, h₂, add_zero]
  · exact hg p₀ i j v hv s S a e h₁

omit [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] in
lemma IsStateMap.smul {k : ℤ} {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMap μ' n p k q g) (r : ℚ) : μ.IsStateMap μ' n p k q (r • g) :=
  fun p₀ i j v hv s S a e h => hg p₀ i j v hv s S a e fun h₀ => h (by
    rw [LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_smul, h₀, smul_zero])

omit [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] in
lemma IsStateMorphism.add {g g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) (hg' : μ.IsStateMorphism μ' n p q g') :
    μ.IsStateMorphism μ' n p q (g + g') := by
  obtain ⟨h₁, h₂, K, hK, he⟩ := hg
  obtain ⟨h₁', h₂', K', hK', he'⟩ := hg'
  refine ⟨h₁.add h₁', ?_, K + K', hK.add hK', ?_⟩
  · rw [LinearMap.comp_add, LinearMap.add_comp, h₂, h₂', smul_add]
  · rw [LinearMap.comp_add, LinearMap.add_comp,
      show ∀ x y z t : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain,
        x + y - (z + t) = x - z + (y - t) from fun _ _ _ _ => by abel, he, he', LinearMap.comp_add,
      LinearMap.add_comp, smul_add]
    abel

omit [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] in
lemma IsStateMorphism.smul {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) (r : ℚ) : μ.IsStateMorphism μ' n p q (r • g) := by
  obtain ⟨h₁, h₂, K, hK, he⟩ := hg
  refine ⟨h₁.smul r, ?_, r • K, hK.smul r, ?_⟩
  · rw [LinearMap.comp_smul, LinearMap.smul_comp, h₂, smul_comm]
  · refine Eq.trans ?_ ((congrArg (r • ·) he).trans ?_)
    · rw [LinearMap.comp_smul, LinearMap.smul_comp]
      exact (smul_sub r (μ'.stateEdgeSum n ∘ₗ g) (g ∘ₗ μ.stateEdgeSum n)).symm
    · rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_comm ((-1 : ℤ) ^ p.val) r]
      exact smul_add r (μ'.stateTotal n ∘ₗ K) ((-1 : ℤ) ^ p.val • K ∘ₗ μ.stateTotal n)

lemma stateHom_congr {g g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) (hg' : μ.IsStateMorphism μ' n p q g') (h : g = g') :
    stateHom hε hε' hg = stateHom hε hε' hg' := by
  subst h
  rfl

lemma stateHom_add {g g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) (hg' : μ.IsStateMorphism μ' n p q g') :
    stateHom hε hε' (hg.add hg') = stateHom hε hε' hg + stateHom hε hε' hg' := by
  refine Eq.trans (congrArg (HomotopyCategory.quotient _ _).map ?_)
    ((HomotopyCategory.quotient _ _).map_add (f := stateComplexHom hε hε' hg)
      (g := stateComplexHom hε hε' hg'))
  refine HomologicalComplex.Hom.ext (funext fun i => ObjectProperty.hom_ext _ ?_)
  show (CategoryTheory.Quotient.functor _).map _ =
    (CategoryTheory.Quotient.functor _).map _ + (CategoryTheory.Quotient.functor _).map _
  refine Eq.trans (congrArg _ (MatrixFactorization.hom_ext ?_))
    ((CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n ε))).map_add)
  exact levelComponent_add hε hε' g g' i i

/-! ### Null-homotopic maps -/

omit [IsEmpty μ'.MarklessCircle] in
lemma levelComponent_zsmul (s : ℤ) (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain)
    (i i' : ℤ) :
    μ.levelComponent μ' n hε hε' (s • g) i i' = s • μ.levelComponent μ' n hε hε' g i i' :=
  LinearMap.ext fun _ => map_zsmul (μ'.takeLevel n hε' i') _ _

/-- A null-homotopic map gives the zero morphism. -/
lemma stateHom_eq_zero {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) (h : μ.IsStateNull μ' n p q g) :
    stateHom hε hε' hg = 0 := by
  obtain ⟨h, K, hh, hd, hK, heq⟩ := h
  refine (HomotopyCategory.quotient_map_eq_zero_iff (stateComplexHom hε hε' hg)).2 ⟨({
    hom := fun i j => if hij : i + -1 = j then
      ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map
        (componentHom hε hε' hh hd i j hij)) else 0
    zero := fun i j hij => dif_neg fun e => hij (show j + 1 = i by omega)
    comm := fun i => ?_ } : Homotopy (stateComplexHom hε hε' hg) (0 : μ.cubeComplex n hε ⟶
      shiftedComplex μ' n hε' p q))⟩
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (i + 1) (i + 1 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    dif_pos (show i + 1 + 1 + -1 = i + 1 by ring), dif_pos (show i + 1 + -1 = i by ring)]
  apply ObjectProperty.hom_ext
  rw [HomologicalComplex.zero_f, add_zero]
  show _ = ((μ.cubeComplex n hε).d (i + 1) (i + 1 + 1)).hom ≫ _
    + _ ≫ ((shiftedComplex μ' n hε' p q).d i (i + 1)).hom
  rw [shiftedComplex_d, cubeComplex_d]
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    ((CategoryTheory.Quotient.functor _).map_comp (μ.cubeDifferential n hε (i + 1)) _)
    ((CategoryTheory.Quotient.functor _).map_comp _ _))
  refine Eq.trans ?_ ((CategoryTheory.Quotient.functor _).map_add)
  refine (quotient_map_eq_iff _ _).2 (isNullHomotopic_of_stateMap hε hε' hK (add_zero _) _ ?_)
  show μ.levelComponent μ' n hε hε' g (i + 1) (i + 1) -
      (μ.levelComponent μ' n hε hε' h (i + 1 + 1) (i + 1) ∘ₗ μ.cubeMap n hε (i + 1) +
        μ'.cubeMap n hε' i ∘ₗ μ.levelComponent μ' n hε hε' h (i + 1) i) = _
  rw [cubeMap_comp_levelComponent hε hε', levelComponent_comp_cubeMap hε hε', ← levelComponent_add,
    ← levelComponent_sub, heq]
  refine congrArg (fun u => μ.levelComponent μ' n hε hε' u (i + 1) (i + 1)) ?_
  abel

/-- A family of maps of the terms with prescribed shift, as a map of the chains. -/
lemma exists_stateMap {k l : ℤ} {a : ZMod 2}
    (G : ∀ i i', (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ] (μ'.chains n hε' i').Carrier)
    (hG : ∀ i i', i + k = i' → IsHomogeneousMap (M := (μ.chains n hε i).toGradedFreeModule)
      (N := (shiftedTerm μ' n hε' p q i').toGradedFreeModule) (G i i') (l - q) (a + p)) :
    ∃ g, μ.IsStateMap μ' n a k l g ∧
      ∀ i i', i + k = i' → μ.levelComponent μ' n hε hε' g i i' = G i i' := by
  refine ⟨μ.assemble μ' n hε hε' k fun i => G i (i + k), ?_, fun i i' hi => ?_⟩
  · exact μ.isStateMap_assemble μ' n hε hε' _ fun i =>
      (isHomogeneousMap_into_shift hε hε' (q := q) (p := p)).1 (hG i (i + k) rfl)
  · subst hi
    exact μ.levelComponent_assemble μ' n hε hε' k _ i

/-- Maps of the chains of one homological degree with the same components are equal. -/
lemma eq_of_levelComponent {k : ℤ} {a : ZMod 2} {l : ℤ}
    {g g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (h : ∀ i, μ.levelComponent μ' n hε hε' g i (i + k) = μ.levelComponent μ' n hε hε' g' i (i + k))
    (hg : μ.IsStateMap μ' n a k l g) (hg' : μ.IsStateMap μ' n a k l g') : g = g' := by
  rw [← hg.assemble_levelComponent μ μ' n hε hε', ← hg'.assemble_levelComponent μ μ' n hε hε']
  exact congrArg _ (funext h)

omit [IsEmpty μ'.MarklessCircle] in
/-- A homogeneous chain lives in one homological degree. -/
lemma IsStateHomogeneous.putLevel_takeLevel {v : μ.StateChain} {p₀ : ZMod 2} {i j : ℤ}
    (hv : μ.IsStateHomogeneous n v p₀ i j) :
    μ.putLevel n hε i (μ.takeLevel n hε i v) = v :=
  Marking.putLevel_takeLevel μ n hε fun s hs => funext fun S =>
    MvPolynomial.ext _ _ fun a => MvPolynomial.ext _ _ fun e => by
      by_contra h
      exact hs (hv s S a e (by simpa using h)).2.1

omit [IsEmpty μ'.MarklessCircle] in
/-- The differential of the factorizations keeps homological degrees. -/
lemma isStateMap_stateTotal : μ.IsStateMap μ n 1 0 (n + 1) (μ.stateTotal n) := by
  intro p₀ i j v hv
  have hε : D.isInward = D.isInward := rfl
  rw [← IsStateHomogeneous.putLevel_takeLevel hε hv, ← μ.putLevel_differential n hε i, add_zero]
  exact μ.isStateHomogeneous_putLevel n hε
    ((μ.chains n hε i).differential_isHomogeneous.isHomogeneousVector_apply
      (μ.isHomogeneousVector_takeLevel n hε hv))

omit [IsEmpty μ'.MarklessCircle] in
/-- The edges of the cube raise the homological degree by one. -/
lemma isStateMap_stateEdge : μ.IsStateMap μ n 0 1 0 (μ.stateEdgeSum n) := by
  intro p₀ i j v hv
  have hε : D.isInward = D.isInward := rfl
  rw [← IsStateHomogeneous.putLevel_takeLevel hε hv, ← μ.putLevel_cubeMap n hε i, add_zero,
    add_zero]
  have h := (μ.cubeDifferential n hε i).2.1.isHomogeneousVector_apply
    (μ.isHomogeneousVector_takeLevel n hε hv)
  rw [add_zero, add_zero] at h
  exact μ.isStateHomogeneous_putLevel n hε h

/-! ### Maps from morphisms -/

omit [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] in
lemma IsStateMap.zsmul {k : ℤ} {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMap μ' n p k q g) (s : ℤ) : μ.IsStateMap μ' n p k q (s • g) := by
  rw [← Int.cast_smul_eq_zsmul ℚ]
  exact hg.smul _

omit [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] in
lemma IsStateMap.sub {k : ℤ} {g g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMap μ' n p k q g) (hg' : μ.IsStateMap μ' n p k q g') :
    μ.IsStateMap μ' n p k q (g - g') := by
  have h : g - g' = g + (-1 : ℤ) • g' := by rw [neg_one_zsmul]; exact sub_eq_add_neg g g'
  rw [h]
  exact hg.add (hg'.zsmul _)

omit [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle] in
lemma IsStateMap.comp {D'' : VirtualTangleDiagram b} {μ'' : Marking D''} {p' p'' : ZMod 2}
    {k k' k'' q' q'' : ℤ} {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    {g' : μ'.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ''.StateChain}
    (hg' : μ'.IsStateMap μ'' n p' k' q' g') (hg : μ.IsStateMap μ' n p k q g)
    (hp : p + p' = p'') (hk : k + k' = k'') (hq : q + q' = q'') :
    μ.IsStateMap μ'' n p'' k'' q'' (g' ∘ₗ g) := fun p₀ i j v hv => by
  subst hp hk hq
  rw [← add_assoc, ← add_assoc, ← add_assoc]
  exact hg' _ _ _ _ (hg _ _ _ _ hv)

lemma levelComponent_stateTotal_comp
    (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) (i i' : ℤ) :
    μ.levelComponent μ' n hε hε' (μ'.stateTotal n ∘ₗ g) i i' =
      (μ'.chains n hε' i').differential ∘ₗ μ.levelComponent μ' n hε hε' g i i' :=
  LinearMap.ext fun _ => μ'.takeLevel_stateTotal n hε' i' _

omit [IsEmpty μ'.MarklessCircle] in
lemma levelComponent_comp_stateTotal
    (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) (i i' : ℤ) :
    μ.levelComponent μ' n hε hε' (g ∘ₗ μ.stateTotal n) i i' =
      μ.levelComponent μ' n hε hε' g i i' ∘ₗ (μ.chains n hε i).differential :=
  LinearMap.ext fun v => by
    show μ'.takeLevel n hε' i' (g (μ.stateTotal n (μ.putLevel n hε i v))) = _
    rw [← μ.putLevel_differential]
    rfl

/-- Maps of factorizations of all terms come from one map of the chains. -/
lemma exists_stateMap_of_hom (k : ℤ) (f : ∀ i i', μ.chains n hε i ⟶ shiftedTerm μ' n hε' p q i') :
    ∃ g, μ.IsStateMap μ' n p k q g ∧
      μ'.stateTotal n ∘ₗ g = (-1 : ℤ) ^ p.val • g ∘ₗ μ.stateTotal n ∧
      ∀ i i', i + k = i' → μ.levelComponent μ' n hε hε' g i i' = (f i i').1 := by
  obtain ⟨g, hg, he⟩ := exists_stateMap hε hε' (p := p) (q := q) (k := k) (l := q) (a := p)
    (fun i i' => (f i i').1) fun i i' _ => by
      have h := (f i i').2.1
      rwa [sub_self, CharTwo.add_self_eq_zero]
  refine ⟨g, hg, eq_of_levelComponent hε hε' (fun i => ?_)
    ((isStateMap_stateTotal (μ := μ') (n := n)).comp hg rfl (add_zero k) rfl)
    ((hg.comp (isStateMap_stateTotal (μ := μ) (n := n)) (add_comm _ _) (zero_add k)
        (add_comm _ _)).zsmul _), he⟩
  rw [levelComponent_stateTotal_comp, levelComponent_zsmul, levelComponent_comp_stateTotal,
    he i _ rfl]
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun (f i (i + k)).2.2 v
  rw [MatrixFactorization.shift_differential_eq_zsmul] at h
  change (-1 : ℤ) ^ p.val • (μ'.chains n hε' (i + k)).differential ((f i (i + k)).1 v) = _ at h
  show (μ'.chains n hε' (i + k)).differential ((f i (i + k)).1 v) =
    (-1 : ℤ) ^ p.val • (f i (i + k)).1 ((μ.chains n hε i).differential v)
  refine Eq.trans ?_ (congrArg ((-1 : ℤ) ^ p.val • ·) h)
  refine Eq.trans ?_ (smul_smul _ _ _).symm
  rw [neg_one_pow_val_mul_self]
  exact (one_smul _ _).symm

/-- A map of the chains whose components are null-homotopic maps of factorizations is a
boundary of the factorizations. -/
lemma exists_stateHomotopy {k : ℤ} {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMap μ' n p k q g)
    (h : ∀ i, ∃ f : μ.chains n hε i ⟶ shiftedTerm μ' n hε' p q (i + k),
      f.1 = μ.levelComponent μ' n hε hε' g i (i + k) ∧ MatrixFactorization.IsNullHomotopic f) :
    ∃ K, μ.IsStateMap μ' n (p + 1) k (q - (n + 1)) K ∧
      g = μ'.stateTotal n ∘ₗ K + (-1 : ℤ) ^ p.val • K ∘ₗ μ.stateTotal n := by
  choose f hf K hK hd using h
  refine ⟨μ.assemble μ' n hε hε' k fun i => (-1 : ℤ) ^ p.val • K i, ?_⟩
  have hS : ∀ i, IsHomogeneousMap (M := (μ.chains n hε i).toGradedFreeModule)
      (N := (μ'.chains n hε' (i + k)).toGradedFreeModule) ((-1 : ℤ) ^ p.val • K i)
      (q - (n + 1)) (p + 1) := fun i => by
    refine (isHomogeneousMap_into_shift hε hε' (q := q) (p := p)).1 ?_
    rw [show q - ((n : ℤ) + 1) - q = -((n : ℤ) + 1) by ring,
      show p + 1 + p = 1 by rw [add_comm p, add_assoc, CharTwo.add_self_eq_zero, add_zero]]
    rcases neg_one_pow_eq_or ℤ p.val with hs | hs <;> rw [hs]
    · rw [one_smul]
      exact hK i
    · rw [neg_one_smul]
      exact (hK i).neg
  refine ⟨μ.isStateMap_assemble μ' n hε hε' _ hS, eq_of_levelComponent hε hε' (fun i => ?_) hg
    (((isStateMap_stateTotal (μ := μ') (n := n)).comp (μ.isStateMap_assemble μ' n hε hε' _
        hS) ?_ ?_ ?_).add
      (((μ.isStateMap_assemble μ' n hε hε' _ hS).comp (isStateMap_stateTotal (μ := μ) (n := n)) ?_
          ?_ ?_).zsmul _))⟩
  · rw [levelComponent_add, levelComponent_zsmul, levelComponent_stateTotal_comp,
      levelComponent_comp_stateTotal, ← hf i]
    erw [μ.levelComponent_assemble]
    refine (hd i).trans (LinearMap.ext fun v =>
      congrArg₂ (fun x y : (μ'.chains n hε' (i + k)).Carrier => x + y) ?_ ?_)
    · rw [MatrixFactorization.shift_differential_eq_zsmul]
      exact (map_zsmul (μ'.chains n hε' (i + k)).differential _ _).symm
    · refine Eq.trans ?_ (smul_smul ((-1 : ℤ) ^ p.val) ((-1 : ℤ) ^ p.val)
        (K i ((μ.chains n hε i).differential v))).symm
      rw [neg_one_pow_val_mul_self]
      exact (one_smul _ _).symm
  · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero k
  · ring
  · rw [add_comm p, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · exact zero_add k
  · ring

/-- Every morphism of the complexes comes from a map of the chains. -/
lemma exists_stateHom_eq (φ : μ.tangleComplex n hε ⟶
      ((MatrixFactorization.shiftFunctor n (boundaryPotential n ε) p (-q)).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj (μ'.tangleComplex n hε')) :
    ∃ g, ∃ hg : μ.IsStateMorphism μ' n p q g, stateHom hε hε' hg = φ := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : μ.cubeComplex n hε ⟶ shiftedComplex μ' n hε' p q,
      (HomotopyCategory.quotient _ _).map ψ = φ := (HomotopyCategory.quotient _ _).map_surjective φ
  choose f₀ hf₀ using fun i =>
    (CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n ε))).map_surjective
      (X := μ.chains n hε i) (Y := shiftedTerm μ' n hε' p q i) (ψ.f i).hom
  obtain ⟨g, hg, hd, he⟩ := exists_stateMap_of_hom hε hε' (p := p) (q := q) 0 fun i i' =>
    if h : i = i' then f₀ i ≫ eqToHom (by rw [h]) else 0
  have hψ : ∀ i, (CategoryTheory.Quotient.functor _).map
      (componentHom hε hε' hg hd i i (add_zero i)) = (ψ.f i).hom := fun i =>
    (congrArg _ (MatrixFactorization.hom_ext ((he i i (add_zero i)).trans
      (by simp only [dite_true, eqToHom_refl, Category.comp_id]; rfl)))).trans (hf₀ i)
  obtain ⟨K, hK, hKe⟩ := exists_stateHomotopy hε hε' (p := p) (q := q)
    (((isStateMap_stateEdge (μ := μ') (n := n)).comp hg (add_zero p) (zero_add 1) (add_zero q)).sub
      (hg.comp (isStateMap_stateEdge (μ := μ) (n := n)) (zero_add p) (add_zero 1)
          (zero_add q))) fun i => by
    have hc := congrArg (fun u => u.hom) (ψ.comm i (i + 1))
    simp only [ObjectProperty.FullSubcategory.comp_hom] at hc
    rw [shiftedComplex_d, cubeComplex_d, ← hψ i, ← hψ (i + 1)] at hc
    refine ⟨componentHom hε hε' hg hd i i (add_zero i) ≫ _ -
      μ.cubeDifferential n hε i ≫ componentHom hε hε' hg hd (i + 1) (i + 1) (add_zero (i + 1)),
      ?_, (quotient_map_eq_iff _ _).1 (((CategoryTheory.Quotient.functor _).map_comp _ _).trans
        (hc.trans ((CategoryTheory.Quotient.functor _).map_comp _ _).symm))⟩
    rw [levelComponent_sub, ← cubeMap_comp_levelComponent hε hε' g i i,
      ← levelComponent_comp_cubeMap hε hε']
    rfl
  refine ⟨g, ⟨hg, hd, K, hK, hKe⟩, congrArg (HomotopyCategory.quotient _ _).map ?_⟩
  exact HomologicalComplex.Hom.ext (funext fun i => ObjectProperty.hom_ext _ (hψ i))

/-- A map of complexes that gives the zero morphism is null-homotopic. -/
lemma isStateNull_of_stateHom_eq_zero
    {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) (h : stateHom hε hε' hg = 0) :
    μ.IsStateNull μ' n p q g := by
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff (stateComplexHom hε hε' hg)).1 h
  choose f hf using fun i i' =>
    (CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n ε))).map_surjective
      (X := μ.chains n hε i) (Y := shiftedTerm μ' n hε' p q i') (H.hom i i').hom
  obtain ⟨h₀, hh, hd, he⟩ := exists_stateMap_of_hom hε hε' (-1) f
  obtain ⟨K, hK, hKe⟩ := exists_stateHomotopy hε hε' (p := p) (q := q) (k := 0)
    (hg.1.sub (((isStateMap_stateEdge (μ := μ') (n := n)).comp hh (add_zero p) (neg_add_cancel 1)
        (add_zero q)).add
      (hh.comp (isStateMap_stateEdge (μ := μ) (n := n)) (zero_add p) (add_neg_cancel 1)
          (zero_add q)))) fun i => by
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
    rw [add_zero]
    have hc := congrArg (fun u => u.hom) (H.comm (i + 1))
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (i + 1) (i + 1 + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl), HomologicalComplex.zero_f,
      add_zero] at hc
    change _ = ((μ.cubeComplex n hε).d (i + 1) (i + 1 + 1)).hom ≫ _
      + _ ≫ ((shiftedComplex μ' n hε' p q).d i (i + 1)).hom at hc
    rw [shiftedComplex_d, cubeComplex_d, ← hf, ← hf] at hc
    refine ⟨componentHom hε hε' hg.1 hg.2.1 (i + 1) (i + 1) (add_zero _) -
      (μ.cubeDifferential n hε (i + 1) ≫ f (i + 1 + 1) (i + 1) + f (i + 1) i ≫ _), ?_,
      (quotient_map_eq_iff _ _).1 (hc.trans ((congrArg₂ (· + ·)
        ((CategoryTheory.Quotient.functor _).map_comp _ _).symm
        ((CategoryTheory.Quotient.functor _).map_comp _ _).symm).trans
          ((CategoryTheory.Quotient.functor _).map_add).symm))⟩
    rw [levelComponent_sub, levelComponent_add, ← cubeMap_comp_levelComponent hε hε' h₀ (i + 1) i,
      ← levelComponent_comp_cubeMap hε hε', he _ _ (by ring), he _ _ (by ring)]
    exact congrArg (_ - ·) (add_comm _ _)
  refine ⟨h₀, K, hh, hd, hK, ?_⟩
  rw [← hKe]
  abel

lemma stateHom_eq_zero_iff {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) :
    stateHom hε hε' hg = 0 ↔ μ.IsStateNull μ' n p q g :=
  ⟨isStateNull_of_stateHom_eq_zero hε hε' hg, stateHom_eq_zero hε hε' hg⟩

/-- Where the morphisms are a copy of `ℚ`, there is a map that is not null-homotopic and any
other differs from a multiple of it by a null-homotopic one. -/
lemma exists_stateGenerator (e : (μ.tangleComplex n hε ⟶
      ((MatrixFactorization.shiftFunctor n (boundaryPotential n ε) p (-q)).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj (μ'.tangleComplex n hε')) ≃+ ℚ) :
    ∃ g, μ.IsStateMorphism μ' n p q g ∧ ¬ μ.IsStateNull μ' n p q g ∧
      ∀ g', μ.IsStateMorphism μ' n p q g' → ∃ r : ℚ, μ.IsStateNull μ' n p q (g' + r • g) := by
  obtain ⟨g, hg, he⟩ := exists_stateHom_eq hε hε' (e.symm 1)
  refine ⟨g, hg, fun h => one_ne_zero (α := ℚ) ?_, fun g' hg' => ?_⟩
  · rw [← e.apply_symm_apply 1, ← he, (stateHom_eq_zero_iff hε hε' hg).2 h, map_zero]
  · let Φ : ℚ →+ ℚ := AddMonoidHom.mk' (fun r => e (stateHom hε hε' (hg.smul r))) fun r r' => by
      rw [← map_add, ← stateHom_add]
      congr 1
      exact stateHom_congr hε hε' _ _ (add_smul r r' g)
    have hΦ : ∀ r, Φ r = r := fun r => by
      have h1 : Φ 1 = 1 := (congrArg e ((stateHom_congr hε hε' _ hg (one_smul ℚ g)).trans he)).trans
        (e.apply_symm_apply 1)
      simpa [h1] using map_rat_smul Φ r 1
    refine ⟨-e (stateHom hε hε' hg'),
      (stateHom_eq_zero_iff hε hε' (hg'.add (hg.smul _))).1 (e.injective ?_)⟩
    rw [stateHom_add hε hε' hg' (hg.smul _), map_add, map_zero]
    exact (congrArg (_ + ·) (hΦ _)).trans (add_neg_cancel _)

/-- Where the morphisms vanish, all maps are null-homotopic. -/
lemma isStateNull_of_subsingleton
    [Subsingleton (μ.tangleComplex n hε ⟶
      ((MatrixFactorization.shiftFunctor n (boundaryPotential n ε) p (-q)).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj (μ'.tangleComplex n hε'))]
    {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMorphism μ' n p q g) : μ.IsStateNull μ' n p q g :=
  (stateHom_eq_zero_iff hε hε' hg).1 (Subsingleton.elim _ _)

end Marking

end Canon.LinkHomology.KhovanovRozansky

end
