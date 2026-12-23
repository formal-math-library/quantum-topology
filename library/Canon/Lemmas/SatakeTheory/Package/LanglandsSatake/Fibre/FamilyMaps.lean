import Canon.Lemmas.LanglandsSatake.Fibre.FamilyAct
import Canon.Lemmas.LanglandsSatake.Fibre.WindowFrame
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues

/-!
# The maps of the family of twisted products

Over `S = Spec R` let `f` and `h` be monic of degrees `a` and `N`.  The lattice `Λ₀` of the window
of `f` is a section `S → Amb a`; acting on it by graphs gives the family of projections of graphs to
lattices, and the windows of `h` lie in those of `h f` by a closed immersion over `S`.  At a
rational point with `f = tᵃ` the projection is that of the graphs.

## Main definitions

* `LanglandsSatake.familyOrigin`: the section `Λ₀` of the window of `f`.
* `LanglandsSatake.familyLattice`: `(Γ, s) ↦ (Γ ∘ Λ₀, s)`.
* `LanglandsSatake.familyInclusion`: the windows of `h` inside those of `h f`.
* `LanglandsSatake.familyQ`, `LanglandsSatake.familyInclusionProd`, `LanglandsSatake.familyPair`:
  the maps `q`, `e` and `(q, act, s)` of the twisted product in families.
* `LanglandsSatake.rationalSlice`: the inclusion of the fibre at a rational point.

## Main results

* `LanglandsSatake.rationalSlice_familyLattice`, `LanglandsSatake.familyOrigin_X_pow`.
* `LanglandsSatake.rationalSlice_familyInclusion`.
* `LanglandsSatake.isClosedImmersion_familyInclusionProd`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial

open scoped Matrix

open LanglandsStatement.MatrixRealisation (subspacePoint)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- A square of objects with a property commutes when its maps are, up to equality, those of a
commutative square. -/
theorem square_of_hom_heq {C : Type*} [Category C] {P : ObjectProperty C}
    {U V T W : P.FullSubcategory} {U' V' T' W' : C} {f' : U' ⟶ V'} {g' : V' ⟶ W'} {p' : U' ⟶ T'}
    {q' : T' ⟶ W'} (h : f' ≫ g' = p' ≫ q') {f : U ⟶ V} {g : V ⟶ W} {p : U ⟶ T} {q : T ⟶ W}
    (hU : U.obj = U') (hV : V.obj = V') (hT : T.obj = T') (hW : W.obj = W') (hf : HEq f.hom f')
    (hg : HEq g.hom g') (hp : HEq p.hom p') (hq : HEq q.hom q') : f ≫ g = p ≫ q := by
  subst hU hV hT hW
  cases hf
  cases hg
  cases hp
  cases hq
  exact ObjectProperty.hom_ext _ h

/-- A square of maps that are, up to equality, those of a commutative square commutes. -/
theorem square_of_maps_heq {C : Type*} [Category C] {U V T W U' V' T' W' : C} {f' : U' ⟶ V'}
    {g' : V' ⟶ W'} {p' : U' ⟶ T'} {q' : T' ⟶ W'} (h : f' ≫ g' = p' ≫ q') {f : U ⟶ V} {g : V ⟶ W}
    {p : U ⟶ T} {q : T ⟶ W} (hU : U = U') (hV : V = V') (hT : T = T') (hW : W = W')
    (hf : HEq f f') (hg : HEq g g') (hp : HEq p p') (hq : HEq q q') : f ≫ g = p ≫ q := by
  subst hU hV hT hW
  cases hf
  cases hg
  cases hp
  cases hq
  exact h

section Points

variable (k : Type u) [CommRing k] {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- The map of spectra of a map of algebras, over the base. -/
def baseMap (φ : R →ₐ[k] R') : baseOver k R' ⟶ baseOver k R :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    show _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap)

/-- The family of subspaces spanned by the rows of a matrix with a right inverse. -/
def matrixPointHom {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n κ R)
    (hP : ∃ T : Matrix κ n R, P * T = 1) : baseOver k R ⟶ latticeFactor k κ :=
  Over.homMk (exists_isPointOf_ker (k := k) hP.choose_spec).choose
    (exists_isPointOf_ker (k := k) hP.choose_spec).choose_spec.comp_hom

variable {k}

/-- The value of a family of subspaces. -/
theorem isPointOf_matrixPointHom {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n κ R)
    (hP : ∃ T : Matrix κ n R, P * T = 1) :
    IsPointOf (matrixPointHom k P hP).left (LinearMap.ker P.mulVecLin) :=
  (exists_isPointOf_ker (k := k) hP.choose_spec).choose_spec

/-- A family of subspaces commutes with a change of algebra. -/
theorem baseMap_matrixPointHom {n : Type*} [Fintype n] [DecidableEq n] (φ : R →ₐ[k] R')
    (P : Matrix n κ R) (hP : ∃ T : Matrix κ n R, P * T = 1) (P' : Matrix n κ R')
        (hP' : ∃ T : Matrix κ n R', P' * T = 1)
    (h : P.map φ = P') :
    baseMap k φ ≫ matrixPointHom k P hP = matrixPointHom k P' hP' := by
  let _ : Algebra R R' := φ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  refine Over.OverMorphism.ext (IsPointOf.unique ?_ (isPointOf_matrixPointHom P' hP'))
  have e := (isPointOf_matrixPointHom (k := k) P hP).map R'
  rw [extendSubmodule_ker_of_mul_eq_one R' hP.choose_spec] at e
  subst h
  exact e

/-- A family of graphs commutes with a change of algebra. -/
theorem baseMap_matrixGraphHom [DecidableEq ι] {r : Type} [Fintype r] [DecidableEq r]
    (φ : R →ₐ[k] R') (G : Matrix (ι ⊕ r) κ R) (hG : ∃ D : Matrix κ (ι ⊕ r) R, G * D = 1)
    (G' : Matrix (ι ⊕ r) κ R') (hG' : ∃ D : Matrix κ (ι ⊕ r) R', G' * D = 1) (h : G.map φ = G') :
    baseMap k φ ≫ matrixGraphHom G hG = matrixGraphHom G' hG' := by
  let _ : Algebra R R' := φ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : IsOpenImmersion (graphFactorι k ι κ).left := isOpenImmersion_graphFactorι k ι κ
  refine Over.OverMorphism.ext ((cancel_mono (graphFactorι k ι κ).left).1 ?_)
  subst h
  refine IsPointOf.unique ?_ (isPointOf_matrixGraphHom _ hG')
  rw [← Over.comp_left, Category.assoc, Over.comp_left]
  exact isPointOf_matrixGraphHom_map G hG

end Points

section Window

variable {R : Type u} [CommRing R] {n a : ℕ}

/-- The rows `f tⁱ e_b`, `i < a`: the lattice `Λ₀` in the window of `f`. -/
def originMatrix (n a : ℕ) (f : R[X]) : Matrix (Fin n × Fin a) (Fin n × Fin (2 * a)) R :=
  windowMatrix (f ^ 2) a (2 * a) (f • 1)

/-- The lattice of the window has a right inverse. -/
theorem exists_rightInverse_originMatrix {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a) :
    ∃ D : Matrix (Fin n × Fin (2 * a)) (Fin n × Fin a) R, originMatrix n a f * D = 1 := by
  obtain ⟨D, hD⟩ := exists_rightInverse_windowInclusion (n := n) (f := 1) (h := f) monic_one
    natDegree_one hf hfa
  let e : Fin n × Fin (2 * a) → Fin n × Fin (2 * (0 + a)) :=
    fun p => (p.1, Fin.cast (by rw [Nat.zero_add]) p.2)
  have he : Function.Bijective e :=
    ⟨fun p q h => Prod.ext (congrArg Prod.fst h :)
      (Fin.cast_injective (by rw [Nat.zero_add]) (congrArg Prod.snd h :)),
      fun q => ⟨(q.1, Fin.cast (by rw [Nat.zero_add]) q.2), Prod.ext rfl (Fin.ext rfl)⟩⟩
  refine ⟨D.submatrix e Sum.inr, ?_⟩
  have hrow : originMatrix n a f = (windowInclusion n 0 a 1 f).submatrix Sum.inr e := by
    ext p q
    simp [originMatrix, windowMatrix, windowInclusion, windowRemainder_apply, e,
      Pi.single_apply, Matrix.one_apply, mul_ite]
  rw [hrow, ← Matrix.submatrix_mul _ _ _ _ _ he, hD, Matrix.submatrix_one _ Sum.inr_injective]

/-- The lattice of the window commutes with a change of rings. -/
theorem originMatrix_map {S : Type u} [CommRing S] (φ : R →+* S) {f : R[X]} (hf : f.Monic) :
    (originMatrix n a f).map φ = originMatrix n a (f.map φ) := by
  rw [originMatrix, originMatrix, ← windowMatrix_map φ (hf.pow 2), Polynomial.map_pow]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite (Polynomial.map φ)]

/-- For a power of `t` the rows are unit vectors. -/
theorem originMatrix_X_pow (p : Fin n × Fin a) :
    (originMatrix n a (X ^ a : R[X])).row p = Pi.single (p.1, ⟨a + p.2, by omega⟩) 1 := by
  nontriviality R
  rw [← windowRemainder_windowLift (F := (X ^ a : R[X]) ^ 2) ((monic_X_pow a).pow 2)
    (by rw [(monic_X_pow a).natDegree_pow, natDegree_X_pow]) (Pi.single _ 1), windowLift_single]
  refine congrArg (windowRemainder _ n _) ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← Pi.single_smul, smul_eq_mul, ← pow_add]

/-- Inclusions of windows commute with a change of rings. -/
theorem windowInclusion_map {S : Type u} [CommRing S] (φ : R →+* S) {c : ℕ} {h f : R[X]}
    (hh : h.Monic) (hf : f.Monic) :
    (windowInclusion n a c h f).map φ = windowInclusion n a c (h.map φ) (f.map φ) := by
  ext r q
  simp only [windowInclusion, Matrix.map_apply, Matrix.of_apply]
  rw [← windowRemainder_map φ ((hh.mul hf).pow 2), Polynomial.map_pow, Polynomial.map_mul]
  refine congrArg (windowRemainder _ n _ · q) (funext fun b => ?_)
  rcases r with p | p <;>
    simp [Pi.single_apply, apply_ite (Polynomial.map φ), Polynomial.map_mul, Polynomial.map_pow]

end Window

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] {N a B : ℕ}

/-- The rows of `Λ₀` in the window of `f`, on the slots. -/
def slotOrigin (a : ℕ) (f : R[X]) (j : Fin ρ.count) :
    Matrix (Fin (ρ.size j) × Fin a) (ρ.Slots j a) R :=
  (originMatrix (ρ.size j) a f).submatrix id ULift.down

omit [Algebra k R] in
/-- The rows on the slots have a right inverse. -/
theorem exists_rightInverse_slotOrigin {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a)
    (j : Fin ρ.count) :
    ∃ D : Matrix (ρ.Slots j a) (Fin (ρ.size j) × Fin a) R, slotOrigin ρ a f j * D = 1 := by
  obtain ⟨D, hD⟩ := exists_rightInverse_originMatrix (n := ρ.size j) hf hfa
  exact ⟨D.submatrix ULift.down id, by
    rw [slotOrigin, ← Matrix.submatrix_mul _ _ _ _ _ ULift.down_bijective, hD,
      Matrix.submatrix_id_id]⟩

/-- The section `Λ₀` of the window of `f`. -/
def familyOrigin (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    baseOver k R ⟶ ρ.latticeAmbient a k :=
  Pi.lift fun j => matrixPointHom k (slotOrigin ρ a f j)
    (exists_rightInverse_slotOrigin ρ hf hfa j)

/-- The factors of the section. -/
theorem familyOrigin_proj (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) (j : Fin ρ.count) :
    familyOrigin ρ f hf hfa ≫ latticeProj ρ a j =
      matrixPointHom k (slotOrigin ρ a f j) (exists_rightInverse_slotOrigin ρ hf hfa j) :=
  Pi.lift_π _ _

/-- The section commutes with a change of algebra. -/
theorem baseMap_familyOrigin {R' : Type u} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
    {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a) {f' : R'[X]} (hf' : f'.Monic)
    (hfa' : f'.natDegree = a) (h : f.map φ.toRingHom = f') :
    baseMap k φ ≫ familyOrigin ρ f hf hfa = familyOrigin ρ f' hf' hfa' := by
  refine latticeAmbient_hom_ext ρ fun j => ?_
  rw [Category.assoc, familyOrigin_proj, familyOrigin_proj]
  refine baseMap_matrixPointHom φ _ _ _ _ ?_
  subst h
  rw [slotOrigin, slotOrigin, ← originMatrix_map φ.toRingHom hf, Matrix.submatrix_map]
  rfl

/-- The projections of graphs to lattices in the windows of `f`: `(Γ, s) ↦ (Γ ∘ Λ₀, s)`. -/
def familyLattice (B : ℕ) (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    graphAmbient ρ a B ⨯ baseOver k R ⟶ ρ.latticeAmbient B k ⨯ baseOver k R :=
  prod.lift (prod.lift prod.fst (prod.snd ≫ familyOrigin ρ f hf hfa) ≫ graphAct ρ a B) prod.snd

/-- The lattice of a graph and the origin of the family. -/
@[reassoc]
theorem familyLattice_comp_fst (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyLattice ρ B f hf hfa ≫ prod.fst =
      prod.lift prod.fst (prod.snd ≫ familyOrigin ρ f hf hfa) ≫ graphAct ρ a B :=
  prod.lift_fst _ _

/-- The parameter is kept. -/
@[reassoc]
theorem familyLattice_comp_snd (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyLattice ρ B f hf hfa ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

/-- The rows of the inclusion of the windows of `h` in those of `h f`, on the slots. -/
def slotWindowInclusion (hB : N + a = B) (h f : R[X]) (j : Fin ρ.count) :
    Matrix (ρ.Slots j N ⊕ Fin (ρ.size j) × Fin a) (ρ.Slots j B) R :=
  (windowInclusion (ρ.size j) N a h f).submatrix (Sum.map ULift.down id)
    fun p => (p.down.1, Fin.cast (by rw [hB]) p.down.2)

omit [Algebra k R] in
/-- The rows of the inclusion have a right inverse. -/
theorem exists_rightInverse_slotWindowInclusion (hB : N + a = B) {h f : R[X]} (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) (j : Fin ρ.count) :
    ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j N ⊕ Fin (ρ.size j) × Fin a) R,
      slotWindowInclusion ρ hB h f j * D = 1 := by
  obtain ⟨D, hD⟩ := exists_rightInverse_windowInclusion (n := ρ.size j) hh hhN hf hfa
  subst hB
  refine ⟨D.submatrix ULift.down (Sum.map ULift.down id), ?_⟩
  have e : slotWindowInclusion ρ rfl h f j = (windowInclusion (ρ.size j) N a h f).submatrix
      (Sum.map ULift.down id) ULift.down := rfl
  rw [e, ← Matrix.submatrix_mul _ _ _ _ _ ULift.down_bijective, hD]
  exact Matrix.submatrix_one (Sum.map ULift.down id)
      (Sum.map_injective.2 ⟨ULift.down_injective, fun _ _ e => e⟩)

/-- The lattice moved by a family of graphs. -/
@[reassoc]
theorem familyActHom_comp_fst {A : ℕ} {r : Fin ρ.count → Type} [∀ j, Fintype (r j)]
    [∀ j, DecidableEq (r j)] (G : ∀ j, Matrix (ρ.Slots j A ⊕ r j) (ρ.Slots j B) R)
    (hG : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ r j) R, G j * D = 1) :
    familyActHom ρ G hG ≫ prod.fst =
      prod.lift (prod.snd ≫ familyGraph ρ G hG) prod.fst ≫ graphAct ρ A B :=
  prod.lift_fst _ _

/-- The windows of `h` inside those of `h f`, over the parameter. -/
def familyInclusion (hB : N + a = B) (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N)
    (hf : f.Monic) (hfa : f.natDegree = a) :
    ρ.latticeAmbient N k ⨯ baseOver k R ⟶ ρ.latticeAmbient B k ⨯ baseOver k R :=
  familyActHom ρ (slotWindowInclusion ρ hB h f)
    (exists_rightInverse_slotWindowInclusion ρ hB hh hhN hf hfa)

/-- The parameter is kept. -/
@[reassoc]
theorem familyInclusion_comp_snd (hB : N + a = B) (h f : R[X]) (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyInclusion ρ hB h f hh hhN hf hfa ≫ prod.snd = prod.snd :=
  familyActHom_snd ρ _ _

/-- The inclusion is a closed immersion. -/
theorem isClosedImmersion_familyInclusion (hB : N + a = B) (h f : R[X]) (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) :
    IsClosedImmersion (familyInclusion ρ hB h f hh hhN hf hfa).left :=
  isClosedImmersion_familyActHom ρ _ _

section Product

variable (Z : Over (Spec (CommRingCat.of k)))

/-- A further factor inserted before the parameter. -/
def insertFactor {X Y : Over (Spec (CommRingCat.of k))}
    (e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R) :
    (X ⨯ Z) ⨯ baseOver k R ⟶ (Y ⨯ Z) ⨯ baseOver k R :=
  prod.lift (prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ e ≫ prod.fst)
    (prod.fst ≫ prod.snd)) prod.snd

/-- With a further factor a closed immersion over the parameter stays one. -/
theorem isClosedImmersion_insertFactor {X Y : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    [IsProper Y.hom] [IsProper Z.hom] (e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R)
    [IsClosedImmersion e.left] (he : e ≫ prod.snd = prod.snd) :
    IsClosedImmersion (insertFactor Z e).left := by
  have hm : Mono e := Over.mono_of_mono_left e
  have : Mono (insertFactor Z e) := by
    constructor
    intro T g g' eg
    have hs := congrArg (· ≫ prod.snd) eg
    have hz := congrArg (· ≫ prod.fst ≫ prod.snd) eg
    have hy := congrArg (· ≫ prod.fst ≫ prod.fst) eg
    simp only [insertFactor, Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc] at hs hz hy
    have hx : g ≫ prod.lift (prod.fst ≫ prod.fst) prod.snd =
        g' ≫ prod.lift (prod.fst ≫ prod.fst) prod.snd := by
      refine (cancel_mono e).1 (Limits.prod.hom_ext (by simpa only [Category.assoc] using hy) ?_)
      simpa only [Category.assoc, he, prod.lift_snd] using hs
    refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) hs
    · simpa only [Category.assoc, prod.lift_fst] using congrArg (· ≫ prod.fst) hx
    · simpa [Category.assoc] using hz
  have : Mono (insertFactor Z e).left := Over.mono_left_of_mono _
  have hP : ∀ W : Over (Spec (CommRingCat.of k)), IsProper W.hom →
      IsProper (prod.snd : W ⨯ baseOver k R ⟶ _).left := fun W _ => by
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  have hXZ : ∀ W : Over (Spec (CommRingCat.of k)), IsProper W.hom → IsProper (W ⨯ Z).hom :=
    fun W _ => by
      rw [← Over.w (prod.fst : W ⨯ Z ⟶ W), ← Over.prodLeftIsoPullback_hom_fst]
      infer_instance
  have := hP _ (hXZ X inferInstance)
  have := hP _ (hXZ Y inferInstance)
  have hprop : IsProper (insertFactor Z e).left := by
    have : IsProper ((insertFactor Z e).left ≫
        (prod.snd : (Y ⨯ Z) ⨯ baseOver k R ⟶ _).left) := by
      rw [← Over.comp_left, insertFactor, prod.lift_snd]
      infer_instance
    exact IsProper.of_comp _ (prod.snd : (Y ⨯ Z) ⨯ baseOver k R ⟶ _).left
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hprop, inferInstance⟩

end Product

/-- The map `q` of the family: `(Γ, V, s) ↦ (Γ ∘ Λ₀, V, s)`. -/
def familyQ (B : ℕ) (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R ⟶
      (ρ.latticeAmbient B k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R :=
  insertFactor _ (familyLattice ρ B f hf hfa)

/-- The map `e` of the family: the window inclusion with the second lattice. -/
def familyInclusionProd (hB : N + a = B) (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N)
    (hf : f.Monic) (hfa : f.natDegree = a) :
    (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R ⟶
      (ρ.latticeAmbient B k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R :=
  insertFactor _ (familyInclusion ρ hB h f hh hhN hf hfa)

/-- The map `e` is a closed immersion. -/
theorem isClosedImmersion_familyInclusionProd (hB : N + a = B) (h f : R[X]) (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) :
    IsClosedImmersion (familyInclusionProd ρ hB h f hh hhN hf hfa).left :=
  haveI := isClosedImmersion_familyInclusion ρ hB h f hh hhN hf hfa
  isClosedImmersion_insertFactor _ _ (familyActHom_snd ρ _ _)

/-- The map to pairs of the family: `(Γ, V, s) ↦ (Γ ∘ Λ₀, Γ ∘ V, s)`. -/
def familyPair (B : ℕ) (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R ⟶
      (ρ.latticeAmbient B k ⨯ ρ.latticeAmbient B k) ⨯ baseOver k R :=
  prod.lift (prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd ≫
    familyLattice ρ B f hf hfa ≫ prod.fst) (prod.fst ≫ graphAct ρ a B)) prod.snd

/-- The constant map to the spectrum of the ground field. -/
def toBaseOver (X : Over (Spec (CommRingCat.of k))) : X ⟶ baseOver k k :=
  Over.homMk X.hom (by simp [baseOver])

/-- The inclusion of the fibre at a rational point of the parameter. -/
def rationalSlice (φ : R →ₐ[k] k) (X : Over (Spec (CommRingCat.of k))) : X ⟶ X ⨯ baseOver k R :=
  prod.lift (𝟙 X) (toBaseOver X ≫ baseMap k φ)

/-- Every map to a constant is the constant. -/
theorem comp_toBaseOver {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    f ≫ toBaseOver Y = toBaseOver X :=
  Over.OverMorphism.ext (Over.w f)

/-- The inclusion of a fibre is a section of the projection. -/
@[reassoc]
theorem rationalSlice_comp_fst (φ : R →ₐ[k] k) (X : Over (Spec (CommRingCat.of k))) :
    rationalSlice φ X ≫ prod.fst = 𝟙 X :=
  prod.lift_fst _ _

/-- The parameter of a fibre. -/
@[reassoc]
theorem rationalSlice_comp_snd (φ : R →ₐ[k] k) (X : Over (Spec (CommRingCat.of k))) :
    rationalSlice φ X ≫ prod.snd = toBaseOver X ≫ baseMap k φ :=
  prod.lift_snd _ _

/-- Maps over the parameter that induce one on the fibres at a rational point. -/
theorem rationalSlice_comp_eq_of_fst {φ : R →ₐ[k] k} {X Y : Over (Spec (CommRingCat.of k))}
    {e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R} {g : X ⟶ Y} (he : e ≫ prod.snd = prod.snd)
    (h : rationalSlice φ X ≫ e ≫ prod.fst = g) :
    rationalSlice φ X ≫ e = g ≫ rationalSlice φ Y := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, rationalSlice_comp_fst, Category.comp_id, h]
  · rw [Category.assoc, Category.assoc, he, rationalSlice_comp_snd, rationalSlice_comp_snd,
      ← Category.assoc, comp_toBaseOver]

/-- The fibre of the projections to lattices at a rational point. -/
theorem rationalSlice_familyLattice (φ : R →ₐ[k] k) {f : R[X]} (hf : f.Monic)
    (hfa : f.natDegree = a) {f' : k[X]} (hf' : f'.Monic) (hfa' : f'.natDegree = a)
    (h : f.map φ.toRingHom = f') :
    rationalSlice φ _ ≫ familyLattice ρ B f hf hfa =
      (prod.lift (𝟙 _) (toBaseOver _ ≫ familyOrigin ρ f' hf' hfa') ≫ graphAct ρ a B) ≫
        rationalSlice φ _ := by
  refine rationalSlice_comp_eq_of_fst (familyLattice_comp_snd ρ f hf hfa) ?_
  rw [familyLattice_comp_fst, prod.comp_lift_assoc, rationalSlice_comp_fst,
    rationalSlice_comp_snd_assoc, baseMap_familyOrigin ρ φ hf hfa hf' hfa' h]

/-- For a power of `t` the section is the point of the trivial lattice. -/
theorem familyOrigin_X_pow_eq (a : ℕ) :
    familyOrigin ρ (X ^ a : k[X]) (monic_X_pow a) (natDegree_X_pow a) =
      ρ.loopPoint a (1 : LoopGroup k H k) := by
  refine latticeAmbient_hom_ext ρ fun j => ?_
  rw [familyOrigin_proj]
  refine Eq.trans ?_ (loopPoint_factor ρ a 1 j).symm
  refine Over.OverMorphism.ext (IsPointOf.unique (isPointOf_matrixPointHom _ _) ?_)
  convert isPointOf_subspacePoint (k := k) _ (ρ.finrank_window_lt a (1 : LoopGroup k H k) j) using 1
  have hcoeff : ∀ (b : Fin (ρ.size j)) (i : ℕ) (p : ρ.Slots j a),
      (ρ.matrix (1 : LoopGroup k H k) j p.down.1 b).coeff ((p.down.2.1 : ℤ) - a - i) =
        if p.down.1 = b ∧ (p.down.2.1 : ℕ) = a + i then 1 else 0 := fun b i p => by
    rw [show ρ.matrix (1 : LoopGroup k H k) j = 1 from
      HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j), Matrix.one_apply]
    classical
    by_cases h : p.down.1 = b
    · simp only [h, true_and, if_true, HahnSeries.coeff_one]
      split_ifs <;> first | rfl | omega
    · simp [h]
  have hrow : ∀ (v : ρ.Slots j a → k) (p : Fin (ρ.size j) × Fin a),
      (slotOrigin ρ a (X ^ a : k[X]) j *ᵥ v) p = v ⟨p.1, ⟨a + p.2, by omega⟩⟩ := fun v p => by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨p.1, ⟨a + p.2, by omega⟩⟩]
    · show (originMatrix _ a _).row p _ * _ = _
      rw [originMatrix_X_pow]
      simp
    · rintro q - hq
      show (originMatrix _ a _).row p q.down * _ = _
      rw [originMatrix_X_pow, Pi.single_eq_of_ne, zero_mul]
      exact fun e => hq (ULift.ext _ _ e)
    · simp
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_orth]
  constructor
  · intro hv w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨b, i⟩, rfl⟩ := hw
      rw [dotProduct]
      refine Finset.sum_eq_zero fun p _ => ?_
      dsimp only
      rw [hcoeff]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        have hi : i < a := by have := p.down.2.2; omega
        have := congrFun hv (b, ⟨i, hi⟩)
        rw [hrow, Pi.zero_apply] at this
        rw [mul_one, ← this]
        exact congrArg v (ULift.ext _ _ (Prod.ext h1 (Fin.ext h2)))
      · rw [mul_zero]
    | zero => exact dotProduct_zero v
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  · intro hv
    funext p
    rw [hrow, Pi.zero_apply]
    have := hv _ (Submodule.subset_span ⟨(p.1, (p.2 : ℕ)), rfl⟩)
    rw [dotProduct, Finset.sum_eq_single ⟨p.1, ⟨a + p.2, by omega⟩⟩] at this
    · have hc := hcoeff p.1 p.2 ⟨p.1, ⟨a + p.2, by omega⟩⟩
      dsimp only at hc this
      rwa [hc, if_pos ⟨rfl, rfl⟩, mul_one] at this
    · rintro q - hq
      dsimp only
      rw [hcoeff, if_neg, mul_zero]
      exact fun e => hq (ULift.ext _ _ (Prod.ext e.1 (Fin.ext e.2)))
    · simp

/-- At `f = tᵃ` the constant section is the trivial lattice. -/
theorem familyOrigin_X_pow (X' : Over (Spec (CommRingCat.of k))) (a : ℕ) :
    toBaseOver X' ≫ familyOrigin ρ (X ^ a : k[X]) (monic_X_pow a) (natDegree_X_pow a) =
      originMap ρ X' a :=
  congrArg (toBaseOver X' ≫ ·) (familyOrigin_X_pow_eq ρ a)

/-- Where `f = tᵃ` the projection of the family is that of the graphs. -/
theorem rationalSlice_familyLattice_X_pow (φ : R →ₐ[k] k) {f : R[X]} (hf : f.Monic)
    (hfa : f.natDegree = a) (h : f.map φ.toRingHom = X ^ a) :
    rationalSlice φ _ ≫ familyLattice ρ B f hf hfa = graphLattice ρ a B ≫ rationalSlice φ _ := by
  rw [rationalSlice_familyLattice ρ φ hf hfa (monic_X_pow a) (natDegree_X_pow a) h,
    familyOrigin_X_pow]
  rfl

/-- The fibre of the inclusion at a rational point. -/
theorem rationalSlice_familyInclusion (φ : R →ₐ[k] k) (hB : N + a = B) {h f : R[X]} (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) {h' f' : k[X]} (hh' : h'.Monic)
    (hhN' : h'.natDegree = N) (hf' : f'.Monic) (hfa' : f'.natDegree = a)
    (eh : h.map φ.toRingHom = h') (ef : f.map φ.toRingHom = f') :
    rationalSlice φ _ ≫ familyInclusion ρ hB h f hh hhN hf hfa =
      (prod.lift (toBaseOver _ ≫ familyGraph ρ (slotWindowInclusion ρ hB h' f')
        (exists_rightInverse_slotWindowInclusion ρ hB hh' hhN' hf' hfa')) (𝟙 _) ≫
          graphAct ρ N B) ≫ rationalSlice φ _ := by
  have hmap : ∀ j, (slotWindowInclusion ρ hB h f j).map φ =
      slotWindowInclusion ρ hB h' f' j := fun j => by
    subst eh ef
    rw [slotWindowInclusion, slotWindowInclusion, ← windowInclusion_map φ.toRingHom hh hf,
      Matrix.submatrix_map]
    rfl
  have hg : baseMap k φ ≫ familyGraph ρ (slotWindowInclusion ρ hB h f)
      (exists_rightInverse_slotWindowInclusion ρ hB hh hhN hf hfa) =
      familyGraph ρ (slotWindowInclusion ρ hB h' f')
        (exists_rightInverse_slotWindowInclusion ρ hB hh' hhN' hf' hfa') :=
    graphAmbient_hom_ext ρ fun j => by
      rw [Category.assoc, familyGraph_proj, familyGraph_proj]
      exact baseMap_matrixGraphHom φ _ _ _ _ (hmap j)
  rw [familyInclusion]
  refine rationalSlice_comp_eq_of_fst (familyActHom_snd ρ _ _) ?_
  rw [familyActHom_comp_fst, prod.comp_lift_assoc, rationalSlice_comp_snd_assoc,
    rationalSlice_comp_fst, hg]

end SatakePackage.LanglandsSatake

end
