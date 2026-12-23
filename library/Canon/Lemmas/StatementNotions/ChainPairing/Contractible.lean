/-
Chains on contractible simplicial sets.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Shuffle
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Chains on contractible simplicial sets

The chains on a simplicial set that contracts to a vertex are homotopy equivalent to the unit
complex, so a chain map out of their tensor product with a complex is determined, up to homotopy,
by its restriction to the vertex.

## Main definitions

* `StatementNotions.ChainPairing.augmentation R K`: the augmentation of the chains on `K`.
* `StatementNotions.ChainPairing.augmentationHomotopy`: the augmentation is a homotopy equivalence.
* `StatementNotions.ChainPairing.homotopyOfVertex`: uniqueness up to homotopy.

## Main results

* `StatementNotions.ChainPairing.ezHom_augmentation`: the augmentation is multiplicative.
-/

open CategoryTheory Limits MonoidalCategory Simplicial
open ChainFactorization ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable (R : Type u) [CommRing R] {K L : SSet.{u}}

variable (K) in
/-- The sum of the coefficients of the vertices. -/
def vertexSum : (K.chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (chainLift R fun _ => (1 : R))

/-- The sum of the coefficients of a vertex is `1`. -/
theorem vertexSum_simplexChain (v : K _⦋0⦌) : (vertexSum R K).hom (simplexChain R v) = (1 : R) :=
  chainLift_simplexChain R _ v

/-- The sum of the coefficients of a boundary is `0`. -/
theorem d_vertexSum : (K.chainComplex (ModuleCat.of R R)).d 1 0 ≫ vertexSum R K = 0 := by
  refine ModuleCat.hom_ext (chain_ext R fun σ => ?_)
  refine (congrArg (vertexSum R K).hom (d_simplexChain R σ)).trans ?_
  rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_one_smul]
  exact add_neg_eq_zero.2 ((vertexSum_simplexChain R _).trans (vertexSum_simplexChain R _).symm)

variable (K) in
/-- The augmentation of the chains on a simplicial set: it is `1` on every vertex. -/
def augmentation : K.chainComplex (ModuleCat.of R R) ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) :=
  HomologicalComplex.mkHomToSingle (vertexSum R K) fun i hi => by
    obtain rfl : 0 + 1 = i := hi
    exact d_vertexSum R

/-- The augmentation is natural. -/
theorem chainComplexMap_augmentation (φ : K ⟶ L) :
    SSet.chainComplexMap φ (ModuleCat.of R R) ≫ augmentation R L = augmentation R K := by
  refine HomologicalComplex.to_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, augmentation, augmentation, HomologicalComplex.mkHomToSingle_f,
    HomologicalComplex.mkHomToSingle_f, ← Category.assoc]
  congr 1
  refine ModuleCat.hom_ext (chain_ext R fun σ => ?_)
  refine (congrArg (vertexSum R L).hom (chainComplexMap_simplexChain R φ σ)).trans ?_
  exact (vertexSum_simplexChain R _).trans (vertexSum_simplexChain R _).symm

/-- The augmentation of a vertex. -/
theorem unitHom_augmentation (v : K _⦋0⦌) :
    unitHom (simplexChain R v) ≫ augmentation R K = 𝟙 _ := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, augmentation, unitHom, HomologicalComplex.mkHomToSingle_f,
    HomologicalComplex.mkHomFromSingle_f, Category.assoc, ← Category.assoc (ModuleCat.ofHom _)]
  have : ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (simplexChain R v)) ≫ vertexSum R K =
      𝟙 (ModuleCat.of R R) :=
    ModuleCat.hom_ext (LinearMap.ext_ring
      ((congrArg _ (one_smul R _)).trans (vertexSum_simplexChain R _)))
  rw [this, Category.id_comp]
  exact Iso.hom_inv_id _

/-- The augmentation of a product of chains is the product of the augmentations. -/
theorem ezHom_augmentation {M : SSet.{u}} (pr : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → M _⦋n⦌)
    (hpr : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
      M.map θ.op (pr n a b) = pr m (K.map θ.op a) (L.map θ.op b)) :
    ezHom R pr hpr ≫ augmentation R M =
      (augmentation R K ⊗ₘ augmentation R L) ≫ (λ_ _).hom := by
  refine pairing_ext fun {p q n} h x y => ?_
  rcases p with _ | p
  · obtain rfl : q = n := (zero_add q).symm.trans h
    have h1 (a : K _⦋0⦌) : pairing (ezHom R pr hpr ≫ augmentation R M) h (simplexChain R a) y =
        ((augmentation R L).f q).hom y := by
      refine (unit_left_iff _ _ (augmentation R L)).1 ?_ y
      let φ : L ⟶ M :=
        { app n := TypeCat.ofHom fun b => pr n.unop.len (K.map (n.unop.const ⦋0⦌ 0).op a) b
          naturality m n θ := by
            ext b
            refine Eq.trans ?_ (hpr θ.unop _ b).symm
            exact congrArg (pr _ · _) (K.map_comp_apply (m.unop.const ⦋0⦌ 0).op θ a) }
      rw [← Category.assoc, ezHom_vertex_left R pr hpr a φ fun n θ b => by
        obtain rfl : θ = ⦋n⦌.const ⦋0⦌ 0 := SimplexCategory.eq_const_to_zero θ
        rfl, Category.assoc, chainComplexMap_augmentation]
    have h2 (a : K _⦋0⦌) : pairing ((augmentation R K ⊗ₘ augmentation R L) ≫ (λ_ _).hom) h
        (simplexChain R a) y = ((augmentation R L).f q).hom y := by
      refine (unit_left_iff _ _ (augmentation R L)).1 ?_ y
      rw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, unitHom_augmentation,
        id_whiskerRight, Category.id_comp, leftUnitor_naturality]
    suffices H : (pairing (ezHom R pr hpr ≫ augmentation R M) h).flip y =
        (pairing ((augmentation R K ⊗ₘ augmentation R L) ≫ (λ_ _).hom) h).flip y from congr($H x)
    exact chain_ext R fun a => (h1 a).trans (h2 a).symm
  · have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0
      (ModuleCat.of R R) n (by omega))
    exact Subsingleton.elim _ _

/-- The chain of the degenerate simplices of a vertex. -/
def degenerateChain (v : L _⦋0⦌) (j : ℕ) : (L.chainComplex (ModuleCat.of R R)).X j :=
  simplexChain R (L.map (SimplexCategory.const ⦋j⦌ ⦋0⦌ 0).op v)

/-- The signs of the faces of a simplex of dimension `n`. -/
theorem sum_neg_one_pow_smul {A : Type*} [AddCommGroup A] (n : ℕ) (x : A) :
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • x = if Even n then x else 0 := by
  rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range fun i => (-1 : ℤ) ^ i, neg_one_geom_sum]
  by_cases h : Even n
  · rw [if_neg (by simpa [Nat.even_add_one] using h), if_pos h, one_smul]
  · rw [if_pos (by simpa [Nat.even_add_one] using h), if_neg h, zero_smul]

/-- The boundary of a degenerate simplex of a vertex. -/
theorem d_degenerateChain (v : L _⦋0⦌) (j : ℕ) :
    ((L.chainComplex (ModuleCat.of R R)).d (j + 1) j).hom (degenerateChain R v (j + 1)) =
      if Even (j + 1) then degenerateChain R v j else 0 := by
  rw [degenerateChain, d_simplexChain, ← sum_neg_one_pow_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [SimplicialObject.δ, ← Functor.map_comp_apply]
  rfl

variable (K) in
/-- The maps that join a constant map to the augmentation. -/
def constHom (v : L _⦋0⦌) (i j : ℕ) :
    (K.chainComplex (ModuleCat.of R R)).X i ⟶ (L.chainComplex (ModuleCat.of R R)).X j :=
  ModuleCat.ofHom (chainLift R fun _ => if i + 1 = j ∧ Odd i then degenerateChain R v j else 0)

theorem constHom_simplexChain (v : L _⦋0⦌) {i : ℕ} (j : ℕ) (σ : K _⦋i⦌) :
    (constHom R K v i j).hom (simplexChain R σ) =
      if i + 1 = j ∧ Odd i then degenerateChain R v j else 0 :=
  chainLift_simplexChain R (fun _ => if i + 1 = j ∧ Odd i then degenerateChain R v j else 0) σ

/-- The augmentation followed by a chain of degree `0`, in degree `0`. -/
theorem augmentation_unitHom_f_zero (c : (L.chainComplex (ModuleCat.of R R)).X 0) :
    (augmentation R K ≫ unitHom c).f 0 =
      vertexSum R K ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R _ c) := by
  rw [HomologicalComplex.comp_f, augmentation, unitHom, HomologicalComplex.mkHomToSingle_f,
    HomologicalComplex.mkHomFromSingle_f, Category.assoc]
  exact congrArg _ (Iso.inv_hom_id_assoc _ _)

/-- The augmentation followed by a chain of degree `0`, in positive degree. -/
theorem augmentation_unitHom_f_succ (c : (L.chainComplex (ModuleCat.of R R)).X 0) (n : ℕ) :
    (augmentation R K ≫ unitHom c).f (n + 1) = 0 := by
  have : (augmentation R K).f (n + 1) = 0 :=
    (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 (ModuleCat.of R R) (n + 1)
      n.succ_ne_zero).eq_of_tgt _ _
  rw [HomologicalComplex.comp_f, this, zero_comp]

/-- The map of chains of a constant map is homotopic to the augmentation followed by the vertex. -/
def constHomotopy (v : L _⦋0⦌) :
    Homotopy (SSet.chainComplexMap (SSet.const v : K ⟶ L) (ModuleCat.of R R))
      (augmentation R K ≫ unitHom (simplexChain R v)) where
  hom := constHom R K v
  zero i j h := ModuleCat.hom_ext <| chain_ext R fun σ =>
    (constHom_simplexChain R v j σ).trans (if_neg fun h' => h h'.1)
  comm n := by
    refine ModuleCat.hom_ext (chain_ext R fun σ => ?_)
    refine (chainComplexMap_simplexChain R _ σ).trans ?_
    have hd : ((constHom R K v n (n + 1) ≫ (L.chainComplex (ModuleCat.of R R)).d (n + 1) n).hom
        (simplexChain R σ)) = if Odd n then degenerateChain R v n else 0 := by
      refine (congrArg ((L.chainComplex (ModuleCat.of R R)).d (n + 1) n).hom
        (constHom_simplexChain R v (n + 1) σ)).trans ?_
      by_cases h : Odd n
      · rw [if_pos ⟨rfl, h⟩, d_degenerateChain, if_pos h.add_one, if_pos h]
      · rw [if_neg fun h' => h h'.2, if_neg h, map_zero]
    rcases n with _ | n
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
        augmentation_unitHom_f_zero]
      refine Eq.trans ?_ (congrArg₂ (· + ·) hd.symm rfl)
      rw [if_neg (by simp), zero_add]
      refine Eq.trans ?_ (congrArg (LinearMap.toSpanSingleton R _ (simplexChain R v))
        (vertexSum_simplexChain R σ)).symm
      refine Eq.trans ?_ (one_smul R _).symm
      refine congrArg (simplexChain R) ?_
      change L.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
      rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
        augmentation_unitHom_f_succ, add_zero]
      have h1 : ((K.chainComplex (ModuleCat.of R R)).d (n + 1) n ≫ constHom R K v n (n + 1)).hom
          (simplexChain R σ) = if Even (n + 1) then degenerateChain R v (n + 1) else 0 := by
        refine (congrArg (constHom R K v n (n + 1)).hom (d_simplexChain R σ)).trans ?_
        simp only [map_sum, map_zsmul, constHom_simplexChain, true_and]
        rw [sum_neg_one_pow_smul]
        rcases n.even_or_odd with h | h
        · rw [if_neg (Nat.not_even_iff_odd.2 h.add_one), if_neg (Nat.not_even_iff_odd.2 h.add_one)]
        · rw [if_pos h]
      refine Eq.trans ?_ (congrArg₂ (· + ·) h1 hd).symm
      rcases (n + 1).even_or_odd with h | h
      · rw [if_pos h, if_neg (Nat.not_odd_iff_even.2 h), add_zero]
        rfl
      · rw [if_pos h, if_neg (Nat.not_even_iff_odd.2 h), zero_add]
        rfl

/-- The chains on a simplicial set that contracts to the vertex `v` are homotopy equivalent to the
unit complex. -/
def augmentationHomotopy {v : K _⦋0⦌} (H : SSet.Homotopy (SSet.const v) (𝟙 K)) :
    Homotopy (augmentation R K ≫ unitHom (simplexChain R v)) (𝟙 _) :=
  (constHomotopy R v).symm.trans ((H.chainComplexMap (ModuleCat.of R R)).trans
    (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))

variable {R}

/-- A homotopy, tensored with a complex. -/
def whiskerRightHomotopy {X Y : ChainComplex (ModuleCat.{u} R) ℕ} {f g : X ⟶ Y} (h : Homotopy f g)
    (Z : ChainComplex (ModuleCat.{u} R) ℕ) : Homotopy (f ▷ Z) (g ▷ Z) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 Z) (curriedTensor (ModuleCat.{u} R)) (.down ℕ)

/-- A chain map out of the tensor product with the chains on a contractible simplicial set is
determined, up to homotopy, by its restriction to the vertex. -/
def homotopyOfVertex {v : L _⦋0⦌} (H : SSet.Homotopy (SSet.const v) (𝟙 L)) (φ : K ⟶ L)
    {X Z : ChainComplex (ModuleCat.{u} R) ℕ} (e : L.chainComplex (ModuleCat.of R R) ⊗ X ⟶ Z)
    {g : X ⟶ Z} (he : unitHom (simplexChain R v) ▷ X ≫ e = (λ_ X).hom ≫ g) :
    Homotopy (SSet.chainComplexMap φ (ModuleCat.of R R) ▷ X ≫ e)
      (augmentation R K ▷ X ≫ (λ_ X).hom ≫ g) :=
  (Homotopy.ofEq (by rw [Category.comp_id])).trans <|
    ((whiskerRightHomotopy ((augmentationHomotopy R H).compLeft
      (SSet.chainComplexMap φ (ModuleCat.of R R))) X).compRight e).symm.trans <| Homotopy.ofEq <| by
        rw [← Category.assoc (SSet.chainComplexMap φ _), chainComplexMap_augmentation,
          comp_whiskerRight, Category.assoc, he]

end StatementNotions.ChainPairing

end
