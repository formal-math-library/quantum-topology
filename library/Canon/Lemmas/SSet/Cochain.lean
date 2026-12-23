import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-! # Cochains of simplicial sets with values in an abelian group

An `n`-cochain of a simplicial set `X` with values in `A` is a function on the `n`-simplices of
`X`. This file has the coboundary (the alternating sum over the faces), its square, the pullback
along a map, integration along a cylinder `X ⊗ Δ[1]` (the alternating sum over the simplices of
the prism over a simplex) with the prism identity `d ∫ + ∫ d = end₁ - end₀`, and the cone of a
cochain: the cochain of the cylinder that is the given cochain on the end `1` and zero elsewhere.
A cochain of a cylinder vanishes over the boundary of `Δ[1]` exactly when it vanishes on both
ends. Two cochains of a cylinder are combined into one cochain of the cylinder on the cylinder
(`mixCochain`), and `cylMin` deforms a cylinder onto its end `0`.
The square of the coboundary and the prism identity are read off from Mathlib's alternating face
map complex of the free simplicial abelian group and its chain homotopy of a simplicial
homotopy. -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

section Pullback

variable {A : Type u}

/-- The pullback of a cochain along a map of simplicial sets. -/
def pullCochain {X Y : SSet.{u}} (g : X ⟶ Y) {n : ℕ} (c : Y _⦋n⦌ → A) : X _⦋n⦌ → A :=
  fun x => c (g.app _ x)

/-- The pullback of a cochain along `g` is the cochain evaluated on the image under `g`. -/
@[simp]
theorem pullCochain_apply {X Y : SSet.{u}} (g : X ⟶ Y) {n : ℕ} (c : Y _⦋n⦌ → A) (x : X _⦋n⦌) :
    pullCochain g c x = c (g.app _ x) := rfl

/-- Pulling a cochain back along the identity does nothing. -/
theorem pullCochain_id {X : SSet.{u}} {n : ℕ} (c : X _⦋n⦌ → A) : pullCochain (𝟙 X) c = c := rfl

/-- Pulling a cochain back along a composite is pulling it back twice. -/
theorem pullCochain_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {n : ℕ} (c : Z _⦋n⦌ → A) :
    pullCochain (f ≫ g) c = pullCochain f (pullCochain g c) := rfl

end Pullback

variable {A : Type u} [AddCommGroup A]

/-- The coboundary of an `A`-valued cochain of a simplicial set: the alternating sum of its values
on the faces. -/
def coboundary {X : SSet.{u}} {n : ℕ} (c : X _⦋n⦌ → A) : X _⦋n + 1⦌ → A :=
  fun y => ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • c (X.δ j y)

/-- The coboundary commutes with pullback, since maps of simplicial sets commute with faces. -/
theorem coboundary_pullCochain {X Y : SSet.{u}} (g : X ⟶ Y) {n : ℕ} (c : Y _⦋n⦌ → A) :
    coboundary (pullCochain g c) = pullCochain g (coboundary c) := by
  funext y
  simp only [coboundary, pullCochain_apply, δ_naturality_apply]

/-- The coboundary as an additive map. -/
def coboundaryHom (X : SSet.{u}) (n : ℕ) : (X _⦋n⦌ → A) →+ (X _⦋n + 1⦌ → A) where
  toFun := coboundary
  map_zero' := by
    funext y
    simp [coboundary]
  map_add' c c' := by
    funext y
    simp [coboundary, Finset.sum_add_distrib]

/-- The additive map `coboundaryHom` is the coboundary. -/
@[simp]
theorem coboundaryHom_apply {X : SSet.{u}} {n : ℕ} (c : X _⦋n⦌ → A) :
    coboundaryHom X n c = coboundary c := rfl

/-- The coboundary of the zero cochain is zero. -/
theorem coboundary_zero {X : SSet.{u}} {n : ℕ} : coboundary (0 : X _⦋n⦌ → A) = 0 :=
  (coboundaryHom X n).map_zero

/-- The `k`-th simplex of the prism over a simplex `y`: its vertices are `(y₀, 0), …, (y_k, 0),
(y_k, 1), …, (y_n, 1)`. -/
def prismSimplex {X : SSet.{u}} {n : ℕ} (k : Fin (n + 1)) (y : X _⦋n⦌) :
    (X ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌ :=
  (X.σ k y, stdSimplex.objMk₁ k.succ.castSucc)

/-- A map `g` carries the `k`-th simplex of the prism over `y` to the `k`-th simplex of the prism
over `g y`. -/
theorem whiskerRight_app_prismSimplex {X Y : SSet.{u}} (g : X ⟶ Y) {n : ℕ} (k : Fin (n + 1))
    (y : X _⦋n⦌) : (g ▷ Δ[1]).app _ (prismSimplex k y) = prismSimplex k (g.app _ y) :=
  Prod.ext (σ_naturality_apply g k y) rfl

/-- Integration of a cochain of the cylinder `X ⊗ Δ[1]` along the cylinder: the alternating sum of
its values on the simplices of the prism over a simplex of `X`. -/
def prismCochain {X : SSet.{u}} {n : ℕ} (ω : (X ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌ → A) : X _⦋n⦌ → A :=
  fun y => ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • ω (prismSimplex k y)

/-- Integration along the cylinder is natural: the integral of a pullback along `g ▷ Δ[1]` is the
pullback along `g` of the integral. -/
theorem prismCochain_pullCochain {X Y : SSet.{u}} (g : X ⟶ Y) {n : ℕ}
    (ω : (Y ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌ → A) :
    prismCochain (pullCochain (g ▷ Δ[1]) ω) = pullCochain g (prismCochain ω) := by
  funext y
  simp only [prismCochain, pullCochain_apply, whiskerRight_app_prismSimplex]

/-- The integral of the zero cochain is zero. -/
theorem prismCochain_zero {X : SSet.{u}} {n : ℕ} :
    prismCochain (0 : (X ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌ → A) = 0 := by
  funext y
  simp [prismCochain]

namespace CochainAux

/-- A finite sum of maps of abelian groups is evaluated term by term. -/
theorem hom_sum_apply {M N : AddCommGrpCat.{u}} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N))
    (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, (f i) x := by
  have h := map_sum (AddCommGrpCat.homAddEquiv (M := M) (N := N)) f s
  have h2 := congrArg (fun g : M →+ N => g x) h
  simp only [AddCommGrpCat.homAddEquiv_apply, AddMonoidHom.finsetSum_apply] at h2
  exact h2

/-- The differential of the alternating face map complex of a simplicial abelian group is the
alternating sum of the faces. -/
theorem afmc_d_apply (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) (z : Y _⦋n + 1⦌) :
    ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{u}).obj Y).d (n + 1) n z =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • (Y.δ j) z := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD, hom_sum_apply]
  rfl

/-- The simplicial abelian group freely generated by a simplicial set. -/
noncomputable abbrev freeSimp (X : SSet.{u}) : SimplicialObject AddCommGrpCat.{u} :=
  ((SimplicialObject.whiskering _ _).obj AddCommGrpCat.free).obj X

/-- The complex of integral chains of a simplicial set. -/
noncomputable abbrev chainCx (X : SSet.{u}) : ChainComplex AddCommGrpCat.{u} ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{u}).obj (freeSimp X)

/-- A simplex as an integral chain. -/
noncomputable def gen {X : SSet.{u}} {n : ℕ} (y : X _⦋n⦌) : (freeSimp X) _⦋n⦌ :=
  (FreeAbelianGroup.of y : FreeAbelianGroup (X _⦋n⦌))

/-- A face of the chain of a simplex is the chain of the face. -/
theorem freeSimp_δ_gen (X : SSet.{u}) {n : ℕ} (j : Fin (n + 2)) (y : X _⦋n + 1⦌) :
    ((freeSimp X).δ j) (gen y) = gen (X.δ j y) := by
  change (AddCommGrpCat.free.map (X.δ j)) (FreeAbelianGroup.of y) = _
  rw [AddCommGrpCat.free_map_coe, FreeAbelianGroup.map_of]
  rfl

/-- The boundary of the chain of a simplex is the alternating sum of the chains of its faces. -/
theorem chainCx_d_gen (X : SSet.{u}) (n : ℕ) (y : X _⦋n + 1⦌) :
    (chainCx X).d (n + 1) n (gen y) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • gen (X.δ j y) := by
  rw [afmc_d_apply]
  simp only [freeSimp_δ_gen]

/-- The additive extension of a cochain to integral chains. -/
noncomputable def ext {X : SSet.{u}} {n : ℕ} (c : X _⦋n⦌ → A) :
    ((freeSimp X) _⦋n⦌ : AddCommGrpCat.{u}) →+ A :=
  (FreeAbelianGroup.lift c : FreeAbelianGroup (X _⦋n⦌) →+ A)

/-- The additive extension of a cochain takes the value of the cochain on the chain of a
simplex. -/
theorem ext_gen {X : SSet.{u}} {n : ℕ} (c : X _⦋n⦌ → A) (y : X _⦋n⦌) : ext c (gen y) = c y :=
  FreeAbelianGroup.lift_apply_of c y

/-- Two additive maps on integral chains that agree on the chains of the simplices are equal. -/
theorem ext_eq_of_gen {X : SSet.{u}} {n : ℕ} {B : Type*} [AddCommGroup B]
    (f g : ((freeSimp X) _⦋n⦌ : AddCommGrpCat.{u}) →+ B) (h : ∀ y, f (gen y) = g (gen y)) :
    f = g :=
  FreeAbelianGroup.lift_ext (α := X _⦋n⦌) f g h

/-- The extension of the coboundary of a cochain is the extension of the cochain after the
boundary of chains. -/
theorem ext_coboundary {X : SSet.{u}} {n : ℕ} (c : X _⦋n⦌ → A) :
    ext (coboundary c) = (ext c).comp ((chainCx X).d (n + 1) n).hom := by
  refine ext_eq_of_gen _ _ fun y => ?_
  rw [ext_gen, AddMonoidHom.comp_apply]
  erw [chainCx_d_gen]
  simp [ext_gen, coboundary]

/-- The universal homotopy between the two ends of a cylinder. -/
noncomputable def cylHomotopy (X : SSet.{u}) : SSet.Homotopy (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁ where
  h := 𝟙 _
  h₀ := Category.comp_id _
  h₁ := Category.comp_id _
  rel := by
    ext k x <;> exact x.1.2.elim

/-- The simplicial homotopy between the ends of a cylinder sends a simplex to the simplices of
the prism over it. -/
theorem cylHomotopy_h_apply (X : SSet.{u}) {n : ℕ} (k : Fin (n + 1)) (y : X _⦋n⦌) :
    ((cylHomotopy X).toSimplicialObjectHomotopy.h k) y = prismSimplex k y := by
  change (yonedaEquiv.symm y ▷ Δ[1] ≫ 𝟙 _).app _ (prodStdSimplex.nonDegenerateEquiv₁ k).1 = _
  rw [Category.comp_id]
  refine Prod.ext ?_ rfl
  exact SSet.yonedaEquiv_symm_app_objEquiv_symm y (SimplexCategory.σ k)

/-- The chain homotopy between the two ends of a cylinder. -/
noncomputable def cylChainHomotopy (X : SSet.{u}) :=
  ((cylHomotopy X).toSimplicialObjectHomotopy.whiskerRight AddCommGrpCat.free).toChainHomotopy

/-- The chain homotopy between the ends of a cylinder on the chain of a simplex: minus the
alternating sum of the chains of the simplices of the prism over it. -/
theorem cylChainHomotopy_hom_gen (X : SSet.{u}) (n : ℕ) (y : X _⦋n⦌) :
    ((cylChainHomotopy X).hom n (n + 1)) (gen y) =
      -∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • gen (prismSimplex k y) := by
  change (ConcreteCategory.hom (SimplicialObject.Homotopy.ToChainHomotopy.hom
    ((cylHomotopy X).toSimplicialObjectHomotopy.whiskerRight AddCommGrpCat.free) n (n + 1)))
      (gen y) = _
  rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
  change -((ConcreteCategory.hom (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) •
    ((cylHomotopy X).toSimplicialObjectHomotopy.whiskerRight AddCommGrpCat.free).h k)) (gen y)) = _
  rw [hom_sum_apply]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  change (-1 : ℤ) ^ (k : ℕ) • (AddCommGrpCat.free.map
    ((cylHomotopy X).toSimplicialObjectHomotopy.h k)) (FreeAbelianGroup.of y) = _
  rw [AddCommGrpCat.free_map_coe, FreeAbelianGroup.map_of, cylHomotopy_h_apply]
  rfl

/-- The extension of a cochain of the cylinder after the chain homotopy is minus the extension of
its integral along the cylinder. -/
theorem ext_comp_cylChainHomotopy_hom {X : SSet.{u}} {n : ℕ}
    (ω : (X ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌ → A) :
    (ext ω).comp ((cylChainHomotopy X).hom n (n + 1)).hom = -ext (prismCochain ω) := by
  refine ext_eq_of_gen _ _ fun y => ?_
  rw [AddMonoidHom.comp_apply]
  erw [cylChainHomotopy_hom_gen]
  simp [ext_gen, prismCochain]

end CochainAux

open CochainAux in
/-- The coboundary squares to zero. -/
theorem coboundary_coboundary {X : SSet.{u}} {n : ℕ} (c : X _⦋n⦌ → A) :
    coboundary (coboundary c) = 0 := by
  funext y
  rw [← ext_gen (coboundary (coboundary c)) y, ext_coboundary, ext_coboundary]
  have h2 := (chainCx X).d_comp_d (n + 2) (n + 1) n
  have h3 := congrArg (fun f => f (gen y)) h2
  simp only [AddMonoidHom.comp_apply]
  erw [h3]
  simp

open CochainAux in
/-- The prism identity: integration along the cylinder is a cochain homotopy between the
restrictions to the two ends. -/
theorem coboundary_prismCochain_add {X : SSet.{u}} {n : ℕ}
    (ω : (X ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌ → A) (y : X _⦋n + 1⦌) :
    coboundary (prismCochain ω) y + prismCochain (coboundary ω) y =
      ω (ι₁.app _ y) - ω (ι₀.app _ y) := by
  have hc := (cylChainHomotopy X).comm (n + 1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl)] at hc
  have h1 := congrArg (fun f => ext ω (f (gen y))) hc
  have ha : ext ω (((cylChainHomotopy X).hom n (n + 1))
      (((chainCx X).d (n + 1) n) (gen y))) = -coboundary (prismCochain ω) y := by
    have e1 := DFunLike.congr_fun (ext_comp_cylChainHomotopy_hom ω)
      (((chainCx X).d (n + 1) n) (gen y))
    have e2 := DFunLike.congr_fun (ext_coboundary (prismCochain ω)) (gen y)
    rw [AddMonoidHom.comp_apply] at e1 e2
    rw [ext_gen] at e2
    rw [e2]
    exact e1
  have hb : ext ω (((chainCx (X ⊗ Δ[1])).d (n + 2) (n + 1))
      (((cylChainHomotopy X).hom (n + 1) (n + 2)) (gen y))) =
        -prismCochain (coboundary ω) y := by
    have e1 := DFunLike.congr_fun (ext_coboundary ω)
      (((cylChainHomotopy X).hom (n + 1) (n + 2)) (gen y))
    have e2 := DFunLike.congr_fun (ext_comp_cylChainHomotopy_hom (coboundary ω)) (gen y)
    rw [AddMonoidHom.comp_apply] at e1 e2
    rw [← e1, e2]
    exact congrArg Neg.neg (ext_gen _ _)
  have h0 : ext ω ((((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat).map
      (((SimplicialObject.whiskering (Type u) AddCommGrpCat).obj AddCommGrpCat.free).map
        (ι₀ : X ⟶ X ⊗ Δ[1]))).f (n + 1)) (gen y)) = ω (ι₀.app _ y) := by
    change ext ω ((AddCommGrpCat.free.map (ι₀.app (op ⦋n + 1⦌))) (FreeAbelianGroup.of y)) = _
    rw [AddCommGrpCat.free_map_coe, FreeAbelianGroup.map_of]
    exact ext_gen ω _
  have h1' : ext ω ((((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat).map
      (((SimplicialObject.whiskering (Type u) AddCommGrpCat).obj AddCommGrpCat.free).map
        (ι₁ : X ⟶ X ⊗ Δ[1]))).f (n + 1)) (gen y)) = ω (ι₁.app _ y) := by
    change ext ω ((AddCommGrpCat.free.map (ι₁.app (op ⦋n + 1⦌))) (FreeAbelianGroup.of y)) = _
    rw [AddCommGrpCat.free_map_coe, FreeAbelianGroup.map_of]
    exact ext_gen ω _
  have h2 : ω (ι₀.app _ y) = -coboundary (prismCochain ω) y + -prismCochain (coboundary ω) y +
      ω (ι₁.app _ y) := by
    rw [← h0, ← h1', ← ha, ← hb, ← map_add, ← map_add]
    exact h1
  rw [h2]
  abel

/-- The prism identity for cochains: `d ∫ ω = ω|₁ - ω|₀ - ∫ dω`. -/
theorem coboundary_prismCochain {X : SSet.{u}} {n : ℕ}
    (ω : (X ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌ → A) :
    coboundary (prismCochain ω) =
      pullCochain ι₁ ω - pullCochain ι₀ ω - prismCochain (coboundary ω) := by
  funext y
  have h := coboundary_prismCochain_add ω y
  simp only [Pi.sub_apply, pullCochain_apply]
  rw [← h]
  abel

/-- The prism identity in degree zero: `∫ dω = ω|₁ - ω|₀`. -/
theorem prismCochain_coboundary_zero {X : SSet.{u}} (ω : (X ⊗ Δ[1] : SSet.{u}) _⦋0⦌ → A) :
    prismCochain (coboundary ω) = pullCochain ι₁ ω - pullCochain ι₀ ω := by
  funext y
  have h0 : (X ⊗ Δ[1] : SSet.{u}).δ 0 (prismSimplex 0 y) = ι₁.app _ y := by
    refine Prod.ext (δ_comp_σ_self_apply (S := X) 0 y) ?_
    refine stdSimplex.ext _ _ fun i => ?_
    fin_cases i
    rfl
  have h1 : (X ⊗ Δ[1] : SSet.{u}).δ 1 (prismSimplex 0 y) = ι₀.app _ y := by
    refine Prod.ext (δ_comp_σ_succ_apply (S := X) 0 y) ?_
    refine stdSimplex.ext _ _ fun i => ?_
    fin_cases i
    rfl
  change ∑ k : Fin 1, (-1 : ℤ) ^ (k : ℕ) • (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) •
    ω ((X ⊗ Δ[1] : SSet.{u}).δ j (prismSimplex k y))) = ω (ι₁.app _ y) - ω (ι₀.app _ y)
  rw [Fin.sum_univ_one, Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg]

section Cone

/-- The cone of a cochain: the cochain of the cylinder `X ⊗ Δ[1]` that is the given cochain on
the end `1` and zero on every simplex that does not lie in that end. -/
def coneCochain {X : SSet.{u}} {n : ℕ} (e : X _⦋n⦌ → A) : (X ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → A :=
  fun p => if ∀ i, p.2 i = 1 then e p.1 else 0

/-- The cone of a cochain restricts to the cochain on the end `1`. -/
theorem pullCochain_ι₁_coneCochain {X : SSet.{u}} {n : ℕ} (e : X _⦋n⦌ → A) :
    pullCochain ι₁ (coneCochain e) = e := by
  funext x
  simp [coneCochain]

/-- The cone of a cochain vanishes on the end `0`. -/
theorem pullCochain_ι₀_coneCochain {X : SSet.{u}} {n : ℕ} (e : X _⦋n⦌ → A) :
    pullCochain ι₀ (coneCochain e) = 0 := by
  funext x
  simp [coneCochain]

/-- The cone is natural: the pullback of a cone along `g ▷ Δ[1]` is the cone of the pullback
along `g`. -/
theorem pullCochain_whiskerRight_coneCochain {X Y : SSet.{u}} (g : X ⟶ Y) {n : ℕ}
    (e : Y _⦋n⦌ → A) :
    pullCochain (g ▷ Δ[1]) (coneCochain e) = coneCochain (pullCochain g e) := rfl

/-- The cone of the zero cochain is zero. -/
theorem coneCochain_zero {X : SSet.{u}} {n : ℕ} : coneCochain (0 : X _⦋n⦌ → A) = 0 := by
  funext p
  simp [coneCochain]

/-- The integral of the cone of a cochain of positive degree vanishes: no simplex of a prism lies
in the end `1`. -/
theorem prismCochain_coneCochain {X : SSet.{u}} {n : ℕ} (e : X _⦋n + 1⦌ → A) :
    prismCochain (coneCochain e) = 0 := by
  funext y
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : ¬ ∀ i, (prismSimplex k y).2 i = 1 := fun h => by
    have h0 := h 0
    rw [show (prismSimplex k y).2 = stdSimplex.objMk₁ k.succ.castSucc from rfl,
      stdSimplex.objMk₁_of_castSucc_lt _ _ (by simp)] at h0
    exact absurd h0 (by decide)
  simp [coneCochain, h]

/-- Integrating the coboundary of the cone of a cochain along the cylinder gives the cochain
back. -/
theorem prismCochain_coboundary_coneCochain {X : SSet.{u}} {n : ℕ} (e : X _⦋n⦌ → A) :
    prismCochain (coboundary (coneCochain e)) = e := by
  cases n with
  | zero =>
    rw [prismCochain_coboundary_zero, pullCochain_ι₁_coneCochain, pullCochain_ι₀_coneCochain,
      sub_zero]
  | succ n =>
    have h := coboundary_prismCochain (coneCochain e)
    rw [prismCochain_coneCochain, coboundary_zero, pullCochain_ι₁_coneCochain,
      pullCochain_ι₀_coneCochain, sub_zero] at h
    exact (sub_eq_zero.1 h.symm).symm

end Cone

section Ends

omit [AddCommGroup A]

variable [Zero A]

/-- The pullback of the zero cochain is zero. -/
theorem pullCochain_zero {X Y : SSet.{u}} (g : X ⟶ Y) {n : ℕ} :
    pullCochain g (0 : Y _⦋n⦌ → A) = 0 := rfl

/-- A cochain of a cylinder vanishes on the simplices over the boundary of `Δ[1]` exactly when it
vanishes on both ends. -/
theorem pullCochain_whiskerLeft_boundary_eq_zero_iff {Y : SSet.{u}} {n : ℕ}
    (c : (Y ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → A) :
    pullCochain (Y ◁ (∂Δ[1]).ι) c = 0 ↔ pullCochain ι₀ c = 0 ∧ pullCochain ι₁ c = 0 := by
  constructor
  · intro h
    refine ⟨funext fun y => ?_, funext fun y => ?_⟩
    · have hmem : (ι₀.app _ y).2 ∈ (∂Δ[1]).obj _ :=
        (mem_boundary_iff_notMem_range _).2 ⟨1, by
          rintro ⟨i, hi⟩
          exact absurd ((ι₀_app_snd_apply y i).symm.trans hi) (by decide)⟩
      exact congrFun h (y, ⟨_, hmem⟩)
    · have hmem : (ι₁.app _ y).2 ∈ (∂Δ[1]).obj _ :=
        (mem_boundary_iff_notMem_range _).2 ⟨0, by
          rintro ⟨i, hi⟩
          exact absurd ((ι₁_app_snd_apply y i).symm.trans hi) (by decide)⟩
      exact congrFun h (y, ⟨_, hmem⟩)
  · rintro ⟨h₀, h₁⟩
    funext p
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range p.2.1).1 p.2.2
    have key : ∀ i, p.2.1 i ≠ j := fun i hi => hj ⟨i, hi⟩
    fin_cases j
    · have e : (Y ◁ (∂Δ[1]).ι).app _ p = ι₁.app _ p.1 :=
        Prod.ext rfl (stdSimplex.ext _ _ fun i => by
          refine Eq.trans ?_ (ι₁_app_snd_apply p.1 i).symm
          have := key i
          change p.2.1 i = 1
          generalize p.2.1 i = v at this ⊢
          fin_cases v
          · exact absurd rfl this
          · rfl)
      exact (congrArg c e).trans (congrFun h₁ p.1)
    · have e : (Y ◁ (∂Δ[1]).ι).app _ p = ι₀.app _ p.1 :=
        Prod.ext rfl (stdSimplex.ext _ _ fun i => by
          refine Eq.trans ?_ (ι₀_app_snd_apply p.1 i).symm
          have := key i
          change p.2.1 i = 0
          generalize p.2.1 i = v at this ⊢
          fin_cases v
          · rfl
          · exact absurd rfl this)
      exact (congrArg c e).trans (congrFun h₀ p.1)

end Ends

section Mix

omit [AddCommGroup A]

/-- Two cochains of a cylinder `Y ⊗ Δ[1]` as one cochain of the cylinder on the cylinder: the
first on the simplices over the end `1` of the inner cylinder, the second elsewhere. -/
def mixCochain {Y : SSet.{u}} {n : ℕ} (a b : (Y ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → A) :
    ((Y ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → A :=
  fun p => if ∀ i, p.1.2 i = 1 then a (p.1.1, p.2) else b (p.1.1, p.2)

/-- Over the end `1` of the inner cylinder, `mixCochain a b` is `a`. -/
theorem pullCochain_ι₁_whiskerRight_mixCochain {Y : SSet.{u}} {n : ℕ}
    (a b : (Y ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → A) :
    pullCochain ((ι₁ : Y ⟶ Y ⊗ Δ[1]) ▷ Δ[1]) (mixCochain a b) = a := by
  funext p
  change (if ∀ i, (ι₁.app _ p.1).2 i = 1 then a ((ι₁.app _ p.1).1, p.2)
    else b ((ι₁.app _ p.1).1, p.2)) = a p
  simp
  rfl

/-- Over the end `0` of the inner cylinder, `mixCochain a b` is `b`. -/
theorem pullCochain_ι₀_whiskerRight_mixCochain {Y : SSet.{u}} {n : ℕ}
    (a b : (Y ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → A) :
    pullCochain ((ι₀ : Y ⟶ Y ⊗ Δ[1]) ▷ Δ[1]) (mixCochain a b) = b := by
  funext p
  change (if ∀ i, (ι₀.app _ p.1).2 i = 1 then a ((ι₀.app _ p.1).1, p.2)
    else b ((ι₀.app _ p.1).1, p.2)) = b p
  simp
  rfl

/-- If `a` and `b` vanish on the end `0`, then `mixCochain a b` vanishes on the end `0` of the
outer cylinder. -/
theorem pullCochain_ι₀_mixCochain {Y : SSet.{u}} {n : ℕ} [Zero A]
    (a b : (Y ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → A) (ha : pullCochain ι₀ a = 0)
    (hb : pullCochain ι₀ b = 0) : pullCochain ι₀ (mixCochain a b) = 0 := by
  funext p
  have ha' := congrFun ha p.1
  have hb' := congrFun hb p.1
  simp only [pullCochain_apply, Pi.zero_apply] at ha' hb'
  simp only [pullCochain_apply, mixCochain, Pi.zero_apply]
  split_ifs
  · exact ha'
  · exact hb'

/-- If `a` and `b` both restrict to `ρ` on the end `1`, then `mixCochain a b` restricts on the end
`1` of the outer cylinder to the pullback of `ρ` along the projection. -/
theorem pullCochain_ι₁_mixCochain {Y : SSet.{u}} {n : ℕ}
    (a b : (Y ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → A) (ρ : Y _⦋n⦌ → A) (ha : pullCochain ι₁ a = ρ)
    (hb : pullCochain ι₁ b = ρ) :
    pullCochain ι₁ (mixCochain a b) = pullCochain (fst Y Δ[1]) ρ := by
  funext p
  have ha' := congrFun ha p.1
  have hb' := congrFun hb p.1
  simp only [pullCochain_apply] at ha' hb'
  simp only [pullCochain_apply, mixCochain]
  split_ifs
  · exact ha'
  · exact hb'

/-- The pointwise minimum of two simplices of `Δ[1]`. -/
def stdSimplex.minOne {m : SimplexCategoryᵒᵖ} (s t : (Δ[1] : SSet.{u}).obj m) :
    (Δ[1] : SSet.{u}).obj m :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => min ((stdSimplex.objEquiv s).toOrderHom i) ((stdSimplex.objEquiv t).toOrderHom i),
      fun _ _ h => min_le_min ((stdSimplex.objEquiv s).toOrderHom.monotone h)
        ((stdSimplex.objEquiv t).toOrderHom.monotone h)⟩)

/-- The deformation of the cylinder `Y ⊗ Δ[1]` onto its end `0`: `((y, s), t) ↦ (y, min s t)`. -/
def cylMin (Y : SSet.{u}) : (Y ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y ⊗ Δ[1] where
  app m := TypeCat.ofHom fun p => (p.1.1, stdSimplex.minOne p.1.2 p.2)
  naturality m m' θ := by
    ext p
    rfl

/-- On the end `1` of the outer cylinder the deformation `cylMin` is the identity. -/
theorem ι₁_cylMin (Y : SSet.{u}) : ι₁ ≫ cylMin Y = 𝟙 (Y ⊗ Δ[1]) := by
  ext m p
  · rfl
  · induction m using Opposite.rec with | _ m => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    ext i
    change ((min (p.2 i) (1 : Fin 2) : Fin 2) : ℕ) = ((p.2 i : Fin 2) : ℕ)
    exact congrArg Fin.val (min_eq_left (p.2 i).le_last)

/-- On the end `0` of the outer cylinder the deformation `cylMin` is the projection onto the end
`0` of the cylinder. -/
theorem ι₀_cylMin (Y : SSet.{u}) : ι₀ ≫ cylMin Y = fst Y Δ[1] ≫ ι₀ := by
  ext m p
  · rfl
  · induction m using Opposite.rec with | _ m => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    ext i
    change ((min (p.2 i) (0 : Fin 2) : Fin 2) : ℕ) = ((0 : Fin 2) : ℕ)
    simp

/-- Over the end `1` of the inner cylinder the deformation `cylMin` is the identity. -/
theorem ι₁_whiskerRight_cylMin (Y : SSet.{u}) :
    (ι₁ : Y ⟶ Y ⊗ Δ[1]) ▷ Δ[1] ≫ cylMin Y = 𝟙 (Y ⊗ Δ[1]) := by
  ext m p
  · rfl
  · induction m using Opposite.rec with | _ m => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    ext i
    change ((min (1 : Fin 2) (p.2 i) : Fin 2) : ℕ) = ((p.2 i : Fin 2) : ℕ)
    exact congrArg Fin.val (min_eq_right (p.2 i).le_last)

/-- Over the end `0` of the inner cylinder the deformation `cylMin` is the projection onto the end
`0` of the cylinder. -/
theorem ι₀_whiskerRight_cylMin (Y : SSet.{u}) :
    (ι₀ : Y ⟶ Y ⊗ Δ[1]) ▷ Δ[1] ≫ cylMin Y = fst Y Δ[1] ≫ ι₀ := by
  ext m p
  · rfl
  · induction m using Opposite.rec with | _ m => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    ext i
    change ((min (0 : Fin 2) (p.2 i) : Fin 2) : ℕ) = ((0 : Fin 2) : ℕ)
    simp

end Mix

end SSet
