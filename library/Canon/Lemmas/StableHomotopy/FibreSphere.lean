import Canon.Lemmas.StableHomotopy.ActMap
import Canon.Lemmas.StableHomotopy.SpherePinch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The fibre sphere of a trivial bundle and its class

For the Thom spectrum of the trivial bundles `ℝ^{q+m}` over the orbit spaces of
`P × V_{m+1}(ℝ^{q+m})`, a model of `Σᵐ (P/Γ)₊`, the fibre of the bundle over a point of the base
gives a loop of the Thom space, the fibre sphere, and so a class in `π_m` of the spectrum: the
class of the sphere `Sᵐ = Σᵐ S⁰` included by the point.

The fibre spheres over two points of the base that are joined by a path are homotopic loops, and
the fibre sphere over a point does not depend on the representative of the point. For the Thom
spectrum over `EΓ × {±1} × V_{m+1}(ℝ^{q+m})` modulo `Γ`, the involution takes the fibre sphere
over the sheet `1` to that over the sheet `-1`, which is the fibre sphere over the sheet `1` and
another frame when `Γ` has an element of sign `-1`. When that element acts on the frames by the
reflection of the first vector, the two frames are joined by the path that turns the first vector
through a further coordinate of `ℝ^q`, and the points of `EΓ` by a path, as `EΓ` is contractible.
So the class of the fibre sphere is fixed by the involution.

## Main definitions

* `StiefelThom.fibreLoop ρ p B hB h`: the fibre sphere over the point `[p, B]`, as a loop.
* `StiefelThom.fibreClass ρ p`: the class of the fibre sphere over `p` and the standard frame.

## Main results

* `StiefelThom.homotopyGroupMap_actMap_fibreClass`: the involution fixes the class of the fibre
  sphere.
-/

open Matrix CategoryTheory
open scoped unitInterval

namespace StiefelThom

section Definitions

variable {Γ : Type} [Group Γ] {P : Type} [MulAction Γ P] {q m N : ℕ}

/-- The standard frame of `m + 1` vectors of `ℝ^{q+m}` through the `i`-th coordinate of `ℝ^q`:
its first vector is the `i`-th coordinate vector of `ℝ^q` and the others are the coordinate
vectors of `ℝ^m`, in their order. -/
def standardFrame (i : Fin q) : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun r c => Fin.cases (Sum.elim (fun a => if a = i then 1 else 0) (fun _ => 0) r)
    (fun j => Sum.elim (fun _ => 0) (fun b => if b = j then 1 else 0) r) c

/-- The standard frame through the `i`-th coordinate of `ℝ^q` is orthonormal. -/
theorem transpose_standardFrame_mul_standardFrame (i : Fin q) :
    (standardFrame i : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ)ᵀ *
      (standardFrame i : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ) = 1 := by
  ext c c'
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  induction c using Fin.cases with
  | zero =>
    induction c' using Fin.cases with
    | zero => simp [standardFrame]
    | succ j' => simp [standardFrame, (Fin.succ_ne_zero j').symm]
  | succ j =>
    induction c' using Fin.cases with
    | zero => simp [standardFrame, Fin.succ_ne_zero j]
    | succ j' =>
      by_cases h : j = j'
      · subst h
        simp [standardFrame]
      · simp [standardFrame, h, Ne.symm h]

/-- The vector of the unit ball of `ℝ^{q+m}` that the `N`-fold suspension assigns to a point `u`
of the cube `I^N`, `N = q + m`: the vector of the point `Disc.ofCube` of the disc `D^N`, which
is made from `u` by the formula `(t, u) ↦ (√(1 - s²) v(u), s)` with `s = 2 t - 1` of the structure
maps, with its coordinates read as those of `ℝ^q` followed by those of `ℝ^m`. The boundary of the
cube goes to the unit sphere and its interior bijectively to the open ball. -/
noncomputable def cubeVector (h : q + m = N) (u : Fin N → I) : Fin q ⊕ Fin m → ℝ :=
  fun r => (Disc.ofCube () false N u).1.2.2 (Sum.inl (Fin.cast h (finSumFinEquiv r)))

/-- The squared length of the vector `cubeVector h u` is that of the vector of the point
`Disc.ofCube` of the disc `D^N` made from `u`. -/
theorem cubeVector_dotProduct (h : q + m = N) (u : Fin N → I) :
    cubeVector h u ⬝ᵥ cubeVector h u =
      (Disc.ofCube () false N u).1.2.2 ⬝ᵥ (Disc.ofCube () false N u).1.2.2 :=
  Equiv.sum_comp ((finSumFinEquiv.trans (finCongr h)).trans (Equiv.sumEmpty (Fin N) (Fin 0)).symm)
    fun j => (Disc.ofCube () false N u).1.2.2 j * (Disc.ofCube () false N u).1.2.2 j

/-- The vector assigned to a point of the cube lies in the unit ball. -/
theorem cubeVector_dotProduct_le (h : q + m = N) (u : Fin N → I) :
    cubeVector h u ⬝ᵥ cubeVector h u ≤ 1 :=
  (cubeVector_dotProduct h u).trans_le (Disc.ofCube () false N u).2.2.2

/-- The vector assigned to a point of the boundary of the cube lies on the unit sphere. -/
theorem cubeVector_dotProduct_of_mem_boundary (h : q + m = N) {u : Fin N → I}
    (hu : u ∈ Cube.boundary (Fin N)) : cubeVector h u ⬝ᵥ cubeVector h u = 1 :=
  (cubeVector_dotProduct h u).trans ((Disc.ofCube_dotProduct_eq_one_iff () false N u).2 hu)

/-- The vector `cubeVector h u` depends continuously on the point `u` of the cube. -/
theorem continuous_cubeVector (h : q + m = N) :
    Continuous (cubeVector h : (Fin N → I) → Fin q ⊕ Fin m → ℝ) :=
  continuous_pi fun _ => (continuous_apply _).comp ((continuous_snd.comp continuous_snd).comp
    (continuous_subtype_val.comp (Disc.continuous_ofCube () false N)))

variable [TopologicalSpace P]

/-- The fibre sphere of the trivial bundle `ℝ^{q+m}` over the point `[p, B]` of the orbit space of
`P × V_{m+1}(ℝ^{q+m})`, as a loop `I^N → Thom(X_q; ℝ^{q+m})` with `N = q + m`: a point `u` of the
cube goes to the class of `(p, B, w)`, where `w = cubeVector u` is the vector of the unit ball
that the `N`-fold suspension assigns to `u`. The interior of the cube goes bijectively to the open
disc over `[p, B]`, and its boundary to the base point. -/
noncomputable def fibreLoop (ρ : Γ →* orthogonalGroup (Fin (m + 1)) ℝ) (p : P)
    (B : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ) (hB : Bᵀ * B = 1) (h : q + m = N) :
    GenLoop (Fin N) ((spectrum ρ P false m).space q) ((spectrum ρ P false m).base q) :=
  ⟨⟨fun u => Space.mk ρ ⟨(p, B, cubeVector h u), hB, fun hc => absurd hc Bool.false_ne_true,
      cubeVector_dotProduct_le h u⟩,
    (continuous_quotient_mk'.comp continuous_inl).comp (Continuous.subtype_mk
      (continuous_const.prodMk (continuous_const.prodMk (continuous_cubeVector h))) _)⟩,
    fun _ hu => Space.mk_eq_base (cubeVector_dotProduct_of_mem_boundary h hu)⟩

/-- The class in `π_m` of the Thom spectrum of the trivial bundles `ℝ^{q+m}` over the orbit
spaces of `P × V_{m+1}(ℝ^{q+m})`, a model of `Σᵐ (P/Γ)₊`, of the fibre sphere over the point of
the base given by `p` and the standard frames: the class of the loop `fibreLoop` over `p` and the
standard frame through the first coordinate, on the first space that enters the colimit defining
`π_m`. It is the class of the `m`-sphere `Sᵐ = Σᵐ S⁰` included by a point of `P/Γ`. -/
noncomputable def fibreClass (ρ : Γ →* orthogonalGroup (Fin (m + 1)) ℝ) (p : P) :
    (spectrum ρ P false m).homotopyGroup m :=
  (spectrum ρ P false m).homotopyGroupOf m 0
    (Quotient.mk _ (fibreLoop ρ p (standardFrame ⟨0, by omega⟩)
      (transpose_standardFrame_mul_standardFrame _) (by omega)))

end Definitions

section Invariance

variable {q m N : ℕ}

/-- The frame of `m + 1` vectors of `ℝ^{q+m}` whose first vector is the vector `c` of `ℝ^q` and
whose other vectors are the coordinate vectors of `ℝ^m`. -/
def frameOf (c : Fin q → ℝ) : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun r col => Fin.cases (Sum.elim c (fun _ => 0) r)
    (fun l => Sum.elim (fun _ => 0) (fun b => if b = l then 1 else 0) r) col

/-- The frame `frameOf c` is orthonormal when the vector `c` of `ℝ^q` has length one. -/
theorem transpose_frameOf_mul_frameOf {c : Fin q → ℝ} (hc : c ⬝ᵥ c = 1) :
    (frameOf c : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ)ᵀ *
      (frameOf c : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero =>
      have : ∑ x : Fin q, c x * c x = 1 := hc
      simp [frameOf, this]
    | succ j' => simp [frameOf, (Fin.succ_ne_zero j').symm]
  | succ j =>
    induction b using Fin.cases with
    | zero => simp [frameOf, Fin.succ_ne_zero j]
    | succ j' =>
      by_cases h : j = j'
      · subst h
        simp [frameOf]
      · simp [frameOf, h, Ne.symm h]

/-- The standard frame through the `i`-th coordinate of `ℝ^q` is the frame `frameOf` of the `i`-th
coordinate vector. -/
theorem standardFrame_eq_frameOf (i : Fin q) :
    (standardFrame i : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ) = frameOf (Pi.single i 1) := by
  ext r col
  induction col using Fin.cases with
  | zero =>
    rcases r with a | b
    · simp [standardFrame, frameOf, Pi.single_apply]
    · rfl
  | succ l => rfl

/-- The frame `frameOf c` depends continuously on the vector `c`. -/
theorem continuous_frameOf :
    Continuous (frameOf : (Fin q → ℝ) → Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ) := by
  refine continuous_matrix fun r col => ?_
  induction col using Fin.cases with
  | zero =>
    rcases r with a | b
    · exact continuous_apply a
    · exact continuous_const
  | succ l =>
    rcases r with a | b <;> exact continuous_const

/-- Negating the first vector of a frame is the multiplication by the reflection
`diag(-1, 1, …, 1)`. -/
theorem frameOf_mul_diagonal (c : Fin q → ℝ) :
    (frameOf c : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ) *
        (Matrix.diagonal (Fin.cons (-1) fun _ => 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      frameOf (-c) := by
  ext r col
  rw [Matrix.mul_diagonal]
  induction col using Fin.cases with
  | zero =>
    rcases r with a | b
    · simp [frameOf]
    · simp [frameOf]
  | succ l => simp [frameOf]

/-- The vector `cos(πt) e_i + sin(πt) e_j` of `ℝ^q`, which turns `e_i` into `-e_i`. -/
noncomputable def turnVector (i j : Fin q) (t : ℝ) : Fin q → ℝ :=
  Real.cos (Real.pi * t) • Pi.single i 1 + Real.sin (Real.pi * t) • Pi.single j 1

/-- At the time `0` the vector `turnVector i j` is the coordinate vector `e_i`. -/
theorem turnVector_zero (i j : Fin q) : turnVector i j 0 = Pi.single i 1 := by
  simp [turnVector]

/-- At the time `1` the vector `turnVector i j` is `-e_i`. -/
theorem turnVector_one (i j : Fin q) : turnVector i j 1 = -Pi.single i 1 := by
  simp [turnVector]

/-- For `i ≠ j` the vector `turnVector i j t` has length one at every time `t`. -/
theorem turnVector_dotProduct {i j : Fin q} (hij : i ≠ j) (t : ℝ) :
    turnVector i j t ⬝ᵥ turnVector i j t = 1 := by
  simp only [turnVector, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    single_dotProduct, Pi.single_apply, smul_eq_mul, if_true, hij, Ne.symm hij, if_false,
    mul_zero, add_zero, zero_add, mul_one]
  nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t)]

/-- The vector `turnVector i j t` depends continuously on the time `t`. -/
theorem continuous_turnVector (i j : Fin q) : Continuous (turnVector i j) := by
  unfold turnVector
  fun_prop

variable {Γ : Type} [Group Γ] {P : Type} [MulAction Γ P] [TopologicalSpace P]
  (ρ : Γ →* orthogonalGroup (Fin (m + 1)) ℝ)

/-- The fibre spheres over two points of `P × V_{m+1}(ℝ^{q+m})` that are joined by a path are
homotopic loops of the Thom space. -/
theorem fibreLoop_homotopic {p p' : P} (pp : Path p p')
    (A : I → Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ) (hAc : Continuous A)
    (hA : ∀ t, (A t)ᵀ * A t = 1) {B B' : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ}
    (h0 : A 0 = B) (h1 : A 1 = B') (hB : Bᵀ * B = 1) (hB' : B'ᵀ * B' = 1) (h : q + m = N) :
    GenLoop.Homotopic (fibreLoop ρ p B hB h) (fibreLoop ρ p' B' hB' h) := by
  subst h0 h1
  exact ⟨{
    toFun := fun tu => Space.mk ρ ⟨(pp tu.1, A tu.1,
        cubeVector h tu.2),
      hA tu.1, fun hc => absurd hc Bool.false_ne_true, cubeVector_dotProduct_le h tu.2⟩
    continuous_toFun := (continuous_quotient_mk'.comp continuous_inl).comp
      (Continuous.subtype_mk ((pp.continuous.comp continuous_fst).prodMk
        ((hAc.comp continuous_fst).prodMk ((continuous_cubeVector h).comp continuous_snd))) _)
    map_zero_left := fun u => congrArg (Space.mk ρ) (Subtype.ext (Prod.ext pp.source rfl))
    map_one_left := fun u => congrArg (Space.mk ρ) (Subtype.ext (Prod.ext pp.target rfl))
    prop' := fun t u hu => (Space.mk_eq_base (cubeVector_dotProduct_of_mem_boundary h hu)).trans
        ((fibreLoop ρ p (A 0) hB h).2 u hu).symm }⟩

/-- The fibre sphere over a point of the base does not depend on the representative of the
point in `P × V_{m+1}(ℝ^{q+m})`. -/
theorem fibreLoop_smul (γ : Γ) (p : P) (B : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ)
    (hB : Bᵀ * B = 1)
    (hB' : (B * (ρ γ⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))ᵀ *
      (B * (ρ γ⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) = 1) (h : q + m = N) :
    fibreLoop ρ (γ • p) (B * (ρ γ⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) hB' h =
      fibreLoop ρ p B hB h :=
  GenLoop.ext _ _ fun u => Space.mk_smul γ
    (⟨(p, B, cubeVector h u),
      hB, fun hc => absurd hc Bool.false_ne_true, cubeVector_dotProduct_le h u⟩ :
      Disc P false q m (m + 1))

section Reflection

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ε : Γ →* ℤˣ)
  (ρ : Γ →* orthogonalGroup (Fin (m + 1)) ℝ)

/-- The action of an element `g` of `{±1}` takes the fibre sphere over `((e, s), B)` to the fibre
sphere over `((e, g s), B)`. -/
theorem mapLoop_actMap_fibreLoop (g : ℤˣ) (p : ReflectionJoin ε (MonoidHom.id Γ))
    (B : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ) (hB : Bᵀ * B = 1) (h : q + m = N) :
    ((reflectionSpectrum ε ρ (MonoidHom.id Γ) false m).actMap g).mapLoop q
        (fibreLoop (P := ReflectionJoin ε (MonoidHom.id Γ)) ρ p B hB h) =
      fibreLoop (P := ReflectionJoin ε (MonoidHom.id Γ)) ρ
        (ReflectionJoin.translate ε (MonoidHom.id Γ) g p) B hB h :=
  GenLoop.ext _ _ fun _ => rfl

/-- The class of the fibre sphere over a point of the sheet `1` is fixed by the involution, when
some element of the group has sign `-1` and acts on the frames by the reflection of the first
vector: the fibre sphere over the sheet `-1` is the fibre sphere over the sheet `1` and the frame
with the first vector negated, which a path of frames joins to the standard frame. -/
theorem homotopyGroupMap_actMap_fibreClass (γ₀ : Γ) (hε : ε γ₀ = -1)
    (hρ : (ρ γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      Matrix.diagonal (Fin.cons (-1) fun _ => 1))
    (e₀ : MilnorJoin.Point Γ) :
    SequentialSpectrum.Hom.homotopyGroupMap
        ((reflectionSpectrum ε ρ (MonoidHom.id Γ) false m).actMap (-1)) m
        (fibreClass (P := ReflectionJoin ε (MonoidHom.id Γ)) ρ (e₀, 1)) =
      fibreClass (P := ReflectionJoin ε (MonoidHom.id Γ)) ρ (e₀, 1) := by
  have hij : (⟨0, by omega⟩ : Fin ((-(m : ℤ)).toNat + 2 + 0)) ≠ ⟨1, by omega⟩ := by
    simp
  have hinv : (ρ γ₀⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      Matrix.diagonal (Fin.cons (-1) fun _ => 1) := by
    rw [map_inv, Matrix.UnitaryGroup.inv_val, hρ, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose]
    rfl
  have hp : γ₀ • ReflectionJoin.translate ε (MonoidHom.id Γ) (-1)
      ((e₀, 1) : ReflectionJoin ε (MonoidHom.id Γ)) =
        ((γ₀ • e₀, 1) : ReflectionJoin ε (MonoidHom.id Γ)) := by
    refine Prod.ext rfl ?_
    change ε γ₀ * (-1 * 1) = 1
    rw [hε]
    rfl
  have hB' : ((standardFrame ⟨0, by omega⟩ :
        Matrix (Fin ((-(m : ℤ)).toNat + 2 + 0) ⊕ Fin m) (Fin (m + 1)) ℝ) *
        (ρ γ₀⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))ᵀ *
      ((standardFrame ⟨0, by omega⟩ :
        Matrix (Fin ((-(m : ℤ)).toNat + 2 + 0) ⊕ Fin m) (Fin (m + 1)) ℝ) *
        (ρ γ₀⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) = 1 := by
    rw [hinv, standardFrame_eq_frameOf, frameOf_mul_diagonal]
    exact transpose_frameOf_mul_frameOf (by simp)
  have e3 : GenLoop.Homotopic
      (fibreLoop (P := ReflectionJoin ε (MonoidHom.id Γ)) ρ
        (γ₀ • ReflectionJoin.translate ε (MonoidHom.id Γ) (-1) (e₀, 1))
        (standardFrame ⟨0, by omega⟩ * (ρ γ₀⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) hB'
        (by omega : (-(m : ℤ)).toNat + 2 + 0 + m = (m : ℤ).toNat + 2 + 0))
      (fibreLoop (P := ReflectionJoin ε (MonoidHom.id Γ)) ρ (e₀, 1) (standardFrame ⟨0, by omega⟩)
        (transpose_standardFrame_mul_standardFrame _) (by omega)) := by
    refine fibreLoop_homotopic (P := ReflectionJoin ε (MonoidHom.id Γ)) ρ
      (((PathConnectedSpace.somePath (γ₀ • e₀) e₀).prod (Path.refl (1 : ℤˣ))).cast hp rfl)
      (fun t => frameOf (turnVector ⟨0, by omega⟩ ⟨1, by omega⟩ (1 - (t : ℝ))))
      (continuous_frameOf.comp ((continuous_turnVector _ _).comp
        (continuous_const.sub continuous_subtype_val)))
      (fun t => transpose_frameOf_mul_frameOf (turnVector_dotProduct hij _)) ?_ ?_ _ _ _
    · rw [hinv, standardFrame_eq_frameOf, frameOf_mul_diagonal]
      simp [turnVector_one]
    · rw [standardFrame_eq_frameOf]
      simp [turnVector_zero]
  unfold fibreClass
  refine (SequentialSpectrum.Hom.homotopyGroupMap_of _ _ _ _).trans
    (congrArg _ (Quotient.sound ?_))
  exact (congrArg (fun l => GenLoop.Homotopic l _)
    ((mapLoop_actMap_fibreLoop ε ρ (-1) (e₀, 1) _ _ _).trans
      (fibreLoop_smul ρ γ₀ _ _ (transpose_standardFrame_mul_standardFrame _) hB' _).symm)).mpr e3

end Reflection

end Invariance

end StiefelThom
