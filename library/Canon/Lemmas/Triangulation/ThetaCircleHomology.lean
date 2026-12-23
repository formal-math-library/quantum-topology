/-
The twisted homology of the theta graph times the circle and its bases from the three tori.
-/
import Canon.Lemmas.Torsion.HomologyCertificate
import Canon.Lemmas.Triangulation.ThetaCircleSurface

/-!
# Homology bases of the theta graph times the circle

For the representation onto the four group, followed by a homomorphism with the values of the
adjoint representation on the half turns, the circuit and the fundamental cycle of each torus,
with the axis parallel over it, give bases of the homology in degrees one and two.

* `ThetaCircle.exists_basis_two`: the cycles of the tori give a basis in degree two.
-/

noncomputable section

open CategoryTheory Matrix Set
open scoped MatrixGroups unitInterval

namespace ThetaCircle

local instance (d : ℕ) : Fintype (triangulation.Simplex d) :=
  TriangulationB.Simplex.instFintype triangulation d

variable (ρ : FundamentalGroup Space base →* GL (Fin 3) ℂ)
  (γ : ∀ x, Path.Homotopic.Quotient base x)

/-- The differential of the twisted complex is the boundary matrix. -/
theorem twisted_d (n : ℕ) (x : triangulation.Simplex (n + 1) × Fin 3 → ℂ) :
    ((triangulation.twistedChainComplex ρ γ).d (n + 1) n).hom x =
      triangulation.twistedBoundary ρ γ n *ᵥ x := by
  unfold TriangulationB.twistedChainComplex
  simp only [ChainComplex.of_d]
  rfl

/-- An integral matrix and a complex vector. -/
def castMulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  (M.map (Int.cast : ℤ → ℂ)).mulVecLin

theorem castMulVec_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℂ) (i : Fin m) :
    castMulVec M x i = ∑ j, (M i j : ℂ) * x j :=
  rfl

theorem castMulVec_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ℂ) : castMulVec (A * B) x = castMulVec A (castMulVec B x) := by
  rw [castMulVec, show (A * B).map (Int.cast : ℤ → ℂ) = A.map Int.cast * B.map Int.cast from
    Matrix.map_mul (f := Int.castRingHom ℂ), Matrix.mulVecLin_mul]
  rfl

/-- The pairing of an integral covector with a complex vector. -/
def castDot {n : ℕ} (k : Fin n → ℤ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  ∑ j, (k j : ℂ) • LinearMap.proj j

theorem castDot_apply {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℂ) :
    castDot k x = ∑ j, (k j : ℂ) * x j := by
  simp [castDot]

/-- A matrix that is twice a projection, applied to a vector. -/
theorem castMulVec_projection {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {z k : Fin n → ℤ}
    (h : ∀ i j, M i j = 2 * ((if i = j then 1 else 0) - z i * k j)) (x : Fin n → ℂ) :
    castMulVec M x = (2 : ℂ) • (x - castDot k x • fun i => (z i : ℂ)) := by
  funext i
  simp only [castMulVec_apply, castDot_apply, h, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.sum_mul, mul_sub]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

variable {φ : Fin 12 → Fin 3 → ℂˣ}

/-- The coordinates along the axes, as a linear map on chains. -/
def coordMap (φ : Fin 12 → Fin 3 → ℂˣ) {n N : ℕ} (cell : Fin N → triangulation.Simplex n) :
    (triangulation.twistedChainComplex ρ γ).X n →ₗ[ℂ] (Fin 3 → Fin N → ℂ) where
  toFun x := coord φ cell x
  map_add' x y := by
    funext c i
    show coord φ cell (fun q => (x : triangulation.Simplex n × Fin 3 → ℂ) q +
      (y : triangulation.Simplex n × Fin 3 → ℂ) q) c i = _
    simp only [coord, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext c i
    show coord φ cell (fun q => r * (x : triangulation.Simplex n × Fin 3 → ℂ) q) c i = _
    simp only [coord, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

/-- The chain with given coordinates, in the twisted complex. -/
def chainAt (φ : Fin 12 → Fin 3 → ℂˣ) {n N : ℕ} (cell : Fin N → triangulation.Simplex n)
    (y : Fin 3 → Fin N → ℂ) : (triangulation.twistedChainComplex ρ γ).X n :=
  chainOf φ cell y

theorem coordMap_injective (φ : Fin 12 → Fin 3 → ℂˣ) {n N : ℕ} {cell : Fin N → triangulation.Simplex n}
    (hcell : Function.Surjective cell) : Function.Injective (coordMap ρ γ φ cell) :=
  fun _ _ h => coord_injective φ hcell h

variable (hφ : ∀ v, φ v * φ v = 1)

include hφ

theorem coordMap_chainOf {n N : ℕ} {cell : Fin N → triangulation.Simplex n}
    (hcell : Function.Injective cell) (y : Fin 3 → Fin N → ℂ) :
    coordMap ρ γ φ cell (chainAt ρ γ φ cell y) = y :=
  coord_chainOf φ hφ hcell y

/-- A basis of homology from integral cycles and covectors along the axes. -/
theorem exists_basis_of_certificate {n N M : ℕ} {cell : Fin N → triangulation.Simplex (n + 1)}
    (hcell : Function.Bijective cell) {high : Fin M → triangulation.Simplex (n + 2)}
    (hhigh : Function.Injective high) (z k : Fin 3 → Fin N → ℤ)
    (D : Fin 3 → Matrix (Fin N) (Fin M) ℤ) (L : Fin 3 → Matrix (Fin M) (Fin N) ℤ)
    (hD : ∀ x c, coordMap ρ γ φ cell (((triangulation.twistedChainComplex ρ γ).d (n + 2) (n + 1)).hom
      x) c = castMulVec (D c) (coordMap ρ γ φ high x c))
    (hz : ∀ c, ((triangulation.twistedChainComplex ρ γ).d (n + 1) n).hom
      (chainAt ρ γ φ cell fun d i => if d = c then (z c i : ℂ) else 0) = 0)
    (hkz : ∀ c, ∑ i, k c i * z c i = 1) (hkD : ∀ c j, Matrix.vecMul (k c) (D c) j = 0)
    (hgen : ∀ y : (triangulation.twistedChainComplex ρ γ).cycles (n + 1), ∀ c,
      let Y := coordMap ρ γ φ cell (((triangulation.twistedChainComplex ρ γ).iCycles (n + 1)).hom y) c
      castMulVec (D c * L c) Y = (2 : ℂ) • (Y - castDot (k c) Y • fun i => (z c i : ℂ))) :
    ∃ (Z : Fin 3 → (triangulation.twistedChainComplex ρ γ).cycles (n + 1))
      (h : Module.Basis (Fin 3) ℂ ((triangulation.twistedChainComplex ρ γ).homology (n + 1))),
      ∀ c, ((triangulation.twistedChainComplex ρ γ).iCycles (n + 1)).hom (Z c) =
          chainAt ρ γ φ cell (fun d i => if d = c then (z c i : ℂ) else 0) ∧
        ((triangulation.twistedChainComplex ρ γ).homologyπ (n + 1)).hom (Z c) = h c := by
  choose Z hZ using fun c => Torsion.exists_cycle_of_d_eq_zero _ n _ (hz c)
  let ψ : Fin 3 → (triangulation.twistedChainComplex ρ γ).X (n + 1) →ₗ[ℂ] ℂ := fun c =>
    castDot (k c) ∘ₗ LinearMap.proj c ∘ₗ coordMap ρ γ φ cell
  have hcoord : ∀ c, coordMap ρ γ φ cell
      (((triangulation.twistedChainComplex ρ γ).iCycles (n + 1)).hom (Z c)) =
        fun d i => if d = c then (z c i : ℂ) else 0 := fun c => by
    rw [hZ]
    exact coordMap_chainOf ρ γ hφ hcell.1 _
  obtain ⟨h, hh⟩ := Torsion.exists_basis_homology _ (n + 1) Z ψ (fun c x => by
      show castDot (k c) (coordMap ρ γ φ cell _ c) = 0
      rw [hD, castDot_apply]
      simp only [castMulVec_apply, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul]
      have h := congrArg (Int.cast : ℤ → ℂ) (hkD c j)
      simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero] at h
      rw [h, zero_mul])
    (fun c d => by
      show castDot (k c) (coordMap ρ γ φ cell _ c) = _
      rw [hcoord, castDot_apply]
      rcases eq_or_ne c d with rfl | hd
      · have h := congrArg (Int.cast : ℤ → ℂ) (hkz c)
        simpa using h
      · simp [hd]) fun y => by
    refine ⟨chainAt ρ γ φ high fun c => (2 : ℂ)⁻¹ • castMulVec (L c) (coordMap ρ γ φ cell
      (((triangulation.twistedChainComplex ρ γ).iCycles (n + 1)).hom y) c), ?_⟩
    refine coordMap_injective ρ γ φ hcell.2 ?_
    funext c
    refine (hD _ c).trans ?_
    rw [coordMap_chainOf ρ γ hφ hhigh, map_smul, ← castMulVec_mul, hgen y c, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul, map_sub, map_sum]
    funext i
    simp only [map_smul, hcoord, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  exact ⟨Z, h, fun c => ⟨hZ c, (hh c).symm⟩⟩

variable (hρ : ∀ v w : Fin 12, {v, w} ∈ triangulation.complex.faces →
    ∃ s : Fin 3 → ℂˣ, (ρ (triangulation.edgeLoop γ v w) : Matrix (Fin 3) (Fin 3) ℂ) = spectral s ∧
      ∀ c, (s c : ℂ) = φ v c * φ w c * Certificate.edgeSign c v w)

include hρ

theorem coord_d_zero (x : (triangulation.twistedChainComplex ρ γ).X 1) (c : Fin 3) :
    coordMap ρ γ φ vertexCell (((triangulation.twistedChainComplex ρ γ).d 1 0).hom x) c =
      castMulVec (Certificate.edgeBoundary c) (coordMap ρ γ φ edgeCell x c) := by
  funext i
  show coord φ vertexCell _ c i = _
  rw [twisted_d ρ γ 0 x, castMulVec_apply]
  refine (coord_twistedBoundary φ hφ hρ bijective_edgeCell x c i).trans ?_
  exact Finset.sum_congr rfl fun j _ => by rw [Certificate.edgeBoundary_eq]; rfl

theorem coord_d_one (x : (triangulation.twistedChainComplex ρ γ).X 2) (c : Fin 3) :
    coordMap ρ γ φ edgeCell (((triangulation.twistedChainComplex ρ γ).d 2 1).hom x) c =
      castMulVec (Certificate.triangleBoundary c) (coordMap ρ γ φ triangleCell x c) := by
  funext i
  show coord φ edgeCell _ c i = _
  rw [twisted_d ρ γ 1 x, castMulVec_apply]
  refine (coord_twistedBoundary φ hφ hρ bijective_triangleCell x c i).trans ?_
  exact Finset.sum_congr rfl fun j _ => by rw [Certificate.triangleBoundary_eq]; rfl

theorem subsingleton_homology_zero :
    Subsingleton ((triangulation.twistedChainComplex ρ γ).homology 0) := by
  refine Torsion.subsingleton_homology _ 0 fun y => ?_
  set x := ((triangulation.twistedChainComplex ρ γ).iCycles 0).hom y
  refine ⟨chainAt ρ γ φ edgeCell fun c => (2 : ℂ)⁻¹ •
    castMulVec (Certificate.vertexSection c) (coordMap ρ γ φ vertexCell x c), ?_⟩
  refine coordMap_injective ρ γ φ bijective_vertexCell.2 ?_
  funext c
  refine (coord_d_zero ρ γ hφ hρ _ c).trans ?_
  rw [coordMap_chainOf ρ γ hφ bijective_edgeCell.1, map_smul,
    ← castMulVec_mul]
  funext i
  simp [castMulVec_apply, Certificate.edgeBoundary_section]

/-- The cycles of the circuits give a basis in degree one. -/
theorem exists_basis_one :
    ∃ (z : Fin 3 → (triangulation.twistedChainComplex ρ γ).cycles 1)
      (h : Module.Basis (Fin 3) ℂ ((triangulation.twistedChainComplex ρ γ).homology 1)),
      ∀ c, ((triangulation.twistedChainComplex ρ γ).iCycles 1).hom (z c) =
          chainAt ρ γ φ edgeCell (fun d i => if d = c then (Certificate.loopCycle c i : ℂ) else 0) ∧
        ((triangulation.twistedChainComplex ρ γ).homologyπ 1).hom (z c) = h c := by
  refine exists_basis_of_certificate ρ γ hφ (n := 0) bijective_edgeCell bijective_triangleCell.1
    Certificate.loopCycle Certificate.loopCoordinate Certificate.triangleBoundary
    Certificate.edgeSection (coord_d_one ρ γ hφ hρ) (fun c => ?_)
    (fun c => (Certificate.cycle_identities c).2.2.2.1)
    (fun c => (Certificate.cycle_identities c).2.2.1) fun y c => ?_
  · refine coordMap_injective ρ γ φ bijective_vertexCell.2 ?_
    funext d i
    rw [map_zero]
    refine (congrFun (coord_d_zero ρ γ hφ hρ _ d) i).trans ?_
    rw [coordMap_chainOf ρ γ hφ bijective_edgeCell.1, castMulVec_apply]
    rcases eq_or_ne d c with rfl | hd
    · have h := congrArg (Int.cast : ℤ → ℂ) ((Certificate.cycle_identities d).1 i)
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero] at h
      simp [h]
    · simp [hd]
  · intro Y
    have hR : castMulVec (Certificate.vertexSection c * Certificate.edgeBoundary c) Y = 0 := by
      rw [castMulVec_mul, ← coord_d_zero ρ γ hφ hρ, Torsion.d_iCycles_apply, map_zero]
      simp
    rw [← zero_add (castMulVec (_ * _) Y), ← hR, ← LinearMap.add_apply]
    rw [show castMulVec (Certificate.vertexSection c * Certificate.edgeBoundary c) +
        castMulVec (Certificate.triangleBoundary c * Certificate.edgeSection c) =
          castMulVec (Certificate.vertexSection c * Certificate.edgeBoundary c +
            Certificate.triangleBoundary c * Certificate.edgeSection c) from by
      refine LinearMap.ext fun x => funext fun i => ?_
      simp [castMulVec_apply, add_mul, Finset.sum_add_distrib]]
    exact castMulVec_projection (Certificate.edge_identity c) Y

/-- The cycles of the tori give a basis in degree two. -/
theorem exists_basis_two :
    ∃ (z : Fin 3 → (triangulation.twistedChainComplex ρ γ).cycles 2)
      (h : Module.Basis (Fin 3) ℂ ((triangulation.twistedChainComplex ρ γ).homology 2)),
      ∀ c, ((triangulation.twistedChainComplex ρ γ).iCycles 2).hom (z c) =
          chainAt ρ γ φ triangleCell
            (fun d i => if d = c then (Certificate.torusCycle c i : ℂ) else 0) ∧
        ((triangulation.twistedChainComplex ρ γ).homologyπ 2).hom (z c) = h c := by
  have hempty : IsEmpty (triangulation.Simplex 3) := isEmpty_simplex le_rfl
  refine exists_basis_of_certificate ρ γ hφ (n := 1) (M := 0)
    (high := fun j => j.elim0) bijective_triangleCell
    (fun j => j.elim0) Certificate.torusCycle Certificate.torusCoordinate (fun _ => 0) (fun _ => 0)
    (fun x c => ?_) (fun c => ?_) (fun c => (Certificate.cycle_identities c).2.2.2.2)
    (fun c j => j.elim0) fun y c => ?_
  · rw [show x = 0 from funext fun q => hempty.elim q.1]
    funext i
    simp [castMulVec_apply]
  · refine coordMap_injective ρ γ φ bijective_edgeCell.2 ?_
    funext d i
    rw [map_zero]
    refine (congrFun (coord_d_one ρ γ hφ hρ _ d) i).trans ?_
    rw [coordMap_chainOf ρ γ hφ bijective_triangleCell.1, castMulVec_apply]
    rcases eq_or_ne d c with rfl | hd
    · have h := congrArg (Int.cast : ℤ → ℂ) ((Certificate.cycle_identities d).2.1 i)
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero] at h
      simp [h]
    · simp [hd]
  · intro Y
    have hR : castMulVec (Certificate.edgeSection c * Certificate.triangleBoundary c) Y = 0 := by
      rw [castMulVec_mul, ← coord_d_one ρ γ hφ hρ, Torsion.d_iCycles_apply, map_zero]
      simp
    rw [← castMulVec_projection (Certificate.triangle_identity c) Y, hR, castMulVec_mul]
    funext i
    simp [castMulVec_apply]

omit hφ hρ in
theorem subsingleton_homology_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton ((triangulation.twistedChainComplex ρ γ).homology n) := by
  have := isEmpty_simplex hn
  refine Torsion.subsingleton_homology _ n fun y => ⟨0, ?_⟩
  rw [map_zero]
  exact funext fun q => this.elim q.1

end ThetaCircle

end
