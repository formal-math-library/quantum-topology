/-
Central objects of Vec_G^ω from their matrices at lines.
-/
import Canon.Lemmas.TwistedQuantumDouble.CenterLineMat

/-!
# Central objects from matrices at lines

Degrees on a finite set and matrices `N g` which move degrees by conjugation, are the identity
at `g = 1` and multiply with the scalar `θ` of the product of `D^ω G` are the matrices at lines
of a central object of `Vec_G^ω`, for a normalized 3-cocycle `ω`
(`TwistedQuantumDouble.centerOfLineMat`).
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology
open TensorCat TensorCat.VecG TensorCat.DrinfeldCenter

noncomputable section

namespace TwistedQuantumDouble

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Matrices on a basis with degrees which behave as the matrices at lines of a central
object. -/
structure LineMatData (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The degree of a basis vector. -/
  deg : ι → G
  /-- The matrix at a line. -/
  N : G → Matrix ι ι k
  /-- The matrices move degrees by conjugation. -/
  eq_zero : ∀ g i j, deg i * g ≠ g * deg j → N g i j = 0
  /-- The matrix at the unit line is the identity. -/
  map_one : N 1 = 1
  /-- The matrices multiply with the scalar of the product of `D^ω G`. -/
  mul_apply : ∀ g h i j, (N g * N h) i j = (theta (tripleFun ω) (deg i) g h : k) * N (g * h) i j

variable {ω} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace LineMatData

variable (d : LineMatData ω ι)

/-- The inverse of the matrix at a line. -/
def inv (g : G) : Matrix ι ι k :=
  d.N g⁻¹ * Matrix.diagonal fun j => (((theta (tripleFun ω) (d.deg j) g g⁻¹)⁻¹ : kˣ) : k)

/-- The inverse moves degrees the other way. -/
theorem inv_eq_zero {g : G} {i j : ι} (h : g * d.deg i ≠ d.deg j * g) : d.inv g i j = 0 := by
  rw [inv, Matrix.mul_diagonal]
  refine mul_eq_zero_of_left (d.eq_zero _ _ _ fun e => h ?_) _
  rw [mul_inv_eq_iff_eq_mul, eq_comm] at e
  rw [← e]
  group

/-- The inverse is a right inverse. -/
theorem mul_inv (g : G) : d.N g * d.inv g = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [inv, ← Matrix.mul_assoc, Matrix.mul_diagonal, d.mul_apply, mul_inv_cancel, d.map_one]
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq, mul_one, Units.mul_inv]
  · rw [Matrix.one_apply_ne h, mul_zero, zero_mul]

/-- The inverse is a left inverse. -/
theorem inv_mul (g : G) : d.inv g * d.N g = 1 :=
  mul_eq_one_comm.1 (d.mul_inv g)

/-- The hexagon at two lines. -/
theorem hexagon (g h : G) (i a j : ι) (hia : d.N g i a ≠ 0) (haj : d.N h a j ≠ 0) :
    ((theta (tripleFun ω) (d.deg i) g h)⁻¹ : kˣ) =
      (ω.1 (d.deg i) g h)⁻¹ * ω.1 g (d.deg a) h * (ω.1 g h (d.deg j))⁻¹ := by
  have hg := not_imp_comm.1 (d.eq_zero g i a) hia
  have hh := not_imp_comm.1 (d.eq_zero h a j) haj
  have ha : g⁻¹ * d.deg i * g = d.deg a := by rw [mul_assoc, hg]; group
  have hj : (g * h)⁻¹ * d.deg i * (g * h) = d.deg j := by
    rw [show (g * h)⁻¹ * d.deg i * (g * h) = h⁻¹ * (g⁻¹ * d.deg i * g) * h by group, ha,
      mul_assoc, hh]
    group
  simp only [theta, tripleFun, ha, hj]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The underlying object. -/
abbrev obj : VecG k ω :=
  Obj.of k ω ι d.deg

/-- The entries of the exchange with an object. -/
def exchangeMat (U : VecG k ω) : Matrix (ι × U.ι) (U.ι × ι) k :=
  Matrix.of fun p q => if p.2 = q.1 then d.N (U.deg p.2) p.1 q.2 else 0

/-- The entries of the inverse exchange. -/
def exchangeInvMat (U : VecG k ω) : Matrix (U.ι × ι) (ι × U.ι) k :=
  Matrix.of fun q p => if q.1 = p.2 then d.inv (U.deg q.1) q.2 p.1 else 0

/-- The exchange with an object. -/
def exchange (U : VecG k ω) : d.obj ⊗ U ≅ U ⊗ d.obj where
  hom := ofMat (d.exchangeMat U) (by
    rintro ⟨i, u⟩ ⟨u', j⟩ h
    simp only [exchangeMat, Matrix.of_apply]
    split_ifs with hu
    · subst hu
      exact d.eq_zero _ _ _ h
    · rfl)
  inv := ofMat (d.exchangeInvMat U) (by
    rintro ⟨u, a⟩ ⟨i, u'⟩ h
    simp only [exchangeInvMat, Matrix.of_apply]
    split_ifs with hu
    · subst hu
      exact d.inv_eq_zero h
    · rfl)
  hom_inv_id := hom_ext fun p q => by
    obtain ⟨i, u⟩ := p
    obtain ⟨j, w⟩ := q
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (mat_id_apply _ _ _).symm
    simp only [mat_ofMat, exchangeMat, exchangeInvMat, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases huw : u = w
    · subst huw
      simp only [if_true]
      rw [← Matrix.mul_apply, d.mul_inv, Matrix.one_apply]
      by_cases hij : i = j
      · rw [if_pos hij]
        exact (if_pos (congrArg (Prod.mk · u) hij)).symm
      · rw [if_neg hij]
        exact (if_neg fun h => hij (congrArg Prod.fst h)).symm
    · refine Eq.trans ?_ (if_neg fun h => huw (congrArg Prod.snd h)).symm
      simp [huw]
  inv_hom_id := hom_ext fun q p => by
    obtain ⟨w, j⟩ := q
    obtain ⟨u, i⟩ := p
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (mat_id_apply _ _ _).symm
    simp only [mat_ofMat, exchangeMat, exchangeInvMat, Matrix.of_apply]
    by_cases huw : w = u
    · subst huw
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Matrix.mul_apply, d.inv_mul, Matrix.one_apply]
      by_cases hij : j = i
      · rw [if_pos hij]
        exact (if_pos (congrArg (Prod.mk w) hij)).symm
      · rw [if_neg hij]
        exact (if_neg fun h => hij (congrArg Prod.snd h)).symm
    · refine Eq.trans ?_ (if_neg fun h => huw (congrArg Prod.fst h)).symm
      simp [huw]

/-- The entries of the exchange. -/
theorem mat_exchange (U : VecG k ω) (i : ι) (u u' : U.ι) (j : ι) :
    mat (d.exchange U).hom (i, u) (u', j) = if u = u' then d.N (U.deg u) i j else 0 :=
  rfl

/-- The half-braiding. -/
def halfBraiding : HalfBraiding d.obj where
  β := d.exchange
  monoidal U U' := hom_ext fun p q => by
    obtain ⟨i, u, u'⟩ := p
    obtain ⟨⟨w, w'⟩, j⟩ := q
    refine (d.mat_exchange (U ⊗ U') i (u, u') (w, w') j).trans ?_
    refine Eq.trans ?_ (mat_associator_inv_comp _ _ _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ * ·) (mat_comp_tensor₃_apply U d.obj U' _ _ _ _).symm)
    have h1 : ∀ (a : U.ι) (b : ι) (c : U'.ι),
        mat ((d.exchange U).hom ▷ U') ((i, u), u') ((a, b), c) *
          mat ((α_ U d.obj U').hom ≫ U ◁ (d.exchange U').hom ≫
            (α_ U U' d.obj).inv) ((a, b), c) ((w, w'), j) =
        (if u' = c then 1 else 0) * (if u = a then d.N (U.deg u) i b else 0) *
          ((ω.1 (U.deg a) (d.deg b) (U'.deg c) : k) * ((if a = w then 1 else 0) *
            (if c = w' then d.N (U'.deg c) b j else 0) *
            (((ω.1 (U.deg w) (U'.deg w') (d.deg j))⁻¹ : kˣ) : k))) := by
      intro a b c
      refine congrArg₂ (· * ·) ?_ ?_
      · exact ((mat_whiskerRight_apply (d.exchange U).hom U' (i, u) (a, b) u' c).trans
          (congrArg (· * _) (d.mat_exchange U i u a b))).trans (mul_comm _ _)
      · refine (mat_associator_hom_comp _ _ _ _ _ _).trans (congrArg (_ * ·) ?_)
        refine (mat_comp_associator_inv _ _ _ _ _ _).trans (congrArg (· * _) ?_)
        exact (mat_whiskerLeft_apply U (d.exchange U').hom a w (b, c) (w', j)).trans
          (congrArg (_ * ·) (d.mat_exchange U' b c w' j))
    simp only [h1]
    by_cases hw : u = w
    swap
    · refine (if_neg fun h => hw (congrArg Prod.fst h)).trans ?_
      simp [hw]
    subst hw
    by_cases hw' : u' = w'
    swap
    · refine (if_neg fun h => hw' (congrArg Prod.snd h)).trans ?_
      simp [hw']
    subst hw'
    refine (if_pos rfl).trans ?_
    change d.N (U.deg u * U'.deg u') i j = _
    refine (Units.inv_mul_cancel_left (theta (tripleFun ω) (d.deg i) (U.deg u) (U'.deg u'))
      _).symm.trans ?_
    rw [← d.mul_apply, Matrix.mul_apply]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm (γ := U.ι)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_eq_single u (fun a ha => by simp [ha]),
      Fintype.sum_eq_single u' (fun c hc => by simp [hc])]
    simp only [if_true]
    change _ = (((ω.1 (d.deg i) (U.deg u) (U'.deg u'))⁻¹ : kˣ) : k) * _
    by_cases hb : d.N (U.deg u) i b = 0
    · simp [hb]
    by_cases hj : d.N (U'.deg u') b j = 0
    · simp [hj]
    rw [d.hexagon _ _ i b j hb hj]
    push_cast
    ring
  naturality {U U'} f := hom_ext fun p q => by
    obtain ⟨i, u⟩ := p
    obtain ⟨u', j⟩ := q
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (mat_comp_tensor_apply _ _ _ _ _ _).symm
    simp only [mat_whiskerLeft_apply, mat_whiskerRight_apply, mat_exchange]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hd : U.deg u = U'.deg u'
    · rw [hd, mul_comm]
    · rw [mat_eq_zero f hd, zero_mul, mul_zero]

end LineMatData

/-- The central object of matrices at lines. -/
def centerOfLineMat (d : LineMatData ω ι) : DrinfeldCenter (VecG k ω) :=
  DrinfeldCenter.mk d.obj d.halfBraiding

/-- The matrices at lines of `centerOfLineMat`. -/
theorem centerLineMat_centerOfLineMat (d : LineMatData ω ι) (g : G) (i j : ι) :
    centerLineMat (centerOfLineMat d) g i j = d.N g i j :=
  (d.mat_exchange (single k ω g) i PUnit.unit PUnit.unit j).trans (if_pos rfl)

end TwistedQuantumDouble
