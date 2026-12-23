import Canon.AlgebraicGeometry.Group.Reductive.WeylGroup
import Canon.AlgebraicGeometry.Group.Reductive.WeylGroup.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open CategoryTheory Opposite

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.Reductive.WeylGroup

open _root_.AlgebraicGeometry.AffineGroupScheme
open _root_.AlgebraicGeometry.AffineGroupScheme.WeylGroupExample

/-- The idempotents of `R`: the `R`-points of the constant group scheme `(ℤ/2)_ℚ`. -/
@[ext] structure Idem (R : Type) [CommRing R] : Type where
  /-- The idempotent. -/
  val : R
  isIdempotentElem : IsIdempotentElem val

theorem isIdempotentElem_add_sub {R : Type} [CommRing R] {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : IsIdempotentElem (e + f - 2 * e * f) := by
  unfold IsIdempotentElem at *
  linear_combination (1 - 4 * f + 4 * f ^ 2) * he + hf

instance (R : Type) [CommRing R] : Group (Idem R) where
  mul e f := ⟨e.1 + f.1 - 2 * e.1 * f.1, isIdempotentElem_add_sub e.2 f.2⟩
  one := ⟨0, IsIdempotentElem.zero⟩
  inv e := e
  mul_assoc a b c := Idem.ext (by
    show a.1 + b.1 - 2 * a.1 * b.1 + c.1 - 2 * (a.1 + b.1 - 2 * a.1 * b.1) * c.1 =
      a.1 + (b.1 + c.1 - 2 * b.1 * c.1) - 2 * a.1 * (b.1 + c.1 - 2 * b.1 * c.1)
    ring)
  one_mul a := Idem.ext (by show 0 + a.1 - 2 * 0 * a.1 = a.1; ring)
  mul_one a := Idem.ext (by show a.1 + 0 - 2 * a.1 * 0 = a.1; ring)
  inv_mul_cancel a := Idem.ext (by
    show a.1 + a.1 - 2 * a.1 * a.1 = 0
    have h : a.1 * a.1 = a.1 := a.2
    linear_combination (-2) * h)

@[simp] theorem Idem.val_mul {R : Type} [CommRing R] (e f : Idem R) :
    (e * f).val = e.val + f.val - 2 * e.val * f.val := rfl

@[simp] theorem Idem.val_one {R : Type} [CommRing R] : (1 : Idem R).val = 0 := rfl

/-- The map on idempotents induced by a ring map. -/
def Idem.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : Idem R →* Idem S where
  toFun e := ⟨f e.1, e.2.map f⟩
  map_one' := Idem.ext (map_zero f)
  map_mul' e e' := Idem.ext (by
    change f (e * e').val = f e.val + f e'.val - 2 * f e.val * f e'.val
    simp [map_ofNat f 2])

/-- The constant group scheme `(ℤ/2)_ℚ`, `R ↦ {idempotents of R}`: the Weyl group scheme of the
diagonal torus of `GL_2`. -/
def weylZ2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Idem R)
  map f := GrpCat.ofHom (Idem.map f.hom.toRingHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `ℚ`-algebra map `ℚ × ℚ → R`, `(a, b) ↦ a e + b (1 - e)`, of an idempotent `e`. -/
def idemAlgHom {R : Type} [CommRing R] [Algebra ℚ R] (e : R) (he : IsIdempotentElem e) :
    ℚ × ℚ →ₐ[ℚ] R where
  toFun p := algebraMap ℚ R p.1 * e + algebraMap ℚ R p.2 * (1 - e)
  map_one' := by simp
  map_mul' p p' := by
    have h : e * e = e := he
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    linear_combination -(algebraMap ℚ R p.1 * algebraMap ℚ R p'.1 -
      algebraMap ℚ R p.1 * algebraMap ℚ R p'.2 - algebraMap ℚ R p.2 * algebraMap ℚ R p'.1 +
      algebraMap ℚ R p.2 * algebraMap ℚ R p'.2) * h
  map_zero' := by simp
  map_add' p p' := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  commutes' a := by
    change algebraMap ℚ R a * e + algebraMap ℚ R a * (1 - e) = algebraMap ℚ R a
    ring

/-- `ℚ × ℚ` corepresents the idempotents: `φ ↦ φ(1, 0)`. -/
def weylZ2CorepresentableBy :
    (weylZ2 ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ (ℚ × ℚ)) where
  homEquiv {R} :=
    { toFun φ := (⟨φ.hom (1, 0), by
        change φ.hom (1, 0) * φ.hom (1, 0) = φ.hom (1, 0)
        rw [← map_mul]; simp⟩ : Idem R)
      invFun e := CommAlgCat.ofHom (idemAlgHom (R := R) e.1 e.2)
      left_inv φ := by
        ext p
        have hp : p = algebraMap ℚ (ℚ × ℚ) p.1 * (1, 0) +
            algebraMap ℚ (ℚ × ℚ) p.2 * (1 - (1, 0)) := by
          ext <;> simp
        change algebraMap ℚ R p.1 * φ.hom (1, 0) + algebraMap ℚ R p.2 * (1 - φ.hom (1, 0)) = φ.hom p
        conv_rhs => rw [hp]
        rw [map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, map_sub, map_one]
      right_inv e := Idem.ext (by
        change algebraMap ℚ R 1 * e.1 + algebraMap ℚ R 0 * (1 - e.1) = e.1
        simp) }
  homEquiv_comp _ _ := rfl

/-- `φ(g) = g₁₀ (g⁻¹)₀₁`: for `g` in the normaliser of the diagonal torus, the idempotent cutting
out the locus where `g` is anti-diagonal. -/
def phi {R : Type} [CommRing R] (g : GL (Fin 2) R) : R := g 1 0 * g⁻¹ 0 1

theorem gl2_rels {R : Type} [CommRing R] (g : GL (Fin 2) R) :
    g 0 0 * g⁻¹ 0 0 + g 0 1 * g⁻¹ 1 0 = 1 ∧ g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 ∧
    g 1 0 * g⁻¹ 0 0 + g 1 1 * g⁻¹ 1 0 = 0 ∧ g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 ∧
    g⁻¹ 0 0 * g 0 0 + g⁻¹ 0 1 * g 1 0 = 1 ∧ g⁻¹ 0 0 * g 0 1 + g⁻¹ 0 1 * g 1 1 = 0 ∧
    g⁻¹ 1 0 * g 0 0 + g⁻¹ 1 1 * g 1 0 = 0 ∧ g⁻¹ 1 0 * g 0 1 + g⁻¹ 1 1 * g 1 1 = 1 := by
  have h1 := g.mul_inv
  have h2 := g.inv_mul
  have e := fun i j => congrFun (congrFun h1 i) j
  have e' := fun i j => congrFun (congrFun h2 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e e'
  exact ⟨by simpa using e 0 0, by simpa using e 0 1, by simpa using e 1 0, by simpa using e 1 1,
    by simpa using e' 0 0, by simpa using e' 0 1, by simpa using e' 1 0, by simpa using e' 1 1⟩

/-- The unit `2` of a `ℚ`-algebra. -/
def twoUnit (R : Type) [CommRing R] [Algebra ℚ R] : Rˣ :=
  Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 2 two_ne_zero)

theorem rels_of_mem {R : CommAlgCat.{0} ℚ} {g : GL (Fin 2) R}
    (hg : g ∈ normalizerPoints diagTorus R) : g 0 0 * g⁻¹ 0 1 = 0 ∧ g 1 0 * g⁻¹ 0 0 = 0 := by
  have h1 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg R) (𝟙 R)
  rw [Subgroup.mem_comap, CategoryTheory.Functor.map_id] at h1
  change g ∈ Subgroup.normalizer _ at h1
  have hd : diagHom R ![twoUnit R, 1] ∈ (diagTorus.app R).hom.range := ⟨![twoUnit R, 1], rfl⟩
  obtain ⟨t, ht⟩ := (Subgroup.mem_normalizer_iff.mp h1 _).mp hd
  change diagHom R t = g * diagHom R ![twoUnit R, 1] * g⁻¹ at ht
  have e01 := congrArg (fun x : GL (Fin 2) R => x 0 1) ht
  have e10 := congrArg (fun x : GL (Fin 2) R => x 1 0) ht
  simp [-Matrix.coe_units_inv, coe_diagHom, Matrix.mul_apply, Fin.sum_univ_two, twoUnit] at e01 e10
  have z01 : (diagHom R t : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
    show (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) R) _ _ = 0
    exact Matrix.diagonal_apply_ne _ (by decide)
  have z10 : (diagHom R t : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
    show (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) R) _ _ = 0
    exact Matrix.diagonal_apply_ne _ (by decide)
  rw [z01, map_ofNat] at e01
  rw [z10, map_ofNat] at e10
  obtain ⟨-, r01, r10, -⟩ := gl2_rels g
  exact ⟨by linear_combination -e01 - r01, by linear_combination -e10 - r10⟩

theorem phi_idem {R : CommAlgCat.{0} ℚ} {g : GL (Fin 2) R}
    (hg : g ∈ normalizerPoints diagTorus R) : IsIdempotentElem (phi g) := by
  obtain ⟨-, n2⟩ := rels_of_mem hg
  obtain ⟨-, -, -, -, hg00, -, -, -⟩ := gl2_rels g
  change g 1 0 * g⁻¹ 0 1 * (g 1 0 * g⁻¹ 0 1) = g 1 0 * g⁻¹ 0 1
  linear_combination (g 1 0 * g⁻¹ 0 1) * hg00 - (g⁻¹ 0 1 * g 0 0) * n2

theorem phi_mul {R : CommAlgCat.{0} ℚ} {g g' : GL (Fin 2) R}
    (_hg : g ∈ normalizerPoints diagTorus R) (hg' : g' ∈ normalizerPoints diagTorus R) :
    phi (g * g') = phi g + phi g' - 2 * phi g * phi g' := by
  obtain ⟨n'1, n'2⟩ := rels_of_mem hg'
  obtain ⟨-, -, -, gh11, -, -, -, -⟩ := gl2_rels g
  obtain ⟨-, -, -, -, hg'00, -, -, -⟩ := gl2_rels g'
  unfold phi
  rw [mul_inv_rev]
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (g 1 0 * g⁻¹ 0 1) * hg'00 + (g 1 0 * g⁻¹ 1 1) * n'1 +
    (g 1 1 * g⁻¹ 0 1) * n'2 + (g' 1 0 * g'⁻¹ 0 1) * gh11

/-- The quotient map `q_R : N(R) → W(R)`, `g ↦ g₁₀ (g⁻¹)₀₁`. -/
def weylQ (R : CommAlgCat.{0} ℚ) : normalizerPoints diagTorus R →* weylZ2.obj R where
  toFun n := (⟨phi (n : GL (Fin 2) R), phi_idem n.2⟩ : Idem R)
  map_one' := Idem.ext (by
    change (1 : GL (Fin 2) R) 1 0 * (1 : GL (Fin 2) R)⁻¹ 0 1 = 0
    simp)
  map_mul' a b := Idem.ext (phi_mul a.2 b.2)

theorem weylQ_ker (R : CommAlgCat.{0} ℚ) :
    (weylQ R).ker = (diagTorus.app R).hom.range.subgroupOf (normalizerPoints diagTorus R) := by
  ext n
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  obtain ⟨g, hg⟩ := n
  change (⟨phi g, phi_idem hg⟩ : Idem R) = 1 ↔ g ∈ (diagTorus.app R).hom.range
  constructor
  · intro h
    have hφ : g 1 0 * g⁻¹ 0 1 = 0 := congrArg Idem.val h
    obtain ⟨n1, n2⟩ := rels_of_mem hg
    obtain ⟨gh00, gh01, -, gh11, hg00, -, -, hg11⟩ := gl2_rels g
    have z10 : g 1 0 = 0 := by linear_combination -(g 1 0) * hg00 + g 0 0 * n2 + g 1 0 * hφ
    have b : g 0 1 * g⁻¹ 1 1 = 0 := by linear_combination gh01 - n1
    have a : g 0 1 * g⁻¹ 1 0 = 0 := by linear_combination gh00 - hg00 + hφ
    have z01 : g 0 1 = 0 := by linear_combination -(g 0 1) * hg11 + g 0 1 * a + g 1 1 * b
    have u0 : g 0 0 * g⁻¹ 0 0 = 1 := by linear_combination gh00 - a
    have u1 : g 1 1 * g⁻¹ 1 1 = 1 := by linear_combination gh11 - hφ
    refine ⟨(![⟨g 0 0, g⁻¹ 0 0, u0, by rw [mul_comm]; exact u0⟩,
      ⟨g 1 1, g⁻¹ 1 1, u1, by rw [mul_comm]; exact u1⟩] : Fin 2 → (R : Type)ˣ), ?_⟩
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    change Matrix.diagonal (fun k => (((![⟨g 0 0, g⁻¹ 0 0, u0, by rw [mul_comm]; exact u0⟩,
      ⟨g 1 1, g⁻¹ 1 1, u1, by rw [mul_comm]; exact u1⟩] : Fin 2 → (R : Type)ˣ) k : (R : Type)ˣ) :
        (R : Type))) i j = g i j
    fin_cases i <;> fin_cases j <;> simp [z10, z01]
  · rintro ⟨t, rfl⟩
    refine Idem.ext ?_
    change (Matrix.diagonal fun k => ((t k : (R : Type)ˣ) : (R : Type))) 1 0 * _ = 0
    rw [Matrix.diagonal_apply_ne _ (by decide), zero_mul]

theorem weylQ_natural (R S : CommAlgCat.{0} ℚ) (f : R ⟶ S) (n : normalizerPoints diagTorus R)
    (n' : normalizerPoints diagTorus S) (h : (n' : GL2.obj S) = (GL2.map f).hom n) :
    weylQ S n' = (weylZ2.map f).hom (weylQ R n) := by
  refine Idem.ext ?_
  change phi (n' : GL (Fin 2) S) = f.hom (phi (n : GL (Fin 2) R))
  rw [show (n' : GL (Fin 2) S) =
    Matrix.GeneralLinearGroup.map f.hom.toRingHom (n : GL (Fin 2) R) from h]
  unfold phi
  rw [← Matrix.GeneralLinearGroup.map_inv, Matrix.GeneralLinearGroup.map_apply,
    Matrix.GeneralLinearGroup.map_apply, map_mul]
  rfl

/-- The matrix `!![1 - δ, δ; δ, 1 - δ]` of an idempotent `δ`. -/
def swapMatrix {S : Type} [CommRing S] (δ : S) : Matrix (Fin 2) (Fin 2) S := !![1 - δ, δ; δ, 1 - δ]

theorem swapMatrix_mul_self {S : Type} [CommRing S] {δ : S} (h : IsIdempotentElem δ) :
    swapMatrix δ * swapMatrix δ = 1 := by
  have h' : δ * δ = δ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination 2 * h' | linear_combination -2 * h'

/-- `(1 - δ) + δ w ∈ GL_2(S)`, its own inverse. -/
def swapMat {S : Type} [CommRing S] (δ : S) (h : IsIdempotentElem δ) : GL (Fin 2) S :=
  ⟨swapMatrix δ, swapMatrix δ, swapMatrix_mul_self h, swapMatrix_mul_self h⟩

theorem mem_normalizer_of_mul_self {G : Type} [Group G] {H : Subgroup G} {x : G}
    (hx : x * x = 1) (h : ∀ y ∈ H, x * y * x ∈ H) : x ∈ Subgroup.normalizer (H : Set G) := by
  have hinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  rw [hinv]
  refine ⟨h y, fun hy => ?_⟩
  have := h _ hy
  rwa [show x * (x * y * x) * x = (x * x) * y * (x * x) by group, hx, one_mul, mul_one] at this

theorem swapMat_mem_normalizer (S : CommAlgCat.{0} ℚ) (δ : S) (h : IsIdempotentElem δ) :
    swapMat δ h ∈ Subgroup.normalizer ((diagTorus.app S).hom.range : Set (GL2.obj S)) := by
  have h' : δ * δ = δ := h
  refine mem_normalizer_of_mul_self (Units.ext (swapMatrix_mul_self h)) ?_
  rintro _ ⟨t, rfl⟩
  let a : S := ((t 0 : (S : Type)ˣ) : S)
  let b : S := ((t 1 : (S : Type)ˣ) : S)
  let a' : S := (((t 0)⁻¹ : (S : Type)ˣ) : S)
  let b' : S := (((t 1)⁻¹ : (S : Type)ˣ) : S)
  have ha : a * a' = 1 := (t 0).mul_inv
  have hb : b * b' = 1 := (t 1).mul_inv
  have ha' : a' * a = 1 := (t 0).inv_mul
  have hb' : b' * b = 1 := (t 1).inv_mul
  let u0 : (S : Type)ˣ := ⟨(1 - δ) * a + δ * b, (1 - δ) * a' + δ * b',
    by linear_combination (1 - δ) ^ 2 * ha + δ ^ 2 * hb + (2 - a * b' - b * a') * h',
    by linear_combination (1 - δ) ^ 2 * ha' + δ ^ 2 * hb' + (2 - a * b' - b * a') * h'⟩
  let u1 : (S : Type)ˣ := ⟨δ * a + (1 - δ) * b, δ * a' + (1 - δ) * b',
    by linear_combination δ ^ 2 * ha + (1 - δ) ^ 2 * hb + (2 - a * b' - b * a') * h',
    by linear_combination δ ^ 2 * ha' + (1 - δ) ^ 2 * hb' + (2 - a * b' - b * a') * h'⟩
  refine ⟨(![u0, u1] : Fin 2 → (S : Type)ˣ), Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  change Matrix.diagonal (fun k => ((![u0, u1] k : (S : Type)ˣ) : (S : Type))) i j =
    (swapMatrix δ * Matrix.diagonal (fun k => ((t k : (S : Type)ˣ) : (S : Type))) *
      swapMatrix δ) i j
  have hd1 : Matrix.diagonal (fun k => ((t k : (S : Type)ˣ) : (S : Type))) = !![a, 0; 0, b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b]
  have hd2 : Matrix.diagonal (fun k => ((![u0, u1] k : (S : Type)ˣ) : (S : Type))) =
      !![(1 - δ) * a + δ * b, 0; 0, δ * a + (1 - δ) * b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u0, u1]
  rw [hd1, hd2, swapMatrix, Matrix.mul_fin_two, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;>
    first | linear_combination (a + b) * h' | linear_combination -(a + b) * h'

theorem map_swapMat {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (δ : R) (h : IsIdempotentElem δ) :
    (GL2.map f).hom (swapMat δ h) = swapMat (f.hom δ) (h.map f.hom) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  change f.hom (swapMatrix δ i j) = swapMatrix (f.hom δ) i j
  fin_cases i <;> fin_cases j <;> simp [swapMatrix]

theorem swapMat_mem_normalizerPoints (R : CommAlgCat.{0} ℚ) (δ : R) (h : IsIdempotentElem δ) :
    swapMat δ h ∈ normalizerPoints diagTorus R :=
  Subgroup.mem_iInf.mpr fun S => Subgroup.mem_iInf.mpr fun f => by
    rw [Subgroup.mem_comap, map_swapMat]
    exact swapMat_mem_normalizer S _ _

/-- `(ℤ/2)_ℚ`, with `q_R(g) = g₁₀ (g⁻¹)₀₁`, is the Weyl group scheme `N_G(T)/T` of the diagonal
torus `T = 𝔾_m^2` of `G = GL_2` over `ℚ`: corepresented by `ℚ × ℚ`, natural, with kernel `T(R)`,
and surjective already on `R`-points (the idempotent `δ` is hit by `(1 - δ) + δ w`).
Standard model: `W = S_2 = ℤ/2` for the diagonal torus of `GL_2` (clay-harmonic-analysis-trace-
formula §7.1, pdf p. 433; getz-hahn Definition 2.33, pdf p. 12). -/
theorem isWeylGroupQuotient_GL2 : IsWeylGroupQuotient diagTorus weylQ where
  corepresentable := weylZ2CorepresentableBy.isCorepresentable
  natural := weylQ_natural
  ker_eq := weylQ_ker
  locally_surjective R w := by
    refine ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩,
      RingHom.FinitePresentation.id R, ⟨swapMat w.val w.isIdempotentElem,
        swapMat_mem_normalizerPoints R _ _⟩, Idem.ext ?_⟩
    change w.val * w.val = w.val
    exact w.isIdempotentElem

section Twist

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

variable {S : Scheme.{0}} (G : Over S) [GrpObj G]

/-- The action of a group scheme on itself by conjugation, `(g, x) ↦ g x g⁻¹`. -/
@[instance_reducible]
def conjModObj : ModObj G G where
  smul := (fst G G * snd G G) * (fst G G)⁻¹
  one_smul := by
    change η ▷ G ≫ ((fst G G * snd G G) * (fst G G)⁻¹) = (λ_ G).hom
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, whiskerRight_fst, whiskerRight_snd,
      toUnit_unique (fst _ _) (toUnit _), ← Hom.one_def, one_mul, inv_one, mul_one,
      leftUnitor_hom]
  mul_smul := by
    change μ ▷ G ≫ ((fst G G * snd G G) * (fst G G)⁻¹) =
      (α_ G G G).hom ≫ G ◁ ((fst G G * snd G G) * (fst G G)⁻¹) ≫
        ((fst G G * snd G G) * (fst G G)⁻¹)
    simp only [MonObj.comp_mul, GrpObj.comp_inv, whiskerRight_fst, whiskerRight_snd,
      whiskerLeft_fst, whiskerLeft_snd, MonObj.mul_eq_mul, associator_hom_fst,
      associator_hom_snd_fst, associator_hom_snd_snd]
    group

attribute [local instance] RightActObj.regular conjModObj

theorem conj_smul {U : Over S} (g t : U ⟶ G) :
    lift g t ≫ γ[G, G] = g * t * g⁻¹ := by
  change lift g t ≫ ((fst G G * snd G G) * (fst G G)⁻¹) = _
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd]

theorem regular_act {U : Over S} (x g : U ⟶ G) :
    lift x g ≫ RightActObj.act (M := G) (X := G) = x * g :=
  (Hom.mul_def x g).symm

/-- `G` with right translation is a `G`-torsor: the trivial torsor. -/
theorem isTorsor_regular : IsTorsor G G where
  isIso_shear := by
    refine ⟨⟨lift (fst G G) ((fst G G)⁻¹ * snd G G), ?_, ?_⟩⟩
    · change lift (fst G G) μ ≫ _ = _
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_eq_mul]
    · change _ ≫ lift (fst G G) μ = _
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonObj.comp_mul, MonObj.mul_eq_mul]
  generate_mem_fpqcTopology := by
    have : IsSplitEpi G.hom := IsSplitEpi.mk' ⟨η[G].left, Over.w η[G]⟩
    rw [Sieve.generate_of_singleton_isSplitEpi]
    exact fpqcTopology.top_mem S

attribute [local instance] isTorsor_regular

/-- `[x, t] ↦ x t x⁻¹`: the contracted product `G ×^G G` (conjugation) is `G` itself. -/
def conjPi : contractedProductPresheaf G G G ⟶ yoneda.obj G where
  app U := TypeCat.ofHom (Quot.lift (fun p => p.1 * p.2 * p.1⁻¹) (by
    rintro p q ⟨g, h₁, h₂⟩
    rw [regular_act] at h₁
    rw [Hom.smul_def, conj_smul] at h₂
    change p.1 * p.2 * p.1⁻¹ = q.1 * q.2 * q.1⁻¹
    rw [h₁, h₂]
    group))
  naturality U V f := by
    ext ⟨x⟩
    change (f.unop ≫ x.1) * (f.unop ≫ x.2) * (f.unop ≫ x.1)⁻¹ = f.unop ≫ (x.1 * x.2 * x.1⁻¹)
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

theorem conjPi_mk {U : Over S} (x t : U ⟶ G) :
    (conjPi G).app (op U) (Quot.mk _ (x, t)) = x * t * x⁻¹ := rfl

theorem conjPi_injective (U : (Over S)ᵒᵖ) : Function.Injective ((conjPi G).app U) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ h
  change x * t * x⁻¹ = x' * t' * x'⁻¹ at h
  refine Quot.sound ⟨x⁻¹ * x', ?_, ?_⟩
  · dsimp only
    rw [regular_act]; group
  · dsimp only
    rw [Hom.smul_def, conj_smul]
    calc t = x⁻¹ * (x * t * x⁻¹) * x := by group
      _ = x⁻¹ * x' * t' * (x⁻¹ * x')⁻¹ := by rw [h]; group

theorem conjPi_surjective (U : (Over S)ᵒᵖ) : Function.Surjective ((conjPi G).app U) :=
  fun y => ⟨Quot.mk _ (1, y), by
    change (1 : U.unop ⟶ G) * y * (1 : U.unop ⟶ G)⁻¹ = y
    group⟩

/-- The contracted product `G ×^G G` for the conjugation action: `G`, via `[x, t] ↦ x t x⁻¹`. -/
abbrev conjContractedProduct : ContractedProduct G G G where
  obj := G
  π := conjPi G
  isLocallyInjective := Presheaf.isLocallyInjective_of_injective _ _ (conjPi_injective G)
  isLocallySurjective := Presheaf.isLocallySurjective_of_surjective _ _ (conjPi_surjective G)

/-- The twist `ρ ∧^G G` of `G` by the trivial `G`-torsor `ρ = G`, `G` acting on itself by inner
automorphisms: the contracted product is `G` with its own group law. -/
def trivialTwist : TorsorTwist G G G :=
  ⟨conjContractedProduct G, fun t g h => by
    change t * g * t⁻¹ * (t * h * t⁻¹) = t * (g * h) * t⁻¹
    group⟩

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` over `Spec ℚ`, with the group law of the Hopf
algebra `ℚ[T, T⁻¹]`. -/
abbrev gmQ : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))

/-- The twist of `𝔾_m` over `ℚ` by its trivial torsor, `𝔾_m` acting on itself by conjugation:
the contracted product `𝔾_m ×^{𝔾_m} 𝔾_m` is `𝔾_m`, `[t, g] ↦ t g t⁻¹`, with its own group law.
(`𝔾_m` is commutative, so the conjugation action is trivial.) Standard model: the twist of `G` by
the trivial torsor is `G` (ngo-lemme-fondamental 1.3.2, pdf p. 10). -/
def gmTrivialTwist : TorsorTwist gmQ gmQ gmQ := trivialTwist gmQ

end Twist

end NT.Witnesses.AlgebraicGeometry.Group.Reductive.WeylGroup
