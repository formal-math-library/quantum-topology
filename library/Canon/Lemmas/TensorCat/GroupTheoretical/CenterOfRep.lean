/-
The central objects of Vec_G^ω of a representation of G.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.CenterLines
import Canon.TensorCat.Centralizer
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Representations of `G` as central objects of `Vec_G^ω`

A homomorphism `N` from `G` to the square matrices of size `ι` gives an object
`centerOfMat N` of the centre of `Vec_G^ω` supported in degree `1`, with normalised matrices
`N g` (`centerNormMat_centerOfMat`). The tensor product of central objects of degree `1` has
the Kronecker product of the normalised matrices (`centerNormMat_tensor`). An object
centralises all objects of degree `1` exactly when it is of degree `1`
(`centralize_degreeOne_iff`): the double braiding with the regular representation detects
every degree other than `1`.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open DrinfeldCenter ToricCenter

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The underlying object of the central object of a matrix representation. -/
abbrev trivialDegObj (k : Type u) [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)
    (ι : Type) [Fintype ι] [DecidableEq ι] : VecG k ω :=
  Obj.of k ω ι fun _ => 1

section OfMat

variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : G →* Matrix ι ι k)

/-- The entries of the exchange of a degree-one object with `U`. -/
noncomputable def repExchange (U : VecG k ω) : Matrix (ι × U.ι) (U.ι × ι) k :=
  Matrix.of fun p q => if p.2 = q.1 then
    (((lineNorm ω (U.deg p.2))⁻¹ : kˣ) : k) * N (U.deg p.2) p.1 q.2 else 0

/-- The entries of the inverse exchange. -/
noncomputable def repExchangeInv (U : VecG k ω) : Matrix (U.ι × ι) (ι × U.ι) k :=
  Matrix.of fun q p => if q.1 = p.2 then
    (lineNorm ω (U.deg q.1) : k) * N (U.deg q.1)⁻¹ q.2 p.1 else 0

/-- The exchange of a degree-one object with `U`. -/
noncomputable def repExchangeIso (U : VecG k ω) :
    trivialDegObj k ω ι ⊗ U ≅ U ⊗ trivialDegObj k ω ι where
  hom := ofMat (repExchange N U) (by
    intro p q h
    simp only [repExchange, Matrix.of_apply]
    rw [if_neg]
    intro hpq
    refine h ?_
    change 1 * U.deg p.2 = U.deg q.1 * 1
    rw [hpq, one_mul, mul_one])
  inv := ofMat (repExchangeInv N U) (by
    intro p q h
    simp only [repExchangeInv, Matrix.of_apply]
    rw [if_neg]
    intro hpq
    refine h ?_
    change U.deg p.1 * 1 = 1 * U.deg q.2
    rw [hpq, one_mul, mul_one])
  hom_inv_id := hom_ext fun p q => by
    obtain ⟨i, u⟩ := p
    obtain ⟨j, w⟩ := q
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (mat_id_apply _ _ _).symm
    simp only [mat_ofMat, repExchange, repExchangeInv, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases huw : u = w
    · subst huw
      simp only [if_true]
      have h1 : ∀ a, (((lineNorm ω (U.deg u))⁻¹ : kˣ) : k) * N (U.deg u) i a *
          ((lineNorm ω (U.deg u) : k) * N (U.deg u)⁻¹ a j) =
            N (U.deg u) i a * N (U.deg u)⁻¹ a j := fun a => by
        rw [mul_mul_mul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      simp only [h1]
      rw [← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one, Matrix.one_apply]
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
    simp only [mat_ofMat, repExchange, repExchangeInv, Matrix.of_apply]
    by_cases huw : w = u
    · subst huw
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have h1 : ∀ a, (lineNorm ω (U.deg w) : k) * N (U.deg w)⁻¹ j a *
          ((((lineNorm ω (U.deg w))⁻¹ : kˣ) : k) * N (U.deg w) a i) =
            N (U.deg w)⁻¹ j a * N (U.deg w) a i := fun a => by
        rw [mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      simp only [h1]
      rw [← Matrix.mul_apply, ← map_mul, inv_mul_cancel, map_one, Matrix.one_apply]
      by_cases hij : j = i
      · rw [if_pos hij]
        exact (if_pos (congrArg (Prod.mk w) hij)).symm
      · rw [if_neg hij]
        exact (if_neg fun h => hij (congrArg Prod.snd h)).symm
    · refine Eq.trans ?_ (if_neg fun h => huw (congrArg Prod.fst h)).symm
      simp [huw]

/-- The entries of the exchange. -/
theorem mat_repExchangeIso (U : VecG k ω) (i : ι) (u u' : U.ι) (j : ι) :
    mat (repExchangeIso N U).hom (i, u) (u', j) =
      if u = u' then (((lineNorm ω (U.deg u))⁻¹ : kˣ) : k) * N (U.deg u) i j else 0 := rfl

/-- The half-braiding of a matrix representation. -/
noncomputable def repHalfBraiding : HalfBraiding (trivialDegObj k ω ι) where
  β := repExchangeIso N
  monoidal U U' := hom_ext fun p q => by
    obtain ⟨i, u, u'⟩ := p
    obtain ⟨⟨w, w'⟩, j⟩ := q
    refine (mat_repExchangeIso N (U ⊗ U') i (u, u') (w, w') j).trans ?_
    refine Eq.trans ?_ (mat_associator_inv_comp _ _ _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ * ·) (mat_comp_tensor₃_apply U
      (trivialDegObj k ω ι) U' _ _ _ _).symm)
    have h1 : ∀ (a : U.ι) (b : ι) (c : U'.ι),
        mat ((repExchangeIso N U).hom ▷ U') ((i, u), u') ((a, b), c) *
          mat ((α_ U (trivialDegObj k ω ι) U').hom ≫ U ◁ (repExchangeIso N U').hom ≫
            (α_ U U' (trivialDegObj k ω ι)).inv) ((a, b), c) ((w, w'), j) =
        (if u' = c then 1 else 0) *
          (if u = a then (((lineNorm ω (U.deg u))⁻¹ : kˣ) : k) * N (U.deg u) i b else 0) *
          ((ω.1 (U.deg a) 1 (U'.deg c) : k) * ((if a = w then 1 else 0) *
            (if c = w' then (((lineNorm ω (U'.deg c))⁻¹ : kˣ) : k) * N (U'.deg c) b j else 0) *
            (((ω.1 (U.deg w) (U'.deg w') 1)⁻¹ : kˣ) : k))) := by
      intro a b c
      refine congrArg₂ (· * ·) ?_ ?_
      · exact ((mat_whiskerRight_apply (repExchangeIso N U).hom U' (i, u) (a, b) u' c).trans
          (congrArg (· * _) (mat_repExchangeIso N U i u a b))).trans (mul_comm _ _)
      · refine (mat_associator_hom_comp _ _ _ _ _ _).trans (congrArg (_ * ·) ?_)
        refine (mat_comp_associator_inv _ _ _ _ _ _).trans (congrArg (· * _) ?_)
        exact (mat_whiskerLeft_apply U (repExchangeIso N U').hom a w (b, c) (w', j)).trans
          (congrArg (_ * ·) (mat_repExchangeIso N U' b c w' j))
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
    change (((lineNorm ω (U.deg u * U'.deg u'))⁻¹ : kˣ) : k) *
      N (U.deg u * U'.deg u') i j = _
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, Finset.mul_sum]
    rw [map_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm (γ := U.ι)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_eq_single u (fun a ha => by simp [ha]),
      Fintype.sum_eq_single u' (fun c hc => by simp [hc])]
    simp only [if_true]
    change _ = (((ω.1 1 (U.deg u) (U'.deg u'))⁻¹ : kˣ) : k) * _
    have hn := lineNorm_mul (ω := ω) (U.deg u) (U'.deg u')
    have hn' : (lineNorm ω (U.deg u * U'.deg u'))⁻¹ =
        ((ω.1 1 (U.deg u) (U'.deg u'))⁻¹ * ω.1 (U.deg u) 1 (U'.deg u') *
          (ω.1 (U.deg u) (U'.deg u') 1)⁻¹) * ((lineNorm ω (U.deg u))⁻¹ *
            (lineNorm ω (U'.deg u'))⁻¹) := by
      rw [← mul_inv, ← hn, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hn']
    push_cast
    ring
  naturality {U U'} f := hom_ext fun p q => by
    obtain ⟨i, u⟩ := p
    obtain ⟨u', j⟩ := q
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (mat_comp_tensor_apply _ _ _ _ _ _).symm
    simp only [mat_whiskerLeft_apply, mat_whiskerRight_apply, mat_repExchangeIso]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hd : U.deg u = U'.deg u'
    · rw [hd, mul_comm]
    · rw [mat_eq_zero f hd, zero_mul, mul_zero]

/-- The central object of degree `1` of a matrix representation. -/
noncomputable def centerOfMat : DrinfeldCenter (VecG k ω) :=
  DrinfeldCenter.mk (trivialDegObj k ω ι) (repHalfBraiding N)

/-- The object of a matrix representation is of degree `1`. -/
theorem centerDegreeOne_centerOfMat : centerDegreeOne k ω (centerOfMat (ω := ω) N) :=
  fun _ => rfl

/-- The normalised matrices of the object of a matrix representation. -/
theorem centerNormMat_centerOfMat (g : G) :
    centerNormMat (centerOfMat (ω := ω) N) g = N g := by
  refine Matrix.ext fun i j => ?_
  refine (congrArg ((lineNorm ω g : k) * ·)
    (mat_repExchangeIso (ω := ω) N (single k ω g) i PUnit.unit PUnit.unit j)).trans ?_
  simp [← mul_assoc]

end OfMat

/-- The matrix at a line of a tensor product of central objects. -/
theorem centerLineMat_tensor {X Y : DrinfeldCenter (VecG k ω)} (hX : centerDegreeOne k ω X)
    (hY : centerDegreeOne k ω Y) (g : G) (a : centerι X) (b : centerι Y) (c : centerι X)
    (d : centerι Y) :
    centerLineMat (X ⊗ Y) g (a, b) (c, d) =
      (lineNorm ω g : k) * (centerLineMat X g a c * centerLineMat Y g b d) := by
  classical
  refine (congrArg (fun e => mat e ((a, b), PUnit.unit) (PUnit.unit, (c, d)))
    (halfBraiding_tensorObj X Y (single k ω g))).trans ?_
  refine (mat_associator_hom_comp _ _ _ _ _ _).trans ?_
  refine (congrArg (_ * ·) (mat_comp_tensor_apply _ _ _ _ _ _)).trans ?_
  have h1 : ∀ (a' : centerι X) (q : PUnit × centerι Y),
      mat ((forget (VecG k ω)).obj X ◁ (halfBraiding Y (single k ω g)).hom)
        (a, (b, PUnit.unit)) (a', q) =
      (if a = a' then 1 else 0) * centerLineMat Y g b q.2 :=
    fun a' ⟨⟨⟩, z⟩ => mat_whiskerLeft_apply ((forget (VecG k ω)).obj X)
      (halfBraiding Y (single k ω g)).hom a a' (b, PUnit.unit) (PUnit.unit, z)
  have h2 : ∀ (a' : centerι X) (q : PUnit × centerι Y),
      mat ((α_ ((forget (VecG k ω)).obj X) (single k ω g) ((forget (VecG k ω)).obj Y)).inv ≫
        (halfBraiding X (single k ω g)).hom ▷ (forget (VecG k ω)).obj Y ≫
          (α_ (single k ω g) ((forget (VecG k ω)).obj X) ((forget (VecG k ω)).obj Y)).hom)
        (a', q) (PUnit.unit, (c, d)) =
      (((ω.1 1 g 1)⁻¹ : kˣ) : k) * (centerLineMat X g a' c * (if q.2 = d then 1 else 0) *
        (ω.1 g 1 1 : k)) := fun a' q => by
    refine (mat_associator_inv_comp _ _ _ _ _ _).trans ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · change (((ω.1 (centerDeg X a') g (centerDeg Y q.2))⁻¹ : kˣ) : k) = _
      rw [hX, hY]
    · refine (mat_comp_associator_hom _ _ _ _ _ _).trans ?_
      refine congrArg₂ (· * ·) ?_ ?_
      · exact mat_whiskerRight_apply (halfBraiding X (single k ω g)).hom _ (a', q.1)
          (PUnit.unit, c) q.2 d
      · change (ω.1 g (centerDeg X c) (centerDeg Y d) : k) = _
        rw [hX, hY]
  refine (congrArg₂ (· * ·) (show (ω.1 (centerDeg X a) (centerDeg Y b) g : k) = ω.1 1 1 g by
    rw [hX, hY]) (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun q _ =>
      congrArg₂ (· * ·) (h1 a' q) (h2 a' q))).trans ?_
  have h3 : ω.1 (1 : G) g 1 = 1 := by
    have h := mem_mulCocycles₃.mp ω.2 1 1 g 1
    simp only [one_mul, mul_one] at h
    refine mul_left_cancel (a := ω.1 1 g 1 * ω.1 1 1 g) ?_
    rw [mul_one, mul_comm (ω.1 1 g 1) (ω.1 1 1 g)]
    exact h.symm.trans (mul_comm _ _)
  rw [h3]
  rw [Fintype.sum_eq_single a (fun a' ha => by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg (Ne.symm ha), zero_mul, zero_mul]),
    Fintype.sum_eq_single (PUnit.unit, d) (fun q hq => by
      have hd : q.2 ≠ d := fun hd => hq (Prod.ext rfl hd)
      rw [if_neg hd, mul_zero, zero_mul, mul_zero, mul_zero])]
  simp [lineNorm]
  ring

/-- The normalised matrix of a tensor product is the Kronecker product. -/
theorem centerNormMat_tensor {X Y : DrinfeldCenter (VecG k ω)} (hX : centerDegreeOne k ω X)
    (hY : centerDegreeOne k ω Y) (g : G) (a : centerι X) (b : centerι Y) (c : centerι X)
    (d : centerι Y) :
    centerNormMat (X ⊗ Y) g (a, b) (c, d) =
      centerNormMat X g a c * centerNormMat Y g b d := by
  refine (congrArg (_ * ·) (centerLineMat_tensor hX hY g a b c d)).trans ?_
  simp only [centerNormMat, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The central objects of degree `1` contain the unit and their tensor products. -/
instance centerDegreeOne_isMonoidal : (centerDegreeOne k ω).IsMonoidal where
  prop_unit _ := rfl
  prop_tensor _ _ hX hY p := (congrArg₂ (· * ·) (hX p.1) (hY p.2)).trans (mul_one 1)

/-- The double braiding of an object of degree `1` with an object, entrywise. -/
theorem mat_monodromy_degreeOne {X : DrinfeldCenter (VecG k ω)} (hX : centerDegreeOne k ω X)
    (Y : DrinfeldCenter (VecG k ω)) (i i' : centerι X) (y y' : centerι Y) :
    mat ((forget (VecG k ω)).map ((β_ X Y).hom ≫ (β_ Y X).hom)) (i, y) (i', y') =
      if y = y' then centerNormMat X (centerDeg Y y) i i' else 0 := by
  classical
  rw [Functor.map_comp, forget_map_braiding_hom, forget_map_braiding_hom]
  refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
  have h1 : ∀ (b : centerι Y) (a : centerι X),
      mat (halfBraiding X ((forget (VecG k ω)).obj Y)).hom (i, y) (b, a) *
        mat (halfBraiding Y ((forget (VecG k ω)).obj X)).hom (b, a) (i', y') =
      (if y = b then centerLineMat X (centerDeg Y y) i a else 0) *
        (if a = i' then (if b = y' then (lineNorm ω (centerDeg Y b) : k) else 0) else 0) :=
    fun b a => congrArg₂ (· * ·) (mat_halfBraiding X _ i y b a) (by
      refine (mat_halfBraiding Y _ b a i' y').trans ?_
      change (if a = i' then centerLineMat Y (centerDeg X a) b y' else 0) = _
      rw [hX, centerLineMat_one_apply])
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => h1 b a).trans ?_
  by_cases hy : y = y'
  · subst hy
    simp [centerNormMat, mul_comm]
  · simp [hy]

/-- An object of degree `1` and another object centralise each other exactly when the former
has the identity matrix at every degree of the latter. -/
theorem centralize_degreeOne_left_iff {X : DrinfeldCenter (VecG k ω)}
    (hX : centerDegreeOne k ω X) (Y : DrinfeldCenter (VecG k ω)) :
    Centralize X Y ↔ ∀ y, centerNormMat X (centerDeg Y y) = 1 := by
  classical
  constructor
  · intro h y
    refine Matrix.ext fun i i' => ?_
    have e := (mat_monodromy_degreeOne hX Y i i' y y).symm
    rw [show (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) from h, CategoryTheory.Functor.map_id,
      if_pos rfl] at e
    refine e.trans ?_
    refine (mat_id_apply _ _ _).trans ?_
    rw [Matrix.one_apply]
    by_cases hi : i = i'
    · rw [if_pos hi]
      exact if_pos (congrArg (Prod.mk · y) hi)
    · rw [if_neg hi]
      exact if_neg fun h => hi (congrArg Prod.fst h)
  · intro h
    refine DrinfeldCenter.hom_ext (hom_ext fun p q => ?_)
    obtain ⟨i, y⟩ := p
    obtain ⟨i', y'⟩ := q
    refine (mat_monodromy_degreeOne hX Y i i' y y').trans ?_
    rw [h y, CategoryTheory.Functor.map_id]
    refine Eq.trans ?_ (mat_id_apply _ _ _).symm
    by_cases hy : y = y'
    · subst hy
      by_cases hi : i = i'
      · subst hi
        exact ((if_pos rfl).trans (Matrix.one_apply_eq i)).trans (if_pos rfl).symm
      · exact ((if_pos rfl).trans (Matrix.one_apply_ne hi)).trans
          (if_neg fun h => hi (congrArg Prod.fst h)).symm
    · exact (if_neg hy).trans (if_neg fun h => hy (congrArg Prod.snd h)).symm

open scoped Classical in
/-- The regular representation of a finite group as matrices, on an enumeration of the group. -/
noncomputable def regularMat (k : Type u) [CommRing k] (G : Type v) [Group G] [Finite G] :
    G →* Matrix (Fin (Nat.card G)) (Fin (Nat.card G)) k where
  toFun g := Matrix.of fun a b =>
    if (Finite.equivFin G).symm a * g = (Finite.equivFin G).symm b then 1 else 0
  map_one' := by
    refine Matrix.ext fun a b => ?_
    simp [Matrix.one_apply]
  map_mul' g h := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply, Fintype.sum_eq_single
      (Finite.equivFin G ((Finite.equivFin G).symm a * g))]
    · simp [mul_assoc]
    · intro c hc
      have : (Finite.equivFin G).symm a * g ≠ (Finite.equivFin G).symm c := fun h' =>
        hc (by rw [h', Equiv.apply_symm_apply])
      simp [this]

/-- The regular representation is faithful. -/
theorem regularMat_eq_one_iff [Nontrivial k] [Finite G] (g : G) :
    regularMat k G g = 1 ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_one]⟩
  have := congrFun (congrFun h (Finite.equivFin G 1)) (Finite.equivFin G 1)
  simpa [regularMat] using this

/-- An object centralises every object of degree `1` exactly when it is of degree `1`. -/
theorem centralize_degreeOne_iff [Nontrivial k] [Finite G] (Y : DrinfeldCenter (VecG k ω)) :
    (∀ X, centerDegreeOne k ω X → Centralize X Y) ↔ centerDegreeOne k ω Y := by
  constructor
  · intro h y
    have hR := centerDegreeOne_centerOfMat (ω := ω) (regularMat k G)
    have e := (centralize_degreeOne_left_iff hR Y).mp (h _ hR) y
    rw [centerNormMat_centerOfMat] at e
    exact (regularMat_eq_one_iff _).mp e
  · intro hY X hX
    exact (centralize_degreeOne_left_iff hX Y).mpr fun y => by
      rw [hY y, centerNormMat_one hX]

end VecG

end TensorCat
