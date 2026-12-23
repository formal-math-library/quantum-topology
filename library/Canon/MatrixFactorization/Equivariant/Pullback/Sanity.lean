import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.MatrixFactorization.Equivariant.Category.Sanity
import Canon.MatrixFactorization.Equivariant.FibreModule
import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.MatrixFactorization.Equivariant.Strict
import Canon.OblomkovRozansky.Convolution

/-!
# Tests of the pullback of equivariant factorizations

General laws of the pullback, the example of the space of `Category.Sanity` taken with two
copies of the Borel subgroup, of which the second acts trivially, and the projections
`π₁₂, π₂₃ : 𝒳_3 → 𝒳_2` of Oblomkov and Rozansky: the pulled back potentials, the differential of
the pulled back unit, and the map `det (g₁⁻¹ g₂)` between two lines pulled back to
`det (g₁⁻¹ g₂)` and `det (g₂⁻¹ g₃)`, read off from any representative.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization.PullbackSanity

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- Property. The root subgroup of a copy that is not chosen acts trivially on a pullback. -/
theorem rep_root_forgotten {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} (X : MixedFactorization S F)
    {b : Root n ℓ'} (hb : b.copy ∉ Set.range φ.copies) (t : ℂ) (w : X.carrier) :
    (φ.pullbackObj X).rep (rootSubgroup b t) w = w := by
  show X.rep (restrictHom G n φ.copies (rootSubgroup b t)) w = w
  rw [restrictHom_rootSubgroup_of_notMem _ hb, map_one]
  rfl

/-- Property. The root subgroup of a chosen copy acts as the corresponding one of the target. -/
theorem rep_root_chosen {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} (X : MixedFactorization S F)
    (a : Root n ℓ) (t : ℂ) (w : X.carrier) :
    (φ.pullbackObj X).rep (rootSubgroup (Root.mapCopy φ.copies a) t) w =
      X.rep (rootSubgroup a t) w := by
  show X.rep (restrictHom G n φ.copies (rootSubgroup (Root.mapCopy φ.copies a) t)) w = _
  rw [restrictHom_rootSubgroup_map]

/-- Property. The torus `T_sc` acts as on the target: the pullback has no shift of degree. -/
theorem rep_scalars {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} (X : MixedFactorization S F)
    (c : ℂˣ × ℂˣ) (w : X.carrier) :
    (φ.pullbackObj X).rep (1, 1, c) w = X.rep (1, 1, c) w :=
  rfl

/-- Property. The parity is unchanged. -/
theorem sign_pullback {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} (X : MixedFactorization S F)
    (w : X.carrier) : (φ.pullbackObj X).sign w = X.sign w :=
  rfl

/-- Property. The differential at a point is that at the image point. -/
theorem diff_empty {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} (X : MixedFactorization S F)
    (z : S'.Point) (w : X.carrier) :
    (φ.pullbackObj X).diff ∅ z w = X.diff ∅ (φ.toFun z) w := by
  show φ.comap X.diff ∅ z w = _
  rw [← Finset.map_empty (Root.mapCopy (n := n) φ.copies), BorelSpace.Morphism.comap,
    Forms.comap_apply_map]

/-- Property. A correction sits at the roots of the chosen copies. -/
theorem diff_chosen {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} (X : MixedFactorization S F)
    (a : Root n ℓ) (z : S'.Point) (w : X.carrier) :
    (φ.pullbackObj X).diff {Root.mapCopy φ.copies a} z w = X.diff {a} (φ.toFun z) w := by
  show φ.comap X.diff _ z w = _
  rw [← Finset.map_singleton, BorelSpace.Morphism.comap, Forms.comap_apply_map]

/-- Property. There are no corrections at the roots of the other copies. -/
theorem diff_forgotten {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} (X : MixedFactorization S F)
    {b : Root n ℓ'} (hb : b.copy ∉ Set.range φ.copies) {T : Finset (Root n ℓ')} (hT : b ∈ T) :
    (φ.pullbackObj X).diff T = 0 := by
  refine Forms.comap_apply_of_forall_ne _ _ fun U hU => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (hU ▸ hT : b ∈ U.map (Root.mapCopy φ.copies))
  exact hb ⟨a.copy, rfl⟩

/-- Property. The pullback of a map is the map at the image point, with the corrections at the roots
of the chosen copies. -/
theorem field_pullback {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} {X Y : MixedFactorization S F} (f : X ⟶ Y)
    (U : Finset (Root n ℓ)) (z : S'.Point) (w : X.carrier) :
    (φ.pullback.map f).field (U.map (Root.mapCopy φ.copies)) z w = f.field U (φ.toFun z) w := by
  show φ.comap f.field _ z w = _
  rw [BorelSpace.Morphism.comap, Forms.comap_apply_map]

/-- Property. The total operator of a pullback commutes with pulling back forms. -/
theorem total_comap {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} (X : MixedFactorization S F)
    {m : Finset (Root n ℓ) → S.Point → X.carrier} (hm : m ∈ S.cochains X.carrier) :
    (φ.pullbackObj X).total (φ.comap m) = φ.comap (X.total m) :=
  φ.comap_totalOp X.rational _ _ hm

/-- Property. On the homotopy category the pullback keeps the parity. -/
theorem sign_pullbackHomotopy {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} (X : MixedFactorization S F) :
    (φ.pullbackHomotopy.obj ((CategoryTheory.Quotient.functor _).obj X)).as.sign = X.sign :=
  rfl

/-- Property. The class of a map goes to the class of the pulled back map. -/
theorem map_pullbackHomotopy {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
    (φ : BorelSpace.Morphism S' S) {F : S.Point → ℂ} {X Y : MixedFactorization S F}
    (f : X ⟶ Y) :
    φ.pullbackHomotopy.map ((CategoryTheory.Quotient.functor _).map f) =
      (CategoryTheory.Quotient.functor _).map (φ.pullback.map f) :=
  rfl

/-- The Chevalley–Eilenberg differential has no part of degree zero. -/
theorem ce_empty {S : BorelSpace G R₀ n ℓ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (m : Finset (Root n ℓ) → S.Point → W)
    (z : S.Point) : S.ce ρ m ∅ z = 0 := by
  simp [BorelSpace.ce, BorelSpace.ceOn, BorelSpace.bracketForm, Forms.ext_apply]

/-- The action of a field in degree zero. -/
theorem act_empty_apply {S : BorelSpace G R₀ n ℓ} {W W' : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (d : S.Field W W')
    (m : Finset (Root n ℓ) → S.Point → W) (z : S.Point) :
    S.act σ σ' d m ∅ z = d ∅ z (m ∅ z) := by
  simp [BorelSpace.act, Forms.mul]

/-- Where the differential vanishes, the identity of a nonzero factorization is not homotopic
to zero. -/
theorem id_not_homotopic_zero_of_diff {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
    {X : MixedFactorization S F} {f : X ⟶ X} (hf : f.field = 0)
    (z : S.Point) (h0 : X.diff ∅ z = 0) {v : X.carrier} (hv : v ≠ 0) :
    ¬ EquivariantFactorization.homotopic (𝟙 X) f := by
  rintro ⟨h, -, e⟩
  have h1 := congrFun (congrFun (e _ (BorelSpace.const_mem_cochains v)) ∅) z
  rw [EquivariantFactorization.id_field, hf, sub_zero, BorelSpace.act_idField X.sign_sign,
    Forms.single_apply_self] at h1
  simp only [Pi.add_apply, EquivariantFactorization.total, BorelSpace.totalOp, ce_empty,
    act_empty_apply, h0, LinearMap.zero_apply, map_zero, add_zero] at h1
  exact hv h1

/-! ### Two copies, the second acting trivially -/

open CategorySanity

/-- The choice of the first of two copies. -/
def firstCopy : Fin 1 ↪o Fin 2 := Fin.castSuccOrderEmb

theorem second_notMem : (1 : Fin 2) ∉ Set.range firstCopy := by
  rintro ⟨k, hk⟩
  have : k.castSucc = 1 := hk
  exact absurd (congrArg Fin.val this) (by simp)

/-- The space of the examples with a second copy that acts trivially. -/
def twoCopies : BorelSpace Unit R 2 2 where
  Point := space.Point
  action := MulAction.compHom space.Point (restrictHom Unit 2 firstCopy)
  ring := space.ring
  regular_inv := space.regular_inv
  regular_smul a ha := prodRing_comp_fst (fun h => restrictHom Unit 2 firstCopy h)
    (fun _ hf => mem_equivGroupRing_comp_restrictHom firstCopy hf) (space.regular_smul a ha)

/-- The projection that forgets the second copy. -/
def forgetSecond : BorelSpace.Morphism twoCopies space where
  toFun z := z
  copies := firstCopy
  regular _ ha := ha
  map_smul _ _ := rfl

/-- The root of the first copy. -/
def firstRoot : Root 2 2 := ⟨0, 0, 1, by decide⟩

/-- The root of the second copy. -/
def secondRoot : Root 2 2 := ⟨1, 0, 1, by decide⟩

/-- Example. The torus of the chosen copy acts by the character, that of the other copy
trivially. -/
theorem rep_tori :
    let X := (FurtherNotions.EquivariantSplit.unsplit space _ true).obj
      (constantObject (entryChar 0) isRegularChar_entry fun t => entryChar_root 0 t)
    (forgetSecond.pullbackObj X).rep
        (strongIncl Unit 2 2 (1, (fun k _ => if k = 1 then Units.mk0 2 two_ne_zero else 1), 1))
        ((1 : ℂ), (0 : ℂ)) = ((1 : ℂ), (0 : ℂ)) ∧
      (forgetSecond.pullbackObj X).rep
        (strongIncl Unit 2 2 (1, (fun k _ => if k = 0 then Units.mk0 2 two_ne_zero else 1), 1))
        ((1 : ℂ), (0 : ℂ)) = ((2 : ℂ), (0 : ℂ)) := by
  constructor <;>
  · show charRep (entryChar 0) (entryChar 0) (restrictHom Unit 2 firstCopy _) _ = _
    rw [charRep_apply]
    simp [entryChar_apply, strongIncl, firstCopy]

/-- Example. The Koszul factorization of `x y` pulls back to the one with the same differential
and no correction at the forgotten copy. -/
theorem diff_koszul : ∃ (X : MixedFactorization space fun z => z.1 * z.2.1)
    (e : X.carrier ≃ₗ[ℂ] ℂ × ℂ), ∀ (z : space.Point) (w : X.carrier),
      e ((forgetSecond.pullbackObj X).diff ∅ z w) = (z.2.1 * (e w).2, z.1 * (e w).1) ∧
        (forgetSecond.pullbackObj X).diff {secondRoot} z w = 0 := by
  obtain ⟨X, e, hd⟩ : ∃ (X : MixedFactorization space fun z => z.1 * z.2.1)
      (e : X.carrier ≃ₗ[ℂ] ℂ × ℂ), ∀ T z w, e (X.diff T z w) =
        Forms.single ∅ (swapField (fun z => z.1) fun z => z.2.1) T z (e w) := by
    obtain ⟨X, e, -, -, hd⟩ := koszul_is_object
    exact ⟨(FurtherNotions.EquivariantSplit.unsplit space _ true).obj X, e, hd⟩
  refine ⟨X, e, fun z w => ⟨?_, ?_⟩⟩
  · rw [diff_empty forgetSecond X z w, hd, Forms.single_apply_self]
    rfl
  · rw [diff_forgotten forgetSecond X (b := secondRoot) second_notMem
      (Finset.mem_singleton_self _)]
    rfl

/-- The factorization of zero without differential by two copies of a character, with mixed
corrections allowed. -/
abbrev constantMixed (χ : H →* ℂˣ) (hχ : IsRegularChar χ)
    (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1) : MixedFactorization space 0 :=
  (FurtherNotions.EquivariantSplit.unsplit space _ true).obj (constantObject χ hχ hu)

theorem diff_constantMixed (χ : H →* ℂˣ) (hχ : IsRegularChar χ)
    (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1) :
    (constantMixed χ hχ hu).diff ∅ = fun _ => 0 :=
  diff_constantObject χ hχ hu

theorem diff_constantMixed_root (χ : H →* ℂˣ) (hχ : IsRegularChar χ)
    (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1) :
    (constantMixed χ hχ hu).diff {root} = 0 :=
  diff_constantObject_root χ hχ hu

/-- The one of the unit weights. -/
abbrev plainMixed : MixedFactorization space 0 :=
  constantMixed 1 isRegularChar_one fun _ => rfl

/-- The factorization of zero by the differential `1`, with mixed corrections allowed. -/
abbrev contractibleMixed : MixedFactorization space 0 :=
  (FurtherNotions.EquivariantSplit.unsplit space _ true).obj contractibleObject

/-- The zero map. -/
abbrev plainZero : plainMixed ⟶ plainMixed where
  field := 0
  homogeneous := BorelSpace.isHomogeneous_zero _
  comm m _ := by simp

/-- Example. The pullback does not collapse: the identity of the factorization of zero without
differential stays different from zero in the homotopy category. -/
theorem pullbackHomotopy_id_ne_zero :
    forgetSecond.pullbackHomotopy.map
        ((CategoryTheory.Quotient.functor _).map (𝟙 plainMixed)) ≠
      (CategoryTheory.Quotient.functor _).map (forgetSecond.pullback.map plainZero) := by
  intro e
  rw [map_pullbackHomotopy, forgetSecond.pullback.map_id] at e
  let p : twoCopies.Point := (((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ)) : space.Point)
  refine id_not_homotopic_zero_of_diff (f := forgetSecond.pullback.map plainZero)
    ?_ p ?_ (v := ((1 : ℂ), (0 : ℂ))) ?_ ((Quotient.functor_map_eq_iff _ _ _).1 e)
  · show forgetSecond.comap (0 : space.Field (ℂ × ℂ) (ℂ × ℂ)) = 0
    funext T z
    by_cases h : ∃ U : Finset (Root 2 1), T = U.map (Root.mapCopy forgetSecond.copies)
    · obtain ⟨U, rfl⟩ := h
      rw [BorelSpace.Morphism.comap, Forms.comap_apply_map]
      rfl
    · push Not at h
      rw [BorelSpace.Morphism.comap, Forms.comap_apply_of_forall_ne _ _ h]
      rfl
  · refine LinearMap.ext fun w => ?_
    show (forgetSecond.pullbackObj plainMixed).diff ∅ p w = 0
    rw [diff_empty forgetSecond plainMixed p w]
    exact LinearMap.congr_fun (congrFun (diff_constantObject 1 isRegularChar_one fun _ => rfl) _) w
  · intro h
    exact one_ne_zero (congrArg Prod.fst h)

/-! ### The projections `π₁₂` and `π₂₃` of `𝒳_3` to `𝒳_2` -/

section Projections

open OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

/-- The transition `g₁⁻¹ g₂` between the two copies seen by `π₁₂` and by `π₂₃`. -/
theorem transition_projections (z : (configurationSpace n 3).Point) :
    transition ((proj12 n).toFun z) = ((z.g 0)⁻¹ * z.g 1).val ∧
      transition ((proj23 n).toFun z) = ((z.g 1)⁻¹ * z.g 2).val :=
  ⟨rfl, rfl⟩

/-- The elementary matrix `1 + E₂₁`. -/
def lowerUnipotent : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [Matrix.det_fin_two])

/-- A point of `𝒳_3` where the first two group elements agree and the last differs. -/
def threeCopies : (configurationSpace 2 3).Point :=
  ⟨!![1, 2; 3, 4], ![1, 1, lowerUnipotent], ![!![0, 1; 0, 0], !![0, 2; 0, 0], 0], by
    simp [Fin.forall_fin_succ]⟩

/-- Example. The potentials pulled back along `π₁₂` and `π₂₃` are `-3` and `6` at a point; they
add up to the one pulled back along `π₁₃`. -/
theorem potential_projections :
    potential 2 ((proj12 2).toFun threeCopies) = -3 ∧
      potential 2 ((proj23 2).toFun threeCopies) = 6 ∧
      potential 2 ((proj13 2).toMorphism.toFun threeCopies) = 3 := by
  let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    (threeCopies.g k).val * threeCopies.Y k * ((threeCopies.g k)⁻¹).val
  have h : potential 2 ((proj12 2).toFun threeCopies) = -3 ∧
      potential 2 ((proj23 2).toFun threeCopies) = 6 := by
    constructor
    · show (threeCopies.X * (A 0 - A 1)).trace = -3
      simp [A, threeCopies, Matrix.trace_fin_two]
      norm_num
    · show (threeCopies.X * (A 1 - A 2)).trace = 6
      simp [A, threeCopies, Matrix.trace_fin_two]
      norm_num
  refine ⟨h.1, h.2, ?_⟩
  rw [← potential_proj_add 2 threeCopies, h.1, h.2]
  norm_num

/-- Example. The unit pulls back along `π₁₂` and `π₂₃` to factorizations whose differentials
contract with the entries below the diagonal of `g₁⁻¹ g₂` and of `g₂⁻¹ g₃`. -/
theorem diff_unit (n : ℕ) :
    ∃ (X : MixedFactorization (configurationSpace n 2) (potential n))
      (e : Module.Basis (Finset (Root n 2)) ℂ X.carrier), IsUnitFactorization X ∧
      ∀ (a : Root n 2), a.copy = 1 → ∀ z : (configurationSpace n 3).Point,
        e.repr (((proj12 n).pullbackObj X).diff ∅ z (e {a})) ∅ =
            ((z.g 0)⁻¹ * z.g 1).val a.col a.row ∧
          e.repr (((proj23 n).pullbackObj X).diff ∅ z (e {a})) ∅ =
            ((z.g 1)⁻¹ * z.g 2).val a.col a.row := by
  obtain ⟨X, hX⟩ := exists_isUnitFactorization n
  obtain ⟨e, -, -, hd, -⟩ := id hX
  refine ⟨X, e, hX, fun a ha z => ?_⟩
  have key : ∀ y : (configurationSpace n 2).Point,
      e.repr (X.diff ∅ y (e {a})) ∅ = transition y a.col a.row := fun y => by
    rw [hd y {a} ∅ (by simp)]
    simp [koszulCoeff, Forms.shuffle, unitRow, ha]
  exact ⟨(congrArg (fun w => e.repr w ∅) (diff_empty (proj12 n) X z (e {a}))).trans (key _),
    (congrArg (fun w => e.repr w ∅) (diff_empty (proj23 n) X z (e {a}))).trans (key _)⟩

/-- Example. At that point the unit pulled back along `π₁₂` and the one pulled back along `π₂₃`
differ in their differentials. -/
theorem diff_unit_two :
    ∃ (X : MixedFactorization (configurationSpace 2 2) (potential 2))
      (e : Module.Basis (Finset (Root 2 2)) ℂ X.carrier) (a : Root 2 2),
      e.repr (((proj12 2).pullbackObj X).diff ∅ threeCopies (e {a})) ∅ = 0 ∧
        e.repr (((proj23 2).pullbackObj X).diff ∅ threeCopies (e {a})) ∅ = 1 := by
  obtain ⟨X, e, -, h⟩ := diff_unit 2
  obtain ⟨h₁, h₂⟩ := h ⟨1, 0, 1, by decide⟩ rfl threeCopies
  exact ⟨X, e, _, h₁.trans (by simp [threeCopies]),
    h₂.trans (by simp [threeCopies, lowerUnipotent])⟩

/-- The determinant of one copy of the Borel subgroup. -/
def borelDet (k : Fin 2) : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂ where
  toFun h := (h.2.1 k : GL (Fin n) ℂ).val.det
  map_one' := by simp
  map_mul' g h := by simp

/-- The line on which the two copies act by the determinant of the copy `k`. -/
def detRep (k : Fin 2) : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ where
  toFun h := borelDet k h • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := LinearMap.ext fun v => by simp; ring

theorem isRationalRep_detRep (k : Fin 2) :
    IsRationalRep (regularFunctions (Fin n) ℂ) (detRep (n := n) k) := fun v =>
  smul_vec_mem_regularMaps (matrixDet_mem fun i j =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩)))) v

/-- The line of a determinant, as a factorization of zero. -/
def detLine (k : Fin 2) : MixedFactorization (configurationSpace n 2) 0 :=
  EquivariantFactorization.ofStrict (configurationSpace n 2) 0 (detRep k) (isRationalRep_detRep k)
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl) (fun _ => 0) (fun _ => Submodule.zero_mem _)
    (fun _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ => by simp)

theorem diff_detLine (k : Fin 2) : (detLine (n := n) k).diff = 0 := by
  show Forms.single ∅ (fun _ => 0) = 0
  funext T
  by_cases h : T = ∅
  · subst h; rw [Forms.single_apply_self]; rfl
  · rw [Forms.single_apply_ne h]; rfl

theorem borelDet_rootSubgroup (k : Fin 2) (a : Root n 2) (t : ℂ) :
    borelDet k (rootSubgroup (G := GL (Fin n) ℂ) a t) = 1 := by
  show (Function.update (1 : Fin 2 → borelSubgroup n) a.copy _ k : GL (Fin n) ℂ).val.det = 1
  by_cases h : k = a.copy
  · subst h
    rw [Function.update_self]
    exact Matrix.det_transvection_of_ne a.row a.col a.row_lt_col.ne t
  · simp [Function.update_of_ne h]

theorem det_transition_smul (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2) :
    (transition (h • z : ConfigPoint n 2)).det * borelDet 1 h =
      borelDet 0 h * (transition z).det := by
  have e : ((h • z).g 0)⁻¹ * (h • z).g 1 * (h.2.1 1 : GL (Fin n) ℂ) =
      (h.2.1 0 : GL (Fin n) ℂ) * ((z.g 0)⁻¹ * z.g 1) := by
    simp only [smul_g]
    group
  have e' := congrArg (fun u : GL (Fin n) ℂ => u.val.det) e
  simpa [transition, borelDet, Matrix.det_mul] using e'

theorem det_transition_rootSubgroup (a : Root n 2) (t : ℂ) (z : ConfigPoint n 2) :
    (transition (rootSubgroup (G := GL (Fin n) ℂ) a t • z : ConfigPoint n 2)).det =
      (transition z).det := by
  have h := det_transition_smul (rootSubgroup a t) z
  rwa [borelDet_rootSubgroup, borelDet_rootSubgroup, mul_one, one_mul] at h

theorem det_transition_mem :
    (fun z => (transition z).det) ∈ (configurationSpace n 2).ring := by
  show (fun z : ConfigPoint n 2 => (((z.g 0)⁻¹ * z.g 1).val).det) ∈ configRing n 2
  convert Subalgebra.mul_mem _ (detInv_mem_configRing (n := n) (ℓ := 2) 0)
    (matrixDet_mem (g_mem_configRing (n := n) (ℓ := 2) 1)) using 1
  funext z
  simp [Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv]

/-- If the unipotent radicals fix the vectors, the total operator without differential kills
invariant functions. -/
theorem totalOp_invariant {ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W) {d : S.Field W W} (hd : d = 0)
    (hρ : ∀ a t (w : W), ρ (rootSubgroup a t) w = w) {g : S.Point → W}
    (hg : ∀ (a : Root n ℓ) t z, g (rootSubgroup (G := G) a t • z) = g z) :
    S.totalOp ρ σ d (Forms.single ∅ g) = 0 := by
  have hlie : ∀ a : Root n ℓ, S.lieForm ρ a (Forms.single ∅ g) = 0 := fun a => by
    funext T
    by_cases h : T = ∅
    · subst h
      rw [BorelSpace.lieForm, Forms.single_apply_self, BorelSpace.lie]
      refine (congrArg curveDeriv (funext fun t => funext fun z => ?_)).trans
        (curveDeriv_const g)
      rw [BorelSpace.mapRep_apply, rootSubgroup_inv, hg, hρ]
    · rw [BorelSpace.lieForm, Forms.single_apply_ne h]
      exact BorelSpace.lie_zero _
  have hbr : ∀ a : Root n ℓ, S.bracketForm a (Forms.single ∅ g) = 0 := fun a => by
    rw [BorelSpace.bracketForm]
    exact Finset.sum_eq_zero fun j _ => by simp [Forms.int_single, Forms.ext]
  rw [hd, BorelSpace.totalOp, BorelSpace.zero_act, add_zero, BorelSpace.ce, BorelSpace.ceOn]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [hlie a, hbr a, Forms.ext]

theorem detRep_rootSubgroup (k : Fin 2) (a : Root n 2) (t : ℂ) (w : ℂ) :
    detRep (n := n) k (rootSubgroup a t) w = w := by
  show borelDet k (rootSubgroup a t) * w = w
  rw [borelDet_rootSubgroup, one_mul]

/-- Multiplication by `det (g₁⁻¹ g₂)`, without forms. -/
def detField : (configurationSpace n 2).Field ℂ ℂ :=
  Forms.single ∅ fun z => (transition z).det • LinearMap.id

theorem detField_homogeneous : (configurationSpace n 2).IsHomogeneous (detRep 1) LinearMap.id
    (detRep 0) LinearMap.id 0 (detField (n := n)) where
  regular T v := by
    by_cases h : T = ∅
    · subst h
      simpa [detField, Forms.single_apply_self] using smul_vec_mem_regularMaps det_transition_mem v
    · simp only [detField, Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  parity T z v := by
    by_cases h : T = ∅
    · subst h; simp
    · simp [detField, Forms.single_apply_ne h]
  equivariant s T z v := by
    by_cases h : T = ∅
    · subst h
      simp only [detField, Forms.single_apply_self, monomialWeight_empty, MonoidHom.one_apply,
        Units.val_one, zpow_zero, mul_one, one_smul]
      show (transition (strongIncl _ n 2 s • (z : ConfigPoint n 2) : ConfigPoint n 2)).det *
          (borelDet 1 (strongIncl _ n 2 s) * v) =
        borelDet 0 (strongIncl _ n 2 s) * ((transition z).det * v)
      rw [← mul_assoc]
      erw [det_transition_smul]
      rw [mul_assoc]
    · simp [detField, Forms.single_apply_ne h]

theorem detField_comm {m : Finset (Root n 2) → (configurationSpace n 2).Point → ℂ}
    (hm : m ∈ (configurationSpace n 2).cochains ℂ) :
    (configurationSpace n 2).act LinearMap.id LinearMap.id detField
        ((configurationSpace n 2).totalOp (detRep 1) LinearMap.id 0 m) =
      (configurationSpace n 2).totalOp (detRep 0) LinearMap.id 0
        ((configurationSpace n 2).act LinearMap.id LinearMap.id detField m) := by
  refine EquivariantFactorization.comm_of_const (isRationalRep_detRep 1) (isRationalRep_detRep 0)
    (fun _ => rfl) (fun _ => rfl) detField_homogeneous.regular detField_homogeneous.parity
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun v => ?_) m hm
  have e : (configurationSpace n 2).act LinearMap.id LinearMap.id detField
      (Forms.single ∅ fun _ => v) = Forms.single ∅ fun z => (transition z).det * v := by
    rw [detField, BorelSpace.act, Forms.single_empty_mul]
    funext T z
    by_cases h : T = ∅
    · subst h; simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]
  rw [totalOp_invariant (detRep 1) _ rfl (detRep_rootSubgroup 1) fun _ _ _ => rfl, e,
    totalOp_invariant (detRep 0) _ rfl (detRep_rootSubgroup 0)
      fun a t z => congrArg (· * v) (det_transition_rootSubgroup a t z)]
  exact BorelSpace.act_zero _

/-- Multiplication by `det (g₁⁻¹ g₂)`, a map between two different lines. -/
def detHom : detLine (n := n) 1 ⟶ detLine 0 where
  field := detField
  homogeneous := detField_homogeneous
  comm m hm := by
    show (configurationSpace n 2).act LinearMap.id LinearMap.id detField
        ((configurationSpace n 2).totalOp (detRep 1) LinearMap.id (detLine 1).diff m) =
      (configurationSpace n 2).totalOp (detRep 0) LinearMap.id (detLine 0).diff
        ((configurationSpace n 2).act LinearMap.id LinearMap.id detField m)
    rw [diff_detLine, diff_detLine]
    exact detField_comm hm

theorem detHom_field (z : (configurationSpace n 2).Point) :
    (detHom (n := n)).field ∅ z = (transition z).det • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
  by
    show detField ∅ z = _
    rw [detField, Forms.single_apply_self]

/-- Homotopic maps of pulled back lines agree without forms. -/
theorem field_empty_of_homotopic (φ : BorelSpace.Morphism (configurationSpace n 3)
      (configurationSpace n 2)) {f g : φ.pullbackObj (detLine (n := n) 1) ⟶ φ.pullbackObj (detLine 0)}
    (h : EquivariantFactorization.homotopic f g) (z : (configurationSpace n 3).Point)
    (v : (φ.pullbackObj (detLine (n := n) 1)).carrier) :
    f.field ∅ z v = g.field ∅ z v := by
  obtain ⟨k, -, e⟩ := h
  have hd : ∀ (i : Fin 2) (y : (configurationSpace n 3).Point) w,
      (φ.pullbackObj (detLine i)).diff ∅ y w = 0 := fun i y w => by
    rw [diff_empty φ (detLine i) y w, diff_detLine]
    rfl
  have ht : ∀ (i : Fin 2) m, (φ.pullbackObj (detLine i)).total m ∅ z = 0 := fun i m => by
    show (configurationSpace n 3).ce _ m ∅ z + (configurationSpace n 3).act _ _ _ m ∅ z = 0
    rw [ce_empty, act_empty_apply, hd, add_zero]
  have h1 := congrFun (congrFun (e _ (BorelSpace.const_mem_cochains v)) ∅) z
  rw [Pi.add_apply, Pi.add_apply, ht, act_empty_apply, act_empty_apply, ht, map_zero, add_zero,
    Forms.single_apply_self] at h1
  exact sub_eq_zero.1 h1

/-- Example. Whatever map represents its image on the homotopy category, `det (g₁⁻¹ g₂)` goes to
multiplication by `det (g₁⁻¹ g₂)` along `π₁₂` and by `det (g₂⁻¹ g₃)` along `π₂₃`. -/
theorem pullbackHomotopy_detHom
    (f : (proj12 n).pullbackObj (detLine 1) ⟶ (proj12 n).pullbackObj (detLine 0))
    (g : (proj23 n).pullbackObj (detLine 1) ⟶ (proj23 n).pullbackObj (detLine 0))
    (hf : (proj12 n).pullbackHomotopy.map ((CategoryTheory.Quotient.functor _).map detHom) =
      (CategoryTheory.Quotient.functor _).map f)
    (hg : (proj23 n).pullbackHomotopy.map ((CategoryTheory.Quotient.functor _).map detHom) =
      (CategoryTheory.Quotient.functor _).map g)
    (z : (configurationSpace n 3).Point) (v : ℂ) :
    f.field ∅ z v = (((z.g 0)⁻¹ * z.g 1).val).det * v ∧
      g.field ∅ z v = (((z.g 1)⁻¹ * z.g 2).val).det * v := by
  have key : ∀ φ : BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2),
      ∀ f : φ.pullbackObj (detLine 1) ⟶ φ.pullbackObj (detLine 0),
      φ.pullbackHomotopy.map ((CategoryTheory.Quotient.functor _).map detHom) =
        (CategoryTheory.Quotient.functor _).map f →
      f.field ∅ z v = (transition (φ.toFun z)).det * v := fun φ f hf => by
    rw [map_pullbackHomotopy] at hf
    rw [← field_empty_of_homotopic φ ((Quotient.functor_map_eq_iff _ _ _).1 hf) z v]
    show φ.comap detHom.field ∅ z v = _
    rw [← Finset.map_empty (Root.mapCopy (n := n) φ.copies), BorelSpace.Morphism.comap,
      Forms.comap_apply_map]
    show detHom.field ∅ (φ.toFun z) v = _
    rw [detHom_field]
    rfl
  exact ⟨key _ f hf, key _ g hg⟩

/-- Example. Along `π₁₂` the image of that map is not zero. -/
theorem pullbackHomotopy_detHom_ne_zero
    (o : (proj12 n).pullbackObj (detLine 1) ⟶ (proj12 n).pullbackObj (detLine 0))
    (ho : o.field = 0) :
    (proj12 n).pullbackHomotopy.map ((CategoryTheory.Quotient.functor _).map detHom) ≠
      (CategoryTheory.Quotient.functor _).map o := by
  intro e
  let p : (configurationSpace n 3).Point := ⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩
  have h := (pullbackHomotopy_detHom o ((proj23 n).pullback.map detHom) e
    (map_pullbackHomotopy _ _) p 1).1
  rw [ho] at h
  change (0 : ℂ) = _ at h
  simp [p] at h

end Projections

end MatrixFactorization.PullbackSanity


end
