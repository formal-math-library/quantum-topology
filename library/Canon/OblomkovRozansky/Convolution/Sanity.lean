import Canon.Lemmas.FurtherTheory.OblomkovSlice.Convolution
import Canon.Lemmas.OblomkovRozansky.BraidRelationsConcrete
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalCategory
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.OblomkovRozansky.InverseRelation
import Canon.Lemmas.OblomkovRozansky.UnitLaw
import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixStabilisation
import Canon.MatrixFactorization.Equivariant.Push.Sanity
import Canon.MatrixFactorization.Equivariant.Strict
import Canon.OblomkovRozansky.Convolution
import Canon.OblomkovRozansky.Generators.Sanity

/-!
# Tests for the convolution of Oblomkov and Rozansky

* The projection that forgets a copy keeps the matrix and the other two copies, in their order.
  It pulls the potential back to the difference of the two kept terms, is undone by the closure
  map, and its fibre is the forgotten copy of `G × 𝔫` with the action of that copy of `B`.
* The projections send the framed points of `𝒳₃` onto those of `𝒳₂`; the preimage under `π₁₃` is
  larger, the framed condition on the middle copy being extra.
* For `GL₁` the potential vanishes and a character of the first copy of `B` is a factorization.
  Its convolution with the trivial one is non-zero, the first copy acts on it by that character
  and the second trivially: the left factor keeps the left copy.
* The differential before the quotient is that of the left factor plus the signed one of the
  right, the forms of the middle copy add to the parity and lower the `t`-weight, and on the slice
  `g₁ = 1` the three projections are the maps of the source's slice.
* In every rank the factorization of the identity braid is a two-sided unit and the convolution is
  associative.  In rank two, where the potential is not zero and the unipotent radical of the
  middle copy is not trivial, the square of that unit of rank four is the unit.
* If the corrections of the factors involve one copy of `𝔫` each, as in the source, those of the
  convolution are the left one of the left factor and the right one of the right factor.
* The derived quotient by the middle copy: for `GL₁`, where the fibre is one free orbit, the ranks
  of the factors multiply; vectors fixed by the group give a fixed constant function; and the
  differential takes a function on the fibre to its derivatives along the roots.
* The pullback from the slice of the action of `G` is an equivalence that carries the convolution of
  the slice to this one.
* The crossings satisfy the relations of the braid group.
-/

noncomputable section

open CategoryTheory MatrixFactorization TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.ConvolutionSanity

/-- `π₁₂` keeps the first two copies, `π₂₃` the last two, `π₁₃` the outer two. -/
theorem projection_values (n : ℕ) (z : (configurationSpace n 3).Point) :
    (((forgetCopy n 2 2).toMorphism.toFun z).g 0 = z.g 0 ∧
        ((forgetCopy n 2 2).toMorphism.toFun z).g 1 = z.g 1) ∧
      (((forgetCopy n 2 0).toMorphism.toFun z).Y 0 = z.Y 1 ∧
          ((forgetCopy n 2 0).toMorphism.toFun z).Y 1 = z.Y 2) ∧
      (((forgetCopy n 2 1).toMorphism.toFun z).g 0 = z.g 0 ∧
        ((forgetCopy n 2 1).toMorphism.toFun z).g 1 = z.g 2) ∧
      ((forgetCopy n 2 1).toMorphism.toFun z).X = z.X :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- The potential of `𝒳₂` for `GL₁` vanishes. -/
theorem potential_one (z : (configurationSpace 1 2).Point) : potential 1 z = 0 := by
  have hY : ∀ k, z.Y k = 0 := fun k => by
    ext i j
    rw [Subsingleton.elim i j]
    exact z.Y_strict k j j le_rfl
  simp [potential, hY]

/-- The entry of the first copy of `B` for `GL₁`. -/
def firstEntry : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂ where
  toFun h := (h.2.1 0 : GL (Fin 1) ℂ).val 0 0
  map_one' := by simp
  map_mul' g h := by simp [Matrix.mul_apply]

/-- The factorization on `ℂ` given by a regular character of the group for `GL₁`. -/
def characterObj (χ : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂ)
    (hχ : (fun h => χ h) ∈ equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2) :
    MixedFactorization (configurationSpace 1 2) (potential 1) :=
  EquivariantFactorization.ofStrict (configurationSpace 1 2) _
    (W := ℂ) { toFun := fun h => χ h • LinearMap.id
               map_one' := by simp [Module.End.one_eq_id]
               map_mul' := fun g h => LinearMap.ext fun v => by simp; ring }
    (fun v => smul_vec_mem_regularMaps hχ v) LinearMap.id (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ _ => by simp) (fun z w => by simp [potential_one z])

/-- The character of the first copy, as a factorization. -/
def leftObj : MixedFactorization (configurationSpace 1 2) (potential 1) :=
  characterObj firstEntry (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩))))

/-- The trivial character, as a factorization. -/
def trivialObj : MixedFactorization (configurationSpace 1 2) (potential 1) :=
  characterObj 1 (Subalgebra.one_mem _)

/-- The convolution is not zero. -/
theorem exists_ne_zero : ∃ w : (convolutionObj leftObj trivialObj).carrier, w ≠ 0 := by
  let u₀ : TensorProduct ℂ ℂ ℂ := TensorProduct.tmul ℂ (1 : ℂ) (1 : ℂ)
  let u : (convolutionKernel leftObj trivialObj).carrier := u₀
  have hu₀ : u₀ ≠ 0 := fun h => by
    simpa [u₀] using congrArg (TensorProduct.lid ℂ ℂ) h
  have hu : u ≠ 0 := hu₀
  refine ⟨⟨fun _ _ => u, fun _ => const_mem_regularMaps u, fun c => ?_⟩,
    fun h => hu (congrFun (congrFun (congrArg Subtype.val h) ∅) ⟨⟨0, fun _ => 1, fun _ => 0,
      fun _ _ _ _ => rfl⟩, rfl⟩)⟩
  funext V y
  obtain rfl : V = ∅ := Finset.eq_empty_of_forall_notMem fun a =>
    absurd a.row_lt_col (by simp [Subsingleton.elim a.row a.col])
  rw [BorelSpace.Projection.torusAction, Finset.map_empty, monomialWeight_empty,
    MonoidHom.one_apply, Units.val_one, one_smul]
  refine (TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ (TensorProduct.tmul ℂ) ?_ ?_)
  · show (borelDiag (Function.update (1 : Fin 3 → Fin 1 → ℂˣ) 1 c
      ((2 : Fin 3).succAbove (0 : Fin 2))) : GL (Fin 1) ℂ).val 0 0 * (1 : ℂ) = 1
    have h : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
    simp [h, Function.update]
  · exact one_mul (1 : ℂ)

/-- Only forms invariant under the torus of the middle copy are kept: with the character on the
left copy of the right factor, which is the middle one, the constants are not in the convolution. -/
theorem constants_not_invariant :
    (fun _ _ => TensorProduct.tmul ℂ (1 : ℂ) (1 : ℂ)) ∉
      (proj13 1).fibreModule (convolutionKernel trivialObj leftObj).rep := by
  intro h
  let u₀ : TensorProduct ℂ ℂ ℂ := TensorProduct.tmul ℂ (1 : ℂ) (1 : ℂ)
  let y : (proj13 1).fibre.Point :=
    ⟨⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩, rfl⟩
  let c : Fin 1 → ℂˣ := fun _ => Units.mk0 2 two_ne_zero
  have e := congrFun (congrFun (h.2 c) ∅) y
  change (monomialWeight (GL (Fin 1) ℂ) ((∅ : Finset (Root 1 1)).map (Root.inner (proj13 1).copy))
      (copyTorus _ (proj13 1).copy c) : ℂ) • _ = _ at e
  rw [Finset.map_empty, monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_smul] at e
  have e₂ : u₀ = TensorProduct.tmul ℂ (1 : ℂ) (2 : ℂ) := by
    refine e.symm.trans ((TensorProduct.map_tmul _ _ _ _).trans ?_)
    refine congrArg₂ (TensorProduct.tmul ℂ) (one_mul (1 : ℂ)) ?_
    show (borelDiag (Function.update (1 : Fin 3 → Fin 1 → ℂˣ) 1 c
      ((0 : Fin 3).succAbove (0 : Fin 2))) : GL (Fin 1) ℂ).val 0 0 * (1 : ℂ) = (2 : ℂ)
    have h' : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
    simp [h', c]
  have : (1 : ℂ) = 2 := by simpa [u₀] using congrArg (TensorProduct.lid ℂ ℂ) e₂
  norm_num at this

/-- In the convolution the first copy of `B` acts through the first copy on the left factor and
the second through the last copy on the right one. -/
theorem left_factor_keeps_left_copy (b : borelSubgroup 1)
    (w : (convolutionObj leftObj trivialObj).carrier) :
    (convolutionObj leftObj trivialObj).rep ((1, ![b, 1], 1) : EquivGroup _ 1 2) w =
        (b : GL (Fin 1) ℂ).val 0 0 • w ∧
      (convolutionObj leftObj trivialObj).rep ((1, ![1, b], 1) : EquivGroup _ 1 2) w = w := by
  have key : ∀ (s : EquivGroup (GL (Fin 1) ℂ) 1 2), s.1 = 1 → s.2.2 = 1 →
      ∀ u : (convolutionKernel leftObj trivialObj).carrier,
      (convolutionKernel leftObj trivialObj).rep (extendHom _ 1 (proj13 1).copy s) u =
        (s.2.1 0 : GL (Fin 1) ℂ).val 0 0 • u := fun s hG ht u => by
    have : (convolutionKernel leftObj trivialObj).rep (extendHom _ 1 (proj13 1).copy s) =
        (s.2.1 0 : GL (Fin 1) ℂ).val 0 0 • LinearMap.id := by
      refine TensorProduct.ext' fun (a : ℂ) (c : ℂ) => ?_
      have h₁ : leftObj.rep (restrictHom (GL (Fin 1) ℂ) 1 (proj12 1).copies
          (extendHom _ 1 (proj13 1).copy s)) a = (s.2.1 0 : GL (Fin 1) ℂ).val 0 0 * a := by
        show (Fin.insertNth (α := fun _ => borelSubgroup 1) (1 : Fin 3) 1 s.2.1
            ((2 : Fin 3).succAbove (0 : Fin 2)) : GL (Fin 1) ℂ).val 0 0 * a =
          (s.2.1 0 : GL (Fin 1) ℂ).val 0 0 * a
        rw [show (2 : Fin 3).succAbove (0 : Fin 2) =
            (1 : Fin 3).succAbove (0 : Fin 2) from by decide,
          Fin.insertNth_apply_succAbove]
      have h₂ : trivialObj.rep (restrictHom (GL (Fin 1) ℂ) 1 (proj23 1).copies
          (extendHom _ 1 (proj13 1).copy s)) c = c := one_mul (c : ℂ)
      refine (TensorProduct.map_tmul _ _ a c).trans ?_
      show TensorProduct.tmul ℂ (leftObj.rep _ a) (trivialObj.rep _ c) = _
      erw [h₁, h₂]
      rfl
    exact LinearMap.congr_fun this u
  have hfix : ∀ (s : EquivGroup (GL (Fin 1) ℂ) 1 2), s.1 = 1 → s.2.2 = 1 →
      ∀ y : (proj13 1).fibre.Point, (extendHom _ 1 (proj13 1).copy s)⁻¹ • y = y :=
    fun s hG ht y => by
      have e : restrictHom (GL (Fin 1) ℂ) 1 (innerCopy (1 : Fin 3))
          (extendHom _ 1 (proj13 1).copy s)⁻¹ = 1 := by
        refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
        · simp [restrictHom, extendHom, hG]
        · simp [restrictHom, extendHom, innerCopy, forgetCopy]
        · simp [restrictHom, extendHom, ht]
      obtain ⟨z, hz⟩ := y
      refine Subtype.ext ?_
      show restrictHom (GL (Fin 1) ℂ) 1 (innerCopy (1 : Fin 3))
          (extendHom _ 1 (proj13 1).copy s)⁻¹ • z = z
      rw [e, one_smul]
  have main : ∀ (s : EquivGroup (GL (Fin 1) ℂ) 1 2), s.1 = 1 → s.2.2 = 1 →
      (convolutionObj leftObj trivialObj).rep s w = (s.2.1 0 : GL (Fin 1) ℂ).val 0 0 • w :=
    fun s hG ht => Subtype.ext (funext fun V => funext fun y => by
      show ((s.2.2.2 : ℂ)⁻¹ ^ V.card) •
        (convolutionKernel leftObj trivialObj).rep _ (w.1 V ((extendHom _ 1 _ s)⁻¹ • y)) = _
      rw [hfix s hG ht, key s hG ht, ht]
      simp only [Prod.snd_one, Units.val_one, inv_one, one_pow, one_smul]
      rfl)
  exact ⟨main _ rfl rfl, (main _ rfl rfl).trans (by simp)⟩

/-- The functor on homotopy categories has the same values, in the same order. -/
theorem functor_keeps_left_copy (b : borelSubgroup 1)
    (w : ((convolution 1).obj ((CategoryTheory.Quotient.functor _).obj leftObj,
      (CategoryTheory.Quotient.functor _).obj trivialObj)).as.carrier) :
    ((convolution 1).obj ((CategoryTheory.Quotient.functor _).obj leftObj,
      (CategoryTheory.Quotient.functor _).obj trivialObj)).as.rep
        ((1, ![b, 1], 1) : EquivGroup _ 1 2) w = (b : GL (Fin 1) ℂ).val 0 0 • w :=
  (left_factor_keeps_left_copy b w).1

/-- In every rank the factorization of the identity braid exists and is a two-sided unit. -/
theorem exists_unit (n : ℕ) :
    ∃ U : MixedFactorization (configurationSpace n 2) (potential n), IsUnitFactorization U ∧
      ∀ X : ConvolutionCategory n,
        Nonempty ((convolution n).obj ((homotopyClass n).obj U, X) ≅ X) ∧
          Nonempty ((convolution n).obj (X, (homotopyClass n).obj U) ≅ X) := by
  obtain ⟨U, hU⟩ := exists_isUnitFactorization n
  obtain ⟨el⟩ := hU.nonempty_leftUnitor
  obtain ⟨er⟩ := hU.nonempty_rightUnitor
  exact ⟨U, hU, fun X => ⟨⟨el.app X⟩, ⟨er.app X⟩⟩⟩

/-- The convolution is associative up to homotopy equivalence. -/
theorem associative (n : ℕ)
    (X Y Z : MixedFactorization (configurationSpace n 2) (potential n)) :
    Nonempty ((homotopyClass n).obj (convolutionObj (convolutionObj X Y) Z) ≅
      (homotopyClass n).obj (convolutionObj X (convolutionObj Y Z))) :=
  ⟨(homotopyClass n).mapIso (associatorConstant X Y Z).iso⟩

/-- The potential of `𝒳₂` for `GL₂` is not zero. -/
theorem potential_two_ne_zero : ∃ z : (configurationSpace 2 2).Point, potential 2 z ≠ 0 := by
  refine ⟨⟨!![0, 0; 1, 0], fun _ => 1, ![!![0, 1; 0, 0], 0], fun k i j hij => ?_⟩, ?_⟩
  · fin_cases k <;> fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  · simp [potential, Matrix.trace, Fin.sum_univ_two]

/-- For `GL₂` the unit has rank four and its square is the unit. -/
theorem unit_two_square :
    ∃ U : MixedFactorization (configurationSpace 2 2) (potential 2),
      Module.finrank ℂ U.carrier = 4 ∧
        Nonempty ((homotopyClass 2).obj (convolutionObj U U) ≅ (homotopyClass 2).obj U) := by
  obtain ⟨U, hU, h⟩ := exists_unit 2
  exact ⟨U, (GeneratorsSanity.unit_two hU).1, (h ((homotopyClass 2).obj U)).1⟩

/-- On the homotopy categories the constants in the convolution of two trivial characters are
even. -/
theorem constants_even :
    ∃ w : ((convolution 1).obj ((CategoryTheory.Quotient.functor _).obj trivialObj,
        (CategoryTheory.Quotient.functor _).obj trivialObj)).as.carrier, w ≠ 0 ∧
      ((convolution 1).obj ((CategoryTheory.Quotient.functor _).obj trivialObj,
        (CategoryTheory.Quotient.functor _).obj trivialObj)).as.sign w = w := by
  let u₀ : TensorProduct ℂ ℂ ℂ := TensorProduct.tmul ℂ (1 : ℂ) (1 : ℂ)
  let u : (convolutionKernel trivialObj trivialObj).carrier := u₀
  have hu : u ≠ 0 := fun h => by
    have h₀ : u₀ = 0 := h
    simpa [u₀] using congrArg (TensorProduct.lid ℂ ℂ) h₀
  have hV : ∀ V : Finset (Root 1 1), V = ∅ := fun V => Finset.eq_empty_of_forall_notMem fun a =>
    absurd a.row_lt_col (by simp [Subsingleton.elim a.row a.col])
  have hm : (fun _ _ => u) ∈
      (proj13 1).fibreModule (convolutionKernel trivialObj trivialObj).rep := by
    refine ⟨fun _ => const_mem_regularMaps u, fun c => ?_⟩
    funext V y
    obtain rfl := hV V
    rw [BorelSpace.Projection.torusAction, Finset.map_empty, monomialWeight_empty,
      MonoidHom.one_apply, Units.val_one, one_smul]
    exact (TensorProduct.map_tmul _ _ _ _).trans
      (congrArg₂ (TensorProduct.tmul ℂ) (one_mul (1 : ℂ)) (one_mul (1 : ℂ)))
  refine ⟨⟨_, hm⟩, fun h => hu (congrFun (congrFun (congrArg Subtype.val h) ∅)
    ⟨⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩, rfl⟩), Subtype.ext ?_⟩
  funext V y
  obtain rfl := hV V
  show (-1 : ℂ) ^ 0 • TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) LinearMap.id u₀ = u₀
  simp

variable {n : ℕ}

/-- Before the quotient the differentials of the two factors are added, the right one with the
sign of the left element, each read on its pair of copies. -/
theorem kernel_diff (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    (z : (configurationSpace n 3).Point) (w : X.carrier) (v : Y.carrier) :
    (convolutionKernel X Y).diff ∅ z (TensorProduct.tmul ℂ w v) =
      TensorProduct.tmul ℂ (X.diff ∅ ((forgetCopy n 2 2).toMorphism.toFun z) w) v +
        TensorProduct.tmul ℂ (X.sign w) (Y.diff ∅ ((forgetCopy n 2 0).toMorphism.toFun z) v) := by
  have h : ∀ (P : BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2))
      (Z : MixedFactorization (configurationSpace n 2) (potential n)),
      (P.pullbackObj Z).diff ∅ z = Z.diff ∅ (P.toFun z) := fun P Z => by
    show Forms.comap (Root.mapCopy P.copies) P.toFun Z.diff ∅ z = _
    exact congrFun (Forms.comap_apply_map P.toFun Z.diff ∅) z
  refine congrArg₂ (· + ·) (congrArg (fun a : X.carrier => TensorProduct.tmul ℂ a v) ?_)
    (congrArg₂ (TensorProduct.tmul ℂ) ?_ ?_)
  · exact LinearMap.congr_fun (h (proj12 n) X) w
  · exact LinearMap.congr_fun (pow_one X.sign) w
  · exact LinearMap.congr_fun (h (proj23 n) Y) v

/-- The total differential of the convolution is, on forms, the Chevalley–Eilenberg differential
and the action of the differential of the two factors on `𝒳_3`. -/
theorem total_convolution (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    {m : Finset (Root n 2) → (configurationSpace n 2).Point →
      (proj13 n).fibreModule (convolutionKernel X Y).rep}
    (hm : m ∈ (configurationSpace n 2).cochains
      ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    let x := (proj13 n).flattenFibre (convolutionKernel X Y).rep m
    (proj13 n).flattenFibre (convolutionKernel X Y).rep ((convolutionObj X Y).total m) =
      (configurationSpace n 3).ce (convolutionKernel X Y).rep x +
        (configurationSpace n 3).act (convolutionKernel X Y).sign (convolutionKernel X Y).sign
          (convolutionKernel X Y).diff x :=
  flatten_total_convolution X Y hm

/-- The parity of the convolution is that of the two factors plus the degree of the form of the
middle copy, with no shift. -/
theorem sign_convolution (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    (w : (convolutionObj X Y).carrier) (V : Finset (Root n 1)) (y : (proj13 n).fibre.Point) :
    Subtype.val (p := (· ∈ (proj13 n).fibreModule (convolutionKernel X Y).rep))
        ((convolutionObj X Y).sign w) V y =
      (-1 : ℂ) ^ V.card • TensorProduct.map X.sign Y.sign (w.1 V y) :=
  rfl

/-- The torus `T_sc` acts on a pure value through the two factors, and on each generator of the
forms of the middle copy by `μ⁻¹`. -/
theorem scalars_convolution (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    (c : ℂˣ × ℂˣ) (w : (convolutionObj X Y).carrier) (V : Finset (Root n 1))
    (y : (proj13 n).fibre.Point) (u : X.carrier) (v : Y.carrier)
    (hw : w.1 V ((extendHom (GL (Fin n) ℂ) n (proj13 n).copy
      (1, 1, c))⁻¹ • y) = TensorProduct.tmul ℂ u v) :
    Subtype.val (p := (· ∈ (proj13 n).fibreModule (convolutionKernel X Y).rep))
        ((convolutionObj X Y).rep ((1, 1, c) : EquivGroup (GL (Fin n) ℂ) n 2) w) V y =
      ((c.2 : ℂ)⁻¹ ^ V.card) • TensorProduct.tmul ℂ (X.rep (1, 1, c) u) (Y.rep (1, 1, c) v) := by
  have h : ∀ k : Fin 3, restrictHom (GL (Fin n) ℂ) n (Fin.succAboveOrderEmb k)
      (extendHom (GL (Fin n) ℂ) n (proj13 n).copy (1, 1, c)) = (1, 1, c) := fun k => by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
    show Fin.insertNth (α := fun _ => borelSubgroup n) (1 : Fin 3) 1 1 (k.succAbove j) = 1
    cases (k.succAbove j) using Fin.succAboveCases (1 : Fin 3) <;> simp
  show ((c.2 : ℂ)⁻¹ ^ V.card) • (convolutionKernel X Y).rep _ (w.1 V _) = _
  rw [hw]
  congr 1
  refine (TensorProduct.map_tmul _ _ u v).trans ?_
  show TensorProduct.tmul ℂ (X.rep (restrictHom _ n (Fin.succAboveOrderEmb 2) _) u)
    (Y.rep (restrictHom _ n (Fin.succAboveOrderEmb 0) _) v) = _
  rw [h, h]

/-- In the coordinates `(g₁⁻¹ X g₁, g₁⁻¹ g₂)` of the slice the projections are those of the
source: `π₁₃` multiplies the two transition matrices and keeps the matrix of the first copy,
`π₂₃` moves it to the second. -/
theorem slice_projections (z : (configurationSpace n 3).Point) :
    let z₁₂ := (forgetCopy n 2 2).toMorphism.toFun z
    let z₂₃ := (forgetCopy n 2 0).toMorphism.toFun z
    let z₁₃ := (forgetCopy n 2 1).toMorphism.toFun z
    transition z₁₃ = transition z₁₂ * transition z₂₃ ∧ framedX z₁₃ = framedX z₁₂ ∧
      transition z₁₂ * framedX z₂₃ = framedX z₁₂ * transition z₁₂ := by
  refine ⟨?_, rfl, ?_⟩
  · show ((z.g 0)⁻¹ * z.g 2).val = ((z.g 0)⁻¹ * z.g 1).val * ((z.g 1)⁻¹ * z.g 2).val
    simp [Matrix.mul_assoc]
  · show ((z.g 0)⁻¹ * z.g 1).val * (((z.g 1)⁻¹).val * z.X * (z.g 1).val) =
      ((z.g 0)⁻¹).val * z.X * (z.g 0).val * ((z.g 0)⁻¹ * z.g 1).val
    simp [Matrix.mul_assoc]

/-- On the slice `g₁ = 1` the equations of the unit are the entries below the diagonal of `X` and
of `g₂`. -/
theorem unit_rows_slice (z : (configurationSpace n 2).Point) (hz : z.g 0 = 1) (a : Root n 2) :
    unitRow a z = if a.copy = 0 then z.X a.col a.row else (z.g 1).val a.col a.row := by
  simp [unitRow, framedX, transition, hz]

/-- Every factorization of the identity braid, with those equations, is a unit on both sides. -/
theorem unit_law {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (X : ConvolutionCategory n) :
    Nonempty ((convolution n).obj ((homotopyClass n).obj U, X) ≅ X) ∧
      Nonempty ((convolution n).obj (X, (homotopyClass n).obj U) ≅ X) := by
  obtain ⟨el⟩ := hU.nonempty_leftUnitor
  obtain ⟨er⟩ := hU.nonempty_rightUnitor
  exact ⟨⟨el.app X⟩, ⟨er.app X⟩⟩

/-- The Koszul matrix with first column the entries below the diagonal of `g₁⁻¹ X g₁` and of
`g₁⁻¹ g₂` is a unit on both sides. -/
theorem unit_matrix_law (n : ℕ) (X : ConvolutionCategory n) :
    HasUnitMatrix (unitMatrixFactorization n) ∧
      Nonempty ((convolution n).obj ((homotopyClass n).obj (unitMatrixFactorization n), X) ≅ X) ∧
        Nonempty ((convolution n).obj (X, (homotopyClass n).obj (unitMatrixFactorization n)) ≅ X) :=
  ⟨hasUnitMatrix_unitMatrixFactorization n,
    unit_law (isUnitFactorization_unitMatrixFactorization n) X⟩

/-! ### The projections, their fibres and the framed points -/

/-- The potential pulled back along `π₁₂`, `π₂₃` and `π₁₃` is the trace against the difference of
the corresponding two conjugates. -/
theorem potential_pullbacks (n : ℕ) (z : (configurationSpace n 3).Point) :
    let A : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun k => (z.g k).val * z.Y k * ((z.g k)⁻¹).val
    potential n ((forgetCopy n 2 2).toMorphism.toFun z) = (z.X * (A 0 - A 1)).trace ∧
      potential n ((forgetCopy n 2 0).toMorphism.toFun z) = (z.X * (A 1 - A 2)).trace ∧
        potential n ((forgetCopy n 2 1).toMorphism.toFun z) = (z.X * (A 0 - A 2)).trace :=
  ⟨rfl, rfl, rfl⟩

/-- Appending the first copy once more and forgetting the last gives the point back, and the
coordinate of the fibre is then the first copy: the closure map is a section of the projection. -/
theorem closure_section (n ℓ : ℕ) (x : (configurationSpace n (ℓ + 1)).Point) :
    let c : (configurationSpace n (ℓ + 2)).Point :=
      ⟨x.X, Fin.snoc x.g (x.g 0), Fin.snoc x.Y (x.Y 0), fun k => by
        cases k using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact x.Y_strict 0
        | cast j => rw [Fin.snoc_castSucc]; exact x.Y_strict j⟩
    (forgetCopy n (ℓ + 1) (Fin.last (ℓ + 1))).toMorphism.toFun c = x ∧
      ((forgetCopy n (ℓ + 1) (Fin.last (ℓ + 1))).equiv c).2.1.g 0 = x.g 0 ∧
        ((forgetCopy n (ℓ + 1) (Fin.last (ℓ + 1))).equiv c).2.1.Y 0 = x.Y 0 := by
  refine ⟨ConfigPoint.ext rfl (funext fun j => ?_) (funext fun j => ?_), ?_, ?_⟩
  · show Fin.snoc (α := fun _ => GL (Fin n) ℂ) x.g (x.g 0) ((Fin.last (ℓ + 1)).succAbove j) = _
    rw [Fin.succAbove_last, Fin.snoc_castSucc]
  · show Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) ℂ) x.Y (x.Y 0)
      ((Fin.last (ℓ + 1)).succAbove j) = _
    rw [Fin.succAbove_last, Fin.snoc_castSucc]
  · exact Fin.snoc_last (α := fun _ => GL (Fin n) ℂ) _ _
  · exact Fin.snoc_last (α := fun _ => Matrix (Fin n) (Fin n) ℂ) _ _

/-- The point over `x` with a given middle copy has that copy between the two of `x`. -/
theorem middle_lift (n : ℕ) (x : (configurationSpace n 2).Point) (y : (proj13 n).fibre.Point) :
    ((proj13 n).equiv.symm (x, y)).X = x.X ∧
      ((proj13 n).equiv.symm (x, y)).g = ![x.g 0, y.1.g 0, x.g 1] ∧
        ((proj13 n).equiv.symm (x, y)).Y = ![x.Y 0, y.1.Y 0, x.Y 1] := by
  refine ⟨rfl, funext fun k => ?_, funext fun k => ?_⟩ <;> fin_cases k <;> rfl

/-- On the fibre of `π₁₃` the group `G` multiplies the group element on the left, only the middle
copy of `B` acts, on the right of it and by conjugation on the matrix, and `(λ, μ)` scales that
matrix by `λ² μ²`. -/
theorem fibre_action (n : ℕ) (h : EquivGroup (GL (Fin n) ℂ) n 3) (y : (proj13 n).fibre.Point) :
    (h • y).1.X = 0 ∧ (h • y).1.g 0 = h.1 * y.1.g 0 * (h.2.1 1 : GL (Fin n) ℂ)⁻¹ ∧
      (h • y).1.Y 0 = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        ((h.2.1 1 : GL (Fin n) ℂ).val * y.1.Y 0 * ((h.2.1 1 : GL (Fin n) ℂ)⁻¹).val) :=
  ⟨(h • y).2, rfl, rfl⟩

/-- The fibre of a projection is `G × 𝔫`. -/
theorem fibre_product (n ℓ : ℕ) (k : Fin (ℓ + 1)) :
    Function.Bijective fun y : (forgetCopy n ℓ k).fibre.Point =>
      ((y.1.g 0, ⟨y.1.Y 0, y.1.Y_strict 0⟩) :
        GL (Fin n) ℂ × {A : Matrix (Fin n) (Fin n) ℂ // ∀ i j, j ≤ i → A i j = 0}) := by
  refine ⟨fun y y' h => ?_, fun p =>
    ⟨⟨⟨0, fun _ => p.1, fun _ => p.2.1, fun _ => p.2.2⟩, rfl⟩, rfl⟩⟩
  obtain ⟨hg, hY⟩ := Prod.ext_iff.1 h
  exact Subtype.ext (ConfigPoint.ext (y.2.trans y'.2.symm)
    (funext fun i => by rw [Subsingleton.elim i 0]; exact hg)
    (funext fun i => by rw [Subsingleton.elim i 0]; exact congrArg Subtype.val hY))

/-- Of four copies, forgetting two in either order leaves the same pair. -/
theorem forget_forget (n : ℕ) (z : (configurationSpace n 4).Point) :
    (proj12 n).toFun ((forgetCopy n 3 3).toMorphism.toFun z) =
        (proj12 n).toFun ((forgetCopy n 3 2).toMorphism.toFun z) ∧
      (proj23 n).toFun ((forgetCopy n 3 0).toMorphism.toFun z) =
        (proj23 n).toFun ((forgetCopy n 3 1).toMorphism.toFun z) ∧
      (proj23 n).toFun ((forgetCopy n 3 3).toMorphism.toFun z) =
        (proj12 n).toFun ((forgetCopy n 3 0).toMorphism.toFun z) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_) <;>
    fin_cases k <;> rfl

/-- A function on `𝒳₂` is regular exactly if its pullback along `π₁₃` is. -/
theorem comp_regular_iff (n : ℕ) (a : (configurationSpace n 2).Point → ℂ) :
    (fun z => a ((proj13 n).toMorphism.toFun z)) ∈ (configurationSpace n 3).ring ↔
      a ∈ (configurationSpace n 2).ring := by
  refine ⟨fun h => ?_, (proj13 n).toMorphism.regular a⟩
  let y : (proj13 n).fibre.Point := ⟨⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩, rfl⟩
  have key : ∀ f ∈ prodRing (configurationSpace n 2).ring (proj13 n).fibre.ring,
      (fun x => f (x, y)) ∈ (configurationSpace n 2).ring := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨c, _, rfl⟩
      · exact hc
      · exact Subalgebra.algebraMap_mem _ (c y)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add f g _ _ hf hg => exact Subalgebra.add_mem _ hf hg
    | mul f g _ _ hf hg => exact Subalgebra.mul_mem _ hf hg
  have h' := key _ (((proj13 n).ring_iff _).1 h)
  simpa [BorelSpace.Projection.toMorphism] using h'

/-- The source's condition on the copy `k` of a framed point: with the vector moved by `g_k⁻¹`,
that vector has non-zero last coordinate and is cyclic for `g_k⁻¹ X g_k` and `Y_k`. -/
def IsFramedAt {m : ℕ} (p : (configurationSpace n m).Point × (Fin n → ℂ)) (k : Fin m) : Prop :=
  IsCyclic ![((p.1.g k)⁻¹).val * p.1.X * (p.1.g k).val, p.1.Y k]
      (((p.1.g k)⁻¹).val.mulVec p.2) ∧
    ∀ i : Fin n, (i : ℕ) + 1 = n → ((p.1.g k)⁻¹).val.mulVec p.2 i ≠ 0

/-- The framed points of `𝒳_m`: the condition holds at every copy but the last. -/
def framedPoints (n m : ℕ) : Set ((configurationSpace n m).Point × (Fin n → ℂ)) :=
  {p | ∀ k : Fin m, (k : ℕ) + 1 < m → IsFramedAt p k}

/-- A projection that forgets any copy sends framed points to framed points. -/
theorem framed_projection (n ℓ : ℕ) (k : Fin (ℓ + 1)) :
    Set.MapsTo (Prod.map (forgetCopy n ℓ k).toMorphism.toFun id)
      (framedPoints n (ℓ + 1)) (framedPoints n ℓ) := by
  intro p hp i hi
  refine hp (k.succAbove i) ?_
  have : (k.succAbove i : ℕ) ≤ i + 1 := by
    by_cases h : i.castSucc < k
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]; simp
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)]; simp
  omega

/-- The preimage of the framed points of `𝒳₂` asks the condition of the first copy under `π₁₂`
and `π₁₃` and of the middle one under `π₂₃`. -/
theorem framed_preimage (p : (configurationSpace n 3).Point × (Fin n → ℂ)) :
    (((proj12 n).toFun p.1, p.2) ∈ framedPoints n 2 ↔ IsFramedAt p 0) ∧
      (((proj23 n).toFun p.1, p.2) ∈ framedPoints n 2 ↔ IsFramedAt p 1) ∧
        (((proj13 n).toMorphism.toFun p.1, p.2) ∈ framedPoints n 2 ↔ IsFramedAt p 0) := by
  refine ⟨⟨fun h => h 0 (by decide), fun h k hk => ?_⟩,
    ⟨fun h => h 0 (by decide), fun h k hk => ?_⟩,
    ⟨fun h => h 0 (by decide), fun h k hk => ?_⟩⟩ <;>
  · obtain rfl : k = 0 := Fin.ext (by have : (k : ℕ) + 1 < 2 := hk; simp; omega)
    exact h

/-- The framed projection `π₁₃` is onto. -/
theorem framed_projection_surjective (n : ℕ) :
    Set.SurjOn (Prod.map (proj13 n).toMorphism.toFun id) (framedPoints n 3) (framedPoints n 2) := by
  rintro ⟨x, v⟩ hx
  let y : (proj13 n).fibre.Point :=
    ⟨⟨0, fun _ => x.g 0, fun _ => x.Y 0, fun _ => x.Y_strict 0⟩, rfl⟩
  refine ⟨((proj13 n).equiv.symm (x, y), v), fun k hk => ?_, ?_⟩
  · fin_cases k
    · exact hx 0 (by decide)
    · exact hx 0 (by decide)
    · exact absurd hk (by decide)
  · exact congrArg (fun q => (q.1, v)) ((proj13 n).equiv.apply_symm_apply (x, y))

/-- For `GL₂` there is a framed point of `𝒳₃`, and a point outside whose `π₁₃` is framed: the
framed points of `𝒳₃` are not the whole preimage. -/
theorem framed_three : (∃ p, p ∈ framedPoints 2 3) ∧
    ∃ p : (configurationSpace 2 3).Point × (Fin 2 → ℂ),
      ((proj13 2).toMorphism.toFun p.1, p.2) ∈ framedPoints 2 2 ∧ p ∉ framedPoints 2 3 := by
  have hc : IsCyclic ![!![0, 1; 0, 0], (0 : Matrix (Fin 2) (Fin 2) ℂ)] ![0, 1] := by
    intro W hv hW
    refine eq_top_iff.2 fun w _ => ?_
    have h := W.add_mem (W.smul_mem (w 0) (hW 0 _ hv)) (W.smul_mem (w 1) hv)
    convert h using 1
    funext i
    fin_cases i <;> simp
  have hlast : ∀ i : Fin 2, (i : ℕ) + 1 = 2 → (![0, 1] : Fin 2 → ℂ) i ≠ 0 := fun i hi => by
    fin_cases i <;> simp_all
  let s : GL (Fin 2) ℂ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  let z : (Fin 3 → GL (Fin 2) ℂ) → (configurationSpace 2 3).Point := fun g =>
    ⟨!![0, 1; 0, 0], g, fun _ => 0, fun _ _ _ _ => rfl⟩
  have h1 : ∀ g k, g k = 1 → IsFramedAt (z g, ![0, 1]) k := fun g k hk => by
    refine ⟨?_, ?_⟩ <;> simp only [z, hk, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mulVec] <;> assumption
  refine ⟨⟨_, fun k _ => h1 (fun _ => 1) k rfl⟩,
    ⟨(z ![1, s, 1], ![0, 1]), ((framed_preimage _).2.2).2 (h1 _ 0 rfl), fun h => ?_⟩⟩
  refine (h 1 (by decide)).2 1 rfl ?_
  simp [z, s]

/-! ### The derived quotient by the middle copy -/

/-- The torus of the middle copy for `GL₁`. -/
def middleTorus : ℂˣ →* EquivGroup (GL (Fin 1) ℂ) 1 3 where
  toFun c := strongIncl _ 1 3 (copyTorus _ 1 fun _ => c)
  map_one' := by
    refine (congrArg _ (?_ : copyTorus (GL (Fin 1) ℂ) 1 (fun _ : Fin 1 => (1 : ℂˣ)) = 1)).trans
      (map_one _)
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact Function.update_eq_self (1 : Fin 3) (1 : Fin 3 → Fin 1 → ℂˣ)
  map_mul' c d := by
    rw [← map_mul]
    refine congrArg _ (Prod.ext (one_mul 1).symm (Prod.ext ?_ (one_mul 1).symm))
    funext j
    by_cases h : j = 1
    · subst h; simp [copyTorus]; rfl
    · simp [copyTorus, Function.update_of_ne h]

theorem middleTorus_inv_smul (c : ℂˣ) (y : (proj13 1).fibre.Point) :
    (((middleTorus c)⁻¹ • y).1.g 0).val 0 0 = (y.1.g 0).val 0 0 * c := by
  rw [(fibre_action 1 (middleTorus c)⁻¹ y).2.1]
  simp [middleTorus, strongIncl, copyTorus, Matrix.mul_apply]

theorem fibre_one_ext {y y' : (proj13 1).fibre.Point}
    (h : (y.1.g 0).val 0 0 = (y'.1.g 0).val 0 0) : y = y' := by
  refine Subtype.ext (ConfigPoint.ext (y.2.trans y'.2.symm) (funext fun i => ?_)
    (funext fun i => ?_))
  · rw [Subsingleton.elim i 0]
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact h
  · refine Matrix.ext fun a b => ?_
    rw [y.1.Y_strict i a b (Subsingleton.elim b a).le,
      y'.1.Y_strict i a b (Subsingleton.elim b a).le]

theorem middleTorus_regular {a : EquivGroup (GL (Fin 1) ℂ) 1 3 → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin 1) ℂ) 1 3) :
    (fun y : (proj13 1).fibre.Point =>
      a (middleTorus (Matrix.GeneralLinearGroup.det (y.1.g 0))⁻¹)) ∈ (proj13 1).fibre.ring := by
  have hg : (fun y : (proj13 1).fibre.Point => (y.1.g 0).val 0 0) ∈ (proj13 1).fibre.ring :=
    (Subalgebra.mem_map (S := configRing 1 1) (f := restrictFlag 1)).2
      ⟨_, g_mem_configRing 0 0 0, rfl⟩
  have hd : (fun y : (proj13 1).fibre.Point => ((y.1.g 0).val.det)⁻¹) ∈ (proj13 1).fibre.ring :=
    (Subalgebra.mem_map (S := configRing 1 1) (f := restrictFlag 1)).2
      ⟨_, detInv_mem_configRing 0, rfl⟩
  have h1 : ∀ k : Fin 3, ∀ c : ℂˣ, (((middleTorus c).2.1 k : GL (Fin 1) ℂ).val 0 0) =
      if k = 1 then (c : ℂ) else 1 := fun k c => by
    by_cases h : k = 1
    · subst h; simp [middleTorus, strongIncl, copyTorus]
    · simp [middleTorus, strongIncl, copyTorus, h]
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨f, _, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨⟨k, i⟩, rfl⟩) | hx
    · exact Subalgebra.algebraMap_mem _ (f 1)
    · obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      simp only [h1]
      split_ifs
      · simpa using hd
      · exact Subalgebra.algebraMap_mem _ 1
    · obtain rfl := Subsingleton.elim i 0
      simp only [h1]
      split_ifs
      · simpa using hg
      · exact Subalgebra.algebraMap_mem _ (1 : ℂ)⁻¹
    · rcases hx with rfl | rfl | rfl | rfl
      · exact Subalgebra.algebraMap_mem _ ((1 : ℂˣ) : ℂ)
      · exact Subalgebra.algebraMap_mem _ ((1 : ℂˣ) : ℂ)⁻¹
      · exact Subalgebra.algebraMap_mem _ ((1 : ℂˣ) : ℂ)
      · exact Subalgebra.algebraMap_mem _ ((1 : ℂˣ) : ℂ)⁻¹
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- For `GL₁` the fibre `ℂˣ` is one free orbit of the torus of the middle copy, so that an invariant
function on it is determined by one value: the quotient by that copy gives back the values. -/
theorem finrank_one (X Y : MixedFactorization (configurationSpace 1 2) (potential 1)) :
    Module.finrank ℂ (convolutionObj X Y).carrier =
      Module.finrank ℂ X.carrier * Module.finrank ℂ Y.carrier := by
  let K := convolutionKernel X Y
  have hV : ∀ V : Finset (Root 1 1), V = ∅ := fun V => Finset.eq_empty_of_forall_notMem fun a =>
    absurd a.row_lt_col (by simp [Subsingleton.elim a.row a.col])
  let y₀ : (proj13 1).fibre.Point := ⟨⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩, rfl⟩
  let c : (proj13 1).fibre.Point → ℂˣ := fun y => (Matrix.GeneralLinearGroup.det (y.1.g 0))⁻¹
  have hval : ∀ y, ((c y)⁻¹ : ℂˣ) = (y.1.g 0).val 0 0 := fun y => by simp [c]
  have hmul : ∀ d y, c ((middleTorus d)⁻¹ • y) = d⁻¹ * c y := fun d y => by
    refine inv_injective (Units.ext ?_)
    rw [hval, middleTorus_inv_smul, mul_inv, inv_inv, Units.val_mul, hval, mul_comm]
  have hc : ∀ y, (middleTorus (c y))⁻¹ • y = y₀ := fun y => fibre_one_ext (by
    rw [middleTorus_inv_smul, ← hval]
    simp [y₀])
  have hinv : ∀ (m : Finset (Root 1 1) → (proj13 1).fibre.Point → K.carrier) (d : Fin 1 → ℂˣ),
      (proj13 1).torusAction K.rep d m =
        fun V y => K.rep (middleTorus (d 0)) (m V ((middleTorus (d 0))⁻¹ • y)) := by
    intro m d
    funext V y
    obtain rfl := hV V
    obtain ⟨d, rfl⟩ : ∃ d', d = fun _ => d' :=
      ⟨d 0, funext fun i => congrArg d (Subsingleton.elim i 0)⟩
    rw [BorelSpace.Projection.torusAction, Finset.map_empty, monomialWeight_empty,
      MonoidHom.one_apply, Units.val_one, one_smul]
    rfl
  let e : (convolutionObj X Y).carrier ≃ₗ[ℂ] K.carrier :=
    { toFun := fun m => m.1 ∅ y₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun _ y => K.rep (middleTorus (c y)) w,
        fun _ => comp_mem_regularMaps (fun y => middleTorus (c y)) (fun _ => middleTorus_regular)
          (K.rational w), fun d => by
        rw [hinv]
        funext V y
        rw [hmul, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_left]⟩
      left_inv := fun m => Subtype.ext (by
        funext V y
        obtain rfl := hV V
        have := congrFun (congrFun ((hinv m.1 fun _ => c y).symm.trans (m.2.2 _)) ∅) y
        rw [hc] at this
        exact this)
      right_inv := fun w => by
        have : c y₀ = 1 := by simp [c, y₀]
        show K.rep (middleTorus (c y₀)) w = w
        rw [this, map_one, map_one]
        rfl }
  exact e.finrank_eq.trans Module.finrank_tensorProduct

/-- The same on the homotopy categories. -/
theorem finrank_functor_one
    (X Y : MixedFactorization (configurationSpace 1 2) (potential 1)) :
    Module.finrank ℂ ((convolution 1).obj ((CategoryTheory.Quotient.functor _).obj X,
        (CategoryTheory.Quotient.functor _).obj Y)).as.carrier =
      Module.finrank ℂ X.carrier * Module.finrank ℂ Y.carrier :=
  finrank_one X Y

/-- The factorization of the potential as itself times one, on `ℂ × ℂ`, where `G` and the copies of
`B` act trivially. -/
def pairObj (n : ℕ) : MixedFactorization (configurationSpace n 2) (potential n) :=
  EquivariantFactorization.ofStrict (configurationSpace n 2) _ (W := ℂ × ℂ)
    { toFun := fun h => LinearMap.id.prodMap ((h.2.2.2 : ℂ)⁻¹ • LinearMap.id)
      map_one' := LinearMap.ext fun v => Prod.ext rfl (by simp)
      map_mul' := fun g h => LinearMap.ext fun v => Prod.ext rfl (by
        simp only [Prod.snd_mul, Units.val_mul, mul_inv]; simp [mul_assoc]) }
    (fun v => by
      have h : (fun h : EquivGroup (GL (Fin n) ℂ) n 2 => (h.2.2.2 : ℂ)⁻¹) ∈
          equivGroupRing (regularFunctions (Fin n) ℂ) n 2 :=
        Algebra.subset_adjoin (Or.inr (by simp))
      convert add_mem (const_mem_regularMaps (R := equivGroupRing (regularFunctions (Fin n) ℂ) n 2)
        (v.1, (0 : ℂ))) (smul_vec_mem_regularMaps h ((0 : ℂ), v.2)) using 1
      funext h
      exact Prod.ext (by simp) (by simp))
    (LinearMap.id.prodMap (-LinearMap.id)) (fun v => by simp) (fun h v => by simp)
    (fun z => (potential n z • LinearMap.snd ℂ ℂ ℂ).prod (LinearMap.fst ℂ ℂ ℂ))
    (fun v => by
      convert add_mem (smul_vec_mem_regularMaps (potential_mem n) (v.2, (0 : ℂ)))
        (const_mem_regularMaps (R := (configurationSpace n 2).ring) ((0 : ℂ), v.1)) using 1
      funext z
      exact Prod.ext (by simp) (by simp))
    (fun z v => Prod.ext (by simp) (by simp))
    (fun s z v => by
      have h := potential_smul (strongIncl (GL (Fin n) ℂ) n 2 s) z
      refine Prod.ext ?_ ?_
      · show potential n _ * ((s.2.2.2 : ℂ)⁻¹ * v.2) = (s.2.2.2 : ℂ) * (potential n z * v.2)
        erw [h]
        show (s.2.2.2 : ℂ) ^ 2 * _ * _ = _
        field_simp
      · show v.1 = (s.2.2.2 : ℂ) * ((s.2.2.2 : ℂ)⁻¹ * v.1)
        field_simp)
    (fun a t z v => by
      have h := potential_smul (rootSubgroup (G := GL (Fin n) ℂ) a t) z
      refine Prod.ext ?_ ?_
      · show potential n _ * (((1 : ℂˣ) : ℂ)⁻¹ * v.2) = potential n z * v.2
        erw [h]
        show (((1 : ℂˣ) : ℂ)) ^ 2 * _ * _ = _
        simp
      · show v.1 = (((1 : ℂˣ) : ℂ)⁻¹ * v.1)
        simp)
    (fun z v => Prod.ext rfl rfl)

/-- Vectors fixed by the group give a fixed vector of the convolution: the constant function with
value their product, in degree zero. -/
theorem exists_fixed (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    {u : X.carrier} {v : Y.carrier} (hu : ∀ h, X.rep h u = u) (hv : ∀ h, Y.rep h v = v) :
    ∃ w : (convolutionObj X Y).carrier, (∀ h, (convolutionObj X Y).rep h w = w) ∧
      ∀ y, w.1 ∅ y = TensorProduct.tmul ℂ u v := by
  let K := convolutionKernel X Y
  let e : K.carrier := TensorProduct.tmul ℂ u v
  have he : ∀ h, K.rep h e = e := fun h => (TensorProduct.map_tmul _ _ _ _).trans
    (congrArg₂ (TensorProduct.tmul ℂ) (hu _) (hv _))
  refine ⟨⟨fun V _ => if V = ∅ then e else 0, fun V => const_mem_regularMaps _, fun c => ?_⟩,
    fun h => Subtype.ext ?_, fun y => ?_⟩
  · funext V y
    simp only [BorelSpace.Projection.torusAction]
    split_ifs with hV
    · subst hV
      rw [Finset.map_empty, monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_smul]
      exact he _
    · rw [map_zero, smul_zero]
  · funext V y
    show ((h.2.2.2 : ℂ)⁻¹ ^ V.card) • K.rep _ (if V = ∅ then e else 0) = if V = ∅ then e else 0
    split_ifs with hV
    · subst hV
      rw [he, Finset.card_empty, pow_zero, one_smul]
    · rw [map_zero, smul_zero]
  · show (if (∅ : Finset (Root n 1)) = ∅ then e else 0) = e
    exact if_pos rfl

/-- The same on the homotopy categories. -/
theorem functor_exists_fixed
    (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    {u : X.carrier} {v : Y.carrier} (hu : ∀ h, X.rep h u = u) (hv : ∀ h, Y.rep h v = v) :
    let C := (convolution n).obj ((CategoryTheory.Quotient.functor _).obj X,
      (CategoryTheory.Quotient.functor _).obj Y)
    ∃ w : C.as.carrier, (∀ h, C.as.rep h w = w) ∧ ∀ y, w.1 ∅ y = TensorProduct.tmul ℂ u v :=
  exists_fixed X Y hu hv

/-- In every rank there is a factorization without corrections with a non-zero fixed vector. -/
theorem pairObj_fixed (n : ℕ) : (∀ T, T ≠ ∅ → ∀ z, (pairObj n).diff T z = 0) ∧
    ∃ u : (pairObj n).carrier, u ≠ 0 ∧ ∀ h, (pairObj n).rep h u = u :=
  ⟨fun _ hT z => congrFun (Forms.single_apply_ne hT _) z, ((1 : ℂ), (0 : ℂ)),
    fun h => one_ne_zero (congrArg Prod.fst h), fun _ => Prod.ext rfl (mul_zero _)⟩

/-- On a function on the fibre the differential of a quotient is, in the direction of a root of the
middle copy, the derivative along that root, if the factorization has no corrections. -/
theorem push_diff_root {F : (configurationSpace n 2).Point → ℂ}
    (K : MixedFactorization (configurationSpace n 3)
      fun z => F ((proj13 n).toMorphism.toFun z))
    (hK : ∀ T, T ≠ ∅ → ∀ z, K.diff T z = 0) (w : (proj13 n).fibreModule K.rep)
    (hw : ∀ V, V ≠ ∅ → ∀ y, w.1 V y = 0) (b : Root n 1) (x : (configurationSpace n 2).Point)
    (y : (proj13 n).fibre.Point) :
    ((proj13 n).pushDiff K ∅ x w).1 {b} y =
      (configurationSpace n 3).lie K.rep (Root.inner (proj13 n).copy b)
        (fun z => w.1 ∅ ((proj13 n).equiv z).2) ((proj13 n).equiv.symm (x, y)) := by
  have hconst : (proj13 n).fibreConst K.rep w =
      Forms.single ∅ fun z => w.1 ∅ ((proj13 n).equiv z).2 := by
    funext T z
    obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join (proj13 n).copy U V = T := ⟨_, _, Root.join_parts _ T⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (proj13 n).equiv.symm.surjective z
    rw [BorelSpace.Projection.fibreConst_join]
    by_cases hU : U = ∅
    · subst hU
      rw [if_pos rfl]
      by_cases hV : V = ∅
      · subst hV
        rw [show Root.join (proj13 n).copy (∅ : Finset (Root n 2)) (∅ : Finset (Root n 1)) = ∅
          from rfl, Forms.single_apply_self, Equiv.apply_symm_apply]
      · rw [hw V hV, Forms.single_apply_ne]
        · rfl
        · intro h
          have := congrArg (Root.innerPart (proj13 n).copy) h
          rw [Root.innerPart_join] at this
          exact hV (this.trans (by simp [Root.innerPart]))
    · rw [if_neg hU, Forms.single_apply_ne]
      · rfl
      · intro h
        have := congrArg (Root.outerPart (proj13 n).copy) h
        rw [Root.outerPart_join] at this
        exact hU (this.trans (by simp [Root.outerPart]))
  have hj : Root.join (proj13 n).copy ∅ {b} = {Root.inner (proj13 n).copy b} := by
    simp [Root.join]
  show (proj13 n).unflatten ((configurationSpace n 3).ceOn K.rep {(proj13 n).copy}
      ((proj13 n).fibreConst K.rep w) +
    (configurationSpace n 3).act K.sign K.sign K.diff ((proj13 n).fibreConst K.rep w)) ∅ x {b} y = _
  rw [hconst, BorelSpace.ceOn_single_empty, BorelSpace.Projection.unflatten, Root.joinSign_empty,
    one_smul, hj, Pi.add_apply, Pi.add_apply]
  have h2 : (configurationSpace n 3).act K.sign K.sign K.diff
      (Forms.single ∅ fun z => w.1 ∅ ((proj13 n).equiv z).2) {Root.inner (proj13 n).copy b}
        ((proj13 n).equiv.symm (x, y)) = 0 := by
    rw [BorelSpace.act, Forms.mul]
    refine Finset.sum_eq_zero fun T hT => ?_
    by_cases h : T = ∅
    · subst h
      rw [Finset.sdiff_empty, Forms.single_apply_ne (Finset.singleton_ne_empty _)]
      simp
    · simp only [hK T h]
      simp
  rw [h2, add_zero, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single (Root.inner (proj13 n).copy b)]
  · rw [Forms.ext_apply, if_pos (Finset.mem_singleton_self _), Finset.erase_singleton,
      Forms.single_apply_self]
    simp [Forms.shuffle]
  · intro a _ ha
    rw [Forms.ext_apply, if_neg (by simpa using ha)]
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp; rfl⟩) h


/-- Without corrections in the factors there are none in the product of their pull-backs. -/
theorem kernel_diff_eq_zero {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : ∀ T, T ≠ ∅ → ∀ z, X.diff T z = 0) (hY : ∀ T, T ≠ ∅ → ∀ z, Y.diff T z = 0)
    {T : Finset (Root n 3)} (hT : T ≠ ∅) (z : (configurationSpace n 3).Point) :
    (convolutionKernel X Y).diff T z = 0 := by
  have h : ∀ (P : BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2))
      (Z : MixedFactorization (configurationSpace n 2) (potential n)),
      (∀ T, T ≠ ∅ → ∀ z, Z.diff T z = 0) → (P.pullbackObj Z).diff T z = 0 := fun P Z hZ => by
    show Forms.comap (Root.mapCopy P.copies) P.toFun Z.diff T z = 0
    by_cases h : ∃ U : Finset (Root n 2), T = U.map (Root.mapCopy P.copies)
    · obtain ⟨U, rfl⟩ := h
      rw [Forms.comap_apply_map]
      exact hZ U (by rintro rfl; exact hT (Finset.map_empty _)) _
    · push Not at h
      rw [Forms.comap_apply_of_forall_ne _ _ h]
      rfl
  show ((((proj12 n).pullbackObj X).diff T z).rTensor ((proj23 n).pullbackObj Y).carrier +
    TensorProduct.map (((proj12 n).pullbackObj X).sign ^ (1 + T.card : ℤ).natAbs)
      (((proj23 n).pullbackObj Y).diff T z) :
      ((proj12 n).pullbackObj X).carrier ⊗[ℂ] ((proj23 n).pullbackObj Y).carrier →ₗ[ℂ] _) = 0
  rw [h _ X hX, h _ Y hY, LinearMap.rTensor_zero, TensorProduct.map_zero_right, add_zero]

/-- A regular function on the fibre that the torus of the middle copy fixes, times a vector fixed
by the group, is a torus-invariant form on the fibre. -/
theorem function_mem {F : (configurationSpace n 3).Point → ℂ}
    (K : MixedFactorization (configurationSpace n 3) F) {e : K.carrier}
    (he : ∀ h, K.rep h e = e) {f : (proj13 n).fibre.Point → ℂ} (hf : f ∈ (proj13 n).fibre.ring)
    (hinv : ∀ h : EquivGroup (GL (Fin n) ℂ) n 3, h.1 = 1 → (∀ i j, i ≠ j →
      (h.2.1 1 : GL (Fin n) ℂ).val i j = 0) → ∀ y, f (h⁻¹ • y) = f y) :
    (fun V y => if V = ∅ then f y • e else 0) ∈ (proj13 n).fibreModule K.rep := by
  refine ⟨fun V => ?_, fun c => ?_⟩
  · by_cases hV : V = ∅
    · simpa only [hV, if_true] using smul_vec_mem_regularMaps hf e
    · simp only [hV, if_false]
      exact Submodule.zero_mem _
  · funext V y
    simp only [BorelSpace.Projection.torusAction]
    split_ifs with hV
    · subst hV
      rw [Finset.map_empty, monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_smul,
        map_smul, he, hinv _ rfl fun i j hij => ?_]
      simp [strongIncl, copyTorus, hij, borelDiag]
    · rw [map_zero, smul_zero]

/-- The entry `(i, j)` of the conjugate of a diagonal matrix by the group element of the fibre. -/
def conjEntry (d : Fin n → ℂ) (i j : Fin n) (y : (proj13 n).fibre.Point) : ℂ :=
  ((y.1.g 0).val * Matrix.diagonal d * ((y.1.g 0)⁻¹).val) i j

theorem conjEntry_mem (d : Fin n → ℂ) (i j : Fin n) :
    conjEntry d i j ∈ (proj13 n).fibre.ring := by
  refine (Subalgebra.mem_map (S := configRing n 1) (f := restrictFlag n)).2
    ⟨fun z => ((z.g 0).val * Matrix.diagonal d * ((z.g 0)⁻¹).val) i j, ?_, rfl⟩
  have hg : ∀ i j, (fun z : ConfigPoint n 1 => ((z.g 0)⁻¹).val i j) ∈ configRing n 1 := by
    intro i j
    simpa [Matrix.coe_units_inv] using
      matrixInv_mem (g_mem_configRing 0) (detInv_mem_configRing 0) i j
  have e : (fun z : ConfigPoint n 1 => ((z.g 0).val * Matrix.diagonal d * ((z.g 0)⁻¹).val) i j) =
      ∑ k, (fun z : ConfigPoint n 1 => (z.g 0).val i k) * algebraMap ℂ _ (d k) *
        fun z : ConfigPoint n 1 => ((z.g 0)⁻¹).val k j := by
    funext z
    rw [Matrix.mul_apply]
    simp [Matrix.mul_diagonal, Finset.sum_apply]
  rw [e]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    (g_mem_configRing 0 i k) (Subalgebra.algebraMap_mem _ _)) (hg k j)

theorem conjEntry_diagonal (d : Fin n → ℂ) (i j : Fin n) (h : EquivGroup (GL (Fin n) ℂ) n 3)
    (h1 : h.1 = 1) (hd : ∀ i j, i ≠ j → (h.2.1 1 : GL (Fin n) ℂ).val i j = 0)
    (y : (proj13 n).fibre.Point) : conjEntry d i j (h⁻¹ • y) = conjEntry d i j y := by
  have hb : (h.2.1 1 : GL (Fin n) ℂ).val = Matrix.diagonal fun i =>
      (h.2.1 1 : GL (Fin n) ℂ).val i i := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · rw [hd i j hij, Matrix.diagonal_apply_ne _ hij]
  have hc : (h.2.1 1 : GL (Fin n) ℂ).val * Matrix.diagonal d =
      Matrix.diagonal d * (h.2.1 1 : GL (Fin n) ℂ).val := by
    rw [hb, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have hy : (h⁻¹ • y).1.g 0 = y.1.g 0 * (h.2.1 1 : GL (Fin n) ℂ) := by
    rw [(fibre_action n h⁻¹ y).2.1]
    simp [h1]
  rw [conjEntry, conjEntry, hy, mul_inv_rev, Units.val_mul, Units.val_mul,
    Matrix.mul_assoc (y.1.g 0).val, hc]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (h.2.1 1 : GL (Fin n) ℂ).val, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul]

/-- Along the root `(r, c)` of the middle copy that entry grows by `(d_c - d_r) g_ir (g⁻¹)_cj`. -/
theorem conjEntry_root (d : Fin n → ℂ) (i j : Fin n) (b : Root n 1) (t : ℂ)
    (y : (proj13 n).fibre.Point) :
    conjEntry d i j ((rootSubgroup (Root.inner (proj13 n).copy b) t :
        EquivGroup (GL (Fin n) ℂ) n 3)⁻¹ • y) =
      conjEntry d i j y + t * ((d b.col - d b.row) * (y.1.g 0).val i b.row *
        ((y.1.g 0)⁻¹).val b.col j) := by
  let s : EquivGroup (GL (Fin n) ℂ) n 3 := rootSubgroup (Root.inner (proj13 n).copy b) t
  have hne : b.col ≠ b.row := b.row_lt_col.ne'
  have h1 : s.2.1 1 = borelTransvection b.row b.col b.row_lt_col t := by
    show Function.update (1 : Fin 3 → borelSubgroup n) (1 : Fin 3) _ 1 = _
    rw [Function.update_self]
    rfl
  have hs : (s.2.1 1 : GL (Fin n) ℂ).val = 1 + Matrix.single b.row b.col t := by
    rw [h1]
    rfl
  have hs' : ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val = 1 - Matrix.single b.row b.col t := by
    rw [Matrix.coe_units_inv, hs]
    refine Matrix.inv_eq_right_inv ?_
    rw [add_mul, one_mul, mul_sub, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hne]
    abel
  have hy : (s⁻¹ • y).1.g 0 = y.1.g 0 * (s.2.1 1 : GL (Fin n) ℂ) := by
    rw [(fibre_action n s⁻¹ y).2.1]
    simp [s, rootSubgroup]
  have hD : (1 + Matrix.single b.row b.col t) * Matrix.diagonal d *
      (1 - Matrix.single b.row b.col t) =
        Matrix.diagonal d + (t * (d b.col - d b.row)) • Matrix.single b.row b.col 1 := by
    have h1 : Matrix.single b.row b.col t * Matrix.diagonal d =
        (t * d b.col) • Matrix.single b.row b.col (1 : ℂ) := by
      ext p q
      rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply]
      split_ifs with h
      · rw [h.2]; simp
      · simp
    have h2 : Matrix.diagonal d * Matrix.single b.row b.col t =
        (t * d b.row) • Matrix.single b.row b.col (1 : ℂ) := by
      ext p q
      rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply]
      split_ifs with h
      · rw [h.1]; simp [mul_comm]
      · simp
    rw [add_mul, one_mul, h1, mul_sub, mul_one, add_mul, h2, smul_mul_assoc,
      Matrix.single_mul_single_of_ne _ _ _ _ hne, smul_zero, add_zero, mul_sub, sub_smul]
    abel
  show conjEntry d i j (s⁻¹ • y) = _
  rw [conjEntry, conjEntry, hy, mul_inv_rev, Units.val_mul, Units.val_mul, hs, hs',
    show ∀ A B C D E : Matrix (Fin n) (Fin n) ℂ, A * B * C * (D * E) = A * (B * C * D) * E from
      fun A B C D E => by simp only [Matrix.mul_assoc], hD, mul_add, add_mul, Matrix.add_apply,
    mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, mul_assoc t, mul_assoc (_ - _)]
  congr 3
  rw [Matrix.mul_apply, Finset.sum_eq_single b.col]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The derivative of an affine curve. -/
theorem curveDeriv_affine {V : Type} [AddCommGroup V] [Module ℂ V] (v w : V) :
    curveDeriv (fun t : ℂ => v + t • w) = w :=
  curveDeriv_eq fun φ => by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (φ w)).const_add (φ v)

/-- The derivative along a root of the middle copy of that entry times a fixed vector. -/
theorem lie_conjEntry {F : (configurationSpace n 3).Point → ℂ}
    (K : MixedFactorization (configurationSpace n 3) F) {e : K.carrier}
    (he : ∀ h, K.rep h e = e) (d : Fin n → ℂ) (i j : Fin n) (b : Root n 1) :
    (configurationSpace n 3).lie K.rep (Root.inner (proj13 n).copy b)
        (fun z => conjEntry d i j ((proj13 n).equiv z).2 • e) = fun z =>
      ((d b.col - d b.row) * (((proj13 n).equiv z).2.1.g 0).val i b.row *
        ((((proj13 n).equiv z).2.1.g 0)⁻¹).val b.col j) • e := by
  refine Eq.trans (congrArg curveDeriv (funext fun t => funext fun z => ?_))
    (curveDeriv_affine (fun z => conjEntry d i j ((proj13 n).equiv z).2 • e) _)
  rw [BorelSpace.mapRep_apply, map_smul, he, (proj13 n).equiv_smul, conjEntry_root, add_smul,
    mul_smul]
  rfl

/-- The same entry in a derived quotient by the middle copy, with its differential. -/
theorem push_conjEntry {F : (configurationSpace n 2).Point → ℂ}
    (K : MixedFactorization (configurationSpace n 3)
      fun z => F ((proj13 n).toMorphism.toFun z))
    (hK : ∀ T, T ≠ ∅ → ∀ z, K.diff T z = 0) {e : K.carrier} (he : ∀ h, K.rep h e = e)
    (d : Fin n → ℂ) (i j : Fin n) :
    ∃ w : ((proj13 n).pushObj K).carrier,
      (∀ y, w.1 ∅ y = ((y.1.g 0).val * Matrix.diagonal d * ((y.1.g 0)⁻¹).val) i j • e) ∧
      ∀ x y (b : Root n 1), (((proj13 n).pushObj K).diff ∅ x w).1 {b} y =
        ((d b.col - d b.row) * (y.1.g 0).val i b.row * ((y.1.g 0)⁻¹).val b.col j) • e := by
  let w : (proj13 n).fibreModule K.rep := ⟨_, function_mem K he (conjEntry_mem d i j)
    (conjEntry_diagonal d i j)⟩
  have hwV : ∀ V y, w.1 V y = if V = ∅ then conjEntry d i j y • e else 0 := fun _ _ => rfl
  have hw : ∀ y, w.1 ∅ y = conjEntry d i j y • e := fun y => (hwV ∅ y).trans (if_pos rfl)
  refine ⟨w, hw, fun x y b => (push_diff_root K hK w
    (fun V hV y => (hwV V y).trans (if_neg hV)) b x y).trans ?_⟩
  rw [show (fun z => w.1 ∅ ((proj13 n).equiv z).2) =
    fun z => conjEntry d i j ((proj13 n).equiv z).2 • e from funext fun z => hw _,
    lie_conjEntry K he]
  exact congrArg (fun p : (configurationSpace n 2).Point × (proj13 n).fibre.Point =>
    ((d b.col - d b.row) * (p.2.1.g 0).val i b.row * ((p.2.1.g 0)⁻¹).val b.col j) • e)
    ((proj13 n).equiv.apply_symm_apply (x, y))

/-- The differential of a convolution on functions on the fibre `G × 𝔫`: for factors without
corrections and fixed vectors `u`, `v` of them, the entry `(g D g⁻¹)ᵢⱼ` times `u ⊗ v`, with `D`
diagonal, lies in the convolution, and the part of its differential in the direction of a root
`(r, c)` of the middle copy is the derivative of that entry along the root. -/
theorem diff_conjEntry {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : ∀ T, T ≠ ∅ → ∀ z, X.diff T z = 0) (hY : ∀ T, T ≠ ∅ → ∀ z, Y.diff T z = 0)
    {u : X.carrier} {v : Y.carrier} (hu : ∀ h, X.rep h u = u) (hv : ∀ h, Y.rep h v = v)
    (d : Fin n → ℂ) (i j : Fin n) :
    ∃ w : (convolutionObj X Y).carrier,
      (∀ y, w.1 ∅ y =
        ((y.1.g 0).val * Matrix.diagonal d * ((y.1.g 0)⁻¹).val) i j • TensorProduct.tmul ℂ u v) ∧
      ∀ x y (b : Root n 1), ((convolutionObj X Y).diff ∅ x w).1 {b} y =
        ((d b.col - d b.row) * (y.1.g 0).val i b.row * ((y.1.g 0)⁻¹).val b.col j) •
          TensorProduct.tmul ℂ u v :=
  push_conjEntry (F := potential n) (convolutionKernel X Y)
    (fun _ hT z => kernel_diff_eq_zero hX hY hT z)
    (e := TensorProduct.tmul ℂ u v) (fun _ => (TensorProduct.map_tmul _ _ _ _).trans
      (congrArg₂ (TensorProduct.tmul ℂ) (hu _) (hv _))) d i j

/-- The same on the homotopy categories. -/
theorem functor_diff_conjEntry
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : ∀ T, T ≠ ∅ → ∀ z, X.diff T z = 0) (hY : ∀ T, T ≠ ∅ → ∀ z, Y.diff T z = 0)
    {u : X.carrier} {v : Y.carrier} (hu : ∀ h, X.rep h u = u) (hv : ∀ h, Y.rep h v = v)
    (d : Fin n → ℂ) (i j : Fin n) :
    let C := (convolution n).obj ((CategoryTheory.Quotient.functor _).obj X,
      (CategoryTheory.Quotient.functor _).obj Y)
    ∃ w : C.as.carrier,
      (∀ y, w.1 ∅ y =
        ((y.1.g 0).val * Matrix.diagonal d * ((y.1.g 0)⁻¹).val) i j • TensorProduct.tmul ℂ u v) ∧
      ∀ x y (b : Root n 1), (C.as.diff ∅ x w).1 {b} y =
        ((d b.col - d b.row) * (y.1.g 0).val i b.row * ((y.1.g 0)⁻¹).val b.col j) •
          TensorProduct.tmul ℂ u v :=
  diff_conjEntry hX hY hu hv d i j

/-! ### The corrections -/

/-- A correction of a pullback at roots of the two copies that are kept is that of the
factorization. -/
theorem pullback_diff_map (k : Fin 3)
    (Z : MixedFactorization (configurationSpace n 2) (potential n)) (U : Finset (Root n 2))
    (z : (configurationSpace n 3).Point) :
    ((forgetCopy n 2 k).toMorphism.pullbackObj Z).diff (U.map (Root.outer k)) z =
      Z.diff U ((forgetCopy n 2 k).toMorphism.toFun z) :=
  congrFun (Forms.comap_apply_map (e := Root.mapCopy (forgetCopy n 2 k).toMorphism.copies)
    (forgetCopy n 2 k).toMorphism.toFun Z.diff U) z

/-- A correction of a pullback at a set with a root of the forgotten copy is zero. -/
theorem pullback_diff_eq_zero (k : Fin 3)
    (Z : MixedFactorization (configurationSpace n 2) (potential n)) {T : Finset (Root n 3)}
    (hT : ∃ a ∈ T, a.copy = k) (z : (configurationSpace n 3).Point) :
    ((forgetCopy n 2 k).toMorphism.pullbackObj Z).diff T z = 0 := by
  refine congrFun (Forms.comap_apply_of_forall_ne
    (e := Root.mapCopy (forgetCopy n 2 k).toMorphism.copies) _ Z.diff fun U hU => ?_) z
  obtain ⟨a, ha, rfl⟩ := hT
  rw [hU] at ha
  obtain ⟨b, -, hb⟩ := Finset.mem_map.1 ha
  exact Fin.succAbove_ne a.copy b.copy (congrArg Root.copy hb)

/-- If the corrections of a factorization involve one copy each, so do those of its pullback. -/
theorem pullback_diff_split {k : Fin 3}
    {Z : MixedFactorization (configurationSpace n 2) (potential n)}
    (hZ : ∀ T, (∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy) → Z.diff T = 0) {T : Finset (Root n 3)}
    (hT : ∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy) (z : (configurationSpace n 3).Point) :
    ((forgetCopy n 2 k).toMorphism.pullbackObj Z).diff T z = 0 := by
  by_cases h : ∃ a ∈ T, a.copy = k
  · exact pullback_diff_eq_zero k Z h z
  · push Not at h
    obtain ⟨U, rfl⟩ : ∃ U : Finset (Root n 2), U.map (Root.outer k) = T := by
      refine ⟨Root.outerPart k T, ?_⟩
      have hi : Root.innerPart k T = ∅ := Finset.eq_empty_of_forall_notMem fun b hb =>
        h _ (Finset.mem_filter.1 hb).2 rfl
      have := Root.join_parts k T
      rwa [hi, Root.join, Finset.map_empty, Finset.union_empty] at this
    obtain ⟨a', ha, b', hb, hab⟩ := hT
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
    rw [pullback_diff_map, hZ U ⟨a, ha', b, hb', fun e => hab (congrArg k.succAbove e)⟩]
    rfl

/-- If the corrections of the two factors involve one
copy of `𝔫` each, those of the convolution are the left one of the left factor and the right one of
the right factor, with the sign for passing the form of the middle copy; none mixes the copies. -/
theorem corrections_convolution
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : ∀ T, (∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy) → X.diff T = 0)
    (hY : ∀ T, (∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy) → Y.diff T = 0)
    {U : Finset (Root n 2)} (hU : U ≠ ∅) (w : (convolutionObj X Y).carrier)
    (V : Finset (Root n 1)) (x : (configurationSpace n 2).Point) (y : (proj13 n).fibre.Point) :
    let z := (proj13 n).equiv.symm (x, y)
    let s : ℂ := ((-1) ^ (1 + U.card)) ^ V.card
    let c := Subtype.val (p := (· ∈ (proj13 n).fibreModule (convolutionKernel X Y).rep))
      ((convolutionObj X Y).diff U x w) V y
    ((∀ a ∈ U, a.copy = 0) →
        c = s • (X.diff U ((proj12 n).toFun z)).rTensor Y.carrier (w.1 V y)) ∧
      ((∀ a ∈ U, a.copy = 1) → c = s • TensorProduct.map (X.sign ^ (1 + U.card))
        (Y.diff U ((proj23 n).toFun z)) (w.1 V y)) ∧
      ((∃ a ∈ U, ∃ b ∈ U, a.copy ≠ b.copy) → c = 0) := by
  intro z s c
  have hK : ∀ T, (convolutionKernel X Y).diff T z =
      ((((proj12 n).pullbackObj X).diff T z).rTensor ((proj23 n).pullbackObj Y).carrier +
        TensorProduct.map (((proj12 n).pullbackObj X).sign ^ (1 + T.card : ℤ).natAbs)
          (((proj23 n).pullbackObj Y).diff T z) :
        ((proj12 n).pullbackObj X).carrier ⊗[ℂ] ((proj23 n).pullbackObj Y).carrier →ₗ[ℂ] _) :=
    fun _ => rfl
  have hsplit : ∀ T : Finset (Root n 3), (∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy) →
      (convolutionKernel X Y).diff T z = 0 := fun T hT => by
    rw [hK, pullback_diff_split hX hT, pullback_diff_split hY hT, LinearMap.rTensor_zero,
      TensorProduct.map_zero_right, add_zero]
    rfl
  obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.2 hU
  have hc : c = s • (convolutionKernel X Y).diff (U.map (Root.outer 1)) z (w.1 V y) := by
    refine (PushSanity.diff_push_other (proj13 n) (convolutionKernel X Y) w hU V x y).trans ?_
    have hj : Root.join (proj13 n).copy U ∅ = U.map (Root.outer 1) := by
      rw [Root.join, Finset.map_empty, Finset.union_empty]
      rfl
    rw [Finset.sum_eq_single ∅]
    · rw [hj, Finset.sdiff_empty, smul_smul, ← mul_assoc, Finset.card_map]
      refine congrArg (· • _) ?_
      have h1 := Root.joinSign_mul_self (proj13 n).copy U V
      have h2 : Forms.shuffle (U.map (Root.outer (1 : Fin 3)))
          (V.map (Root.inner (proj13 n).copy)) = Root.joinSign (proj13 n).copy U V := rfl
      rw [h2, h1, one_mul]
      exact congrArg (· ^ V.card) (zpow_natCast (-1 : ℂ) (1 + U.card) ▸ by push_cast; rfl)
    · intro A hA hA0
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hA0
      have h0 := hsplit (Root.join (proj13 n).copy U A) ⟨Root.outer (proj13 n).copy a₀,
        (Root.outer_mem_join _).2 ha₀, Root.inner (proj13 n).copy b, (Root.inner_mem_join _).2 hb,
        Fin.succAbove_ne (proj13 n).copy a₀.copy⟩
      refine (congrArg (_ • ·) ?_).trans (smul_zero _)
      exact LinearMap.congr_fun h0 _
    · exact fun h => absurd (Finset.empty_mem_powerset V) h
  have hmove : ∀ (i k : Fin 3) (l : Fin 2), (∀ a ∈ U, a.copy = l) →
      i.succAbove l = k.succAbove l → U.map (Root.outer i) = U.map (Root.outer k) := by
    intro i k l h e
    rw [Finset.map_eq_image, Finset.map_eq_image]
    refine Finset.image_congr fun a ha => Root.ext' ?_ rfl rfl
    show i.succAbove a.copy = k.succAbove a.copy
    rw [h a ha, e]
  have hmem : ∀ k l, (∀ a ∈ U, a.copy = l) → ∃ b ∈ U.map (Root.outer k), b.copy = k.succAbove l :=
    fun k l h => ⟨_, Finset.mem_map_of_mem _ ha₀, congrArg k.succAbove (h a₀ ha₀)⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := pullback_diff_eq_zero 0 Y (hmem 1 0 h) z
    have h1 := pullback_diff_map 2 X U z
    rw [← hmove 1 2 0 h (by decide)] at h1
    rw [hc, hK, h0, h1, TensorProduct.map_zero_right, add_zero]
    rfl
  · have h0 := pullback_diff_eq_zero 2 X (hmem 1 1 h) z
    have h1 := pullback_diff_map 0 Y U z
    rw [← hmove 1 0 1 h (by decide)] at h1
    have hk : (1 + ((U.map (Root.outer 1)).card : ℤ)).natAbs = 1 + U.card := by
      rw [Finset.card_map]
      omega
    rw [hc, hK, h0, h1, hk, LinearMap.rTensor_zero, zero_add]
    rfl
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    rw [hc, hsplit _ ⟨_, Finset.mem_map_of_mem _ ha, _, Finset.mem_map_of_mem _ hb, fun e => hab
      (Fin.succAbove_right_injective e)⟩]
    exact smul_zero s

/-! ### The slice of the action of `G` -/

open FurtherTheory.GSlice in
/-- The pullback `p∘*` from the slice `𝒳₂°` of the action of `G` is an equivalence that carries the
convolution of the slice, along its projections `π₁₂°`, `π₂₃°` and `π₁₃°`, to that of `𝒳₂`. -/
theorem slice_convolution (n : ℕ) :
    let p := slicePullbackHomotopy (slicePotential_toSlice (n := n))
    p.IsEquivalence ∧ Nonempty (((slicePi12 n).pullbackHomotopy.prod (slicePi23 n).pullbackHomotopy ⋙
      EquivariantHomotopyCategory.tensor _ _ _ ⋙
      EquivariantHomotopyCategory.ofPotentialEq slicePotential_add ⋙
      (slicePi13 n).pushHomotopy) ⋙ p ≅ p.prod p ⋙ convolution n) :=
  ⟨inferInstance, ⟨sliceConvolutionIso n⟩⟩

open FurtherTheory.GSlice in
/-- The same for two factorizations, before homotopy, and the formulas of the three projections of
the slice. -/
theorem slice_convolutionObj
    (X Y : MixedFactorization (sliceSpace n 1) (slicePotential n)) :
    let p := slicePullback (slicePotential_toSlice (n := n))
    Nonempty (p.obj ((slicePi13 n).pushObj (EquivariantFactorization.ofPotentialEqObj
        slicePotential_add (EquivariantFactorization.tensorObj ((slicePi12 n).pullbackObj X)
          ((slicePi23 n).pullbackObj Y)))) ≅ convolutionObj (p.obj X) (p.obj Y)) ∧
      ∀ (z : SlicePoint n 2),
        let z₁₂ : SlicePoint n 1 := (slicePi12 n).toFun z
        let z₂₃ : SlicePoint n 1 := (slicePi23 n).toFun z
        let z₁₃ : SlicePoint n 1 := (slicePi13 n).toMorphism.toFun z
        (z₁₂.X = z.X ∧ z₁₂.g 0 = z.g 0) ∧
          (z₂₃.X = ((z.g 0)⁻¹).val * z.X * (z.g 0).val ∧ z₂₃.g 0 = z.g 1) ∧
            z₁₃.X = z.X ∧ z₁₃.g 0 = z.g 0 * z.g 1 := by
  refine ⟨⟨sliceConvolutionObjIso X Y⟩, fun z => ?_⟩
  rw [slicePi12_apply, slicePi23_apply, slicePi13_apply]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ### The relations of the braid group -/

/-- The crossings satisfy the relations of the braid group: a negative and a positive crossing of
the same strands are inverse, negative crossings of disjoint pairs of strands commute, and those of
neighbouring pairs satisfy the cubic relation. -/
theorem braid_relations {n : ℕ} {i j : Fin (n - 1)}
    {U N M P : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (hN : IsNegativeCrossing i N) (hM : IsNegativeCrossing j M)
    (hP : IsPositiveCrossing i P) :
    Nonempty ((homotopyClass n).obj (convolutionObj N P) ≅ (homotopyClass n).obj U) ∧
      (i.val + 2 ≤ j.val → Nonempty ((homotopyClass n).obj (convolutionObj N M) ≅
        (homotopyClass n).obj (convolutionObj M N))) ∧
      (i.val + 1 = j.val →
        Nonempty ((homotopyClass n).obj (convolutionObj (convolutionObj N M) N) ≅
          (homotopyClass n).obj (convolutionObj (convolutionObj M N) M))) :=
  ⟨nonempty_iso_convolutionObj_negative_positive hU hP hN, fun h => nonempty_iso_far h hN hM,
    fun h => nonempty_iso_cubic h hN hM⟩

/-- On the homotopy categories negative crossings of disjoint pairs of strands commute, and a
negative and a positive crossing of the same strands are inverse. -/
theorem functor_crossings {i j : Fin (n - 1)}
    {U N M P : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (hN : IsNegativeCrossing i N) (hM : IsNegativeCrossing j M)
    (hP : IsPositiveCrossing i P) :
    let C := fun X : MixedFactorization (configurationSpace n 2) (potential n) =>
      (homotopyClass n).obj X
    (i.val + 2 ≤ j.val →
      Nonempty ((convolution n).obj (C N, C M) ≅ (convolution n).obj (C M, C N))) ∧
        Nonempty ((convolution n).obj (C N, C P) ≅ C U) :=
  ⟨(braid_relations hU hN hM hP).2.1, (braid_relations hU hN hM hP).1⟩

end OblomkovRozansky.ConvolutionSanity

end
