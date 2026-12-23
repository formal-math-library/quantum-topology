import Canon.Lemmas.SatakeTheory.DeRhamLine.ConeConnection
import Canon.Lemmas.SatakeTheory.DeRhamLine.CoordinateImage
import Canon.SatakeTheory.GroundLinear

/-!
# Cones that resolve complexes of modules

Let `ρ : R → A` be a map of `k`-algebras, `K` a complex of left `A`-modules and `N` a semifree
complex over `k` that is isomorphic to `K`.  Then `r ⊗ v ↦ ρ(r) v` maps the base change of `N` to
`K`.  If `R` has the powers of `t` as a basis and `X` is the action of `t`, this map extends to the
cone of `t ⊗ 1 - 1 ⊗ X`, where it is bijective on cycles up to boundaries.

## Main definitions and results

* `SatakeTheory.DeRhamLine.evaluate ρ i`: the map from the base change;
* `SatakeTheory.DeRhamLine.coneModel`, `SatakeTheory.DeRhamLine.coneValue`: the cone, with its map;
* `SatakeTheory.DeRhamLine.exists_cycle`, `SatakeTheory.DeRhamLine.exists_boundary`.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ConnectionModule SatakeTheory.ConnectionModule
  DirectSum

namespace SatakeTheory.DeRhamLine

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}
  {A : Type u} [Ring A] [Algebra k A] (ρ : R.obj.carrier →ₐ[k] A)
  {K : ChainComplex (ModuleCat.{u} A) ℤ} {N : SemifreeModule (groundAlgebra k).obj}
  (i : N.toDGModule ⟶ total k K)

/-- A map to a complex of `A`-modules, on elements. -/
def elements : N.toDGModule.carrier →+ ⨁ n, K.X n :=
  i.toLinearMap.toAddMonoidHom

/-- The element of a complex of `A`-modules given by an element of the base change of a complex of
`k`-modules: `r ⊗ v` goes to `r v`. -/
def evaluate : (extended R N).carrier →+ ⨁ n, K.X n :=
  letI := Module.compHom (⨁ n, K.X n) ρ.toRingHom
  (Finsupp.linearCombination R.obj.carrier fun b => elements i (N.gen b).val).toAddMonoidHom

variable {ρ i}

theorem evaluate_smul (r : R.obj.carrier) (u : (extended R N).carrier) :
    evaluate ρ i (r • u) = ρ r • evaluate ρ i u :=
  let := Module.compHom (⨁ n, K.X n) ρ.toRingHom
  (Finsupp.linearCombination R.obj.carrier fun b => elements i (N.gen b).val).map_smul r u

theorem evaluate_gen (b : N.basis) :
    evaluate ρ i ((N.baseChange (unitMap R).hom).gen b).val = elements i (N.gen b).val := by
  let := Module.compHom (⨁ n, K.X n) ρ.toRingHom
  exact (Finsupp.linearCombination_single R.obj.carrier 1 b).trans (one_smul _ _)

theorem evaluate_constants (v : N.toDGModule.carrier) :
    evaluate ρ i (constants R N v) = elements i v := by
  refine DFunLike.congr_fun (SemifreeModule.addHom_ext_gen (M := N)
    (f := (evaluate ρ i).comp (constants R N)) (g := elements i) fun b c => ?_) v
  have h := (constants_smul (R := R) c (N.gen b).val).trans
    (congrArg (algebraMap k R.obj.carrier c • ·)
      (SemifreeModule.toBaseChange_gen (unitMap R).hom b))
  refine (congrArg (evaluate ρ i) h).trans ((evaluate_smul _ _).trans ?_)
  refine Eq.trans ?_ (map_smul_apply i c (N.gen b).val).symm
  rw [evaluate_gen]
  exact congrArg (· • elements i (N.gen b).val) (ρ.commutes c)

/-- Maps of complexes over the ground ring and of `A`-modules that agree, on the base change. -/
theorem evaluate_extendedHom {K' : ChainComplex (ModuleCat.{u} A) ℤ}
    {N' : SemifreeModule (groundAlgebra k).obj} {i' : N'.toDGModule ⟶ total k K'}
    {f : N.toDGModule ⟶ N'.toDGModule} {g : (⨁ n, K.X n) →+ ⨁ n, K'.X n}
    (hg : ∀ r x, g (ρ r • x) = ρ r • g x)
    (hf : ∀ v, elements i' (f.toLinearMap v) = g (elements i v)) (u : (extended R N).carrier) :
    evaluate ρ i' ((extendedHom R f).toLinearMap u) = g (evaluate ρ i u) := by
  refine DFunLike.congr_fun (extended_addHom_ext
    (f := (evaluate ρ i').comp (extendedHom R f).toLinearMap.toAddMonoidHom)
    (g := g.comp (evaluate ρ i)) fun v r => ?_) u
  change evaluate ρ i' ((extendedHom R f).toLinearMap (r • _)) = g (evaluate ρ i (r • _))
  rw [map_smul, evaluate_smul, evaluate_smul, hg, extendedHom_constants, evaluate_constants,
    evaluate_constants, hf]

/-- The connection acts as an element of `A` that differentiates the functions. -/
theorem evaluate_del {D : N.toDGModule ⟶ N.toDGModule} {a : A}
    (ha : ∀ r, a * ρ r = ρ r * a + ρ (δ.toLinearMap r))
    (hD : ∀ v, elements i (D.toLinearMap v) = a • elements i v) (u : (extended R N).carrier) :
    evaluate ρ i (coefficientDel δ N u + (extendedHom R D).toLinearMap u) =
      a • evaluate ρ i u := by
  refine DFunLike.congr_fun (extended_addHom_ext
    (f := (evaluate ρ i).comp (coefficientDel δ N + (extendedHom R D).toLinearMap.toAddMonoidHom))
    (g := (DistribSMul.toAddMonoidHom (⨁ n, K.X n) a).comp (evaluate ρ i)) fun v r => ?_) u
  change evaluate ρ i (coefficientDel δ N (r • _) + (extendedHom R D).toLinearMap (r • _)) =
    a • evaluate ρ i (r • _)
  rw [coefficientDel_smul, coefficientDel_constants, smul_zero, add_zero, map_smul, map_add,
    evaluate_smul, evaluate_smul, evaluate_smul, extendedHom_constants,
    evaluate_constants, evaluate_constants, hD, smul_smul, smul_smul, ha, add_smul, add_comm]

/-- The differential, for functions in degree zero that are cycles. -/
theorem evaluate_d (h0 : ∀ r, r ∈ R.obj.deg 0) (hd : ∀ r, R.obj.d r = 0)
    (u : (extended R N).carrier) :
    evaluate ρ i ((extended R N).d u) = totalDifferential K (evaluate ρ i u) := by
  refine DFunLike.congr_fun (extended_addHom_ext
    (f := (evaluate ρ i).comp (extended R N).d)
    (g := (totalDifferential K).toAddMonoidHom.comp (evaluate ρ i)) fun v r => ?_) u
  change evaluate ρ i ((extended R N).d (r • _)) = totalDifferential K (evaluate ρ i (r • _))
  rw [(extended R N).d_smul _ (h0 r), hd, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one,
    one_smul, evaluate_smul, evaluate_smul, map_smul, ← constants_d,
    evaluate_constants, evaluate_constants]
  exact congrArg (ρ r • ·) (i.map_d _)

section Cone

variable {t : R.obj.carrier} (ht : DGDerivation.IsCoordinate δ t)
  {X D : N.toDGModule ⟶ N.toDGModule}
  (hDX : X ≫ D = D ≫ X + 𝟙 _)

/-- The module with connection that resolves a complex of modules. -/
abbrev coneModel : ConnectionModule δ :=
  ConnectionModule.cone (coordinateMap ht hDX)

/-- An element of the resolution, given by its parts. -/
def conePoint (y x : (extended R N).carrier) : (coneModel ht hDX).toSemifree.toDGModule.carrier :=
  pair (ofOperator δ D) y x

variable (ρ i) in
/-- The element of the complex given by an element of the cone. -/
def coneValue : (coneModel ht hDX).toSemifree.toDGModule.carrier →+ ⨁ n, K.X n :=
  (evaluate ρ i).comp (SemifreeModule.coneTargetPart (A := R.obj)
    (N := N.baseChange (unitMap R).hom) (M := N.baseChange (unitMap R).hom))

variable {ht hDX}

theorem coneValue_pair (y x : (extended R N).carrier) :
    coneValue ρ i ht hDX (conePoint ht hDX y x) = evaluate ρ i y :=
  congrArg (evaluate ρ i) (SemifreeModule.coneTargetPart_conePair
    (N := N.baseChange (unitMap R).hom) (M := N.baseChange (unitMap R).hom) y x)

theorem coneValue_smul (r : R.obj.carrier)
    (z : (coneModel ht hDX).toSemifree.toDGModule.carrier) :
    coneValue ρ i ht hDX (r • z) = ρ r • coneValue ρ i ht hDX z :=
  (congrArg (evaluate ρ i) (SemifreeModule.coneTargetPart_smul (N := N.baseChange (unitMap R).hom)
    (M := N.baseChange (unitMap R).hom) r z)).trans (evaluate_smul r _)

theorem coneValue_del {a : A} (ha : ∀ r, a * ρ r = ρ r * a + ρ (δ.toLinearMap r))
    (hD : ∀ v, elements i (D.toLinearMap v) = a • elements i v)
    (z : (coneModel ht hDX).toSemifree.toDGModule.carrier) :
    coneValue ρ i ht hDX ((coneModel ht hDX).del z) = a • coneValue ρ i ht hDX z :=
  (coneValue_pair _ _).trans (evaluate_del ha hD _)

/-- The values vanish on the image of the endomorphism of which the cone is taken. -/
theorem evaluate_coordinateSub (h0 : ∀ r, r ∈ R.obj.deg 0)
    (hX : ∀ v, elements i (X.toLinearMap v) = ρ t • elements i v) (u : (extended R N).carrier) :
    evaluate ρ i ((coordinateSub ht X).toLinearMap u) = 0 := by
  have hcomm : ∀ r, t * r = r * t := fun r => by
    rw [R.property (h0 t) (h0 r)]
    simp
  rw [coordinateSub_apply, map_sub, evaluate_smul, evaluate_extendedHom
    (g := DistribSMul.toAddMonoidHom (⨁ n, K.X n) (ρ t)) (fun r x => ?_) hX]
  · exact sub_self _
  · change ρ t • ρ r • x = ρ r • ρ t • x
    rw [smul_smul, smul_smul, ← map_mul, hcomm, map_mul]

theorem d_pair (y x : (extended R N).carrier) :
    (coneModel ht hDX).toSemifree.toDGModule.d (conePoint ht hDX y x) =
      conePoint ht hDX ((extended R N).d y + (coordinateSub ht X).toLinearMap x)
        (-(extended R N).d x) :=
  SemifreeModule.extendD_conePair (toDGModuleHom (coordinateMap ht hDX)) y x

theorem exists_pair (z : (coneModel ht hDX).toSemifree.toDGModule.carrier) :
    ∃ y x : (extended R N).carrier, conePoint ht hDX y x = z :=
  ⟨_, _, SemifreeModule.conePair_coneTargetPart_coneSourcePart z⟩

theorem exists_pair_of_mem {n : ℤ} {z : (coneModel ht hDX).toSemifree.toDGModule.carrier}
    (hz : z ∈ (coneModel ht hDX).toSemifree.toDGModule.deg n) :
    ∃ y ∈ (extended R N).deg n, ∃ x ∈ (extended R N).deg (n - 1), conePoint ht hDX y x = z :=
  ⟨_, SemifreeModule.coneTargetPart_mem (toDGModuleHom (coordinateMap ht hDX)) hz, _,
    SemifreeModule.coneSourcePart_mem (toDGModuleHom (coordinateMap ht hDX)) hz,
    SemifreeModule.conePair_coneTargetPart_coneSourcePart z⟩

theorem eq_of_conePoint_eq {y x y' x' : (extended R N).carrier}
    (h : conePoint ht hDX y x = conePoint ht hDX y' x') : y = y' :=
  (SemifreeModule.coneTargetPart_conePair _ _).symm.trans
    ((congrArg SemifreeModule.coneTargetPart h).trans (SemifreeModule.coneTargetPart_conePair _ _))

theorem conePoint_zero : conePoint ht hDX 0 0 = 0 :=
  (congrArg₂ (conePoint ht hDX) (map_zero SemifreeModule.coneTargetPart).symm
    (map_zero SemifreeModule.coneSourcePart).symm).trans
      (SemifreeModule.conePair_coneTargetPart_coneSourcePart 0)

theorem coneValue_d (h0 : ∀ r, r ∈ R.obj.deg 0) (hd : ∀ r, R.obj.d r = 0)
    (hX : ∀ v, elements i (X.toLinearMap v) = ρ t • elements i v)
    (z : (coneModel ht hDX).toSemifree.toDGModule.carrier) :
    coneValue ρ i ht hDX ((coneModel ht hDX).toSemifree.toDGModule.d z) =
      totalDifferential K (coneValue ρ i ht hDX z) := by
  obtain ⟨y, x, rfl⟩ := exists_pair z
  rw [d_pair, coneValue_pair, coneValue_pair, map_add, evaluate_coordinateSub h0 hX, add_zero,
    evaluate_d h0 hd]

/-- Maps of resolutions, on the values. -/
theorem coneValue_map {K' : ChainComplex (ModuleCat.{u} A) ℤ}
    {N' : SemifreeModule (groundAlgebra k).obj} {i' : N'.toDGModule ⟶ total k K'}
    {X' D' : N'.toDGModule ⟶ N'.toDGModule} {hDX' : X' ≫ D' = D' ≫ X' + 𝟙 _} {f : K ⟶ K'}
    {g : N.toDGModule ⟶ N'.toDGModule}
    (hg : ∀ v, elements i' (g.toLinearMap v) = totalMap f (elements i v))
    {z : (coneModel ht hDX).toSemifree.toDGModule.carrier}
    {z' : (coneModel ht hDX').toSemifree.toDGModule.carrier}
    (hz : SemifreeModule.coneTargetPart z' =
      (extendedHom R g).toLinearMap (SemifreeModule.coneTargetPart z)) :
    coneValue ρ i' ht hDX' z' = totalMap f (coneValue ρ i ht hDX z) :=
  (congrArg (evaluate ρ i') hz).trans (evaluate_extendedHom (g := (totalMap f).toAddMonoidHom)
    (fun r x => (totalMap f).map_smul (ρ r) x) hg _)

end Cone

section Elements

variable {t : R.obj.carrier} {ht : DGDerivation.IsCoordinate δ t}
  {X D : N.toDGModule ⟶ N.toDGModule}
  {hDX : X ≫ D = D ≫ X + 𝟙 _} (e : N.toDGModule ≅ total k K)
  (b : Module.Basis ℕ k R.obj.carrier) (hb : ∀ m, b m = t ^ m)
  (hX : ∀ v, elements e.hom (X.toLinearMap v) = ρ t • elements e.hom v)

/-- The element of the semifree complex given by one of the complex. -/
def preimage {n : ℤ} : K.X n →+ N.toDGModule.carrier :=
  (show (⨁ n, K.X n) →+ N.toDGModule.carrier from e.inv.toLinearMap.toAddMonoidHom).comp
    (term K n).toAddMonoidHom

variable {e}

theorem preimage_mem {n : ℤ} (m : K.X n) : preimage e m ∈ N.toDGModule.deg n :=
  e.inv.map_mem ⟨m, rfl⟩

theorem elements_preimage {n : ℤ} (m : K.X n) : elements e.hom (preimage e m) = term K n m :=
  congrArg (fun f : total k K ⟶ total k K => f.toLinearMap (show (total k K).carrier from
    term K n m)) e.inv_hom_id

theorem elements_injective : Function.Injective (elements e.hom) := fun v w h =>
  (congrArg (fun f : N.toDGModule ⟶ N.toDGModule => f.toLinearMap v) e.hom_inv_id).symm.trans
    ((congrArg e.inv.toLinearMap h).trans
      (congrArg (fun f : N.toDGModule ⟶ N.toDGModule => f.toLinearMap w) e.hom_inv_id))

theorem d_preimage {n l : ℤ} (h : l = n - 1) (m : K.X n) :
    N.toDGModule.d (preimage e m) = preimage e (K.d n l m) := by
  subst h
  exact (e.inv.map_d _).symm.trans (congrArg e.inv.toLinearMap (totalDifferential_term K n m))

/-- A cycle of the complex is the value at one of the cone. -/
theorem exists_cycle {n : ℤ} (m : K.X n) (hm : K.d n (n - 1) m = 0) :
    ∃ z ∈ (coneModel ht hDX).toSemifree.toDGModule.deg n,
      (coneModel ht hDX).toSemifree.toDGModule.d z = 0 ∧
        coneValue ρ e.hom ht hDX z = term K n m := by
  refine ⟨conePoint ht hDX (constants R N (preimage e m)) 0,
    SemifreeModule.conePair_mem _ (constants_mem (preimage_mem m)) (zero_mem _), ?_, ?_⟩
  · rw [d_pair, ← constants_d, d_preimage rfl, hm, map_zero, map_zero, map_zero, map_zero, neg_zero,
      add_zero, conePoint_zero]
  · rw [coneValue_pair, evaluate_constants, elements_preimage]

include hb hX

/-- The value at an element of degree `n`. -/
theorem evaluate_eq_term (ht : DGDerivation.IsCoordinate δ t) {n : ℤ} {y : (extended R N).carrier}
    (hy : y ∈ (extended R N).deg n) :
    evaluate ρ e.hom y = term K n (evaluate ρ e.hom y n) := by
  obtain ⟨v, hv, w, -, rfl⟩ := exists_eq_constants_add (ht := ht) (X := X) b hb hy
  rw [map_add, evaluate_coordinateSub (mem_zero_of_basis b hb ht.mem) hX, add_zero,
    evaluate_constants]
  obtain ⟨m, hm⟩ := e.hom.map_mem hv
  have hm' : term K n m = elements e.hom v := hm
  rw [← hm']
  exact congrArg (term K n) (DirectSum.lof_apply (R := A) (M := fun n => K.X n) n m).symm

/-- A cycle with a boundary as value is a boundary. -/
theorem exists_boundary {n : ℤ} {z : (coneModel ht hDX).toSemifree.toDGModule.carrier}
    (hz : z ∈ (coneModel ht hDX).toSemifree.toDGModule.deg n)
    (hzd : (coneModel ht hDX).toSemifree.toDGModule.d z = 0) (m : K.X (n + 1))
    (hm : coneValue ρ e.hom ht hDX z n = K.d (n + 1) n m) :
    ∃ z' ∈ (coneModel ht hDX).toSemifree.toDGModule.deg (n + 1),
      (coneModel ht hDX).toSemifree.toDGModule.d z' = z := by
  obtain ⟨y, hy, x, hx, rfl⟩ := exists_pair_of_mem hz
  obtain ⟨v, hv, w, hw, rfl⟩ := exists_eq_constants_add (ht := ht) (X := X) b hb hy
  have hv' : v = N.toDGModule.d (preimage e m) := elements_injective (e := e) (by
    have h := evaluate_eq_term b hb hX ht hy
    rw [← coneValue_pair (ht := ht) (hDX := hDX) _ x, hm, coneValue_pair, map_add,
      evaluate_coordinateSub (mem_zero_of_basis b hb ht.mem) hX, add_zero, evaluate_constants] at h
    rw [h, d_preimage (add_sub_cancel_right n 1).symm, elements_preimage])
  have hx' : x = -(extended R N).d w := eq_neg_of_add_eq_zero_right
    (coordinateSub_injective b hb (ht := ht) (X := X) (by
      have h := eq_of_conePoint_eq ((d_pair _ x).symm.trans (hzd.trans conePoint_zero.symm))
      rw [map_add, ← constants_d, hv', N.toDGModule.d_d, map_zero, zero_add,
        ← (coordinateSub ht X).map_d] at h
      rw [map_add, h, map_zero]))
  refine ⟨conePoint ht hDX (constants R N (preimage e m)) w, SemifreeModule.conePair_mem _
    (constants_mem (preimage_mem m)) (by rwa [add_sub_cancel_right]), ?_⟩
  rw [d_pair, ← constants_d, ← hv', ← hx']

end Elements

end SatakeTheory.DeRhamLine
