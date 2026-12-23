import Canon.Lemmas.StatementNotions.SatakeTorus.DeRhamDegree

/-!
# The parts of the values of a crystal on the affine Grassmannian of a torus

At a de Rham point over `R` the value of a crystal is made of its values at the rational points:
each rational point gives a semilinear map into it, fixed by the idempotent of that point, natural
in `R`, and a linear map out of the value is exactly a family of such semilinear maps.

## Main definitions

* `StatementNotions.SatakeTorus.part`: the map from the value at a rational point.
* `StatementNotions.SatakeTorus.crystalMap`: the map of crystals of maps at the rational points.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k]

/-- The structure map of an algebra. -/
abbrev scalarMap (R : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ R :=
  CommAlgCat.ofHom (Algebra.ofId k R)

section Piece

variable (R : CommAlgCat.{u} k) (e : R)

/-- The part of an algebra where an idempotent is one. -/
abbrev piece : CommAlgCat.{u} k := CommAlgCat.of k (R ⧸ Ideal.span ({1 - e} : Set R))

/-- The restriction to that part. -/
abbrev pieceMap : R ⟶ piece R e := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)

theorem pieceMap_surjective : Function.Surjective (pieceMap R e).hom :=
  Ideal.Quotient.mk_surjective

theorem pieceMap_idempotent : (pieceMap R e).hom e = 1 :=
  (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self (1 - e))).symm

variable {R e} (he : IsIdempotentElem e) (P : Type u) [AddCommGroup P] [Module R P]

/-- The restriction of a module to the part. -/
def pieceModuleMk : P →ₛₗ[(pieceMap R e).hom.toRingHom]
    (P ⧸ Ideal.span ({1 - e} : Set R) • (⊤ : Submodule R P)) where
  toFun := Submodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pieceModule_smul (r : R) (x : P ⧸ Ideal.span ({1 - e} : Set R) • (⊤ : Submodule R P)) :
    (pieceMap R e).hom r • x = r • x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Multiplication by the idempotent on the restriction. -/
def pieceModuleMul : (P ⧸ Ideal.span ({1 - e} : Set R) • (⊤ : Submodule R P)) →ₗ[R] P :=
  Submodule.liftQ _ (e • LinearMap.id) <| Submodule.smul_le.2 fun a ha x _ => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    change e • ((b * (1 - e)) • x) = 0
    rw [← mul_smul, mul_left_comm, he.mul_one_sub_self, mul_zero, zero_smul]

theorem pieceModuleMul_mk (x : P) : pieceModuleMul he P (pieceModuleMk P x) = e • x :=
  rfl

end Piece

variable {M : Type u} [AddCommGroup M] (A : Crystal (loopQuotient k (AddMonoidAlgebra k M)))
  {R S : CommAlgCat.{u} k} {z : DRPoint k M R}

section Back

variable {e : R} (he : IsIdempotentElem e) {z' : DRPoint k M (piece R e)}
  (h : pullPoint (pieceMap R e) z = z')

/-- Extension by zero from the value on a part of the algebra. -/
def pieceBack : A.value (piece R e) z' →+ A.value R z :=
  (pieceModuleMul he (A.value R z)).toAddMonoidHom.comp
    (A.desc (pieceMap R e) h (pieceModuleMk (A.value R z))).toAddMonoidHom

theorem pieceBack_transition (x : A.value R z) :
    pieceBack A he h (A.transition (pieceMap R e) h x) = e • x := by
  change pieceModuleMul he _ (A.desc (pieceMap R e) h (pieceModuleMk (A.value R z)) _) = _
  rw [A.desc_transition]
  rfl

theorem pieceBack_smul (r : R) (x : A.value (piece R e) z') :
    pieceBack A he h ((pieceMap R e).hom r • x) = r • pieceBack A he h x := by
  change pieceModuleMul he _ (A.desc (pieceMap R e) h (pieceModuleMk (A.value R z)) _) = _
  rw [map_smul, pieceModule_smul, map_smul]
  rfl

theorem smul_pieceBack (x : A.value (piece R e) z') :
    e • pieceBack A he h x = pieceBack A he h x := by
  rw [← pieceBack_smul, pieceMap_idempotent, one_smul]

theorem transition_pieceBack (x : A.value (piece R e) z') :
    A.transition (pieceMap R e) h (pieceBack A he h x) = x := by
  let L : A.value (piece R e) z' →ₗ[piece R e] A.value (piece R e) z' :=
    { toFun := fun x => A.transition (pieceMap R e) h (pieceBack A he h x)
      map_add' := fun x x' => by rw [map_add, map_add]
      map_smul' := fun s x => by
        obtain ⟨r, rfl⟩ := pieceMap_surjective R e s
        rw [pieceBack_smul, LinearMap.map_smulₛₗ]
        rfl }
  have : L = LinearMap.id := A.ext_transition (pieceMap R e) h fun x => by
    change A.transition _ h (pieceBack A he h (A.transition _ h x)) = _
    rw [pieceBack_transition, LinearMap.map_smulₛₗ]
    exact (congrArg (· • _) (pieceMap_idempotent R e)).trans (one_smul _ _)
  exact LinearMap.congr_fun this x

include he in
/-- Elements fixed by an idempotent agree when their restrictions to its part do. -/
theorem eq_of_piece {x x' : A.value R z} (hx : e • x = x) (hx' : e • x' = x')
    (hxx : A.transition (pieceMap R e) h x = A.transition (pieceMap R e) h x') : x = x' := by
  rw [← hx, ← hx', ← pieceBack_transition A he h, hxx, pieceBack_transition]

end Back

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The value of a crystal at a rational point. -/
abbrev rationalValue (y : TorusGrassmannianPoints k M) : ModuleCat.{u} k :=
  A.value (CommAlgCat.of k k) (constPoint (CommAlgCat.of k k) y)

/-- On the part of a value a point has that value alone. -/
theorem pullPoint_pieceMap (z : DRPoint k M R) (y : TorusGrassmannianPoints k M) :
    pullPoint (pieceMap R (degreeIdempotent z y)) z = constPoint _ y := by
  refine eq_constPoint fun p => ?_
  rw [degree_pullPoint]
  refine (degreeIdempotent_notMem_iff z y _).1 fun hp => p.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← pieceMap_idempotent R (degreeIdempotent z y)]
  exact hp

/-- The value at a rational point inside the value at a point with that value. -/
abbrev constTransition (R : CommAlgCat.{u} k) (y : TorusGrassmannianPoints k M) :=
  A.transition (scalarMap R) (pullPoint_constPoint (scalarMap R) y)

variable (z) in
/-- **The map from the value at a rational point into the value at a point**: zero outside the
part where the point has that value. -/
def part (y : TorusGrassmannianPoints k M) :
    rationalValue A y →ₛₗ[algebraMap k R] A.value R z where
  toFun v := pieceBack A (isIdempotentElem_degreeIdempotent z y) (pullPoint_pieceMap z y)
    (constTransition A _ y v)
  map_add' v v' := by rw [map_add, map_add]
  map_smul' c v := by
    rw [LinearMap.map_smulₛₗ, ← pieceBack_smul A (isIdempotentElem_degreeIdempotent z y)
      (pullPoint_pieceMap z y)]
    rfl

theorem smul_part (y : TorusGrassmannianPoints k M) (v : rationalValue A y) :
    degreeIdempotent z y • part A z y v = part A z y v :=
  smul_pieceBack A (isIdempotentElem_degreeIdempotent z y) _ _

theorem transition_part (y : TorusGrassmannianPoints k M) (v : rationalValue A y) :
    A.transition (pieceMap R (degreeIdempotent z y)) (pullPoint_pieceMap z y) (part A z y v) =
      constTransition A _ y v :=
  transition_pieceBack A (isIdempotentElem_degreeIdempotent z y) _ _

theorem eq_part {y : TorusGrassmannianPoints k M} {v : rationalValue A y} {x : A.value R z}
    (hx : degreeIdempotent z y • x = x)
    (h : A.transition (pieceMap R (degreeIdempotent z y)) (pullPoint_pieceMap z y) x =
      constTransition A _ y v) : x = part A z y v :=
  eq_of_piece A (isIdempotentElem_degreeIdempotent z y) (pullPoint_pieceMap z y) hx
    (smul_part A y v) (h.trans (transition_part A y v).symm)

/-- **The parts are natural.** -/
theorem transition_part_map (f : R ⟶ S) {w : DRPoint k M S} (h : pullPoint f z = w)
    (y : TorusGrassmannianPoints k M) (v : rationalValue A y) :
    A.transition f h (part A z y v) = part A w y v := by
  have he : f.hom (degreeIdempotent z y) = degreeIdempotent w y := by
    rw [map_degreeIdempotent, h]
  refine eq_part A ?_ ?_
  · rw [← he]
    exact ((A.transition f h).map_smulₛₗ _ _).symm.trans
      (congrArg (A.transition f h) (smul_part A y v))
  · have hle : Ideal.span ({1 - degreeIdempotent z y} : Set R) ≤
        (Ideal.span ({1 - degreeIdempotent w y} : Set S)).comap f.hom := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_sub, map_one, he]
      exact Ideal.mem_span_singleton_self _
    let g : piece R (degreeIdempotent z y) ⟶ piece S (degreeIdempotent w y) :=
      CommAlgCat.ofHom (Ideal.quotientMapₐ _ f.hom hle)
    have hsq : pieceMap R (degreeIdempotent z y) ≫ g = f ≫ pieceMap S (degreeIdempotent w y) :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => rfl)
    have hsc : scalarMap (piece R (degreeIdempotent z y)) ≫ g = scalarMap _ :=
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
    have hg : pullPoint g (constPoint _ y) = constPoint (piece S (degreeIdempotent w y)) y :=
      pullPoint_constPoint g y
    have hfq : pullPoint (f ≫ pieceMap S (degreeIdempotent w y)) z = constPoint _ y := by
      rw [pullPoint, redMap, Functor.map_comp, Functor.map_comp_apply]
      exact (congrArg (pullPoint _) h).trans (pullPoint_pieceMap w y)
    have hqg : pullPoint (pieceMap R (degreeIdempotent z y) ≫ g) z = constPoint _ y := hsq ▸ hfq
    rw [← A.transition_comp f _ h _ hfq, ← A.transition_congr hsq hqg hfq,
      A.transition_comp _ g (pullPoint_pieceMap z y) hg hqg, transition_part]
    exact (A.transition_comp _ g _ hg (pullPoint_constPoint _ y) v).symm.trans
      (A.transition_congr hsc _ _ v)

/-- At a point with one value the part of that value is the map from the rational point. -/
theorem part_constPoint (y : TorusGrassmannianPoints k M) (v : rationalValue A y) :
    constTransition A R y v = part A (constPoint R y) y v := by
  refine eq_part A (by rw [degreeIdempotent_constPoint, one_smul]) ?_
  exact (A.transition_comp _ _ _ _ (pullPoint_constPoint _ y) v).symm.trans
    (A.transition_congr (CommAlgCat.hom_ext (Subsingleton.elim _ _)) _ _ v)

variable {P : Type u} [AddCommGroup P] [Module R P]

/-- **Linear maps out of a value agree when they agree on the parts.** -/
theorem part_ext {L L' : A.value R z →ₗ[R] P}
    (h : ∀ y v, L (part A z y v) = L' (part A z y v)) : L = L' := by
  refine LinearMap.ext fun x => ?_
  suffices hs : ∀ y, L (degreeIdempotent z y • x) = L' (degreeIdempotent z y • x) by
    rw [← one_smul R x, ← sum_degreeIdempotent z, Finset.sum_smul, map_sum, map_sum]
    exact Finset.sum_congr rfl fun y _ => hs y
  intro y
  let he := isIdempotentElem_degreeIdempotent z y
  let hz := pullPoint_pieceMap z y
  rw [← pieceBack_transition A he hz]
  set w := A.transition (pieceMap R (degreeIdempotent z y)) hz x
  let G : (A.value R z →ₗ[R] P) → A.value _ (constPoint _ y) →ₗ[piece R (degreeIdempotent z y)]
      (P ⧸ Ideal.span ({1 - degreeIdempotent z y} : Set R) • (⊤ : Submodule R P)) := fun L =>
    { toFun := fun x => pieceModuleMk P (L (pieceBack A he hz x))
      map_add' := fun x x' => by rw [map_add, map_add, map_add]
      map_smul' := fun s x => by
        obtain ⟨r, rfl⟩ := pieceMap_surjective R _ s
        rw [pieceBack_smul, map_smul]
        rfl }
  have hG : G L = G L' := A.ext_transition (scalarMap _) (pullPoint_constPoint _ y) fun v =>
    congrArg (pieceModuleMk P) (h y v)
  have hfix : ∀ L : A.value R z →ₗ[R] P,
      pieceModuleMul he P (G L w) = L (pieceBack A he hz w) := fun L =>
    (pieceModuleMul_mk he P _).trans (by rw [← map_smul, smul_pieceBack])
  rw [← hfix L, ← hfix L', hG]

/-- **Semilinear maps fixed by the idempotents extend to the value.** -/
theorem exists_part_lift (φ : ∀ y, rationalValue A y →ₛₗ[algebraMap k R] P)
    (hφ : ∀ y v, degreeIdempotent z y • φ y v = φ y v) :
    ∃ L : A.value R z →ₗ[R] P, ∀ y v, L (part A z y v) = φ y v := by
  classical
  let g (y : TorusGrassmannianPoints k M) : rationalValue A y →ₛₗ[(scalarMap
      (piece R (degreeIdempotent z y))).hom.toRingHom]
      (P ⧸ Ideal.span ({1 - degreeIdempotent z y} : Set R) • (⊤ : Submodule R P)) :=
    { toFun := fun v => pieceModuleMk P (φ y v)
      map_add' := fun v v' => by rw [map_add, map_add]
      map_smul' := fun c v => by
        rw [LinearMap.map_smulₛₗ]
        rfl }
  let T (y : TorusGrassmannianPoints k M) : A.value R z →ₗ[R] P :=
    { toFun := fun x => pieceModuleMul (isIdempotentElem_degreeIdempotent z y) P
        (A.desc (scalarMap _) (pullPoint_constPoint _ y) (g y)
          (A.transition (pieceMap R (degreeIdempotent z y)) (pullPoint_pieceMap z y) x))
      map_add' := fun x x' => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by
        rw [LinearMap.map_smulₛₗ, map_smul]
        exact (congrArg _ (pieceModule_smul P r _)).trans (map_smul _ r _) }
  refine ⟨∑ y ∈ degreeValues z, T y, fun y v => ?_⟩
  rw [LinearMap.sum_apply]
  have hT : T y (part A z y v) = φ y v := by
    change pieceModuleMul (isIdempotentElem_degreeIdempotent z y) P
      (A.desc _ _ (g y) (A.transition _ _ _)) = _
    rw [transition_part, A.desc_transition]
    exact hφ y v
  by_cases hy : y ∈ degreeValues z
  · rw [Finset.sum_eq_single_of_mem y hy fun y' _ hne => ?_, hT]
    rw [← smul_part A y v, map_smul]
    change degreeIdempotent z y • pieceModuleMul (isIdempotentElem_degreeIdempotent z y') P _ = 0
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _
      (A.desc (scalarMap _) (pullPoint_constPoint _ y') (g y')
        (A.transition (pieceMap R (degreeIdempotent z y')) (pullPoint_pieceMap z y')
          (part A z y v)))
    rw [← hq]
    change degreeIdempotent z y • degreeIdempotent z y' • q = 0
    rw [← mul_smul, degreeIdempotent_mul_of_ne z (Ne.symm hne), zero_smul]
  · have h0 : degreeIdempotent z y = 0 :=
      degreeIdempotent_eq_zero z fun p hp => hy (hp ▸ degree_mem_degreeValues z p)
    rw [← hφ, h0, zero_smul, ← smul_part A y v, h0, zero_smul]
    exact Finset.sum_eq_zero fun y' _ => map_zero _

/-- Maps of crystals respect the parts. -/
theorem valueMap_part {B : Crystal (loopQuotient k (AddMonoidAlgebra k M))} (φ : A ⟶ B)
    (y : TorusGrassmannianPoints k M) (v : rationalValue A y) :
    (Crystal.valueMap φ R z).hom (part A z y v) =
      part B z y ((Crystal.valueMap φ (CommAlgCat.of k k) _).hom v) := by
  refine eq_part B ?_ ?_
  · rw [← map_smul, smul_part]
  · rw [← A.valueMap_transition, transition_part]
    exact A.valueMap_transition φ _ _ v

/-- Maps of crystals agree when they agree at the rational points. -/
theorem crystalHom_ext {B : Crystal (loopQuotient k (AddMonoidAlgebra k M))} {φ ψ : A ⟶ B}
    (h : ∀ y, Crystal.valueMap φ (CommAlgCat.of k k) (constPoint _ y) =
      Crystal.valueMap ψ (CommAlgCat.of k k) (constPoint _ y)) : φ = ψ := by
  refine ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext ?_)
  obtain ⟨⟨⟨R, z⟩⟩⟩ := X
  refine part_ext A (P := B.value R z) (L := (Crystal.valueMap φ R z).hom)
    (L' := (Crystal.valueMap ψ R z).hom) fun y v => ?_
  rw [valueMap_part, valueMap_part, h]

variable {A} {B : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
  (φ : ∀ y, rationalValue A y ⟶ rationalValue B y)

/-- The map on the values at one point of maps at the rational points. -/
theorem exists_valueMap (R : CommAlgCat.{u} k) (z : DRPoint k M R) :
    ∃ L : A.value R z →ₗ[R] B.value R z, ∀ y v, L (part A z y v) = part B z y ((φ y).hom v) :=
  exists_part_lift A (fun y => (part B z y).comp (φ y).hom) fun y _ => smul_part B y _

/-- The map of crystals of maps at the rational points. -/
def crystalMap : A ⟶ B :=
  ObjectProperty.homMk
    { app := fun X => ModuleCat.ofHom (exists_valueMap φ X.unop.unop.1 X.unop.unop.2).choose
      naturality := fun {X Y} i => by
        obtain ⟨⟨⟨R, z⟩⟩⟩ := X
        obtain ⟨⟨⟨S, w⟩⟩⟩ := Y
        let f : R ⟶ S := i.unop.unop.1
        have hf : pullPoint f z = w := i.unop.unop.2
        let L := (exists_valueMap φ R z).choose
        let L' := (exists_valueMap φ S w).choose
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        change L' (A.transition f hf x) = B.transition f hf (L x)
        let T : Type u := (B.value S w : Type u)
        let _ : Module R T := Module.compHom T f.hom.toRingHom
        let D₁ : A.value R z →ₗ[R] T :=
          { toFun := fun x => L' (A.transition f hf x)
            map_add' := fun x x' => by rw [map_add, map_add]
            map_smul' := fun r x => by
              rw [LinearMap.map_smulₛₗ, map_smul]
              rfl }
        let D₂ : A.value R z →ₗ[R] T :=
          { toFun := fun x => B.transition f hf (L x)
            map_add' := fun x x' => by rw [map_add, map_add]
            map_smul' := fun r x => by rw [map_smul, LinearMap.map_smulₛₗ]; rfl }
        have hD : D₁ = D₂ := part_ext A fun y v => by
          change L' (A.transition f hf (part A z y v)) = B.transition f hf (L (part A z y v))
          rw [transition_part_map, (exists_valueMap φ S w).choose_spec,
            (exists_valueMap φ R z).choose_spec, transition_part_map]
        exact LinearMap.congr_fun hD x }

/-- The map at a rational point of that map of crystals. -/
theorem valueMap_crystalMap (y : TorusGrassmannianPoints k M) :
    Crystal.valueMap (crystalMap φ) (CommAlgCat.of k k) (constPoint _ y) = φ y := by
  have hp : ∀ (C : Crystal (loopQuotient k (AddMonoidAlgebra k M))) (v : rationalValue C y),
      part C (constPoint (CommAlgCat.of k k) y) y v = v := fun C v => by
    rw [← part_constPoint]
    exact (C.transition_congr (CommAlgCat.hom_ext (Subsingleton.elim _ _)) _ (by simp) v).trans
      (C.transition_id (by simp) v)
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  have h := (exists_valueMap φ (CommAlgCat.of k k) (constPoint _ y)).choose_spec y v
  rw [hp, hp] at h
  exact h

end StatementNotions.SatakeTorus

end
