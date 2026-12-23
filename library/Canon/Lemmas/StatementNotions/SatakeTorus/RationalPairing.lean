import Canon.Lemmas.StatementNotions.SatakeTorus.CrystalParts

/-!
# Bilinear maps between values are given at the rational points

Bilinear maps between the values at rational points `a`, `b` and `a + b` extend to the values of
crystals at any three de Rham points: they act on the part where the first two degrees are `a` and
`b`.  The extension is natural in the points.

## Main definitions

* `StatementNotions.SatakeTorus.pairAt`: the bilinear map at three points.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Bilinear maps between the values at the rational points of three crystals. -/
abbrev RationalBilinear (X Y Z : Crystal (loopQuotient k (AddMonoidAlgebra k M))) :=
  ∀ a b : TorusGrassmannianPoints k M,
    rationalValue X a →ₗ[k] rationalValue Y b →ₗ[k] rationalValue Z (a + b)

section Points

variable {X Y Z : Crystal (loopQuotient k (AddMonoidAlgebra k M))} {R S : CommAlgCat.{u} k}
  {z₁ z₂ z₃ : DRPoint k M R}

/-- Where two degrees are `a` and `b` their sum is `a + b`. -/
theorem degreeIdempotent_add (hz : ∀ p, degree z₃ p = degree z₁ p + degree z₂ p)
    (a b : TorusGrassmannianPoints k M) :
    degreeIdempotent z₃ (a + b) * (degreeIdempotent z₁ a * degreeIdempotent z₂ b) =
      degreeIdempotent z₁ a * degreeIdempotent z₂ b := by
  have h12 := (isIdempotentElem_degreeIdempotent z₁ a).mul (isIdempotentElem_degreeIdempotent z₂ b)
  refine idempotent_ext ((isIdempotentElem_degreeIdempotent _ _).mul h12) h12 fun p => ?_
  rw [p.2.mul_mem_iff_mem_or_mem, not_or]
  refine and_iff_right_of_imp fun hp => ?_
  rw [p.2.mul_mem_iff_mem_or_mem, not_or, degreeIdempotent_notMem_iff,
    degreeIdempotent_notMem_iff] at hp
  rw [degreeIdempotent_notMem_iff, hz, hp.1, hp.2]

/-- Bilinear maps out of values agree when they agree on the parts. -/
theorem part_ext₂ {P : Type u} [AddCommGroup P] [Module R P]
    {L L' : X.value R z₁ →ₗ[R] Y.value R z₂ →ₗ[R] P}
    (h : ∀ a v b w, L (part X z₁ a v) (part Y z₂ b w) = L' (part X z₁ a v) (part Y z₂ b w)) :
    L = L' :=
  part_ext X fun a v => part_ext Y fun b w => h a v b w

/-- The extension of bilinear maps at the rational points to three points. -/
theorem exists_pairAt (q : RationalBilinear X Y Z) (z₁ z₂ z₃ : DRPoint k M R) :
    ∃ L : X.value R z₁ →ₗ[R] Y.value R z₂ →ₗ[R] Z.value R z₃,
      ∀ a v b w, L (part X z₁ a v) (part Y z₂ b w) =
        (degreeIdempotent z₁ a * degreeIdempotent z₂ b) • part Z z₃ (a + b) (q a b v w) := by
  have hin : ∀ a (v : rationalValue X a), ∃ L : Y.value R z₂ →ₗ[R] Z.value R z₃,
      ∀ b w, L (part Y z₂ b w) =
        (degreeIdempotent z₁ a * degreeIdempotent z₂ b) • part Z z₃ (a + b) (q a b v w) :=
    fun a v => exists_part_lift Y
      (fun b => (degreeIdempotent z₁ a * degreeIdempotent z₂ b) •
        (part Z z₃ (a + b)).comp (q a b v))
      fun b w => by
        change degreeIdempotent z₂ b •
            ((degreeIdempotent z₁ a * degreeIdempotent z₂ b) • part Z z₃ (a + b) (q a b v w)) =
          (degreeIdempotent z₁ a * degreeIdempotent z₂ b) • part Z z₃ (a + b) (q a b v w)
        rw [← mul_smul, mul_left_comm, (isIdempotentElem_degreeIdempotent z₂ b).eq]
  choose L hL using hin
  let Φ (a : TorusGrassmannianPoints k M) :
      rationalValue X a →ₛₗ[algebraMap k R] Y.value R z₂ →ₗ[R] Z.value R z₃ :=
    { toFun := L a
      map_add' := fun v v' => part_ext Y fun b w => by
        rw [LinearMap.add_apply, hL, hL, hL, map_add, LinearMap.add_apply, map_add, smul_add]
      map_smul' := fun c v => part_ext Y fun b w => by
        rw [LinearMap.smul_apply, hL, hL, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
          smul_comm] }
  obtain ⟨F, hF⟩ := exists_part_lift X Φ fun a v => part_ext Y fun b w => by
    change degreeIdempotent z₁ a • L a v (part Y z₂ b w) = L a v (part Y z₂ b w)
    rw [hL, ← mul_smul, ← mul_assoc, (isIdempotentElem_degreeIdempotent z₁ a).eq]
  exact ⟨F, fun a v b w => by rw [hF]; exact hL a v b w⟩

/-- The bilinear map at three points of bilinear maps at the rational points. -/
def pairAt (q : RationalBilinear X Y Z) (z₁ z₂ z₃ : DRPoint k M R) :
    X.value R z₁ →ₗ[R] Y.value R z₂ →ₗ[R] Z.value R z₃ :=
  (exists_pairAt q z₁ z₂ z₃).choose

theorem pairAt_part (q : RationalBilinear X Y Z) (a : TorusGrassmannianPoints k M)
    (v : rationalValue X a) (b : TorusGrassmannianPoints k M) (w : rationalValue Y b) :
    pairAt q z₁ z₂ z₃ (part X z₁ a v) (part Y z₂ b w) =
      (degreeIdempotent z₁ a * degreeIdempotent z₂ b) • part Z z₃ (a + b) (q a b v w) :=
  (exists_pairAt q z₁ z₂ z₃).choose_spec a v b w

/-- The extension commutes with maps of points. -/
theorem pairAt_transition (q : RationalBilinear X Y Z) (f : R ⟶ S) {w₁ w₂ w₃ : DRPoint k M S}
    (h₁ : pullPoint f z₁ = w₁) (h₂ : pullPoint f z₂ = w₂) (h₃ : pullPoint f z₃ = w₃)
    (x : X.value R z₁) (y : Y.value R z₂) :
    pairAt q w₁ w₂ w₃ (X.transition f h₁ x) (Y.transition f h₂ y) =
      Z.transition f h₃ (pairAt q z₁ z₂ z₃ x y) := by
  let T : Type u := (Z.value S w₃ : Type u)
  let _ : Module R T := Module.compHom T f.hom.toRingHom
  let D₁ : X.value R z₁ →ₗ[R] Y.value R z₂ →ₗ[R] T :=
    LinearMap.mk₂ R (fun x y => pairAt q w₁ w₂ w₃ (X.transition f h₁ x) (Y.transition f h₂ y))
      (fun x x' y => by rw [map_add, map_add]; rfl)
      (fun r x y => by rw [LinearMap.map_smulₛₗ, map_smul]; rfl)
      (fun x y y' => by rw [map_add, map_add])
      fun r x y => by rw [LinearMap.map_smulₛₗ, map_smul]; rfl
  let D₂ : X.value R z₁ →ₗ[R] Y.value R z₂ →ₗ[R] T :=
    LinearMap.mk₂ R (fun x y => Z.transition f h₃ (pairAt q z₁ z₂ z₃ x y))
      (fun x x' y => by rw [map_add, LinearMap.add_apply, map_add])
      (fun r x y => by rw [map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ]; rfl)
      (fun x y y' => by rw [map_add, map_add])
      fun r x y => by rw [map_smul, LinearMap.map_smulₛₗ]; rfl
  have hD : D₁ = D₂ := part_ext₂ fun a v b w => by
    change pairAt q w₁ w₂ w₃ (X.transition f h₁ (part X z₁ a v))
      (Y.transition f h₂ (part Y z₂ b w)) =
        Z.transition f h₃ (pairAt q z₁ z₂ z₃ (part X z₁ a v) (part Y z₂ b w))
    rw [transition_part_map, transition_part_map, pairAt_part, pairAt_part, LinearMap.map_smulₛₗ,
      transition_part_map]
    refine congrArg (· • _) ?_
    change _ = f.hom (degreeIdempotent z₁ a * degreeIdempotent z₂ b)
    rw [map_mul, map_degreeIdempotent, map_degreeIdempotent, h₁, h₂]
  exact LinearMap.congr_fun₂ hD x y

end Points

end StatementNotions.SatakeTorus

end
