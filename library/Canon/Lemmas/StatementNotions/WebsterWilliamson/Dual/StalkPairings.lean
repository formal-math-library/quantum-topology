import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StalkPairing

/-!
# Pairings of the stalks of Weil sheaves

A pairing of two Weil sheaves induces pairings of the stalks of all levels. They are compatible with
the transition maps and the Frobenius operators.

## Main definitions and results

* `WebsterWilliamson.stalkPairing π P i`: the pairing of the stalks of level `i`.
* `WebsterWilliamson.stalkPairing_str`: the Frobenius operators.
* `WebsterWilliamson.str_constantGerms`: the Frobenius operators on a constant sheaf.
-/

open CategoryTheory Limits Opposite MonoidalCategory TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale StatementNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {H W D : Charts.WeilSheaf S F R}
  (π : H.obj ⊗ W.obj ⟶ D.obj) (P : (lisseEtaleTopology S F).Point)

/-- The pairing of the sheaves of level `i`. -/
def levelPairing (i : ℕ) : (levelSheaf H i).obj ⊗ (levelSheaf W i).obj ⟶ (levelSheaf D i).obj :=
  Functor.whiskerLeft (charts S F i).op π

/-- The pairing of the stalks. -/
def stalkPairing (i : ℕᵒᵖ) : (levelSystem H ⋙ P.sheafFiber).obj i →ₗ[R]
    (levelSystem W ⋙ P.sheafFiber).obj i →ₗ[R] (levelSystem D ⋙ P.sheafFiber).obj i :=
  fiberPairing P (levelPairing π i.unop)

variable {π P}

/-- The pairing of two germs. -/
theorem stalkPairing_toPresheafFiber {X : LisseEtale S F} (x : P.fiber.obj X) (i : ℕ)
    (s : H.obj.obj (op (X.toChart i))) (t : W.obj.obj (op (X.toChart i))) :
    stalkPairing π P (op i) (P.toPresheafFiber X x (levelSheaf H i).obj s)
      (P.toPresheafFiber X x (levelSheaf W i).obj t) =
        P.toPresheafFiber X x (levelSheaf D i).obj (π.app (op (X.toChart i)) (s ⊗ₜ[R] t)) :=
  fiberPairing_toPresheafFiber P (levelPairing π i) x s t

/-- The pairing of the stalks is compatible with the maps of the projective systems. -/
theorem stalkPairing_map {i j : ℕᵒᵖ} (f : i ⟶ j) (y : (levelSystem H ⋙ P.sheafFiber).obj i)
    (x : (levelSystem W ⋙ P.sheafFiber).obj i) :
    stalkPairing π P j ((levelSystem H ⋙ P.sheafFiber).map f y)
      ((levelSystem W ⋙ P.sheafFiber).map f x) =
        (levelSystem D ⋙ P.sheafFiber).map f (stalkPairing π P i y x) := by
  obtain ⟨X, z, s, t, rfl, rfl⟩ := exists_toPresheafFiber_eq P (A := (levelSheaf H i.unop).obj)
    (B := (levelSheaf W i.unop).obj) y x
  have h (M : Charts.WeilSheaf S F R) (s : M.obj.obj (op (X.toChart i.unop))) :
      (levelSystem M ⋙ P.sheafFiber).map f (P.toPresheafFiber X z (levelSheaf M i.unop).obj s) =
        P.toPresheafFiber X z (levelSheaf M j.unop).obj
          (M.obj.map (chartMap (𝟙 X) f.unop.le).op s) :=
    congr($(P.toPresheafFiber_naturality ((levelSystem M).map f).hom X z) s)
  refine (congrArg₂ (fun y x ↦ stalkPairing π P j y x) (h H s) (h W t)).trans ?_
  refine (stalkPairing_toPresheafFiber z j.unop _ _).trans ?_
  refine Eq.trans ?_ (congrArg ((levelSystem D ⋙ P.sheafFiber).map f)
    (stalkPairing_toPresheafFiber z i.unop s t)).symm
  refine Eq.trans ?_ (h D _).symm
  exact congrArg (P.toPresheafFiber X z (levelSheaf D j.unop).obj)
    congr($(π.naturality (chartMap (𝟙 X) f.unop.le).op) (s ⊗ₜ[R] t))

/-- The pairing of the stalks is compatible with the Frobenius maps. -/
theorem stalkPairing_str {n : ℕ} (f : frobeniusPoint^[n] P ≅ P) (i : ℕᵒᵖ)
    (y : (levelSystem H ⋙ P.sheafFiber).obj i) (x : (levelSystem W ⋙ P.sheafFiber).obj i) :
    stalkPairing π P i (((systemStalk f).obj ((toSystem S F R).obj H)).str.app i y)
      (((systemStalk f).obj ((toSystem S F R).obj W)).str.app i x) =
        ((systemStalk f).obj ((toSystem S F R).obj D)).str.app i (stalkPairing π P i y x) := by
  obtain ⟨Y, z, s, t, rfl, rfl⟩ := exists_toPresheafFiber_eq P (A := (levelSheaf H i.unop).obj)
    (B := (levelSheaf W i.unop).obj) y x
  obtain ⟨X, z', g, -, h⟩ := exists_systemStalk_str_eq (R := R) f z
  refine (congrArg₂ (fun y x ↦ stalkPairing π P i y x) (h H i.unop s) (h W i.unop t)).trans ?_
  refine (stalkPairing_toPresheafFiber z' i.unop _ _).trans ?_
  refine Eq.trans ?_ (congrArg (((systemStalk f).obj ((toSystem S F R).obj D)).str.app i)
    (stalkPairing_toPresheafFiber z i.unop s t)).symm
  refine Eq.trans ?_ (h D i.unop _).symm
  exact congrArg (P.toPresheafFiber X z' (levelSheaf D i.unop).obj)
    congr($(π.naturality (g i.unop).op) (s ⊗ₜ[R] t))

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
  (θ : Aut M) (Z : Set (SemiInvariant S))

/-- The constant function with the value `v` on the zeros of `Z` in a chart of level `i`. -/
abbrev constantSection (X : LisseEtale S F) (i : ℕ) (v : M.obj (op i)) :
    (locallyConstantSheaf F M θ Z).obj.obj (op (X.toChart i)) :=
  (.const _ v : LocallyConstant ((X.toChart i).locus Z) (M.obj (op i)))

/-- The inverse image of a constant function. -/
theorem map_constantSection {X Y : LisseEtale S F} {i : ℕ} (g : X.toChart i ⟶ Y.toChart i)
    (v : M.obj (op i)) :
    (locallyConstantSheaf F M θ Z).obj.map g.op (constantSection θ Z Y i v) =
      constantSection θ Z X i ((θ ^ g.power).hom.app (op i) v) :=
  LocallyConstant.ext fun _ ↦ congrArg ((θ ^ g.power).hom.app (op i)) congr($(M.map_id _) v)

variable (P : (lisseEtaleTopology S F).Point)

/-- The germ of a constant function does not depend on the chart. -/
theorem toPresheafFiber_constantSection {X Y : LisseEtale S F} (x : P.fiber.obj X)
    (y : P.fiber.obj Y) {i : ℕ} (v : M.obj (op i)) :
    P.toPresheafFiber X x (levelSheaf (locallyConstantSheaf F M θ Z) i).obj
        (constantSection θ Z X i v) =
      P.toPresheafFiber Y y (levelSheaf (locallyConstantSheaf F M θ Z) i).obj
        (constantSection θ Z Y i v) := by
  let V := (levelSheaf (locallyConstantSheaf F M θ Z) i).obj
  obtain ⟨z, f, g, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (P.fiber.elementsMk X x) (P.fiber.elementsMk Y y)
  have h {X : LisseEtale S F} (f : z.1 ⟶ X) : P.toPresheafFiber X (P.fiber.map f z.2) V
      (constantSection θ Z X i v) = P.toPresheafFiber z.1 z.2 V (constantSection θ Z z.1 i v) := by
    refine congr($(P.toPresheafFiber_w f z.2 V) _).symm.trans ?_
    refine congrArg (P.toPresheafFiber z.1 z.2 V)
      ((map_constantSection θ Z (chartMap f le_rfl) v).trans ?_)
    exact congrArg (fun θ : Aut M ↦ constantSection θ Z z.1 i (θ.hom.app (op i) v)) (zpow_zero θ)
  exact (congrArg (fun x ↦ P.toPresheafFiber X x V _) f.2.symm).trans ((h f.1).trans
    ((h g.1).symm.trans (congrArg (fun y ↦ P.toPresheafFiber Y y V _) g.2)))

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
  (θ : Aut M) {Z : Set (SemiInvariant S)} {P : GeometricPoint S F}

/-- The Frobenius map on the stalks of the locally constant functions. -/
theorem str_constantGerms {n : ℕ} (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) (i : ℕᵒᵖ)
    (v : M.obj i) : ((systemStalk f).obj ((toSystem S F R).obj
      (locallyConstantSheaf F M θ Z))).str.app i ((constantGerms θ Z P).app i v) =
        (constantGerms θ Z P).app i ((θ ^ n).hom.app i v) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨X, x, g, hg, h⟩ := exists_systemStalk_str_eq (R := R) f
    (GrothendieckTopology.Point.ofIsCofiltered.fiberMk (U := Over.mk (𝟙 P)) (𝟙 P.scheme) :
      P.toPoint.fiber.obj P.scheme)
  refine (h (locallyConstantSheaf F M θ Z) i.unop (constantSection θ Z P.scheme i.unop v)).trans ?_
  refine (congrArg (P.toPoint.toPresheafFiber X x (levelSheaf (locallyConstantSheaf F M θ Z)
    i.unop).obj) (map_constantSection θ Z (g i.unop) v)).trans ?_
  rw [hg, zpow_natCast]
  exact toPresheafFiber_constantSection θ Z P.toPoint _ _ _

/-- At the zeros of `Z`, the stalks of the sheaf of the locally constant functions with the
Frobenius map. -/
theorem nonempty_systemStalk_locallyConstantSheaf_iso (hP : P.prime ∈ (P.scheme.toChart 0).locus Z)
    {n : ℕ} (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) :
    Nonempty ((systemStalk f).obj ((toSystem S F R).obj (locallyConstantSheaf F M θ Z)) ≅
      ⟨M, (θ ^ n).hom⟩) :=
  have := isIso_constantGerms θ hP
  let e : M ≅ levelSystem (locallyConstantSheaf F M θ Z) ⋙ P.toPoint.sheafFiber :=
    asIso (constantGerms θ Z P)
  let A : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} R)) := ⟨M, (θ ^ n).hom⟩
  let B := (systemStalk f).obj ((toSystem S F R).obj (locallyConstantSheaf F M θ Z))
  ⟨(Endofunctor.Algebra.isoMk (A₀ := A) (A₁ := B) e (NatTrans.ext (funext fun i ↦
    ModuleCat.hom_ext (LinearMap.ext fun v ↦ str_constantGerms θ f i v)))).symm⟩

end

end WebsterWilliamson
