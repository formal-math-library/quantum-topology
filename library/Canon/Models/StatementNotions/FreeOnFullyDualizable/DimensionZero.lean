/-
The free symmetric monoidal ∞-groupoid on an invertible object.
-/
import Canon.HigherCat.DualizableCore.Sanity
import Canon.Lemmas.HigherCat.CoherentComponentInclusion
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal
import Canon.Models.StatementNotions.FreeOnFullyDualizable.InvertiblePart
import Canon.Models.StatementNotions.FreeOnFullyDualizable.Pairs
import Canon.StatementNotions.FreeOnFullyDualizable

/-!
# The free symmetric monoidal `∞`-groupoid on an invertible object

In dimension zero an object is fully dualizable exactly when it is invertible.  The free symmetric
monoidal `∞`-groupoid on two objects with trivial product is free on the first of them.

## Main results

* `StatementNotions.IsFreeOnFullyDualizable.of_isPushout`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Limits

namespace StatementNotions.IsFreeOnFullyDualizable

open HigherCat SegalGamma TensorCat CobordismLow.DualLink NUpleSimplicialSpace

section

universe u

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The path components of the fully dualizable objects are the `∞`-groupoid of these objects. -/
theorem exists_isIso_comp_ι (hC : IsSymmetricMonoidalComplete C) {K : SSet.{u}}
    {j : K ⟶ (C.obj (1 : ℕ)).core} (hj : IsComponentInclusion j)
    (h : ∀ x, x ∈ Set.range (j.app (op ⦋0⦌)) ↔ IsFullyDualizable C x) :
    ∃ ψ : K ⟶ (fullyDualizableCore C hC : SSet.{u}),
      ψ ≫ (fullyDualizableCore C hC).ι = j ∧ IsIso ψ := by
  obtain ⟨ψ, eψ, -⟩ := (existsUnique_comp_ι_eq_iff C hC j).2 fun x => (h _).1 ⟨x, rfl⟩
  obtain ⟨κ, eκ⟩ := hj.exists_lift (fullyDualizableCore C hC).ι fun x =>
    (h _).2 ((mem_fullyDualizableCore_vertex_iff C hC _).1 x.2)
  have := hj.mono
  exact ⟨ψ, eψ, κ, (cancel_mono j).1 (by rw [Category.assoc, eκ, eψ, Category.id_comp]),
    (cancel_mono (fullyDualizableCore C hC).ι).1
      (by rw [Category.assoc, eψ, eκ, Category.id_comp])⟩

end

variable {P : SegalGamma ⥤ Type} {β : (coyoneda (C := SegalGamma)).obj (op (2 : ℕ)) ⟶ P}
  {γ : (coyoneda (C := SegalGamma)).obj (op (0 : ℕ)) ⟶ P}
  (h : IsPushout (coyoneda.map foldMorphism.op) (coyoneda.map unitMorphism.op) β γ)
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}

include h

/-- Up to paths, the values of a functor out of the pairs with trivial product come from a pair of
invertible objects. -/
theorem exists_isInvertibleObj_evalAt
    (φ : coherentNat (gammaSetSource 0 P) (Functor.uncurry.obj C) _⦋0⦌) (m : SegalGamma)
    (x : P.obj m) :
    ∃ (f : @Quiver.Hom SegalGamma _ (2 : ℕ) m) (t : (C.obj (2 : ℕ)).Obj),
      (∀ β, IsInvertibleObj C (objMap (C.map (segalMorphism 2 β)) t)) ∧
        SSet.π₀.mk (objMap (C.map f) t) = SSet.π₀.mk
          ((coherentNat.evalAt (F := gammaSetSource 0 P) (G := Functor.uncurry.obj C)
            (m, op (zeroIndex 0)) x).app (op ⦋0⦌) φ) := by
  let ev (m : SegalGamma) (y : P.obj m) : (C.obj m).Obj :=
    (coherentNat.evalAt (F := gammaSetSource 0 P) (G := Functor.uncurry.obj C)
      (m, op (zeroIndex 0)) y).app (op ⦋0⦌) φ
  have key {m m' : SegalGamma} (f : m ⟶ m') (y : P.obj m) :
      SSet.π₀.mk (ev m' (P.map f y)) = SSet.π₀.mk (objMap (C.map f) (ev m y)) := by
    have e := coherentNat.π₀_mk_evalAt_map φ (d := (m, op (zeroIndex 0)))
      (d' := (m', op (zeroIndex 0))) (f, 𝟙 _) y
    rwa [uncurry_map_of_zeroIndex] at e
  have nat {k : SegalGamma} (α : (coyoneda (C := SegalGamma)).obj (op k) ⟶ P) {m' : SegalGamma}
      (g : k ⟶ m') : α.app m' g = P.map g (α.app k (𝟙 k : k ⟶ k)) := by
    rw [← NatTrans.naturality_apply]
    exact congrArg (α.app m') (Category.id_comp g).symm
  let b : P.obj (2 : ℕ) := β.app (2 : ℕ) (𝟙 _ : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ))
  let c : P.obj (0 : ℕ) := γ.app (0 : ℕ) (𝟙 _ : @Quiver.Hom SegalGamma _ (0 : ℕ) (0 : ℕ))
  have hbc : SSet.π₀.mk (objMap (C.map foldMorphism) (ev (2 : ℕ) b)) =
      SSet.π₀.mk (objMap (C.map unitMorphism) (ev (0 : ℕ) c)) := by
    rw [← key, ← key]
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h.w (1 : ℕ))
      (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))
    exact congrArg (fun z => SSet.π₀.mk (ev _ z)) ((nat β _).symm.trans (e.trans (nat γ _)))
  obtain ⟨f, rfl⟩ := surjective_of_isPushout (h.map ((evaluation _ _).obj m))
    (fun f => ⟨ofFun (m := 1) (m' := m) fun _ => 0, SegalGamma.hom_zero_ext _ _⟩) x
  refine ⟨f, ev (2 : ℕ) b, fun i => ?_, ((key f b).symm.trans
    (congrArg (fun z => SSet.π₀.mk (ev m z)) (nat β f).symm))⟩
  let s : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) := ofFun ![2, 1]
  have hs (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
      objMap (C.map g) (objMap (C.map s) (ev (2 : ℕ) b)) =
        objMap (C.map (s ≫ g)) (ev (2 : ℕ) b) := by
    rw [C.map_comp]
    rfl
  fin_cases i
  · exact ⟨_, _, _, rfl, rfl, hbc⟩
  · refine ⟨_, objMap (C.map s) (ev (2 : ℕ) b), ev (0 : ℕ) c, ?_, rfl, ?_⟩
    · rw [hs, show s ≫ segalMorphism 2 0 = segalMorphism 2 1 from SegalGamma.hom_ext (by decide)]
      rfl
    · rw [hs, show s ≫ foldMorphism = foldMorphism from SegalGamma.hom_ext (by decide)]
      exact hbc

/-- In dimension zero the free category on two objects with trivial product is free on the first of
them. -/
theorem of_isPushout : IsFreeOnFullyDualizable (n := 0) (P ⋙ discrete ⋙ Functor.const _)
    (β.app (1 : ℕ) (segalMorphism 2 0)) := by
  intro C hC
  refine ⟨isEssentiallyConstant_zero _, ?_⟩
  have kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K) := fun m K => (hC.2 m).2.1 K.unop
  obtain ⟨D, ι, hD, dD, hι, hr⟩ := exists_invertiblePart hC.1 kC
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K =>
    have := kC m K
    (hι m K).kanComplex
  have w := isWeakEquivalence_evalAt_of_isPushout h hD kD
    (isWeakEquivalence_shear (fun m => kD m _) (fun m => hD.2 m _) fun x => by
      obtain ⟨_, p, e, h₁, -, h₂⟩ := isInvertibleObj_of_hasDuals D dD x
      exact ⟨p, e, h₁, h₂⟩)
  obtain ⟨ψ, eψ, _⟩ := exists_isIso_comp_ι hC (hι (1 : ℕ) (op (zeroIndex 0))) fun x => by
    refine ⟨?_, fun hx => hr 1 x fun i => ?_⟩
    · rintro ⟨d, rfl⟩
      exact ⟨D, ι, d, hD, dD, rfl⟩
    rw [show segalMorphism 1 i = 𝟙 _ from SegalGamma.hom_ext (by decide +revert), C.map_id]
    exact isInvertibleObj_of_mem_fullyDualizableCore
      ((mem_fullyDualizableCore_vertex_iff C hC x).2 hx)
  let G := Functor.uncurry.obj C
  let b : P.obj (1 : ℕ) := β.app (1 : ℕ) (segalMorphism 2 0)
  let s := coherentNat.postcomp (gammaSetSource 0 P) (Functor.uncurry.map ι)
  have : IsIso s := coherentNat.isIso_postcomp_of_isComponentInclusion (fun d => hι d.1 d.2) <| by
    rintro φ ⟨m, K⟩ x
    obtain rfl : K = op (zeroIndex 0) := congrArg op (Subsingleton.elim K.unop (zeroIndex 0))
    obtain ⟨f, t, ht, e⟩ := exists_isInvertibleObj_evalAt h φ m x
    obtain ⟨t, rfl⟩ := hr 2 t ht
    exact ((hι m _).mem_range_of_π₀_eq e).1 ⟨objMap (D.map f) t, ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (ι.naturality f) (op (zeroIndex 0))) (op ⦋0⦌)) t⟩
  let e := coherentNat.evalAt (F := gammaSetSource 0 P) (G := Functor.uncurry.obj D)
    ((1 : ℕ), op (zeroIndex 0)) b
  have he : s ≫ coherentNat.evalAt (G := G) ((1 : ℕ), op (zeroIndex 0)) b =
      (e ≫ ψ) ≫ (fullyDualizableCore C hC).ι :=
    (coherentNat.postcomp_evalAt _ _ _).trans
      ((congrArg (e ≫ ·) eψ.symm).trans (Category.assoc _ _ _).symm)
  let r := coherentNat.precomp (gammaSetIso P).inv G
  refine ⟨r ≫ inv s ≫ e ≫ ψ, ?_, (isWeakEquivalence_precomp_gammaSetIso_inv P C).comp
    ((isWeakEquivalence_of_isIso (inv s)).comp (w.comp (isWeakEquivalence_of_isIso ψ)))⟩
  exact ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) ((Category.assoc _ _ _).trans
    ((IsIso.inv_comp_eq s).2 he.symm)))).trans (precomp_gammaSetIso_inv_evalAt C b)

end StatementNotions.IsFreeOnFullyDualizable
