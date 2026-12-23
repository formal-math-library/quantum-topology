import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.AdicPairings
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.MapsPairing

/-!
# The stalks of a sheaf of maps to a sheaf of rank one

Let `O` be a ring, and let the stalks of a Weil sheaf `D` at a point be the modules `O / ℓ ^ n`. The
stalks of a sheaf of maps from a Weil sheaf `W` to `D` are paired with those of `W`. The values of
the pairings are in `O / ℓ ^ n`.

## Main definitions and results

* `WebsterWilliamson.valuePairing π ε`: the pairings.
* `WebsterWilliamson.IsMapsPairing.isSystemPairing`: their properties.
-/

open CategoryTheory Limits Opposite MonoidalCategory TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale StatementNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] {ℓ : ℕ} {u : Oˣ} {P : GeometricPoint S F}
  {H W D : Charts.WeilSheaf S F O} (π : H.obj ⊗ W.obj ⟶ D.obj)

/-- The pairing of the stalks of two sheaves with values in a sheaf that has the stalks `M`. -/
def valuePairing {M : ℕᵒᵖ ⥤ ModuleCat.{0} O} (ε : levelSystem D ⋙ P.toPoint.sheafFiber ⟶ M)
    (i : ℕᵒᵖ) : (levelSystem H ⋙ P.toPoint.sheafFiber).obj i →ₗ[O]
      (levelSystem W ⋙ P.toPoint.sheafFiber).obj i →ₗ[O] M.obj i :=
  (stalkPairing π P.toPoint i).compr₂ (ε.app i).hom

variable {π} [IsNoetherianRing O] (hπ : IsMapsPairing π) {p : LisseEtale S F}
  {Z U : Set (PrimeSpectrum p.ring)} (hZ : IsClosed Z) (hU : IsOpen U)
  (hW : ∀ i, IsConstantOver (Z ∩ U) (levelSheaf W i)) (hD : VanishesOutside Z D)
  {f : P.scheme ⟶ p} (hf : IsEtale f) (hP : Weil.spectrumMap f P.prime ∈ Z ∩ U)
  {n : ℕ} {φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint}
  (ε : (systemStalk φ).obj ((toSystem S F O).obj D) ≅ ⟨adicQuotients ℓ O, (scalarAut _ u).hom⟩)

include hπ hZ hU hW hD hf hP

/-- Let `H` be the sheaf of the maps from `W` to a sheaf of rank one. Near a point where `W` is
constant over a closed subset, the pairings of the stalks identify the limit of those of `H` with
the maps from the stalks of `W`. The Frobenius operators multiply them by the scalar `u` that gives
the operator on the sheaf of rank one. -/
theorem IsMapsPairing.isSystemPairing : IsSystemPairing
    (B := (systemStalk φ).obj ((toSystem S F O).obj H))
    (A := (systemStalk φ).obj ((toSystem S F O).obj W)) u (valuePairing π ε.hom.f) := by
  let T := levelSystem D ⋙ P.toPoint.sheafFiber
  let e : T ≅ adicQuotients ℓ O := (Endofunctor.Algebra.forget _).mapIso ε
  have he (i : ℕᵒᵖ) (z : T.obj i) (hz : e.hom.app i z = 0) : z = 0 :=
    (congr(($(e.hom_inv_id)).app i z)).symm.trans ((congrArg (e.inv.app i) hz).trans (map_zero _))
  refine ⟨fun {i j} g y x ↦ ?_, fun i y x ↦ ?_, fun y hy ↦ ?_, fun g ↦ ?_⟩
  · exact (congrArg (e.hom.app j) (stalkPairing_map g y x)).trans
      congr($(e.hom.naturality g) (stalkPairing π P.toPoint i y x))
  · exact (congrArg (e.hom.app i) (stalkPairing_str φ i y x)).trans
      congr(($(ε.hom.h)).app i (stalkPairing π P.toPoint i y x)).symm
  · refine Concrete.limit_ext _ _ _ fun n ↦ ?_
    refine (hπ.eq_zero hZ hU hW hD hf hP _ fun i h x ↦ ?_).trans (map_zero _).symm
    refine (congrArg (fun y ↦ stalkPairing π P.toPoint (op i) y x)
      congr($(limit.w (levelSystem H ⋙ P.toPoint.sheafFiber) (homOfLE h).op) y)).trans ?_
    exact he _ _ (hy (op i) x)
  · have (i : ℕ) :
        Module.FinitePresentation O (P.toPoint.sheafFiber.obj (levelSheaf D i) : ModuleCat.{0} O) :=
      have : Module.Finite O ((adicQuotients ℓ O).obj (op i)) :=
        .of_surjective (adicMk ℓ (op i)) (Submodule.mkQ_surjective _)
      have : Module.Finite O (T.obj (op i)) := .equiv (e.app (op i)).toLinearEquiv.symm
      Module.finitePresentation_of_finite O (T.obj (op i))
    let B := (systemStalk φ).obj ((toSystem S F O).obj H)
    choose y hy using hπ.exists_eq hZ hU hW hD hf hP (g ≫ e.inv)
    have h (n : ℕ) : B.a.map (homOfLE n.le_succ).op (y (n + 1)) = y n := by
      refine sub_eq_zero.1 (hπ.eq_zero hZ hU hW hD hf hP _ fun i h x ↦ ?_)
      let p := (stalkPairing π P.toPoint (op i)).flip x
      have h₁ := (hy (n + 1) i (h.trans n.le_succ) x).trans (hy n i h x).symm
      have h₂ : B.a.map (homOfLE (h.trans n.le_succ)).op (y (n + 1)) =
        B.a.map (homOfLE h).op (B.a.map (homOfLE n.le_succ).op (y (n + 1))) :=
          congr($(B.a.map_comp (homOfLE n.le_succ).op (homOfLE h).op) (y (n + 1)))
      refine (congrArg p (map_sub (B.a.map (homOfLE h).op).hom _ _)).trans ((map_sub p _ _).trans
        (sub_eq_zero.2 (Eq.trans (congrArg p h₂.symm) h₁)))
    obtain ⟨w, hw⟩ := (exact_limitProduct (A := B) fun m ↦ y m.down).1
      (sub_eq_zero.2 (funext fun m ↦ h m.down))
    refine ⟨w, fun n x ↦ ?_⟩
    have h₁ : limit.π B.a n w = B.a.map (homOfLE (le_refl n.unop)).op (y n.unop) :=
      (congrFun hw ⟨n.unop⟩).trans congr($(B.a.map_id n) (y n.unop)).symm
    exact (congrArg (fun y ↦ e.hom.app n (stalkPairing π P.toPoint n y x)) h₁).trans
      ((congrArg (e.hom.app n) (hy n.unop n.unop le_rfl x)).trans
        congr(($(e.inv_hom_id)).app n (g.app n x)))

end WebsterWilliamson
