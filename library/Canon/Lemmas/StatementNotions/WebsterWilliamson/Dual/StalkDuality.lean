import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantPairing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SheafHom

/-!
# Duality of stalks

Let `W` be a Weil sheaf that is constant over a closed subset near a point, and let `D` be a sheaf
of rank one that vanishes outside this subset. Then the stalks of the sheaf of the maps from `W` to
`D` are dual to those of `W`, with coefficients in a field.

## Main results

* `WebsterWilliamson.isDualAt_localMapsSheaf`
-/

open CategoryTheory Limits Opposite MonoidalCategory TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale StatementNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O]

/-- The values of the maps from `W` to `D` at the sections of `W` are a pairing that identifies the
sheaf of these maps. -/
theorem isMapsPairing_localMapsValue (W D : Charts.WeilSheaf S F O) :
    IsMapsPairing (H := (localMapsSheaf D).obj (op W)) (localMapsValue W D) :=
  ⟨fun X ↦ localMapsEquiv W D X, fun {X Y} g s t ↦
    (restrictedApp_localMapsEquiv_map g (𝟙 Y) s t).trans
      (congrArg (fun g ↦ restrictedApp (localMapsEquiv W D X s) g t) (Category.id_comp g))⟩

/-- Adjoint maps of sheaves induce adjoint maps of the stalks. -/
theorem stalkPairing_hom {H H' W W' D : Charts.WeilSheaf S F O} {π : H.obj ⊗ W.obj ⟶ D.obj}
    {π' : H'.obj ⊗ W'.obj ⟶ D.obj} {a : H ⟶ H'} {e : W' ⟶ W}
    (h : ∀ X (s : H.obj.obj X) (t : W'.obj.obj X),
      π'.app X (a.hom.app X s ⊗ₜ[O] t) = π.app X (s ⊗ₜ[O] e.hom.app X t))
    {P : (lisseEtaleTopology S F).Point} {i : ℕᵒᵖ} (y : (levelSystem H ⋙ P.sheafFiber).obj i)
    (x : (levelSystem W' ⋙ P.sheafFiber).obj i) :
    stalkPairing π' P i ((stalkHom ((toSystem S F O).map a) P).app i y) x =
      stalkPairing π P i y ((stalkHom ((toSystem S F O).map e) P).app i x) := by
  obtain ⟨X, z, s, t, rfl, rfl⟩ := exists_toPresheafFiber_eq P (A := (levelSheaf H i.unop).obj)
    (B := (levelSheaf W' i.unop).obj) y x
  have h₁ {M N : Charts.WeilSheaf S F O} (a : M ⟶ N) (s : M.obj.obj (op (X.toChart i.unop))) :
      (stalkHom ((toSystem S F O).map a) P).app i
          (P.toPresheafFiber X z (levelSheaf M i.unop).obj s) =
        P.toPresheafFiber X z (levelSheaf N i.unop).obj (a.hom.app (op (X.toChart i.unop)) s) :=
    congr($(P.toPresheafFiber_naturality (((toSystem S F O).map a).hom.f.app i).hom X z) s)
  refine (congrArg (fun y ↦ stalkPairing π' P i y _) (h₁ a s)).trans
    ((stalkPairing_toPresheafFiber z i.unop _ t).trans (Eq.trans ?_ (congrArg
      (stalkPairing π P i _) (h₁ e t)).symm))
  exact (congrArg (P.toPresheafFiber X z (levelSheaf D i.unop).obj)
    (h (op (X.toChart i.unop)) s t)).trans (stalkPairing_toPresheafFiber z i.unop s _).symm

variable [IsNoetherianRing O] [IsDomain O] {ℓ : ℕ} [IsAdicComplete (Ideal.span {(ℓ : O)}) O]
  (hℓ : (ℓ : O) ≠ 0) {K : Type} [Field K] [Algebra O K] [FaithfulSMul O K] [Module.Flat O K]
  {u : Oˣ} {P : GeometricPoint S F} {W D : Charts.WeilSheaf S F O} {p : LisseEtale S F}
  {Z U : Set (PrimeSpectrum p.ring)} (hZ : IsClosed Z) (hU : IsOpen U)
  (hW : ∀ i, IsConstantOver (Z ∩ U) (levelSheaf W i)) (hD : VanishesOutside Z D)
  {f : P.scheme ⟶ p} (hf : IsEtale f) (hP : Weil.spectrumMap f P.prime ∈ Z ∩ U)
  {n : ℕ} {φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint}
  (ε : (systemStalk φ).obj ((toSystem S F O).obj D) ≅ ⟨adicQuotients ℓ O, (scalarAut _ u).hom⟩)
  (hW' : IsNearlyAdic (ℓ : O) (levelSystem W ⋙ P.toPoint.sheafFiber))

variable (K φ) in
/-- The stalks of the sheaves on the charts, with coefficients in a field. -/
abbrev chartStalk : Charts.WeilSheaf S F O ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ) :=
  toSystem S F O ⋙ (systemStalk φ ⋙ productRep O) ⋙ extendRep O K _

include hℓ hZ hU hW hD hf hP ε hW'

/-- Let `G` be a functor that sends `W` to the sheaf of the maps from `W` to a sheaf of rank one.
Near a point where `W` is constant over a closed subset, the stalks of this sheaf are dual to those
of `W`. -/
theorem isDualAt_of_isMapsPairing {G : (Charts.WeilSheaf S F O)ᵒᵖ ⥤ Charts.WeilSheaf S F O}
    {π : (G.obj (op W)).obj ⊗ W.obj ⟶ D.obj} (hπ : IsMapsPairing π)
    (h : ∀ (e : W ⟶ W) X (s : (G.obj (op W)).obj.obj X) (t : W.obj.obj X),
      π.app X ((G.map e.op).hom.app X s ⊗ₜ[O] t) = π.app X (s ⊗ₜ[O] e.hom.app X t)) :
    IsDualAt (algebraMap O K u) (G ⋙ chartStalk K φ).rightOp (chartStalk K φ) W := by
  obtain ⟨v, hv⟩ := exists_productValue (O := O) (ℓ := ℓ) (K := K)
  refine ⟨_, (hπ.isSystemPairing hZ hU hW hD hf hP ε).isDualPairing hℓ hW' hv, fun e y x ↦ ?_⟩
  let B := (systemStalk φ).obj ((toSystem S F O).obj (G.obj (op W)))
  let A := (systemStalk φ).obj ((toSystem S F O).obj W)
  let f₁ : Module.End O (∀ m : ULift.{1} ℕ, B.a.obj (op m.down)) :=
    productMap ((systemStalk φ).map ((toSystem S F O).map (G.map e.op))).f
  let f₂ : Module.End O (∀ m : ULift.{1} ℕ, A.a.obj (op m.down)) :=
    productMap ((systemStalk φ).map ((toSystem S F O).map e)).f
  have h₁ (y x) (m : ULift.{1} ℕ) : valuePairing π ε.hom.f (op m.down) (f₁ y m) (x m) =
      (1 : O) • valuePairing π ε.hom.f (op m.down) (y m) (f₂ x m) := by
    rw [one_smul]
    exact congrArg (ε.hom.f.app (op m.down)) (stalkPairing_hom (h e) (y m) (x m))
  have h₂ := systemPairing_baseChange (v := v) (g := 1) h₁ y x
  rw [map_one, one_mul] at h₂
  exact (congrArg (systemPairing v _ (f₁.baseChange K y))
    congr($(LinearMap.baseChange_id (R := O) (A := K)) x).symm).trans h₂

/-- **Duality of stalks.** Near a point where the sheaf `W` is constant over a closed subset, the
stalks of the sheaf of the maps from `W` to a sheaf of rank one are dual to those of `W`. -/
theorem isDualAt_localMapsSheaf : IsDualAt (algebraMap O K u)
    (localMapsSheaf D ⋙ chartStalk K φ).rightOp (chartStalk K φ) W :=
  isDualAt_of_isMapsPairing hℓ hZ hU hW hD hf hP ε hW' (G := localMapsSheaf D)
    (isMapsPairing_localMapsValue W D) fun e X s t ↦ localMapsValue_map (X := X.unop) e s t

end WebsterWilliamson
