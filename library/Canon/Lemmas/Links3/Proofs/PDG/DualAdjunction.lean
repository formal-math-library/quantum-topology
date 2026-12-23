import Canon.Lemmas.Links3.Proofs.PDG.FrameHomotopy
import Canon.Lemmas.PDG.Morita.DualAdjunction

/-!
# Tensoring with dual p-complexes

For dual p-complexes `P` and `Q` the proofs on p-DG algebras make tensoring with `P` left adjoint to
tensoring with `Q` on the homotopy category. Tensoring with `P` is the official tensor functor of
`P` as a bimodule. Tensoring with `Q` is its official hom functor: `y ⊗ v` is the map
`x ↦ ⟨x, y⟩ v`. Under these isomorphisms the adjunction is the official tensor-hom adjunction of
`P`.

## Main definitions and results

* `Published3.Links.DualAdjunction.homotopyHomIso`
* `Published3.Links.DualAdjunction.homotopyAdjunction_eq`
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Published3.Links.DualAdjunction

open FrameHomotopy (bimodule tensorHom tensorModIso homotopyTensorIso)

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {B : _root_.PDG.Alg k p δ} (hB : Function.Bijective (algebraMap k B.carrier))
  {P Q : _root_.PDG.Mod B} (D : _root_.PDG.Mod.DualPair P Q)

/-- The map that takes `y ⊗ v` to the map `x ↦ ⟨x, y⟩ v`. -/
def pairingHom (V : _root_.PDG.Mod B) : Q.tensorMod V ⟶ (bimodule (A := B) hB P).hom V :=
  PDG.Bimodule.curry ((tensorModIso hB P (Q.tensorMod V)).inv ≫ D.counitHom hB V)

/-- The values of this map. -/
theorem pairingHom_apply (V : _root_.PDG.Mod B) (t : (Q.tensorMod V).carrier) (x : P.carrier) :
    ((pairingHom hB D V).toLinearMap t).1 x = D.counitMap V.carrier (x ⊗ₜ[k] t) := by
  refine congrArg (D.counitHom hB V).toLinearMap ?_
  exact LinearMap.congr_fun (congrArg _root_.PDG.Mod.Hom.toLinearMap
    (tensorModIso hB P (Q.tensorMod V)).hom_inv_id) (x ⊗ₜ[k] t)

omit [Fact p.Prime] [CharP k p] in
/-- For dual bases `e` of `P` and `e'` of `Q`, a linear map `f` out of `P` comes from the tensor
`∑ i, e' i ⊗ f (e i)`. -/
theorem counitMap_sum {V : Type*} [AddCommGroup V] [Module k V] (f : P.carrier →ₗ[k] V)
    (x : P.carrier) : D.counitMap V (x ⊗ₜ[k] ∑ i, D.right i ⊗ₜ[k] f (D.left i)) = f x := by
  rw [tmul_sum, map_sum]
  conv_rhs => rw [← D.sum_left x, map_sum]
  exact Finset.sum_congr rfl fun i _ => (D.counitMap_tmul _ _ _).trans (map_smul f _ _).symm

/-- Every map out of `P` comes from one element of `Q ⊗ V`. -/
theorem bijective_pairingHom (V : _root_.PDG.Mod B) :
    Function.Bijective (pairingHom hB D V).toLinearMap := by
  refine ⟨fun s t h => ?_, fun f => ⟨∑ i, D.right i ⊗ₜ[k] f.1 (D.left i), ?_⟩⟩
  · have key (r : Q.carrier ⊗[k] V.carrier) :
        r = ∑ i, D.right i ⊗ₜ[k] D.counitMap V.carrier (D.left i ⊗ₜ[k] r) := by
      conv_lhs => rw [← D.lTensor_counitMap_unitMap r, D.unitMap_apply, map_sum]
      rfl
    refine (key s).trans (Eq.trans ?_ (key t).symm)
    refine Finset.sum_congr rfl fun i _ => congrArg (D.right i ⊗ₜ[k] ·) ?_
    rw [← pairingHom_apply hB, ← pairingHom_apply hB, h]
  · exact Subtype.ext (LinearMap.ext fun x =>
      (pairingHom_apply hB D V _ x).trans (counitMap_sum D (f.1.restrictScalars k) x))

/-- The tensor product `Q ⊗ V` is the official module of the maps from `P` to `V`. -/
def homModIso (V : _root_.PDG.Mod B) : Q.tensorMod V ≅ (bimodule (A := B) hB P).hom V :=
  haveI := _root_.PDG.Mod.isIso_of_bijective (pairingHom hB D V) (bijective_pairingHom hB D V)
  asIso (pairingHom hB D V)

/-- Tensoring with `Q` is the official hom functor of `P`. -/
def homFunctorIso : Q.tensorFunctor (B := B) ≅ (bimodule (A := B) hB P).homFunctor :=
  NatIso.ofComponents (homModIso hB D) fun {V W} f => _root_.PDG.Mod.Hom.ext <|
    LinearMap.ext fun t => Subtype.ext <| LinearMap.ext fun (x : P.carrier) =>
      (pairingHom_apply hB D W _ x).trans <| Eq.trans
        (congrArg (fun φ => φ.toLinearMap (x ⊗ₜ[k] t)) ((D.adjunction hB).counit.naturality f))
        (congrArg f.toLinearMap (pairingHom_apply hB D V t x)).symm

/-- **Tensoring with `Q` on the homotopy category** is the official hom functor of `P`. -/
def homotopyHomIso : Q.homotopyTensor (B := B) ≅ (bimodule (A := B) hB P).homotopyHom :=
  NatIso.ofComponents
    (fun V => (_root_.PDG.toHomotopy B).mapIso ((homFunctorIso hB D).app V.as)) fun φ => by
      obtain ⟨f, rfl⟩ := (_root_.PDG.toHomotopy B).map_surjective φ
      exact congrArg (_root_.PDG.toHomotopy B).map ((homFunctorIso hB D).hom.naturality f)

/-- **The adjunction of dual p-complexes on the homotopy category** is the official tensor-hom
adjunction of `P` as a bimodule. -/
theorem homotopyAdjunction_eq :
    ((D.homotopyAdjunction hB).ofNatIsoLeft (homotopyTensorIso hB P)).ofNatIsoRight
      (homotopyHomIso hB D) = (bimodule hB P).homotopyAdjunction := by
  have h : ∀ V : _root_.PDG.Mod B, (D.adjunction hB).unit.app V ≫
      Q.tensorFunctor.map (tensorHom hB P V) ≫ pairingHom hB D ((bimodule hB P).tensor V) =
        (bimodule hB P).adjunction.unit.app V := fun V => by
    refine (congrArg ((D.adjunction hB).unit.app V ≫ ·)
      ((homFunctorIso hB D).hom.naturality (tensorHom hB P V))).trans ?_
    refine _root_.PDG.Mod.Hom.ext <| LinearMap.ext fun v => Subtype.ext <|
      LinearMap.ext fun (x : P.carrier) => ?_
    exact congrArg (tensorHom hB P V).toLinearMap ((pairingHom_apply hB D _ _ x).trans
      (D.counitMap_lTensor_unitMap (x ⊗ₜ[k] v)))
  refine Adjunction.ext (NatTrans.ext (funext fun V => ?_))
  exact congrArg (_root_.PDG.toHomotopy B).map (h V.as)

end Published3.Links.DualAdjunction
