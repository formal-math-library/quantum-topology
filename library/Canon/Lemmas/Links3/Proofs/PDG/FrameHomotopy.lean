import Canon.Lemmas.Links3.Proofs.PDG.FrameHom
import Canon.Lemmas.PDG.InductionAdjunction
import Canon.Published3.PDG.HomotopyAdjunction

/-!
# The functor of equivariant maps on homotopy categories

A matrix frame in a p-DG algebra `A` has a functor of equivariant maps from p-DG modules over `A` to
those over an algebra that is equal to the ground field. On homotopy categories it is the official
hom functor of the bimodule of the frame. If the frame has a generator `P`, the functor is right
adjoint to the tensor product with `P`, and this adjunction is the official one of `P` as a
bimodule.

## Main definitions and results

* `Published3.Links.FrameHomotopy.homotopyMapsIso`
* `Published3.Links.FrameHomotopy.homotopyAdjunction_eq`
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct
open _root_.PDG.Ground (inverse inverse_algebraMap eq_zero_of_mem d_eq_zero)
open Published3.Links.MatrixFrame (frameHom frameBimodule mapsModIso)

namespace Published3.Links.FrameHomotopy

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A B : _root_.PDG.Alg k p δ} (D : _root_.PDG.MatrixFrame A)
  (hB : Function.Bijective (algebraMap k B.carrier))

/-- **The functor of equivariant maps on homotopy categories** is the restriction to the
endomorphisms of the frame, followed by the official hom functor of its bimodule. -/
def homotopyMapsIso : D.homotopyMaps hB ≅
    _root_.PDG.restrictHomotopy (frameHom D) ⋙ (frameBimodule D hB).homotopyHom :=
  NatIso.ofComponents (fun M => (_root_.PDG.toHomotopy B).mapIso (mapsModIso D hB M.as))
    fun φ => by
      obtain ⟨f, rfl⟩ := (_root_.PDG.toHomotopy A).map_surjective φ
      rfl

/-! ### Modules as bimodules -/

/-- A p-DG module as a bimodule with an algebra that is equal to the ground field on the right. -/
def bimodule (P : _root_.PDG.Mod A) : PDG.Bimodule A B :=
  letI : Module B.carrierᵐᵒᵖ P.carrier := Module.compHom P.carrier
    ((inverse hB).toRingHom.fromOpposite fun _ _ => Commute.all _ _)
  haveI : IsScalarTower k B.carrierᵐᵒᵖ P.carrier := ⟨fun c b u => by
    change inverse hB (c • b.unop) • u = c • inverse hB b.unop • u
    rw [Algebra.smul_def, map_mul, inverse_algebraMap, mul_smul]⟩
  haveI : SMulCommClass A.carrier B.carrierᵐᵒᵖ P.carrier :=
    ⟨fun a b u => smul_comm a (inverse hB b.unop) u⟩
  { toMod := P
    op_smul_mem := fun i j u b hu hb => by
      change inverse hB b • u ∈ P.grading (i + j)
      rcases eq_or_ne j 0 with rfl | hj
      · rw [add_zero]
        exact Submodule.smul_mem _ _ hu
      · rw [eq_zero_of_mem hB hj hb, map_zero, zero_smul]
        exact zero_mem _
    leibniz_op := fun u b => by
      change P.d (inverse hB b • u) = inverse hB b • P.d u + inverse hB (B.d b) • u
      rw [map_smul, d_eq_zero hB, map_zero, zero_smul, add_zero] }

/-- The bimodule of a frame is its p-complex as a bimodule. -/
theorem frameBimodule_eq : frameBimodule D hB = bimodule hB (MatrixFrame.frameMod D) :=
  rfl

variable (P : _root_.PDG.Mod A)

omit [Fact p.Prime] [CharP k p] in
/-- The tensor product over the ground field has no relations. -/
theorem relations_eq_bot (V : _root_.PDG.Mod B) : (bimodule hB P).relations V = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨x, b, v, rfl⟩
  obtain ⟨c, rfl⟩ := hB.2 b
  change (inverse hB (algebraMap k B.carrier c) • x) ⊗ₜ[k] v -
    x ⊗ₜ[k] (algebraMap k B.carrier c • v) = 0
  rw [inverse_algebraMap, algebraMap_smul, TensorProduct.smul_tmul, sub_self]

/-- The tensor product over the ground field maps to the tensor product with the bimodule. -/
def tensorHom (V : _root_.PDG.Mod B) : P.tensorMod V ⟶ (bimodule hB P).tensor V where
  toLinearMap := ((bimodule hB P).relations V).mkQ
  map_mem _ t ht := ⟨t, ht, rfl⟩
  map_d _ := rfl

/-- Both are the same. -/
theorem bijective_tensorHom (V : _root_.PDG.Mod B) :
    Function.Bijective (tensorHom hB P V).toLinearMap := by
  refine ⟨LinearMap.ker_eq_bot.1 ?_, ((bimodule hB P).relations V).mkQ_surjective⟩
  exact (Submodule.ker_mkQ _).trans (relations_eq_bot hB P V)

/-- The tensor product with a module is the official one with the bimodule. -/
def tensorModIso (V : _root_.PDG.Mod B) : P.tensorMod V ≅ (bimodule hB P).tensor V :=
  haveI := _root_.PDG.Mod.isIso_of_bijective (tensorHom hB P V) (bijective_tensorHom hB P V)
  asIso (tensorHom hB P V)

/-- The tensor functor of a module is the official one of the bimodule. -/
def tensorFunctorIso : P.tensorFunctor (B := B) ≅ (bimodule hB P).tensorFunctor :=
  NatIso.ofComponents (tensorModIso hB P) fun _ => rfl

/-- The tensor functor of a module on homotopy categories is the official one of the bimodule. -/
def homotopyTensorIso : P.homotopyTensor (B := B) ≅ (bimodule hB P).homotopyTensor :=
  NatIso.ofComponents
    (fun V => (_root_.PDG.toHomotopy A).mapIso ((tensorFunctorIso hB P).app V.as)) fun φ => by
      obtain ⟨f, rfl⟩ := (_root_.PDG.toHomotopy B).map_surjective φ
      rfl

variable {D} (G : _root_.PDG.MatrixFrame.Generator D)

omit [Fact p.Prime] [CharP k p] in
/-- The extension of an equivariant map to the generator is a sum of homogeneous maps. -/
theorem extend_mem_gradedHom {M : _root_.PDG.Mod A} (f : D.maps M) :
    G.extend M f ∈ PDG.gradedHom G.P M := by
  have h := (D.isInternal_mapsGrading M).submodule_iSup_eq_top
  refine Submodule.iSup_induction _ (motive := fun f => G.extend M f ∈ PDG.gradedHom _ _)
    (h ▸ Submodule.mem_top : f ∈ ⨆ n, D.mapsGrading M n)
    (fun n f hf => Submodule.mem_iSup_of_mem n fun i x hx => G.extend_mem hf hx) ?_
    fun f g hf hg => ?_
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hf hg

/-- The extension of equivariant maps to the generator. -/
def extendHom (M : _root_.PDG.Mod A) : D.mapsMod hB M ⟶ (bimodule hB G.P).hom M where
  toLinearMap :=
    { toFun := fun f => ⟨G.extend M f, extend_mem_gradedHom G f⟩
      map_add' := fun f g => Subtype.ext (map_add (G.extend M) f g)
      map_smul' := fun b f => Subtype.ext <| LinearMap.ext fun x =>
        (LinearMap.congr_fun ((G.extend M).map_smul (inverse hB b) f) x).trans
          ((G.extend M f).map_smul_of_tower (inverse hB b) x).symm }
  map_mem _ _ hf _ _ hx := G.extend_mem hf hx
  map_d f := Subtype.ext <| LinearMap.ext fun x => G.extend_mapsD f x

/-- Every map of modules out of the generator is the extension of an equivariant map. -/
theorem bijective_extendHom (M : _root_.PDG.Mod A) :
    Function.Bijective (extendHom hB G M).toLinearMap := by
  refine ⟨fun f g h => Subtype.ext (LinearMap.ext fun w => ?_), fun φ => ?_⟩
  · have h' := LinearMap.congr_fun (congrArg Subtype.val h) (G.u w)
    exact (G.extend_u f w).symm.trans (h'.trans (G.extend_u g w))
  · exact ⟨⟨(φ.1.restrictScalars k).comp G.u, fun e w =>
      (congrArg φ.1 (G.u_equivariant e w)).trans (φ.1.map_smul _ _)⟩,
      Subtype.ext (G.hom_ext fun w => G.extend_u _ w)⟩

/-- The equivariant maps are the official maps out of the generator as a bimodule. -/
def homModIso (M : _root_.PDG.Mod A) : D.mapsMod hB M ≅ (bimodule hB G.P).hom M :=
  haveI := _root_.PDG.Mod.isIso_of_bijective (extendHom hB G M) (bijective_extendHom hB G M)
  asIso (extendHom hB G M)

/-- The functor of equivariant maps is the official hom functor of the generator. -/
def homFunctorIso : D.mapsFunctor hB ≅ (bimodule hB G.P).homFunctor :=
  NatIso.ofComponents (homModIso hB G) fun {M N} φ => _root_.PDG.Mod.Hom.ext <|
    LinearMap.ext fun f => Subtype.ext <| G.hom_ext fun w =>
      (G.extend_u (M := N) _ w).trans (congrArg φ.toLinearMap (G.extend_u (M := M) f w)).symm

/-- The functor of equivariant maps on homotopy categories is the official hom functor of the
generator. -/
def homotopyHomIso : D.homotopyMaps hB ≅ (bimodule hB G.P).homotopyHom :=
  NatIso.ofComponents
    (fun M => (_root_.PDG.toHomotopy B).mapIso ((homFunctorIso hB G).app M.as)) fun φ => by
      obtain ⟨f, rfl⟩ := (_root_.PDG.toHomotopy A).map_surjective φ
      exact congrArg (_root_.PDG.toHomotopy B).map ((homFunctorIso hB G).hom.naturality f)

/-- **The adjunction of a generator on homotopy categories** is the official tensor-hom adjunction
of the generator as a bimodule. -/
theorem homotopyAdjunction_eq :
    ((G.homotopyAdjunction hB).ofNatIsoLeft (homotopyTensorIso hB G.P)).ofNatIsoRight
      (homotopyHomIso hB G) = (bimodule hB G.P).homotopyAdjunction := by
  have h : ∀ V : _root_.PDG.Mod B, (G.adjunction hB).unit.app V ≫
      (D.mapsFunctor hB).map (tensorHom hB G.P V) ≫ extendHom hB G ((bimodule hB G.P).tensor V) =
        (bimodule hB G.P).adjunction.unit.app V := fun V =>
    _root_.PDG.Mod.Hom.ext <| LinearMap.ext fun v => Subtype.ext <| G.hom_ext fun w =>
      G.extend_u _ w
  refine Adjunction.ext (NatTrans.ext (funext fun V => ?_))
  exact congrArg (_root_.PDG.toHomotopy B).map (h V.as)

end Published3.Links.FrameHomotopy
