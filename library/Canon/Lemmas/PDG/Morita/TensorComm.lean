import Canon.Algebra.PDG.Restrict
import Canon.Lemmas.PDG.Derived.QuasiIso
import Canon.Lemmas.PDG.Morita.Derived
import Canon.Lemmas.PDG.RestrictUnital

/-!
# Tensor functors and other functors of p-DG modules

Twisted restriction commutes with tensoring (`PDG.Mod.twistedRestrictTensorIso`), so the
restriction of derived categories turns tensoring with `P` into tensoring with its restriction
(`PDG.Mod.derivedTensorRestrictIso`). A quasi-isomorphism of modules gives an isomorphism of the
derived tensor functors (`PDG.Mod.derivedTensorMapIso`), and tensoring twice is tensoring with the
tensor product (`PDG.Mod.derivedTensorTensorIso`).
-/

noncomputable section

open CategoryTheory TensorProduct

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A A' B : Alg k p δ}

namespace Mod

variable (P : Mod A) (φ : AlgHom A' A) {c : A.carrier} (hc : IsTwist φ c)

/-- The differential of a twisted tensor product. -/
theorem twistD_tensorMod (V : Mod B) (x : P.carrier ⊗[k] V.carrier) :
    (P.tensorMod V).twistD c x =
      (TensorProduct.map (P.twistD c) LinearMap.id + TensorProduct.map LinearMap.id V.d :
        Module.End k (P.carrier ⊗[k] V.carrier)) x := by
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul m v =>
    change P.d m ⊗ₜ[k] v + m ⊗ₜ[k] V.d v + c • (m ⊗ₜ[k] v) =
      (P.d m + c • m) ⊗ₜ[k] v + m ⊗ₜ[k] V.d v
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul']
    abel
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

omit [Fact p.Prime] [CharP k p] in
/-- Scalars act on the first factor of a tensor product. -/
theorem smul_eq_rTensor {A₀ : Alg k p δ} (M : Mod A₀) (V : Mod B) (a : A₀.carrier)
    (x : M.carrier ⊗[k] V.carrier) :
    a • x = (DistribSMul.toLinearMap k M.carrier a).rTensor V.carrier x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m v => rfl
  | add x y hx hy => rw [smul_add, map_add, hx, hy]

/-- Twisted restriction commutes with tensoring. -/
def twistedRestrictTensorIso (V : Mod B) :
    (P.tensorMod V).twistedRestrict φ c hc ≅ (P.twistedRestrict φ c hc).tensorMod V where
  hom :=
    { toLinearMap :=
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun b x => (smul_eq_rTensor P V (φ.toNonUnitalAlgHom b) x).trans
            (smul_eq_rTensor (P.twistedRestrict φ c hc) V b x).symm }
      map_mem := fun _ _ hx => hx
      map_d := P.twistD_tensorMod V }
  inv :=
    { toLinearMap :=
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun b x => (smul_eq_rTensor (P.twistedRestrict φ c hc) V b x).trans
            (smul_eq_rTensor P V (φ.toNonUnitalAlgHom b) x).symm }
      map_mem := fun _ _ hx => hx
      map_d := fun x => (P.twistD_tensorMod V x).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Twisted restriction commutes with the tensor functor. -/
def tensorFunctorTwistedRestrictIso :
    P.tensorFunctor (B := B) ⋙ twistedBimoduleTensor φ hc ≅
      (P.twistedRestrict φ c hc).tensorFunctor :=
  NatIso.ofComponents (P.twistedRestrictTensorIso φ hc) fun _ => rfl

/-- On the homotopy categories twisted restriction commutes with tensoring. -/
def homotopyTensorTwistedRestrictIso :
    P.homotopyTensor (B := B) ⋙ PDG.twistedBimoduleTensorHomotopy φ hc ≅
      (P.twistedRestrict φ c hc).homotopyTensor :=
  CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight (P.tensorFunctorTwistedRestrictIso φ hc) (toHomotopy A'))

variable [Fact (φ.toNonUnitalAlgHom 1 = 1)]

instance : Localization.Lifting (derivedQ A) (quasiIso A)
    (PDG.twistedBimoduleTensorHomotopy φ (IsTwist.zero φ) ⋙ derivedQ A') (restrictDerived φ) :=
  ⟨eqToIso (Localization.Construction.fac _ _) ≪≫
    Functor.isoWhiskerRight (restrictHomotopyIso φ) (derivedQ A')⟩

instance : Localization.Lifting (derivedQ B) (quasiIso B) (P.homotopyTensor ⋙ derivedQ A)
    P.derivedTensor :=
  ⟨Localization.fac _ P.homotopyTensor_inverts _⟩

/-- The restriction of derived categories turns tensoring with `P` into tensoring with the
restriction of `P`. -/
def derivedTensorRestrictIso :
    P.derivedTensor (B := B) ⋙ restrictDerived φ ≅
      (P.twistedRestrict φ 0 (IsTwist.zero φ)).derivedTensor :=
  have : Localization.Lifting (derivedQ B) (quasiIso B)
      (P.homotopyTensor ⋙ PDG.twistedBimoduleTensorHomotopy φ (IsTwist.zero φ) ⋙ derivedQ A')
      (P.derivedTensor ⋙ restrictDerived φ) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.Lifting.iso (derivedQ B) (quasiIso B)
        (P.homotopyTensor ⋙ derivedQ A) P.derivedTensor) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Localization.Lifting.iso (derivedQ A) (quasiIso A)
        (PDG.twistedBimoduleTensorHomotopy φ (IsTwist.zero φ) ⋙ derivedQ A') (restrictDerived φ))⟩
  Localization.liftNatIso (derivedQ B) (quasiIso B)
    (P.homotopyTensor ⋙ PDG.twistedBimoduleTensorHomotopy φ (IsTwist.zero φ) ⋙ derivedQ A')
    ((P.twistedRestrict φ 0 (IsTwist.zero φ)).homotopyTensor ⋙ derivedQ A') _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (P.homotopyTensorTwistedRestrictIso φ (IsTwist.zero φ)) _)

/-- The restriction of derived categories on a module. -/
def restrictDerivedIso (M : Mod A) :
    (restrictDerived φ).obj (toDerived M) ≅
      toDerived (M.twistedRestrict φ 0 (IsTwist.zero φ)) :=
  (Localization.Lifting.iso (derivedQ A) (quasiIso A)
    (PDG.twistedBimoduleTensorHomotopy φ (IsTwist.zero φ) ⋙ derivedQ A') (restrictDerived φ)).app
      ((toHomotopy A).obj M)

variable {P} {Q : Mod A} (f : P ⟶ Q) (V : Mod B)

omit [Fact p.Prime] [CharP k p] in
/-- A morphism tensored with the identity commutes with the differentials. -/
theorem rTensor_d (x : P.carrier ⊗[k] V.carrier) :
    AlgebraTensorModule.map f.toLinearMap (LinearMap.id : V.carrier →ₗ[k] _)
        ((TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id V.d :
          Module.End k (P.carrier ⊗[k] V.carrier)) x) =
      (TensorProduct.map Q.d LinearMap.id + TensorProduct.map LinearMap.id V.d :
        Module.End k (Q.carrier ⊗[k] V.carrier))
        (AlgebraTensorModule.map f.toLinearMap (LinearMap.id : V.carrier →ₗ[k] _) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m v => simp [f.map_d]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A morphism of modules tensored with the identity. -/
def rTensorHom : P.tensorMod V ⟶ Q.tensorMod V where
  toLinearMap := AlgebraTensorModule.map f.toLinearMap LinearMap.id
  map_mem n x hx := by
    refine Submodule.tensorGrading_induction
      (p := fun x => AlgebraTensorModule.map f.toLinearMap (LinearMap.id : V.carrier →ₗ[k] _) x ∈
        Submodule.tensorGrading Q.grading V.grading n)
      (by rw [map_zero]; exact zero_mem _) (fun i j hij v hv w hw => ?_)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun r x hx => by rw [← LinearMap.restrictScalars_apply k, map_smul]
                        exact Submodule.smul_mem _ r hx) hx
    rw [AlgebraTensorModule.map_tmul, ← hij]
    exact Submodule.tmul_mem_tensorGrading (f.map_mem i v hv) hw
  map_d x := rTensor_d f V x

variable {f}

/-- A map null-homotopic over the ground ring stays so after tensoring on the right. -/
theorem isNullHomotopic_rTensor {M N : Mod A} (g : M.carrier →ₗ[k] N.carrier)
    (hg : IsNullHomotopic k (M := M) (N := N) fun m => g m) :
    IsNullHomotopic k (M := M.tensorMod V) (N := N.tensorMod V)
      fun t => g.rTensor V.carrier t := by
  obtain ⟨h, hh, hh'⟩ := hg
  refine ⟨h.rTensor V.carrier, fun n t ht => ?_, fun t => ?_⟩
  · refine Submodule.tensorGrading_induction
      (p := fun t => h.rTensor V.carrier t ∈
        Submodule.tensorGrading N.grading V.grading (n - ((p : ℤ) - 1) * δ))
      (by rw [map_zero]; exact zero_mem _) (fun i j hij v hv w hw => ?_)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun r x hx => by rw [map_smul]; exact Submodule.smul_mem _ r hx) ht
    rw [LinearMap.rTensor_tmul, ← hij,
      show i + j - ((p : ℤ) - 1) * δ = i - ((p : ℤ) - 1) * δ + j by ring]
    exact Submodule.tmul_mem_tensorGrading (hh i v hv) hw
  · have hS : g = ∑ i ∈ Finset.range p, (N.d ^ (p - 1 - i)).comp (h.comp (M.d ^ i)) :=
      LinearMap.ext fun v => (hh' v).trans (sum_homotopy_apply h v).symm
    conv_lhs =>
      rw [hS, PComplex.sum_homotopy_tensor_right M.d N.d V.d Fact.out (CharP.cast_eq_zero k p)]
    exact sum_homotopy_apply (M := M.tensorMod V) (N := N.tensorMod V) (h.rTensor V.carrier) t

/-- A quasi-isomorphism stays one after tensoring with the identity. -/
theorem isQuasiIso_rTensorHom (hf : IsQuasiIso f) : IsQuasiIso (rTensorHom f V) := by
  obtain ⟨g, hg, hgd, h₁, h₂⟩ := hf
  refine ⟨g.rTensor V.carrier, fun n t ht => ?_, fun t => ?_, ?_, ?_⟩
  · refine Submodule.tensorGrading_induction
      (p := fun t => g.rTensor V.carrier t ∈ Submodule.tensorGrading P.grading V.grading n)
      (by rw [map_zero]; exact zero_mem _) (fun i j hij v hv w hw => ?_)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun r x hx => by rw [map_smul]; exact Submodule.smul_mem _ r hx) ht
    rw [LinearMap.rTensor_tmul, ← hij]
    exact Submodule.tmul_mem_tensorGrading (hg i v hv) hw
  · change g.rTensor V.carrier ((TensorProduct.map Q.d LinearMap.id +
        TensorProduct.map LinearMap.id V.d : Module.End k _) t) =
      (TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id V.d :
        Module.End k _) (g.rTensor V.carrier t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m v => simp [hgd]
    | add x y hx hy => simp only [map_add, hx, hy]
  · refine (isNullHomotopic_rTensor V (g.comp (Hom.base f) - LinearMap.id) h₁).congr fun t => ?_
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_comp, LinearMap.rTensor_id]
    rfl
  · refine (isNullHomotopic_rTensor V ((Hom.base f).comp g - LinearMap.id) h₂).congr fun t => ?_
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_comp, LinearMap.rTensor_id]
    rfl

/-- The natural map of tensor functors given by a morphism of modules. -/
def tensorFunctorMap (f : P ⟶ Q) : P.tensorFunctor (B := B) ⟶ Q.tensorFunctor where
  app V := rTensorHom f V
  naturality {V W} g := Mod.Hom.ext <| LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul m v => rfl
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- The same map after localisation. -/
def homotopyTensorMap (f : P ⟶ Q) :
    P.homotopyTensor (B := B) ⋙ derivedQ A ⟶ Q.homotopyTensor ⋙ derivedQ A where
  app X := (derivedQ A).map ((toHomotopy A).map (rTensorHom f X.as))
  naturality {X Y} g := by
    obtain ⟨X, rfl⟩ : ∃ V, (toHomotopy B).obj V = X := ⟨X.as, rfl⟩
    obtain ⟨Y, rfl⟩ : ∃ V, (toHomotopy B).obj V = Y := ⟨Y.as, rfl⟩
    obtain ⟨g, rfl⟩ := (toHomotopy B).map_surjective g
    change (derivedQ A).map ((toHomotopy A).map (P.tensorFunctor.map g)) ≫
        (derivedQ A).map ((toHomotopy A).map (rTensorHom f Y)) =
      (derivedQ A).map ((toHomotopy A).map (rTensorHom f X)) ≫
        (derivedQ A).map ((toHomotopy A).map (Q.tensorFunctor.map g))
    exact ((derivedQ A).map_comp _ _).symm.trans ((congrArg (derivedQ A).map
      (((toHomotopy A).map_comp _ _).symm.trans ((congrArg (toHomotopy A).map
        ((tensorFunctorMap f).naturality g)).trans ((toHomotopy A).map_comp _ _)))).trans
      ((derivedQ A).map_comp _ _))

/-- A quasi-isomorphism of modules gives an isomorphism of derived tensor functors. -/
def derivedTensorMapIso (hf : IsQuasiIso f) : P.derivedTensor (B := B) ≅ Q.derivedTensor :=
  have : ∀ X, IsIso ((homotopyTensorMap (B := B) f).app X) := fun X =>
    Localization.inverts (derivedQ A) (quasiIso A) _ ⟨_, isQuasiIso_rTensorHom X.as hf, rfl⟩
  have := NatIso.isIso_of_isIso_app (homotopyTensorMap (B := B) f)
  Localization.liftNatIso (derivedQ B) (quasiIso B) (P.homotopyTensor ⋙ derivedQ A)
    (Q.homotopyTensor ⋙ derivedQ A) _ _ (asIso (homotopyTensorMap f))

variable (P) (W : Mod B)

omit [Fact p.Prime] [CharP k p] in
/-- The differential of a triple tensor product does not depend on the bracketing. -/
theorem assoc_d (x : (P.carrier ⊗[k] W.carrier) ⊗[k] V.carrier) :
    AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier
        ((TensorProduct.map
            (TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id W.d)
            LinearMap.id + TensorProduct.map LinearMap.id V.d :
          Module.End k ((P.carrier ⊗[k] W.carrier) ⊗[k] V.carrier)) x) =
      (TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id
          (TensorProduct.map W.d LinearMap.id + TensorProduct.map LinearMap.id V.d) :
        Module.End k (P.carrier ⊗[k] (W.carrier ⊗[k] V.carrier)))
        (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s v =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul m w => simp [add_tmul, tmul_add, add_assoc]
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fact p.Prime] [CharP k p] in
/-- The same for the inverse of reassociation. -/
theorem assoc_symm_d (y : P.carrier ⊗[k] (W.carrier ⊗[k] V.carrier)) :
    (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier).symm
        ((TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id
          (TensorProduct.map W.d LinearMap.id + TensorProduct.map LinearMap.id V.d) :
        Module.End k (P.carrier ⊗[k] (W.carrier ⊗[k] V.carrier))) y) =
      (TensorProduct.map (TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id W.d)
            LinearMap.id + TensorProduct.map LinearMap.id V.d :
          Module.End k ((P.carrier ⊗[k] W.carrier) ⊗[k] V.carrier))
        ((AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier).symm y) := by
  obtain ⟨x, rfl⟩ :=
    (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier).surjective y
  rw [← assoc_d P V W x]
  simp

/-- Tensoring twice is tensoring with the tensor product. -/
def tensorTensorIso : (P.tensorMod W).tensorMod V ≅ P.tensorMod (W.tensorMod V) where
  hom :=
    { toLinearMap :=
        (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier).toLinearMap
      map_mem := fun n x hx => by
        refine Submodule.tensorGrading_induction
          (p := fun x => AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier x ∈
            Submodule.tensorGrading P.grading (W.tensorMod V).grading n)
          (by rw [map_zero]; exact zero_mem _) (fun i j hij s hs v hv => ?_)
          (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
          (fun r x hx => by
            change (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier
              V.carrier).toLinearMap (r • x) ∈ _
            rw [LinearMap.map_smul_of_tower]
            exact Submodule.smul_mem _ r hx) hx
        refine Submodule.tensorGrading_induction
          (p := fun s => AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier
              (s ⊗ₜ[k] v) ∈ Submodule.tensorGrading P.grading (W.tensorMod V).grading n)
          (by rw [zero_tmul, map_zero]; exact zero_mem _) (fun i' j' hij' m hm w hw => ?_)
          (fun x y hx hy => by rw [add_tmul, map_add]; exact add_mem hx hy)
          (fun r x hx => by
            change (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier
              V.carrier).toLinearMap _ ∈ _
            rw [← smul_tmul', LinearMap.map_smul_of_tower]
            exact Submodule.smul_mem _ r hx) hs
        rw [AlgebraTensorModule.assoc_tmul, ← hij, ← hij', add_assoc]
        exact Submodule.tmul_mem_tensorGrading hm (Submodule.tmul_mem_tensorGrading hw hv)
      map_d := assoc_d P V W }
  inv :=
    { toLinearMap :=
        (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier).symm.toLinearMap
      map_mem := fun n x hx => by
        refine Submodule.tensorGrading_induction
          (p := fun x =>
            (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier).symm x ∈
              Submodule.tensorGrading (P.tensorMod W).grading V.grading n)
          (by rw [map_zero]; exact zero_mem _) (fun i j hij m hm s hs => ?_)
          (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
          (fun r x hx => by
            change (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier
              V.carrier).symm.toLinearMap (r • x) ∈ _
            rw [LinearMap.map_smul_of_tower]
            exact Submodule.smul_mem _ r hx) hx
        refine Submodule.tensorGrading_induction
          (p := fun s => (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier
              V.carrier).symm (m ⊗ₜ[k] s) ∈
            Submodule.tensorGrading (P.tensorMod W).grading V.grading n)
          (by rw [tmul_zero, map_zero]; exact zero_mem _) (fun i' j' hij' w hw v hv => ?_)
          (fun x y hx hy => by rw [tmul_add, map_add]; exact add_mem hx hy)
          (fun r x hx => by
            change (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier
              V.carrier).symm.toLinearMap _ ∈ _
            rw [tmul_smul, LinearMap.map_smul_of_tower]
            exact Submodule.smul_mem _ r hx) hs
        rw [AlgebraTensorModule.assoc_symm_tmul, ← hij, ← hij', ← add_assoc]
        exact Submodule.tmul_mem_tensorGrading (Submodule.tmul_mem_tensorGrading hm hw) hv
      map_d := fun x => assoc_symm_d P V W x }
  hom_inv_id := Mod.Hom.ext <| LinearMap.ext
    (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier).symm_apply_apply
  inv_hom_id := Mod.Hom.ext <| LinearMap.ext
    (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier).apply_symm_apply

omit [Fact p.Prime] [CharP k p] in
/-- Reassociation is natural in the last factor. -/
theorem assoc_natural {V V' : Mod B} (g : V.carrier →ₗ[k] V'.carrier)
    (h : W.carrier ⊗[k] V.carrier →ₗ[k] W.carrier ⊗[k] V'.carrier)
    (hh : ∀ w v, h (w ⊗ₜ[k] v) = w ⊗ₜ[k] g v)
    (x : (P.carrier ⊗[k] W.carrier) ⊗[k] V.carrier) :
    AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V'.carrier
        (AlgebraTensorModule.map (LinearMap.id : (P.carrier ⊗[k] W.carrier) →ₗ[A.carrier] _) g x) =
      AlgebraTensorModule.map (LinearMap.id : P.carrier →ₗ[A.carrier] _) h
        (AlgebraTensorModule.assoc k k A.carrier P.carrier W.carrier V.carrier x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s v =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul m w => simp [hh]
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Tensoring with `P ⊗ W` is tensoring with `W` and then with `P`, as functors. -/
def tensorFunctorTensorIso :
    (P.tensorMod W).tensorFunctor (B := B) ≅ W.tensorFunctor (B := B) ⋙ P.tensorFunctor :=
  NatIso.ofComponents (fun V => P.tensorTensorIso V W) fun g =>
    Mod.Hom.ext <| LinearMap.ext fun x =>
      assoc_natural P W (Hom.base g) (Hom.base (W.tensorFunctor.map g)) (fun _ _ => rfl) x

/-- Tensoring twice is tensoring with the tensor product, on derived categories. -/
def derivedTensorTensorIso :
    (P.tensorMod W).derivedTensor (B := B) ≅ W.derivedTensor (B := B) ⋙ P.derivedTensor :=
  have : Localization.Lifting (derivedQ B) (quasiIso B)
      (W.homotopyTensor ⋙ P.homotopyTensor ⋙ derivedQ A)
      (W.derivedTensor (B := B) ⋙ P.derivedTensor) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.Lifting.iso (derivedQ B) (quasiIso B)
        (W.homotopyTensor ⋙ derivedQ B) W.derivedTensor) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Localization.Lifting.iso (derivedQ B) (quasiIso B)
        (P.homotopyTensor ⋙ derivedQ A) P.derivedTensor)⟩
  Localization.liftNatIso (derivedQ B) (quasiIso B)
    ((P.tensorMod W).homotopyTensor ⋙ derivedQ A)
    (W.homotopyTensor ⋙ P.homotopyTensor ⋙ derivedQ A) _ _
    (Functor.isoWhiskerRight (CategoryTheory.Quotient.natIsoLift _
        (F := (P.tensorMod W).homotopyTensor) (G := W.homotopyTensor ⋙ P.homotopyTensor)
        (Functor.isoWhiskerRight (P.tensorFunctorTensorIso W) (toHomotopy A))) _ ≪≫
      Functor.associator _ _ _)

end Mod

end PDG
