import Canon.Lemmas.FurtherNotions.ModuliAlgebra.CoendSpan
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.LoopMap
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.OrderedFactors
import Canon.Models.FurtherNotions.ModuliAlgebra.GraphMap

/-!
# The presented moduli algebra is the graph algebra

The map of the presented moduli algebra to the graph algebra of `Rep_q(G)` inverts the ordered
product of the maps of the loops.  So the two are isomorphic as algebras in `Rep_q(G)`.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_iso_moduliObject`: the isomorphism.
* `FurtherNotions.ModuliAlgebra.exists_algEquiv_graphAlgebra`: it commutes with the quantum group and
  sends the matrices of the loops to those of the copies of the coend algebra.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
  BraidedCategory ShortProofs.CharacterVariety.Model

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
  [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  {F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)}

section Map

variable {X : LocallyFiniteLusztigRep G ℂ q} [MonObj X]

/-- The coefficients of the matrix of a map are its values on the matrix units. -/
theorem coef_loopMat (j : F.X ⟶ X) (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
    (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V) :
    coef (loopMat j (freeObj V)) v (toForm V f) = lin (F.ι V ≫ j) (f ⊗ₜ[ℂ] v) := by
  have h : (Vᘁ : LocallyFiniteLusztigRep G ℂ q) ◁ (coact F V ≫ V ◁ j) ≫ (α_ _ _ _).inv ≫
      ε_ V (Vᘁ) ▷ X ≫ (λ_ X).hom = F.ι V ≫ j := by
    rw [← evaluation_coact V, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have e : coactLin j (freeObj V) = lin (coact F V ≫ V ◁ j) :=
    congrArg (fun c : V ⟶ V ⊗ F.X => lin (c ≫ V ◁ j)) (coact_congr V _ _)
  let ev : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V ⊗[ℂ] V.obj.V →ₗ[ℂ] ℂ := lin (ε_ V (Vᘁ))
  have key : ∀ y : V.obj.V ⊗[ℂ] Carrier X, TensorProduct.lid ℂ (Carrier X)
      ((toForm V f).rTensor (Carrier X) y) = TensorProduct.lid ℂ (Carrier X)
        (ev.rTensor (Carrier X) ((TensorProduct.assoc ℂ _ _ _).symm (f ⊗ₜ[ℂ] y))) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w b => rfl
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  refine (coef_eq_applyMatrix _ _ _).trans ?_
  refine (congrArg (fun y : V.obj.V ⊗[ℂ] Carrier X => TensorProduct.lid ℂ (Carrier X)
    ((toForm V f).rTensor (Carrier X) y)) ((applyMatrix_loopMat j (freeObj V) v).trans
      (LinearMap.congr_fun e v))).trans ?_
  exact (key _).trans (LinearMap.congr_fun (congrArg lin h) (f ⊗ₜ[ℂ] v))

omit [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] in
/-- A map of algebras carries an ordered product to the ordered product of the images. -/
theorem comp_orderedMap {Y E : LocallyFiniteLusztigRep G ℂ q} [MonObj Y]
    (φ : Carrier X →ₐ[ℂ] Carrier Y) {x : ℕ → (E ⟶ X)} {y : ℕ → (E ⟶ Y)} :
    ∀ k, (∀ i < k, ∀ t, φ (lin (x i) t) = lin (y i) t) →
      ∀ t, φ (lin (orderedMap x k) t) = lin (orderedMap y k) t
  | 0, _, t => by
    have e : ∀ {Z : LocallyFiniteLusztigRep G ℂ q} [MonObj Z] (c : ℂ),
        (lin η[Z] c : Carrier Z) = algebraMap ℂ (Carrier Z) c := fun {Z} _ c => by
      rw [Algebra.algebraMap_eq_smul_one, one_def]
      exact (congrArg (lin η[Z]) (_root_.mul_one c).symm).trans ((lin η[Z]).map_smul c (1 : ℂ))
    exact (congrArg φ (e t)).trans ((φ.commutes t).trans (e t).symm)
  | k + 1, h, t => by
    have hk := comp_orderedMap φ k fun i hi => h i (hi.trans (Nat.lt_succ_self k))
    have key : ∀ t : (GluingPattern.tensorPow E k).obj.V ⊗[ℂ] E.obj.V,
        φ (lin (orderedMap x (k + 1)) t) = lin (orderedMap y (k + 1)) t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => exact (congrArg φ (map_zero _)).trans ((map_zero φ).trans (map_zero _).symm)
      | add s t hs ht =>
        exact (congrArg φ (map_add _ s t)).trans ((map_add φ _ _).trans
          ((congrArg₂ (· + ·) hs ht).trans (map_add _ s t).symm))
      | tmul s u =>
        let a : Carrier X := lin (orderedMap x k) s
        let b : Carrier X := lin (x k) u
        have ha : φ a = lin (orderedMap y k) s := hk s
        have hb : φ b = lin (y k) u := h k (Nat.lt_succ_self k) u
        exact (map_mul φ a b).trans (by rw [ha, hb]; rfl)
    exact key t

end Map

/-- The moduli algebra is the algebra that underlies its object. -/
def carrierEquiv (D : RibbonDatum G ℂ q) (g : ℕ) :
    moduliAlgebra D g ≃ₐ[ℂ] Carrier (moduliObject D g) :=
  AlgEquiv.ofLinearEquiv (toRep D g) (one_smul ℂ (toRep D g 1)).symm
    fun a b => (repMul_tmul D g a b).symm

variable [∀ Y : LocallyFiniteLusztigRep G ℂ q, (tensorLeft Y).IsLeftAdjoint]
  {D : RibbonDatum G ℂ q}

/-- A map of the moduli algebra that carries the matrices of the loops to those of the copies of
the coend algebra inverts the ordered product of the maps of the loops. -/
theorem exists_leftInverse (hβ : IsRBraiding D) (F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))
    (g : ℕ) : ∃ φ : Carrier (moduliObject D g) →ₐ[ℂ] Carrier (AGS.graphAlgebra F g).X,
      (∀ t, φ (lin (orderedMap (surfaceMaps D g F) (2 * g)) t) = t) ∧
        ∀ p V, onEntries (φ.comp (carrierEquiv D g).toAlgHom) V (loopMatrix D g (orderedLoop p) V) =
          loopMat (X := (AGS.graphAlgebra F g).X) (AGS.factorIncl F.one (2 * g) p) V := by
  obtain ⟨φ, hφ⟩ := exists_algHom_graphAlgebra hβ F g
  let θ : Carrier (moduliObject D g) →ₐ[ℂ] Carrier (AGS.graphAlgebra F g).X :=
    φ.comp (carrierEquiv D g).symm.toAlgHom
  let y : ℕ → (F.X ⟶ (AGS.graphAlgebra F g).X) := fun p =>
    if h : p < 2 * g then AGS.factorIncl F.one (2 * g) ⟨p, h⟩ else 0
  have hleg : ∀ (p : Fin (2 * g)) (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
      (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
      θ (lin (loopMap D (orderedLoop p) F) (lin (F.ι V) (f ⊗ₜ[ℂ] v))) =
        lin (F.ι V ≫ AGS.factorIncl F.one (2 * g) p) (f ⊗ₜ[ℂ] v) := fun p V _ f v => by
    have h1 : lin (loopMap D (orderedLoop p) F) (lin (F.ι V) (f ⊗ₜ[ℂ] v)) =
        toRep D g (coef (loopMatrix D g (orderedLoop p) (freeObj V)) v (toForm V f)) :=
      (LinearMap.congr_fun (congrArg lin (ι_loopMap D (orderedLoop p) F V)) (f ⊗ₜ[ℂ] v)).trans
        (loopLeg_tmul D (orderedLoop p) V f v)
    have h2 : θ (toRep D g (coef (loopMatrix D g (orderedLoop p) (freeObj V)) v (toForm V f))) =
        φ (coef (loopMatrix D g (orderedLoop p) (freeObj V)) v (toForm V f)) :=
      congrArg φ ((carrierEquiv D g).symm_apply_apply _)
    refine (congrArg θ h1).trans (h2.trans ?_)
    refine (entriesOf_map φ _ _).symm.trans ?_
    exact (congrArg (fun m => coef m v (toForm V f)) (hφ p (freeObj V))).trans
      (coef_loopMat (X := (AGS.graphAlgebra F g).X) (AGS.factorIncl F.one (2 * g) p) V f v)
  have hθ : ∀ i < 2 * g, ∀ t, θ (lin (surfaceMaps D g F i) t) = lin (y i) t := fun i hi t => by
    have e : θ.toLinearMap ∘ₗ lin (loopMap D (orderedLoop ⟨i, hi⟩) F) =
        lin (AGS.factorIncl F.one (2 * g) ⟨i, hi⟩) :=
      linearMap_ext_legs fun V _ s => by
        have key : (θ.toLinearMap ∘ₗ lin (loopMap D (orderedLoop ⟨i, hi⟩) F)) ∘ₗ lin (F.ι V) =
            lin (AGS.factorIncl F.one (2 * g) ⟨i, hi⟩) ∘ₗ lin (F.ι V) :=
          TensorProduct.ext' fun f v => hleg ⟨i, hi⟩ V f v
        exact LinearMap.congr_fun key s
    have h1 : surfaceMaps D g F i = loopMap D (orderedLoop ⟨i, hi⟩) F := dif_pos hi
    have h2 : y i = AGS.factorIncl F.one (2 * g) ⟨i, hi⟩ := dif_pos hi
    rw [h1, h2]
    exact LinearMap.congr_fun e t
  have hy : orderedMap y (2 * g) = 𝟙 (AGS.graphAlgebra F g).X :=
    orderedMap_factorIncl (AGS.graphPattern g 0) F fun i => dif_pos i.2
  have e : θ.comp (carrierEquiv D g).toAlgHom = φ :=
    AlgHom.ext fun a => congrArg φ ((carrierEquiv D g).symm_apply_apply a)
  refine ⟨θ, fun t => (comp_orderedMap θ (2 * g) hθ t).trans ?_, by rwa [e]⟩
  rw [hy]
  rfl

/-- **The moduli algebra is the graph algebra**, as an algebra in `Rep_q(G)`: the ordered product of
the maps of the loops is an isomorphism. -/
theorem exists_iso_moduliObject (hβ : IsRBraiding D)
    (F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) (g : ℕ) :
    ∃ e : AGS.graphAlgebra F g ≅ Mon.mk (moduliObject D g),
      e.hom.hom = orderedMap (surfaceMaps D g F) (2 * g) := by
  obtain ⟨φ, hφ, -⟩ := exists_leftInverse hβ F g
  let ψ : (AGS.graphAlgebra F g).X ⟶ moduliObject D g := orderedMap (surfaceMaps D g F) (2 * g)
  have hinj : Function.Injective (lin ψ) := fun s t h => by
    rw [← hφ s, ← hφ t]
    exact congrArg φ h
  have : IsIso ψ := isIso_of_bijective ψ ⟨hinj, surjective_surfaceMap D g F⟩
  have hφ' : Function.Injective φ := fun a b h => by
    obtain ⟨s, rfl⟩ := surjective_surfaceMap D g F a
    obtain ⟨t, rfl⟩ := surjective_surfaceMap D g F b
    exact congrArg (lin ψ) ((hφ s).symm.trans (h.trans (hφ t)))
  refine ⟨Mon.mkIso (M := AGS.graphAlgebra F g) (N := Mon.mk (moduliObject D g)) (asIso ψ)
    ?_ ?_, rfl⟩
  · refine lin_ext (LinearMap.ext fun c => hφ' ((hφ _).trans ?_))
    exact (comp_orderedMap (x := surfaceMaps D g F)
      (y := fun _ => (0 : F.X ⟶ (AGS.graphAlgebra F g).X)) φ 0 (fun i h => by omega) c).symm
  · refine lin_ext (TensorProduct.ext' fun s t => hφ' ((hφ _).trans ?_))
    let a : Carrier (moduliObject D g) := lin ψ s
    let b : Carrier (moduliObject D g) := lin ψ t
    have ha : φ a = s := hφ s
    have hb : φ b = t := hφ t
    refine Eq.trans ?_ (map_mul φ a b).symm
    rw [ha, hb]
    rfl

/-- **The moduli algebra is the graph algebra**: they are isomorphic by a map that commutes with
the quantum group and sends the matrix of each loop to that of the copy of the coend algebra at its
place. -/
theorem exists_algEquiv_graphAlgebra (hβ : IsRBraiding D)
    (F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) (g : ℕ) :
    ∃ e : moduliAlgebra D g ≃ₐ[ℂ] Carrier (AGS.graphAlgebra F g).X,
      (∀ h a, e ((moduliAlgebra.action D g).act h a) = (AGS.graphAlgebra F g).X.obj.ρ h (e a)) ∧
        ∀ p V, onEntries e.toAlgHom V (loopMatrix D g (orderedLoop p) V) =
          loopMat (X := (AGS.graphAlgebra F g).X) (AGS.factorIncl F.one (2 * g) p) V := by
  obtain ⟨φ, hφ, hval⟩ := exists_leftInverse hβ F g
  let ψ : (AGS.graphAlgebra F g).X ⟶ moduliObject D g := orderedMap (surfaceMaps D g F) (2 * g)
  have hψ : ∀ a : Carrier (moduliObject D g), lin ψ (φ a) = a := fun a => by
    obtain ⟨t, rfl⟩ := surjective_surfaceMap D g F a
    exact congrArg (lin ψ) (hφ t)
  let e : Carrier (moduliObject D g) ≃ₐ[ℂ] Carrier (AGS.graphAlgebra F g).X :=
    AlgEquiv.ofBijective φ ⟨fun a b h => (hψ a).symm.trans ((congrArg (lin ψ) h).trans (hψ b)),
      fun t => ⟨_, hφ t⟩⟩
  refine ⟨(carrierEquiv D g).trans e, fun h a => ?_, hval⟩
  have h1 : (moduliObject D g).obj.ρ h (carrierEquiv D g a) =
      carrierEquiv D g ((moduliAlgebra.action D g).act h a) := rho_toRep D g h a
  have h2 : lin ψ ((AGS.graphAlgebra F g).X.obj.ρ h (φ (carrierEquiv D g a))) =
      (moduliObject D g).obj.ρ h (lin ψ (φ (carrierEquiv D g a))) :=
    LinearMap.congr_fun (ψ.hom.2.1 h) _
  rw [hψ, h1] at h2
  exact (congrArg φ h2).symm.trans (hφ _)

end FurtherNotions.ModuliAlgebra

end
