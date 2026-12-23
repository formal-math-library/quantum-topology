import Canon.Lemmas.Supergeometry.Frames
import Canon.Lemmas.Supergeometry.FreeFamily

/-!
# Frames of tensor products

The products of two global frames are a frame of the tensor product.

## Main results

* `Supermanifold.ModuleSheaf.Bilinear.IsTensor.isFrame`
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}} {V V' W : ModuleSheaf S} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A bilinear map composed with operators. -/
def Bilinear.precomp {Z Z' : ModuleSheaf S} (b : Bilinear V V' W) (K : Operator Z V)
    (K' : Operator Z' V') : Bilinear Z Z' W where
  app U := (b.app U).compl₁₂ (K.app U) (K'.app U)
  continuous U := (b.continuous U).comp ((K.continuous U).prodMap (K'.continuous U))
  natural h x y :=
    (congrArg₂ (b.app _ · ·) (K.natural h x) (K'.natural h y)).trans (b.natural h _ _)
  app_smul_left U a x _ := (congrArg (b.app U · _) (K.map_smul U a x)).trans
    (b.app_smul_left U a _ _)
  app_smul_right U a x y := (congrArg (b.app U _) (K'.map_smul U a y)).trans <|
    (b.app_smul_right U a _ _).trans
      (congrArg (fun z => _ + _ • b.app U z _) (K.map_parity U x).symm)
  app_parity U x y := (b.app_parity U _ _).trans
    (congrArg₂ (b.app U · ·) (K.map_parity U x).symm (K'.map_parity U y).symm)

/-- A bilinear map composed with an operator. -/
def Bilinear.postcomp {Z : ModuleSheaf S} (b : Bilinear V V' W) (L : Operator W Z) :
    Bilinear V V' Z where
  app U := (b.app U).compr₂ (L.app U)
  continuous U := (L.continuous U).comp (b.continuous U)
  natural h x y := (congrArg (L.app _) (b.natural h x y)).trans (L.natural h _)
  app_smul_left U a x y := (congrArg (L.app U) (b.app_smul_left U a x y)).trans (L.map_smul U a _)
  app_smul_right U a x y := (congrArg (L.app U) (b.app_smul_right U a x y)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (L.map_smul U _ _) (L.map_smul U _ _)))
  app_parity U x y := (L.map_parity U _).symm.trans (congrArg (L.app U) (b.app_parity U x y))

/-- Isomorphic families have isomorphic tensor products. -/
theorem Bilinear.IsTensor.congr {Z Z' X : ModuleSheaf S} {m : Bilinear V V' W} (hm : m.IsTensor)
    {K : Operator Z V} {K₁ : Operator V Z} {K' : Operator Z' V'} {K₁' : Operator V' Z'}
    {L : Operator W X} {L₁ : Operator X W} (h : ∀ U x, K₁.app U (K.app U x) = x)
    (h₁ : ∀ U x, K.app U (K₁.app U x) = x) (h' : ∀ U x, K₁'.app U (K'.app U x) = x)
    (h₁' : ∀ U x, K'.app U (K₁'.app U x) = x) (k : ∀ U x, L₁.app U (L.app U x) = x)
    (k₁ : ∀ U x, L.app U (L₁.app U x) = x) {b : Bilinear Z Z' X}
    (hb : ∀ U x y, b.app U x y = L.app U (m.app U (K.app U x) (K'.app U y))) : b.IsTensor := by
  intro Y c
  obtain ⟨M, hM, hu⟩ := hm Y (c.precomp K₁ K₁')
  refine ⟨M.comp L₁, fun U x y => ?_, fun N hN => ?_⟩
  · refine (congrArg (fun z => M.app U (L₁.app U z)) (hb U x y)).trans ?_
    rw [k]
    exact (hM U _ _).trans (congrArg₂ (c.app U · ·) (h U x) (h' U y))
  · rw [← hu (N.comp L) fun U x y => ?_]
    · exact Operator.ext (funext fun U => LinearMap.ext fun x => (congrArg (N.app U) (k₁ U x)).symm)
    · refine Eq.trans ?_ (hN U (K₁.app U x) (K₁'.app U y))
      rw [hb, h₁, h₁']
      rfl

theorem freeOperator_basisSection [DecidableEq ι] {v : ι → V.sections ⊤}
    (hv : ∀ i, V.parity ⊤ (v i) = v i) (i : ι) :
    (freeOperator v hv).app ⊤ (basisSection i) = v i := by
  refine (freeOperator_apply hv _).trans ((Fintype.sum_eq_single i fun j hj => ?_).trans ?_)
  · change (Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) j • _ = _
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · change (Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) i • _ = _
    rw [Pi.single_eq_same, one_smul, V.restrict_refl]

/-- A free even generator is a frame. -/
theorem IsFreeOn.isFrame {e : V.sections ⊤} (he : V.IsFreeOn e) (hp : V.parity ⊤ e = e) :
    V.IsFrame fun _ : Fin 1 => e := by
  refine ⟨fun _ => hp, fun U h => ?_⟩
  let := functionsTopology S U
  refine (congrArg IsHomeomorph (funext fun a => ?_)).mp
    ((he U).comp (Homeomorph.funUnique (Fin 1) _).isHomeomorph)
  simp [Fintype.linearCombination_apply]

/-- A global frame identifies the family with a free one. -/
theorem IsFrame.exists_inverse {e : ι → V.sections ⊤} (he : V.IsFrame e) :
    ∃ K : Operator V (freeFamily S ι),
      K.comp (freeOperator e he.1) = .id _ ∧ (freeOperator e he.1).comp K = .id V := by
  classical
  let K : Operator V (freeFamily S ι) :=
    ⟨fun U => (he.2.lift basisSection le_top).restrictScalars ℝ,
      fun U => he.2.continuous_lift _ _, fun h x => he.2.lift_restrict _ h le_top x,
      fun U a x => map_smul (he.2.lift basisSection le_top) a x, fun U x => by
        obtain ⟨a, rfl⟩ := he.2.exists_eq_sum (le_top : U ≤ ⊤) x
        change he.2.lift basisSection le_top _ = (freeFamily S ι).parity U (he.2.lift _ le_top _)
        simp only [map_sum, V.parity_smul, map_smul, (freeFamily S ι).parity_smul,
          ← V.restrict_parity, he.1, IsBasis.lift_apply, ← (freeFamily S ι).restrict_parity,
          parity_basisSection]⟩
  have hi : ∀ i, K.app ⊤ (e i) = basisSection i := fun i => by
    have := he.2.lift_apply (W := freeFamily S ι) basisSection (le_refl ⊤) i
    rwa [V.restrict_refl, (freeFamily S ι).restrict_refl] at this
  have h₁ : K.comp (freeOperator e he.1) = .id _ := operator_free_ext fun i =>
    (congrArg (K.app ⊤) (freeOperator_basisSection he.1 i)).trans (hi i)
  refine ⟨K, h₁, Operator.ext (funext fun U => LinearMap.ext fun x => ?_)⟩
  obtain ⟨a, ha⟩ := he.2.exists_eq_sum (le_top : U ≤ ⊤) x
  obtain rfl := ha.trans (freeOperator_apply he.1 a).symm
  exact congrArg _ (congrArg (fun L : Operator _ _ => L.app U a) h₁)

/-- The products of two global frames are a frame of the tensor product. -/
theorem Bilinear.IsTensor.isFrame {m : Bilinear V V' W} (hm : m.IsTensor) {e : ι → V.sections ⊤}
    {e' : κ → V'.sections ⊤} (he : V.IsFrame e) (he' : V'.IsFrame e') :
    W.IsFrame fun p : ι × κ => m.app ⊤ (e p.1) (e' p.2) := by
  classical
  obtain ⟨K, h₁, h₂⟩ := he.exists_inverse
  obtain ⟨K', h₁', h₂'⟩ := he'.exists_inverse
  obtain ⟨L, hm', -⟩ := hm _ (outer.precomp K K')
  obtain ⟨L', ho, -⟩ := isTensor_outer W (m.precomp (freeOperator e he.1) (freeOperator e' he'.1))
  have app {V₁ V₂ : ModuleSheaf S} {A B : Operator V₁ V₂} (h : A = B) U x :
      A.app U x = B.app U x :=
    congrArg (fun A : Operator V₁ V₂ => A.app U x) h
  have e₁ : L'.comp L = .id W := (hm W m).unique (fun U x y =>
    (congrArg (L'.app U) (hm' U x y)).trans ((ho U _ _).trans
      (congrArg₂ (m.app U · ·) (app h₂ U x) (app h₂' U y)))) fun _ _ _ => rfl
  have e₂ : L.comp L' = .id _ := (isTensor_outer _ outer).unique (fun U x y =>
    (congrArg (L.app U) (ho U x y)).trans ((hm' U _ _).trans
      (congrArg₂ (outer.app U · ·) (app h₁ U x) (app h₁' U y)))) fun _ _ _ => rfl
  refine ⟨fun p => (m.app_parity ⊤ _ _).trans (congrArg₂ (m.app ⊤ · ·) (he.1 _) (he'.1 _)),
    fun U hU => ?_⟩
  let := functionsTopology S U
  have e₃ : ⇑(Fintype.linearCombination (S.functions U) fun p : ι × κ =>
      W.restrict hU (m.app ⊤ (e p.1) (e' p.2))) = L'.app U := funext fun a => by
    refine (Fintype.linearCombination_apply _ _ _).trans
      ((Finset.sum_congr rfl fun p _ => ?_).trans (operator_free_apply L' a).symm)
    rw [← outer_basisSection, ho]
    exact congrArg (fun x => a p • W.restrict le_top x) (congrArg₂ (m.app ⊤ · ·)
      (freeOperator_basisSection he.1 _) (freeOperator_basisSection he'.1 _)).symm
  rw [e₃]
  exact (Homeomorph.mk ⟨L'.app U, L.app U, app e₂ U, app e₁ U⟩ (L'.continuous U)
    (L.continuous U)).isHomeomorph

end Supermanifold.ModuleSheaf

end
