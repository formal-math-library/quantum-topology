import Canon.Lemmas.SSet.CocycleSpace
import Canon.Lemmas.SSet.KanOfAddCommGroup
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.Lemmas.SSet.CodiscreteHomotopy

/-! # The loop object of the simplicial set of cocycles

* Maps into the loop object `SSet.SymmetricSpectrum.loopLevel L ℓ` are the maps from the cylinder
  that send both ends to the basepoint: `SSet.loopLift`, `SSet.loopEval` and
  `SSet.loopLevel_hom_ext`.
* The Eilenberg–MacLane spectrum in the cocycle model: `SSet.cocycleSpace.σ` classifies the
  coboundary of the cone of the tautological cocycle, and its adjoint `SSet.cocycleSpace.adjoint`
  is a homotopy equivalence from `cocycleSpace A n` to the loop object of `cocycleSpace A (n + 1)`.
  The homotopy inverse `SSet.cocycleSpace.integrate` integrates the cocycle of the evaluation map
  along the cylinder; the homotopy `SSet.cocycleSpace.homotopy` comes from the prism identity.
* `SSet.cocycleSpace.kanComplex`: the simplicial set of cocycles is a Kan complex. -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TypeCat

namespace SSet

section Loop

variable {L : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L}

/-- The map to the loop object classified by a map from the cylinder that sends both ends to the
basepoint. -/
def loopLift {Y : SSet.{u}} (G : Y ⊗ Δ[1] ⟶ L) (hG : Y ◁ (∂Δ[1]).ι ≫ G = toUnit _ ≫ ℓ) :
    Y ⟶ SymmetricSpectrum.loopLevel L ℓ where
  app k := ↾fun x => ⟨((SSet.yonedaEquiv (n := k.unop)).symm x ▷ Δ[1]) ≫ G, by
    rw [whisker_exchange_assoc, hG, ← Category.assoc, comp_toUnit]⟩
  naturality k k' θ := by
    ext x; apply Subtype.ext
    change ((SSet.yonedaEquiv (n := k'.unop)).symm (Y.map θ x) ▷ Δ[1]) ≫ G =
      (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ ((SSet.yonedaEquiv (n := k.unop)).symm x ▷ Δ[1]) ≫ G
    rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop]

/-- Evaluation of loops: the map from the cylinder on the loop object that sends a loop and a
time to the value of the loop at that time. -/
def loopEval : SymmetricSpectrum.loopLevel L ℓ ⊗ Δ[1] ⟶ L where
  app k := ↾fun p => p.1.1.app k (stdSimplex.objEquiv.symm (𝟙 k.unop), p.2)
  naturality k k' θ := by
    ext p
    change p.1.1.app k' ((SSet.stdSimplex.map θ.unop).app k'
      (stdSimplex.objEquiv.symm (𝟙 k'.unop)), (Δ[1] : SSet.{u}).map θ p.2) =
        L.map θ (p.1.1.app k (stdSimplex.objEquiv.symm (𝟙 k.unop), p.2))
    have h := NatTrans.naturality_apply p.1.1 θ
      (show (SSet.stdSimplex.obj k.unop ⊗ Δ[1] : SSet.{u}).obj k from
        (stdSimplex.objEquiv.symm (𝟙 k.unop), p.2))
    refine Eq.trans ?_ h
    rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]
    refine congrArg (fun s => p.1.1.app k' (s, (Δ[1] : SSet.{u}).map θ p.2)) ?_
    change _ = (SSet.stdSimplex.obj k.unop).map θ (stdSimplex.objEquiv.symm (𝟙 k.unop))
    rw [stdSimplex.map_objEquiv_symm, Category.comp_id]

/-- Evaluation of a face of a loop at a time `t` is the value of the loop at that face and
`t`. -/
theorem loopEval_app_map {k : SimplexCategoryᵒᵖ} (ψ : (SymmetricSpectrum.loopLevel L ℓ).obj k)
    {m : SimplexCategory} (φ : m ⟶ k.unop) (t : (Δ[1] : SSet.{u}).obj (op m)) :
    (loopEval (ℓ := ℓ)).app (op m) ((SymmetricSpectrum.loopLevel L ℓ).map φ.op ψ, t) =
      ψ.1.app (op m) (stdSimplex.objEquiv.symm φ, t) := by
  change ψ.1.app (op m) ((SSet.stdSimplex.map φ).app (op m) (stdSimplex.objEquiv.symm (𝟙 m)), t) = _
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]

/-- The map to the loop object classified by `G`, followed by evaluation, is `G`. -/
theorem whiskerRight_loopLift_loopEval {Y : SSet.{u}} (G : Y ⊗ Δ[1] ⟶ L)
    (hG : Y ◁ (∂Δ[1]).ι ≫ G = toUnit _ ≫ ℓ) : (loopLift G hG ▷ Δ[1]) ≫ loopEval = G := by
  ext k p
  change G.app k ((yonedaEquiv.symm p.1).app k (stdSimplex.objEquiv.symm (𝟙 k.unop)), p.2) =
    G.app k p
  rw [yonedaEquiv_symm_app_objEquiv_symm, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Evaluation of loops sends both ends of the cylinder to the basepoint. -/
theorem whiskerLeft_boundary_loopEval :
    (SymmetricSpectrum.loopLevel L ℓ ◁ (∂Δ[1]).ι) ≫ loopEval = toUnit _ ≫ ℓ := by
  ext k p
  exact congrArg (fun F => F.app k (stdSimplex.objEquiv.symm (𝟙 k.unop), p.2)) p.1.2

/-- Two maps to the loop object with the same evaluation are equal. -/
theorem loopLevel_hom_ext {Y : SSet.{u}} {f g : Y ⟶ SymmetricSpectrum.loopLevel L ℓ}
    (h : (f ▷ Δ[1]) ≫ loopEval = (g ▷ Δ[1]) ≫ loopEval) : f = g := by
  ext k y
  apply Subtype.ext
  ext m p
  induction m using Opposite.rec with | _ m => ?_
  obtain ⟨s, t⟩ := p
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  have hf := loopEval_app_map (f.app k y) φ t
  have hg := loopEval_app_map (g.app k y) φ t
  rw [← NatTrans.naturality_apply f φ.op y] at hf
  rw [← NatTrans.naturality_apply g φ.op y] at hg
  exact hf.symm.trans ((congrArg (fun F => F.app (op m) (Y.map φ.op y, t)) h).trans hg)

end Loop

namespace cocycleSpace

variable {A : Type u} [AddCommGroup A] {n : ℕ}

variable (A n) in
/-- The basepoint of `cocycleSpace A n`: the zero cocycle. -/
def base : 𝟙_ SSet.{u} ⟶ cocycleSpace A n := lift 0 coboundary_zero

/-- The constant map at the basepoint of `cocycleSpace A n` classifies the zero cocycle. -/
theorem toUnit_base (X : SSet.{u}) : toUnit X ≫ base A n = lift 0 coboundary_zero :=
  hom_ext (by rw [pullCochain_comp, base, pullCochain_lift, pullCochain_lift, pullCochain_zero])

/-- A map from a cylinder to `cocycleSpace A n` sends both ends to the basepoint exactly when its
cocycle vanishes on both ends. -/
theorem whiskerLeft_boundary_comp_eq_iff {Y : SSet.{u}} (G : Y ⊗ Δ[1] ⟶ cocycleSpace A n) :
    Y ◁ (∂Δ[1]).ι ≫ G = toUnit _ ≫ base A n ↔
      pullCochain ι₀ (pullCochain G gen) = 0 ∧ pullCochain ι₁ (pullCochain G gen) = 0 := by
  rw [← pullCochain_whiskerLeft_boundary_eq_zero_iff, toUnit_base]
  refine ⟨fun h => ?_, fun h => hom_ext ?_⟩
  · rw [← pullCochain_comp, h, pullCochain_lift]
  · rw [pullCochain_comp, h, pullCochain_lift]

variable (A n) in
/-- The structure map of the Eilenberg–MacLane spectrum in the cocycle model: the map from the
cylinder on `cocycleSpace A n` to `cocycleSpace A (n + 1)` that classifies the coboundary of the
cone of the tautological cocycle. -/
def σ : cocycleSpace A n ⊗ Δ[1] ⟶ cocycleSpace A (n + 1) :=
  lift (coboundary (coneCochain gen)) (coboundary_coboundary _)

/-- The cocycle of the structure map: the coboundary of the cone of the tautological cocycle. -/
theorem pullCochain_σ : pullCochain (σ A n) gen = coboundary (coneCochain gen) :=
  pullCochain_lift _ _

/-- The structure map sends both ends of the cylinder to the basepoint. -/
theorem whiskerLeft_boundary_σ :
    cocycleSpace A n ◁ (∂Δ[1]).ι ≫ σ A n = toUnit _ ≫ base A (n + 1) :=
  (whiskerLeft_boundary_comp_eq_iff _).2
    ⟨by rw [pullCochain_σ, ← coboundary_pullCochain, pullCochain_ι₀_coneCochain, coboundary_zero],
      by rw [pullCochain_σ, ← coboundary_pullCochain, pullCochain_ι₁_coneCochain, coboundary_gen]⟩

/-- The structure map sends the cylinder on the basepoint to the basepoint. -/
theorem base_whiskerRight_σ : (base A n ▷ Δ[1]) ≫ σ A n = toUnit _ ≫ base A (n + 1) := by
  rw [toUnit_base]
  refine hom_ext ?_
  rw [pullCochain_comp, pullCochain_σ, pullCochain_lift, ← coboundary_pullCochain,
    pullCochain_whiskerRight_coneCochain, base, pullCochain_lift, coneCochain_zero, coboundary_zero]

variable (A n) in
/-- The loop object of `cocycleSpace A (n + 1)` at the zero cocycle. -/
abbrev loop : SSet.{u} := SymmetricSpectrum.loopLevel (cocycleSpace A (n + 1)) (base A (n + 1))

variable (A n) in
/-- The adjoint of the structure map `σ`: the map from `cocycleSpace A n` to the loop object of
`cocycleSpace A (n + 1)`. -/
def adjoint : cocycleSpace A n ⟶ loop A n := loopLift (σ A n) whiskerLeft_boundary_σ

/-- The integral along the cylinder of the cocycle of the evaluation map is a cocycle. -/
theorem coboundary_prismCochain_loopEval :
    coboundary (prismCochain (pullCochain (loopEval (ℓ := base A (n + 1))) gen)) = 0 := by
  obtain ⟨h₀, h₁⟩ := (whiskerLeft_boundary_comp_eq_iff _).1
    (whiskerLeft_boundary_loopEval (ℓ := base A (n + 1)))
  rw [coboundary_prismCochain, h₀, h₁, coboundary_pullCochain_gen, prismCochain_zero]
  simp

variable (A n) in
/-- Integration of loops: the map from the loop object of `cocycleSpace A (n + 1)` to
`cocycleSpace A n` that classifies the integral along the cylinder of the cocycle of the
evaluation map. -/
def integrate : loop A n ⟶ cocycleSpace A n :=
  lift (prismCochain (pullCochain loopEval gen)) coboundary_prismCochain_loopEval

/-- Integration of loops is a left inverse of the adjoint of the structure map. -/
theorem adjoint_integrate : adjoint A n ≫ integrate A n = 𝟙 _ := by
  refine hom_ext ?_
  rw [pullCochain_comp, integrate, pullCochain_lift, ← prismCochain_pullCochain,
    ← pullCochain_comp, adjoint, whiskerRight_loopLift_loopEval, pullCochain_σ,
    prismCochain_coboundary_coneCochain, pullCochain_id]

variable (A n) in
/-- The cochain of the cylinder on the loop object whose coboundary is the cocycle of the
evaluation map: the integral of that cocycle pulled back along the deformation of the cylinder
onto its end `0`. -/
def fillCochain : (loop A n ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → A :=
  prismCochain (pullCochain (cylMin (loop A n)) (pullCochain loopEval gen))

/-- The coboundary of `fillCochain` is the cocycle of the evaluation map. -/
theorem coboundary_fillCochain :
    coboundary (fillCochain A n) = pullCochain loopEval gen := by
  obtain ⟨h₀, -⟩ := (whiskerLeft_boundary_comp_eq_iff _).1
    (whiskerLeft_boundary_loopEval (ℓ := base A (n + 1)))
  rw [fillCochain, coboundary_prismCochain, ← pullCochain_comp ι₁ (cylMin _),
    ← pullCochain_comp ι₀ (cylMin _), ι₁_cylMin, ι₀_cylMin, pullCochain_comp (fst _ _) ι₀, h₀,
    pullCochain_zero, coboundary_pullCochain, coboundary_pullCochain_gen, pullCochain_zero,
    prismCochain_zero, pullCochain_id]
  rw [sub_zero, sub_zero]

/-- `fillCochain` vanishes on the end `0`. -/
theorem pullCochain_ι₀_fillCochain : pullCochain ι₀ (fillCochain A n) = 0 := by
  obtain ⟨h₀, -⟩ := (whiskerLeft_boundary_comp_eq_iff _).1
    (whiskerLeft_boundary_loopEval (ℓ := base A (n + 1)))
  rw [fillCochain, ← prismCochain_pullCochain, ← pullCochain_comp, ι₀_whiskerRight_cylMin,
    pullCochain_comp, h₀, pullCochain_zero, prismCochain_zero]

/-- On the end `1`, `fillCochain` is the integral of the cocycle of the evaluation map. -/
theorem pullCochain_ι₁_fillCochain :
    pullCochain ι₁ (fillCochain A n) = prismCochain (pullCochain loopEval gen) := by
  rw [fillCochain, ← prismCochain_pullCochain, ← pullCochain_comp, ι₁_whiskerRight_cylMin,
    pullCochain_id]

variable (A n) in
/-- The map from the cylinder on the cylinder on the loop object that classifies the coboundary
of the cochain equal to `fillCochain` over the end `1` of the inner cylinder and to the cone of
the integral elsewhere. -/
def homotopyEval : (loop A n ⊗ Δ[1]) ⊗ Δ[1] ⟶ cocycleSpace A (n + 1) :=
  lift (coboundary (mixCochain (fillCochain A n)
    (coneCochain (prismCochain (pullCochain loopEval gen))))) (coboundary_coboundary _)

/-- `homotopyEval` sends both ends of the outer cylinder to the basepoint. -/
theorem whiskerLeft_boundary_homotopyEval :
    (loop A n ⊗ Δ[1]) ◁ (∂Δ[1]).ι ≫ homotopyEval A n = toUnit _ ≫ base A (n + 1) :=
  (whiskerLeft_boundary_comp_eq_iff _).2
    ⟨by rw [homotopyEval, pullCochain_lift, ← coboundary_pullCochain,
        pullCochain_ι₀_mixCochain _ _ pullCochain_ι₀_fillCochain (pullCochain_ι₀_coneCochain _),
        coboundary_zero],
      by rw [homotopyEval, pullCochain_lift, ← coboundary_pullCochain,
        pullCochain_ι₁_mixCochain _ _ _ pullCochain_ι₁_fillCochain (pullCochain_ι₁_coneCochain _),
        coboundary_pullCochain, coboundary_prismCochain_loopEval, pullCochain_zero]⟩

variable (A n) in
/-- The homotopy on the loop object from `integrate ≫ adjoint` to the identity. -/
def homotopy : loop A n ⊗ Δ[1] ⟶ loop A n :=
  loopLift (homotopyEval A n) whiskerLeft_boundary_homotopyEval

/-- The homotopy ends at the identity of the loop object. -/
theorem ι₁_homotopy : ι₁ ≫ homotopy A n = 𝟙 _ := by
  refine loopLevel_hom_ext ?_
  rw [comp_whiskerRight, Category.assoc, homotopy, whiskerRight_loopLift_loopEval,
    id_whiskerRight, Category.id_comp]
  refine hom_ext ?_
  rw [pullCochain_comp, homotopyEval, pullCochain_lift, ← coboundary_pullCochain,
    pullCochain_ι₁_whiskerRight_mixCochain, coboundary_fillCochain]

/-- The homotopy starts at integration of loops followed by the adjoint of the structure map. -/
theorem ι₀_homotopy : ι₀ ≫ homotopy A n = integrate A n ≫ adjoint A n := by
  refine loopLevel_hom_ext ?_
  rw [comp_whiskerRight, Category.assoc, homotopy, whiskerRight_loopLift_loopEval,
    comp_whiskerRight, Category.assoc, adjoint, whiskerRight_loopLift_loopEval]
  refine hom_ext ?_
  rw [pullCochain_comp, homotopyEval, pullCochain_lift, ← coboundary_pullCochain,
    pullCochain_ι₀_whiskerRight_mixCochain, pullCochain_comp, pullCochain_σ,
    ← coboundary_pullCochain, pullCochain_whiskerRight_coneCochain, integrate, pullCochain_lift]

variable (A n) in
/-- The adjoint of the structure map is a homotopy equivalence, with homotopy inverse the
integration of loops; so it is a weak equivalence. -/
theorem isWeakEquivalence_adjoint : IsWeakEquivalence (adjoint A n) :=
  isWeakEquivalence_of_simplicialHomotopyEquiv (adjoint A n) (integrate A n)
    (RelativeMorphism.Homotopy.ofEq (by rw [adjoint_integrate]))
    { h := homotopy A n
      h₀ := ι₀_homotopy
      h₁ := ι₁_homotopy
      rel := by ext k x; exact x.1.2.elim }

variable (A n) in
/-- `cocycleSpace A n` is a Kan complex, as a simplicial abelian group. -/
theorem kanComplex : KanComplex (cocycleSpace A n) :=
  kanComplex_of_addCommGroup _ fun θ x y => map_add θ x y

end cocycleSpace

end SSet
