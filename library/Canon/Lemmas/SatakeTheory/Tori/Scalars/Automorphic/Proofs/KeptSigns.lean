import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptChains
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.StepChanges
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.SignKept
import Canon.Lemmas.LanglandsTheory.Sections.OperationTransport
import Canon.Lemmas.SatakeTheory.PowerFamily.Sections
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.CartesianLifts

/-!
# Signs at a colour along paths of operations

Along a path of points over a map of operations that carries a Hecke input to a Hecke input the
change of sign at the one is that at the other, also backwards where objects correspond.

## Main results

* `SatakeTheory.exists_colourSign_start`, `SatakeTheory.exists_colourSign_end`
-/

universe u v

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.Sections LanglandsSpectral
  LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

namespace SatakeTheory

/-- A simplex on the edge from the start to the end of the interval. -/
theorem yonedaEquiv_symm_app_verticalEdge {K : SSet.{u}} (x : K _⦋1⦌) :
    (SSet.yonedaEquiv.symm x).app _ verticalEdge.{u} = x := by
  rw [show verticalEdge.{u} = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) by decide]
  exact SSet.yonedaEquiv.apply_symm_apply x

/-- A degenerate edge of a nerve is an identity. -/
theorem σ_zero_eq_mk₁ {C : Type u} [Category.{v} C] (x : (nerve C) _⦋0⦌) :
    (nerve C).σ 0 x = ComposableArrows.mk₁ (𝟙 (nerveEquiv x)) :=
  (congrArg ((nerve C).σ 0) (show x = ComposableArrows.mk₀ (nerveEquiv x) from
    ComposableArrows.ext₀ rfl)).trans (nerve.σ₀_mk₀_eq _)

/-- The edge of a map of operations is constant at the ends of the interval. -/
theorem operationEdge_app_ι {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {ρ ρ' : Operation π}
    (f : ρ ⟶ ρ') {K : SSet.{u}} (e : K _⦋1⦌) :
    (operationEdge f).app _ ((ι₀.app (op ⦋1⦌) e).2) = ComposableArrows.mk₁ (𝟙 ρ) ∧
      (operationEdge f).app _ ((ι₁.app (op ⦋1⦌) e).2) = ComposableArrows.mk₁ (𝟙 ρ') := by
  constructor
  · refine (σ_naturality_apply (operationEdge f) 0 (stdSimplex.obj₀Equiv.symm 0)).trans ?_
    rw [yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq]
    exact nerve.σ₀_mk₀_eq _
  · refine (σ_naturality_apply (operationEdge f) 0 (stdSimplex.obj₀Equiv.symm 1)).trans ?_
    rw [yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
    exact nerve.σ₀_mk₀_eq _

section MapsOver

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}

/-- An arrow over a pair of arrows the second of which is an identity. -/
theorem isMapOver_of_eq {a b : C} {φ : a ⟶ b} {F : ComposableArrows B 1}
    {G : ComposableArrows (CommAlgCat.{u} k) 1} (h : ComposableArrows.mk₁ φ ⋙ p = F.prod' G)
    {ρ σ : B} {f : ρ ⟶ σ} (hF : F = ComposableArrows.mk₁ f) {R : CommAlgCat.{u} k}
    (hG : G = ComposableArrows.mk₁ (𝟙 R)) : IsMapOver p f φ ∧ (p.obj b).2 = R := by
  subst hF hG
  have h₀ : p.obj a = (ρ, R) := Functor.congr_obj h 0
  have h₁ : p.obj b = (σ, R) := Functor.congr_obj h 1
  have e : p.map φ = eqToHom h₀ ≫ Prod.mkHom f (𝟙 R) ≫ eqToHom h₁.symm :=
    Functor.congr_hom h (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
  exact ⟨⟨congrArg Prod.fst h₀, congrArg Prod.fst h₁,
    (congrArg Prod.snd h₀).trans (congrArg Prod.snd h₁).symm,
    e.trans (Prod.ext (by simp) (by simp))⟩, congrArg Prod.snd h₁⟩

variable (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

include hlift hfac in
/-- Where transport is an equivalence a map over a map of operations is a monomorphism for maps over
the identity. -/
theorem eq_of_comp_eq_of_isMapOver {ρ σ : B} {f : ρ ⟶ σ} {a b : C} {φ : a ⟶ b}
    (h : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport p hlift hfac f) (p.obj b).2)).IsEquivalence)
    (hφ : IsMapOver p f φ) {c : C} {x y : c ⟶ a} (hx : IsMapOver p (𝟙 ρ) x)
    (hy : IsMapOver p (𝟙 ρ) y) (hxy : x ≫ φ = y ≫ φ) : x = y := by
  obtain ⟨d, m, hm, hd⟩ := exists_backLift_of_isEquivalence hlift hfac f _ h b hφ.choose_spec.choose
    rfl
  obtain ⟨χ, ⟨hχ, rfl⟩, -⟩ := hd a φ hφ
  have e : x ≫ χ = y ≫ χ := (hd c (x ≫ χ ≫ m) ((hx.comp hφ).congr (Category.id_comp f))).unique
    ⟨(hx.comp hχ).congr (Category.id_comp _), Category.assoc _ _ _⟩
    ⟨(hy.comp hχ).congr (Category.id_comp _), (Category.assoc _ _ _).trans hxy.symm⟩
  obtain ⟨ξ, -, h₁, -⟩ := hχ.exists_inverse hfac
  simpa [h₁] using e =≫ ξ

end MapsOver

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- The pairs of operations and reduced algebras. -/
theorem reducedHeckeChains_app (a : ComposableArrows HeckeOperation.{u} 1)
    (R : (animatedAlgebras k) _⦋1⦌) : (reducedHeckeChains (k := k)).app (op ⦋1⦌) (a, R) =
      a.prod' ((animatedAlgebras.reducedPiZero k).app (op ⦋1⦌) R :
        ComposableArrows (CommAlgCat.{u} k) 1) :=
  whiskerLeft_comp_app _ _ _ _

/-- The chains of a point over a map of operations with constant algebra. -/
theorem isMapOver_of_app {d : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋1⦌}
    {ρ σ : HeckeOperation.{u}} {f : ρ ⟶ σ}
    (hω : (globalOperations χ hχ).app _ d = ComposableArrows.mk₁ f) {R : (DGAlgebra k) _⦋0⦌}
    (hβ : (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ d =
      (DGAlgebra k).σ 0 R) {x y : HeckeChain χ hχ} {φ : x ⟶ y}
    (hφ : (dgPointChains χ hχ).app _ d = ComposableArrows.mk₁ φ) :
    IsMapOver (HeckeChain.toBase χ hχ) f φ ∧ IsReduced ((HeckeChain.toBase χ hχ).obj y).2 := by
  have e := nerveMap_dgPointChains χ hχ d
  rw [hφ, hω, hβ, σ_naturality_apply] at e
  obtain ⟨h₁, h₂⟩ := isMapOver_of_eq (e.trans (reducedHeckeChains_app _ _)) rfl
    ((σ_naturality_apply (animatedAlgebras.reducedPiZero k) 0 _).trans (σ_zero_eq_mk₁ _))
  refine ⟨h₁, ?_⟩
  rw [h₂]
  exact (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

section Path

variable {K : SSet.{u + 1}} {P : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  {ρ ρ' : HeckeOperation.{u}} {f : ρ ⟶ ρ'}
  (hω : P ≫ globalOperations χ hχ = snd _ _ ≫ operationEdge f) {b : K ⟶ DGAlgebra k}
  (hβ : P ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) = fst _ _ ≫ b)
  {e : K _⦋1⦌} (he : K.δ 0 e = K.δ 1 e) (hb : b.app _ e = (DGAlgebra k).σ 0 (b.app _ (K.δ 1 e)))

include hω hβ he hb in
/-- The chains at a loop with constant algebra along a path over a map of operations. -/
theorem exists_chains_of_path : ∃ (x y : HeckeChain χ hχ) (a : x ⟶ x) (φ : x ⟶ y) (d : y ⟶ y),
    (dgPointChains χ hχ).app _ ((ι₀ ≫ P).app _ e) = ComposableArrows.mk₁ a ∧
    (dgPointChains χ hχ).app _ ((ι₁ ≫ P).app _ e) = ComposableArrows.mk₁ d ∧
    IsMapOver (HeckeChain.toBase χ hχ) (𝟙 ρ) a ∧ IsMapOver (HeckeChain.toBase χ hχ) f φ ∧
    IsMapOver (HeckeChain.toBase χ hχ) (𝟙 ρ') d ∧ IsReduced ((HeckeChain.toBase χ hχ).obj y).2 ∧
    a ≫ φ = φ ≫ d := by
  obtain ⟨x, y, a, φ, d, ha, hd, hφ, h⟩ := exists_conjugation (P ≫ dgPointChains χ hχ) he
  have hω' : ∀ z, (globalOperations χ hχ).app (op ⦋1⦌) (P.app _ z) = (operationEdge f).app _ z.2 :=
    fun z => ConcreteCategory.congr_hom (NatTrans.congr_app hω (op ⦋1⦌)) z
  have hβ' : ∀ z, (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
      (P.app (op ⦋1⦌) z) = b.app _ z.1 :=
    fun z => ConcreteCategory.congr_hom (NatTrans.congr_app hβ (op ⦋1⦌)) z
  obtain ⟨h₁, h₂⟩ := isMapOver_of_app ((hω' _).trans (yonedaEquiv_symm_app_verticalEdge _))
    ((hβ' _).trans (σ_naturality_apply b 0 _)) hφ
  exact ⟨x, y, a, φ, d, ha, hd,
    (isMapOver_of_app ((hω' _).trans (operationEdge_app_ι f e).1) ((hβ' _).trans hb) ha).1, h₁,
    (isMapOver_of_app ((hω' _).trans (operationEdge_app_ι f e).2) ((hβ' _).trans hb) hd).1, h₂, h⟩

variable (hρ : ρ.root ∈ Set.range (algebraEmbedding.toFun ρ.tgt))
  (hρ' : ρ'.root ∈ Set.range (algebraEmbedding.toFun ρ'.tgt)) {m m' : ℕ} (hf : Carries f m m')

/-- A change of signs lies over the identity. -/
theorem isMapOver_colourSign {ρ : HeckeOperation.{u}} {c : HeckeChain χ hχ}
    (hc : ((HeckeChain.toBase χ hχ).obj c).1 = ρ) (m : ℕ) :
    IsMapOver (HeckeChain.toBase χ hχ) (𝟙 ρ) (colourSign χ hχ m c) := by
  subst hc
  exact ⟨rfl, rfl, rfl, (toBase_map_colourSign χ hχ m c).trans (Prod.ext (by simp) (by simp))⟩

include hρ hρ' hf in
/-- The change of sign is natural for maps over a map that carries one input to the other. -/
theorem colourSign_naturality_of_isMapOver {x y : HeckeChain χ hχ} {φ : x ⟶ y}
    (h : IsMapOver (HeckeChain.toBase χ hχ) f φ) :
    colourSign χ hχ m x ≫ φ = φ ≫ colourSign χ hχ m' y := by
  obtain ⟨rfl, rfl, _, e⟩ := h
  refine colourSign_naturality χ hχ φ hρ hρ' ?_
  rw [e]
  exact (carries_eqToHom_comp rfl f rfl m m').2 hf

include hω hβ he hb hρ hρ' hf

/-- **Backwards along a path** where objects correspond the change of sign at a colour comes from
that at the colour which the map of operations carries there. -/
theorem exists_colourSign_start (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (h : ObjectsCorrespond χ hχ hG f) {c : HeckeChain χ hχ}
    (hc : (dgPointChains χ hχ).app _ ((ι₁ ≫ P).app _ e) =
      ComposableArrows.mk₁ (colourSign χ hχ m' c)) :
    ∃ c₀, (dgPointChains χ hχ).app _ ((ι₀ ≫ P).app _ e) =
      ComposableArrows.mk₁ (colourSign χ hχ m c₀) := by
  obtain ⟨x, y, a, φ, d, ha, hd, ha', hφ, hd', hr, e⟩ := exists_chains_of_path hω hβ he hb
  obtain rfl : y = c := congrArg (fun t : ComposableArrows (HeckeChain χ hχ) 1 => t.obj 0)
    (hd.symm.trans hc)
  obtain rfl := eq_of_mk₁_eq (hd.symm.trans hc)
  refine ⟨x, ha.trans (congrArg _ ?_)⟩
  exact eq_of_comp_eq_of_isMapOver (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (h _ hr) hφ ha' (isMapOver_colourSign ha'.choose m)
    (e.trans (colourSign_naturality_of_isMapOver hρ hρ' hf hφ).symm)

/-- **Forwards along a path** the change of sign at a colour goes to that at the colour to which the
map of operations carries it. -/
theorem exists_colourSign_end (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {c : HeckeChain χ hχ} (hc : (dgPointChains χ hχ).app _ ((ι₀ ≫ P).app _ e) =
      ComposableArrows.mk₁ (colourSign χ hχ m c)) :
    ∃ c₁, (dgPointChains χ hχ).app _ ((ι₁ ≫ P).app _ e) =
      ComposableArrows.mk₁ (colourSign χ hχ m' c₁) := by
  obtain ⟨x, y, a, φ, d, ha, hd, ha', hφ, hd', hr, e⟩ := exists_chains_of_path hω hβ he hb
  obtain rfl : x = c := congrArg (fun t : ComposableArrows (HeckeChain χ hχ) 1 => t.obj 0)
    (ha.symm.trans hc)
  obtain rfl := eq_of_mk₁_eq (ha.symm.trans hc)
  refine ⟨y, hd.trans (congrArg _ ?_)⟩
  have h := colourSign_naturality_of_isMapOver hρ hρ' hf hφ
  exact (hφ.existsUnique_factor (existsUnique_factor_of_leftFibrations hG)
    ((hφ.comp hd').congr rfl)).unique ⟨hd', rfl⟩
    ⟨isMapOver_colourSign hd'.choose m', h.symm.trans e⟩

end Path

/-- A point over an operation with constant algebra and an endomorphism of a chain is a loop. -/
theorem δ_eq_of_chains {ρ : HeckeOperation.{u}}
    {e : (operationPoints (globalOperations χ hχ) ρ) _⦋1⦌} {R : (DGAlgebra k) _⦋0⦌}
    (hR : (operationPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) ρ).app _ e =
        (DGAlgebra k).σ 0 R) {c : HeckeChain χ hχ} {a : c ⟶ c}
    (hc : (dgPointChains χ hχ).app _ ((pullback.snd _ (globalOperations χ hχ)).app _ e) =
      ComposableArrows.mk₁ a) :
    (operationPoints (globalOperations χ hχ) ρ).δ 0 e =
      (operationPoints (globalOperations χ hχ) ρ).δ 1 e := by
  have key : ∀ {Z : SSet.{u + 1}} (g : dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) ⟶ Z)
      {z : Z _⦋0⦌}, g.app _ ((pullback.snd _ (globalOperations χ hχ)).app _ e) = Z.σ 0 z →
        g.app _ ((dgPointsOver _).δ 0 ((pullback.snd _ (globalOperations χ hχ)).app _ e)) =
          g.app _ ((dgPointsOver _).δ 1 ((pullback.snd _ (globalOperations χ hχ)).app _ e)) :=
    fun g z h => by
      rw [δ_naturality_apply, δ_naturality_apply, h]
      exact (δ_comp_σ_self_apply (i := (0 : Fin 1)) z).trans
        (δ_comp_σ_succ_apply (i := (0 : Fin 1)) z).symm
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
    (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) ?_
  rw [δ_naturality_apply, δ_naturality_apply]
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
    (app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_) (key _ hR)
  · refine Prod.ext (key _ (globalOperations_operationPoints χ hχ e))
      (key (pullback.fst _ _ ≫ globalAutomorphicPoints.toAlgebras χ hχ)
        (z := (toAnimated k).app _ R) ?_)
    rw [pullback.condition]
    exact (congrArg ((toAnimated k).app _) hR).trans (σ_naturality_apply (toAnimated k) 0 R)
  · have h : ∀ i, (dgPointChains χ hχ).app _ ((dgPointsOver _).δ i
        ((pullback.snd _ (globalOperations χ hχ)).app _ e)) =
          (nerve (HeckeChain χ hχ)).δ i (ComposableArrows.mk₁ a) :=
      fun i => (δ_naturality_apply _ i _).trans (congrArg _ hc)
    have h' : (nerve (HeckeChain χ hχ)).δ 0 (ComposableArrows.mk₁ a) =
      (nerve (HeckeChain χ hχ)).δ 1 (ComposableArrows.mk₁ a) := ComposableArrows.ext₀ rfl
    exact (h 0).trans (h'.trans (h 1).symm)

/-- **Back and forth along maps of operations** that carry inputs to inputs the change of sign at a
colour is kept. -/
theorem exists_colourSign_of_paths (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {ρ ρ' ρ'' : HeckeOperation.{u}} {f : ρ' ⟶ ρ} {f' : ρ' ⟶ ρ''} (h : ObjectsCorrespond χ hχ hG f)
    (hρ : ρ.root ∈ Set.range (algebraEmbedding.toFun ρ.tgt))
    (hρ' : ρ'.root ∈ Set.range (algebraEmbedding.toFun ρ'.tgt))
    (hρ'' : ρ''.root ∈ Set.range (algebraEmbedding.toFun ρ''.tgt)) {m m' m'' : ℕ}
    (hf : Carries f m' m) (hf' : Carries f' m' m'')
    {P P' : operationPoints (globalOperations χ hχ) ρ ⊗ Δ[1] ⟶
      dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (hω : P ≫ globalOperations χ hχ = snd _ _ ≫ operationEdge f)
    (hβ : P ≫ pullback.snd _ _ = fst _ _ ≫ operationPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) ρ)
    (h₁ : ι₁ ≫ P = pullback.snd _ _) (hω' : P' ≫ globalOperations χ hχ = snd _ _ ≫ operationEdge f')
    (hβ' : P' ≫ pullback.snd _ _ = fst _ _ ≫ operationPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) ρ)
    (h₀' : ι₀ ≫ P' = ι₀ ≫ P) {e : (operationPoints (globalOperations χ hχ) ρ) _⦋1⦌}
    {R : (DGAlgebra k) _⦋0⦌} (hR : (operationPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) ρ).app _ e =
        (DGAlgebra k).σ 0 R) {c : HeckeChain χ hχ}
    (hc : (dgPointChains χ hχ).app _ ((pullback.snd _ (globalOperations χ hχ)).app _ e) =
      ComposableArrows.mk₁ (colourSign χ hχ m c)) :
    ∃ c₁, (dgPointChains χ hχ).app _ ((ι₁ ≫ P').app _ e) =
      ComposableArrows.mk₁ (colourSign χ hχ m'' c₁) := by
  have he := δ_eq_of_chains hR hc
  have hb : (operationPoints.base (globalOperations χ hχ) (pullback.snd _ _) ρ).app _ e =
      (DGAlgebra k).σ 0 ((operationPoints.base (globalOperations χ hχ) (pullback.snd _ _) ρ).app _
        ((operationPoints (globalOperations χ hχ) ρ).δ 1 e)) := by
    rw [δ_naturality_apply]
    exact eq_σ_δ_of_eq_σ hR
  obtain ⟨c₀, hc₀⟩ := exists_colourSign_start hω hβ he hb hρ' hρ hf hG h (by rw [h₁]; exact hc)
  rw [← h₀'] at hc₀
  exact exists_colourSign_end hω' hβ' he hb hρ' hρ'' hf' hG hc₀

end SatakeTheory

end
