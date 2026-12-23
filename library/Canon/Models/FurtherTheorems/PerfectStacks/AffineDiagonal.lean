import Canon.DerivedGeometry.DiscreteAlgebras.Sanity
import Canon.DerivedGeometry.MappingStack.Sanity
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.DiscreteFibreProduct
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteFibreProduct
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ConstantAlgebras
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Models.FurtherTheorems.PerfectStacks.AffineCriterion

/-!
# The diagonal of a flat affine scheme

Let `S` be a flat algebra over a ring `k` that contains the rational numbers, and `D` its tensor
square.  The square of `Spec S` is then the spectrum of `D`, and its diagonal is the product
`D ⟶ S`.  So direct images under the diagonal are read off from `S` as a module over `D`.

## Main results

* `exists_diagonal_edge`: points at which the sheaves on `Spec S` and on its square are the modules
  over `S` and over `D`, and an edge over the product from the second to the diagonal of the first.
* `perfectDirectImages_toPoint_spec_iff`: the direct images of perfect complexes to `Spec k` are
  perfect exactly when `S` is compact over `k`.
* `perfectDirectImages_diagonal_spec_iff`: those under the diagonal are perfect exactly when `S` is
  compact over `D`.
* `isSmoothProper_spec_iff`: so `Spec S` is smooth and proper exactly when `S` is compact over both.
-/

universe w w' v u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.FurtherTheory FurtherTheory
  FurtherTheory.QCAffine Triangulated.CompactThick

noncomputable section

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k]

/-- The nerve of a functor on edges. -/
theorem nerveMap_app_edgeMk {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) {A B : C}
    (f : A ⟶ B) : (nerveMap F).app (op ⦋1⦌) (nerve.edgeMk f).edge = (nerve.edgeMk (F.map f)).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- In a left fibration a lift of a map with a retraction has a retraction. -/
theorem exists_lift_retraction {X B : SSet.{u}} {p : X ⟶ B} (hp : SSet.leftFibrations p)
    {x y : X _⦋0⦌} (γ : SSet.Edge x y) {b b' : B _⦋0⦌} {e : SSet.Edge b b'} {m : SSet.Edge b' b}
    (t : SSet.Edge.CompStruct e m (SSet.Edge.id b)) (hγ : p.app _ γ.edge = e.edge) :
    ∃ δ : SSet.Edge y x, p.app _ δ.edge = m.edge := by
  have hb : p.app _ x = b := by rw [← γ.src_eq, δ_naturality_apply, hγ, e.src_eq]
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle γ.edge (X.σ 0 x) t.simplex
    (γ.src_eq.trans (δ_comp_σ_succ_apply (i := (0 : Fin 1)) x).symm) (t.d₂.trans hγ.symm)
    (t.d₁.trans ((congrArg (B.σ 0) hb.symm).trans (σ_naturality_apply p 0 x).symm))
  exact ⟨SSet.Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans γ.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) x))),
    (δ_naturality_apply p 0 τ).trans ((congrArg _ hτ).trans t.d₀)⟩

/-- The components of a natural equivalence are invertible. -/
theorem isInvertibleEdge_componentEdge {K B : SSet.{u}} [Quasicategory B] {H : K ⊗ Δ[1] ⟶ B}
    {f g : K ⟶ B} (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (hH : IsInvertibleTransformation H)
    (x : K _⦋0⦌) : InfinityCat.IsInvertibleEdge (componentEdge H h₀ h₁ x) :=
  isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) (component_eq_app_σ H x) (hH _)

section Pairs

variable (X : Prestack k)

/-- The points of the square of `X` are the pairs of points over one algebra. -/
theorem isPullback_square : IsPullback (Hom.points (fibreProduct.fst (toPoint X) (toPoint X)))
    (Hom.points (fibreProduct.snd (toPoint X) (toPoint X))) X.proj X.proj :=
  fibreProduct.isPullback_of_discrete isDiscreteLeftFibration_point (toPoint X) (toPoint X)

variable {X} {n : SimplexCategoryᵒᵖ}

/-- Two points over one algebra form a point of the square. -/
theorem exists_pair {a b : X.points.obj n} (h : X.proj.app _ a = X.proj.app _ b) :
    ∃ w : (fibreProduct (toPoint X) (toPoint X)).points.obj n,
      (Hom.points (fibreProduct.fst (toPoint X) (toPoint X))).app _ w = a ∧
        (Hom.points (fibreProduct.snd (toPoint X) (toPoint X))).app _ w = b :=
  Limits.Types.exists_of_isPullback
    ((isPullback_square X).map ((CategoryTheory.evaluation _ _).obj n)) a b h

/-- A point of the square is determined by its two points. -/
theorem pair_ext {w w' : (fibreProduct (toPoint X) (toPoint X)).points.obj n}
    (h₁ : (Hom.points (fibreProduct.fst (toPoint X) (toPoint X))).app _ w =
      (Hom.points (fibreProduct.fst (toPoint X) (toPoint X))).app _ w')
    (h₂ : (Hom.points (fibreProduct.snd (toPoint X) (toPoint X))).app _ w =
      (Hom.points (fibreProduct.snd (toPoint X) (toPoint X))).app _ w') : w = w' :=
  Limits.Types.ext_of_isPullback
    ((isPullback_square X).map ((CategoryTheory.evaluation _ _).obj n)) h₁ h₂

/-- Two edges over one map form an edge of the square. -/
theorem exists_pair_edge {w w' : (fibreProduct (toPoint X) (toPoint X)).points _⦋0⦌}
    {a b a' b' : X.points _⦋0⦌}
    (hw₁ : (Hom.points (fibreProduct.fst (toPoint X) (toPoint X))).app _ w = a)
    (hw₂ : (Hom.points (fibreProduct.snd (toPoint X) (toPoint X))).app _ w = b)
    (hw₁' : (Hom.points (fibreProduct.fst (toPoint X) (toPoint X))).app _ w' = a')
    (hw₂' : (Hom.points (fibreProduct.snd (toPoint X) (toPoint X))).app _ w' = b')
    (e : SSet.Edge a a') (f : SSet.Edge b b') (h : X.proj.app _ e.edge = X.proj.app _ f.edge) :
    ∃ g : SSet.Edge w w', (fibreProduct (toPoint X) (toPoint X)).proj.app _ g.edge =
      X.proj.app _ e.edge := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_pair h
  refine ⟨SSet.Edge.mk g
    (pair_ext ((δ_naturality_apply _ 1 g).trans ((congrArg _ hg₁).trans (e.src_eq.trans hw₁.symm)))
      ((δ_naturality_apply _ 1 g).trans ((congrArg _ hg₂).trans (f.src_eq.trans hw₂.symm))))
    (pair_ext ((δ_naturality_apply _ 0 g).trans ((congrArg _ hg₁).trans (e.tgt_eq.trans hw₁'.symm)))
      ((δ_naturality_apply _ 0 g).trans ((congrArg _ hg₂).trans (f.tgt_eq.trans hw₂'.symm)))), ?_⟩
  exact (congrArg (fun φ => φ.app (op ⦋1⦌) g)
    (Hom.points_proj (fibreProduct.fst (toPoint X) (toPoint X))).symm).trans
      (congrArg (X.proj.app _) hg₁)

end Pairs

/-- **The diagonal of a flat affine scheme** `X` over `S` lies over the product `μ : D ⟶ S` of the
tensor square `D` of `S`. -/
theorem exists_diagonal_edge [Algebra ℚ k] {X : Prestack k} {S D : CommAlgCat.{u} k}
    {v : X.points _⦋0⦌} (hv : IsStronglyInitial v)
    (hvS : X.proj.app _ v = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm S))
    (hS : Module.Flat k S) {i j : S ⟶ D} (hD : IsPushout (structureMap S) (structureMap S) i j)
    {μ : D ⟶ S} (hi : i ≫ μ = 𝟙 S) (hj : j ≫ μ = 𝟙 S) :
    ∃ (x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌)
      (w : (simplicialPointsOf (fibreProduct (toPoint X) (toPoint X)) : SSet.{u + 1}) _⦋0⦌),
      IsEquivalence (qcEvaluation X x) ∧
      (simplicialPointsOf.algebra X).app _ x = nerveEquiv.symm ((constAlgebras k).obj S) ∧
      IsEquivalence (qcEvaluation _ w) ∧
      (simplicialPointsOf.algebra _).app _ w = nerveEquiv.symm ((constAlgebras k).obj D) ∧
      ∃ ε : SSet.Edge w ((simplicialPointsMap (diagonalOverGround X)).app _ x),
        (simplicialPointsOf.algebra _).app _ ε.edge =
          (nerve.edgeMk ((constAlgebras k).map μ)).edge := by
  have := animatedAlgebras.quasicategory k
  let W := fibreProduct (toPoint X) (toPoint X)
  let p₁ := Hom.points (fibreProduct.fst (toPoint X) (toPoint X))
  let p₂ := Hom.points (fibreProduct.snd (toPoint X) (toPoint X))
  have hX : SSet.leftFibrations X.proj := X.property
  have hW : SSet.leftFibrations W.proj := W.property
  have := hX.innerFibration
  have : Quasicategory X.points := quasicategory_of_innerFibration X.proj
  -- lift the two maps of algebras
  obtain ⟨a, ha, ha'⟩ := SSet.leftFibrations.exists_lift_edge hX v (ofAlgebraEdge k i).edge
    ((ofAlgebraEdge k i).src_eq.trans hvS.symm)
  obtain ⟨b, hb, hb'⟩ := SSet.leftFibrations.exists_lift_edge hX v (ofAlgebraEdge k j).edge
    ((ofAlgebraEdge k j).src_eq.trans hvS.symm)
  let α : SSet.Edge v (X.points.δ 0 a) := SSet.Edge.mk a ha rfl
  let β : SSet.Edge v (X.points.δ 0 b) := SSet.Edge.mk b hb rfl
  -- the point of the square over the pushout is initial
  have hαβ : X.proj.app _ (X.points.δ 0 a) = X.proj.app _ (X.points.δ 0 b) := by
    rw [δ_naturality_apply, δ_naturality_apply, ha', hb']
    exact (ofAlgebraEdge k i).tgt_eq.trans (ofAlgebraEdge k j).tgt_eq.symm
  obtain ⟨z, hz₁, hz₂⟩ := exists_pair hαβ
  have hz : IsStronglyInitial z := by
    let I := (isPullback_square X).isoPullback
    have hI₁ : (Limits.pullback.fst X.proj X.proj).app _ (I.hom.app _ z) = X.points.δ 0 a :=
      (congrArg (fun f : W.points ⟶ X.points => f.app (op ⦋0⦌) z)
        (isPullback_square X).isoPullback_hom_fst).trans hz₁
    have hI₂ : (Limits.pullback.snd X.proj X.proj).app _ (I.hom.app _ z) = X.points.δ 0 b :=
      (congrArg (fun f : W.points ⟶ X.points => f.app (op ⦋0⦌) z)
        (isPullback_square X).isoPullback_hom_snd).trans hz₂
    refine (isStronglyInitial_app_iff_of_isIso I.hom z).1 ?_
    let σ := (ofAlgebraEdge k (structureMap S)).ofEq (congrArg _ (ComposableArrows.ext₀ rfl))
      hvS.symm
    refine (exists_isStronglyInitial_pullback_ofAlgebra
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
      (p := 𝟙 (animatedAlgebras k)) (MorphismProperty.id_mem leftHornInclusions.rlp _) hX hX
      (isStronglyInitial_ofAlgebraFunctor_ground k) hv hv hD (RingHom.flat_algebraMap_iff.2 hS)
      σ rfl σ rfl).2 _ ?_ (α.ofEq rfl hI₁.symm) (β.ofEq rfl hI₂.symm) ?_ ?_
    · refine (congrArg (X.proj.app _) hI₁).trans ?_
      rw [δ_naturality_apply, ha']
      exact (ofAlgebraEdge k i).tgt_eq
    · exact congrArg ((animatedAlgebras.piZero k).app _) ha'
    · exact congrArg ((animatedAlgebras.piZero k).app _) hb'
  -- pass to constant simplicial algebras
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_ofAlgebraFunctor_const k
  obtain ⟨x₁, ε, hx₁, hx₁p, hε⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible hX
    hv hvS (componentEdge H h₀ h₁ (nerveEquiv.symm S))
    (isInvertibleEdge_componentEdge h₀ h₁ hH _).nonempty_invStruct
  obtain ⟨y₁, γ₁, hγ₁, e₁, he₁, he₁'⟩ := hX.exists_lift_along_homotopy H hH (nerve.edgeMk i) ε
    (hε.trans (component_eq_app_σ H (nerveEquiv.symm S)).symm) α
    (ha'.trans (congrArg (fun f => f.app (op ⦋1⦌) (nerve.edgeMk i).edge) h₀).symm)
  obtain ⟨y₂, γ₂, hγ₂, e₂, he₂, he₂'⟩ := hX.exists_lift_along_homotopy H hH (nerve.edgeMk j) ε
    (hε.trans (component_eq_app_σ H (nerveEquiv.symm S)).symm) β
    (hb'.trans (congrArg (fun f => f.app (op ⦋1⦌) (nerve.edgeMk j).edge) h₀).symm)
  -- the point over the constant simplicial algebra
  let G := animatedAlgebras.ofSimplicialAlgebraFunctor k
  have hG : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B), (ι₁ ≫ H).app _ (nerve.edgeMk f).edge =
      ((nerve.edgeMk ((constAlgebras k).map f)).map G).edge := fun f =>
    (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk f).edge) h₁).trans
      (congrArg (G.app _) (nerveMap_app_edgeMk (constAlgebras k) f))
  have hy₁ : X.proj.app _ y₁ = G.app (op ⦋0⦌) (nerveEquiv.symm ((constAlgebras k).obj D)) := by
    rw [← γ₁.tgt_eq, δ_naturality_apply, hγ₁, hG]
    exact SSet.Edge.tgt_eq _
  have hy₂ : X.proj.app _ y₂ = G.app (op ⦋0⦌) (nerveEquiv.symm ((constAlgebras k).obj D)) := by
    rw [← γ₂.tgt_eq, δ_naturality_apply, hγ₂, hG]
    exact SSet.Edge.tgt_eq _
  obtain ⟨w₁, hw₁, hw₂⟩ := exists_pair (hy₁.trans hy₂.symm)
  obtain ⟨ζ, hζ⟩ := exists_pair_edge hz₁ hz₂ hw₁ hw₂ e₁ e₂ (he₁'.trans he₂'.symm)
  have hwp : W.proj.app _ w₁ = G.app (op ⦋0⦌) (nerveEquiv.symm ((constAlgebras k).obj D)) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) w₁)
      (Hom.points_proj (fibreProduct.fst (toPoint X) (toPoint X))).symm).trans
        ((congrArg (X.proj.app _) hw₁).trans hy₁)
  have hw₀ : IsStronglyInitial w₁ := by
    have := hW.innerFibration
    have : Quasicategory W.points := quasicategory_of_innerFibration W.proj
    have hinv : (animatedAlgebras k).IsInvertibleEdge (W.proj.app _ ζ.edge) := by
      rw [hζ, he₁']
      exact (isInvertibleEdge_iff_edge _).1 (hH _)
    obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge ζ).2
      (hW.isInvertibleEdge_of_map hinv)).nonempty_invStruct
    exact hz.of_invStruct I
  have hx₁' : X.proj.app _ x₁ = G.app (op ⦋0⦌) (nerveEquiv.symm ((constAlgebras k).obj S)) :=
    hx₁p.trans (congrArg (G.app _) (ComposableArrows.ext₀ rfl))
  let x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌ := ⟨(x₁, nerveEquiv.symm _), hx₁'⟩
  let w : (simplicialPointsOf W : SSet.{u + 1}) _⦋0⦌ := ⟨(w₁, nerveEquiv.symm _), hwp⟩
  refine ⟨x, w, isEquivalence_qcEvaluation_of_isStronglyInitial_point
    (isLocalizationAt_ofSimplicialAlgebraFunctor k) _ x hx₁, rfl,
    isEquivalence_qcEvaluation_of_isStronglyInitial_point
    (isLocalizationAt_ofSimplicialAlgebraFunctor k) _ w hw₀, rfl, ?_⟩
  -- the edge to the diagonal
  let n := nerve.edgeMk ((constAlgebras k).map μ)
  have ht : ∀ {i' : S ⟶ D}, i' ≫ μ = 𝟙 S → Nonempty (SSet.Edge.CompStruct
      ((nerve.edgeMk ((constAlgebras k).map i')).map G) (n.map G)
      (SSet.Edge.id (G.app (op ⦋0⦌) (nerveEquiv.symm ((constAlgebras k).obj S))))) := by
    intro i' h
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff ((constAlgebras k).map i')
      ((constAlgebras k).map μ) (𝟙 _)).2 (((constAlgebras k).map_comp _ _).symm.trans
        ((congrArg _ h).trans ((constAlgebras k).map_id S)))
    have h₂ : (nerve.edgeMk (𝟙 ((constAlgebras k).obj S))).map G = SSet.Edge.id _ :=
      (congrArg (SSet.Edge.map · G) (nerve.edgeMk_id _)).trans (SSet.Edge.map_id _ G)
    exact ⟨h₂ ▸ t.map G⟩
  obtain ⟨m₁, hm₁⟩ := exists_lift_retraction hX γ₁ (ht hi).some (hγ₁.trans (hG i))
  obtain ⟨m₂, hm₂⟩ := exists_lift_retraction hX γ₂ (ht hj).some (hγ₂.trans (hG j))
  let d := (Hom.points (diagonalOverGround X)).app _ x₁
  have hd₁ : p₁.app _ d = x₁ := congrArg (fun φ : X.points ⟶ X.points => φ.app (op ⦋0⦌) x₁)
    (MappingStackSanity.diagonal_fst (X := X)).1
  have hd₂ : p₂.app _ d = x₁ := congrArg (fun φ : X.points ⟶ X.points => φ.app (op ⦋0⦌) x₁)
    (MappingStackSanity.diagonal_fst (X := X)).2
  obtain ⟨m, hm⟩ := exists_pair_edge hw₁ hw₂ hd₁ hd₂ m₁ m₂ (hm₁.trans hm₂.symm)
  exact ⟨SSet.Edge.mk ⟨(m.edge, n.edge), hm.trans hm₁⟩
    (Subtype.ext (Prod.ext m.src_eq n.src_eq)) (Subtype.ext (Prod.ext m.tgt_eq n.tgt_eq)), rfl⟩

section Spec

/-- The discrete animated algebra of an ordinary algebra. -/
theorem ofAlgebraFunctor_app (S : CommAlgCat.{u} k) :
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm S) =
      animatedAlgebras.ofAlgebra S :=
  Subtype.ext ((congrArg (fun v => ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) v).1)
    (ComposableArrows.ext₀ rfl)).trans (DiscreteAlgebrasSanity.ofAlgebraFunctor_vertex k S))

variable (S : Type u) [CommRing S] [Algebra k S]

/-- Sheaves on the spectrum of an ordinary algebra are its modules, by evaluation at a point. -/
theorem exists_affinePoint :
    ∃ x : (simplicialPointsOf (Spec (animatedAlgebras.ofAlgebra (k := k) S)) : SSet.{u + 1}) _⦋0⦌,
      IsEquivalence (qcEvaluation _ x) ∧ (simplicialPointsOf.algebra _).app _ x =
        nerveEquiv.symm ((constAlgebras k).obj (CommAlgCat.of k S)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_ofAlgebraFunctor_const k
  obtain ⟨x₁, -, hx₁, hx₁p, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible
    (Spec (animatedAlgebras.ofAlgebra (k := k) S)).property
    (AffineOpenPoints.isStronglyInitial_identityPoint _) ((Spec.proj_identityPoint _).trans
      (ofAlgebraFunctor_app (CommAlgCat.of k S)).symm)
    (componentEdge H h₀ h₁ (nerveEquiv.symm (CommAlgCat.of k S)))
    (isInvertibleEdge_componentEdge h₀ h₁ hH _).nonempty_invStruct
  exact ⟨⟨(x₁, nerveEquiv.symm _), hx₁p.trans
    (congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))⟩,
    isEquivalence_qcEvaluation_of_isStronglyInitial_point
      (isLocalizationAt_ofSimplicialAlgebraFunctor k) _ _ hx₁, rfl⟩

/-- The restriction of `S` along its structure map is the module `S` over `k`, so the one is compact
when the other is. -/
theorem factorsFiniteSums_structureMap_iff [HasDerivedCategory.{w} (ModuleCat.{u} k)] :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} k))
        (restricted (structureMap (CommAlgCat.of k S))) ↔
      factorsFiniteSums.{u} _
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of k S)) := by
  let M := (ModuleCat.restrictScalars (structureMap (CommAlgCat.of k S)).hom.toRingHom).obj
    (ModuleCat.of S S)
  let e : S ≃ₗ[k] M :=
    { AddEquiv.refl S with
      map_smul' := fun c s => Algebra.smul_def c s }
  exact ((factorsFiniteSums.{u} _).prop_iff_of_iso
    ((DerivedCategory.singleFunctor _ 0).mapIso e.toModuleIso)).symm

/-- **Proper affine schemes.**  Over every commutative ring `k` the sections of perfect complexes on
`Spec S` are perfect exactly when `S` is compact in the derived category of `k`. -/
theorem perfectDirectImages_toPoint_spec_iff [HasDerivedCategory.{w} (ModuleCat.{u} k)] :
    PerfectDirectImages (toPoint (Spec (animatedAlgebras.ofAlgebra (k := k) S))) ↔
      factorsFiniteSums.{u} _
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of k S)) := by
  obtain ⟨x, hX, hx⟩ := exists_affinePoint (k := k) S
  exact (perfectDirectImages_toPoint_iff hX hx).trans (factorsFiniteSums_structureMap_iff S)

section Flat

variable {S} [Algebra ℚ k] [Module.Flat k S] {D : CommAlgCat.{u} k} {i j : CommAlgCat.of k S ⟶ D}
  (hD : IsPushout (structureMap (CommAlgCat.of k S)) (structureMap (CommAlgCat.of k S)) i j)
  {μ : D ⟶ CommAlgCat.of k S} (hi : i ≫ μ = 𝟙 _) (hj : j ≫ μ = 𝟙 _)
  [HasDerivedCategory.{w'} (ModuleCat.{u} D)]

include hD hi hj

/-- The direct images of perfect complexes under the diagonal of `Spec S` are perfect exactly when
`S` is compact in the derived category of its tensor square. -/
theorem perfectDirectImages_diagonal_spec_iff :
    PerfectDirectImages (diagonalOverGround (Spec (animatedAlgebras.ofAlgebra (k := k) S))) ↔
      factorsFiniteSums.{u} _ (restricted μ) := by
  obtain ⟨x, w, hX, hx, hW, hw, ε, hε⟩ := exists_diagonal_edge
    (AffineOpenPoints.isStronglyInitial_identityPoint (animatedAlgebras.ofAlgebra (k := k) S))
    ((Spec.proj_identityPoint _).trans (ofAlgebraFunctor_app (CommAlgCat.of k S)).symm)
    ‹_› hD hi hj
  exact perfectDirectImages_iff hX hx hW hw ε hε

/-- **Smooth and proper affine schemes.**  The spectrum of a flat algebra is smooth and proper
exactly when the algebra is compact in the derived categories of its tensor square and of `k`. -/
theorem isSmoothProper_spec_iff [HasDerivedCategory.{w} (ModuleCat.{u} k)] :
    IsSmoothProper (Spec (animatedAlgebras.ofAlgebra (k := k) S)) ↔
      factorsFiniteSums.{u} _ (restricted μ) ∧
        factorsFiniteSums.{u} _
          ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of k S)) := by
  obtain ⟨x, w, hX, hx, hW, hw, ε, hε⟩ := exists_diagonal_edge
    (AffineOpenPoints.isStronglyInitial_identityPoint (animatedAlgebras.ofAlgebra (k := k) S))
    ((Spec.proj_identityPoint _).trans (ofAlgebraFunctor_app (CommAlgCat.of k S)).symm)
    ‹_› hD hi hj
  exact (isSmoothProper_iff hX hx hW hw ε hε).trans
    (and_congr_right' (factorsFiniteSums_structureMap_iff S))

end Flat

end Spec

end FurtherTheorems.PerfectStacks

end
