import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.RestrictedDGPoints
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.RestrictedValue
import Canon.SatakeTheory.OperatorChange

/-!
# Universal values of a section restricted to points that satisfy a condition

Let a condition on the points over the images of operations be kept by all edges and reflected along
the image of a map of parts with one output position.  If a section has a universal value at that
image then its restriction to the points that satisfy the condition has one at the map of parts.

## Main results

* `SatakeTheory.DisjointAction.isUniversalValue_partPointsImage`: the value at a map of parts.
* `SatakeTheory.DisjointAction.isUniversalEdge_restrictSimplex`: the values of an edge at its outputs.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory.DisjointAction

/-- The restriction of a simplex whose chain is the image of a chain. -/
theorem restrictSimplex_mk {O K : Type u} [Category.{0} O] [Category.{0} K] {G : K ⥤ O}
    {π : O ⥤ FinPtd.{u}} {B E W W' : SSet.{u}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
    {ω' : W' ⟶ nerve (Operation (G ⋙ π))} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{u}) {g : W' ⟶ W}
    {hω : g ≫ ω = ω' ≫ nerveMap (operationImage G π)} {hβ : g ≫ β = β'} {n : ℕ}
    {σ : ComposableArrows K n} {s : partPoints ω (σ ⋙ G) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ G) s) :
    restrictSimplex (d := op ⦋n⦌) p g hω hβ σ ⟨σ ⋙ G, s, hs⟩ rfl =
      ⟨σ, partPointsImage g hω σ ≫ s, isCorrespondenceSection_image p g hω hβ hs⟩ :=
  CorrespondenceSimplex.ext ω' β' p rfl
    ((congrArg (partPointsImage g hω σ ≫ ·) (Category.id_comp s)).trans (Category.id_comp _).symm)

variable {k : Type u} [Field k] [CharZero k] {O K : Type (u + 1)} [Category.{0} O]
  [Category.{0} K] {G : K ⥤ O} {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {P : Set ((pullback (nerveMap (operationImage G π)) ω : SSet.{u + 1}) _⦋0⦌)}
  {Q : Set ((pullback (nerveMap (operationImage G π)) (pullback.fst a (toAnimated k) ≫ ω) :
    SSet.{u + 1}) _⦋0⦌)}
  (hQ : ∀ v, v ∈ Q ↔ (beforeChange (operationImage G π) ω a (toAnimated k)).app _ v ∈ P)
  (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) {n : ℕ} {σ : ComposableArrows K n}
  {x y : SubOperation (G ⋙ π) σ} {f : x ⟶ y}
  (hf : ∀ e : (pullback (nerveMap (operationImage G π)) ω : SSet.{u + 1}) _⦋1⦌,
    (pullback.fst (nerveMap (operationImage G π)) ω).app _ e =
        ComposableArrows.mk₁ ((SubOperation.toOperation σ).map f) →
      (∃ R, (pullback.snd (nerveMap (operationImage G π)) ω ≫ a).app _ e =
        (animatedAlgebras k).σ 0 R) →
        (pullback (nerveMap (operationImage G π)) ω : SSet.{u + 1}).δ 0 e ∈ P →
          (pullback (nerveMap (operationImage G π)) ω : SSet.{u + 1}).δ 1 e ∈ P)

omit [CharZero k] in
variable (ω P) in
/-- The restricted points over a part are points over its image. -/
abbrev restrictedPart (z : SubOperation (G ⋙ π) σ) :
    partSpace (restrictedPoints.toOperation (operationImage G π) ω P) z ⟶
      partSpace ω ((partImage σ).obj z) :=
  partChange (partPointsImage (restrictedPoints.toWhole (operationImage G π) ω P)
    (restrictedPoints.toWhole_comp _ _ _) σ) (partImage σ) (partPointsImage_fst _ _ σ) z

omit [CharZero k] in
/-- They are those over its operation. -/
theorem restrictedPart_eq (z : SubOperation (G ⋙ π) σ) :
    restrictedPart ω P z = restrictedInclusion ((SubOperation.toOperation σ).obj z) := by
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
  refine (congrArg (toPoints _ σ z ≫ ·) (partPointsImage_snd _ _ σ)).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ restrictedPoints.toWhole (operationImage G π) ω P) (pullback.lift_snd _ _ _)

variable (f) in
omit [CharZero k] in
/-- The image of a map of parts, as an edge of operations. -/
theorem partEdge_partImage :
    partEdge ((partImage (π := π) σ).map f) ≫ nerveMap (SubOperation.toOperation (σ ⋙ G)) =
      SSet.yonedaEquiv.symm (nerve.edgeMk
        ((operationImage G π).map ((SubOperation.toOperation σ).map f))).edge :=
  Hecke.partEdge_toOperation _

include hQ hP hf in
omit [CharZero k] in
/-- **Transports restrict** to the dg points that satisfy the condition. -/
theorem exists_restrictedTransport (T' : PartTransport (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) ((partImage σ).map f)) :
    ∃ T : PartTransport (restrictedPoints.toOperation (operationImage G π) _ Q)
        (restrictedPoints.toWhole (operationImage G π) _ Q ≫ pullback.snd a (toAnimated k)) f,
      T.path ≫ restrictedPoints.toWhole (operationImage G π) _ Q =
          restrictedPart _ Q x ▷ Δ[1] ≫ T'.path ∧
        restrictedPart _ Q x ≫ T'.target = T.target ≫ restrictedPart _ Q y := by
  let D := beforeChange (operationImage G π) ω a (toAnimated k)
  have hD₁ : D ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hD₂ : D ≫ pullback.snd _ _ ≫ a =
      (pullback.snd _ _ ≫ pullback.snd a (toAnimated k)) ≫ toAnimated k := by
    refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    rw [Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨g, L, e₁, e₂, e₃, e₄, sq⟩ := exists_restrictedMap (F := operationImage G π) (P := Q)
    (fun x y e hx => (hQ y).2 (hP _ _ (e.map D) ((hQ x).1 hx)))
    (β := pullback.snd a (toAnimated k)) ((SubOperation.toOperation σ).map f)
    (fun e he ⟨R, hR⟩ h => (hQ _).2 (by
      rw [δ_naturality_apply D]
      refine hf _ ?_ ⟨(toAnimated k).app _ R, ?_⟩ ?_
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hD₁ _) e).trans he
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hD₂ _) e).trans ?_
        exact (congrArg ((toAnimated k).app _) hR).trans (σ_naturality_apply _ _ _)
      · rw [← δ_naturality_apply D]
        exact (hQ _).1 h)) (h := T'.target) (L := T'.path)
    (T'.path_toOperation.trans (congrArg (snd _ _ ≫ ·) (partEdge_partImage f))) T'.path_base
    T'.ι₀_path T'.ι₁_path
  rw [restrictedPart_eq, restrictedPart_eq]
  exact ⟨⟨g, L, e₁.trans (congrArg (snd _ _ ≫ ·) (Hecke.partEdge_toOperation _).symm),
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd a (toAnimated k)) e₂)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) T'.path_base).trans
        ((whiskerRight_fst_assoc _ _ _).trans
          (congrArg (fst _ _ ≫ ·) (restrictedInclusion_base _))))), e₃, e₄⟩, e₂, sq.w⟩

variable (hW : SSet.leftFibrations (lift ω a))
  (hR : SSet.leftFibrations (lift (restrictedPoints.toOperation (operationImage G π) ω P)
    (restrictedPoints.toWhole (operationImage G π) ω P ≫ a)))

section Value

variable (hy : (SubOperation.toFinPtd σ).obj y = FinPtd.of 1)
  {h : operationPrestack ω a hW ((operationImage G π).obj ((SubOperation.toOperation σ).obj x)) ⟶
    operationPrestack ω a hW ((operationImage G π).obj ((SubOperation.toOperation σ).obj y))}
  {L : operationPoints ω ((operationImage G π).obj ((SubOperation.toOperation σ).obj x)) ⊗
    (Δ[1] : SSet.{u + 1}) ⟶ W}
  (hω : L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm
    (nerve.edgeMk ((operationImage G π).map ((SubOperation.toOperation σ).map f))).edge)
  (ha : L ≫ a = fst _ _ ≫ operationPoints.base ω a _)
  (h₀ : ι₀ ≫ L = pullback.snd _ _) (h₁ : ι₁ ≫ L = Prestack.Hom.points h ≫ pullback.snd _ _)
  (hadj : Prestack.IsUniversallyLeftAdjointable h)
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (σ ⋙ G) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) (σ ⋙ G) s)

include hQ hW hR hP hy hf hω ha h₀ h₁ hadj in
/-- **Universal values restrict** to the points that satisfy the condition. -/
theorem isUniversalValue_partPointsImage
    (hu : IsUniversalValue hs ((partImage σ).map f) (𝟙 _)) :
    IsUniversalValue (isCorrespondenceSection_image (moduleFamilyProj k)
      (restrictedPoints.toWhole (operationImage G π) (pullback.fst a (toAnimated k) ≫ ω) Q)
      (restrictedPoints.toWhole_comp _ _ _) rfl hs) f (𝟙 _) := by
  obtain ⟨g, -, -, -, -, -, sq⟩ := exists_restrictedMap (P := P) hP
    ((SubOperation.toOperation σ).map f) hf (β := a) hω ha h₀ h₁
  obtain ⟨φ, rfl, hφ⟩ := exists_restrictedPrestackHom hW hR h g sq.w
  obtain ⟨T', hT'⟩ := exists_partTransport_operationPrestack hW ((partImage σ).map f) h L
    (hω.trans (congrArg (snd _ _ ≫ ·) (partEdge_partImage f).symm)) ha h₀ h₁
  obtain ⟨T, hp, ht⟩ := exists_restrictedTransport hQ hP hf T'
  obtain ⟨i, hi, hi'⟩ := exists_restrictedDGPointsIso hQ hW hR ((SubOperation.toOperation σ).obj x)
  obtain ⟨j, hj, hj'⟩ := exists_restrictedDGPointsIso hQ hW hR ((SubOperation.toOperation σ).obj y)
  rw [← restrictedPart_eq] at hi' hj'
  have hT : i.hom ≫ T.target = Prestack.dgPointsMap φ ≫ j.hom := by
    have : Mono (restrictedPart _ Q y) := by
      rw [restrictedPart_eq]
      exact mono_restrictedInclusion _
    refine (cancel_mono (restrictedPart _ Q y)).1 ?_
    have e := congrArg (fun m => Prestack.dgPointsMap m ≫ (operationDGPointsIso hW _).hom) hφ
    simp only [Prestack.dgPointsMap_comp, Category.assoc] at e
    refine (Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·) ht.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T'.target) hi').trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hT').trans (e.trans ?_))))))
    exact (congrArg (_ ≫ ·) hj'.symm).trans (Category.assoc _ _ _).symm
  have hΦ := partPointsImage_snd (restrictedPoints.toWhole (operationImage G π) _ Q)
    (restrictedPoints.toWhole_comp _ _ _) σ
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine isUniversalValue_of_isPullback _ (partImage σ) (partPointsImage_fst _ _ σ)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hΦ).trans (Category.assoc _ _ _))) rfl
    (isCorrespondenceSection_image _ _ _ rfl hs) hs rfl hy T T' ?_ hadj
    (v := restrictedPrestackInclusion hW hR _) (ξ := restrictedPrestackInclusion hW hR _)
    (φ' := φ) (leftFibrations_restrictedInclusion hP _) sq
    (operationDGPointsIso hW _) (operationDGPointsIso_hom_base hW _) (operationDGPointsIso hW _)
    (operationDGPointsIso_hom_base hW _) i hi j hj hT' hT hi' hj'
    (hu.forall_transport hs hm.1 (leftFibrations_dgLift hW) T')
  refine (congrArg (partsPoints _ _ _ ≫ ·) hΦ).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ restrictedPoints.toWhole (operationImage G π) _ Q)
    (pullback.lift_snd _ _ _)).trans hp

end Value

section Edges

variable {C : Type (u + 1)} [Category.{u} C] {q : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {τ : ComposableArrows K 1}
  (hpush : ∀ (i : Fin (π.obj (G.obj (τ.obj 1))).card)
    (e : (pullback (nerveMap (operationImage G π)) ω : SSet.{u + 1}) _⦋1⦌),
    (pullback.fst (nerveMap (operationImage G π)) ω).app _ e =
        ComposableArrows.mk₁ ((SubOperation.toOperation (π := G ⋙ π) τ).map (pushHom i)) →
      (∃ R, (pullback.snd (nerveMap (operationImage G π)) ω ≫ a).app _ e =
        (animatedAlgebras k).σ 0 R) →
        (pullback (nerveMap (operationImage G π)) ω : SSet.{u + 1}).δ 0 e ∈ P →
          (pullback (nerveMap (operationImage G π)) ω : SSet.{u + 1}).δ 1 e ∈ P)
  (hU : ∀ i : Fin (π.obj (G.obj (τ.obj 1))).card, Prestack.IsUniversallyLeftAdjointable
    (ClassicalPrestack.deRhamMap (operationTransport q hlift hfac
      ((operationImage G π).map ((SubOperation.toOperation τ).map (pushHom i))))))

include hQ hW hR hP hc hpush hU in
/-- **Edges with universal values restrict** to edges with universal values. -/
theorem isUniversalEdge_restrictSimplex
    (x : CorrespondenceSimplex (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k) (op ⦋1⦌)) (hx : x.1 = τ ⋙ G)
    (hu : IsUniversalEdge _ _ (moduleFamilyProj k) x) :
    IsUniversalEdge _ _ (moduleFamilyProj k) (restrictSimplex (moduleFamilyProj k)
      (restrictedPoints.toWhole (operationImage G π) (pullback.fst a (toAnimated k) ≫ ω) Q)
      (restrictedPoints.toWhole_comp _ _ _) rfl τ x hx) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hiso : ∀ {A B : Prestack k} (e : A ≅ B), Prestack.IsPointwiseEquivalence e.hom := by
    intro A B e
    have : IsIso (Prestack.Hom.points e.hom) :=
      ⟨Prestack.Hom.points e.inv, congrArg (fun m => Prestack.Hom.points m) e.hom_inv_id,
        congrArg (fun m => Prestack.Hom.points m) e.inv_hom_id⟩
    exact Prestack.isPointwiseEquivalence_of_rlp fun _ _ _ _ => inferInstance
  obtain ⟨ρ, s, hs⟩ := x
  change ρ = τ ⋙ G at hx
  subst hx
  refine (congrArg (IsUniversalEdge _ _ (moduleFamilyProj k))
    (restrictSimplex_mk (moduleFamilyProj k) hs)).mpr fun i => ?_
  obtain ⟨L, hω, ha, h₀, h₁⟩ := exists_operationPrestackMap_transport hlift hfac hc hW
    ((operationImage G π).map ((SubOperation.toOperation τ).map (pushHom i)))
  exact isUniversalValue_partPointsImage hQ hP (hpush i) hW hR (toFinPtd_endPart i) hω ha h₀ h₁
    ((hU i).of_square (hiso (operationFibreIso hlift hfac hc hW _).symm)
      (hiso (operationFibreIso hlift hfac hc hW _).symm) (by simp)) hs (hu i)

end Edges

end SatakeTheory.DisjointAction

end
