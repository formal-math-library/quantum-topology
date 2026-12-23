import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.UniversalPairs

/-!
# Points of the fibre product of a gerbe with itself

Let `φ' : W ⟶ S` be a left fibration that is, on the trivial torsors, the map of classifying
prestacks of a homomorphism `G ⟶ Q`, and let points of `Q` lift étale locally to `G`.  Then all
pairs of points of `W` with one image in `S` are étale locally reached from the trivial pair.

## Main result

* `SatakeTheory.MainEquivalence.mem_locallyIn_strict`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open MonoidalCategory CartesianMonoidalCategory InfinityCat.LeftLocalization LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

section Generic

variable {k : Type u} [CommRing k]

/-- The map of discrete algebras of a faithfully flat étale map is an étale covering. -/
theorem ofAlgebraEdge_mem_etaleCoverings {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (het : φ.hom.toRingHom.Etale) (hff : φ.hom.toRingHom.FaithfullyFlat) :
    (ofAlgebraEdge k φ).edge ∈ etaleCoverings k :=
  have hflat : animatedAlgebras.IsFlat (ofAlgebraEdge k φ).edge :=
    ⟨(DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Flat.respectsIso).2 hff.flat,
      DiscreteValues.isSemilinearBaseChange_discreteEdge φ⟩
  ⟨⟨hflat, (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Etale.respectsIso).2 het⟩,
    hflat, (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.FaithfullyFlat.respectsIso).2 hff⟩

variable {P W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- A point whose image in a prestack has an étale covering in a set closed under edges has an
étale covering whose image is in the set. -/
theorem exists_covering_edge_of_image (hP : leftFibrations P.hom) (hW : leftFibrations W.hom)
    (F : P ⟶ W) (Q : Set (W.left _⦋0⦌)) (hQ : ∀ x y, SSet.Edge x y → x ∈ Q → y ∈ Q)
    (w : P.left _⦋0⦌)
    (h : F.left.app _ w ∈ locallyIn (etaleCoverings k) W Q) :
    ∃ (y : P.left _⦋0⦌) (e : SSet.Edge w y), P.hom.app _ e.edge ∈ etaleCoverings k ∧
      F.left.app _ y ∈ Q := by
  obtain ⟨z, d, hd, hz⟩ := h
  have hF : ∀ {n} (x : P.left _⦋n⦌), W.hom.app _ (F.left.app _ x) = P.hom.app _ x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w F) _) x
  obtain ⟨y, e, -, he⟩ := hP.exists_edge_lift w ((d.map W.hom).ofEq (hF w) rfl)
  let s := SSet.Edge.CompStruct.compId (d.map W.hom)
  exact ⟨y, e, he.symm ▸ hd, mem_of_cover hW hQ d (e.map F.left) s.simplex s.d₂
    (s.d₁.trans (he.symm.trans (hF e.edge).symm)) hz⟩

end Generic

section Gerbe

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {S W : Over (animatedAlgebras k : SSet.{u + 1})} {φ' : W ⟶ S}
  {φ : H →ₐc[k] H'} {η : classifyingPoints k H ⟶ S} {η' : classifyingPoints k H' ⟶ W}

/-- Pairs of points of a stack with one image that are reached from the trivial torsor are reached
from one pair. -/
theorem exists_pair_edge [Quasicategory S.left] (hφ' : leftFibrations φ'.left)
    (hv : φ'.left.app _ (torsorVertex H' η') = torsorVertex H η) :
    ∃ w₀ : (pullback φ'.left φ'.left : SSet.{u + 1}) _⦋0⦌,
      ∀ (w : (pullback φ'.left φ'.left : SSet.{u + 1}) _⦋0⦌)
        (s₁ : SSet.Edge (torsorVertex H' η') ((pullback.fst φ'.left φ'.left).app _ w))
        (s₂ : SSet.Edge (torsorVertex H' η') ((pullback.snd φ'.left φ'.left).app _ w))
        (ρ : (pullback (torsorForget η) (torsorForget η) : SSet.{u + 1}) _⦋0⦌)
        (E : SSet.Edge (relationPoint η) ρ),
        (slicePointEdge ((pullback.fst (torsorForget η) (torsorForget η)).app _ ρ)).edge =
            φ'.left.app _ s₁.edge →
          (slicePointEdge ((pullback.snd (torsorForget η) (torsorForget η)).app _ ρ)).edge =
              φ'.left.app _ s₂.edge →
            ∃ e : SSet.Edge w₀ w, (pullback.fst φ'.left φ'.left ≫ φ'.left).app _ e.edge =
              (pullback.fst (torsorForget η) (torsorForget η) ≫ torsorForget η).app _ E.edge := by
  let r := relationPoint η
  let a₀ := slicePointEdge ((pullback.fst (torsorForget η) (torsorForget η)).app _ r)
  let a₁ := slicePointEdge ((pullback.snd (torsorForget η) (torsorForget η)).app _ r)
  obtain ⟨x₀, b₀, hx₀, hb₀⟩ := hφ'.exists_edge_lift (torsorVertex H' η') (a₀.ofEq hv.symm rfl)
  obtain ⟨x₁, b₁, hx₁, hb₁⟩ := hφ'.exists_edge_lift (torsorVertex H' η')
    (a₁.ofEq hv.symm (ArrowVertex.pullback_vertex_condition r).symm)
  obtain ⟨w₀, hw₀, hw₁⟩ := SSet.exists_pullback_vertex φ'.left φ'.left x₀ x₁ (hx₀.trans hx₁.symm)
  refine ⟨w₀, fun w s₁ s₂ ρ E h₁ h₂ => ?_⟩
  obtain ⟨t₁⟩ := nonempty_compStruct_slicePointEdge
    (E.map (pullback.fst (torsorForget η) (torsorForget η)))
  obtain ⟨t₂⟩ := nonempty_compStruct_slicePointEdge
    (E.map (pullback.snd (torsorForget η) (torsorForget η)))
  obtain ⟨d₁, hd₁⟩ := hφ'.exists_edge_over_compStruct b₀ s₁ t₁ hb₀ h₁.symm
  obtain ⟨d₂, hd₂⟩ := hφ'.exists_edge_over_compStruct b₁ s₂ t₂ hb₁ h₂.symm
  have hE : (forgetEdge (E.map (pullback.fst (torsorForget η) (torsorForget η)))).edge =
      (forgetEdge (E.map (pullback.snd (torsorForget η) (torsorForget η)))).edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := torsorForget η)
      (g := torsorForget η)) (op ⦋1⦌)) E.edge
  obtain ⟨e, he, -⟩ := SSet.exists_pullback_edge_components φ'.left φ'.left (v := w₀) (w := w)
    (d₁.ofEq hw₀.symm rfl) (d₂.ofEq hw₁.symm rfl) (hd₁.trans (hE.trans hd₂.symm))
  exact ⟨e, (congrArg (φ'.left.app _) he).trans hd₁⟩

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The pairs of points of a gerbe with one image are étale locally trivial.** -/
theorem mem_locallyIn_strict [CharZero k] (hS : leftFibrations S.hom)
    (hφ' : leftFibrations φ'.left) (h : η' ≫ φ' = classifyingPointsMap φ ≫ η)
    (hη : IsStronglyInitial (relationPoint η)) (hη' : IsUniversalMapTo IsDerivedStack η')
    {T : CommAlgCat.{u} k} {g : CommAlgCat.of k (TensorProduct k k H') ⟶ T}
    (het : (groupFunctionMap φ ≫ g).hom.toRingHom.Etale)
    (hff : (groupFunctionMap φ ≫ g).hom.toRingHom.FaithfullyFlat)
    {v : (pathFibreProduct.strict φ' φ').left _⦋0⦌}
    (h₁ : (pullback.fst φ'.left φ'.left).app _ v = torsorVertex H' η')
    (h₂ : (pullback.snd φ'.left φ'.left).app _ v = torsorVertex H' η')
    (w : (pathFibreProduct.strict φ' φ').left _⦋0⦌) :
    w ∈ locallyIn (etaleCoverings k) (pathFibreProduct.strict φ' φ')
      {y | Nonempty (SSet.Edge v y)} := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  have : Quasicategory S.left := quasicategory_of_leftFibrations hS
  have : Quasicategory W.left := quasicategory_of_leftFibrations hφ'
  let P := pathFibreProduct.strict φ' φ'
  have hP : leftFibrations P.hom := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hφ') hη'.1
  have : Quasicategory P.left := quasicategory_of_leftFibrations hP
  have hx := const_torsorVertex_comp h
  have hv := app_torsorVertex h
  have hclosed {X : SSet.{u + 1}} [Quasicategory X] (a : X _⦋0⦌) (x y : X _⦋0⦌) (e : SSet.Edge x y)
      (hx : x ∈ {y | Nonempty (SSet.Edge a y)}) : y ∈ {y | Nonempty (SSet.Edge a y)} :=
    hx.elim fun b => ⟨(InfinityCat.exists_compStruct b e).choose⟩
  have hbase {a b a' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge a b)
      (g : SSet.Edge a a') (hf : f.edge ∈ etaleCoverings k) :=
    exists_baseChange_etaleCoverings hT f g hf
  obtain ⟨w₀, key⟩ := exists_pair_edge hφ' hv
  have hw₀ : w₀ ∈ locallyIn (etaleCoverings k) P {y | Nonempty (SSet.Edge v y)} := by
    let r := relationPoint η'
    let b := slicePointEdge ((pullback.fst (torsorForget η') (torsorForget η')).app _ r)
    let b' := slicePointEdge ((pullback.snd (torsorForget η') (torsorForget η')).app _ r)
    obtain ⟨w', hw₁, hw₂⟩ := SSet.exists_pullback_vertex φ'.left φ'.left ((torsorForget η').app _
      ((pullback.fst (torsorForget η') (torsorForget η')).app _ r)) _ rfl
    obtain ⟨E, hE⟩ := exists_edge_relationPoint h hx
    have hr₁ : (slicePointEdge ((pullback.fst (torsorForget η) (torsorForget η)).app _
        ((AltSlices.pullbackMap φ'.left hx).app _ r))).edge = φ'.left.app _ b.edge :=
      (congrArg (fun z => (slicePointEdge z).edge) (fst_pullbackMap φ'.left hx r)).trans
        (slicePointEdge_postcomp φ'.left hx _)
    have hr₂ : (slicePointEdge ((pullback.snd (torsorForget η) (torsorForget η)).app _
        ((AltSlices.pullbackMap φ'.left hx).app _ r))).edge = φ'.left.app _ b'.edge :=
      (congrArg (fun z => (slicePointEdge z).edge) (snd_pullbackMap φ'.left hx r)).trans
        (slicePointEdge_postcomp φ'.left hx _)
    obtain ⟨e, he⟩ := key w' (b.ofEq rfl hw₁.symm) (b'.ofEq rfl
      ((ArrowVertex.pullback_vertex_condition r).symm.trans hw₂.symm)) _ E hr₁ hr₂
    have hPS : P.hom = (pullback.fst φ'.left φ'.left ≫ φ'.left) ≫ S.hom :=
      (congrArg (pullback.fst φ'.left φ'.left ≫ ·) (Over.w φ')).symm.trans
        (Category.assoc _ _ _).symm
    have he' : P.hom.app _ e.edge = (ofAlgebraEdge k (groupFunctionMap φ)).edge :=
      (congrArg (fun F : P.left ⟶ animatedAlgebras k => F.app (op ⦋1⦌) e.edge) hPS).trans
        ((congrArg (S.hom.app _) (he.trans hE)).trans (hom_app_functionArrow φ η))
    have hw' : w' ∈ {y | Nonempty (SSet.Edge v y)} :=
      (SSet.exists_pullback_edge_components φ'.left φ'.left (v := v) (w := w')
        (b.ofEq h₁.symm hw₁.symm) (b.ofEq h₂.symm hw₂.symm) rfl).elim fun e _ => ⟨e⟩
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (groupFunctionMap φ) g _).2 rfl
    let s' := s.map (animatedAlgebras.ofAlgebraFunctor k)
    have hw₀ : P.hom.app _ w₀ = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k (TensorProduct k k H))) :=
      (congrArg (P.hom.app _) e.src_eq).symm.trans ((δ_naturality_apply P.hom 1 e.edge).trans
        ((congrArg ((animatedAlgebras k).δ 1) he').trans
          (ofAlgebraEdge k (groupFunctionMap φ)).src_eq))
    obtain ⟨y, c, -, hc⟩ := hP.exists_edge_lift w₀ ((ofAlgebraEdge k (groupFunctionMap φ ≫ g)).ofEq
      hw₀.symm rfl)
    exact ⟨y, c, hc ▸ ofAlgebraEdge_mem_etaleCoverings het hff,
      mem_of_cover hP (hclosed v) e c s'.simplex (s'.d₂.trans he'.symm) (s'.d₁.trans hc.symm) hw'⟩
  have hcomp {x y : P.left _⦋0⦌} (e : SSet.Edge x y) (he : P.hom.app _ e.edge ∈ etaleCoverings k)
      (hy : y ∈ locallyIn (etaleCoverings k) P {y | Nonempty (SSet.Edge v y)}) :
      x ∈ locallyIn (etaleCoverings k) P {y | Nonempty (SSet.Edge v y)} :=
    locallyIn_of_cover (cov := etaleCoverings k) hP
      (fun s h₁ h₂ => ⟨animatedAlgebras.IsEtale.comp s h₁.1 h₂.1,
        animatedAlgebras.IsFaithfullyFlat.comp s h₁.2 h₂.2⟩) e he hy
  let pr₁ : P ⟶ W := Over.homMk (pullback.fst φ'.left φ'.left) rfl
  let pr₂ : P ⟶ W := Over.homMk (pullback.snd φ'.left φ'.left) (by
    change pullback.snd φ'.left φ'.left ≫ W.hom = pullback.fst φ'.left φ'.left ≫ W.hom
    rw [← Over.w φ', pullback.condition_assoc])
  obtain ⟨w₁, e₁, he₁, ⟨s₁⟩⟩ := exists_covering_edge_of_image hP hη'.1 pr₁ _ (hclosed _) w
    (exists_covering_edge_trivialTorsor hT hη' _)
  obtain ⟨w₂, e₂, he₂, ⟨s₂⟩⟩ := exists_covering_edge_of_image hP hη'.1 pr₂ _ (hclosed _) w₁
    (exists_covering_edge_trivialTorsor hT hη' _)
  obtain ⟨s₁'⟩ := hclosed _ _ _ (e₂.map pr₁.left) ⟨s₁⟩
  refine hcomp e₁ he₁ (hcomp e₂ he₂ ?_)
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_slicePointEdge_eq ((s₁'.map φ'.left).ofEq hv rfl)
  obtain ⟨t₂, ht₂, ht₂'⟩ := exists_slicePointEdge_eq ((s₂.map φ'.left).ofEq hv rfl)
  obtain ⟨ρ, rfl, rfl⟩ := SSet.exists_pullback_vertex (torsorForget η) (torsorForget η) t₁ t₂
    (ht₁.trans ((ArrowVertex.pullback_vertex_condition w₂).trans ht₂.symm))
  obtain ⟨E⟩ := hη.nonempty_edge ρ
  obtain ⟨e, -⟩ := key w₂ s₁' s₂ ρ E ht₁' ht₂'
  exact locallyIn_forward hP (hclosed _) hbase _ _ e hw₀

end Gerbe

end SatakeTheory.MainEquivalence
