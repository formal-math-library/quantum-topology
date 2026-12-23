import Canon.Lemmas.MainEquivalence.Slice.Proofs.ChartCoproduct
import Canon.Lemmas.MainEquivalence.Slice.Proofs.ImageInvariants
import Canon.Lemmas.MainEquivalence.Slice.TorusFixed

/-!
# Fixed functions on charts of a product with an affine

Let `S` be affine, `f : U ⟶ S × Y` a map from an affine whose component in `Y` is the image of a
classical point `A`, and let a torus act on the maps from `A` over the functions on `S`.  Suppose
that maps from `A` over `k⸨X⸩` extend over `k⟦X⟧` up to the torus.  Then the functions on `U` that a
general point of the torus does not change are finite over the charts of `S × Y`.

## Main results

* `MainEquivalence.hasFiniteFixedFunctions_of_extends`
* `MainEquivalence.hasFiniteFixedFunctions_pointSlice`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open Limits (pullback.fst pullback.snd)
open scoped PowerSeries LaurentSeries

noncomputable section

namespace MainEquivalence

section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S Y : Prestack k}
  {s : DiscretePoint S.proj} (hs : IsStronglyInitial s.pt) {P : ClassicalPrestack k}
  (η : P.animatedPoints ⟶ Y.obj) {U : Prestack k} {f : U ⟶ Prestack.prod S Y}
  {z : DiscretePoint U.proj} (hz : IsStronglyInitial z.pt) {A : P.obj}
  (γ : Edge (prodSnd (z.map (Hom.points f) (Hom.points_proj f))).pt (imagePoint η A))
  [IsIso (DiscretePoint.hom (x := prodSnd (z.map (Hom.points f) (Hom.points_proj f)))
    (y := discreteImage η A) γ)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : MapAction P A Λ)

include hz in
/-- **Functions that a general point of a torus does not change are finite** over the charts of a
product with an affine. -/
theorem hasFiniteFixedFunctions_of_extends {r : s.R ⟶ P.p.obj A}
    (hr : firstCoordinate hs (z.map (Hom.points f) (Hom.points_proj f)) ≫
      DiscretePoint.hom (x := prodSnd (z.map (Hom.points f) (Hom.points_proj f)))
        (y := discreteImage η A) γ = r)
    (hT : ∀ {ρ : P.obj} (t : Multiplicative Λ →* P.p.obj ρ) (m : A ⟶ ρ),
      r ≫ P.p.map (T.move t m) = r ≫ P.p.map m)
    (hext : ExtendsUpToAction η (CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩)) T r)
    {t : Multiplicative Λ →* k} (ht : ∀ l ≠ 0, t (.ofAdd l) ≠ 1) {h : U ⟶ U} (w : h ≫ f = f)
    (ι : Edge z.pt ((Hom.points h).app _ z.pt))
    (hι : homotopyHom ((ι.map (Hom.points (f ≫ prod.snd S Y))).ofEq rfl (congrArg
      (fun h : U ⟶ Prestack.prod S Y => (Hom.points (h ≫ prod.snd S Y)).app _ z.pt) w)) ≫
        homotopyHom γ = homotopyHom γ ≫
          homotopyHom (imageEdge η (T.move ((algebraMap k (P.p.obj A) : k →* _).comp t) (𝟙 A))))
    {x : DiscretePoint (Prestack.prod S Y).proj} [Algebra.FiniteType k x.R]
    {q : DiscretePoint (chartBaseChange x f).hom} [Algebra.FiniteType k q.R]
    (hq : IsStronglyInitial q.pt) : HasFiniteFixedFunctions h w x := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations (Prestack.prod S Y).property
  obtain ⟨e⟩ := (HomInitial.isStronglyInitial_identity x.pt).nonempty_edge
    ((pullback.fst (chartMap _ x.pt) (Hom.points (pathReplacement.proj f))).app _ q.pt)
  obtain ⟨a⟩ := hq.nonempty_edge (q.map (chartBaseChangeMap x h w).left (Over.w _)).pt
  obtain ⟨α, hco, hmap⟩ := exists_chartCoproduct hz hq
  obtain ⟨ψ, hψ, hαψ, hβψ⟩ := hmap h w ι a
  obtain ⟨υ, α', β, δ, himg, hδ, hαδ, hβδ⟩ := exists_isImageCoproduct η hs
    (v := z.map (Hom.points f) (Hom.points_proj f)) (w := x) (q := chartPoint q) hco γ ‹_›
  subst hr
  obtain ⟨l, hl, -⟩ :=
    himg.existsUnique_moves η T hT ((algebraMap k (P.p.obj υ) : k →* _).comp t) (𝟙 υ)
  have key : homotopyHom (ψ.map (Hom.points (prod.snd S Y))) ≫ homotopyHom δ =
      homotopyHom δ ≫ homotopyHom (imageEdge η l) := by
    refine homotopyHom_ext_snd hs (v := z.map (Hom.points f) (Hom.points_proj f)) (w := x)
      (υ := chartPoint q) hco (y := discreteImage η υ) ?_ ?_
    · obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (homotopyHom α ≫ homotopyHom ψ)
      have h₁ := homotopyHom_map_comp (Hom.points (prod.snd S Y)) hc.symm
      have h₂ := homotopyHom_map_comp (Hom.points (prod.snd S Y)) (hαψ.symm.trans hc.symm)
      have h₃ : T.move ((algebraMap k (P.p.obj A) : k →* _).comp t) (𝟙 A) ≫ α' = α' ≫ l := by
        rw [hl.left, T.move_comp, Category.id_comp, Category.comp_id]
        congr 1
        exact MonoidHom.ext fun x => (P.p.map α').hom.commutes _
      have h₄ := congrArg (fun m => homotopyHom γ ≫ homotopyHom (imageEdge η m)) h₃
      simp only [homotopyHom_imageEdge_comp] at h₄
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homotopyHom δ) (h₁.trans
        h₂.symm)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hαδ).trans ?_)))
      refine Eq.trans ?_ (h₄.trans ?_)
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homotopyHom (imageEdge η α'))
          hι).trans (Category.assoc _ _ _))
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homotopyHom (imageEdge η l))
          hαδ.symm).trans (Category.assoc _ _ _))
    · have h₁ := homotopyHom_map_comp (Hom.points (prod.snd S Y)) hβψ
      have h₂ : homotopyHom β ≫ homotopyHom (imageEdge η l) = homotopyHom β :=
        (hl.right : _ = _).trans ((congrArg (homotopyHom β ≫ ·)
          (homotopyHom_imageEdge_id η υ)).trans (Category.comp_id _))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homotopyHom δ) h₁).trans ?_)
      exact hβδ.trans (h₂.symm.trans ((congrArg (· ≫ _) hβδ.symm).trans (Category.assoc _ _ _)))
  let δ' : q.R ⟶ P.p.obj υ :=
    DiscretePoint.hom (x := prodSnd (chartPoint q)) (y := discreteImage η υ) δ
  have : IsIso δ' := hδ
  have : Algebra.FiniteType k (P.p.obj υ) :=
    Algebra.FiniteType.equiv ‹_› (CommAlgCat.algEquivOfIso (asIso δ'))
  have : Algebra.FiniteType k (prodSnd x).R := ‹Algebra.FiniteType k x.R›
  let ψ' : q.R ⟶ q.R :=
    DiscretePoint.hom (y := q.map (chartBaseChangeMap x h w).left (Over.w _)) a
  let e' : x.R ⟶ q.R := DiscretePoint.hom (x := DiscretePoint.identity x) (y := q.map _ rfl) e
  let b : x.R ⟶ P.p.obj υ := DiscretePoint.hom (x := prodSnd x) (y := discreteImage η υ) β
  have hθ : ψ' ≫ δ' = δ' ≫ P.p.map l := by
    have h := hom_comp_hom_eq (x := prodSnd (chartPoint q)) (y := prodSnd (chartPoint q))
      (y' := discreteImage η υ) (z := discreteImage η υ) key
    rw [hom_imageEdge] at h
    exact (congrArg (· ≫ δ') ((DiscretePoint.hom_map ψ (Hom.points (prod.snd S Y))
      (Hom.points_proj (prod.snd S Y))).trans hψ)).symm.trans h
  have hb : e' ≫ δ' = b :=
    (congrArg (· ≫ δ') ((DiscretePoint.hom_map (chartEdge q) (Hom.points (prod.snd S Y))
      (Hom.points_proj (prod.snd S Y))).trans (hom_chartEdge q e))).symm.trans
        (DiscretePoint.hom_eq_of_comp_eq (x := prodSnd x) (y := prodSnd (chartPoint q))
          (z := discreteImage η υ) hβδ)
  have hact (c : P.p.obj υ) : (T.action (himg.existsUnique_moves η T hT)).act
      ((algebraMap k (P.p.obj υ) : k →* _).comp t) (AlgHom.id k _) c = (P.p.map l).hom c :=
    hl.action_act T _ .refl (fun c => by rw [P.p.map_id]; rfl) (fun _ => rfl) c
  obtain ⟨φ, hφ, hfin, hsum⟩ := TorusAction.exists_finite_equalizer ht δ' hθ hact
    (himg.mem_invariants T hT (b := b) rfl) (himg.finite_invariants T hT (b := b) rfl hext) hb
  exact ⟨q, e, a, hq, ψ'.hom, φ, rfl, hφ, hfin, hsum⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S L Y : Prestack k}
  {s : DiscretePoint S.proj} (hs : IsStronglyInitial s.pt) {P : ClassicalPrestack k}
  (η : P.animatedPoints ⟶ L.obj) (i : L ⟶ Y) {A : P.obj} {v : (Prestack.prod S L).points _⦋0⦌}
  (hv : (Hom.points (prod.snd S L)).app _ v = imagePoint η A)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : MapAction P A Λ)

include hs hv in
/-- **Functions on a slice that a general point of a torus does not change are finite** over the
charts of a product with an affine. -/
theorem hasFiniteFixedFunctions_pointSlice {r : s.R ⟶ P.p.obj A}
    {a : Edge s.pt ((Hom.points (prod.fst S L)).app _ v)}
    (ha : S.proj.app _ a.edge = (discreteEdge r).edge)
    (hT : ∀ {ρ : P.obj} (t : Multiplicative Λ →* P.p.obj ρ) (m : A ⟶ ρ),
      r ≫ P.p.map (T.move t m) = r ≫ P.p.map m)
    (hext : ExtendsUpToAction (η ≫ i.hom) (CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩)) T r)
    {t : Multiplicative Λ →* k} (ht : ∀ l ≠ 0, t (.ofAdd l) ≠ 1) {γ : Edge v v}
    (hγ : (Hom.points (prod.snd S L)).app _ γ.edge =
      (imageEdge η (T.move ((algebraMap k (P.p.obj A) : k →* _).comp t) (𝟙 A))).edge)
    {h : pointSlice _ v ⟶ pointSlice _ v} (w : h ≫ pointSlice.toBase _ v = pointSlice.toBase _ v)
    (hh : (Hom.points h).app _ (pointSlice.identityPoint _ v) = altSlice.edgeVertex v γ)
    {x : DiscretePoint (Prestack.prod S Y).proj} [Algebra.FiniteType k x.R]
    {q : DiscretePoint (chartBaseChange x
      (pointSlice.toBase _ v ≫ Prestack.prod.map (𝟙 S) i)).hom} [Algebra.FiniteType k q.R]
    (hq : IsStronglyInitial q.pt) :
    HasFiniteFixedFunctions (f := pointSlice.toBase _ v ≫ Prestack.prod.map (𝟙 S) i) h
      (by rw [← Category.assoc, w]) x := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations (Prestack.prod S L).property
  let f : pointSlice _ v ⟶ Prestack.prod S Y := pointSlice.toBase _ v ≫ Prestack.prod.map (𝟙 S) i
  have hf₁ : f ≫ prod.fst S Y = pointSlice.toBase _ v ≫ prod.fst S L :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)))))
  have hf₂ : f ≫ prod.snd S Y = pointSlice.toBase _ v ≫ prod.snd S L ≫ i :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _))))
  have hv₀ := pointSlice.toBase_identityPoint _ v
  have hv' : (Prestack.prod S L).proj.app _ v = discreteVertex (P.p.obj A) :=
    (congrArg (fun q : (Prestack.prod S L).points ⟶ _ => q.app _ v)
      (Hom.points_proj (prod.snd S L))).symm.trans
        ((congrArg (L.proj.app _) hv).trans (hom_app_imagePoint η A))
  let z : DiscretePoint (pointSlice _ v).proj := ⟨pointSlice.identityPoint _ v, P.p.obj A,
    (congrArg ((Prestack.prod S L).proj.app _) hv₀).trans hv'⟩
  have e : imagePoint (η ≫ i.hom) A = (prodSnd (z.map (Hom.points f) (Hom.points_proj f))).pt :=
    (congrArg ((Hom.points i).app _) ((congrArg _ hv₀).trans hv)).symm.trans
      (congrArg (fun g : pointSlice _ v ⟶ Y => (Hom.points g).app _ z.pt) hf₂).symm
  let γ₀ : Edge (prodSnd (z.map (Hom.points f) (Hom.points_proj f))).pt
    (imagePoint (η ≫ i.hom) A) := (Edge.id _).ofEq e rfl
  have hγ₀ : DiscretePoint.hom (x := prodSnd (z.map (Hom.points f) (Hom.points_proj f)))
      (y := discreteImage (η ≫ i.hom) A) γ₀ = 𝟙 (P.p.obj A) :=
    DiscretePoint.hom_eq_of_edge (x := prodSnd (z.map (Hom.points f) (Hom.points_proj f)))
      (y := discreteImage (η ≫ i.hom) A) (id_edge_over (discreteImage (η ≫ i.hom) A))
  have e' : (Hom.points (prod.fst S L)).app _ v =
      (prodFst (z.map (Hom.points f) (Hom.points_proj f))).pt :=
    (congrArg ((Hom.points (prod.fst S L)).app _) hv₀).symm.trans
      (congrArg (fun g : pointSlice _ v ⟶ S => (Hom.points g).app _ z.pt) hf₁).symm
  have hco : firstCoordinate hs (z.map (Hom.points f) (Hom.points_proj f)) = r :=
    (hom_eq_firstCoordinate hs (z.map (Hom.points f) (Hom.points_proj f))
      (a.ofEq rfl e')).symm.trans (DiscretePoint.hom_eq_of_edge (x := s)
        (y := prodFst (z.map (Hom.points f) (Hom.points_proj f))) ha)
  have hz : IsStronglyInitial z.pt := HomInitial.isStronglyInitial_identity v
  obtain ⟨ι⟩ := hz.nonempty_edge ((Hom.points h).app _ z.pt)
  have : IsIso (DiscretePoint.hom (x := prodSnd (z.map (Hom.points f) (Hom.points_proj f)))
      (y := discreteImage (η ≫ i.hom) A) γ₀) :=
    (congrArg (fun f : P.p.obj A ⟶ P.p.obj A => IsIso f) hγ₀).mpr (IsIso.id _)
  refine hasFiniteFixedFunctions_of_extends hs (η ≫ i.hom) (z := z) hz γ₀ T (r := r) ?_ hT hext ht
    _ ι ?_ hq
  · rw [hγ₀, hco]
    exact Category.comp_id r
  · obtain ⟨c⟩ := nonempty_compStruct_slicePointEdge ι
    let G := Hom.points (prod.snd S L ≫ i)
    let μ := imageEdge (η ≫ i.hom) (T.move ((algebraMap k (P.p.obj A) : k →* _).comp t) (𝟙 A))
    have hG : G.app _ v = (prodSnd (z.map (Hom.points f) (Hom.points_proj f))).pt :=
      (congrArg (G.app _) hv₀).symm.trans
        (congrArg (fun g : pointSlice _ v ⟶ Y => (Hom.points g).app _ z.pt) hf₂).symm
    have h₁ : G.app _ (slicePointEdge z.pt).edge = (Edge.id (prodSnd (z.map (Hom.points f)
        (Hom.points_proj f))).pt).edge := by
      have h : (slicePointEdge z.pt).edge = (Edge.id v).edge :=
        (congrArg yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const_one v)
      exact (congrArg (G.app _) h).trans ((congrArg Edge.edge (Edge.map_id v G)).trans
        (congrArg (fun y => (Edge.id y).edge) hG))
    have h₂ : G.app _ (slicePointEdge ((Hom.points h).app _ z.pt)).edge = μ.edge :=
      (congrArg (G.app _) ((congrArg (fun y => (slicePointEdge y).edge) hh).trans
        (slicePointEdge_edgeVertex γ))).trans (congrArg ((Hom.points i).app _) hγ)
    have h₃ : G.app _ (forgetEdge ι).edge = (Hom.points (f ≫ prod.snd S Y)).app _ ι.edge :=
      congrArg (fun g : pointSlice _ v ⟶ Y => (Hom.points g).app _ ι.edge) hf₂.symm
    let ι' := (ι.map (Hom.points (f ≫ prod.snd S Y))).ofEq rfl (congrArg
      (fun h : pointSlice _ v ⟶ Prestack.prod S Y => (Hom.points (h ≫ prod.snd S Y)).app _ z.pt)
      (show h ≫ f = f from (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) w)))
    have t₁ := (TwoCells.nonempty_compStruct_iff (Edge.id _) ι' (μ.ofEq e e)).1
      ⟨(c.map G).ofEq h₁ h₃ h₂⟩
    have t₂ := (TwoCells.nonempty_compStruct_iff (μ.ofEq e e) γ₀ (μ.ofEq e rfl)).1
      ⟨(Edge.CompStruct.compId μ).ofEq rfl rfl rfl⟩
    have t₃ := (TwoCells.nonempty_compStruct_iff γ₀ μ (μ.ofEq e rfl)).1
      ⟨(Edge.CompStruct.idComp μ).ofEq rfl rfl rfl⟩
    refine Eq.trans (congrArg (· ≫ homotopyHom γ₀) (Eq.trans ?_ t₁)) (t₂.trans t₃.symm)
    exact ((congrArg (· ≫ homotopyHom ι') (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _)).symm

end MainEquivalence
