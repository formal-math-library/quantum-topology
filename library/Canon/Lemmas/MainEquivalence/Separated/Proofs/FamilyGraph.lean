import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.DiscreteDeformations
import Canon.Lemmas.MainEquivalence.LocalSystems.Proofs.Dictionary
import Canon.Lemmas.MainEquivalence.Separated.Proofs.FiniteGraph
import Canon.Lemmas.MainEquivalence.Separated.Proofs.OpenPole

/-!
# Families of local systems with a finite graph

Let isomorphisms over `k⸨X⸩` between members of a family of local systems and other local systems
extend from `k⸨X⸩` to `k⟦X⟧`.  Then they extend in the stack of local systems, and the graph of the
family in the stack of connections with poles is finite on smooth affine charts.

## Main definitions and results

* `MainEquivalence.extendsOver_of_dictionary`: stacks whose points over ordinary algebras are those
  of a prestack in groupoids.
* `LanglandsStatement.classicalLocalSystems`: the bundles with connection as such a prestack.
* `LanglandsStatement.IsLocalSystemDictionary.extendsOver`: isomorphisms extend.
* `LanglandsStatement.IsLocalSystemDictionary.exists_finite_hom`: the graph is finite on charts.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry ClassicalLanglands
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.CoarseFunctor
open scoped PowerSeries LaurentSeries

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {Y : Prestack k} {P : ClassicalPrestack k}
  (η : P.animatedPoints ⟶ Y.obj)
  (hη : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) Y.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
      η.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w η).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

include hη in
/-- An edge to the image of a point of a prestack in groupoids, read between images. -/
theorem exists_hom_of_edges {c b : DiscretePoint Y.proj} {C B : P.obj}
    (δ : Edge (imagePoint η C) c.pt) (γ : Edge (imagePoint η B) b.pt)
    [IsIso (DiscretePoint.hom (x := discreteImage η B) (y := b) γ)] (v : Edge c.pt b.pt) :
    ∃ m : C ⟶ B, homotopyHom (imageEdge η m) ≫ homotopyHom γ = homotopyHom δ ≫ homotopyHom v := by
  have := animatedAlgebras.quasicategory k
  have hq : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  have : Quasicategory Y.obj.left := hq
  have hff := isFullyFaithful_of_isWeakEquivalence_fibres Y.property η hη
  have iγ : IsIso (homotopyHom γ) := (CoreKan.isInvertibleEdge_iff_isIso _).1
    (DiscretePoint.isInvertibleEdge Y.property (x := discreteImage η B) (y := b) γ)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (homotopyHom δ ≫ homotopyHom v ≫ inv (homotopyHom γ))
  obtain ⟨m, hm⟩ := exists_homotopyHom_imageEdge_eq hff e
  exact ⟨m, by rw [hm]; exact (congrArg (· ≫ homotopyHom γ) he).trans (by simp)⟩

include hη in
/-- **Dictionaries carry the extension of isomorphisms.** -/
theorem extendsOver_of_dictionary {A : P.obj} {R T : CommAlgCat.{u} k} {φ : R ⟶ T}
    (h : ∀ ⦃B C D : P.obj⦄ (_ : A ⟶ B) (m : B ⟶ D) (n : C ⟶ D) (e : P.p.obj B ≅ R)
      (e' : P.p.obj C ≅ R) (e'' : P.p.obj D ≅ T), P.p.map m ≫ e''.hom = e.hom ≫ φ →
        P.p.map n ≫ e''.hom = e'.hom ≫ φ → ∃ i : C ⟶ B, P.p.map i ≫ e.hom = e'.hom ∧ i ≫ m = n) :
    ExtendsOver φ (pointSlice.toBase Y (imagePoint η A)) := by
  have := animatedAlgebras.quasicategory k
  have hq : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  have : Quasicategory Y.obj.left := hq
  intro a y b u u' hu hu'
  have src : ∀ {p q : Y.points _⦋0⦌} (v : Edge p q), Y.proj.app _ v.edge = (discreteEdge φ).edge →
      Y.proj.app _ p = discreteVertex R := fun v hv =>
    (v.map Y.proj).src_eq.symm.trans ((congrArg _ hv).trans (discreteEdge φ).src_eq)
  let a' : DiscretePoint Y.proj := ⟨_, R, src u hu⟩
  let y' : DiscretePoint Y.proj := ⟨y, R, src u' hu'⟩
  let b' : DiscretePoint Y.proj :=
    ⟨b, T, (u.map Y.proj).tgt_eq.symm.trans ((congrArg _ hu).trans (discreteEdge φ).tgt_eq)⟩
  obtain ⟨B, α, hα⟩ := exists_edge_discreteImage η hη a'
  obtain ⟨C, β, hβ⟩ := exists_edge_discreteImage η hη y'
  obtain ⟨D, γ, hγ⟩ := exists_edge_discreteImage η hη b'
  have iα : IsIso (homotopyHom α) := (CoreKan.isInvertibleEdge_iff_isIso _).1
    (DiscretePoint.isInvertibleEdge Y.property (x := discreteImage η B) (y := a') α)
  have iβ : IsIso (homotopyHom β) := (CoreKan.isInvertibleEdge_iff_isIso _).1
    (DiscretePoint.isInvertibleEdge Y.property (x := discreteImage η C) (y := y') β)
  obtain ⟨p, -⟩ := exists_hom_of_edges η hη (c := discreteImage η A) (b := a')
    (Edge.id (imagePoint η A)) α (slicePointEdge a)
  obtain ⟨m, hm⟩ := exists_hom_of_edges η hη (c := a') (b := b') α γ u
  obtain ⟨n, hn⟩ := exists_hom_of_edges η hη (c := y') (b := b') β γ u'
  have em := hom_comp_hom_eq (x := discreteImage η B) (y := discreteImage η D) (y' := a') (z := b')
    hm
  have en := hom_comp_hom_eq (x := discreteImage η C) (y := discreteImage η D) (y' := y') (z := b')
    hn
  rw [hom_imageEdge, DiscretePoint.hom_eq_of_edge (x := a') (y := b') hu] at em
  rw [hom_imageEdge, DiscretePoint.hom_eq_of_edge (x := y') (y := b') hu'] at en
  obtain ⟨i, hi, him⟩ := h p m n (asIso (DiscretePoint.hom (x := discreteImage η B) (y := a') α))
    (asIso (DiscretePoint.hom (x := discreteImage η C) (y := y') β))
    (asIso (DiscretePoint.hom (x := discreteImage η D) (y := b') γ)) em en
  obtain ⟨τ, hτ⟩ := TwoCells.exists_homMk_eq
    (inv (homotopyHom β) ≫ homotopyHom (imageEdge η i) ≫ homotopyHom α)
  have eτ : homotopyHom β ≫ homotopyHom τ = homotopyHom (imageEdge η i) ≫ homotopyHom α :=
    (congrArg (homotopyHom β ≫ ·) hτ).trans (by simp)
  have e := hom_comp_hom_eq (x := discreteImage η C) (y := y') (y' := discreteImage η B) (z := a')
    eτ
  rw [hom_imageEdge] at e
  have hτ' : DiscretePoint.hom (x := y') (y := a') τ = 𝟙 R :=
    (cancel_epi (DiscretePoint.hom (x := discreteImage η C) (y := y') β)).1
      (e.trans (hi.trans (Category.comp_id _).symm))
  obtain ⟨θ, hθ, ⟨t⟩⟩ := DiscretePoint.exists_edge_over Y.property (x := y') (y := a') τ
  refine ⟨θ, hθ.trans (by rw [hτ']), (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  have hθτ : homotopyHom θ = homotopyHom τ := by
    refine Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩)
    exact ((congrArg (· ≫ homotopyHom θ) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _)).symm
  refine (cancel_epi (homotopyHom β)).1 ?_
  change homotopyHom β ≫ homotopyHom θ ≫ homotopyHom u = homotopyHom β ≫ homotopyHom u'
  rw [hθτ, ← Category.assoc, eτ, Category.assoc, ← hm, ← Category.assoc,
    ← homotopyHom_imageEdge_comp, him, hn]

end MainEquivalence

namespace LanglandsStatement

section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- Bundles with connection over ordinary algebras, as a prestack in groupoids. -/
def classicalLocalSystems : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (localSystemAlgebras X H)
  exists_lift a S g := by
    let g' : a.obj.toBunPoint.algebra ⟶ S := g
    obtain ⟨C, m, hm⟩ := a.obj.exists_lift g'
    exact ⟨⟨C, trivial⟩, ObjectProperty.homMk m, IsHomLift.of_fac' _ _ _ rfl
      (IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) g' m)
      (IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) g' m :)⟩
  isStronglyCocartesian {a b} φ := ClassicalPrestack.isStronglyCocartesian_of_unique _ φ
    fun {c} w g h => by
      obtain ⟨χ, ⟨hχ, hc⟩, huniq⟩ := LocalSystemPoint.existsUnique_factor φ.hom g.hom w h.symm
      exact ⟨ObjectProperty.homMk χ, ⟨hχ, ObjectProperty.hom_ext _ hc⟩, fun χ' h' =>
        ObjectProperty.hom_ext _ (huniq χ'.hom ⟨h'.1, congrArg (·.hom) h'.2⟩)⟩

end

namespace IsLocalSystemDictionary

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- **Isomorphisms with members of a family of local systems extend** in the stack of local systems
if they extend as isomorphisms of bundles with connection. -/
theorem extendsOver [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [Algebra.FiniteType k H]
    {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {R T : Type u} [CommRing R]
    [Algebra k R] [CommRing T] [Algebra k T] {φ : R →ₐ[k] T} (hφ : Function.Injective φ)
    (h : ∀ ⦃σ τ ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))⦄
      (e : σ.toBunPoint.algebra ≃ₐ[k] R) (e' : τ.toBunPoint.algebra ≃ₐ[k] R)
      (e'' : ρ.toBunPoint.algebra ≃ₐ[k] T) (m : σ ⟶ ρ) (n : τ ⟶ ρ),
      (∀ x, e'' (m.toBunHom.map.hom x) = φ (e x)) →
      (∀ x, e'' (n.toBunHom.map.hom x) = φ (e' x)) → (A ⟶ σ) → ∃ i : τ ⟶ σ, i ≫ m = n) :
    MainEquivalence.ExtendsOver (CommAlgCat.ofHom φ) (localSystemMap f A) := by
  have hw (R : CommAlgCat.{u} k) := isWeakEquivalence_fibre_of_fibreFamily
    (P := classicalLocalSystems X H) f R (hf.2 R)
  have : Mono (CommAlgCat.ofHom φ) := ConcreteCategory.mono_of_injective _ hφ
  intro a y b
  refine MainEquivalence.extendsOver_of_dictionary (P := classicalLocalSystems X H) f hw
    (A := ⟨A, trivial⟩) fun B C D p m n e e' e'' hm hn => ?_
  obtain ⟨i, hi⟩ := h (CommAlgCat.algEquivOfIso e) (CommAlgCat.algEquivOfIso e')
    (CommAlgCat.algEquivOfIso e'') m.hom n.hom
    (fun x => congrArg (fun g : B.obj.toBunPoint.algebra ⟶ CommAlgCat.of k T => g.hom x) hm)
    (fun x => congrArg (fun g : C.obj.toBunPoint.algebra ⟶ CommAlgCat.of k T => g.hom x) hn) p.hom
  let i' : C ⟶ B := ObjectProperty.homMk i
  have hi' : i' ≫ m = n := ObjectProperty.hom_ext _ hi
  refine ⟨i', (cancel_mono (CommAlgCat.ofHom φ)).1 ?_, hi'⟩
  rw [Category.assoc, ← hm, ← hn, ← hi', Functor.map_comp, Category.assoc]

/-- **The graph of a family of local systems is finite on charts** of the stack of connections with
poles if isomorphisms with its members over formal arcs extend. -/
theorem exists_finite_hom [IsSmoothProjectiveCurve X.hom] [Algebra.Smooth k H]
    (hη : IsClassifyingStack k H η)
    {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
    {P : PoleChart X} (hP : P.IsAdapted) {ι : Type (u + 1)}
    {u : ι → (P.bundleStack BG).points _⦋0⦌} (h : P.MeetsLocalSystems BG u)
    (hY : IsSmoothStack (P.openPole BG u))
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    [Algebra.Smooth k A.toBunPoint.algebra]
    (hA : ∀ ⦃σ τ ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))⦄
      (e : σ.toBunPoint.algebra ≃ₐ[k] k⟦X⟧) (e' : τ.toBunPoint.algebra ≃ₐ[k] k⟦X⟧)
      (e'' : ρ.toBunPoint.algebra ≃ₐ[k] k⸨X⸩) (m : σ ⟶ ρ) (n : τ ⟶ ρ),
      (∀ x, e'' (m.toBunHom.map.hom x) = algebraMap k⟦X⟧ k⸨X⸩ (e x)) →
      (∀ x, e'' (n.toBunHom.map.hom x) = algebraMap k⟦X⟧ k⸨X⸩ (e' x)) →
        (A ⟶ σ) → ∃ i : τ ⟶ σ, i ≫ m = n)
    (w : DiscretePoint (Prestack.prod (pointSlice (localSystems X BG) (localSystemPoint f A).pt)
      (P.openPole BG u)).proj) (hw : IsSmoothPoint _ w.pt) :
    ∃ (q : DiscretePoint (chartBaseChange w
        (Prestack.prod.lift (𝟙 _) (localSystemMap f A ≫ toOpenPole h))).hom)
      (e : Edge (DiscretePoint.identity w).pt ((pullback.fst (chartMap (Prestack.prod _ _) w.pt)
        (Hom.points (pathReplacement.proj
          (Prestack.prod.lift (𝟙 _) (localSystemMap f A ≫ toOpenPole h))))).app _ q.pt)),
      IsStronglyInitial q.pt ∧
        (DiscretePoint.hom (x := DiscretePoint.identity w) (y := q.map _ rfl) e).hom.Finite := by
  have hφ : Function.Injective (Algebra.algHom k k⟦X⟧ k⸨X⸩) := IsFractionRing.injective k⟦X⟧ k⸨X⸩
  have hs : MainEquivalence.ExtendsOver (CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩))
      (localSystemMap f A ≫ toOpenPole h) :=
    MainEquivalence.ExtendsOver.comp (fun {_ _ _} => hf.extendsOver A hφ hA)
      (MainEquivalence.factorsOver_toOpenPole hP hη h hφ)
  have hS : Algebra.Smooth k (localSystemPoint f A).R := ‹Algebra.Smooth k A.toBunPoint.algebra›
  have := pointSlice.quasicategory_base (localSystems X BG)
  refine MainEquivalence.ExtendsOver.exists_finite_hom hY
    (x := pointSlice.identityPoint _ _) (HomInitial.isStronglyInitial_identity _) ?_
    (fun {_ _ _} => hs) w hw
  have hx : (pointSlice (localSystems X BG) (localSystemPoint f A).pt).proj.app _
      (pointSlice.identityPoint _ _) = discreteVertex (localSystemPoint f A).R :=
    (DiscretePoint.identity (localSystemPoint f A)).over
  rw [hx]
  exact ⟨discreteEdge (CommAlgCat.ofHom (Algebra.ofId k _)),
    isSmooth_discreteEdge (RingHom.smooth_algebraMap.2 hS)⟩

end IsLocalSystemDictionary

end LanglandsStatement
