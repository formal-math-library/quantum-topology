import Canon.Lemmas.MainEquivalence.Action.Proofs.ColourValues
import Canon.Lemmas.MainEquivalence.Action.Proofs.GlobalSections
import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledLanglands
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.RepresentationIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.OneLabel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsLeftAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.PoleNilpotence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.RightAdjoints

/-!
# Crystals that a Langlands functor kills

A class of half-twisted crystals on the stack of bundles may be closed under the integrals over the
curve of its values under representations of the dual group at a moving point, twisted by crystals
on the curve.  If its crystals have no vacuum coefficient, a Langlands functor kills them.

Indeed, colours detect sheaves on local systems, one label after the other.  The left adjoint of the
Langlands functor takes products with a colour to such integrals, and these have right adjoints of
the same kind.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_hom_of_colourIntegrals`: products with one colour.
* `SatakeTheory.MainEquivalence.isZero_langlands_of_colourIntegrals`: what the functor kills.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory ClassicalLanglands
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ComoduleComplex InfinityCat LanglandsTheory
  LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
  SatakeTheory.Tori SSet LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor.Vanishing
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Sheaves on local systems map to the fibre of the part without scalars of their family. -/
private theorem exists_toPlainFibre {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] (BG : Prestack k) :
    ∃ j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
        (fibre (plainProj (spectralFamily.proj X BG))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}),
      j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
        spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι := by
  have hv : (nerveMap PlainOperator.toHecke).app (op ⦋0⦌)
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) =
        nerveEquiv.symm (HeckeActionOperad.moduleObject 0) := ComposableArrows.ext₀ rfl
  have e : (spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι) ≫ spectralFamily.proj X BG =
      SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)) ≫
        nerveMap PlainOperator.toHecke := by
    ext n x
    obtain ⟨f, hf⟩ := ((spectralFamily.fromSheaves X BG).app n x).2
    have hf' : f = (SimplexCategory.const n.unop ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    subst hf'
    refine hf.symm.trans ?_
    rw [← hv]
    rfl
  refine ⟨Subcomplex.lift (pullback.lift _ _ e) ?_, ?_⟩
  · rintro n _ ⟨x, rfl⟩
    exact ⟨_, (congrArg (fun f => f.app n x) (pullback.lift_snd _ _ e)).symm⟩
  · exact pullback.lift_fst _ _ e

/-- Maps in the homotopy category of a quasicategory are classes of edges. -/
private theorem exists_homMk_eq {D : SSet.{u}} [Quasicategory D]
    {x y : ((truncation 2).obj D).HomotopyCategory} (f : x ⟶ y) :
    ∃ e : Truncated.Edge x.as.as y.as.as, Truncated.HomotopyCategory.homMk e = f := by
  let W : MorphismProperty ((truncation 2).obj D).HomotopyCategory := fun x y f =>
    ∃ e : Truncated.Edge x.as.as y.as.as, Truncated.HomotopyCategory.homMk e = f
  have : W.IsMultiplicative :=
    { id_mem := fun x => ⟨Truncated.Edge.id _, Truncated.HomotopyCategory.homMk_id _⟩
      comp_mem := by
        rintro _ _ _ _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
        obtain ⟨⟨e'', h⟩⟩ := Truncated.Quasicategory₂.fill21 e e'
        exact ⟨e'', (Truncated.HomotopyCategory.homMk_comp_homMk h).symm⟩ }
  have h : W = ⊤ := Truncated.HomotopyCategory.morphismProperty_eq_top fun e => ⟨e, rfl⟩
  change W f
  rw [h]
  trivial

/-- A simplicial set that is trivially fibred over the point has a vertex. -/
private theorem nonempty_of_trivialFibrations {K : SSet.{u}}
    (h : trivialFibrations (SemiCartesianMonoidalCategory.toUnit K)) : Nonempty (K _⦋0⦌) := by
  have : HasLiftingProperty (boundary.{u} 0).ι (SemiCartesianMonoidalCategory.toUnit K) :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  have e : boundary.{u} 0 = ⊥ := boundary_zero
  let m : (boundary.{u} 0 : SSet.{u}) ⟶ K :=
    eqToHom (by rw [e]) ≫ Subcomplex.isInitialBot.to K
  have sq : CommSq m (boundary.{u} 0).ι (SemiCartesianMonoidalCategory.toUnit K)
      (SemiCartesianMonoidalCategory.toUnit _) :=
    ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨SSet.yonedaEquiv sq.lift⟩

/-- Equal maps of types have equal values. -/
private theorem hom_congr {A B : Type u} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x := by
  subst h
  rfl

/-- Maps to the interval are equal if they agree on vertices. -/
private theorem interval_hom_ext {n : ℕ} {a b : ⦋n⦌ ⟶ ⦋1⦌}
    (h : ∀ i : Fin (n + 1), SimplexCategory.Hom.toOrderHom a i =
      SimplexCategory.Hom.toOrderHom b i) : a = b :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))

/-- The simplex of the interval of a map. -/
private abbrev interval {n : ℕ} (a : ⦋n⦌ ⟶ ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋n⦌ :=
  SSet.stdSimplex.objEquiv.symm a

private theorem δ_interval {n : ℕ} {j : Fin (n + 2)} {a : ⦋n + 1⦌ ⟶ ⦋1⦌} {b : ⦋n⦌ ⟶ ⦋1⦌}
    (h : SimplexCategory.δ j ≫ a = b) :
    (Δ[1] : SSet.{u}).δ j (interval a) = interval b := by
  subst h
  rfl

private theorem δ_map {A D : SSet.{u}} (F : A ⟶ D) {n : ℕ} {j : Fin (n + 2)} {x : A _⦋n + 1⦌}
    {x' : A _⦋n⦌} (h : A.δ j x = x') :
    D.δ j (F.app (op ⦋n + 1⦌) x) = F.app (op ⦋n⦌) x' := by
  subst h
  exact (SSet.δ_naturality_apply _ _ _).symm

private theorem δ_pair {A B D : SSet.{u}} (F : A ⊗ B ⟶ D) {n : ℕ} {j : Fin (n + 2)}
    {x : A _⦋n + 1⦌} {y : B _⦋n + 1⦌} {x' : A _⦋n⦌} {y' : B _⦋n⦌} (hx : A.δ j x = x')
    (hy : B.δ j y = y') :
    D.δ j (F.app (op ⦋n + 1⦌) (x, y)) = F.app (op ⦋n⦌) (x', y') := by
  subst hx
  subst hy
  exact (hom_congr (F.naturality (SimplexCategory.δ j).op) (x, y)).symm

private theorem map_point (D : SSet.{u}) (a : ⦋0⦌ ⟶ ⦋0⦌) (x : D _⦋0⦌) : D.map a.op x = x := by
  obtain rfl : a = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  exact hom_congr (D.map_id (op ⦋0⦌)) x

private theorem δ_σ (D : SSet.{u}) (j : Fin 2) (x : D _⦋0⦌) :
    D.δ j (D.σ (0 : Fin 1) x) = x :=
  (hom_congr (D.map_comp (SimplexCategory.σ (0 : Fin 1)).op (SimplexCategory.δ j).op) x).symm.trans
    (map_point D (SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin 1)) x)

/-- Every vertex has an edge to a terminal one. -/
private theorem exists_edge_of_isHomTerminal {P : SSet.{u}} {v : P _⦋0⦌} (hv : P.IsHomTerminal v)
    (w : P _⦋0⦌) : ∃ ε : P _⦋1⦌, P.δ (1 : Fin 2) ε = w ∧ P.δ (0 : Fin 2) ε = v := by
  obtain ⟨q⟩ := nonempty_of_trivialFibrations (hv w)
  let p : P.homSpace w v ⟶ (ihom Δ[1]).obj P := pullback.fst _ _
  let r := p.app (op ⦋0⦌) q
  have hr := congrArg (fun f => f.app (op ⦋0⦌) q) (pullback.condition (f :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 ((ihom Δ[1]).obj P)) ≫ (ihom.ev Δ[1]).app P)
      (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
        (𝟙 ((ihom Δ[1]).obj P)) ≫ (ihom.ev Δ[1]).app P))
    (g := CartesianMonoidalCategory.lift (SSet.const w) (SSet.const v)))
  let I : SSet.{u} := (ihom Δ[1]).obj P
  let ev : (Δ[1] : SSet.{u}) ⊗ I ⟶ P := (ihom.ev Δ[1]).app P
  have r₀ : ev.app (op ⦋0⦌) ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : I ⟶ Δ[1]).app (op ⦋0⦌) r,
      r) = w :=
    (congrArg (Prod.fst (α := P _⦋0⦌) (β := P _⦋0⦌)) hr).trans (SSet.const_app_vertex w w)
  have r₁ : ev.app (op ⦋0⦌) ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : I ⟶ Δ[1]).app (op ⦋0⦌) r,
      r) = v :=
    (congrArg (Prod.snd (α := P _⦋0⦌) (β := P _⦋0⦌)) hr).trans (SSet.const_app_vertex v v)
  have t₀ : (Δ[1] : SSet.{u}).δ (1 : Fin 2) (interval (𝟙 ⦋1⦌)) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : I ⟶ Δ[1]).app (op ⦋0⦌) r :=
    SSet.stdSimplex.objEquiv.injective (interval_hom_ext fun i => by fin_cases i; rfl)
  have t₁ : (Δ[1] : SSet.{u}).δ (0 : Fin 2) (interval (𝟙 ⦋1⦌)) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : I ⟶ Δ[1]).app (op ⦋0⦌) r :=
    SSet.stdSimplex.objEquiv.injective (interval_hom_ext fun i => by fin_cases i; rfl)
  exact ⟨ev.app (op ⦋1⦌) (interval (𝟙 ⦋1⦌), I.σ (0 : Fin 1) r),
    (δ_pair ev t₀ (δ_σ I 1 r)).trans r₀, (δ_pair ev t₁ (δ_σ I 0 r)).trans r₁⟩

/-- The homotopy of the objects over `d` starts at their images. -/
private theorem ι₀_homotopy {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌) :
    ι₀ ≫ overObjects.homotopy (𝟙 (overObjects F d)) = overObjects.base F d ≫ F := by
  have h : ι₀ ≫ altSliceOver.cocone d = altSliceOver.forget (SSet.yonedaEquiv.symm d) := by
    ext n x
    exact congrArg (fun f => f.app n (stdSimplex.objEquiv.symm (𝟙 _),
      stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) x.2.1
  refine Eq.trans ?_ (pullback.condition (f := F)
    (g := altSliceOver.forget (SSet.yonedaEquiv.symm d))).symm
  exact congrArg (pullback.snd F (altSliceOver.forget (SSet.yonedaEquiv.symm d)) ≫ ·) h

/-- The homotopy of the objects over `d` ends at `d`. -/
private theorem ι₁_homotopy {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌) :
    ι₁ ≫ overObjects.homotopy (𝟙 (overObjects F d)) = SSet.const d := by
  have h : ι₁ ≫ altSliceOver.cocone d = SSet.const d := by
    ext n x
    exact congrArg (fun f => f.app n (stdSimplex.objEquiv.symm (𝟙 _),
      stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) x.2.2
  exact congrArg (pullback.snd F (altSliceOver.forget (SSet.yonedaEquiv.symm d)) ≫ ·) h

private theorem homotopy_zero {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌) {n : ℕ}
    (p : (overObjects F d : SSet.{u}) _⦋n⦌) :
    (overObjects.homotopy (𝟙 (overObjects F d))).app (op ⦋n⦌)
      (p, interval (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0)) =
        F.app (op ⦋n⦌) ((overObjects.base F d).app (op ⦋n⦌) p) := by
  have e : interval (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) =
      Prod.snd (α := (overObjects F d : SSet.{u}) _⦋n⦌) (β := (Δ[1] : SSet.{u}) _⦋n⦌)
        ((ι₀ : overObjects F d ⟶ overObjects F d ⊗ Δ[1]).app (op ⦋n⦌) p) :=
    SSet.stdSimplex.objEquiv.injective (interval_hom_ext fun _ => rfl)
  have h := congrArg (fun f => f.app (op ⦋n⦌) p) (ι₀_homotopy F d)
  exact (congrArg (fun t : (Δ[1] : SSet.{u}) _⦋n⦌ =>
    (overObjects.homotopy (𝟙 (overObjects F d))).app (op ⦋n⦌) (p, t)) e).trans h

private theorem homotopy_one {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌) {n : ℕ}
    (p : (overObjects F d : SSet.{u}) _⦋n⦌) :
    (overObjects.homotopy (𝟙 (overObjects F d))).app (op ⦋n⦌)
      (p, interval (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1)) =
        (SSet.const d : overObjects F d ⟶ D).app (op ⦋n⦌) p := by
  have e : interval (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) =
      Prod.snd (α := (overObjects F d : SSet.{u}) _⦋n⦌) (β := (Δ[1] : SSet.{u}) _⦋n⦌)
        ((ι₁ : overObjects F d ⟶ overObjects F d ⊗ Δ[1]).app (op ⦋n⦌) p) :=
    SSet.stdSimplex.objEquiv.injective (interval_hom_ext fun _ => rfl)
  have h := congrArg (fun f => f.app (op ⦋n⦌) p) (ι₁_homotopy F d)
  exact (congrArg (fun t : (Δ[1] : SSet.{u}) _⦋n⦌ =>
    (overObjects.homotopy (𝟙 (overObjects F d))).app (op ⦋n⦌) (p, t)) e).trans h

/-- Maps from a product of points are equal if they agree on vertices. -/
private theorem ext_point {D : SSet.{u}} {f g : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ D}
    (h : ∀ q, f.app (op ⦋0⦌) q = g.app (op ⦋0⦌) q) : f = g := by
  have e {n : SimplexCategoryᵒᵖ} (y y' : (Δ[0] : SSet.{u}).obj n) : y = y' :=
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  ext n x
  let a : op ⦋0⦌ ⟶ n := (SimplexCategory.const n.unop ⦋0⦌ 0).op
  let b : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  let q := ((Δ[0] : SSet.{u}) ⊗ Δ[0]).map b x
  have hx : ((Δ[0] : SSet.{u}) ⊗ Δ[0]).map a q = x :=
    Prod.ext (α := (Δ[0] : SSet.{u}).obj n) (β := (Δ[0] : SSet.{u}).obj n) (e _ _) (e _ _)
  have hf : f.app n x = D.map a (f.app (op ⦋0⦌) q) :=
    (congrArg (fun y => f.app n y) hx.symm).trans (hom_congr (f.naturality a) q)
  have hg : g.app n x = D.map a (g.app (op ⦋0⦌) q) :=
    (congrArg (fun y => g.app n y) hx.symm).trans (hom_congr (g.naturality a) q)
  exact hf.trans ((congrArg (fun y => D.map a y) (h q)).trans hg.symm)

/-- An edge to `d` from the image of an object is an object over `d`. -/
private theorem exists_overObjects {C D : SSet.{u}} (F : C ⟶ D) {d : D _⦋0⦌} {o : C _⦋0⦌}
    (φ : D _⦋1⦌) (h₀ : D.δ (1 : Fin 2) φ = F.app (op ⦋0⦌) o) (h₁ : D.δ (0 : Fin 2) φ = d) :
    ∃ w : (overObjects F d : SSet.{u}) _⦋0⦌, (overObjects.base F d).app (op ⦋0⦌) w = o ∧
      (overObjects.homotopy (𝟙 (overObjects F d))).app (op ⦋1⦌)
        ((overObjects F d).σ (0 : Fin 1) w, interval (𝟙 ⦋1⦌)) = φ := by
  have c₀ : ι₀ ≫ (SemiCartesianMonoidalCategory.snd ((Δ[0] : SSet.{u}) ⊗ Δ[0]) Δ[1] ≫
      SSet.yonedaEquiv.symm φ) = SemiCartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) Δ[0] ≫
        SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) o) := by
    refine ext_point fun q => ?_
    have t : SSet.stdSimplex.objEquiv (Prod.snd (α := ((Δ[0] : SSet.{u}) ⊗ Δ[0]) _⦋0⦌)
        (β := (Δ[1] : SSet.{u}) _⦋0⦌) ((ι₀ : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ _).app (op ⦋0⦌) q)) =
          SimplexCategory.δ (1 : Fin 2) := interval_hom_ext fun i => by fin_cases i; rfl
    exact (congrArg (fun a : ⦋0⦌ ⟶ ⦋1⦌ => D.map a.op φ) t).trans (h₀.trans (map_point D
      (SSet.stdSimplex.objEquiv (Prod.fst (α := (Δ[0] : SSet.{u}) _⦋0⦌)
        (β := (Δ[0] : SSet.{u}) _⦋0⦌) q)) _).symm)
  have c₁ : ι₁ ≫ (SemiCartesianMonoidalCategory.snd ((Δ[0] : SSet.{u}) ⊗ Δ[0]) Δ[1] ≫
      SSet.yonedaEquiv.symm φ) = SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[0] ≫
        SSet.yonedaEquiv.symm d := by
    refine ext_point fun q => ?_
    have t : SSet.stdSimplex.objEquiv (Prod.snd (α := ((Δ[0] : SSet.{u}) ⊗ Δ[0]) _⦋0⦌)
        (β := (Δ[1] : SSet.{u}) _⦋0⦌) ((ι₁ : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ _).app (op ⦋0⦌) q)) =
          SimplexCategory.δ (0 : Fin 2) := interval_hom_ext fun i => by fin_cases i; rfl
    exact (congrArg (fun a : ⦋0⦌ ⟶ ⦋1⦌ => D.map a.op φ) t).trans (h₁.trans (map_point D
      (SSet.stdSimplex.objEquiv (Prod.snd (α := (Δ[0] : SSet.{u}) _⦋0⦌)
        (β := (Δ[0] : SSet.{u}) _⦋0⦌) q)) _).symm)
  let s : {G : ((Δ[0] ⊗ Δ[0]) ⊗ Δ[1] ⟶ D) × (Δ[0] ⟶ D) //
      ι₀ ≫ G.1 = SemiCartesianMonoidalCategory.fst Δ[0] Δ[0] ≫ G.2 ∧
      ι₁ ≫ G.1 = SemiCartesianMonoidalCategory.snd Δ[0] Δ[0] ≫ SSet.yonedaEquiv.symm d} :=
    ⟨(SemiCartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm φ,
      SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) o)), c₀, c₁⟩
  let s₁ : (altSliceOver (SSet.yonedaEquiv.symm d) : SSet.{u}) _⦋0⦌ := s
  have a₁ : SSet.yonedaEquiv (SSet.yonedaEquiv.symm o ≫ F) = F.app (op ⦋0⦌) o :=
    congrArg (fun x : C _⦋0⦌ => F.app (op ⦋0⦌) x) (SSet.yonedaEquiv.apply_symm_apply o)
  have a₂ : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s₁ ≫
      altSliceOver.forget (SSet.yonedaEquiv.symm d)) =
        (altSliceOver.forget (SSet.yonedaEquiv.symm d)).app (op ⦋0⦌) s₁ :=
    congrArg (fun x : (altSliceOver (SSet.yonedaEquiv.symm d) : SSet.{u}) _⦋0⦌ =>
      (altSliceOver.forget (SSet.yonedaEquiv.symm d)).app (op ⦋0⦌) x)
        (SSet.yonedaEquiv.apply_symm_apply s₁)
  have a₃ : (altSliceOver.forget (SSet.yonedaEquiv.symm d)).app (op ⦋0⦌) s₁ = F.app (op ⦋0⦌) o :=
    SSet.yonedaEquiv.apply_symm_apply (F.app (op ⦋0⦌) o)
  have hs : SSet.yonedaEquiv.symm o ≫ F =
      SSet.yonedaEquiv.symm s₁ ≫ altSliceOver.forget (SSet.yonedaEquiv.symm d) :=
    SSet.yonedaEquiv.injective (a₁.trans (a₃.symm.trans a₂.symm))
  let w : (overObjects F d : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift _ _ hs)
  have b₁ : (overObjects.base F d).app (op ⦋0⦌) w = o :=
    (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ C => SSet.yonedaEquiv f)
      (pullback.lift_fst _ _ hs)).trans (SSet.yonedaEquiv.apply_symm_apply o)
  have b₂ : (pullback.snd F (altSliceOver.forget (SSet.yonedaEquiv.symm d))).app (op ⦋0⦌) w = s₁ :=
    (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm d) =>
      SSet.yonedaEquiv f) (pullback.lift_snd _ _ hs)).trans (SSet.yonedaEquiv.apply_symm_apply s₁)
  have b₃ : (pullback.snd F (altSliceOver.forget (SSet.yonedaEquiv.symm d))).app (op ⦋1⦌)
      ((overObjects F d).σ (0 : Fin 1) w) =
        (altSliceOver (SSet.yonedaEquiv.symm d)).σ (0 : Fin 1) s₁ :=
    (hom_congr ((pullback.snd F (altSliceOver.forget (SSet.yonedaEquiv.symm d))).naturality
      (SimplexCategory.σ (0 : Fin 1)).op) w).trans
        (congrArg (fun y : (altSliceOver (SSet.yonedaEquiv.symm d) : SSet.{u}) _⦋0⦌ =>
          (altSliceOver (SSet.yonedaEquiv.symm d)).σ (0 : Fin 1) y) b₂)
  refine ⟨w, b₁, ?_⟩
  exact (congrArg (fun y : (altSliceOver (SSet.yonedaEquiv.symm d) : SSet.{u}) _⦋1⦌ =>
    (altSliceOver.cocone d).app (op ⦋1⦌) (y, interval (𝟙 ⦋1⦌))) b₃).trans
      (hom_congr (D.map_id (op ⦋1⦌)) φ)

/-- The edges that give maps in the homotopy category. -/
private abbrev HoEdge (D : SSet.{u}) (x y : D _⦋0⦌) :=
  @Truncated.Edge ((truncation 2).obj D) x y

/-- The image of an edge. -/
private def mapEdge {C D : SSet.{u}} (F : C ⟶ D) {x y : C _⦋0⦌} (g : HoEdge C x y) :
    HoEdge D (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) where
  edge := F.app (op ⦋1⦌) g.edge
  src_eq := δ_map F (n := 0) (j := 1) (x := g.edge) (x' := x) g.src_eq
  tgt_eq := δ_map F (n := 0) (j := 0) (x := g.edge) (x' := y) g.tgt_eq

private theorem homMk_mapEdge_congr {C D : SSet.{u}} (F : C ⟶ D) {x y : C _⦋0⦌}
    {g g' : HoEdge C x y}
    (h : Truncated.HomotopyCategory.homMk g = Truncated.HomotopyCategory.homMk g') :
    Truncated.HomotopyCategory.homMk (mapEdge F g) =
      Truncated.HomotopyCategory.homMk (mapEdge F g') :=
  congrArg (SegalFibration.mapHo F).map h

private theorem overEdge_src {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌)
    (w : (overObjects F d : SSet.{u}) _⦋0⦌) :
    D.δ (1 : Fin 2) ((overObjects.homotopy (𝟙 (overObjects F d))).app (op ⦋1⦌)
      ((overObjects F d).σ (0 : Fin 1) w, interval (𝟙 ⦋1⦌))) =
        F.app (op ⦋0⦌) ((overObjects.base F d).app (op ⦋0⦌) w) := by
  have t : (Δ[1] : SSet.{u}).δ (1 : Fin 2) (interval (𝟙 ⦋1⦌)) =
      interval (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    δ_interval (interval_hom_ext (by decide))
  exact (δ_pair _ (δ_σ _ 1 w) t).trans (homotopy_zero F d w)

private theorem overEdge_tgt {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌)
    (w : (overObjects F d : SSet.{u}) _⦋0⦌) :
    D.δ (0 : Fin 2) ((overObjects.homotopy (𝟙 (overObjects F d))).app (op ⦋1⦌)
      ((overObjects F d).σ (0 : Fin 1) w, interval (𝟙 ⦋1⦌))) = d := by
  have t : (Δ[1] : SSet.{u}).δ (0 : Fin 2) (interval (𝟙 ⦋1⦌)) =
      interval (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
    δ_interval (interval_hom_ext (by decide))
  exact (δ_pair _ (δ_σ _ 0 w) t).trans ((homotopy_one F d w).trans (SSet.const_app_vertex d w))

/-- The edge to `d` of an object over `d`. -/
private def overEdge {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌)
    (w : (overObjects F d : SSet.{u}) _⦋0⦌) :
    HoEdge D (F.app (op ⦋0⦌) ((overObjects.base F d).app (op ⦋0⦌) w)) d where
  edge := (overObjects.homotopy (𝟙 (overObjects F d))).app (op ⦋1⦌)
    ((overObjects F d).σ (0 : Fin 1) w, interval (𝟙 ⦋1⦌))
  src_eq := overEdge_src F d w
  tgt_eq := overEdge_tgt F d w

/-- The constant maps of the interval, through the point. -/
private abbrev end₀ : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)

@[inherit_doc end₀]
private abbrev end₁ : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)

/-- Squares commute in the homotopy category. -/
private theorem homMk_comp_eq_of_square {D : SSet.{u}} (H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
    {x₀ x₁ x₂ x₃ : D _⦋0⦌} (b : HoEdge D x₀ x₁) (r : HoEdge D x₁ x₃) (l : HoEdge D x₀ x₂)
    (t : HoEdge D x₂ x₃)
    (hb : H.app (op ⦋1⦌) (interval (𝟙 ⦋1⦌), interval (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) = b.edge)
    (hr : H.app (op ⦋1⦌) (interval end₁, interval (𝟙 ⦋1⦌)) = r.edge)
    (hl : H.app (op ⦋1⦌) (interval end₀, interval (𝟙 ⦋1⦌)) = l.edge)
    (ht : H.app (op ⦋1⦌) (interval (𝟙 ⦋1⦌), interval (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) =
      t.edge) :
    Truncated.HomotopyCategory.homMk b ≫ Truncated.HomotopyCategory.homMk r =
      Truncated.HomotopyCategory.homMk l ≫ Truncated.HomotopyCategory.homMk t := by
  have i₀ : (Δ[1] : SSet.{u}).δ (1 : Fin 2) (interval (𝟙 ⦋1⦌)) =
      interval (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    δ_interval (interval_hom_ext (by decide))
  have i₁ : (Δ[1] : SSet.{u}).δ (0 : Fin 2) (interval (𝟙 ⦋1⦌)) =
      interval (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
    δ_interval (interval_hom_ext (by decide))
  have j₀ : (Δ[1] : SSet.{u}).δ (1 : Fin 2) (interval (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) =
      interval (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    δ_interval (interval_hom_ext (by decide))
  have j₁ : (Δ[1] : SSet.{u}).δ (0 : Fin 2) (interval end₁) =
      interval (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
    δ_interval (interval_hom_ext (by decide))
  have hs : D.δ (1 : Fin 2) (H.app (op ⦋1⦌) (interval (𝟙 ⦋1⦌), interval (𝟙 ⦋1⦌))) = x₀ :=
    (δ_pair H i₀ i₀).trans ((δ_pair H i₀ j₀).symm.trans
      ((congrArg (fun x : D _⦋1⦌ => D.δ (1 : Fin 2) x) hb).trans b.src_eq))
  have hs' : D.δ (0 : Fin 2) (H.app (op ⦋1⦌) (interval (𝟙 ⦋1⦌), interval (𝟙 ⦋1⦌))) = x₃ :=
    (δ_pair H i₁ i₁).trans ((δ_pair H j₁ i₁).symm.trans
      ((congrArg (fun x : D _⦋1⦌ => D.δ (0 : Fin 2) x) hr).trans r.tgt_eq))
  let m : HoEdge D x₀ x₃ :=
    { edge := H.app (op ⦋1⦌) (interval (𝟙 ⦋1⦌), interval (𝟙 ⦋1⦌))
      src_eq := hs
      tgt_eq := hs' }
  let s₀ : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 2)
  let s₁ : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (1 : Fin 2)
  have p₂ : (Δ[1] : SSet.{u}).δ (2 : Fin 3) (interval s₁) = interval (𝟙 ⦋1⦌) :=
    δ_interval (interval_hom_ext (by decide))
  have p₀ : (Δ[1] : SSet.{u}).δ (0 : Fin 3) (interval s₁) = interval end₁ :=
    δ_interval (interval_hom_ext (by decide))
  have p₀' : (Δ[1] : SSet.{u}).δ (0 : Fin 3) (interval s₁) =
      interval (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) :=
    δ_interval (interval_hom_ext (by decide))
  have p₁ : (Δ[1] : SSet.{u}).δ (1 : Fin 3) (interval s₁) = interval (𝟙 ⦋1⦌) :=
    δ_interval (interval_hom_ext (by decide))
  have q₂ : (Δ[1] : SSet.{u}).δ (2 : Fin 3) (interval s₀) =
      interval (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :=
    δ_interval (interval_hom_ext (by decide))
  have q₂' : (Δ[1] : SSet.{u}).δ (2 : Fin 3) (interval s₀) = interval end₀ :=
    δ_interval (interval_hom_ext (by decide))
  have q₀ : (Δ[1] : SSet.{u}).δ (0 : Fin 3) (interval s₀) = interval (𝟙 ⦋1⦌) :=
    δ_interval (interval_hom_ext (by decide))
  have q₁ : (Δ[1] : SSet.{u}).δ (1 : Fin 3) (interval s₀) = interval (𝟙 ⦋1⦌) :=
    δ_interval (interval_hom_ext (by decide))
  have u₂ := (δ_pair H p₂ q₂).trans hb
  have u₀ := (δ_pair H p₀ q₀).trans hr
  have u₁ := δ_pair H p₁ q₁
  have v₂ := (δ_pair H q₂' p₂).trans hl
  have v₀ := (δ_pair H q₀ p₀').trans ht
  have v₁ := δ_pair H q₁ p₁
  have lower : Truncated.Edge.CompStruct b r m :=
    { simplex := H.app (op ⦋2⦌) (interval s₁, interval s₀)
      d₂ := u₂
      d₀ := u₀
      d₁ := u₁ }
  have upper : Truncated.Edge.CompStruct l t m :=
    { simplex := H.app (op ⦋2⦌) (interval s₀, interval s₁)
      d₂ := v₂
      d₀ := v₀
      d₁ := v₁ }
  exact (Truncated.HomotopyCategory.homMk_comp_homMk lower).trans
    (Truncated.HomotopyCategory.homMk_comp_homMk upper).symm

/-- Edges to `d` from the image of a functor factor through a terminal object over `d`. -/
private theorem exists_factor_of_isHomTerminal {C D : SSet.{u}} (F : C ⟶ D) {d : D _⦋0⦌}
    {v : (overObjects F d : SSet.{u}) _⦋0⦌} (hv : (overObjects F d).IsHomTerminal v) {o : C _⦋0⦌}
    (φ : HoEdge D (F.app (op ⦋0⦌) o) d) :
    ∃ g : HoEdge C o ((overObjects.base F d).app (op ⦋0⦌) v),
      Truncated.HomotopyCategory.homMk φ = Truncated.HomotopyCategory.homMk (mapEdge F g) ≫
        Truncated.HomotopyCategory.homMk (overEdge F d v) := by
  obtain ⟨w, hwo, hw⟩ := exists_overObjects F (o := o) (d := d) φ.edge φ.src_eq φ.tgt_eq
  subst hwo
  obtain ⟨ε, hε₀, hε₁⟩ := exists_edge_of_isHomTerminal hv w
  have g₀ := δ_map (overObjects.base F d) hε₀
  have g₁ := δ_map (overObjects.base F d) hε₁
  let g : HoEdge C ((overObjects.base F d).app (op ⦋0⦌) w)
      ((overObjects.base F d).app (op ⦋0⦌) v) :=
    { edge := (overObjects.base F d).app (op ⦋1⦌) ε
      src_eq := g₀
      tgt_eq := g₁ }
  let P : SSet.{u} := overObjects F d
  let h : P ⊗ Δ[1] ⟶ D := overObjects.homotopy (𝟙 (overObjects F d))
  let ε' : (Δ[1] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm ε
  let H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D := ε' ▷ Δ[1] ≫ h
  have k : P.map (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op ε = ε := hom_congr (P.map_id (op ⦋1⦌)) ε
  have k₀ : P.map end₀.op ε = P.σ (0 : Fin 1) w :=
    (hom_congr (P.map_comp (SimplexCategory.δ (1 : Fin 2)).op
      (SimplexCategory.σ (0 : Fin 1)).op) ε).trans
        (congrArg (fun x : P _⦋0⦌ => P.σ (0 : Fin 1) x) hε₀)
  have k₁ : P.map end₁.op ε = P.σ (0 : Fin 1) v :=
    (hom_congr (P.map_comp (SimplexCategory.δ (0 : Fin 2)).op
      (SimplexCategory.σ (0 : Fin 1)).op) ε).trans
        (congrArg (fun x : P _⦋0⦌ => P.σ (0 : Fin 1) x) hε₁)
  have hb : H.app (op ⦋1⦌) (interval (𝟙 ⦋1⦌), interval (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) =
      (mapEdge F g).edge :=
    (congrArg (fun x : P _⦋1⦌ => h.app (op ⦋1⦌)
      (x, interval (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))) k).trans (homotopy_zero F d ε)
  have hr : H.app (op ⦋1⦌) (interval end₁, interval (𝟙 ⦋1⦌)) = (overEdge F d v).edge :=
    congrArg (fun x : P _⦋1⦌ => h.app (op ⦋1⦌) (x, interval (𝟙 ⦋1⦌))) k₁
  have hl : H.app (op ⦋1⦌) (interval end₀, interval (𝟙 ⦋1⦌)) = φ.edge :=
    (congrArg (fun x : P _⦋1⦌ => h.app (op ⦋1⦌) (x, interval (𝟙 ⦋1⦌))) k₀).trans hw
  let t : HoEdge D d d := @Truncated.Edge.id ((truncation 2).obj D) d
  have ht : H.app (op ⦋1⦌) (interval (𝟙 ⦋1⦌), interval (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) =
      t.edge :=
    (congrArg (fun x : P _⦋1⦌ => h.app (op ⦋1⦌)
      (x, interval (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1))) k).trans ((homotopy_one F d ε).trans
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => D.map f.op d) (SimplexCategory.isTerminalZero.hom_ext
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ (0 : Fin 1)))))
  have e : Truncated.HomotopyCategory.homMk t = 𝟙 _ := Truncated.HomotopyCategory.homMk_id _
  have s := homMk_comp_eq_of_square H (mapEdge F g) (overEdge F d v) φ t hb hr hl ht
  refine ⟨g, Eq.trans ?_ s.symm⟩
  exact ((congrArg (fun f => Truncated.HomotopyCategory.homMk φ ≫ f) e).trans
    (Category.comp_id _)).symm

/-- If a terminal object over `d` receives at most one map, so does `d`. -/
private theorem homMk_eq_of_isHomTerminal {C D : SSet.{u}} (F : C ⟶ D) {d : D _⦋0⦌}
    {v : (overObjects F d : SSet.{u}) _⦋0⦌} (hv : (overObjects F d).IsHomTerminal v) {o : C _⦋0⦌}
    (hz : ∀ g g' : HoEdge C o ((overObjects.base F d).app (op ⦋0⦌) v),
      Truncated.HomotopyCategory.homMk g = Truncated.HomotopyCategory.homMk g')
    (φ φ' : HoEdge D (F.app (op ⦋0⦌) o) d) :
    Truncated.HomotopyCategory.homMk φ = Truncated.HomotopyCategory.homMk φ' := by
  obtain ⟨g, hg⟩ := exists_factor_of_isHomTerminal F hv φ
  obtain ⟨g', hg'⟩ := exists_factor_of_isHomTerminal F hv φ'
  exact hg.trans ((congrArg (fun t => t ≫ Truncated.HomotopyCategory.homMk (overEdge F d v))
    (homMk_mapEdge_congr F (hz g g'))).trans hg'.symm)

/-- If the value of a right adjoint to pullback from the point is zero, then there are no maps from
the structure sheaf. -/
private theorem subsingleton_one_hom_of_isRightAdjointOn {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} {K : SSet.{u + 1}} {c : K ⟶ (QCoh Y : SSet.{u + 1})}
    {coeff : K ⟶ (QCoh (point k) : SSet.{u + 1})}
    (hR : IsRightAdjointOn (underlyingPullback (toPoint Y)) c coeff) {x : K _⦋0⦌}
    (hx : IsZero (hoObj (coeff.app (op ⦋0⦌) x) :
      StableHomotopy (isStableCategory_qcoh (point k)))) :
    Subsingleton ((1 : SheafClasses Y) ⟶ sheafClass (c.app (op ⦋0⦌) x)) := by
  have := (isStableCategory_qcoh Y).quasicategory
  obtain ⟨t, -, -, h⟩ := hR
  obtain ⟨v, hv, hb, -⟩ := h x
  have hx' : IsZero (hoObj ((overObjects.base (underlyingPullback (toPoint Y))
      (c.app (op ⦋0⦌) x)).app (op ⦋0⦌) v) : StableHomotopy (isStableCategory_qcoh (point k))) :=
    (congrArg (fun y : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌ =>
      IsZero (hoObj y : StableHomotopy (isStableCategory_qcoh (point k)))) hb).mpr hx
  have e : sheafClass ((underlyingPullback (toPoint Y)).app _ (structureSheaf (point k))) = 1 := by
    rw [← pullbackClass_sheafClass, sheafClass_structureSheaf, map_one]
  rw [← e]
  refine subsingleton_sheafClass_iff.2 ⟨fun f f' => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_homMk_eq (D := (QCoh Y : SSet.{u + 1})) f
  obtain ⟨φ', hφ'⟩ := exists_homMk_eq (D := (QCoh Y : SSet.{u + 1})) f'
  have hφφ' := homMk_eq_of_isHomTerminal (underlyingPullback (toPoint Y)) hv
    (o := structureSheaf (point k)) (fun g g' => hx'.eq_of_tgt _ _) φ φ'
  exact hφ.symm.trans (hφφ'.trans hφ')

/-- A sheaf without global sections has no maps from the structure sheaf. -/
theorem subsingleton_one_hom {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {Γ : (QCoh Y : SSet.{u + 1}) ⟶ QCoh (point k)}
    (adj : StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh Y)
      (underlyingPullback (toPoint Y)) ⊣ StableHomotopy.map _ _ Γ)
    {M : StableHomotopy (isStableCategory_qcoh Y)}
    (hM : IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _) Γ).obj M)) :
    Subsingleton ((1 : SheafClasses Y) ⟶ sheafClass M.as.as) := by
  have h : Subsingleton ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh Y)
      (underlyingPullback (toPoint Y))).obj (hoObj (structureSheaf (point k))) ⟶ M) :=
    (adj.homEquiv _ _).subsingleton_congr.2 ⟨fun _ _ => hM.eq_of_tgt _ _⟩
  have e : sheafClass ((underlyingPullback (toPoint Y)).app _ (structureSheaf (point k))) = 1 := by
    rw [← pullbackClass_sheafClass, sheafClass_structureSheaf, map_one]
  rw [← e]
  exact subsingleton_sheafClass_iff.2 h

/-- Products of crystals on the tuples of points with a sheaf on a product have a right adjoint. -/
theorem isLeftAdjoint_sheafPullback_tensorClass {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} (hY : IsPerfectArtinStack Y) (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {ι : Type u} [Finite ι]
    (κ : SheafClasses (prod Y (tuplesDeRham X ι))) :
    (sheafPullback (prod.snd Y (tuplesDeRham X ι)) ⋙ tensorClass κ).IsLeftAdjoint := by
  obtain ⟨T, hT, e⟩ := exists_tensorClass_eq_map κ
  obtain ⟨h₀, h₁⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
  obtain ⟨h₂, h₃⟩ := exists_isPresentable_qcoh_prod hY h₁
  have hF := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field (prod.snd Y (tuplesDeRham X ι))) hT
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects (C := ⟨QCoh (tuplesDeRham X ι), h₀⟩)
    (D := ⟨QCoh (prod Y (tuplesDeRham X ι)), h₂⟩)
    (ObjectProperty.homMk (underlyingPullback _ ≫ T)) (exists_isStronglyFinal_overObjects h₁
      (hasSmallFillers_of_locallySmall h₃.2.1) _ ((preservesSmallColimits_iff _).1 hF))
  have h := StableHomotopy.map_comp (hC := isStableCategory_qcoh _) (hD := isStableCategory_qcoh _)
    (hE := isStableCategory_qcoh _) (underlyingPullback (prod.snd Y (tuplesDeRham X ι))) T
  have adj' : StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (prod.snd Y (tuplesDeRham X ι)) ≫ T) ⊣ (hoFunctor.map G.hom).toFunctor :=
    adj.homotopyCategoryAdjunction
  rw [e]
  exact ⟨_, ⟨h ▸ adj'⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hGd : HopfAlgebra.IsReductive k Hd)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S) {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS.1 hG' a)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff : IsCompactlyCorepresented coeff)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)

include hG hGd hη hL hS ha hc hc'

section Colour

variable [(StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c).IsRightAdjoint]
  {V : FDComod.{u, u} k Hd} {x : sheafColours BG}
  (hx : IsRepresentationClass η (degreeZero V) (toSkeleton x)) {T : HoHalfTwisted L}

include hx

/-- **Products with a colour** whose crystal on the curve is induced from a dualisable sheaf: if a
sheaf has no maps to the values at the integrals of `T` for the dual representation, then its
products with the colour have no maps to the value at `T`. -/
theorem subsingleton_hom_of_inducedColour [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}
    {q : Y ⟶ tuplesDeRham X (Labels.{u} 0)} (hq : IsPerfectCover q) {Q : ColoursQCoh hm Y}
    (hQ : IsInverseDualising Q) {P₁ P₂ : ColoursQCoh hm Y} [ExactPairing P₂ P₁]
    {N : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    {θ : P₁ ⟶ (pullbackColourMap hm q).obj ((hoToColours hm _).obj (hoObj N))}
    (hθ : (pullbackColourMap hm q).IsUniversalArrowTo θ)
    {Z : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hZ : ∀ V', Nonempty (ExactPairing V V') → ∀ T', IsColourIntegralOf η a V' T T' →
      Subsingleton (hoObj Z ⟶ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c).obj T'))
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (spreadProj X BG _) (sheafClass N) *
      pullbackClass (entryValue X BG ⟨0⟩) (toSkeleton x))
    {M : (QCoh (localSystemsWithTuples X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M = pullbackClass (forgetTuple X BG _) (sheafClass Z) *
      pullbackClass (restrictToTuple X BG _) (sheafClass O)) :
    Subsingleton (hoObj M ⟶ (sheafPullback (forgetTuple X BG (Labels.{u} 0))).obj
      ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c).obj T)) := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  let adj := Adjunction.ofIsRightAdjoint (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  obtain ⟨c₁, hc₁⟩ := exists_labelledFunctor hG hS hLS hc' hG' 0
  obtain ⟨e₁, adj₁, he⟩ := exists_leftAdjoint_colourValue hG (hS := hS) ha hL hη hLS hc hc₁ adj
  obtain ⟨T₀, ζ, hT₀, hζ⟩ := exists_colourIntegral hG ha
  obtain ⟨R, ⟨adjR⟩⟩ := exists_rightAdjoint_map₂_obj hG hL (isStableCategory_qcoh _) hT₀ (hoObj O)
  obtain ⟨N', θ', hθ'⟩ := exists_inducedSheaf hq (P₂ ⊗ Q)
  obtain ⟨V', hVV', hV'⟩ := exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨r, hr, -⟩ := exists_isRepresentationClass hη
  obtain ⟨y, hy⟩ := Quotient.exists_rep (r (degreeZero V'))
  have hy' : IsRepresentationClass η (degreeZero V') (toSkeleton y) := (congrArg _ hy).mpr (hr _)
  obtain ⟨_⟩ := hV' hx hy'
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG (Labels.{u} 0))
    (sheafClass N') * pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton y))
  obtain ⟨i₁⟩ := ha.nonempty_rightAdjoint_iso hG hS.2.1 (fun e _ hO N =>
    isAction_of_sheafClass_eq_one hG' (leftFibrations_chains (X := X) hG).1 hG hS
      (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) e N hO)
    hζ hq hQ hθ hθ' ⟨0⟩ x y hO hO' adjR T
  obtain ⟨i₂⟩ := he ⟨0⟩ x y ‹_› N O Z M hO hM
  have h₁ := hZ V' hVV' _ ⟨_, N', O', _, hy', hO', hζ (hoObj O') T⟩
  obtain ⟨i₃⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} 0)))
    hc₁.halfTwistedFst_comp
  rw [StableHomotopy.map_comp (hD := isStableCategory_halfTwistedProd L _),
    StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at i₃
  refine (i₃.app T).homToEquiv.subsingleton_congr.1 ?_
  refine (adj₁.homEquiv _ _).subsingleton_congr.1 ?_
  refine i₂.homFromEquiv.subsingleton_congr.2 ?_
  refine (Equiv.ofBijective _ (hζ (hoObj O) _ T)).subsingleton_congr.1 ?_
  refine (adjR.homEquiv _ _).subsingleton_congr.2 ?_
  refine i₁.homToEquiv.subsingleton_congr.2 ?_
  exact (adj.homEquiv _ _).subsingleton_congr.2 h₁

/-- **Products with one colour**: if a sheaf has no maps to the values at the integrals of `T` for
the dual representation, then its products with the colour have no maps to the value at `T`. -/
theorem subsingleton_hom_of_colourIntegrals {Z : SheafClasses (localSystems X BG)}
    (hZ : ∀ V', Nonempty (ExactPairing V V') → ∀ T', IsColourIntegralOf η a V' T T' →
      Subsingleton (Z ⟶ sheafClass ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c).obj T').as.as))
    (N : SheafClasses (tuplesDeRham X (Labels.{u} 0))) :
    Subsingleton (pullbackClass (prod.fst _ _) Z * (valuesClass (universalMap X BG)
        (fun _ : Labels.{u} 0 => toSkeleton x) * pullbackClass (prod.snd _ _) N) ⟶
      pullbackClass (prod.fst _ _) (sheafClass ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c).obj T).as.as)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k Hd := hGd.1
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨z, rfl⟩ := exists_sheafClass_eq Z
  obtain ⟨n, rfl⟩ := exists_sheafClass_eq N
  obtain ⟨Y, q, hq, Q, Q', ⟨_⟩, hQ⟩ := exists_dualityCover_tuplesDeRham X hm (Labels.{u} 0)
  obtain ⟨ι, G, hG₁, -, hdet⟩ := exists_inducedGenerators hm hq
  let κ := pullbackClass (prod.fst (localSystems X BG) (tuplesDeRham X (Labels.{u} 0)))
    (sheafClass z) * valuesClass (universalMap X BG) (fun _ : Labels.{u} 0 => toSkeleton x)
  have hv : pullbackClass (restrictToTuple X BG _) (pullbackClass (entryValue X BG ⟨0⟩)
      (toSkeleton x)) = valuesClass (universalMap X BG) fun _ : Labels.{u} 0 => toSkeleton x := by
    have : Subsingleton (Labels.{u} 0) := inferInstanceAs (Subsingleton (ULift.{u} (Fin 1)))
    rw [valuesClass, Fintype.prod_subsingleton _ ⟨0⟩, pullbackClass_pullbackClass,
      restrictToTuple_entryValue]
    rfl
  have := isLeftAdjoint_sheafPullback_tensorClass hLS X κ
  let F := sheafPullback (prod.snd (localSystems X BG) (tuplesDeRham X (Labels.{u} 0))) ⋙
    tensorClass κ
  let adj := Adjunction.ofIsLeftAdjoint F
  let W := (sheafPullback (prod.fst (localSystems X BG) (tuplesDeRham X (Labels.{u} 0)))).obj
    ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).obj T)
  have e (n : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) {M}
      (hM : sheafClass M = pullbackClass (prod.snd _ _) (sheafClass n) * κ) :
      Nonempty (F.obj (hoObj n) ≅ hoObj M) :=
    Tori.nonempty_tensorClass_obj_iso
      (a := (underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X _))).app _ n)
        (hM.trans (congrArg (· * κ) (pullbackClass_sheafClass _ n)))
  let B (i : ι) (n : ℤ) : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0))) :=
    (G i)⟦n⟧
  have key (i : ι) (n : ℤ) : Subsingleton (F.obj (B i n) ⟶ W) := by
    obtain ⟨P₁, P₂, _, θ, hθ⟩ := hG₁ i n
    obtain ⟨M, hM⟩ := exists_sheafClass_eq (pullbackClass (prod.snd (localSystems X BG) _)
      (sheafClass (B i n).as.as) * κ)
    obtain ⟨O, hO⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG (Labels.{u} 0))
      (sheafClass (B i n).as.as) * pullbackClass (entryValue X BG ⟨0⟩) (toSkeleton x))
    obtain ⟨i₁⟩ := e _ hM
    refine i₁.homFromEquiv.subsingleton_congr.2 ?_
    refine subsingleton_hom_of_inducedColour hG hGd hη hL hS ha hc hc' hx hq hQ (P₂ := P₂)
      hθ (Z := z) (fun V' hV' T' hT' => subsingleton_sheafClass_iff.1 (hZ V' hV' T' hT')) hO
        (M := M) ?_
    refine hM.trans ?_
    rw [hO, map_mul, pullbackClass_pullbackClass (restrictToTuple X BG _) (spreadProj X BG _),
      restrictToTuple_comp_spreadProj, hv]
    exact mul_left_comm _ _ _
  have hW := hdet (F.rightAdjoint.obj W) fun i n f =>
    ((adj.homEquiv (B i n) W).subsingleton_congr.1 (key i n)).elim f _
  have h : Subsingleton (F.obj (hoObj n) ⟶ W) :=
    (adj.homEquiv _ _).subsingleton_congr.2 ⟨fun _ _ => hW.eq_of_tgt _ _⟩
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (pullbackClass (prod.snd (localSystems X BG) _)
    (sheafClass n) * κ)
  obtain ⟨i⟩ := e _ hM
  have h' := subsingleton_sheafClass_iff.2 (i.homFromEquiv.subsingleton_congr.1 h)
  refine (congrArg₂ (fun A B => Subsingleton (A ⟶ B)) ?_ (pullbackClass_sheafClass _ _)).mpr h'
  rw [hM, mul_comm (pullbackClass (prod.snd _ _) _), mul_assoc]

end Colour

include hcoeff in
/-- **A Langlands functor kills** the crystals of a class without vacuum coefficients that contains
its integrals. -/
theorem isZero_langlands_of_colourIntegrals {K : ObjectProperty (HoHalfTwisted L)}
    (hK : ∀ T T', K T → IsColourIntegral η a T T' → K T') (h₀ : ∀ T, K T →
      IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (point k)) coeff).obj T))
    {T : HoHalfTwisted L} (hT : K T) : IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).obj T) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  let C := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc' hc
  obtain ⟨j, hj⟩ := exists_toPlainFibre X BG
  have hR := (exists_plainMap_of_hasLanglandsLaws hG hS hLS hc' hj).1
  obtain ⟨Λ', V, x, l₀, hV, hl₀, hx, hw⟩ := exists_hasWeights_of_simples hGd hη
  refine isZero_of_colours X hη hLS hw hl₀ (Z := C.obj T) fun m l N => ?_
  refine subsingleton_valuesFunctor_iff.2 (subsingleton_hom_of_oneLabel X hη hGd hLS
    (c := fun l => toSkeleton (x l)) (fun l => ?_)
    (𝒯 := {M | ∃ T, K T ∧ M = sheafClass (C.obj T).as.as}) ?_ ?_ l _ ⟨T, hT, rfl⟩)
  · obtain ⟨-, A, ⟨_⟩, -⟩ := hx l
    exact ⟨x l, A, ⟨inferInstance⟩, rfl⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact subsingleton_one_hom_of_isRightAdjointOn hR (x := T.as.as) (h₀ T hT)
  · rintro Z hZ l N _ ⟨T, hT, rfl⟩
    exact subsingleton_hom_of_colourIntegrals hG hGd hη hL hS ha hc hc' (hV l).2
      (fun _ _ T' hT' => hZ _ ⟨T', hK T T' hT hT'.isColourIntegral, rfl⟩) N

end SatakeTheory.MainEquivalence
