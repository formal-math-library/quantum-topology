import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Existence
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcTranslations
import Canon.Lemmas.SatakeTheory.CasselmanShalika.LoopRestriction
import Canon.Lemmas.SatakeTheory.CasselmanShalika.PartialCohomology

/-!
# Twisted products along all arcs in the second factor

The lattices in the second factor of a twisted product of `V` and `W` are restricted to those of all
arcs, and twisted by the exponential of the residues.  The cohomology in the second factor is, along
a family of moved arcs in the first factor, the restriction of `V` times the coefficient of `W`,
twisted by the exponential of the residues of the family.

## Main results

* `SatakeTheory.nonempty_holPull_arcCohomology_iso`: families along which `V` is constant.
* `SatakeTheory.isGE_holPull_arcCohomology`: bounds for the costalks.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison PositiveGradedBialgebra
  DerivedCategory
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_algebraVariety

section Sum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) (E : ExponentialTwists Q)

include I in
/-- The twisted cohomology in one factor, for a sum of functions on the two factors. -/
theorem nonempty_push_twist_add_iso {S T U Y : SmoothVariety k} {p : T ⟶ S} {φ : T ⟶ U}
    (h : IsPullback (toSchemeHom p) (toSchemeHom φ) (toSchemeHom (toPoint S))
      (toSchemeHom (toPoint U))) (x : U ⟶ Y) {D : Γ(T.obj.left, ⊤)} {F : Γ(U.obj.left, ⊤)}
    {G : Γ(S.obj.left, ⊤)} (hD : D = pullFunction φ F + pullFunction p G) (K : Hol.{w} Y) :
    Nonempty ((Q.holPush p).obj ((E.twist T D).obj ((Q.holPull (φ ≫ x)).obj K)) ≅
      (E.twist S G).obj ((Q.holPull (toPoint S)).obj ((Q.holPush (toPoint U)).obj
        ((E.twist U F).obj ((Q.holPull x).obj K))))) := by
  subst hD
  obtain ⟨g⟩ := Q.nonempty_holPullComp φ x
  obtain ⟨t₁⟩ := E.add T (pullFunction φ F) (pullFunction p G)
  obtain ⟨t₂⟩ := E.pull φ F
  obtain ⟨t₃⟩ := E.push p G
  obtain ⟨b⟩ := I.operations.baseChange φ p (toPoint U) (toPoint S) h.flip
  exact ⟨(Q.holPush p).mapIso (t₁.symm.app _ ≪≫ (E.twist T (pullFunction p G)).mapIso
    ((E.twist T (pullFunction φ F)).mapIso (g.app K).symm ≪≫ t₂.symm.app _)) ≪≫ t₃.app _ ≪≫
      (E.twist S G).mapIso (b.symm.app _)⟩

include I in
/-- The identity of the point keeps lower bounds. -/
theorem isGE_holPull_toPoint_point {C : Hol.{w} (point (k := k))} {n : ℤ} (h : C.obj.IsGE n) :
    ((Q.holPull (toPoint point)).obj C).obj.IsGE n := by
  obtain ⟨i⟩ := I.operations.pull_id (point (k := k))
  rw [hom_ext_point (toPoint point) (𝟙 _)]
  exact isGE_of_hol_iso (i.symm.app C) h

end Sum

section Fibres

variable {k : Type u} [Field k]

/-- The fibre of a product at a point of the first factor. -/
theorem exists_fibre_of_isPullback {S T U : SmoothVariety k} {p : T ⟶ S} {q : T ⟶ U}
    (h : IsPullback (toSchemeHom p) (toSchemeHom q) (toSchemeHom (toPoint S))
      (toSchemeHom (toPoint U))) (s : point ⟶ S) :
    ∃ j : U ⟶ T, j ≫ p = toPoint U ≫ s ∧ j ≫ q = 𝟙 U ∧ ∀ φ : T ⟶ U,
      IsPullback (toSchemeHom p) (toSchemeHom φ) (toSchemeHom (toPoint S))
        (toSchemeHom (toPoint U)) →
      IsPullback (toSchemeHom (toPoint U)) (toSchemeHom (j ≫ φ)) (toSchemeHom (toPoint point))
        (toSchemeHom (toPoint U)) := by
  have hs : s ≫ toPoint S = 𝟙 _ := hom_ext_point _ _
  have e : toSchemeHom (toPoint U ≫ s) ≫ toSchemeHom (toPoint S) =
      𝟙 _ ≫ toSchemeHom (toPoint U) :=
    congrArg toSchemeHom (hom_ext_point ((toPoint U ≫ s) ≫ toPoint S) (𝟙 U ≫ toPoint U))
  let f := h.lift _ _ e
  have hf : f ≫ toSchemeHom q = 𝟙 _ := h.lift_snd _ _ e
  have hf' : f ≫ toSchemeHom p = toSchemeHom (toPoint U ≫ s) := h.lift_fst _ _ e
  let j : U ⟶ T := ObjectProperty.homMk (Over.homMk f (by
    rw [← Over.w q.hom]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.obj.hom) hf).trans
      (Category.id_comp _))))
  have h₁ : j ≫ p = toPoint U ≫ s := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hf')
  have h₂ : j ≫ q = 𝟙 U := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hf)
  refine ⟨j, h₁, h₂, fun φ hφ => ?_⟩
  have h₃ : IsPullback (toSchemeHom j) (toSchemeHom (toPoint U)) (toSchemeHom p)
      (toSchemeHom s) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom h₁) h.flip
    rw [show toSchemeHom j ≫ toSchemeHom q = 𝟙 _ from hf,
      show toSchemeHom s ≫ toSchemeHom (toPoint S) = 𝟙 _ from congrArg toSchemeHom hs]
    exact IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
  have h₄ := (h₃.paste_horiz hφ.flip).flip
  rwa [show toSchemeHom s ≫ toSchemeHom (toPoint S) = toSchemeHom (toPoint point) from
    congrArg toSchemeHom (hom_ext_point (s ≫ toPoint S) _)] at h₄

end Fibres

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.Smooth k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) (E : ExponentialTwists Q)
  {ρ : MatrixRealisation k H} {A R : CommAlgCat.{u} k} {l μ : X →+ ℤ} {a N : ℕ}
  {u : Points k (H ⧸ P.radical) (PowerSeries A)} (hu : IsUniversalArc P.radicalGrading l u)
  {f : P.simpleRoots → H ⧸ P.radical} (hf : ∀ α, f α ∈ P.radicalGrading α.1)
  (hl : P.IsDominant l) [Algebra.Smooth k A] [Algebra.Smooth k R]
  (h₀ : HasLevel ρ (a + N) (P.movedArc l 0 u))
  (hμ : ∀ (S : CommAlgCat.{u} k) (n : Points k (H ⧸ P.radical) (PowerSeries S)),
    HasLevel ρ a (P.movedArc l μ n))

variable (f) in
/-- The twisted cohomology of complexes on pairs of lattices along the second lattices of the loops
`t^(-l) u t^l`, a complex on the first lattices. -/
abbrev arcCohomology : Hol.{w} (prodVariety (ambientVariety ρ (a + N)) (ambientVariety ρ (a + N))) ⥤
    Hol.{w} (ambientVariety ρ (a + N)) :=
  partialCohomology E (ambientVariety ρ (a + N)) (Y := ambientVariety ρ (a + N))
    (U := algebraVariety A)
    (ObjectProperty.homMk (loopPointOver h₀)) (algebraFunction (BorelTorus.arcResidue f l u))

variable {V : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
  (hV : IsHolonomicDModule V)
  (hV₀ : IsZeroOn V ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
    isClosed_closure.isOpen_compl⟩)
  {W : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hW : IsHolonomicDModule W)
  (hinv : IsInvariantAlong (ρ.ambientAction a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) W)
  (hE : IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj V).obj W))

/-- The twisted product as a complex. -/
abbrev pairComplex : Hol.{w} (prodVariety (ambientVariety ρ (a + N)) (ambientVariety ρ (a + N))) :=
  moduleComplex (prodVariety (ambientVariety ρ (a + N)) (ambientVariety ρ (a + N))) hE

include hH hu hf hl hV₀ hinv I in
/-- **Families of first lattices.** -/
theorem nonempty_holPull_arcCohomology_iso {c : PairChart ρ a N} (hc : c.IsProductChart)
    {n : Points k (H ⧸ P.radical) (PowerSeries R)}
    (hg : HasLevel ρ N (P.movedArc (l + μ) (-μ) n))
    (t : algebraVariety R ⟶ c.baseVariety)
    (ht : t.hom ≫ c.lattice = loopPointOver (hg.mono (Nat.le_add_left N a))) {r : ℤ} {d : ℕ}
    [SmoothOfRelativeDimension d (toSchemeHom (toPoint (algebraVariety (algebraTensor A R))))]
    (e : ((Q.holPull ((algebraVarietyMap (tensorInr A R) ≫ t) ≫ ObjectProperty.homMk c.lattice :
      _ ⟶ ambientVariety ρ (a + N))).obj (moduleComplex (ambientVariety ρ (a + N)) hV)).obj ≅
        (singleFunctor _ r).obj (structureModule (algebraVariety (algebraTensor A R)).obj)) :
    Nonempty ((Q.holPull (ObjectProperty.homMk (loopPointOver (hg.mono (Nat.le_add_left N a))) :
        algebraVariety R ⟶ ambientVariety ρ (a + N))).obj
          ((arcCohomology E f h₀).obj (pairComplex hE)) ≅
      ((E.twist _ (algebraFunction (BorelTorus.arcResidue f l n))).obj
        ((Q.holPull (toPoint (algebraVariety R))).obj
          ((coefficient E (BorelTorus.arcResidue f l u) (hμ A u)).obj
            (moduleComplex (ambientVariety ρ a) hW))))⟦-(r + d)⟧) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_jet_of_arc hH hu hf hl h₀ hμ hg
  obtain ⟨v, hv₁, hv₂⟩ := h₃ c t.hom ht
  let p := algebraVarietyMap (tensorInr A R)
  let q := algebraVarietyMap (tensorInl A R)
  let φ' := algebraVarietyMap φ
  let x : algebraVariety A ⟶ ambientVariety ρ a := ObjectProperty.homMk (loopPointOver (hμ A u))
  let y : algebraVariety R ⟶ ambientVariety ρ (a + N) :=
    ObjectProperty.homMk (loopPointOver (hg.mono (Nat.le_add_left N a)))
  let z : algebraVariety (algebraTensor A R) ⟶
      prodVariety (ambientVariety ρ (a + N)) (ambientVariety ρ (a + N)) :=
    ObjectProperty.homMk (prod.lift (p.hom ≫ y.hom) (q.hom ≫ loopPointOver h₀))
  obtain ⟨i₁⟩ := nonempty_partialCohomology_pull_iso E (ambientVariety ρ (a + N))
    (ObjectProperty.homMk (loopPointOver h₀)) (algebraFunction (BorelTorus.arcResidue f l u)) I
    y p q (isPullback_algebraTensor A R) z (ObjectProperty.hom_ext _ (prod.lift_fst _ _))
    (ObjectProperty.hom_ext _ (prod.lift_snd _ _)) (pairComplex hE)
  obtain ⟨i₂⟩ := PairChart.nonempty_holPull_twistedProduct_iso I hc hV hV₀ hW hinv hE (p ≫ t) v
    (x := z) hv₂.symm (y := φ' ≫ x) hv₁ (d := d) e
  let D := pullFunction q (algebraFunction (BorelTorus.arcResidue f l u))
  have hD : D = pullFunction φ' (algebraFunction (BorelTorus.arcResidue f l u)) +
      pullFunction p (algebraFunction (BorelTorus.arcResidue f l n)) := by
    simp only [D, q, φ', p, pullFunction_algebraFunction]
    rw [h₂, add_comm]
    exact map_add (Scheme.ΓSpecIso _).inv.hom _ _
  obtain ⟨i₃⟩ := nonempty_push_twist_add_iso I E h₁ x hD (moduleComplex (ambientVariety ρ a) hW)
  have := E.commShift _ D
  exact ⟨i₁ ≪≫ (Q.holPush p).mapIso ((E.twist _ D).mapIso i₂) ≪≫
    ((E.twist _ D ⋙ Q.holPush p).commShiftIso (-(r + d))).app _ ≪≫
    (shiftFunctor _ (-(r + d))).mapIso i₃⟩

include hH hu hf hl hV₀ hinv I in
/-- **Costalks in the first factor.** -/
theorem isGE_holPull_arcCohomology {c : PairChart ρ a N} (hc : c.IsProductChart)
    {n : Points k (H ⧸ P.radical) (PowerSeries R)}
    (hg : HasLevel ρ N (P.movedArc (l + μ) (-μ) n)) (t : algebraVariety R ⟶ c.baseVariety)
    (ht : t.hom ≫ c.lattice = loopPointOver (hg.mono (Nat.le_add_left N a)))
    {y : algebraVariety R ⟶ ambientVariety ρ (a + N)}
    (hy : y.hom = loopPointOver (hg.mono (Nat.le_add_left N a))) (s : point ⟶ algebraVariety R)
    {m β : ℤ}
    (hm : ((Q.holPull (s ≫ y)).obj (moduleComplex (ambientVariety ρ (a + N)) hV)).obj.IsGE m)
    (hβ : ((coefficient E (BorelTorus.arcResidue f l u) (hμ A u)).obj
      (moduleComplex (ambientVariety ρ a) hW)).obj.IsGE β) :
    ((Q.holPull (s ≫ y)).obj ((arcCohomology E f h₀).obj (pairComplex hE))).obj.IsGE (m + β) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_jet_of_arc hH hu hf hl h₀ hμ hg
  obtain ⟨v, hv₁, hv₂⟩ := h₃ c t.hom ht
  let p := algebraVarietyMap (tensorInr A R)
  let q := algebraVarietyMap (tensorInl A R)
  let φ' := algebraVarietyMap φ
  let x : algebraVariety A ⟶ ambientVariety ρ a := ObjectProperty.homMk (loopPointOver (hμ A u))
  obtain ⟨j, hj₁, hj₂, hj₃⟩ := exists_fibre_of_isPullback (isPullback_algebraTensor A R) s
  let z : algebraVariety A ⟶ prodVariety (ambientVariety ρ (a + N)) (ambientVariety ρ (a + N)) :=
    ObjectProperty.homMk (prod.lift (j.hom ≫ p.hom ≫ y.hom) (j.hom ≫ q.hom ≫ loopPointOver h₀))
  have hpy : toPoint (algebraVariety A) ≫ s ≫ y = j ≫ p ≫ y := by
    rw [← Category.assoc, ← hj₁, Category.assoc]
  let F := algebraFunction (BorelTorus.arcResidue f l u)
  let G := algebraFunction (BorelTorus.arcResidue f l n)
  let D := pullFunction (j ≫ q) F
  have hD : D = pullFunction (j ≫ φ') F + pullFunction (toPoint _) (pullFunction s G) := by
    rw [← pullFunction_comp, ← hj₁]
    simp only [D, pullFunction_comp]
    rw [← map_add]
    congr 1
    simp only [F, G, q, φ', pullFunction_algebraFunction]
    rw [h₂, add_comm]
    exact map_add (Scheme.ΓSpecIso _).inv.hom _ _
  obtain ⟨i₁⟩ := nonempty_partialCohomology_pull_iso E (ambientVariety ρ (a + N))
    (ObjectProperty.homMk (loopPointOver h₀)) F I (s ≫ y) (toPoint _) (j ≫ q)
    (hj₃ q (isPullback_algebraTensor A R)) z
    ((ObjectProperty.hom_ext _ (prod.lift_fst _ _)).trans hpy.symm)
    (ObjectProperty.hom_ext _ ((prod.lift_snd _ _).trans (Category.assoc _ _ _).symm))
    (pairComplex hE)
  obtain ⟨i₂⟩ := nonempty_push_twist_add_iso I E (hj₃ φ' h₁) x hD
    (moduleComplex (ambientVariety ρ a) hW)
  let := E.commShift _ D
  have h₄ := E.isTriangulated _ D
  have h₅ : (E.twist _ D ⋙ Q.holPush (toPoint (algebraVariety A))).IsTriangulated := inferInstance
  refine isGE_of_hol_iso i₁.symm (PairChart.isGE_obj_twistedProduct I hc hV hV₀ hW hinv hE (s ≫ t)
    (j.hom ≫ v) (x := z) ?_ (y := (j ≫ φ') ≫ x) ?_ ?_ (E.twist _ D ⋙ Q.holPush (toPoint _))
    (isGE_of_hol_iso i₂.symm (E.isGE _ _ _ ?_)))
  · have e : (toPoint (algebraVariety A) ≫ s ≫ t).hom = j.hom ≫ p.hom ≫ t.hom :=
      congrArg (·.hom) (show toPoint (algebraVariety A) ≫ s ≫ t = j ≫ p ≫ t by
        rw [← Category.assoc, ← hj₁, Category.assoc])
    have h := congrArg (j.hom ≫ ·) hv₂
    simp only [prod.comp_lift_assoc, prod.comp_lift] at h
    rw [e]
    simp only [← hy, Category.assoc] at h ⊢
    exact h.symm
  · exact (Category.assoc _ _ _).trans ((congrArg (j.hom ≫ ·) hv₁).trans
      (Category.assoc _ _ _).symm)
  · have e : y = t ≫ ObjectProperty.homMk c.lattice := ObjectProperty.hom_ext _ (hy.trans ht.symm)
    rwa [e, ← Category.assoc] at hm
  · exact isGE_holPull_toPoint_point I hβ

end SatakeTheory

end
