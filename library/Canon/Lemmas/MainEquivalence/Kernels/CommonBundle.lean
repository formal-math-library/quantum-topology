import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PairChain
import Canon.Lemmas.SatakeTheory.HeckeKernel.StepMorphisms
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionDegree

/-!
# Chains from two parts with a common bundle

Let two chains on the curve be indexed by parts of an operation that have together all its cuts and
one cut in common.  A map of their bundles at the common cut makes them parts of one chain: its
bundle off all labels is that of the first, and the bundles at its cuts are those of the two chains.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CoversSteps`: every step is made in one of two parts;
* `SatakeTheory.MainEquivalence.exists_chain_of_cutData`: the chain of bundles at the cuts, with its
  morphisms to other chains;
* `SatakeTheory.MainEquivalence.exists_chain_of_common`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry LanglandsStatement LanglandsSpectral
  LanglandsTheory.SegalSquare SatakeTheory.HeckeKernel
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory.Segal (inverseMap topBundle topOuter)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{u + 1}}

/-- Composites with a given map in between. -/
private theorem comp_of_comp {C : Type*} [Category* C] {a₀ a₁ a₂ a₃ a₄ : C} {n : a₀ ⟶ a₁}
    {r : a₁ ⟶ a₂} {a : a₂ ⟶ a₃} {c : a₁ ⟶ a₃} {m : a₃ ⟶ a₄} {t : a₀ ⟶ a₄} (h : r ≫ a = c)
    (h' : n ≫ c ≫ m = t) : (n ≫ r) ≫ a ≫ m = t := by
  subst h h'
  simp only [Category.assoc]

section Lift

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y₀ Y₁ Y₂ Y₃ : Over B} {f : Y₁ ⟶ Y₂} {g : Y₂ ⟶ Y₃}
  {h : Y₀ ⟶ Y₃} {Q : SchemeTorsor G Y₁} {P : SchemeTorsor G Y₂} {S : SchemeTorsor G Y₃}
  {R : SchemeTorsor G Y₀}

/-- A map of torsors through two others. -/
private theorem exists_lift_comp (a : MapOver f Q P) (b : MapOver g P S) (t : MapOver h R S)
    {j : Y₀ ⟶ Y₁} (w : (j ≫ f) ≫ g = h) : ∃ n : MapOver j R Q, n.hom ≫ a.hom ≫ b.hom = t.hom :=
  ⟨(a.comp b).lift t j ((Category.assoc _ _ _).symm.trans w), MapOver.lift_hom_fst (a.comp b) t _ _⟩

/-- A map of torsors over an equal map. -/
private theorem exists_mapOver_of_eq {m : Y₁ ⟶ Y₂} (w : f = m) (a : MapOver f Q P) :
    ∃ b : MapOver m Q P, b.hom = a.hom := by
  subst w
  exact ⟨a, rfl⟩

/-- Composites with a given map before them. -/
private theorem exists_comp_of_comp (a : MapOver f Q P) (b : MapOver g P S) {T T' : Over B}
    {n : T ⟶ T'} {r : T' ⟶ Q.tot} {c : T' ⟶ P.tot} {t : T ⟶ S.tot} (h : r ≫ a.hom = c)
    (h' : n ≫ c ≫ b.hom = t) : ∃ m : MapOver (f ≫ g) Q S, (n ≫ r) ≫ m.hom = t := by
  subst h h'
  exact ⟨a.comp b, (Category.assoc _ _ _).trans (congrArg (n ≫ ·) (Category.assoc _ _ _).symm)⟩

/-- Maps of torsors that agree after one over an isomorphism agree. -/
private theorem comp_eq_of_top [IsIso f] (a : MapOver f Q P) {m : Y₂ ⟶ Y₀} {i : Y₀ ⟶ Y₃}
    (w : m ≫ i = g) {b : MapOver m P R} {c : MapOver i R S} {b' : MapOver g P S} {T : Over B}
    {τ : T ⟶ Q.tot} {t : T ⟶ R.tot} {t' : T ⟶ S.tot}
    (hτ : ∀ r r' : MapOver (f ≫ g) Q S, τ ≫ r.hom = τ ≫ r'.hom → r = r')
    (h : τ ≫ a.hom ≫ b.hom = t) (h₁ : t ≫ c.hom = t') (h₂ : τ ≫ a.hom ≫ b'.hom = t') :
    b.hom ≫ c.hom = b'.hom := by
  have : IsIso a.hom := IsPullback.isIso_fst_of_isIso a.isPullback inferInstance
  refine (cancel_epi a.hom).1
    (congrArg MapOver.hom (hτ (a.comp (b.compOver c w)) (a.comp b') (Eq.trans ?_ h₂.symm)))
  subst h h₁
  exact (congrArg (τ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- Torsors push along isomorphisms. -/
private theorem exists_pushedTorsor (f : Y₁ ⟶ Y₂) [IsIso f] (Q : SchemeTorsor G Y₁) :
    ∃ P : SchemeTorsor G Y₂, Nonempty (MapOver f Q P) :=
  ⟨Q.pullback (inv f), ⟨(MapOver.ofPullback _ _).lift (MapOver.idMap Q rfl) _
    (IsIso.hom_inv_id _)⟩⟩

end Lift

section Steps

variable {σ τ : ModuleOperation.{u + 1}}

/-- **Every step is made in one of two parts** of an operation, or it is made at all labels. -/
def CoversSteps (o : ρ ⟶ σ) (o' : ρ ⟶ τ) : Prop :=
  ∀ (c n : GlobalNode ρ) (a : Fin ρ.src.points.index.card), c.punctured = ∅ → a ∉ c.inputs →
    n.inputs = insert a c.inputs → n.punctured = {j | ModuleOperation.Reaches ρ a j} →
      n.punctured = Set.univ ∨
        (∃ d d' : GlobalNode σ, d ≤ d' ∧ d.punctured = ∅ ∧ d.lift o = c ∧ d'.lift o = n) ∨
          ∃ d d' : GlobalNode τ, d ≤ d' ∧ d.punctured = ∅ ∧ d.lift o' = c ∧ d'.lift o' = n

/-- This is so when all colours that act reach all labels. -/
theorem coversSteps_of_reaches (o : ρ ⟶ σ) (o' : ρ ⟶ τ)
    (hρ : ∀ a ∈ ModuleOperation.actingInputs ρ, ∀ j, ModuleOperation.Reaches ρ a j) :
    CoversSteps o o' := fun _ n a _ _ hn hj => Or.inl (hj.trans (Set.eq_univ_of_forall fun j =>
  hρ a (n.inputs_subset (hn ▸ Set.mem_insert a _)) j))

end Steps

section Linked

variable {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} (T : CutData X H x)

omit [IsAlgClosed k] in
/-- Off all labels every node is linked to every cut. -/
theorem linked_of_punctured {n : GlobalNode ρ} (h : n.punctured = Set.univ) (c : GlobalCut ρ) :
    T.Linked n c := by
  have : IsIso (topIncl x n) := isIso_restrictDomain _ fun p hp => by
    obtain ⟨i, -, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, h.ge (Set.mem_univ i), rfl⟩
  refine ⟨(inverseMap (T.topMap n)).compOver (T.toBundle c) ?_, ?_⟩
  · rw [IsIso.inv_comp_eq, topIncl_domainι]
  · exact LanglandsTheory.Segal.comp_inverseMap_assoc _ _

/-- The chain of bundles at the cuts, with its maps from the bundle off all labels. -/
theorem exists_chain_of_cutData
    (hT : ∀ (c n : GlobalNode ρ) (a : Fin ρ.src.points.index.card) (hc : c.punctured = ∅),
      a ∉ c.inputs → n.inputs = insert a c.inputs →
        n.punctured = {j | ModuleOperation.Reaches ρ a j} → T.Linked n ⟨c, hc⟩) :
    ∃ (C : GlobalChain.{u, u + 1} X (hopfGroup k H)) (hC : C.operation = ρ) (hα : C.algebra = R)
      (g : ∀ n : GlobalNode C.operation, (wholeNode ρ).domain x ⟶ n.domain C.points)
      (τ : ∀ n, MapOver (g n) T.top (C.torsor n)),
      (∀ {n n' : GlobalNode C.operation} (h : n ≤ n'),
        Sends (τ n').hom (τ n).hom (C.restrict h).hom) ∧
      ∀ {D : GlobalChain.{u, u + 1} X (hopfGroup k H)} (o : ρ ⟶ D.operation) (φ : R ⟶ D.algebra)
        [IsIso φ] (_ : ∀ i, D.points i = testHom φ ≫ x (ModuleOperation.labelMap o i))
        {b : ∀ d : GlobalNode D.operation, (wholeNode ρ).domain x ⟶ d.domain D.points}
        (t : ∀ d, MapOver (b d) T.top (D.torsor d))
        (_ : ∀ d, b d ≫ domainι D.points d ≫ X ◁ testHom φ = domainι x (wholeNode ρ))
        (_ : ∀ {d d' : GlobalNode D.operation} (h : d ≤ d'),
          Sends (t d').hom (t d).hom (D.restrict h).hom)
        (_ : ∀ (d : GlobalCut D.operation) (c : GlobalCut ρ), c.1 = d.1.lift o →
          ∃ a : MapOver (domainι D.points d.1 ≫ X ◁ testHom φ) (D.torsor d.1) (T.bundle c),
            Sends (t d.1).hom (T.toBundle c).hom a.hom)
        (_ : ∀ (d : GlobalNode D.operation) {Y : Over (Spec (CommRingCat.of k))}
          {N : SchemeTorsor (hopfGroup k H) Y} {β : d.domain D.points ⟶ Y}
          (a a' : MapOver β (D.torsor d) N),
          (t d).hom ≫ a.hom = (t d).hom ≫ a'.hom → a = a'),
        ∃ f : GlobalChain.Hom C D, f.operation = eqToHom hC ≫ o ∧ f.map = eqToHom hα ≫ φ ∧
          ∀ d, Sends (t d).hom (τ (d.lift f.operation)).hom (f.torsor d).hom := by
  obtain ⟨r, hr⟩ := T.exists_isRestriction hT
  have hτ : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      Sends (T.topMap n').hom (T.topMap n).hom (r h).hom := fun h => hr.topMap_restrict h
  refine ⟨T.chainOf @r hr, rfl, rfl, _, T.topMap, fun h => hτ h,
    fun {D} o φ _ hp b t hb hres hfit hext => ?_⟩
  obtain ⟨f, h₁, h₂, h₃⟩ := T.exists_partHom o φ hp t hb hres hfit @r hr hext
  exact ⟨f, h₁.trans (Category.id_comp _).symm, h₂.trans (Category.id_comp _).symm, h₃⟩

end Linked

variable {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {x : Fin ρ.tgt.size → (testScheme A.algebra ⟶ X)} {o : ρ ⟶ A.operation} {o' : ρ ⟶ B.operation}
  (hx : ∀ i, A.points i = x (ModuleOperation.labelMap o i)) {β : A.algebra ⟶ B.algebra} [IsIso β]
  (hx' : ∀ i, B.points i = testHom β ≫ x (ModuleOperation.labelMap o' i))

/-- The part of the curve off all labels in that of the second part. -/
def otherHom : (wholeNode ρ).domain x ⟶ (wholeNode B.operation).domain B.points :=
  GlobalNode.domainHom B.points (wholeNode B.operation) (wholeNode ρ) (inv β) fun p hp => by
    obtain ⟨i, -, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    refine (GlobalNode.mem_puncturedPoints _).2 ⟨ModuleOperation.labelMap o' i, Set.mem_univ _, ?_⟩
    rw [hx', ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id]
    simp [testHom]

omit [IsAlgClosed k] in
/-- The part of the curve off all labels lies in the curve as before. -/
theorem otherHom_base : (otherHom hx' ≫ domainι B.points (wholeNode B.operation)) ≫
    X ◁ testHom β = domainι x (wholeNode ρ) := by
  rw [otherHom, GlobalNode.domainHom_ι, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id]
  simp [testHom]

/-- The bundle off all labels in that at the common cut. -/
abbrev topCut (c : GlobalCut A.operation) :
    MapOver (domainι x (wholeNode ρ)) (topBundle hx) (cutWhole A c) :=
  (topOuter hx c.1).compOver (nodeToCut (le_refl c.1)) (LanglandsTheory.Segal.topOuter_base hx c.1)

omit [IsAlgClosed k] in
/-- The bundle off all labels as that of the second part. -/
theorem exists_otherTop {c : GlobalCut A.operation} {c' : GlobalCut B.operation}
    (μ : MapOver (X ◁ testHom β) (cutWhole B c') (cutWhole A c)) :
    ∃ n : MapOver (otherHom hx') (topBundle hx) (B.torsor (wholeNode B.operation)),
      n.hom ≫ (nodeToCut (le_wholeNode c'.1)).hom ≫ μ.hom =
        (topOuter hx c.1).hom ≫ (nodeToCut (le_refl c.1)).hom :=
  exists_lift_comp (nodeToCut (le_wholeNode c'.1)) μ (topCut hx c) (otherHom_base hx')

omit [IsAlgClosed k] in
/-- A restriction to a cut, on the whole curve. -/
private theorem restrict_nodeToCut {d : GlobalCut B.operation} {N : GlobalNode B.operation}
    (h : d.1 ≤ N) : (B.restrict h).hom ≫ (nodeToCut (le_refl d.1)).hom = (nodeToCut h).hom :=
  Tori.restrict_nodeToCut (le_refl d.1) h

section Bundles

variable {c : GlobalCut A.operation} {c' : GlobalCut B.operation}
  {μ : MapOver (X ◁ testHom β) (cutWhole B c') (cutWhole A c)}
  {n : MapOver (otherHom hx') (topBundle hx) (B.torsor (wholeNode B.operation))}
  (hn : n.hom ≫ (nodeToCut (le_wholeNode c'.1)).hom ≫ μ.hom =
    (topOuter hx c.1).hom ≫ (nodeToCut (le_refl c.1)).hom)
  (hi : Function.Injective (GlobalCut.lift o)) (hi' : Function.Injective (GlobalCut.lift o'))
  (hcommon : ∀ (d : GlobalCut A.operation) (d' : GlobalCut B.operation),
    d.lift o = d'.lift o' → d = c)
  (hc : c.lift o = c'.lift o')

omit [IsAlgClosed k] in
include hn hi hi' hcommon hc in
/-- The bundles at a cut of the operation receive those of both parts. -/
theorem exists_partBundle (D : GlobalCut ρ)
    (hD : (∃ d : GlobalCut A.operation, D = d.lift o) ∨
      ∃ d : GlobalCut B.operation, D = d.lift o') :
    ∃ (N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A.algebra))
      (t : MapOver (domainι x (wholeNode ρ)) (topBundle hx) N),
      (∀ d : GlobalCut A.operation, D.1 = d.1.lift o →
        ∃ a : MapOver (domainι A.points d.1 ≫ X ◁ testHom (𝟙 A.algebra)) (A.torsor d.1) N,
          Sends (topOuter hx d.1).hom t.hom a.hom) ∧
      ∀ d : GlobalCut B.operation, D.1 = d.1.lift o' →
        ∃ a : MapOver (domainι B.points d.1 ≫ X ◁ testHom β) (B.torsor d.1) N,
          Sends (n.hom ≫ (B.restrict (le_wholeNode d.1)).hom) t.hom a.hom := by
  by_cases h : ∃ d : GlobalCut A.operation, D = d.lift o
  · obtain ⟨d₀, rfl⟩ := h
    refine ⟨cutWhole A d₀, topCut hx d₀, fun d e => ?_, fun d e => ?_⟩
    · obtain rfl : d₀ = d := hi (Subtype.ext e)
      obtain ⟨a, ha⟩ := exists_mapOver_of_eq (show _ = domainι A.points d₀.1 ≫ X ◁
        testHom (𝟙 A.algebra) by simp [testHom]) (nodeToCut (le_refl d₀.1))
      exact ⟨a, congrArg ((topOuter hx d₀.1).hom ≫ ·) ha⟩
    · obtain rfl : d₀ = c := hcommon d₀ d (Subtype.ext e)
      obtain rfl : d = c' := hi' ((Subtype.ext e).symm.trans hc)
      exact exists_comp_of_comp (nodeToCut (le_refl d.1)) μ
        (restrict_nodeToCut (le_wholeNode d.1)) hn
  · obtain ⟨d₀, rfl⟩ := hD.resolve_left h
    have : IsIso (domainι B.points d₀.1) := GlobalNode.isIso_ι B.points d₀.2
    have : IsIso (testHom β) := inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map β.op))
    obtain ⟨N, ⟨a⟩⟩ := exists_pushedTorsor (domainι B.points d₀.1 ≫ X ◁ testHom β) (B.torsor d₀.1)
    refine ⟨N, (n.compOver (B.restrict (le_wholeNode d₀.1)) rfl).compOver a ?_,
      fun d e => absurd ⟨d, Subtype.ext e⟩ h, fun d e => ?_⟩
    · rw [Category.assoc, ← Category.assoc (GlobalNode.restrictDomain _ _), restrictDomain_domainι,
        ← Category.assoc, otherHom_base]
    · obtain rfl : d₀ = d := hi' (Subtype.ext e)
      exact ⟨a, rfl⟩

variable (n) in
/-- Maps out of the bundles of the second part are determined off all labels. -/
theorem eq_of_otherTop (hl' : Function.Surjective (ModuleOperation.labelMap o'))
    (d : GlobalNode B.operation) {Y : Over (Spec (CommRingCat.of k))}
    {N : SchemeTorsor (hopfGroup k H) Y} {b : d.domain B.points ⟶ Y}
    (a a' : MapOver b (B.torsor d) N)
    (e : (n.hom ≫ (B.restrict (le_wholeNode d)).hom) ≫ a.hom =
      (n.hom ≫ (B.restrict (le_wholeNode d)).hom) ≫ a'.hom) : a = a' := by
  have : IsIso (otherHom hx') := by
    refine isIso_domainHom _ fun q hq => ?_
    obtain ⟨j, -, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq
    obtain ⟨i, rfl⟩ := hl' j
    refine ⟨_, (GlobalNode.mem_puncturedPoints _).2 ⟨i, Set.mem_univ _, rfl⟩, ?_⟩
    rw [hx', ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id]
    simp [testHom]
  have : IsIso n.hom := IsPullback.isIso_fst_of_isIso n.isPullback this
  refine mapOver_eq_of_restrictDomain B.points (le_wholeNode d) (B.restrict (le_wholeNode d))
    ((cancel_epi n.hom).1 ?_)
  exact (Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _))

end Bundles

section Compatible

variable {C D : GlobalChain.{u, u + 1} X (hopfGroup k H)} {Z : Over (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
/-- The map of bundles at cuts of a morphism, under maps from one bundle. -/
theorem comp_cutTorsor_of_top (f : GlobalChain.Hom C D)
    {τC : ∀ n : GlobalNode C.operation, Z ⟶ (C.torsor n).tot}
    (hC : ∀ {n n' : GlobalNode C.operation} (h : n ≤ n'), τC n' ≫ (C.restrict h).hom = τC n)
    {d : GlobalCut D.operation} {τ : Z ⟶ (D.torsor d.1).tot}
    (hf : τ ≫ (f.torsor d.1).hom = τC (d.1.lift f.operation)) {e : GlobalCut C.operation}
    (h : e.1 ≤ d.1.lift f.operation) :
    τ ≫ (nodeToCut (le_refl d.1)).hom ≫ (cutTorsor f h).hom =
      τC e.1 ≫ (nodeToCut (le_refl e.1)).hom := by
  rw [nodeToCut_cutTorsor f (le_refl e.1) (le_refl d.1) h h, nodeTorsor_hom, ← hC h, ← hf]
  simp only [Category.assoc]

end Compatible

section Agree

variable {c : GlobalCut A.operation} {c' : GlobalCut B.operation}
  {μ : MapOver (X ◁ testHom β) (cutWhole B c') (cutWhole A c)}
  {n : MapOver (otherHom hx') (topBundle hx) (B.torsor (wholeNode B.operation))}
  (hn : n.hom ≫ (nodeToCut (le_wholeNode c'.1)).hom ≫ μ.hom =
    (topOuter hx c.1).hom ≫ (nodeToCut (le_refl c.1)).hom)
  (hl' : Function.Surjective (ModuleOperation.labelMap o'))
  {C : GlobalChain.{u, u + 1} X (hopfGroup k H)} {f : GlobalChain.Hom C A} {g : GlobalChain.Hom C B}
  {τ : ∀ n : GlobalNode C.operation, (topBundle hx).tot ⟶ (C.torsor n).tot}

include hn hl' in
/-- Maps of a chain to two parts agree at the common bundle when they agree off all labels. -/
theorem comp_cutTorsor_eq (hm : f.map ≫ β = g.map)
    (hτ : ∀ {n n' : GlobalNode C.operation} (h : n ≤ n'), τ n' ≫ (C.restrict h).hom = τ n)
    (hf : (topOuter hx c.1).hom ≫ (f.torsor c.1).hom = τ (c.1.lift f.operation))
    (hg : (n.hom ≫ (B.restrict (le_wholeNode c'.1)).hom) ≫ (g.torsor c'.1).hom =
      τ (c'.1.lift g.operation)) {D : GlobalCut C.operation} (h : D.1 ≤ c.1.lift f.operation)
    (h' : D.1 ≤ c'.1.lift g.operation) : μ.hom ≫ (cutTorsor f h).hom = (cutTorsor g h').hom := by
  have : IsIso (domainι B.points c'.1) := GlobalNode.isIso_ι B.points c'.2
  have w : X ◁ testHom β ≫ X ◁ testHom f.map = X ◁ testHom g.map := by
    rw [LanglandsTheory.Segal.whiskerLeft_testHom_comp, hm]
  exact comp_eq_of_top (nodeToCut (le_refl c'.1)) w (eq_of_otherTop hx hx' n hl' c'.1)
    (comp_of_comp (restrict_nodeToCut (le_wholeNode c'.1)) hn)
    ((Category.assoc _ _ _).trans (comp_cutTorsor_of_top f hτ hf h))
    (comp_cutTorsor_of_top g hτ hg h')

end Agree

section Main

variable {c : GlobalCut A.operation} {c' : GlobalCut B.operation}
  (μ : MapOver (X ◁ testHom β) (cutWhole B c') (cutWhole A c))
  (hl : Function.Surjective (ModuleOperation.labelMap o))
  (hl' : Function.Surjective (ModuleOperation.labelMap o'))
  (hi : Function.Injective (GlobalCut.lift o)) (hi' : Function.Injective (GlobalCut.lift o'))
  (hcut : ∀ D : GlobalCut ρ, (∃ d : GlobalCut A.operation, D = d.lift o) ∨
    ∃ d : GlobalCut B.operation, D = d.lift o')
  (hc : c.lift o = c'.lift o')
  (hcommon : ∀ (d : GlobalCut A.operation) (d' : GlobalCut B.operation),
    d.lift o = d'.lift o' → d = c)
  (hρ : CoversSteps o o')

include hl hl' hi hi' hcut hc hcommon hρ in
/-- The chain of the bundles of both parts, with its maps from the bundle off all labels. -/
theorem exists_topChain
    {n : MapOver (otherHom hx') (topBundle hx) (B.torsor (wholeNode B.operation))}
    (hn : n.hom ≫ (nodeToCut (le_wholeNode c'.1)).hom ≫ μ.hom =
      (topOuter hx c.1).hom ≫ (nodeToCut (le_refl c.1)).hom) :
    ∃ (C : GlobalChain.{u, u + 1} X (hopfGroup k H)) (hC : C.operation = ρ)
      (hα : C.algebra = A.algebra) (f : GlobalChain.Hom C A) (g : GlobalChain.Hom C B)
      (i : ∀ n : GlobalNode C.operation, (wholeNode ρ).domain x ⟶ n.domain C.points)
      (τ : ∀ n, MapOver (i n) (topBundle hx) (C.torsor n)),
      (f.operation = eqToHom hC ≫ o ∧ g.operation = eqToHom hC ≫ o' ∧ f.map = eqToHom hα ∧
        g.map = eqToHom hα ≫ β) ∧
      (∀ {n n' : GlobalNode C.operation} (h : n ≤ n'),
        Sends (τ n').hom (τ n).hom (C.restrict h).hom) ∧
      (∀ d, Sends (topOuter hx d).hom (τ (d.lift f.operation)).hom (f.torsor d).hom) ∧
      ∀ d, Sends (n.hom ≫ (B.restrict (le_wholeNode d)).hom) (τ (d.lift g.operation)).hom
        (g.torsor d).hom := by
  choose N t hA hB using fun D => exists_partBundle hx hx' hn hi hi' hcommon hc D (hcut D)
  let T : CutData X H x := ⟨topBundle hx, N, t⟩
  have hpA (i) : A.points i = testHom (𝟙 A.algebra) ≫ x (ModuleOperation.labelMap o i) := by
    simp [testHom, hx]
  have hbA (p) : (LanglandsTheory.Segal.wholeHom hx ≫ GlobalNode.restrictDomain A.points
      (le_wholeNode p)) ≫ domainι A.points p ≫ X ◁ testHom (𝟙 A.algebra) =
        domainι x (wholeNode ρ) := by
    rw [whiskerLeft_testHom_id, Category.comp_id]
    exact LanglandsTheory.Segal.topOuter_base hx p
  have hbB (d) : (otherHom hx' ≫ GlobalNode.restrictDomain B.points (le_wholeNode d)) ≫
      domainι B.points d ≫ X ◁ testHom β = domainι x (wholeNode ρ) := by
    rw [Category.assoc, ← Category.assoc (GlobalNode.restrictDomain _ _), restrictDomain_domainι,
      ← Category.assoc, otherHom_base]
  let tB (d) := n.compOver (B.restrict (le_wholeNode d)) rfl
  have hrB {d d' : GlobalNode B.operation} (h : d ≤ d') :
      Sends (tB d').hom (tB d).hom (B.restrict h).hom :=
    (Category.assoc _ _ _).trans (congrArg (n.hom ≫ ·) (B.restrict_trans _ _))
  obtain ⟨C, hC, hα, i, τ, hτ, h⟩ := exists_chain_of_cutData T fun D m a hD ha hm hm' => by
    obtain h | ⟨d, d', h, hd, e, e'⟩ | ⟨d, d', h, hd, e, e'⟩ := hρ D m a hD ha hm hm'
    · exact linked_of_punctured T h ⟨D, hD⟩
    · exact T.linked_of_part o (𝟙 A.algebra) hpA (topOuter hx) hbA
        (fun h => LanglandsTheory.Segal.topOuter_restrict hx h) (fun p c e => hA c p e) (d := ⟨d, hd⟩)
          h e' ⟨D, hD⟩ e.symm
    · exact T.linked_of_part o' β hx' tB hbB (fun h => hrB h) (fun p c e => hB c p e)
        (d := ⟨d, hd⟩) h e' ⟨D, hD⟩ e.symm
  obtain ⟨f, hf⟩ := h o (𝟙 A.algebra) hpA (topOuter hx) hbA
    (fun h => LanglandsTheory.Segal.topOuter_restrict hx h) (fun d D e => hA D d e)
    (fun p => eq_of_topOuter hx hl p)
  obtain ⟨g, hg⟩ := h o' β hx' tB hbB (fun h => hrB h) (fun d D e => hB D d e)
    (fun d => eq_of_otherTop hx hx' n hl' d)
  exact ⟨C, hC, hα, f, g, i, τ, ⟨hf.1, hg.1, hf.2.1.trans (Category.comp_id _), hg.2.1⟩, hτ, hf.2.2,
    hg.2.2⟩

include hx hx' hl hl' hi hi' hcut hc hcommon hρ in
/-- **Two chains with a common bundle make one chain.** -/
theorem exists_chain_of_common :
    ∃ (C : GlobalChain.{u, u + 1} X (hopfGroup k H)) (hC : C.operation = ρ)
      (hα : C.algebra = A.algebra) (f : GlobalChain.Hom C A) (g : GlobalChain.Hom C B),
      (f.operation = eqToHom hC ≫ o ∧ g.operation = eqToHom hC ≫ o' ∧ f.map = eqToHom hα ∧
        g.map = eqToHom hα ≫ β) ∧
        ∀ {D : GlobalCut C.operation} (h : D.1 ≤ c.1.lift f.operation)
          (h' : D.1 ≤ c'.1.lift g.operation),
          Sends μ.hom (cutTorsor g h').hom (cutTorsor f h).hom := by
  obtain ⟨n, hn⟩ := exists_otherTop hx hx' μ
  obtain ⟨C, hC, hα, f, g, i, τ, h, hτ, hf, hg⟩ :=
    exists_topChain hx hx' μ hl hl' hi hi' hcut hc hcommon hρ hn
  refine ⟨C, hC, hα, f, g, h, fun h₁ h₂ => comp_cutTorsor_eq (τ := fun n => (τ n).hom)
    hx hx' hn hl' ?_ (fun h => hτ h) (hf c.1) (hg c'.1) h₁ h₂⟩
  rw [h.2.2.1, h.2.2.2]

end Main

end SatakeTheory.MainEquivalence

end
