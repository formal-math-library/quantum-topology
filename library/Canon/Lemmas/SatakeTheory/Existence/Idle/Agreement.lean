import Canon.Lemmas.LanglandsTheory.PointsDescend.PartialFunctions
import Canon.Lemmas.LanglandsTheory.SegalLocal.CutBundles
import Canon.Lemmas.LanglandsTheory.SegalLocal.DiscRestrict
import Canon.Lemmas.LanglandsTheory.UnitLocus.NodeExtension
import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue

/-!
# Agreement of the bundles of a chain on smaller and larger discs

That the bundles of a chain at two nodes agree is symmetric and transitive, passes to smaller
discs and can be tested with the points of more labels removed.  Bundles that differ only at some
of the labels agree around all of them as soon as they do around these.

## Main results

* `LanglandsTheory.UnitLocus.NodesAgree.symm`, `LanglandsTheory.UnitLocus.NodesAgree.trans`
* `LanglandsTheory.UnitLocus.NodesAgree.mono`: agreement on smaller discs.
* `LanglandsTheory.UnitLocus.NodesAgree.of_le`: agreement tested off more points.
* `LanglandsTheory.UnitLocus.nodesAgree_of_around`: agreement on larger discs.
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor FactorisationOperation LanglandsTheory.PointsDescend

namespace LanglandsTheory.UnitLocus

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

section Proper

variable [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)}
  {n₀ n₁ n₂ m : ChainNode A.operation} {h₀ : n₀ ≤ m} {h₁ : n₁ ≤ m} {h₂ : n₂ ≤ m}
  {d : n₁.disc A.points ⟶ n₀.disc A.points}

/-- Agreement is symmetric. -/
theorem NodesAgree.symm (h : NodesAgree A h₀ h₁ d) (hd : d.map = 𝟙 _)
    (d' : n₀.disc A.points ⟶ n₁.disc A.points) (hd' : d'.map = 𝟙 _) : NodesAgree A h₁ h₀ d' := by
  obtain ⟨t, ht⟩ := h
  have w : functionsTestHom X d' ≫ functionsTestHom X d = 𝟙 _ :=
    (ChainPoint.functionsTestHom_comp d d' (𝟙 _) (by rw [hd, hd']; exact Category.comp_id _)).trans
      ((congrArg testHom (PuncturedDiscData.functionsFunctor.map_id _)).trans
        (PuncturedDiscData.testHom_id _))
  refine ⟨t.lift (MapOver.idMap (A.torsor n₁) w) (functionsTestHom X d') rfl, ?_⟩
  refine hom_comp_eq_of_comp t (A.restrict h₁) _ (A.restrict h₀)
    (ChainPoint.functionsTestHom_comp d' (ChainNode.discHom A.disjoint h₁) _ (by
      rw [hd']; exact Category.comp_id _)) ?_
  rw [MapOver.lift_hom_fst, ht]
  exact Category.comp_id _

/-- Agreement is transitive. -/
theorem NodesAgree.trans {d' : n₂.disc A.points ⟶ n₁.disc A.points} (h : NodesAgree A h₀ h₁ d)
    (h' : NodesAgree A h₁ h₂ d') (e : n₂.disc A.points ⟶ n₀.disc A.points)
    (he : d'.map ≫ d.map = e.map) : NodesAgree A h₀ h₂ e := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  refine ⟨t.compOver t' (ChainPoint.functionsTestHom_comp d' d e he), ?_⟩
  show (A.restrict h₀).hom ≫ t.hom ≫ t'.hom = _
  rw [← Category.assoc, ht, ht']

/-- **Agreement passes to smaller discs.** -/
theorem NodesAgree.mono (h : NodesAgree A h₀ h₁ d) (hd : d.map = 𝟙 _)
    {n₀' n₁' m' : ChainNode A.operation} (l₀ : n₀ ≤ n₀') (l₁ : n₁ ≤ n₁') (l : m ≤ m')
    (h₀' : n₀' ≤ m') (h₁' : n₁' ≤ m') (d' : n₁'.disc A.points ⟶ n₀'.disc A.points)
    (hd' : d'.map = 𝟙 _) : NodesAgree A h₀' h₁' d' := by
  obtain ⟨t, ht⟩ := h
  have w : functionsTestHom X d' ≫ functionsTestHom X (ChainNode.discHom A.disjoint l₁) =
      functionsTestHom X (ChainNode.discHom A.disjoint l₀) ≫ functionsTestHom X d :=
    (ChainPoint.functionsTestHom_comp _ _ (ChainNode.discHom A.disjoint l₁ ≫ d') rfl).trans
      ((ChainPoint.functionsTestHom_congr (by
        show 𝟙 _ ≫ d'.map = d.map ≫ 𝟙 _
        rw [hd, hd'])).trans
        (ChainPoint.functionsTestHom_comp _ _ (d ≫ ChainNode.discHom A.disjoint l₀) rfl).symm)
  refine ⟨(A.restrict l₁).lift ((A.restrict l₀).compOver t rfl) (functionsTestHom X d') w, ?_⟩
  refine hom_comp_eq_of_comp (A.restrict l₁) (A.restrict h₀') _ (A.restrict h₁')
    (ChainPoint.functionsTestHom_comp d' (ChainNode.discHom A.disjoint h₀') _ (by
      rw [hd']; exact Category.comp_id _)) ?_
  rw [MapOver.lift_hom_fst]
  show (A.restrict h₀').hom ≫ (A.restrict l₀).hom ≫ t.hom = _
  rw [← Category.assoc, A.restrict_trans, A.restrict_trans, ← A.restrict_trans h₀ l,
    Category.assoc, ht, A.restrict_trans]

end Proper

variable [IsSmoothProjectiveCurve X.hom]

/-- Maps of bundles on a disc are equal when their restrictions to one on which no functions are
lost are. -/
theorem hom_eq_of_injective {D D' D'' : PuncturedDiscData X} {f : D ⟶ D'} {g : D' ⟶ D''}
    {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
    {P'' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D''))}
    (hg : Function.Injective (discFunctionsMap g)) (q : MapOver (functionsTestHom X g) P'' P')
    (e e' : MapOver (functionsTestHom X f) P' P) (h : q.hom ≫ e.hom = q.hom ≫ e'.hom) :
    e.hom = e'.hom := by
  obtain ⟨r⟩ := exists_affineRestriction P (discPoint D)
  obtain ⟨r'⟩ := exists_affineRestriction P' (discPoint D')
  obtain ⟨r''⟩ := exists_affineRestriction P'' (discPoint D'')
  obtain ⟨φ, hφ⟩ := exists_describes r r' e
  obtain ⟨φ', hφ'⟩ := exists_describes r r' e'
  obtain ⟨ψ, hψ⟩ := exists_describes r' r'' q
  have hc : ∀ b, discFunctionsMap (f ≫ g) b = discFunctionsMap g (discFunctionsMap f b) := fun b =>
    (discFunctionsMap_comp f g _ rfl b).symm
  have H := (hφ.comp hψ hc).unique (h ▸ hφ'.comp hψ hc)
  refine hφ.hom_eq hφ' (AlgHom.ext fun a => ψ.injective_of_injective hg ?_)
  exact DFunLike.congr_fun (congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom H) a

variable [IsAlgClosed k]

/-- No function on a disc off some of its points vanishes off all of them. -/
theorem injective_discFunctionsMap_of_eq {R : CommAlgCat.{u} k}
    {s p s' p' : Finset (testScheme R ⟶ X)} {hp : p ⊆ s} {hp' : p' ⊆ s'} (hs : s' = s)
    (h : p' = s') (f : (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, s', p', hp'⟩)
    (hf : f.map = 𝟙 R) : Function.Injective (discFunctionsMap f) := by
  subst hs h
  exact injective_discFunctionsMap_punctured (D := ⟨R, p', ∅, Finset.empty_subset _⟩) (hp := hp) rfl
    { map := 𝟙 R
      exists_eq := fun q hq => ⟨q, hq, by simp [testHom]⟩
      mem_punctured := fun q hq => (Finset.notMem_empty q hq).elim } rfl f hf

/-- **Agreement can be tested off all labels.** -/
theorem NodesAgree.of_le {A : ChainPoint.{u, w} X (hopfGroup k H)}
    {n₀ n₁ m m' : ChainNode A.operation} {h₀' : n₀ ≤ m'} {h₁' : n₁ ≤ m'}
    {d : n₁.disc A.points ⟶ n₀.disc A.points} (h : NodesAgree A h₀' h₁' d) (hd : d.map = 𝟙 _)
    (h₀ : n₀ ≤ m) (h₁ : n₁ ≤ m) (hm : m ≤ m') (hs : m'.support = m.support)
    (hp : m'.punctured = m'.support) : NodesAgree A h₀ h₁ d := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, hom_eq_of_injective (f := ChainNode.discHom A.disjoint h₁)
    (injective_discFunctionsMap_of_eq (congrArg _ hs) (congrArg _ hp)
      (ChainNode.discHom A.disjoint hm) rfl) (A.restrict hm)
    ((A.restrict h₀).compOver t (ChainPoint.functionsTestHom_comp d
      (ChainNode.discHom A.disjoint h₀) (ChainNode.discHom A.disjoint h₁) (by
        rw [hd]; exact Category.comp_id _))) (A.restrict h₁) ?_⟩
  rw [A.restrict_trans]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.hom) (A.restrict_trans h₀ hm)).trans ht)

/-- The disc around some points off fewer of them and the disc around these have gluing charts, and
they meet in the punctured disc around these. -/
theorem hasGlueCharts_and_isPullback {R : CommAlgCat.{u} k} {s q e e' : Finset (testScheme R ⟶ X)}
    {he : e ⊆ s} {he' : e' ⊆ q} {hq : q ⊆ s} (hemp : e = ∅) (hemp' : e' = ∅)
    {fU : (⟨R, s, e, he⟩ : PuncturedDiscData X) ⟶ ⟨R, s, q, hq⟩}
    {fq : (⟨R, s, e, he⟩ : PuncturedDiscData X) ⟶ ⟨R, q, e', he'⟩}
    {a : (⟨R, s, q, hq⟩ : PuncturedDiscData X) ⟶ ⟨R, q, q, subset_rfl⟩}
    {b : (⟨R, q, e', he'⟩ : PuncturedDiscData X) ⟶ ⟨R, q, q, subset_rfl⟩}
    (hfU : fU.map = 𝟙 R) (hfq : fq.map = 𝟙 R) (ha : a.map = 𝟙 R) (hb : b.map = 𝟙 R) :
    BeilinsonDrinfeldGrassmannian.HasGlueCharts (functionsTestHom X fU) (functionsTestHom X fq) ∧
      IsPullback (functionsTestHom X a) (functionsTestHom X b) (functionsTestHom X fU)
        (functionsTestHom X fq) := by
  subst hemp hemp'
  exact ⟨hasGlueCharts_discRestrict fU fq hfU hfq,
    isPullback_discRestrict fU fq a b hfU hfq ha hb⟩

variable {A : ChainPoint.{u, w} X (hopfGroup k H)} {n n' : ChainNode A.operation}
  {L Q : Set (Label A.operation)}

/-- **Bundles that differ only at some labels agree on a larger disc** when they do on the disc
around these labels. -/
theorem nodesAgree_of_around (hQ : Q ⊆ L)
    (h : ∀ a, ¬ (a ∈ n.inputs ↔ a ∈ n'.inputs) → ∀ j, Reaches A.operation a j →
      Near A.operation L j → j ∈ Q)
    (hn : ChainNode.AgreesOff n n' Q) (hL : ChainNode.AgreesOff n n' L)
    (hd : NodesAgree A hn.around_le (n'.around_le_offPoints Q) (𝟙 ((n.around Q).disc A.points))) :
    NodesAgree A hL.around_le (n'.around_le_offPoints L) (𝟙 ((n.around L).disc A.points)) := by
  obtain ⟨t, ht⟩ := hd
  let nQ : ChainNode A.operation :=
    { n with
      support := L
      punctured := Q
      punctured_subset := hQ }
  have l₁ : n.around L ≤ nQ := ⟨subset_rfl, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩
  have l₂ : n.around L ≤ n.around Q :=
    ⟨hQ, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩
  have l₂' : n'.around L ≤ n'.around Q :=
    ⟨hQ, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩
  have l' : n'.around L ≤ nQ :=
    ⟨subset_rfl, fun _ hj => hj.elim, fun a ha => h a fun e => ha e.symm⟩
  have hmid : nQ ≤ n.offPoints Q := ⟨hQ, fun _ hj _ => hj, fun _ ha => absurd Iff.rfl ha⟩
  have hoff : n'.offPoints Q ≤ n.offPoints Q :=
    ⟨subset_rfl, fun _ hj _ => hj, fun a ha => hn a fun e => ha e.symm⟩
  have htop : nQ ≤ n'.offPoints L := ⟨subset_rfl, fun _ hj _ => hQ hj, hL⟩
  have hemp : ChainNode.pointsAt A.points (∅ : Set (Label A.operation)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact hi
  obtain ⟨hc, hD⟩ := hasGlueCharts_and_isPullback (X := X) hemp hemp
    (fU := ChainNode.discHom A.disjoint l₁) (fq := ChainNode.discHom A.disjoint l₂)
    (a := ChainNode.discHom A.disjoint hmid)
    (b := ChainNode.discHom A.disjoint (n.around_le_offPoints Q)) rfl rfl rfl rfl
  let e : (n.around L).disc A.points ⟶ (n.around Q).disc A.points := ChainNode.discHom A.disjoint l₂
  obtain ⟨t', ht', -⟩ := hc.exists_mapOver hD (A.restrict hmid)
    (A.restrict (n.around_le_offPoints Q)) (A.restrict l₁) (A.restrict l₂)
    ((A.restrict_trans _ _).trans (A.restrict_trans _ _).symm)
    (f := functionsTestHom X (𝟙 ((n.around L).disc A.points))) (N₀ := A.torsor (n'.around L))
    (ChainPoint.functionsTestHom_comp _ _ (ChainNode.discHom A.disjoint l') (Category.comp_id _))
    rfl (A.restrict l') (t.compOver (A.restrict l₂')
      ((ChainPoint.functionsTestHom_comp (ChainNode.discHom A.disjoint l₂')
        (𝟙 ((n.around Q).disc A.points)) e rfl).trans
          (ChainPoint.functionsTestHom_comp (𝟙 ((n.around L).disc A.points)) e e rfl).symm)) (by
      show _ = (A.restrict _).hom ≫ t.hom ≫ (A.restrict l₂').hom
      rw [← A.restrict_trans hn.around_le hoff, Category.assoc, ← Category.assoc _ t.hom, ht,
        A.restrict_trans, A.restrict_trans, A.restrict_trans])
  refine ⟨t', ?_⟩
  rw [← A.restrict_trans l₁ htop, Category.assoc, ht', A.restrict_trans]

end LanglandsTheory.UnitLocus

end
