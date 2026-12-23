/-
The contact class modulo two as the image of the fibred class, in every three-manifold.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.HatContacts
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ModelChoice
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SideValues
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookValue
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LeastClass
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ReducedSteps
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TripleValue
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ContactDiagrams

/-!
# Values of surgeries on bindings over the field with two elements

Over the field with two elements the surgery on the binding of an open book has the contact class as
its value if and only if the class of the open book is the contact element.  On manifolds with
finite first homology this is so for all open books with pages of large genus.

## Main results

* `RefinedNotions.exists_genus_forall_hasValue_hatContacts`: manifolds with finite first homology.
* `RefinedNotions.isCobordismClass_iff_of_hasValue`: the class of an open book.
* `RefinedNotions.OpenBookClass.exists_genus_forall_isCobordismClass_iff`: on manifolds with finite
  first homology it is the contact element, for pages of large genus.
-/

open Set HeegaardFloer FloerAnalysis StatementNotions Manifold3 FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open SingularHomology (integralH1)
open scoped Manifold ContDiff Polynomial DirectSum ENNReal

noncomputable section

namespace RefinedNotions

open OpenBookClass ClosedTwist

variable {X : BasedThreeManifold}

section ContactElement

variable {s : (reversed X).SpinClass} {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Contact diagrams** are diagrams of vertices of the structure of a contact form, and their
generators have classes there. -/
theorem exists_isContactDiagram_vertex (hα : IsContactForm X.orientation α)
    (hs : IsContactSpinClass X.orientation α s) : ∃ (n : FloerVertex (reversed X) .hat s)
      (x : n.diagram.spinGenerators s) (g : n.floerGroup),
        IsContactDiagram X.orientation α n.diagram x.1 ∧ IsGeneratorClass x g := by
  obtain ⟨D, x, hw, -, hx, hxs⟩ := exists_isContactDiagram_basepoint hα X.basepoint
  obtain ⟨n, rfl⟩ := exists_vertex_eq hx hw s
  obtain ⟨g, hg, -⟩ := FloerTheory.ContactClass.existsUnique_isGeneratorClass n x hx
    (isAdmissible_of_isContactDiagram hx) (hxs s hs)
  exact ⟨n, ⟨x, hxs s hs⟩, g, hx, hg⟩

open scoped Classical in
/-- **The contact element** is the class of a generator that has the classes of the contact
diagrams. -/
theorem isContactElement_of_iff (hα : IsContactForm X.orientation α)
    (hs : IsContactSpinClass X.orientation α s) {n' : FloerVertex (reversed X) .hat s}
    {v₀ : n'.diagram.Generator} (hv₀ : ∀ (hs : v₀ ∈ n'.diagram.spinGenerators s)
      (o : n'.diagram.Orientations), ∃ a : StatementNotions.integralGroup n' o,
        IsGeneratorClass (⟨v₀, hs⟩ : n'.diagram.spinGenerators s) a)
    (H : ∀ (n : FloerVertex (reversed X) .hat s) (v : n.diagram.Generator),
      IsContactDiagram X.orientation α n.diagram v → KeepsClasses n v n' v₀) :
    ∃ hv : v₀ ∈ n'.diagram.spinGenerators s, ∀ g', IsGeneratorClass
      (⟨v₀, hv⟩ : n'.diagram.spinGenerators s) g' → ∀ c : FloerLimit (reversed X) .hat s,
        IsContactElement X α (DirectSum.of (FloerLimit (reversed X) .hat) s c) ↔
          c = FloerLimit.of n' g' := by
  obtain ⟨c₀, hc₀, -⟩ := exists_isContactElement hα (hasCarriedDiagrams X.orientation X.basepoint α)
  obtain ⟨n, x, g, hx, hg⟩ := exists_isContactDiagram_vertex hα hs
  obtain ⟨hv, -⟩ := H n x.1 hx x.2
  refine ⟨hv, fun g' hg' c => ?_⟩
  rw [hc₀, ← (hc₀ _).1 ⟨s, n, x, g, hx, hg, rfl⟩,
    ← floerLimit_eq_of_keepsClasses (H n x.1 hx) x.2 hv (fun o =>
      (FloerTheory.ContactClass.existsUnique_isGeneratorClass_integral n x.1 hx
        (isAdmissible_of_isContactDiagram hx) x.2 o).exists) (hv₀ hv) hg hg']
  exact (DirectSum.of_injective s).eq_iff

end ContactElement

/-- **Finite first homology.** The surgery on the binding of an open book with pages of large genus
carries the fundamental class of the fibred manifold to the contact class. -/
theorem exists_genus_forall_hasValue_hatContacts (hX : Finite (integralH1 X.carrier)) :
    ∃ g₀ : ℕ, ∀ {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
      {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
      IsSupportingOpenBook X.orientation α K ρ → ∀ {g : ℕ}, g₀ ≤ g →
        Surface.IsOfType ↥({q | ρ q = 1} \ range (K 0)) g 0 1 →
          ∀ S : BindingSurgery X K ρ, hatContacts.HasValue S α := by
  obtain ⟨g₀, hg₀⟩ := exists_genus_forall_hasTripleImage hX
  refine ⟨g₀, fun {K ρ α} hK {g} hg hP S E hE k hk s a c ha hc W hW => ?_⟩
  subst hk
  obtain ⟨m, a, ha, rfl⟩ := ha
  obtain ⟨hs, hc⟩ := hc
  obtain ⟨hS, H⟩ := hg₀ hK S hg (isOfType_fibration hK.2.1 hP S)
  obtain ⟨n₀, n, σ, v₀, hσ, -, hv, hv₀⟩ := H s
  obtain ⟨hv, hc'⟩ := isContactElement_of_iff hs.1 hs hv hv₀
  obtain ⟨g', hg', hmap⟩ := exists_forall_map_eq hS (v := ⟨v₀.1, hv⟩) hσ
  obtain ⟨o⟩ := n₀.diagram.nonempty_orientations
  obtain ⟨b, hb⟩ := exists_isHomogeneousGenerator_vertex hS n₀ o
  obtain ⟨g₁, hg₁, -⟩ := FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex n₀ o b
  obtain ⟨μ, hμ⟩ := exists_isMap_vertex σ
  obtain rfl := (hc' g' hg' c).1 hc
  obtain ⟨V, hV, hVT⟩ := exists_isTubeSide_turned σ
  rw [floerLimit_of_eq_of_isPlusGenerator ha
    (isPlusGenerator_of_isHomogeneousGenerator hS hb hg₁)]
  exact goesTo_of_isTubeSide S.isTwoHandle.2.1 (.inl fun n => genus_pos_of_bindingSurgery S _) hVT
    hW (goesTo_of_isMap σ hE hV hμ (hmap σ rfl o b g₁ μ hb hg₁ hμ))

/-- The two-handle of a surgery on a binding, turned around, has triples for official vertices of
any two structures. -/
theorem exists_turnedTwoHandleTriple {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
    (S : BindingSurgery X K ρ) (k : (reversed S.result).SpinClass) (s : (reversed X).SpinClass) :
    ∃ (n₀ : FloerVertex (reversed S.result) .hat k) (n : FloerVertex (reversed X) .hat s),
      Nonempty (TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle S.isTwoHandle
  obtain ⟨R, ⟨D⟩⟩ := exists_dualTube E.tube E.preservesOrientation fun h =>
    E.basepoint_notMem S.isTwoHandle.2.1 (DualTube.range_subset_closedTube E.tube h)
  obtain ⟨T, -, -⟩ := exists_triangleChoice E D S.isTwoHandle hE (P := fun _ _ => True)
    (Q := fun _ _ => True)
    (fun _ _ _ => ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun _ _ => trivial⟩)
    (fun _ _ _ => ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun _ _ => trivial⟩)
  exact ⟨T.source k, T.target s, ⟨T.triple⟩⟩

open scoped Classical in
/-- **The class of an open book** whose surgery has the contact class as its value is the contact
element. -/
theorem isCobordismClass_iff_of_hasValue {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hK : IsSupportingOpenBook X.orientation α K ρ) {S : BindingSurgery X K ρ}
    (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) (H : hatContacts.HasValue S α)
    {s : (reversed X).SpinClass} (hs : IsContactSpinClass X.orientation α s)
    (n : FloerVertex (reversed X) .hat s) {D₀ : AnalyticDiagram (-S.result.orientation)}
    {J₀ : D₀.StructurePath} (hJ₀ : J₀ ∈ GenericPaths D₀)
    (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ n.diagram n.path) (or₀ : D₀.Orientations)
    (e : n.diagram.homology n.path .hat univ) :
    IsCobordismClass α σ or₀ e ↔ ∃ (h : n.floerGroup)
      (ι : n.floerGroup →ₗ[(ZMod 2)[X]] n.diagram.homology n.path .hat univ),
      InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (Prod.map (fun x => ⟨x.1, trivial⟩) id)) ι ∧ ι h = e ∧
      IsContactElement X α (DirectSum.of _ s (FloerLimit.of n h)) := by
  have hS := hasCyclicPlusGroup hK.2.1 S hg
  let n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass :=
    ⟨D₀, J₀, inclusion_basepoint_turned σ n.inclusion_basepoint,
      isAdmissibleFor_hat (isAdmissible_turned σ).1 _, hJ₀⟩
  -- the contact element
  obtain ⟨m, x, b, hx, hb⟩ := exists_isContactDiagram_vertex hs.1 hs
  obtain ⟨y, hy⟩ := (bijective_floerLimit_of n).2 (FloerLimit.of m b)
  have hc : IsContactElement X α (DirectSum.of _ s (FloerLimit.of n y)) :=
    hy ▸ ⟨_, m, x, b, hx, hb, rfl⟩
  obtain ⟨c₀, hc₀, -⟩ :=
    exists_isContactElement hs.1 (hasCarriedDiagrams X.orientation X.basepoint α)
  -- the value of the maps
  obtain ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle S.isTwoHandle
  obtain ⟨V, hV, hVT⟩ := exists_isTubeSide_turned (n₀ := n₀) σ
  have key : ∀ o a (g : n₀.floerGroup) μ, D₀.IsHomogeneousGenerator o J₀
      (D₀.spinGenerators S.canonicalClass) a → IsModTwoReduction a g →
        σ.IsMap (D₀.spinGenerators S.canonicalClass) univ μ →
          μ g = (homologyFunctor (ZMod 2)).map (inclusion n) y := fun o a g μ ha hg hμ =>
    map_eq_of_goesTo (n₀ := n₀) σ hE hV hμ (H E hE rfl
      ⟨n₀, g, isPlusGenerator_of_isHomogeneousGenerator hS (m := n₀) ha hg, rfl⟩ ⟨hs, hc⟩ V hVT)
  constructor
  · rintro ⟨-, -, -, -, ⟨a, g₁, _, ha, hg₁, μ, hμ, rfl⟩, h⟩
    obtain ⟨ι, hι⟩ := exists_inducesOnHomology_inclusion n
    refine ⟨y, ι, hι, ?_, hc⟩
    exact (map_inclusion_eq n hι y).symm.trans ((key _ a g₁ μ ha hg₁ hμ).symm.trans
      (h _ a g₁ _ ha hg₁ ⟨μ, hμ, rfl⟩))
  · rintro ⟨y', ι, hι, rfl, hy'⟩
    obtain rfl : y' = y := (bijective_floerLimit_of n).1
      (DirectSum.of_injective s (((hc₀ _).1 hy').trans ((hc₀ _).1 hc).symm))
    obtain ⟨a, ha⟩ := exists_isHomogeneousGenerator_vertex hS n₀ or₀
    obtain ⟨g₁, hg₁, -⟩ := FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex n₀ or₀ a
    obtain ⟨μ, hμ⟩ := exists_isMap_vertex (n₀ := n₀) σ
    refine ⟨hK, hJ₀, n.mem_generic, hg, ⟨a, g₁, _, ha, hg₁, μ, hμ, rfl⟩, ?_⟩
    rintro o a g₁ _ ha hg₁ ⟨μ, hμ, rfl⟩
    exact (key o a g₁ μ ha hg₁ hμ).trans (map_inclusion_eq n hι y')

open scoped Classical in
/-- **The contact class modulo two** of a manifold with finite first homology, by open books. -/
theorem OpenBookClass.exists_genus_forall_isCobordismClass_iff
    (hX : Finite (integralH1 X.carrier)) :
    ∃ g₀ : ℕ, ∀ {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
      {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
      IsSupportingOpenBook X.orientation α K ρ → ∀ {g : ℕ}, g₀ ≤ g →
      Surface.IsOfType ↥({q | ρ q = 1} \ range (K 0)) g 0 1 → ∀ (S : BindingSurgery X K ρ)
        {s : (reversed X).SpinClass}, IsContactSpinClass X.orientation α s →
      (∃ (n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass)
        (n : FloerVertex (reversed X) .hat s), Nonempty
          (TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path)) ∧
      ∀ (n : FloerVertex (reversed X) .hat s) {D₀ : AnalyticDiagram (-S.result.orientation)}
        {J₀ : D₀.StructurePath}, J₀ ∈ GenericPaths D₀ →
        ∀ (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ n.diagram n.path)
          (or₀ : D₀.Orientations) (e : n.diagram.homology n.path .hat univ),
          IsCobordismClass α σ or₀ e ↔ ∃ (h : n.floerGroup)
            (ι : n.floerGroup →ₗ[(ZMod 2)[X]] n.diagram.homology n.path .hat univ),
            InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
              (Prod.map (fun x => ⟨x.1, trivial⟩) id)) ι ∧ ι h = e ∧
            IsContactElement X α (DirectSum.of _ s (FloerLimit.of n h)) := by
  obtain ⟨g₀, hg₀⟩ := exists_genus_forall_hasValue_hatContacts hX
  exact ⟨max g₀ 2, fun {K ρ α} hK {g} hg hP S s hs => ⟨exists_turnedTwoHandleTriple S _ s,
    fun n _ _ hJ₀ σ or₀ e => isCobordismClass_iff_of_hasValue hK
      ⟨g, le_of_max_le_right hg, isOfType_fibration hK.2.1 hP S⟩
      (hg₀ hK (le_of_max_le_left hg) hP S) hs n hJ₀ σ or₀ e⟩⟩

end RefinedNotions

end
