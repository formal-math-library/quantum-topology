/-
The choices for the exact triangle in which the second map is that of a two-handle turned around.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.ExactTriangle
import Canon.Lemmas.FloerAnalysis.Flavours.DataGenericPath
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SecondTop
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.TriangleChoice
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.TurnedPairs
import Canon.Lemmas.RefinedNotions.SignedTriangle.PairProperties
import Canon.Lemmas.FurtherNotions.GenericPaths.Membership
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleSplice

/-!
# Choices in a model of the surgery triangle

In a model of the surgery triangle generic paths near the complex structure and generic families
over the triangles make the maps of the tops exact.  So if the three pairs are embedded in `-R`,
`-Z` and `-Y` with the last two as the ends of a two-handle turned around, they are the choices for
an exact triangle in which the second map is that of the two-handle.

## Main results

* `RefinedNotions.ClosedTwist.exists_generic_of_pairEmbedding`: generic paths of an embedded pair.
* `RefinedNotions.ClosedTwist.exists_triangleChoice_of_model`: the choices in a model.
* `RefinedNotions.ClosedTwist.exists_triangleChoice`: the choices for a two-handle.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.TwoHandle FloerAnalysis.Surgery
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open Manifold3 (circleSet)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RefinedNotions.ClosedTwist

/-- Exactness in homology, for chains. -/
theorem exists_of_exact_homologyMap {U V W : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {δU : U →ₗ[ZMod 2] U} {δV : V →ₗ[ZMod 2] V} {δW : W →ₗ[ZMod 2] W} {f : U →ₗ[ZMod 2] V}
    {g : V →ₗ[ZMod 2] W} {hf : f ∘ₗ δU = δV ∘ₗ f} {hg : g ∘ₗ δV = δW ∘ₗ g}
    (h : Function.Exact (homologyMap f hf) (homologyMap g hg)) (u : V) (hu : δV u = 0)
    (hgu : ∃ w, δW w = g u) : ∃ r v, δU r = 0 ∧ u = f r + δV v := by
  obtain ⟨a, ha⟩ := (h (homologyMk δV ⟨u, hu⟩)).1 (by
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff]
    exact hgu)
  obtain ⟨r, rfl⟩ := homologyMk_surjective δU a
  rw [homologyMap_homologyMk, eq_comm, homologyMk_eq_iff] at ha
  obtain ⟨v, hv⟩ := ha
  exact ⟨r, v, r.2, eq_add_of_sub_eq' hv.symm⟩

variable {M : MultiDiagram 4} {Δ : MultiAnalyticData M} {m : Fin M.k}

/-- **Generic paths of an embedded pair** near the complex structure are generic for its diagram,
and have any generic property. -/
theorem exists_generic_of_pairEmbedding [Subsingleton (Fin M.k)] {X : BasedThreeManifold}
    {i j : Fin 4} {h : i < j} (E : PairEmbedding X Δ m h) {P : E.diagram.StructurePath → Prop}
    (hP : E.diagram.HoldsForGenericPath P) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      (Δ.pairData i j h.ne).HoldsForGenericPath fun J =>
        J ∈ O → J ∈ GenericPaths E.diagram ∧ P J := by
  have hd : 0 < E.diagram.genus + 1 - 1 := M.d_pos
  exact AnalyticBridge.exists_holdsForGenericPath_of_diagram E.diagram hd
    (AnalyticDiagram.holdsForGenericPath_and (FurtherNotions.GenericPaths.holdsForGenericPath_mem _) hP)

/-- The diagram of an embedded pair is admissible. -/
theorem isAdmissible_diagram [Subsingleton (Fin M.k)] {X : BasedThreeManifold} {i j : Fin 4}
    {h : i < j} (E : PairEmbedding X Δ m h) : E.diagram.IsAdmissible :=
  (KnotFloer.SurgeryFormula.isAdmissible_analyticDiagramOfData_iff E.isDiagram E.sphere_eq_const
    (Δ.pairData i j h.ne).exists_isNearlySymmetric (Δ.pairData i j h.ne).meetsEveryRegion
    ((Δ.pairData i j h.ne).w_mem m) (Δ.pairData i j h.ne).disjoint_closure).2 E.isAdmissible

variable {Y Z R : BasedThreeManifold}

/-- **Generic paths of three embedded pairs** near the complex structure, with generic properties
of the last two and of the upper families. -/
theorem exists_generic_of_pairEmbeddings [Subsingleton (Fin M.k)]
    (A₁ : PairEmbedding (reversed R) Δ m (show (0 : Fin 4) < 1 by decide))
    (A₂ : PairEmbedding (reversed Z) Δ m (show (0 : Fin 4) < 2 by decide))
    (A₃ : PairEmbedding (reversed Y) Δ m (show (0 : Fin 4) < 3 by decide))
    {P : A₂.diagram.StructurePath → Prop} (hP : A₂.diagram.HoldsForGenericPath P)
    {P' : A₃.diagram.StructurePath → Prop} (hP' : A₃.diagram.HoldsForGenericPath P')
    {T : M.PathOn → Prop} (hT : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath T) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∃ U : ∀ i j : Fin 4, i < j → M.PathOn → Prop,
        (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (U i j h)) ∧
        ∀ J : Fin 4 → Fin 4 → M.PathOn, (∀ i j (h : i < j), J i j ∈ O ∧ U i j h (J i j)) →
          J 0 1 ∈ GenericPaths A₁.diagram ∧ (J 0 2 ∈ GenericPaths A₂.diagram ∧ P (J 0 2)) ∧
            (J 0 3 ∈ GenericPaths A₃.diagram ∧ P' (J 0 3)) ∧ T (J 2 3) := by
  obtain ⟨O₁, hO₁, g₁⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram A₁.diagram
    (Nat.lt_of_lt_of_eq M.d_pos rfl) (FurtherNotions.GenericPaths.holdsForGenericPath_mem _)
  obtain ⟨O₂, hO₂, g₂⟩ := exists_generic_of_pairEmbedding A₂ hP
  obtain ⟨O₃, hO₃, g₃⟩ := exists_generic_of_pairEmbedding A₃ hP'
  refine ⟨_, Filter.inter_mem hO₁ (Filter.inter_mem hO₂ hO₃), fun i j _ J =>
    (i = 0 → j = 1 → J ∈ O₁ → J ∈ GenericPaths A₁.diagram) ∧
    (i = 0 → j = 2 → J ∈ O₂ → J ∈ GenericPaths A₂.diagram ∧ P J) ∧
    (i = 0 → j = 3 → J ∈ O₃ → J ∈ GenericPaths A₃.diagram ∧ P' J) ∧ (i = 2 → j = 3 → T J),
    fun i j h => ?_, fun J hJ => ?_⟩
  · obtain ⟨G, hG, hd, H⟩ := (Δ.pairData i j h.ne).toNearlySymmetricData.holdsForGenericPath_forall
      (P := ![_, _, _, _]) (Fin.forall_fin_succ.2
        ⟨holdsForGenericPath_imp (h₀ := by decide) g₁ i j h.ne, Fin.forall_fin_succ.2
          ⟨holdsForGenericPath_imp g₂ i j h.ne, Fin.forall_fin_two.2
            ⟨holdsForGenericPath_imp g₃ i j h.ne, holdsForGenericPath_imp hT i j h.ne⟩⟩⟩)
    exact ⟨G, hG, hd, fun J hJ => ⟨H J hJ 0, H J hJ 1, H J hJ 2, H J hJ 3⟩⟩
  · exact ⟨(hJ 0 1 (by decide)).2.1 rfl rfl (hJ 0 1 (by decide)).1.1,
      (hJ 0 2 (by decide)).2.2.1 rfl rfl (hJ 0 2 (by decide)).1.2.1,
      (hJ 0 3 (by decide)).2.2.2.1 rfl rfl (hJ 0 3 (by decide)).1.2.2,
      (hJ 2 3 (by decide)).2.2.2.2 rfl rfl⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- Regular families of one triple as a property of all families. -/
theorem holdsForGenericPaths_isRegularFamily {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ =>
      Δ.IsRegularFamily 3 J a b c (L a b c) := by
  refine ⟨fun i j J => ∀ h : i < j, (Δ.pairData i j h.ne).IsPath J, fun i j h =>
    ⟨univ, IsGδ.univ, dense_univ, fun J _ _ => J.2.1⟩, fun J hJ => ?_⟩
  refine ⟨fun i j l L => Δ.IsRegularFamily 3 J i j l L, fun i j l hij hjl => ?_,
    fun L L' hL _ => hL a b c hab hbc⟩
  exact FurtherProofs.FloerNaturality.holdsForGenericTriangleFamily_isRegularFamily hij.ne
    hjl.ne (hij.trans hjl).ne (by norm_num) ENNReal.ofNat_ne_top (hJ i j hij hij) (hJ j l hjl hjl)
    (hJ i l (hij.trans hjl) (hij.trans hjl))

variable {C : Knot.Link (𝓡 3) Y.carrier 1} {S : Knot.Tube C}

/-- **The choices for an exact triangle** in a model of the surgery triangle, with any generic
properties of the paths of the last two manifolds. -/
theorem exists_triangleChoice_of_model [Subsingleton (Fin M.k)] (E : DualTube Y Z S)
    (D : DualTube Z R E.tube) {W : BasedCobordism Y Z}
    {c : Y.carrier × unitInterval → W.bordism.carrier} (hW : W.IsTwoHandle S c)
    (hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    {e : ℕ} {C' : Fin e → Circle → M.Surface} {Q K : Set M.Surface}
    {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
    {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
    {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
    {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
    {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}
    (H : TriangleModel Δ C' Q K circ lo hi ch q z O θ θ' g)
    (A₁ : PairEmbedding (reversed R) Δ m (show (0 : Fin 4) < 1 by decide))
    (A₂ : PairEmbedding (reversed Z) Δ m (show (0 : Fin 4) < 2 by decide))
    (A₃ : PairEmbedding (reversed Y) Δ m (show (0 : Fin 4) < 3 by decide))
    (hA : IsTurnedPair E A₂ A₃) (h₁ : ∀ x, E.toBase (D.toBase (A₁.inclusion x)) = A₃.inclusion x)
    (h₃ : ∀ x, A₃.inclusion x ∉ S.closedTube)
    (hθ : IsTorsionGenerator (range ∘ M.curve 1) (range ∘ M.curve 2) (M.w m) θ)
    (hθ' : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
      Δ.IsRegularPath 3 2 3 (by decide) J → IsTopGenerator (range ∘ M.curve 2) (range ∘ M.curve 3)
        (M.w m) J (Finsupp.single (θ', ⟨0, mem_Iic.2 le_rfl⟩) 1))
    {P : ∀ D : AnalyticDiagram (-Z.orientation), D.StructurePath → Prop}
    {P' : ∀ D : AnalyticDiagram (-Y.orientation), D.StructurePath → Prop}
    (hP : A₂.diagram.HoldsForGenericPath (P A₂.diagram))
    (hP' : A₃.diagram.HoldsForGenericPath (P' A₃.diagram)) :
    ∃ T : TriangleChoice E D hW hE, P T.second.diagram (T.path 0 2) ∧
      P' T.third.diagram (T.path 0 3) := by
  have hadm := hA.isAdmissible
  obtain ⟨O', hO', U, hU, key⟩ := exists_generic_of_pairEmbeddings A₁ A₂ A₃ hP hP' hθ'
  obtain ⟨J, L, hJ, hL, c₁, c₂, -, hexact, -⟩ := exists_paths_exact_triangle (H.inter hO')
    (E := fun J L => Δ.IsRegularFamily 3 J 0 2 3 (L 0 2 3))
    (fun i j hij => by
      obtain ⟨U, hUδ, hU, hP⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved _
        (hadm.pair hij.ne) (Δ.pairData i j hij.ne)
      exact ⟨U, hUδ, hU, fun J hJ => (hP J hJ).2.2.1⟩)
    (Δ.holdsForGenericTriangleFamilies_and
      (Δ.holdsForGenericPaths_triangleFacts hadm H.notMem H.vanishes)
      (holdsForGenericPaths_isRegularFamily (by decide) (by decide)))
    (MultiDiagram.exists_isLevelSystem _ H.notMem H.vanishes)
    (fun i j h J => Δ.IsRegularPath 3 i j h.ne J ∧ U i j h J) fun i j h =>
      (Δ.holdsForGenericPath_isRegularPath (p := 3) (by norm_num) ENNReal.ofNat_ne_top
        h.ne).and_of_compactSpace (hU i j h)
  obtain ⟨p₁, p₂, p₃, ht⟩ := key J fun i j h => ⟨(hJ i j h).2.2.2, (hJ i j h).2.1.2⟩
  have r := (hJ 2 3 (by decide)).2.1.1
  exact ⟨⟨⟨M, Δ, m, A₂, A₃, hA, h₃, J, L, θ', p₂.1, p₃.1, ⟨r.path, r.regular, r.regular_reverse⟩,
    ht r, hL⟩, A₁, h₁, θ, p₁, hθ, c₁, exists_of_exact_homologyMap hexact⟩, p₂.2, p₃.2⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A generator that represents the top generator belongs to a torsion structure. -/
theorem isTorsionGenerator_of_isTopGenerator {A : Type*} [TopologicalSpace A] [ChartedSpace ℂ A]
    [RiemannSurface A] [Nonempty A] {d : ℕ} {a b : Fin d → Set A} {w : A} {J}
    {θ : ↥(torus a ∩ torus b)} {i} (h : IsTopGenerator a b w J (Finsupp.single (θ, i) 1)) :
    IsTorsionGenerator a b w θ := by
  obtain ⟨-, _, _, -, hθ, -⟩ := h
  exact (hθ (θ, i) (Finsupp.mem_support_iff.2 (by
    rw [Finsupp.single_eq_same]
    exact one_ne_zero))).1

/-- The first top of a frame belongs to a torsion structure. -/
theorem isTorsionGenerator_topFirst {A : Type} [TopologicalSpace A] [ChartedSpace ℂ A]
    [RiemannSurface A] [Nonempty A] [CompactSpace A] [ConnectedSpace A] {n : ℕ}
    {F : TriangleFrame A n} {Q K : Set A} {circ : A → Fin (n + 1)} {lo hi : A → ℝ}
    {ch : A → OpenPartialHomeomorph (univ : Set A) ℂ} {q : A → ZMod 4 → A} {ε : ℝ} {hε : 0 < ε}
    {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (h16 : ε < 1 / 16)
    (hr : ε ≤ F.radius / 2) (hA : _root_.Surface.IsOfType A (n + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (hM : (F.quadruple h hA hc).IsAdmissible) (Δ : MultiAnalyticData (F.quadruple h hA hc))
    (m : Fin (F.quadruple h hA hc).k) :
    IsTorsionGenerator (range ∘ (F.quadruple h hA hc).curve 1)
      (range ∘ (F.quadruple h hA hc).curve 2) ((F.quadruple h hA hc).w m) (h.topFirst hA hc) := by
  obtain ⟨J, ⟨-, hJ⟩, hJ'⟩ := ((FurtherProofs.OpenBook.holdsForGenericPath_isTopGenerator_topFirst
    h h16 hr hA hc hM Δ m).and_of_compactSpace (Δ.holdsForGenericPath_isRegularPath (p := 3)
      (by norm_num) ENNReal.ofNat_ne_top (show (1 : Fin 4) ≠ 2 by decide))).exists_path
  exact isTorsionGenerator_of_isTopGenerator (hJ hJ')

/-- **The choices for an exact triangle** with the two-handle from `Y` to `Z` turned around exist,
with any generic properties of the paths of `-Z` and `-Y`. -/
theorem exists_triangleChoice (E : DualTube Y Z S) (D : DualTube Z R E.tube)
    {W : BasedCobordism Y Z} {c : Y.carrier × unitInterval → W.bordism.carrier}
    (hW : W.IsTwoHandle S c)
    (hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    {P : ∀ D : AnalyticDiagram (-Z.orientation), D.StructurePath → Prop}
    {Q : ∀ D : AnalyticDiagram (-Y.orientation), D.StructurePath → Prop}
    (hP : ∀ D : AnalyticDiagram (-Z.orientation), 0 < D.genus → D.IsAdmissible →
      D.HoldsForGenericPath (P D))
    (hQ : ∀ D : AnalyticDiagram (-Y.orientation), 0 < D.genus → D.IsAdmissible →
      D.HoldsForGenericPath (Q D)) :
    ∃ T : TriangleChoice E D hW hE, P T.second.diagram (T.path 0 2) ∧
      Q T.third.diagram (T.path 0 3) := by
  obtain ⟨A, _, _, _, _, _, _, n, F, hA, hcoarse, ε₂, hε₂, hM⟩ :=
    exists_turnedPairs hW.1 hW.2.1 E D
  obtain ⟨Q, K, circ, lo, hi, ch, q, z, -, ε₀, hε₀, hmodel⟩ := F.exists_triangleModel hA hcoarse
  have hr := F.radius_pos
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (lt_min hε₀ hε₂)
    (lt_min (by norm_num : (0 : ℝ) < 1 / 16) (half_pos hr)))
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨h₀, h₂⟩, h16, hlt⟩ := hlt
  have hε' : ε ≤ 1 := by linarith
  obtain ⟨hs, hmodel⟩ := hmodel ε hε hε' h₀
  obtain ⟨hc, hM⟩ := hM Q K circ lo hi ch q ε hε hε' hs h₂
  obtain ⟨hadm, hmodel⟩ := hmodel hc
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (F.quadruple hs hA hc)
  obtain ⟨O, g, H⟩ := hmodel Δ
  obtain ⟨E₀, E₁, E₂, hE', i₁, i₂, -⟩ := hM Δ hadm
  exact exists_triangleChoice_of_model E D hW hE H E₀ E₁ E₂ hE' i₁ i₂
    (isTorsionGenerator_topFirst hs h16 hlt.le hA hc hadm Δ _)
    (holdsForGenericPath_isTopGenerator_topSecond hs h16 hlt.le hA hc hadm Δ _)
    (hP _ (F.quadruple hs hA hc).d_pos (isAdmissible_diagram E₁))
    (hQ _ (F.quadruple hs hA hc).d_pos (isAdmissible_diagram E₂))

end RefinedNotions.ClosedTwist

end
