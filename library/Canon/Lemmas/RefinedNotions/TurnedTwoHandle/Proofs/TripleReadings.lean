/-
The triangle maps of a two-handle turned around, read in the pairs of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatTriples
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TotalReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TurnedTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.SideReadings

/-!
# The map of a two-handle turned around in the pairs of handlebodies

The hat complex of all generators of a diagram is the sum of the complexes of the single `Spin^c`
structures.  The map of a two-handle turned around has values in it.  Its part in the generators
with the label of a pair of handlebodies is the morphism of an exchange of the second handlebody.

## Main results

* `RefinedNotions.isReadBy_third`: the third circles of a two-handle turned around.
* `RefinedNotions.exists_turnedFamilies`: the circles of a two-handle turned around, read on the
  surface of another diagram.
* `RefinedNotions.exists_turnedVertices`: its triangles there.
* `RefinedNotions.exists_projection_comp`: the map of a two-handle turned around.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FurtherProofs.ContactClass
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.Isotopy
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (reversed X₀).orientation} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {s₀ : (reversed X₀).SpinClass}
  {s : (reversed X).SpinClass} {F : BasedSurface} {E : PointedDiagram}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {d₀ : D₀.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P Q : BodyPair F}

/-- **The third circles** of a two-handle turned around are circles of the second handlebody of its
second diagram. -/
theorem isReadBy_third (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x) (hQ : IsDiagramPair s D d Q)
    (hd : 0 < D₀.genus + 1 - 1) :
    Q.upper.IsReadBy d₀ ((triple σ.toTripleData hd).curve 2) := by
  obtain ⟨a, ha, hr⟩ := hQ.upper
  obtain ⟨τ, hτ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq
    (pointed D (pos_of_turnedTwoHandle' σ)).upper_disjoint (fun i j hij => by
      have h1 := (disjoint_image_iff σ.surfaceEquiv.1.injective).2
        ((triple σ.toTripleData hd).curve_disjoint 2 hij)
      rwa [← range_comp, ← range_comp] at h1) (fun _ => range_nonempty _)
    (fun _ => range_nonempty _) σ.surfaceEquiv.2.1.2.1
  refine ha.isReadBy τ fun i => (hr (τ i)).trans ?_
  rw [← hτ, ← range_comp, ← range_comp]
  exact congrArg range (funext fun t => hσ _)

/-- **The circles of a two-handle turned around**, on the surface of another diagram. -/
theorem exists_turnedFamilies (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)
    (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x) (hP : IsDiagramPair s₀ D₀ d₀ P)
    (hQ : IsDiagramPair s D d Q) (hd : 0 < D₀.genus + 1 - 1) :
    ∃ (a b b' : CircleFamily E)
      (hc : IsAdmissibleFamily m (exchangeSides e m P Q) ![a, b, b'] ![0, 1, 2]),
      IsCarriedMulti hc.choose.multi (triple σ.toTripleData hd) id (e.trans d₀.symm) := by
  set G := pointed D₀ hd
  set M := triple σ.toTripleData hd
  set Φ := d₀.trans e.symm
  have hde : ∀ x, e (Φ x) = d₀ x := fun x => e.apply_symm_apply _
  have hΦ : IsOrientationPreservingOn Φ univ := hP.isReadOn.isOrientationPreservingOn he
  have hw : Φ (G.w (0 : Fin 1)) = E.w m := e.injective ((hde _).trans
    (hP.isReadOn.map_point.trans he.map_point.symm))
  have hg : E.genus = G.genus := E.isOfType.genus_unique (G.isOfType.of_homeomorph Φ.toHomeomorph)
  have hdE : E.d = G.d := by
    have h2 := E.d_add_one
    have h3 := G.d_add_one
    have h4 : G.k = 1 := rfl
    omega
  have hM : AreFamilies G M.curve := ⟨M.two_le, fun i => ⟨M.curve_isSmoothEmbedding i,
    M.curve_disjoint i, fun m => M.w_notMem m i, M.component i⟩, M.transverse,
      fun _ _ _ => circleSet_inter_eq_empty M⟩
  let c : Fin 3 → CircleFamily E := fun i => imageCircles Φ hdE (M.curve i)
  have hc₀ : ∀ i, IsDiagramFamily E (c i) := fun i =>
    isDiagramFamily_imageCircles hdE rfl hk hw (hM.isDiagramFamily i)
  have hr : ∀ i, (range fun k => range (Φ ∘ M.curve i k)) = range (range ∘ c i) := fun i =>
    range_imageCircles hdE _
  have hs : ∀ i, (range fun k => range (Φ.symm ∘ c i k)) = range (range ∘ M.curve i) := fun i =>
    range_range_symm_comp Φ.toEquiv (hr i)
  have hc : AreFamilies E c :=
    areFamilies_of_range_eq M (MOV.isOrientationPreservingOn_symm hΦ) hc₀ hs
  have hadm : hc.multi.IsAdmissible := by
    have h := AreGuarded.of_carried (f := .minus) (m := (0 : Fin 1)) hdE hw
      (hM.areGuarded_zero rfl (isAdmissible_triple σ hd) univ ∅) hr
    exact h.isAdmissible hc (union_empty _)
  -- the handlebodies
  have rel : ∀ {V : Body F} {i}, V.IsReadBy d₀ (M.curve i) →
      AreEquivalentFamilies (E.w m) (bodyCircles e m V) (c i) := fun {V i} hV => by
    obtain ⟨τ, hτ⟩ := exists_equiv_of_carried (hM.isDiagramFamily i) (hc₀ i) (hr i)
    exact (Body.IsReadBy.of_carried (D := G) hde hV hτ).areEquivalentFamilies_bodyCircles hk he
      (hc₀ i).isSmoothEmbedding
  have hv : c = ![c 0, c 1, c 2] := funext fun i => by fin_cases i <;> rfl
  have key : IsAdmissibleFamily m (exchangeSides e m P Q) c ![0, 1, 2] :=
    ⟨hc, hadm, Fin.forall_fin_succ.2 ⟨rel hP.lower, Fin.forall_fin_succ.2 ⟨rel hP.upper,
      Fin.forall_fin_succ.2 ⟨rel (isReadBy_third σ hσ hQ hd), fun i => i.elim0⟩⟩⟩⟩
  have : Subsingleton (Fin E.k) := by
    rw [hk]
    infer_instance
  refine ⟨c 0, c 1, c 2, hv ▸ key, surjective_id, hg.symm, hk, rfl, fun i => ?_, fun l _ =>
    Subsingleton.elim m l ▸ Φ.toEquiv.symm_apply_eq.2 hw.symm⟩
  fin_cases i
  exacts [hs 0, hs 1, hs 2]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {n₀ : FloerVertex (reversed X₀) .hat s₀}
  {n : FloerVertex (reversed X) .hat s}
  (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path)
  {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- **The morphism of an exchange** at the circles of a two-handle turned around. -/
theorem exists_turnedPaths (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)
    (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x) (hR : IsUpperExchange P Q)
    (hψ : IsOrientationPreservingOn (e.trans d₀.symm) univ) {a b b' : CircleFamily E}
    (hc : IsAdmissibleFamily m (exchangeSides e m P Q) ![a, b, b'] ![0, 1, 2])
    (hC : IsCarriedMulti hc.choose.multi (triple σ.toTripleData (pos_of_turnedTwoHandle σ)) id
      (e.trans d₀.symm)) :
    let Z : MarkedSurface E.Surface := ⟨n₀.diagram.Surface, e.trans d₀.symm, hψ⟩
    ∃ (r : CirclePath (pairTuples e m P) (hc.choose.isDiagramFamily 0) (hc.choose.isDiagramFamily 1)
        (hc.choose.crosses 0 1 (by decide)) Z)
      (q : CirclePath (pairTuples e m Q) (hc.choose.isDiagramFamily 0) (hc.choose.isDiagramFamily 2)
        (hc.choose.crosses 0 2 (by decide)) Z),
      IntertwinesPaths (Homeomorph.refl n₀.diagram.Surface) r.2.1 n₀.path ∧
      IntertwinesPaths σ.surfaceEquiv.1 q.2.1 n.path ∧
      ∀ J₂ θ L, IsTurnedTriangle σ (pos_of_turnedTwoHandle σ) J₂ θ L →
        ∃ c₁ h₀, turnHom (isExchanged_of_isAdmissibleFamily hk he hR hc) r q =
            VariableComplex.homMk (C := circleComplex m .hat r) (C' := circleComplex m .hat q)
              (levelMap c₁ Flavour.hat.levels) h₀ ∧
          ∀ x v i (G₀ : Set n₀.diagram.Generator) (x' : G₀) (y : ↥(univ : Set n.diagram.Generator)),
            Carries (e.trans d₀.symm) x.1.1 x'.1.1 → Carries (e.trans d.symm) v.1.1 y.1.1 →
              σ.coefficient L θ G₀ univ x' y i = c₁ x v i := by
  intro Z
  have hd := pos_of_turnedTwoHandle σ
  have hd' := pos_of_turnedTwoHandle' σ
  obtain ⟨Δ, e', he', hreg, hrule⟩ := hC.exists_data hψ (tripleData σ.toTripleData hd)
  obtain ⟨hJ, hJ'⟩ := isRegularPath_turned σ hd hd'
    (FloerTheory.GenericPaths.isRegular_of_mem hd n₀.mem_generic)
    (FloerTheory.GenericPaths.isRegular_of_mem hd' n.mem_generic)
  have hr := hreg 0 1 (by decide) _ _ hJ
  have hq := hreg 0 2 (by decide) _ _ hJ'
  have hr' := (isNearlySymmetricPathFor_markedMultiData Z Δ (i := 0) (j := 1) (by decide)).1 hr.path
  have hq' := (isNearlySymmetricPathFor_markedMultiData Z Δ (i := 0) (j := 2) (by decide)).1 hq.path
  refine ⟨⟨Δ.pairData 0 1 (by decide), _, hr', isLowRegular_of_isRegularPath hr _⟩,
    ⟨Δ.pairData 0 2 (by decide), _, hq', isLowRegular_of_isRegularPath hq _⟩,
    intertwinesPaths_castPath hC.d_eq (intertwinesPaths_id n₀.path),
    intertwinesPaths_castPath hC.d_eq σ.intertwines, fun J₂ θ L hL => ?_⟩
  let S : ∀ i j : Fin 3, Set (hc.choose.multi.Generator i j) := fun i j =>
    {x | x.1 ∈ exchangeTuples e m P Q (![0, 1, 2] j) ((![a, b, b'] : Fin 3 → CircleFamily E) i)
      ((![a, b, b'] : Fin 3 → CircleFamily E) j)}
  obtain ⟨h₀, e₀⟩ := turnHom_eq_homMk hc.choose (i := 0) (j := 1) (l := 2)
    (isExchanged_of_isAdmissibleFamily hk he hR hc) (by decide) (by decide) (by decide)
    (r := ⟨Δ.pairData 0 1 (by decide), _, hr', isLowRegular_of_isRegularPath hr _⟩)
    (q := ⟨Δ.pairData 0 2 (by decide), _, hq', isLowRegular_of_isRegularPath hq _⟩) hr' hq'
    ((hrule 0 1 2 (by decide) (by decide) m 0 .hat S _ L hL.family).1 _ θ hL.path hL.top).1
  refine ⟨_, h₀, e₀, fun x v i G₀ x' y hx hy => ?_⟩
  obtain ⟨ε, hε, -, hcoef⟩ := exists_carriedOutput σ hd
  have h1 : e' 0 1 x.1 = x'.1 := Subtype.ext ((he' 0 1 x.1).unique hx)
  have h2 : ε ⟨e' 0 2 v.1, trivial⟩ = y := by
    refine Subtype.ext (Subtype.ext ((hε _).unique (carries_of_comp_eq (Ψ := e.trans d₀.symm)
      (κ := e.trans d.symm) (funext fun p => d.injective ?_) (he' 0 2 v.1) hy)))
    exact (hσ _).trans ((d₀.apply_symm_apply _).trans (d.apply_symm_apply _).symm)
  refine (hcoef L θ G₀ x' y i).trans ?_
  rw [← h2, Equiv.symm_apply_apply, ← h1]
  rfl

/-- **Vertices of the two pairs** in which the diagrams of a two-handle turned around are read, with
the triangles of regular data. -/
theorem exists_turnedVertices (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)
    (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x) (hP : IsDiagramPair s₀ n₀.diagram d₀ P)
    (hQ : IsDiagramPair s n.diagram d Q) (hR : IsUpperExchange P Q) :
    ∃ (v : PairVertex e m .hat P) (w : PairVertex e m .hat Q),
      IsReadVertex n₀ (e.trans d₀.symm) v ∧ IsReadVertex n (e.trans d.symm) w ∧
      ∀ J₂ θ L, IsTurnedTriangle σ (pos_of_turnedTwoHandle σ) J₂ θ L →
        ∃ c₁ h₀, hatHom hk he hR v w = VariableComplex.homMk (C := v.complex) (C' := w.complex)
            (levelMap c₁ Flavour.hat.levels) h₀ ∧
          ∀ x y i (G₀ : Set n₀.diagram.Generator) (x' : G₀)
              (y' : ↥(univ : Set n.diagram.Generator)),
            Carries (e.trans d₀.symm) x.1.1 x'.1.1 → Carries (e.trans d.symm) y.1.1 y'.1.1 →
              σ.coefficient L θ G₀ univ x' y' i = c₁ x y i := by
  obtain ⟨a, b, b', hc, hC⟩ := exists_turnedFamilies σ hk he hσ hP hQ (pos_of_turnedTwoHandle σ)
  have hψ₀ : IsOrientationPreservingOn (e.trans d₀.symm) univ :=
    he.isOrientationPreservingOn hP.isReadOn
  obtain ⟨r, q, hr, hq, htri⟩ := exists_turnedPaths σ hk he hσ hR hψ₀ hc hC
  have hσψ : ∀ p, σ.surfaceEquiv.1 (e.trans d₀.symm p) = e.trans d.symm p := fun p =>
    d.injective ((hσ _).trans ((d₀.apply_symm_apply _).trans (d.apply_symm_apply _).symm))
  have hcurve : ∀ {c : CircleFamily E} {k k' : ℕ} {u : Fin k → Circle → n₀.diagram.Surface}
      {u' : Fin k' → Circle → n.diagram.Surface},
      (range fun i => range (e.trans d₀.symm ∘ c i)) = range (range ∘ u) →
        (range fun i => range (σ.surfaceEquiv.1 ∘ u i)) = range (range ∘ u') →
          (range fun i => range (e.trans d.symm ∘ c i)) = range (range ∘ u') := by
    intro c k k' u u' h h'
    have h1 : (range fun i => range (σ.surfaceEquiv.1 ∘ u i)) =
        (σ.surfaceEquiv.1 '' ·) '' range (range ∘ u) := by
      rw [← range_comp]
      exact congrArg range (funext fun i => range_comp _ _)
    rw [← h', h1, ← h, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    rw [comp_apply, ← range_comp]
    exact congrArg range (funext fun t => (hσψ _).symm)
  refine ⟨⟨a, b, _, _, _, hc.choose_spec.2 0, hc.choose_spec.2 1, (isSidedClass_isPairSetting hk
      he).pair (isPairSetting_hat hk hc (i := 0) (j := 1) (by decide) rfl rfl) (i := 0) (j := 1)
        (by decide) rfl rfl, _, r⟩,
    ⟨a, b', _, _, _, hR.lower_eq ▸ hc.choose_spec.2 0, hc.choose_spec.2 2,
      (isSidedClass_isPairSetting hk he).pair (isPairSetting_hat hk hc (i := 0) (j := 2) (by decide)
        (congrArg (bodyCircles e m) hR.lower_eq) rfl) (i := 0) (j := 2) (by decide) rfl rfl, _, q⟩,
    isReadVertex_of_marking hk hP ⟨hψ₀, fun j => hC.w j 0, hC.curve 0, hC.curve 1⟩
      ⟨Homeomorph.refl _, ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl, hr⟩,
    isReadVertex_of_marking hk hQ ⟨he.isOrientationPreservingOn hQ.isReadOn, fun j =>
      (hσψ _).symm.trans ((congrArg σ.surfaceEquiv.1 (hC.w j 0)).trans
        σ.surfaceEquiv.2.1.2.2.2.1), hcurve (hC.curve 0) σ.surfaceEquiv.2.1.1,
          hcurve (hC.curve 2) σ.surfaceEquiv.2.1.2.1⟩
      ⟨σ.surfaceEquiv.1, σ.surfaceEquiv.2.1.2.2.2.2.2, hσψ, hq⟩, fun J₂ θ L hL => ?_⟩
  obtain ⟨c₁, h₀, e₀, hc₁⟩ := htri J₂ θ L hL
  exact ⟨c₁, h₀, (hatHom_eq_turnHom hk he hR hc r q).trans e₀, hc₁⟩

/-- **The map of a two-handle turned around** is the morphism of an exchange of the second
handlebody, in the generators with the label of the second pair. -/
theorem exists_projection_comp (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)
    (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x) (hP : IsDiagramPair s₀ n₀.diagram d₀ P)
    (hQ : IsDiagramPair s n.diagram d Q) (hR : IsUpperExchange P Q) (v : PairVertex e m .hat P)
    (v' : PairVertex e m .hat Q) :
    ∃ π : totalComplex n ⟶ v'.complex,
      (∀ μ, σ.IsMap (n₀.diagram.spinGenerators s₀) univ μ →
        ∃ (φ : n₀.Chains →ₗ[ZMod 2] TotalChains n) (hφ : _), InducesOnHomology φ μ ∧
          VariableComplex.homMk (C := vertexComplex n₀) (C' := totalComplex n) φ hφ ≫ π =
            hP.hom hk he v ≫ hatHom hk he hR v v') ∧
      ∀ t (ht : n.diagram.IsAdmissibleFor .hat t),
        (∀ h' : IsDiagramPair t n.diagram d Q,
          inclusion (withClass n ht) ≫ π = IsDiagramPair.hom (n := withClass n ht) hk he h' v' ∧
            ∃ r : v'.complex ⟶ vertexComplex (withClass n ht),
              π ≫ r = projection (withClass n ht)) ∧
        (¬ IsDiagramPair t n.diagram d Q → ∃ h₀, inclusion (withClass n ht) ≫ π =
          VariableComplex.homMk (C := vertexComplex (withClass n ht)) (C' := v'.complex) 0 h₀) := by
  obtain ⟨v₀, w₀, hv₀, hw₀, htri⟩ := exists_turnedVertices σ hk he hσ hP hQ hR
  let I := vertexIso (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he) w₀ v'
  refine ⟨totalPart hk hQ hw₀ ≫ I.hom, fun μ hμ => ?_,
    fun t ht => ⟨fun h' => ⟨?_, ?_⟩, fun h' => ?_⟩⟩
  · have hreg := FloerTheory.GenericPaths.isRegular_of_mem (pos_of_turnedTwoHandle σ) n₀.mem_generic
    have hreg' := FloerTheory.GenericPaths.isRegular_of_mem (pos_of_turnedTwoHandle' σ) n.mem_generic
    obtain ⟨J₂, θ, L, hL, hind⟩ := exists_turnedTriangles σ hreg hreg' hμ
    have hφ := hL.isEquivariantChainMap σ hreg hreg'
      (HeegaardFloer.isClassClosed_spinGenerators _ s₀) (f := .hat)
      fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
    obtain ⟨c₁, h₀, e₁, hc₁⟩ := htri J₂ θ L hL
    have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
    have e₂ : VariableComplex.homMk (C := vertexComplex n₀) (C' := totalComplex n) _ hφ ≫
        totalPart hk hQ hw₀ = hv₀.hom hk ≫ hatHom hk he hR v₀ w₀ := by
      rw [e₁]
      refine (VariableComplex.homMk_comp (C := vertexComplex n₀) (C' := totalComplex n)
        (C'' := w₀.complex) _ _).trans (Eq.trans (homMk_congr (C := vertexComplex n₀)
          (C' := w₀.complex) ?_ _ _) (VariableComplex.homMk_comp (C := vertexComplex n₀)
            (C' := v₀.complex) (C'' := w₀.complex) _ _).symm)
      exact partOn_comp_levelMap (injective_labelled hw₀) (κ := hv₀.member) fun x y i =>
        hc₁ (hv₀.member x) y i _ x _ (hv₀.carries_iff.2 rfl) (carries_labelled hw₀ y)
    have e₃ : hP.hom hk he v ≫ hatHom hk he hR v v' =
        hv₀.hom hk ≫ hatHom hk he hR v₀ w₀ ≫ I.hom := by
      rw [← hP.hom_eq hk he hv₀ v, Category.assoc, vertexIso_comp_hatHom,
        hatHom_comp_vertexIso hk he hR v₀ w₀ v']
    exact ⟨_, hφ, hind, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ I.hom) e₂).trans
      ((Category.assoc _ _ _).trans e₃.symm))⟩
  · rw [← Category.assoc]
    exact (congrArg (· ≫ I.hom) (inclusion_comp_totalPart hk hQ hw₀ ht h')).trans
      (h'.hom_eq hk he _ v')
  · obtain ⟨r, hr⟩ := exists_totalPart_comp hk hQ hw₀ ht h'
    exact ⟨I.inv ≫ r, by rw [Category.assoc, Iso.hom_inv_id_assoc, hr]⟩
  · refine ⟨.zero, ?_⟩
    rw [← Category.assoc]
    exact (congrArg (· ≫ I.hom) (inclusion_comp_totalPart_eq_zero hk hQ hw₀ ht h')).trans
      Limits.zero_comp

end RefinedNotions

end
