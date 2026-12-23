/-
The official triple of an open book with pages of large genus.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.AllDegreeSpread
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookImage
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LeastClass

/-!
# The official triple of an open book of large genus

On a manifold with finite first homology every supporting open book with one binding and pages of
large genus has an official triple of the two-handle whose map carries the homogeneous generator of
the canonical structure to a generator, up to sign.  That generator has the classes of the contact
diagrams.

## Main results

* `RefinedNotions.OpenBookClass.exists_genus_forall_hasTripleImage`: the triple.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open SingularHomology (integralH1)
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- Some path near the complex structure has a property that holds for a generic path. -/
theorem exists_mem_of_holdsForGenericPath {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
    {P : D.StructurePath → Prop} (hP : D.HoldsForGenericPath P)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hO : O ∈ 𝓝 (complexStructurePath D.SymProduct)) : ∃ J ∈ O, P J := by
  obtain ⟨V, hV, h⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram D hd hP
  obtain ⟨J, hJ, -, hJP⟩ := (AnalyticBridge.data D hd).exists_generic_near_complexStructure h
    (Filter.inter_mem hO hV)
  exact ⟨J, hJ.1, hJP hJ.2⟩

/-- **The official triple of a book of large genus.**  Its first diagram has homogeneous generators
of the canonical structure, and its map carries them to the class of one generator up to sign.  That
generator is a cycle over the integers and has the classes of every contact diagram. -/
theorem exists_genus_forall_hasTripleImage {X : BasedThreeManifold}
    (hX : Finite (integralH1 X.carrier)) :
    ∃ g₀ : ℕ, ∀ {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
      {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
      IsSupportingOpenBook X.orientation α K ρ → ∀ (S : BindingSurgery X K ρ) {g : ℕ}, g₀ ≤ g →
      Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0 → HasCyclicPlusGroup S ∧ ∀ s : X.SpinClass,
        ∃ (n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass)
          (n : FloerVertex (reversed X) .hat s)
          (σ : TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path)
          (v₀ : (univ : Set n.diagram.Generator)), HasTripleImage σ S.canonicalClass v₀ ∧
          (∀ o, ∃ a, n₀.diagram.IsHomogeneousGenerator o n₀.path
            (n₀.diagram.spinGenerators S.canonicalClass) a) ∧
          (∀ (hs : v₀.1 ∈ n.diagram.spinGenerators s) (o : n.diagram.Orientations),
            ∃ a : integralGroup n o,
              IsGeneratorClass (⟨v₀.1, hs⟩ : n.diagram.spinGenerators s) a) ∧
          ∀ (n' : FloerVertex (reversed X) .hat s) (v' : n'.diagram.Generator),
            IsContactDiagram X.orientation α n'.diagram v' → KeepsClasses n' v' n v₀.1 := by
  obtain ⟨w, hw⟩ := exists_forall_abs_sub_le (X := reversed X) hX
  refine ⟨w.toNat + 5, fun {K ρ α} hK S g hg hgS => ?_⟩
  have hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ := fun x hx =>
    (hK.2.1.1 x hx).1.contMDiffWithinAt
  obtain ⟨B⟩ := nonempty_bookFrame hK.2.1 S
  have hB : B.number = 2 * g := by
    obtain ⟨g', h, hgS'⟩ := B.exists_isOfType_fibration
    rw [h, hgS.genus_eq_of_punctured hgS' rfl]
  have : NeZero B.number := ⟨by omega⟩
  have hg2 : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1} := ⟨g, by omega, hgS⟩
  -- the field across the pages
  obtain ⟨T₀, hT₀, hρT⟩ := hK.2.1.2.2
  obtain ⟨b, hbc, hb⟩ := exists_isBookField hK.2.1.1 hρT
  have hbr := hb.isRelativeVectorField hbc.continuous
  have hcyc := hasCyclicPlusGroup hK.2.1 S hg2
  -- the frame
  obtain ⟨A, c, hAρ, hAF⟩ := B.exists_angle hρ
  obtain ⟨N₀, hN₀⟩ := B.exists_forall_subsingleton_homology hρ hg2
  obtain ⟨F, hF, htip⟩ := B.exists_isFrame hρ (N := N₀ + 1) (by omega)
  obtain ⟨hFA, hFc⟩ := hAF F hF
  have hcb := isGeneratorSpinClass_least hK hF htip N₀.succ_pos hFA hAρ hFc
    (k := B.number + 2) (by omega) hb hbr
  have hx := hF.isGeneratorSpinClass_bumpPoint hρ hFA hAρ hFc (n := B.number + 2) (k := 0)
    (by omega) hb hbr hcb (Or.inl rfl)
  -- the placed triple
  obtain ⟨T, _, _, _, _, φ, hφ, hw', U, e, hY, ⟨Δ, hmark⟩, hD, hU, hU', hdual, hbase, hcl, G, hG,
    hG0, hGe, hGU⟩ := exists_stage hF htip N₀.succ_pos hFA (n := B.number + 2) (by omega)
  obtain ⟨O, hO, hgen⟩ := exists_nhds_hasTripleImage_book hD hU hU' hY Δ hρ hX hF hFA hFc (by omega)
    hdual hbase hmark hcl hcyc hx (fun s hs D hD hadm => AnalyticDiagram.holdsForGenericPath_mono
      (hN₀ _ (by omega) F hF htip (B.number + 2) (by omega) _
        (mk_turns_mem hFc.isCrossingTuple (k := 0) (by omega) (Or.inl rfl)) hx s hs D hD hadm)
          fun _ h => h.2) hw (by omega)
  have hXs : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, hX⟩
  have hbase' : B.dual.toBase (e ((F.transport φ hφ).bumpPoint (B.number + 2) 1)) =
      X.basepoint := by rw [hbase, B.dual.toBase_basepoint]
  have hadm : IsAdmissibleDiagram univ (F.transport φ hφ).lower
      ((F.transport φ hφ).wound (bumpShift (B.number + 2)))
      {(F.transport φ hφ).bumpPoint (B.number + 2) 1} :=
    range_const (ι := Fin 1) (c := (F.transport φ hφ).bumpPoint (B.number + 2) 1) ▸
      hD.isAdmissible.pair (show (0 : Fin 3) ≠ 1 by decide)
  refine ⟨hcyc, fun s => ?_⟩
  -- the paths
  obtain ⟨J₀, hJ₀, ⟨h₁, h₂⟩, h₃⟩ := exists_mem_of_holdsForGenericPath
    (D := surgeredDiagram hD hU hY Δ) F.μ.pos
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticDiagram.holdsForGenericPath_and hgen
      (FurtherNotions.GenericPaths.holdsForGenericPath_mem _)) (hcyc _ F.μ.pos)) hO
  obtain ⟨J, hJ, h₄, h₅⟩ := exists_mem_of_holdsForGenericPath (D := baseDiagram hD hU' hY Δ) F.μ.pos
    (AnalyticDiagram.holdsForGenericPath_and (h₁ hJ₀)
      (FurtherNotions.GenericPaths.holdsForGenericPath_mem _)) hO
  obtain ⟨σ, hσ⟩ := h₄ hJ
  let v₀ : (univ : Set (baseDiagram hD hU' hY Δ).Generator) :=
    ⟨⟨SymmetricProductSpace.mk fun j => (F.transport φ hφ).core j (c j),
      mk_mem_torus_iff.2 (hFc.transport φ hφ).isCrossingTuple, mk_mem_torus _ c⟩, trivial⟩
  refine ⟨⟨surgeredDiagram hD hU hY Δ, J₀, hbase, ⟨fun h => absurd h (by simp [Flavour.hat]),
    fun _ => (FloerTheory.TorsionNonvanishing.isAdmissibleFor_plus (hd := F.μ.pos)
      (E := surgeredDiagram hD hU hY Δ) (by
        rwa [PointedDiagram.IsAdmissible, show range _ = _ from range_const]) _).2
      (by simp [Flavour.plus])⟩, h₂⟩,
    ⟨baseDiagram hD hU' hY Δ, J, hbase', RationalGrading.isAdmissibleFor hXs _ .hat s, h₅⟩, σ, v₀,
    hσ v₀ rfl, fun o => (h₃ hadm o).2.1, ?_⟩
  have hGi : Manifold.IsCompactlySupportedIsotopy (𝓡 3) G :=
    ⟨hG, Diffeomorph.ext hG0, univ, isCompact_univ, fun _ _ h => (h (mem_univ _)).elim⟩
  have hl : (baseDiagram hD hU' hY Δ).lowerBody =
      G 1 '' tunnelExterior (backTube B.tube) B.tunnel := by
    have h : B.dual.toBase '' B.upperBodyᶜ = (tunnelBody (backTube B.tube) B.tunnel)ᶜ :=
      image_preimage_eq (tunnelBody (backTube B.tube) B.tunnel)ᶜ B.dual.toBase.surjective
    rw [h] at hGU
    exact (congrArg closure hGU).trans ((G 1).toHomeomorph.image_closure _).symm
  have hv : ∀ j, ∃ p ∈ SymmetricProductSpace.points v₀.1.1,
      (baseDiagram hD hU' hY Δ).inclusion p = G 1 (B.inclusion (F.core j (c j))) := fun j =>
    ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨j, rfl⟩, hGe _⟩
  have ha : (range fun i => range ((baseDiagram hD hU' hY Δ).inclusion ∘
      (baseDiagram hD hU' hY Δ).lower i)) = range fun i => range (G 1 ∘ B.inclusion ∘ F.lower i) :=
    congrArg range (funext fun i => congrArg range (funext fun u => hGe _))
  have hb : (range fun i => range ((baseDiagram hD hU' hY Δ).inclusion ∘
      (baseDiagram hD hU' hY Δ).upper i)) = range fun i => range (G 1 ∘ B.inclusion ∘ F.core i) :=
    congrArg range (funext fun i => congrArg range (funext fun u => hGe _))
  exact ⟨fun hs o => exists_hasClass (levelDifferential_least_eq_zero hF hFA hFc
      (k := B.number + 2) (by omega) hGi ((hGe _).symm.trans hbase') hl ha hb hv hs o),
    fun n' v' hv' => keepsClasses_least hK hF hFA hAρ hFc (k := B.number + 2) (by omega) hGi
      ((hGe _).symm.trans hbase') hl ha hb hv hv'⟩

end RefinedNotions.OpenBookClass

end
