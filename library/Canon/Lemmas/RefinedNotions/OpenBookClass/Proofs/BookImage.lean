/-
The map of the two-handle of an open book at the homogeneous generator.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookLoops
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookStage
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundPaths
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TrivialGroup
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.WoundClass

/-!
# The map of the two-handle of an open book

The wound triple of a frame of an open book, placed in the surgered manifold with its basepoint at
that of the manifold, is an official triple of the two-handle for generic paths near the complex
structure.  If the genus is large, its map carries the homogeneous generator of the canonical
structure to the class of the least generator, up to sign.

## Main results

* `RefinedNotions.OpenBookClass.exists_nhds_hasTripleImage_book`: the image of the generator.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FurtherProofs.ContactClass
open FurtherProofs.OpenBook
open FloerAnalysis.TurnedTwoHandleTriple (reversed IsDualCore)
open SingularHomology (integralH1)
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {A : C(B.Surface, Circle)} {c : Fin (B.number + 1) → Circle} {n : ℕ}
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
  {φ : B.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det}
  {hw : (F.transport φ hφ).bumpPoint n 1 ∉ circleSet (F.transport φ hφ).lower ∪
    circleSet ((F.transport φ hφ).wound (bumpShift n)) ∪ circleSet (F.transport φ hφ).core}
  {U : Set S.result.carrier} {e : T → S.result.carrier}
  (hD : IsTurnedTriple B.dual ((F.transport φ hφ).bumpTriple n hw) U e)
  (hU : MOV.IsSide (M := (reversed S.result).toClosed) U)
  (hU' : MOV.IsSide (M := (reversed X).toClosed) (B.dual.toBase '' U))
  (hY : IsGeneric ((F.transport φ hφ).bumpTriple n hw) (.refl _))
  (Δ : MultiAnalyticData ((F.transport φ hφ).bumpTriple n hw))

/-- **The map of a placed triple of a book.**  If the degrees of essential cycles of the manifold
differ by less than the number of the tunnels of the book less two, then for generic paths near the
complex structure the placed triple is an official one, whose map carries the homogeneous generator
of the canonical structure to the least generator up to sign. -/
theorem exists_nhds_hasTripleImage_book (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hX : Finite (integralH1 X.carrier)) (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A) (hc : IsLeastTuple F A c) (hn : B.number + 1 < n)
    (hK : IsDualCore (B.dual.toBase '' U)ᶜ (fun i => B.dual.toBase ∘ e ∘ (F.transport φ hφ).core i)
      (range (K 0)))
    (hbase : e ((F.transport φ hφ).bumpPoint n 1) = S.result.basepoint)
    (hmark : (F.transport φ hφ).bumpPoint n 0 ∈ Δ.marked)
    (hcl : ∀ (z : B.Surface) (p : Fin (B.number + 1) → B.Surface) (s : S.result.SpinClass),
      IsGeneratorSpinClass (closure U) Uᶜ (fun i => e ∘ (F.transport φ hφ).lower i)
          (fun i => e ∘ (F.transport φ hφ).wound (bumpShift n) i) (e (φ z)) (e ∘ φ ∘ p) s ↔
        IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
          (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed z) (B.placed ∘ p) s)
    (hcyc : HasCyclicPlusGroup S)
    (hx : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n 1))
      (fun j => B.placed (F.wound (bumpShift n) j (F.fallTuple n c 0 j))) S.canonicalClass)
    (hvan : ∀ s, IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n 0))
      (fun j => B.placed (F.wound (bumpShift n) j (F.fallTuple n c 0 j))) s →
      ∀ D : AnalyticDiagram (-S.result.orientation), 0 < D.genus → D.IsAdmissibleFor Flavour.hat s →
        D.HoldsForGenericPath fun J => ∀ or : D.Orientations,
          Subsingleton (D.integralHomology or J Flavour.hat (D.spinGenerators s)))
    {w : ℤ} (hspread : ∀ (s : X.SpinClass) (v : FloerVertex (reversed X) .hat s)
      (o : v.diagram.Orientations) (M : v.diagram.Generator → ℤ),
      v.diagram.IsRelativeGrading (v.diagram.spinGenerators s) M →
      ∀ (x x' : v.diagram.spinGenerators s × Flavour.hat.levels →₀ ℤ) (k k' : ℤ),
        IsEssentialCycle (X := reversed X) o v.path M x k →
        IsEssentialCycle (X := reversed X) o v.path M x' k' → |k - k'| ≤ w)
    (hg : max w 2 + 2 < B.number) :
    ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin (B.number + 1) → ℂ)
        (SymmetricProductSpace T (B.number + 1))),
      O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace T (B.number + 1))) ∧
      (surgeredDiagram hD hU hY Δ).HoldsForGenericPath fun J₀ => J₀ ∈ O →
        (baseDiagram hD hU' hY Δ).HoldsForGenericPath fun J => J ∈ O →
          ∃ σ : TurnedTwoHandleTriple S.isTwoHandle (surgeredDiagram hD hU hY Δ) J₀
            (baseDiagram hD hU' hY Δ) J,
            ∀ v₀ : (univ : Set (baseDiagram hD hU' hY Δ).Generator),
              v₀.1.1 = SymmetricProductSpace.mk (fun j => (F.transport φ hφ).core j (c j)) →
                HasTripleImage σ S.canonicalClass v₀ := by
  have hw2 := le_max_right w 2
  have hw1 := le_max_left w 2
  have hn1 : 1 < n := by omega
  have hF' := isFrame_carriedBook B φ hφ hF
  have hc' := hc.transport φ hφ
  obtain ⟨g, hgB, -⟩ := B.exists_isOfType_fibration
  obtain ⟨P, hP, hne, hloop⟩ := exists_isPeriodicDomain_book (j := 1) hρ hX hF' hn1 hn1
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 1) (by omega)
  obtain ⟨ht0, -⟩ := bumpPoint_height (n := n) (j := 0) (by omega)
  -- admissibility
  have hadm : IsAdmissibleDiagram univ (F.transport φ hφ).lower (F.transport φ hφ).core
      {(F.transport φ hφ).bumpPoint n 1} :=
    range_const (ι := Fin 1) (c := (F.transport φ hφ).bumpPoint n 1) ▸
      hD.isAdmissible.pair (show (0 : Fin 3) ≠ 2 by decide)
  have hadm1 : IsAdmissibleDiagram univ (F.transport φ hφ).lower
      ((F.transport φ hφ).wound (bumpShift n)) {(F.transport φ hφ).bumpPoint n 1} :=
    range_const (ι := Fin 1) (c := (F.transport φ hφ).bumpPoint n 1) ▸
      hD.isAdmissible.pair (show (0 : Fin 3) ≠ 1 by decide)
  have hadm0 : IsAdmissibleDiagram univ (F.transport φ hφ).lower
      ((F.transport φ hφ).wound (bumpShift n)) {(F.transport φ hφ).bumpPoint n 0} :=
    (F.transport φ hφ).isAdmissibleDiagram_bump_zero (n := n) (by omega)
      (isAdmissibleDiagram_radius ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith [ht0.1], by linarith [ht0.2]⟩ hadm)
  -- the classes of tuples of points
  have hwd : (F.transport φ hφ).wound (bumpShift n) = fun j => φ ∘ F.wound (bumpShift n) j :=
    wound_transport F φ hφ (isShift_bumpShift n)
  have hι : ∀ x, (carriedBook B φ hφ).placed (φ x) = B.placed x := fun x =>
    congrArg B.placed (φ.symm_apply_apply x)
  have e₁ : (fun i => (carriedBook B φ hφ).placed ∘ (F.transport φ hφ).lower i) =
      fun i => B.placed ∘ F.lower i := funext fun i => funext fun u => hι _
  have e₂ : (fun i => (carriedBook B φ hφ).placed ∘ (F.transport φ hφ).wound (bumpShift n) i) =
      fun i => B.placed ∘ F.wound (bumpShift n) i := by
    rw [hwd]
    exact funext fun i => funext fun u => hι _
  have hcl' (p : Fin (B.number + 1) → T) (s : S.result.SpinClass)
      (h : IsGeneratorSpinClass (closure U) Uᶜ (fun i => e ∘ (F.transport φ hφ).lower i)
        (fun i => e ∘ (F.transport φ hφ).wound (bumpShift n) i)
        (e ((F.transport φ hφ).bumpPoint n 1)) (e ∘ p) s) :
      IsGeneratorSpinClass (carriedBook B φ hφ).lowerBody (carriedBook B φ hφ).upperBody
        (fun i => (carriedBook B φ hφ).placed ∘ (F.transport φ hφ).lower i)
        (fun i => (carriedBook B φ hφ).placed ∘ (F.transport φ hφ).wound (bumpShift n) i)
        ((carriedBook B φ hφ).placed ((F.transport φ hφ).bumpPoint n 1))
        ((carriedBook B φ hφ).placed ∘ p) s := by
    have h := (hcl (F.bumpPoint n 1) (φ.symm ∘ p) s).1 (by
      rwa [show φ ∘ φ.symm ∘ p = p from funext fun u => φ.apply_symm_apply _])
    rw [← e₁, ← e₂, ← hι] at h
    exact h
  -- the first generator
  let p₀ : Degeneration.Gen (F.transport φ hφ).lower ((F.transport φ hφ).wound (bumpShift n)) :=
    ⟨_, mk_turns_mem hc'.isCrossingTuple (k := 0) (by omega) (Or.inl rfl)⟩
  have hpt : φ ∘ (fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j)) = fun j =>
      (F.transport φ hφ).wound (bumpShift n) j ((F.transport φ hφ).fallTuple n c 0 j) :=
    funext fun j => (congrFun (congrFun hwd j) _).symm
  have hk : p₀ ∈ (surgeredDiagram hD hU hY Δ).spinGenerators S.canonicalClass := by
    have h := (hcl _ _ _).2 hx
    rw [hpt] at h
    exact ⟨_, rfl, h⟩
  have hloop' (x : Degeneration.Gen (F.transport φ hφ).lower
      ((F.transport φ hφ).wound (bumpShift n)))
      (hx : x ∈ (surgeredDiagram hD hU hY Δ).spinGenerators S.canonicalClass) :
      HasLoopIndex (F.transport φ hφ).lower ((F.transport φ hφ).wound (bumpShift n))
        ((F.transport φ hφ).bumpPoint n 1) (F.transport φ hφ).μ (-(B.number - 2)) x.1 := by
    obtain ⟨p, hp, hps⟩ := hx
    rw [neg_sub, ← hp]
    exact hloop p (hp.symm ▸ x.2) (hcl' p _ hps)
  -- the plus group of the fibred structure
  have hcyc' : (surgeredDiagram hD hU hY Δ).HoldsForGenericPath fun J₀ =>
      ∀ o₀ : (surgeredDiagram hD hU hY Δ).Orientations,
        Nonempty ((surgeredDiagram hD hU hY Δ).integralHomology o₀ J₀ Flavour.plus
          ((surgeredDiagram hD hU hY Δ).spinGenerators S.canonicalClass) ≃+ ℤ) :=
    AnalyticDiagram.holdsForGenericPath_mono (hcyc (surgeredDiagram hD hU hY Δ) F.μ.pos)
      fun J hJ o₀ => (hJ hadm1 o₀).1
  -- the basepoint before the first turn
  have hz (i) : (F.transport φ hφ).bumpPoint n 0 ∉ range ((surgeredDiagram hD hU hY Δ).lower i) ∧
      (F.transport φ hφ).bumpPoint n 0 ∉ range ((surgeredDiagram hD hU hY Δ).upper i) := by
    have h := (F.transport φ hφ).bumpPoint_notMem (n := n) (j := 0) (by omega)
    exact ⟨fun hi => h (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi⟩))),
      fun hi => h (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hi⟩)))⟩
  obtain ⟨k', hk', -⟩ := SpinClass.existsUnique_mem_spinGenerators
    (rebased (surgeredDiagram hD hU hY Δ) ((F.transport φ hφ).bumpPoint n 0) hz hmark) p₀
  have hvan' : (rebased (surgeredDiagram hD hU hY Δ) ((F.transport φ hφ).bumpPoint n 0) hz
      hmark).HoldsForGenericPath fun J₀ => ∀ o₀, Subsingleton ((rebased (surgeredDiagram hD hU hY Δ)
        ((F.transport φ hφ).bumpPoint n 0) hz hmark).integralHomology o₀ J₀ Flavour.hat
          ((rebased (surgeredDiagram hD hU hY Δ) ((F.transport φ hφ).bumpPoint n 0) hz
            hmark).spinGenerators k')) := by
    have hadm' := (FloerTheory.TorsionNonvanishing.isAdmissibleFor_plus (hd := F.μ.pos)
      (E := rebased (surgeredDiagram hD hU hY Δ) ((F.transport φ hφ).bumpPoint n 0) hz hmark)
      (by rwa [PointedDiagram.IsAdmissible, show range _ = _ from range_const]) k').2
        (by simp [Flavour.plus])
    refine hvan k' ?_ _ F.μ.pos ⟨fun h => absurd h (by simp [Flavour.hat]), fun _ => hadm'⟩
    obtain ⟨q, hq, hqs⟩ := hk'
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q _).1 hq
    have h := SpinClass.isGeneratorSpinClass_comp_perm σ hqs
    refine (hcl (F.bumpPoint n 0) (fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j)) k').1 ?_
    rw [hpt, hσ]
    exact h
  -- the spread of the degrees on the manifold of the book
  have hXs : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, hX⟩
  have hbase' : B.dual.toBase (e ((F.transport φ hφ).bumpPoint n 1)) = X.basepoint := by
    rw [hbase, B.dual.toBase_basepoint]
  have hspread' : (baseDiagram hD hU' hY Δ).HoldsForGenericPath fun J =>
      ∀ (o : (baseDiagram hD hU' hY Δ).Orientations) (t : X.SpinClass)
        (M : (baseDiagram hD hU' hY Δ).Generator → ℤ),
        (baseDiagram hD hU' hY Δ).IsRelativeGrading ((baseDiagram hD hU' hY Δ).spinGenerators t) M →
        ∀ (v v' : (baseDiagram hD hU' hY Δ).spinGenerators t × Flavour.hat.levels →₀ ℤ) (k k' : ℤ),
          IsEssentialCycle (X := reversed X) o J M v k →
          IsEssentialCycle (X := reversed X) o J M v' k' → |k - k'| < B.number - 2 :=
    AnalyticDiagram.holdsForGenericPath_mono
      (FurtherNotions.GenericPaths.holdsForGenericPath_mem (baseDiagram hD hU' hY Δ))
      fun J hJ o t M hM v v' k k' h h' => (hspread t ⟨baseDiagram hD hU' hY Δ, J, hbase',
        RationalGrading.isAdmissibleFor hXs _ .hat t, hJ⟩ o M hM v v' k k' h h').trans_lt (by omega)
  refine exists_nhds_hasTripleImage hD hU hU' hY Δ (by omega) hn (hF.hasFarData.transport φ hφ) hadm
    (hA.transport φ hφ) hc' (isHandleTriple_book hρ hX hF' hn1 hn1) hP hne (by omega) ?_ ?_ hX
    S.isTwoHandle B.outEnd_eq ?_ hK rfl hk hloop' hcyc' hk' hvan' hspread'
  · exact ⟨g - 1, by omega⟩
  · exact isTorsionGenerator_wound hw ⟨(F.s₀, _), abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) ht.1,
      ht.2.trans_le (by norm_num)⟩, rfl⟩
  · refine (F.transport φ hφ).hasSubordinatePosition_wound (isShift_bumpShift n)
      fun i hi p hp he => hi ?_
    exact (F.transport φ hφ).band_disjoint i (F.transport φ hφ).μ p _ (hp.trans_lt (by norm_num))
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) he

end RefinedNotions.OpenBookClass

end
