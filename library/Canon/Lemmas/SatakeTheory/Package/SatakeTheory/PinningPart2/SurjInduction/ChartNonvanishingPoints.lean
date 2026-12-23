import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.Points
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateSectionClosure

/-!
# The rational points of the closed twisted pairs

Let `θ` and `μ` be dominant, bounded in levels `N` and `M`. Over the chart of a lattice `y Λ₀` of
level `N` the pairs over the two orbits go into the closed product with the image of the Schubert
variety of `μ`. So the rational points of the closure of the twisted pairs are the `(y Λ₀, y h Λ₀)`
with `y` over the closure of the orbit of `θ` and `h` over that of `μ`.

## Main results

* `SatakeTheory.exists_loop_of_mem_closure_pairPoints`
* `SatakeTheory.mem_closure_pairPoints_iff`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace HopfAlgebra LanglandsStatement
  LanglandsSatake SatakePackage.LanglandsSatake

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) (P : BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG in
/-- A loop of a class in the closed orbit of a cocharacter of level `N` is of level `N`. -/
theorem isBounded_of_mem_closure_arcOrbit {θ : X →+ ℤ} (hb : ρ.IsBounded N (P.loopPoint θ))
    {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure (P.arcOrbit θ)) :
    ρ.IsBounded N g := by
  obtain ⟨g', hg', he⟩ := ρ.exists_isBounded_of_mem_closure hG P (N := N)
    ⟨_, P.loopPoint θ, ⟨hb, 1, by simp⟩, rfl⟩ hg
  exact ρ.isBounded_of_class_eq hG P he hg'

include hG in
/-- A class in the closed orbit of a dominant cocharacter is in the orbit of a translation of it. -/
theorem exists_mem_arcOrbit_of_mem_closure {θ : X →+ ℤ} (hθ : P.IsDominant θ)
    {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure (P.arcOrbit θ)) :
    ∃ a, P.grassmannianPoint a ∈ closure (P.arcOrbit θ) ∧
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit a := by
  rw [P.closure_arcOrbit_eq hG hθ] at hg ⊢
  obtain ⟨a, ha, hga⟩ := Set.mem_iUnion₂.1 hg
  exact ⟨a, Set.mem_biUnion ha ⟨1, by dsimp only; rw [map_one, one_mul]; rfl⟩, hga⟩

variable {θ μ : X →+ ℤ} (hμ : P.IsDominant μ) (hbθ : ρ.IsBounded N (P.loopPoint θ))
  (hbμ : ρ.IsBounded M (P.loopPoint μ))

section Chart

variable {R : Type u} [CommRing R] [Algebra k R] (D : SliceData ρ M (M + N) R)
  (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k)
  (hq : D.jetPointHom.left ≫ (graphLattice ρ M (M + N)).left =
    Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u.left)
  (hlocus : loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u.left =
    D.jetPointHom.left '' (Spec.map (CommRingCat.ofHom
      (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
        (u.left ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))))

include hG hq hlocus hbθ hbμ in
/-- **In the embedded product over a chart the second factor of the closed twisted pairs is in the
image of the Schubert variety of `μ`.** -/
theorem preimage_chartEmbedding_closure_pairPoints_subset
    [IsOpenImmersion (chartEmbedding D u).left] :
    (chartEmbedding D u).left ⁻¹' closure (pairPoints ρ P (M + N) (M + N) θ μ) ⊆
      (prod.snd : parameterSpace (k := k) R ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
        ((constantGraft D).left '' ρ.schubertVariety P M μ) := by
  have : IsClosedImmersion (constantGraft D).left := isClosedImmersion_constantGraft D
  have : Mono (chartEmbedding D u) := Over.mono_of_mono_left _
  let T := parameterSpace (k := k) R ⨯ ρ.latticeAmbient (M + N) k
  let E := chartEmbedding D u
  have := isProper_ambientPair ρ (M + N) (M + N)
  have : LocallyOfFiniteType T.hom := by
    rw [← Over.w E]
    infer_instance
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  refine (E.left.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage).trans
    (closure_minimal ?_ (((constantGraft D).left.isClosedEmbedding.isClosedMap _
      isClosed_closure).preimage (Scheme.Hom.continuous _)))
  rintro z ⟨⟨g, h⟩, ⟨-, -, hgθ, hhμ⟩, hz⟩
  dsimp only at hz hgθ hhμ
  have hzc : z ∈ closedPoints T.left := by
    have hs := (closedPoint_mem_closedPoints
      (prod.lift (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h))) :
        IsClosed {(prod.lift (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h))).left.base
          (IsLocalRing.closedPoint k)}).preimage E.left.continuous
    rwa [hz, ← Set.image_singleton, E.left.isEmbedding.injective.preimage_image] at hs
  obtain ⟨x, rfl⟩ : ∃ x : baseOver k k ⟶ T, x.left (IsLocalRing.closedPoint k) = z :=
    ⟨Over.homMk (pointOfClosedPoint T.hom z hzc) (by
      refine (pointOfClosedPoint_comp T.hom z hzc).trans ?_
      simp), pointOfClosedPoint_apply T.hom z hzc _⟩
  have hx : x ≫ E = prod.lift (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h)) := by
    refine Over.OverMorphism.ext (ext_of_apply_closedPoint_eq
      (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).hom ((Over.w (x ≫ E)).trans ?_)
      ((Over.w (prod.lift (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h)))).trans ?_) ?_)
    · exact Spec.map_id _
    · exact Spec.map_id _
    · exact hz.symm
  have hfst : (x ≫ prod.fst) ≫ u = ρ.loopPoint (M + N) g := by
    rw [Category.assoc, ← chartEmbedding_fst, ← Category.assoc, hx, prod.lift_fst]
  have hgN : ρ.IsBounded N g := LanglandsSatake.isBounded_of_mem_arcOrbit hbθ hgθ
  obtain ⟨y, hy, hyp, hval⟩ := exists_loop_chartEmbedding ρ hG P D u hq hlocus (x ≫ prod.fst) (by
    rw [hfst]; exact subset_closure ⟨g, hgN, rfl⟩)
  have hmono : ∀ {l : LoopGroup k H k}, ρ.IsBounded N l → ρ.IsBounded (M + N) l :=
    fun hl => isBounded_mono ρ (Nat.le_add_left N M) hl
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1
    ((ρ.loopClosedPoint_eq_iff_class hG P (hmono hy) (hmono hgN)).1
      (congrArg (fun q : baseOver k k ⟶ ρ.latticeAmbient (M + N) k =>
        q.left (IsLocalRing.closedPoint k)) (hyp.symm.trans hfst)))
  have hgh : y * (ArcGroup.toLoopGroup k H k c * h) = g * h := by
    rw [hc, ← mul_assoc, mul_inv_cancel_left]
  have hch : loopQuotientPoint k H (CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k c * h) ∈
      P.arcOrbit μ := P.arc_mul_mem_arcOrbit μ c hhμ
  have hb := LanglandsSatake.isBounded_of_mem_arcOrbit hbμ hch
  refine ⟨_, subset_closure ⟨_, ⟨hb, hch⟩, rfl⟩, ?_⟩
  have he : x = prod.lift (x ≫ prod.fst)
      (ρ.loopPoint M (ArcGroup.toLoopGroup k H k c * h) ≫ constantGraft D) := by
    rw [← cancel_mono E, hval _ hb, hgh, hx, ← hyp, hfst]
  exact (congrArg (fun q : baseOver k k ⟶ ρ.latticeAmbient (M + N) k =>
    q.left (IsLocalRing.closedPoint k)) ((congrArg (· ≫ prod.snd) he).trans
      (prod.lift_snd _ _))).symm

end Chart

include hG hμ hbθ hbμ in
/-- **A rational point of the closed twisted pairs over `y Λ₀` is `(y Λ₀, y h Λ₀)` with `h Λ₀` in
the Schubert variety of `μ`.** -/
theorem exists_loop_of_mem_closure_pairPoints {y : LoopGroup k H k} (hy : ρ.IsBounded N y)
    {x : baseOver k k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k}
    (hfst : x ≫ prod.fst = ρ.loopPoint (M + N) y)
    (hx : x.left (IsLocalRing.closedPoint k) ∈
      closure (pairPoints ρ P (M + N) (M + N) θ μ)) :
    ∃ h : LoopGroup k H k, ρ.IsBounded M h ∧
      ρ.loopClosedPoint M h ∈ ρ.schubertVariety P M μ ∧
      x = prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h)) := by
  obtain ⟨R, _, _, D, u₀, _, hyu, huhom, ⟨hpq, -⟩, hlocus⟩ :=
    exists_torsorChart_image ρ hG P (M := M) hy
  let u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k := Over.homMk u₀ huhom
  have : IsOpenImmersion u.left := ‹IsOpenImmersion u₀›
  have := isOpenImmersion_chartEmbedding D u
  have hq : D.jetPointHom.left ≫ (graphLattice ρ M (M + N)).left =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u.left := hpq
  have hlocus' : loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u.left =
      D.jetPointHom.left '' (Spec.map (CommRingCat.ofHom
        (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
          (u.left ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))) := hlocus
  have : Mono (chartEmbedding D u) := Over.mono_of_mono_left _
  have : IsClosedImmersion (constantGraft D).left := isClosedImmersion_constantGraft D
  have := isProper_ambientPair ρ (M + N) (M + N)
  let T := parameterSpace (k := k) R ⨯ ρ.latticeAmbient (M + N) k
  obtain ⟨z, hz⟩ : x.left (IsLocalRing.closedPoint k) ∈ Set.range (chartEmbedding D u).left := by
    rw [range_chartEmbedding, Set.mem_preimage]
    change (x ≫ prod.fst).left (IsLocalRing.closedPoint k) ∈ _
    rw [hfst]
    exact hyu
  have hzc : z ∈ closedPoints T.left := by
    have hs := (closedPoint_mem_closedPoints x :
      IsClosed {x.left (IsLocalRing.closedPoint k)}).preimage
        (chartEmbedding D u).left.continuous
    rwa [← hz, ← Set.image_singleton,
      (chartEmbedding D u).left.isEmbedding.injective.preimage_image] at hs
  have : LocallyOfFiniteType T.hom := by
    rw [← Over.w (chartEmbedding D u)]
    infer_instance
  obtain ⟨x', rfl⟩ : ∃ x' : baseOver k k ⟶ T, x'.left (IsLocalRing.closedPoint k) = z :=
    ⟨Over.homMk (pointOfClosedPoint T.hom z hzc) (by
      refine (pointOfClosedPoint_comp T.hom z hzc).trans ?_
      simp), pointOfClosedPoint_apply T.hom z hzc _⟩
  have hx' : x' ≫ chartEmbedding D u = x := by
    refine Over.OverMorphism.ext (ext_of_apply_closedPoint_eq
      (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).hom
      ((Over.w (x' ≫ chartEmbedding D u)).trans ?_) ((Over.w x).trans ?_) hz)
    · exact Spec.map_id _
    · exact Spec.map_id _
  have hp : (x' ≫ prod.fst) ≫ u = ρ.loopPoint (M + N) y := by
    rw [Category.assoc, ← chartEmbedding_fst, ← Category.assoc, hx', hfst]
  obtain ⟨y₀, hy₀, hyp, hval⟩ :=
    exists_loop_chartEmbedding ρ hG P D u hq hlocus' (x' ≫ prod.fst) (by
      rw [hp]; exact subset_closure ⟨y, hy, rfl⟩)
  obtain ⟨q, hqμ, hqx⟩ := preimage_chartEmbedding_closure_pairPoints_subset hG P ρ hbθ hbμ D u hq
    hlocus' (show (chartEmbedding D u).left _ ∈ _ from hz.symm ▸ hx)
  have hq' : q ∈ closedPoints (ρ.latticeAmbient M k).left := by
    have hs : IsClosed {(prod.snd : T ⟶ _).left (x'.left (IsLocalRing.closedPoint k))} :=
      closedPoint_mem_closedPoints (x' ≫ prod.snd)
    have := hs.preimage (constantGraft D).left.continuous
    rwa [← hqx, ← Set.image_singleton,
      (constantGraft D).left.isEmbedding.injective.preimage_image] at this
  obtain ⟨h₀, ⟨hh₀, hh₀μ⟩, rfl⟩ := (ρ.schubertVariety_inter_closedPoints hG P
    (⟨_, P.loopPoint μ, ⟨hbμ, 1, by simp⟩, rfl⟩ : (ρ.schubertPoints P M μ).Nonempty)).subset
      ⟨hqμ, hq'⟩
  have hsnd : x' ≫ prod.snd = ρ.loopPoint M h₀ ≫ constantGraft D := by
    refine Over.OverMorphism.ext (ext_of_apply_closedPoint_eq
      (ρ.latticeAmbient (M + N) k).hom ((Over.w (x' ≫ prod.snd)).trans ?_)
      ((Over.w (ρ.loopPoint M h₀ ≫ constantGraft D)).trans ?_) hqx.symm)
    · exact Spec.map_id _
    · exact Spec.map_id _
  have hmono : ∀ {l : LoopGroup k H k}, ρ.IsBounded N l → ρ.IsBounded (M + N) l :=
    fun hl => isBounded_mono ρ (Nat.le_add_left N M) hl
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1
    ((ρ.loopClosedPoint_eq_iff_class hG P (hmono hy) (hmono hy₀)).1
      (congrArg (fun q : baseOver k k ⟶ ρ.latticeAmbient (M + N) k =>
        q.left (IsLocalRing.closedPoint k)) (hp.symm.trans hyp)))
  have hch : loopQuotientPoint k H (CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k c * h₀) ∈
      closure (P.arcOrbit μ) := by
    rw [P.closure_arcOrbit_eq hG hμ] at hh₀μ ⊢
    obtain ⟨a, ha, hha⟩ := Set.mem_iUnion₂.1 hh₀μ
    exact Set.mem_biUnion ha (P.arc_mul_mem_arcOrbit a c hha)
  have hb := isBounded_of_mem_closure_arcOrbit hG P ρ hbμ hch
  refine ⟨_, hb, ((ρ.schubertVariety_inter_closedPoints hG P
    ⟨_, P.loopPoint μ, ⟨hbμ, 1, by simp⟩, rfl⟩).superset ⟨_, ⟨hb, hch⟩, rfl⟩).1, ?_⟩
  rw [← hx', show x' = prod.lift (x' ≫ prod.fst) (ρ.loopPoint M h₀ ≫ constantGraft D) by
    rw [← hsnd]; exact Limits.prod.hom_ext (prod.lift_fst _ _).symm (prod.lift_snd _ _).symm,
    hval h₀ hh₀, ← hyp.symm.trans hp]
  congr 2
  rw [hc, ← mul_assoc, mul_inv_cancel_left]

include hG hμ hbθ hbμ in
/-- **The rational points of the closed twisted pairs over the Schubert variety of `θ`.** -/
theorem mem_closure_pairPoints_iff (hθ : P.IsDominant θ) {y : LoopGroup k H k}
    (hy : ρ.IsBounded N y)
    (hyθ : ρ.loopClosedPoint (M + N) y ∈ ρ.schubertVariety P (M + N) θ)
    (x : baseOver k k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k)
    (hfst : x ≫ prod.fst = ρ.loopPoint (M + N) y) :
    x.left (IsLocalRing.closedPoint k) ∈ closure (pairPoints ρ P (M + N) (M + N) θ μ) ↔
      ∃ h : LoopGroup k H k, ρ.IsBounded M h ∧
        ρ.loopClosedPoint M h ∈ ρ.schubertVariety P M μ ∧
        x = prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h)) := by
  refine ⟨exists_loop_of_mem_closure_pairPoints hG P ρ hμ hbθ hbμ hy hfst, ?_⟩
  rintro ⟨h, hh, hhμ, rfl⟩
  have hmono : ∀ {l : LoopGroup k H k}, ρ.IsBounded N l → ρ.IsBounded (M + N) l :=
    fun hl => isBounded_mono ρ (Nat.le_add_left N M) hl
  have hcl : ∀ {L : ℕ} {m : X →+ ℤ}, ρ.IsBounded L (P.loopPoint m) → ∀ {g : LoopGroup k H k},
      ρ.IsBounded L g → ρ.loopClosedPoint L g ∈ ρ.schubertVariety P L m →
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure (P.arcOrbit m) := by
    intro L m hm g hg hgm
    obtain ⟨g', ⟨hg', hg'm⟩, he⟩ := (ρ.schubertVariety_inter_closedPoints hG P
      ⟨_, P.loopPoint m, ⟨hm, 1, by simp⟩, rfl⟩).subset
        ⟨hgm, closedPoint_mem_closedPoints (ρ.loopPoint L g)⟩
    exact ((ρ.loopClosedPoint_eq_iff_class hG P hg hg').1 he.symm).symm ▸ hg'm
  obtain ⟨a, ha, hya⟩ := exists_mem_arcOrbit_of_mem_closure hG P hθ
    (hcl (hmono hbθ) (hmono hy) hyθ)
  obtain ⟨b, hb, hhb⟩ := exists_mem_arcOrbit_of_mem_closure hG P hμ (hcl hbμ hh hhμ)
  refine pairPoints_subset_closure hG P ρ hθ hμ hbθ hbμ ha hb ⟨(y, h), ?_, rfl⟩
  exact ⟨hmono hy, isBounded_mono ρ (le_of_eq (Nat.add_comm N M))
    (LanglandsSatake.isBounded_mul ρ hy hh), hya, hhb⟩

end SatakePackage.SatakeTheory

end
