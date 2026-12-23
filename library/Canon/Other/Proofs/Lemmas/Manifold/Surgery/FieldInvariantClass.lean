import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CollarDegree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoresLinkingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantAssembly
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpaceChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RegionPushOff

/-!
# The invariant of fields on a surgery modulo the linking matrix

On a surgery along a framed link the invariants of a field and a chain of the indices of its
zeros, read in space on Seifert chains, are modulo the linking matrix a local invariant of the
field at every thin neighbourhood of the new cores and of the image of the added point. On a
field adapted in the unit tubes it is the class of the invariant read on any Seifert chains.

## Main results

* `Canon.SpatialFramedLink.exists_isLocalFieldInvariant`
-/

noncomputable section

open Set Metric Topology Function Matrix Filter
open scoped Manifold ContDiff

namespace Canon

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A chain of indices only depends on the field next to its zeros. -/
theorem HasFieldIndices.congr {X Y : ∀ x : M, TangentSpace (𝓡 3) x} {d : singularChains M 0}
    (h : HasFieldIndices X d) (h0 : ∀ x, Y x = 0 ↔ X x = 0)
    (hev : ∀ x, X x = 0 → ∀ᶠ y in 𝓝 x, (Y y : (EuclideanSpace ℝ (Fin 3))) = X y) : HasFieldIndices
        Y d := by
  obtain ⟨P, n, hP, hd, hn⟩ := h
  refine ⟨P, n, fun x => (h0 x).trans (hP x), hd, fun p hp f x hf hfx => ?_⟩
  rw [← hn p hp f x hf hfx]
  refine fieldIndex_congr ?_
  have h' : ∀ᶠ z in 𝓝 x, (Y (f z) : (EuclideanSpace ℝ (Fin 3))) = X (f z) :=
    hf.contMDiffAt.continuousAt.eventually (hfx.symm ▸ hev p ((hP p).2 hp))
  filter_upwards [h'] with z hz
  exact congrArg _ hz

theorem AreHomotopicOn.of_continuous {A : Set M} {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) (h0 : ∀ x ∈ A, X x ≠ 0) :
    AreHomotopicOn A X X :=
  ⟨fun _ x => X x, hX.comp (continuous_subtype_val.comp continuous_snd), fun _ x => h0 x x.2,
    fun _ => rfl, fun _ => rfl⟩

namespace FieldDegree

theorem mem_sweepEdge_union {A K B : Set (EuclideanSpace ℝ (Fin 3))}
    {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η ∈ chainsOf (IsSweepEdge A K)) (hB : η ∈ chainsOf (IsSweepEdge B K)) :
    η ∈ chainsOf (IsSweepEdge (A ∪ B) K) :=
  chainsOf_le (fun e he => toChain_mem_chainsOf (show IsSweepEdge (A ∪ B) K e from
    ⟨fun h => h.elim he.1.1 he.2.1, fun h => h.elim he.1.2.1 he.2.2.1, he.1.2.2⟩))
    (mem_chainsOf_and hη hB)

/-- The edges of a chain off a set are swept by chains off finitely many points of the chain. -/
theorem exists_finite_sweepEdge {C K : Set (EuclideanSpace ℝ (Fin 3))}
    {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η ∈ chainsWithin C 1) (hCK : Disjoint C K) :
    ∃ P ⊆ C, P.Finite ∧ ∀ E : Set (EuclideanSpace ℝ (Fin 3)), Disjoint E P → η ∈ chainsOf
        (IsSweepEdge E K) := by
  obtain ⟨T, hT, hTC, hηT⟩ := exists_finite_mem_chainsOf hη
  refine ⟨⋃ e ∈ T, {e (stdSimplex.vertex 0), e (stdSimplex.vertex 1)},
    iUnion₂_subset fun e he => ?_, hT.biUnion fun _ _ => toFinite _, fun E hE => ?_⟩
  · exact insert_subset (hTC e he ⟨_, rfl⟩) (singleton_subset_iff.2 (hTC e he ⟨_, rfl⟩))
  · exact chainsOf_le (fun e he => toChain_mem_chainsOf (show IsSweepEdge E K e from
      ⟨fun h => Set.disjoint_left.1 hE h (mem_biUnion he (mem_insert _ _)),
        fun h => Set.disjoint_left.1 hE h (mem_biUnion he (mem_insert_of_mem _ rfl)),
        fun t => Set.disjoint_left.1 hCK (hTC e he ⟨t, rfl⟩)⟩)) hηT

end FieldDegree

variable {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}

theorem Link.IsSurgeryGluing.adapted_ne_zero {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
        {σ : Fin L.numComponents → ℝ × ℂ → M}
    (g : L.IsSurgeryGluing o τ ψ σ) {X : ∀ x : M, TangentSpace (𝓡 3) x}
    {i : Fin L.numComponents} {p : ℝ × ℂ}
    (h : (X (σ i p) : (EuclideanSpace ℝ (Fin 3))) = -tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ)
        (𝓡 3) (σ i) p (1, 0)) :
    X (σ i p) ≠ 0 := fun h0 => by
  rcases smul_eq_zero.1 (h.symm.trans h0) with e | e
  · exact g.tubes.tubeSign_ne_zero i (neg_eq_zero.1 e)
  · have := (bijective_differential (g.solid_localDiffeomorph i p) (by simp)).1
      (e.trans (map_zero _).symm)
    simp at this

namespace SpatialFramedLink

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
  {σ : Fin F.numComponents → ℝ × ℂ → M} (g : F.toLink.IsSurgeryGluing o τ ψ σ)
  (ε : Fin F.numComponents → ℤ) (r : ℝ) (cb : Fin F.numComponents → singularChains
      (EuclideanSpace ℝ (Fin 3)) 2)

variable (ψ σ) in
/-- The closed new solid tori of radius four and the image of the added point. -/
private def fixedSet : Set M :=
  (⋃ j, σ j '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 4)) ∪ {ψ SphereThree.northPole}

variable (τ σ) in
/-- A representative: the field changed in the tubes to one adapted in the open unit tubes. -/
private structure IsRep (X X' : ∀ x : M, TangentSpace (𝓡 3) x) : Prop where
  continuous' : Continuous fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) M)
  zero_iff : ∀ x, X' x = 0 ↔ X x = 0
  homotopic : AreHomotopicOn {x | X x ≠ 0} X X'
  adapted : ∀ j (p : ℝ × ℂ), ‖p.2‖ < 1 → (X' (σ j p) : (EuclideanSpace ℝ (Fin 3))) =
    -tubeSign (τ j) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ j) p (1, 0)
  eq_off : ∀ x, (∀ j (p : ℝ × ℂ), ‖p.2‖ < 4 → σ j p ≠ x) → X' x = X x

/-- Seifert chains off the zeros of a field and the ends of a chain of indices. -/
private def IsSeifert (X : ∀ x : M, TangentSpace (𝓡 3) x) (η : singularChains M 1)
    (S : Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2) : Prop :=
  ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) = tubeBoundary g.tubes i
      (fun j => ε j * F.linkingMatrix i j) r ∧
    ∃ E ⊆ g.spaceDomain {x | X x ≠ 0}, S i ∈ chainsWithin E 2 ∧
      g.spaceChain 1 η ∈ chainsOf (IsSweepEdge E (Link.thinCollar τ 1))

/-- The class of the invariants of a representative on Seifert chains. -/
private def value (X' : ∀ x : M, TangentSpace (𝓡 3) x) (η : singularChains M 1)
    (S : Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2) :
        ((Fin F.numComponents → ℤ) ⧸ Submodule.toAddSubgroup (LinearMap.range (Matrix.mulVecLin (SpatialFramedLink.linkingMatrix F)))) :=
  QuotientAddGroup.mk fun i =>
    fieldInvariant (pullVector (ψ ∘ toSphereThree) X') (S i) (cb i) (g.spaceChain 1 η)

open scoped Classical in
/-- The invariant modulo the linking matrix. -/
private def classInvariant (X : ∀ x : M, TangentSpace (𝓡 3) x) (η : singularChains M 1) :
    ((Fin F.numComponents → ℤ) ⧸ Submodule.toAddSubgroup (LinearMap.range (Matrix.mulVecLin (SpatialFramedLink.linkingMatrix F)))) :=
  if h : ∃ p : (∀ x : M, TangentSpace (𝓡 3) x) × (Fin F.numComponents → singularChains
      (EuclideanSpace ℝ (Fin 3)) 2),
      IsRep τ σ X p.1 ∧ IsSeifert g ε r X η p.2
    then value g cb h.choose.1 η h.choose.2 else 0

variable {ε r cb}

include g in
private theorem mem_fixedSet {j : Fin F.numComponents} {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 4) :
    σ j p ∈ fixedSet ψ σ :=
  Or.inl (g.solid_mem_iUnion j p hp)

include g in
private theorem compl_fixedSet_subset : (fixedSet ψ σ)ᶜ ⊆ range g.spatial := fun x hx => by
  rw [g.range_spatial]
  refine ⟨fun h => hx ?_, fun h => hx (Or.inr h)⟩
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
  exact mem_fixedSet g (by simp)

include g in
private theorem disjoint_compl_fixedSet {R : ℝ} (hR : R ≤ 4) :
    Disjoint (g.spaceDomain (fixedSet ψ σ)ᶜ) (Link.thinCollar τ R) :=
  g.disjoint_spaceDomain_thinCollar fun _ _ hp h => h (mem_fixedSet g (hp.le.trans hR))

include g in
private theorem exists_isRep [T2Space M] {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (h0 : ∀ x ∈ fixedSet ψ σ, X x ≠ 0) : ∃ X', IsRep τ σ X X' := by
  obtain ⟨Y, hY, h1, h2, h3, h4⟩ := g.exists_section_adapted hX one_pos
    fun i p hp => h0 _ (mem_fixedSet g (by linarith))
  exact ⟨Y, hY, h1, h2, fun j p hp => h3 j p hp.le,
    fun x hx => h4 x fun j p hp => hx j p (by linarith)⟩

include g in
/-- The indices of a representative read in space. -/
private theorem exists_indices {X X' : ∀ x : M, TangentSpace (𝓡 3) x} {η : singularChains M 1}
    (h : IsAdmissibleField (fixedSet ψ σ) HasFieldIndices X η) (hr' : IsRep τ σ X X') :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 3)), ↑P ⊆ g.spaceDomain (fixedSet ψ σ)ᶜ ∧
      g.spaceDomain {x | X x ≠ 0} ⊆ F.toLink.complement \ ↑P ∧
      IsSingularField F.toLink.complement (pullVector (ψ ∘ toSphereThree) X') P ∧
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (g.spaceChain 1 η) =
        ∑ p ∈ P, fieldIndex (pullVector (ψ ∘ toSphereThree) X') p • pointChain p := by
  obtain ⟨-, h0, hη, hind⟩ := h
  have hz : ∀ x, X x = 0 → x ∈ (fixedSet ψ σ)ᶜ := fun x hx hF => h0 x hF hx
  have := g.t2Space
  have hev : ∀ x, X x = 0 → ∀ᶠ y in 𝓝 x, (X' y : (EuclideanSpace ℝ (Fin 3))) = X y := fun x hx =>
    eventually_of_mem
      ((((g.isCompact_iUnion_solid 4).union isCompact_singleton).isClosed.isOpen_compl).mem_nhds
        (hz x hx))
      fun y hy => hr'.eq_off y fun j p hp e => hy (e ▸ mem_fixedSet g hp.le)
  obtain ⟨P, hP, hsing, hsum⟩ := g.exists_spaceChain_indices hr'.continuous'
    (fun x hx => compl_fixedSet_subset g (hz x ((hr'.zero_iff x).1 hx)))
    (hind.congr hr'.zero_iff hev)
  refine ⟨P, fun x hx => ⟨((hP x).1 hx).1, hz _ ((hr'.zero_iff _).1 ((hP x).1 hx).2)⟩,
    fun x hx => ⟨hx.1, fun hxP => hx.2 ((hr'.zero_iff _).1 ((hP x).1 hxP).2)⟩, hsing, ?_⟩
  rw [g.singularBoundary_spaceChain (chainsWithin_mono (compl_fixedSet_subset g) hη), hsum]

section

variable (hr : 0 < r) (hr4 : r < 1 / 4)
include hr hr4

private theorem tubeBoundary_mem (i : Fin F.numComponents) :
    tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r ∈
      chainsWithin (Link.thinCollar τ 1) 1 :=
  g.tubes.tubeBoundary_mem_thinCollar i _ hr (by linarith)

variable (hS : ∀ i, ∃ S ∈ chainsWithin F.toLink.complement 2, singularBoundary
    (EuclideanSpace ℝ (Fin 3)) 1 S =
  tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r)

include hS in
/-- Seifert chains avoid finitely many given points off the collars. -/
private theorem exists_seifert_off {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : P.Finite)
    (hPc : Disjoint P (Link.thinCollar τ 1)) (i : Fin F.numComponents) :
    ∃ S ∈ chainsWithin (F.toLink.complement \ P) 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S
        =
      tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r := by
  obtain ⟨S, hS', hb⟩ := hS i
  exact exists_boundary_eq_off_finite F.toLink.isCompact_image.isClosed.isOpen_compl hP
    (by rw [finrank_euclideanSpace_fin]; omega)
    (chainsWithin_mono (B := F.toLink.complement \ P) (fun x hx =>
      ⟨g.tubes.thinCollar_subset_complement hx, fun h => Set.disjoint_left.1 hPc h hx⟩)
      (tubeBoundary_mem g hr hr4 i)) hS' hb

include hS in
/-- Seifert chains off the zeros and finitely many further points. -/
private theorem exists_isSeifert {X X' : ∀ x : M, TangentSpace (𝓡 3) x} {η : singularChains M 1}
    (h : IsAdmissibleField (fixedSet ψ σ) HasFieldIndices X η) (hr' : IsRep τ σ X X')
        {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Q.Finite) (hQc : Disjoint Q (Link.thinCollar τ 1)) :
    ∃ S, IsSeifert g ε r X η S ∧ ∀ i, S i ∈ chainsWithin (F.toLink.complement \ Q) 2 := by
  obtain ⟨P, hP, hdom, hsing, -⟩ := exists_indices g h hr'
  obtain ⟨Pe, hPe, hPef, hsweep⟩ := exists_finite_sweepEdge (g.spaceChain_mem h.2.2.1)
    (disjoint_compl_fixedSet g (R := 1) (by norm_num))
  have hd := disjoint_compl_fixedSet g (R := 1) (by norm_num)
  choose S hS' hSb using exists_seifert_off g hr hr4 hS
    (P := (↑P : Set (EuclideanSpace ℝ (Fin 3))) ∪ Pe ∪ Q) ((P.finite_toSet.union hPef).union hQ)
    (((hd.mono_left hP).union_left (hd.mono_left hPe)).union_left hQc)
  refine ⟨S, fun i => ⟨hSb i, _, fun x hx => ⟨hx.1, fun h0 => ?_⟩, hS' i,
    hsweep _ (Set.disjoint_left.2 fun x hx h => hx.2 (Or.inl (Or.inr h)))⟩,
    fun i => chainsWithin_mono (sdiff_subset_sdiff_right subset_union_right) (hS' i)⟩
  have hzero := (g.pullVector_eq_zero_iff X' hx.1).2 ((hr'.zero_iff _).2 h0)
  exact hsing.ne_zero x hx.1 (fun hxP => hx.2 (Or.inl (Or.inl hxP))) hzero

variable (hcb : ∀ i, cb i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
  (hb : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) = fieldPush (Link.collarField τ) 1
    (tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r))
include hb

omit hr4 in
private theorem boundary_eq_fieldPush (hr4 : r < 1 / 4) {X' : ∀ x : M, TangentSpace (𝓡 3) x}
    (h : ∀ j (p : ℝ × ℂ), ‖p.2‖ < 1 → (X' (σ j p) : (EuclideanSpace ℝ (Fin 3))) =
      -tubeSign (τ j) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ j) p (1, 0))
    (i : Fin F.numComponents) {S : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S =
      tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) =
      fieldPush (pullVector (ψ ∘ toSphereThree) X') 1
          (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) := by
  rw [hb, hS, fieldPush_congr (g.eqOn_pullVector_collarField h) (tubeBoundary_mem g hr hr4 i)]

include hcb in
/-- Representatives that are homotopic on a set holding the unit tubes have the same class on
chains there. -/
private theorem value_eq_of_homotopic {W : Set M} {X' Y' : ∀ x : M, TangentSpace (𝓡 3) x}
    (h : AreHomotopicOn W X' Y') (hW : ∀ j p, ‖p.2‖ < 1 → σ j p ∈ W)
    (hX : ∀ j (p : ℝ × ℂ), ‖p.2‖ < 1 → (X' (σ j p) : (EuclideanSpace ℝ (Fin 3))) =
      -tubeSign (τ j) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ j) p (1, 0))
    (hY : ∀ j (p : ℝ × ℂ), ‖p.2‖ < 1 → (Y' (σ j p) : (EuclideanSpace ℝ (Fin 3))) =
      -tubeSign (τ j) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ j) p (1, 0))
    {S : Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hSW : ∀ i, S i ∈ chainsWithin (g.spaceDomain W) 2)
    (hSb : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) =
      tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r)
    (η : singularChains M 1) : value g cb X' η S = value g cb Y' η S := by
  obtain ⟨d, hd⟩ := exists_mulVec_eq_fieldInvariant_sub g h hW
    (fun j p hp => (hX j p hp).trans (hY j p hp).symm) ε hr (show r < 1 by linarith)
  refine QuotientAddGroup.eq.2 (LinearMap.mem_range.2 ⟨d, funext fun i => ?_⟩)
  have := hd i (S i) (cb i) (g.spaceChain 1 η) (hSW i) ⟨0, zero_mem _, by rw [hSb]; simp⟩ (hcb i)
    (boundary_eq_fieldPush g hr hb hr4 hX i (hSb i))
  simp only [mulVecLin_apply, Pi.add_apply, Pi.neg_apply, ← this]
  ring

include hcb in
/-- The invariant is the class on any Seifert chains of any representative. -/
private theorem classInvariant_eq {X X' : ∀ x : M, TangentSpace (𝓡 3) x}
    {η : singularChains M 1} (h : IsAdmissibleField (fixedSet ψ σ) HasFieldIndices X η)
    (hr' : IsRep τ σ X X') {S : Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hSX : IsSeifert g ε r X η S) :
    classInvariant g ε r cb X η = value g cb X' η S := by
  have hex : ∃ p : (∀ x : M, TangentSpace (𝓡 3) x) ×
      (Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2),
      IsRep τ σ X p.1 ∧ IsSeifert g ε r X η p.2 := ⟨(X', S), hr', hSX⟩
  rw [classInvariant, dif_pos hex]
  obtain ⟨hR, hS₀⟩ := hex.choose_spec
  set X₀ := hex.choose.1
  set S₀ := hex.choose.2
  have hsame : value g cb X₀ η S₀ = value g cb X₀ η S := by
    obtain ⟨P, hP, hdom, hsing, hsum⟩ := exists_indices g h hR
    refine congrArg QuotientAddGroup.mk (funext fun i => ?_)
    obtain ⟨hb₀, E₀, hE₀, hS₀E, hη₀⟩ := hS₀ i
    obtain ⟨hb₁, E₁, hE₁, hS₁E, hη₁⟩ := hSX i
    refine fieldInvariant_eq_of_collar g.tubes g.tubes.tubeSign_ne_zero hsing
      (g.eqOn_pullVector_collarField hR.adapted)
      ((disjoint_compl_fixedSet g (by norm_num)).mono_left hP) (A := E₀ ∪ E₁)
      (chainsWithin_mono subset_union_left hS₀E) (chainsWithin_mono subset_union_right hS₁E)
      ((union_subset hE₀ hE₁).trans hdom) (hcb i)
      (boundary_eq_fieldPush g hr hb hr4 hR.adapted i hb₀)
      (hb₀.symm ▸ tubeBoundary_mem g hr hr4 i) (hb₁.trans hb₀.symm)
      (mem_sweepEdge_union hη₀ hη₁) hsum
  rw [hsame]
  refine value_eq_of_homotopic g hr hr4 hcb hb (hR.homotopic.symm.trans hr'.homotopic)
    (fun j p hp => h.2.1 _ (mem_fixedSet g (by linarith))) hR.adapted hr'.adapted
    (fun i => ?_) (fun i => (hSX i).1) η
  obtain ⟨-, E, hE, hSE, -⟩ := hSX i
  exact chainsWithin_mono hE hSE

include hS hcb in
/-- A cycle adds its linking numbers. -/
private theorem classInvariant_add_cycle
    {f : singularHomology 1 M →+ ((Fin F.numComponents → ℤ) ⧸ Submodule.toAddSubgroup
        (LinearMap.range (Matrix.mulVecLin (SpatialFramedLink.linkingMatrix F))))}
    (hf : ∀ z : singularCycles ↥F.toLink.complement 0,
      f (singularHomologyMap 1 g.spatial (cycleClass _ 0 z)) = QuotientAddGroup.mk fun i =>
        evalChain (F.toLink.linkingCocycle i) (pushChain F.toLink.complementMap 1 z.1))
    {X : ∀ x : M, TangentSpace (𝓡 3) x} {η : singularChains M 1}
    (h : IsAdmissibleField (fixedSet ψ σ) HasFieldIndices X η) (z : singularCycles M 0)
    (hz : z.1 ∈ chainsWithin (fixedSet ψ σ)ᶜ 1) :
    classInvariant g ε r cb X (η + z.1) = classInvariant g ε r cb X η + f (cycleClass M 0 z) := by
  have := g.t2Space
  obtain ⟨X', hX'⟩ := exists_isRep g h.1 h.2.1
  have hz0 : singularBoundary M 0 z.1 = 0 := z.2
  have h' : IsAdmissibleField (fixedSet ψ σ) HasFieldIndices X (η + z.1) :=
    ⟨h.1, h.2.1, add_mem h.2.2.1 hz, by rw [map_add, hz0, add_zero]; exact h.2.2.2⟩
  have hC := disjoint_compl_fixedSet g (R := 1) (by norm_num)
  obtain ⟨Pz, hPz, hPzf, hzsweep⟩ := exists_finite_sweepEdge (g.spaceChain_mem hz) hC
  obtain ⟨S, hSX, hSQ⟩ := exists_isSeifert g hr hr4 hS h hX' hPzf (hC.mono_left hPz)
  have hSX' : IsSeifert g ε r X (η + z.1) S := fun i => by
    obtain ⟨hb', E, hE, hSE, hηE⟩ := hSX i
    refine ⟨hb', E ∩ (F.toLink.complement \ Pz), inter_subset_left.trans hE,
      mem_chainsWithin_inter hSE (hSQ i), ?_⟩
    rw [map_add]
    refine add_mem (chainsOf_le (fun e he => toChain_mem_chainsOf (show IsSweepEdge _ _ e from
      ⟨fun x => he.1 x.1, fun x => he.2.1 x.1, he.2.2⟩)) hηE) (hzsweep _ ?_)
    exact Set.disjoint_left.2 fun x hx hxz => hx.2.2 hxz
  rw [classInvariant_eq g hr hr4 hcb hb h' hX' hSX', classInvariant_eq g hr hr4 hcb hb h hX' hSX]
  -- the cycle read in space
  obtain ⟨c, hc⟩ := g.exists_pushChain_spatial_eq (chainsWithin_mono (compl_fixedSet_subset g) hz)
  have hcz : g.spaceChain 1 z.1 = pushChain (subtypeInclusion F.toLink.complement) 1 c := by
    rw [← hc, g.spaceChain_pushChain]
  have hc0 : singularBoundary _ 0 c = 0 := pushChain_subtypeInclusion_injective _ (by
    rw [pushChain_singularBoundary, ← hcz,
      g.singularBoundary_spaceChain (chainsWithin_mono (compl_fixedSet_subset g) hz), hz0, map_zero,
      map_zero])
  have hclass : f (cycleClass M 0 z) = QuotientAddGroup.mk fun i =>
      evalChain (F.toLink.linkingCocycle i) (pushChain F.toLink.complementMap 1 c) := by
    rw [← hf ⟨c, hc0⟩, singularHomologyMap_cycleClass g.spatial ⟨c, hc0⟩
      (show pushChain g.spatial 1 c ∈ singularCycles M 0 by rw [hc]; exact z.2)]
    exact congrArg f (congrArg (cycleClass M 0) (Subtype.ext hc.symm))
  rw [hclass, value, value, ← QuotientAddGroup.mk_add]
  refine congrArg QuotientAddGroup.mk (funext fun i => ?_)
  -- the sweep
  have key : sweepDegree (S i) (g.spaceChain 1 z.1) =
      -evalChain (F.toLink.linkingCocycle i) (pushChain F.toLink.complementMap 1 c) := by
    obtain ⟨hSb, E, hE, hSE, -⟩ := hSX i
    set A := (F.toLink.complement \ Pz) ∪ openTubes τ
    obtain ⟨Pl, hPl₀, hPlb⟩ := exists_boundary_eq_tubeLongitudeChain_sub g.tubes i hr
    choose Qm hQm₀ hQmb using fun j => exists_boundary_eq_tubeMeridianChain g.tubes j hr
    have hsub := closedTubes_subset_openTubes (τ := τ) (show r < 1 by linarith)
    have hPl := chainsWithin_mono hsub hPl₀
    have hQm := fun j => chainsWithin_mono hsub (hQm₀ j)
    set a := fun j => ε j * F.linkingMatrix i j
    set D := -Pl - ∑ j, a j • Qm j
    have hD : D ∈ chainsWithin (openTubes τ) 2 :=
      sub_mem (neg_mem hPl) (sum_mem fun j _ => zsmul_mem (hQm j) _)
    have hSD : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i + D) =
        (curveEdge (F.toLink.curve i) (F.toLink.smooth i).continuous).toChain := by
      simp only [D, map_add, map_sub, map_neg, map_sum, map_zsmul, hSb, hPlb, hQmb, tubeBoundary, a]
      abel
    have hSA : S i ∈ chainsWithin A 2 := chainsWithin_mono subset_union_left (hSQ i)
    have hDA : D ∈ chainsWithin A 2 := chainsWithin_mono subset_union_right hD
    have hedge : g.spaceChain 1 z.1 ∈ chainsOf (IsSweepEdge A (openTubes τ)) := by
      refine chainsOf_le (fun e he => toChain_mem_chainsOf ?_)
        (mem_chainsOf_and (hzsweep (F.toLink.complement \ Pz)
          (Set.disjoint_left.2 fun x hx h => hx.2 h))
          (g.spaceChain_mem hz))
      have hoff : ∀ t, e t ∉ openTubes τ := fun t ht => by
        have hm := he.2 ⟨t, rfl⟩
        exact Set.disjoint_left.1 hC hm (by
          rw [show Link.thinCollar τ 1 = openTubes τ ∩ F.toLink.complement from
            (openTubes_inter_complement g.tubes).symm]
          exact ⟨ht, hm.1⟩)
      exact ⟨fun x => x.elim he.1.1 (hoff _), fun x => x.elim he.1.2.1 (hoff _), hoff⟩
    have hzc : c ∈ chainsOf fun e : SingularSimplex ↥F.toLink.complement 1 =>
        (e (stdSimplex.vertex 0) : (EuclideanSpace ℝ (Fin 3))) ∉ A ∧
            (e (stdSimplex.vertex 1) : (EuclideanSpace ℝ (Fin 3))) ∉ A := by
      rw [← chainRestriction_pushChain (A := F.toLink.complement) c, ← hcz]
      refine map_mem_of_mem_chainsOf _ (fun e he => ?_) hedge
      rw [chainRestriction, evalChain_toChain]
      split_ifs
      · exact toChain_mem_chainsOf ⟨he.1, he.2.1⟩
      · exact zero_mem _
    have h1 := sweepDegree_eq_neg_linkingCocycle F.toLink i (add_mem hSA hDA) hSD hc0 hzc
    rw [← hcz, sweepDegree_add_left hSA (chainsWithin_mono (B := openTubes τ)
      thinCollar_subset_openTubes (hSb ▸ tubeBoundary_mem g hr hr4 i)) hDA
      (singularBoundary_mem_chainsWithin hD) hedge,
      sweepDegree_eq_zero_of_avoid hD hedge, add_zero] at h1
    exact h1
  simp only [Pi.add_apply, fieldInvariant, map_add, key]
  ring

include hS hcb in
/-- Homotopies off regions that miss the fixed set keep the invariant. -/
private theorem classInvariant_eq_of_regions {ι : Type} [Finite ι] {R K : ι → Set M}
    (hRK : ∀ s, IsPuncturedRegion (R s) (K s) ∧ Disjoint (R s) (fixedSet ψ σ))
    (hdis : Pairwise fun s t => Disjoint (R s) (R t)) {X Y : ∀ x : M, TangentSpace (𝓡 3) x}
    {η η' : singularChains M 1} (hX : IsAdmissibleField (fixedSet ψ σ) HasFieldIndices X η)
    (hY : IsAdmissibleField (fixedSet ψ σ) HasFieldIndices Y η')
    (h : AreHomotopicOn (⋃ s, K s)ᶜ X Y) (hη : η' - η ∈ chainsWithin (⋃ s, K s) 1) :
    classInvariant g ε r cb X η = classInvariant g ε r cb Y η' := by
  classical
  have := g.t2Space
  have := Fintype.ofFinite ι
  obtain ⟨X', hX'⟩ := exists_isRep g hX.1 hX.2.1
  obtain ⟨Y', hY'⟩ := exists_isRep g hY.1 hY.2.1
  set W := (⋃ s, K s)ᶜ
  have hWX : ∀ x ∈ W, X x ≠ 0 ∧ Y x ≠ 0 := fun x hx => by
    obtain ⟨H, -, hne, h0, h1⟩ := h
    exact ⟨fun e => hne 0 ⟨x, hx⟩ ((h0 ⟨x, hx⟩).trans e),
      fun e => hne 1 ⟨x, hx⟩ ((h1 ⟨x, hx⟩).trans e)⟩
  have hh : AreHomotopicOn W X' Y' :=
    ((hX'.homotopic.mono fun x hx => (hWX x hx).1).symm.trans h).trans
      (hY'.homotopic.mono fun x hx => (hWX x hx).2)
  have hKfix : ∀ {x}, x ∈ fixedSet ψ σ → x ∈ W := fun {x} hx hm => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hm
    exact Set.disjoint_left.1 (hRK s).2 ((hRK s).1.2.2.2.1 hs) hx
  have hC := disjoint_compl_fixedSet g (R := 1) (by norm_num)
  obtain ⟨Pe, hPe, hPef, hsweep⟩ := exists_finite_sweepEdge (g.spaceChain_mem hX.2.2.1) hC
  obtain ⟨Pe', hPe', hPef', hsweep'⟩ := exists_finite_sweepEdge (g.spaceChain_mem hY.2.2.1) hC
  have hRr : ∀ s, R s ⊆ range g.spatial := fun s =>
    (subset_compl_iff_disjoint_right.2 (hRK s).2).trans (compl_fixedSet_subset g)
  have hS' : ∀ i, ∃ S ∈ chainsWithin (F.toLink.complement \
      ((⋃ s ∈ Finset.univ, g.spaceDomain (K s)) ∪ (Pe ∪ Pe'))) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = tubeBoundary g.tubes i
          (fun j => ε j * F.linkingMatrix i j) r := by
    intro i
    obtain ⟨S, hS', hb'⟩ := hS i
    obtain ⟨S', hS'', hb'', -⟩ := exists_pushOff_regions_points Finset.univ
      (F.toLink.isCompact_image.isClosed.isOpen_compl : IsOpen F.toLink.complement)
      (R := fun s => g.spaceDomain (R s)) (K := fun s => g.spaceDomain (K s))
      (fun s _ => ⟨g.isPuncturedRegion_spaceDomain (hRK s).1 (hRr s), fun x hx => hx.1⟩)
      (fun s _ t _ hst => Set.disjoint_left.2 fun x hx hx' =>
        Set.disjoint_left.1 (hdis hst) hx.2 hx'.2)
      (by rw [finrank_euclideanSpace_fin]; omega) (hPef.union hPef') hS' (by
        rw [hb']
        refine chainsWithin_mono (fun x hx => ?_) (tubeBoundary_mem g hr hr4 i)
        refine ⟨g.tubes.thinCollar_subset_complement hx, fun hm => ?_⟩
        obtain ⟨j, p, hp, e⟩ := g.exists_solid_eq_of_mem_thinCollar hx
        rcases hm with hm | hm | hm
        · obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 hm
          exact hKfix (mem_fixedSet g (show ‖p.2‖ ≤ 4 by linarith))
            (mem_iUnion.2 ⟨s, e.symm ▸ hs.2⟩)
        · exact Set.disjoint_left.1 hC (hPe hm) hx
        · exact Set.disjoint_left.1 hC (hPe' hm) hx)
    exact ⟨S', hS'', hb''.trans hb'⟩
  choose S hSm hSb using hS'
  set E := F.toLink.complement \ ((⋃ s ∈ Finset.univ, g.spaceDomain (K s)) ∪ (Pe ∪ Pe'))
  have hEW : E ⊆ g.spaceDomain W := fun x hx => ⟨hx.1, fun hm => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hm
    exact hx.2 (Or.inl (mem_iUnion₂.2 ⟨s, Finset.mem_univ _, hx.1, hs⟩))⟩
  have hSX : IsSeifert g ε r X η S := fun i => ⟨hSb i, E,
    hEW.trans fun x hx => ⟨hx.1, (hWX _ hx.2).1⟩, hSm i,
    hsweep _ (Set.disjoint_left.2 fun x hx h => hx.2 (Or.inr (Or.inl h)))⟩
  have hSY : IsSeifert g ε r Y η' S := fun i => ⟨hSb i, E,
    hEW.trans fun x hx => ⟨hx.1, (hWX _ hx.2).2⟩, hSm i,
    hsweep' _ (Set.disjoint_left.2 fun x hx h => hx.2 (Or.inr (Or.inr h)))⟩
  rw [classInvariant_eq g hr hr4 hcb hb hX hX' hSX, classInvariant_eq g hr hr4 hcb hb hY hY' hSY,
    value_eq_of_homotopic g hr hr4 hcb hb hh (fun j p hp => hKfix (mem_fixedSet g
      (by linarith))) hX'.adapted hY'.adapted (fun i => chainsWithin_mono hEW (hSm i)) hSb η]
  refine congrArg QuotientAddGroup.mk (funext fun i => ?_)
  have hd : sweepDegree (S i) (g.spaceChain 1 (η' - η)) = 0 := by
    refine sweepDegree_eq_zero_of_avoid (A := ∅) (hSm i)
      (chainsOf_le (fun e he => toChain_mem_chainsOf ?_) (g.spaceChain_mem hη))
    exact ⟨notMem_empty _, notMem_empty _, fun t ht => (hEW ht).2 (he ⟨t, rfl⟩).2⟩
  simp only [fieldInvariant]
  rw [map_sub, map_sub, sub_eq_zero] at hd
  rw [hd]

include hS hcb in
private theorem isLocalFieldInvariant_classInvariant
    {f : singularHomology 1 M →+ ((Fin F.numComponents → ℤ) ⧸ Submodule.toAddSubgroup
        (LinearMap.range (Matrix.mulVecLin (SpatialFramedLink.linkingMatrix F))))}
    (hf : ∀ z : singularCycles ↥F.toLink.complement 0,
      f (singularHomologyMap 1 g.spatial (cycleClass _ 0 z)) = QuotientAddGroup.mk fun i =>
        evalChain (F.toLink.linkingCocycle i) (pushChain F.toLink.complementMap 1 z.1)) :
    IsLocalFieldInvariant (fixedSet ψ σ) HasFieldIndices f (classInvariant g ε r cb) where
  indices_map φ _ _ _ _ hd := hd.map φ
  add_cycle _ _ h z hz := classInvariant_add_cycle g hr hr4 hS hcb hb hf h z hz
  eq_of_areHomotopicOn _ _ _ _ hRK hdis _ _ _ _ hX hY h hη :=
    classInvariant_eq_of_regions g hr hr4 hS hcb hb hRK hdis hX hY h hη

end

/-- At arbitrarily thin compact neighbourhoods of the new cores and the image of the added point
the invariants modulo the linking matrix form a local invariant, with the linking numbers as the
homomorphism of cycles. On a field adapted in the open unit tubes and a chain of its indices off
these and the point it is the class of the invariants on any Seifert chains of radius `r` off the
zeros and the ends of the chain, closed by the fixed fillings. -/
theorem exists_isLocalFieldInvariant [T2Space M] (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {f : singularHomology 1 M →+ ((Fin F.numComponents → ℤ) ⧸ Submodule.toAddSubgroup
        (LinearMap.range (Matrix.mulVecLin (SpatialFramedLink.linkingMatrix F))))}
    (hf : ∀ z : singularCycles ↥(tubeCores σ)ᶜ 0,
      f (singularHomologyMap 1 (coresInclusion σ) (cycleClass _ 0 z)) =
        QuotientAddGroup.mk fun i => evalChain (g.coresLinkingCocycle i) z.1)
    {ε : Fin F.numComponents → ℤ} {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4)
    (hS : ∀ i, ∃ S ∈ chainsWithin F.toLink.complement 2, singularBoundary
        (EuclideanSpace ℝ (Fin 3)) 1 S =
      tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r)
    {cb : Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hcb : ∀ i, cb i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) = fieldPush
        (Link.collarField τ) 1
      (tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r))
    {O : Set M} (hO : IsOpen O) (hσO : tubeCores σ ⊆ O) (hNO : ψ SphereThree.northPole ∈ O) :
    ∃ (A : Set M) (J : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 1 →
        ((Fin F.numComponents → ℤ) ⧸ Submodule.toAddSubgroup (LinearMap.range (Matrix.mulVecLin (SpatialFramedLink.linkingMatrix F))))),
      IsCompact A ∧ A ⊆ O ∧ IsLocalFieldInvariant A HasFieldIndices f J ∧
      ∀ (X : ∀ x : M, TangentSpace (𝓡 3) x) (η : singularChains M 1),
        (Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) →
        (∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → (X (σ i p) : (EuclideanSpace ℝ (Fin 3))) =
          -tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)) →
        X (ψ SphereThree.northPole) ≠ 0 → HasFieldIndices X (singularBoundary M 0 η) →
        η ∈ chainsWithin
          {x | x ≠ ψ SphereThree.northPole ∧ ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → σ i p ≠ x} 1 →
        ∀ S : Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2,
          (∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) =
            tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r) →
          (∀ i, ∃ E ⊆ g.spaceDomain {x | X x ≠ 0}, S i ∈ chainsWithin E 2 ∧
            g.spaceChain 1 η ∈ chainsOf (IsSweepEdge E (Link.thinCollar τ 1))) →
          J X η = QuotientAddGroup.mk fun i =>
            fieldInvariant (pullVector (ψ ∘ toSphereThree) X) (S i) (cb i) (g.spaceChain 1 η) := by
  -- the radius
  obtain ⟨R, hR, hRO⟩ := g.exists_solid_subset hO hσO
  set c := min (R / 4) (1 / 8) with hc_def
  have hc : 0 < c := lt_min (by linarith) (by norm_num)
  have hc8 : c ≤ 1 / 8 := min_le_right _ _
  have hcR : 4 * c ≤ R := by linarith [min_le_left (R / 4) (1 / 8 : ℝ)]
  let g' := g.scale hc
  set τ' := fun i => τ i ∘ tubeScale c
  set σ' := fun i => σ i ∘ tubeScale c
  -- chains between the radii
  choose w hw hwb using fun i => exists_boundary_eq_tubeBoundary_sub g.tubes i
    (fun j => ε j * F.linkingMatrix i j) hr (mul_pos hc hr) hr4
    (show c * r < 1 / 4 by nlinarith)
  have hwone : ∀ i, w i ∈ chainsWithin (Link.thinCollar τ 1) 2 := fun i =>
    chainsWithin_mono (Link.thinCollar_mono (by norm_num)) (hw i)
  have hl : ∀ i, tubeBoundary g'.tubes i (fun j => ε j * F.linkingMatrix i j) r =
      tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r +
        singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (w i) := fun i => by
    rw [hwb, add_sub_cancel, g.tubes.tubeBoundary_scale hc.ne']
  have hcol := continuousOn_collarField g.tubes
  have hcol0 : MapsTo (Link.collarField τ) (Link.thinCollar τ (1 / 4))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun x hx => (g.tubes.linearIndependent_collar g.tubes.tubeSign_ne_zero
      (Link.thinCollar_mono (by norm_num) hx)).ne_zero 0
  set cb' := fun i => cb i + fieldPush (Link.collarField τ) 2 (w i)
  have hS' : ∀ i, ∃ S ∈ chainsWithin F.toLink.complement 2, singularBoundary
      (EuclideanSpace ℝ (Fin 3)) 1 S =
      tubeBoundary g'.tubes i (fun j => ε j * F.linkingMatrix i j) r := fun i => by
    obtain ⟨S, hS₁, hS₂⟩ := hS i
    exact ⟨S + w i, add_mem hS₁ (chainsWithin_mono g.tubes.thinCollar_subset_complement (hwone i)),
      by rw [map_add, hS₂, hl]⟩
  have hcb' : ∀ i, cb' i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 := fun i =>
      add_mem (hcb i)
    (fieldPush_mem (hcol.mono (Link.thinCollar_mono (by norm_num))) hcol0 (hw i))
  have hb' : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb' i) = fieldPush
      (Link.collarField τ') 1
      (tubeBoundary g'.tubes i (fun j => ε j * F.linkingMatrix i j) r) := fun i => by
    rw [map_add, hb, singularBoundary_fieldPush hcol (hwone i), ← map_add, hl,
      g.tubes.collarField_scale hc]
  -- linking numbers of cycles from space
  have hf' : ∀ z : singularCycles ↥F.toLink.complement 0,
      f (singularHomologyMap 1 g'.spatial (cycleClass _ 0 z)) = QuotientAddGroup.mk fun i =>
        evalChain (F.toLink.linkingCocycle i) (pushChain F.toLink.complementMap 1 z.1) := fun z =>
            by
    let h : C(↥F.toLink.complement, ↥(tubeCores σ)ᶜ) :=
      (g.exteriorHomeomorph : C(↥(F.toLink.sphereImage)ᶜ, ↥(tubeCores σ)ᶜ)).comp
        F.toLink.complementMap
    have hhz : pushChain h 1 z.1 ∈ singularCycles ↥(tubeCores σ)ᶜ 0 := by
      show singularBoundary _ 0 _ = 0
      rw [← pushChain_singularBoundary, show singularBoundary _ 0 z.1 = 0 from z.2, map_zero]
    have e : g'.spatial = (coresInclusion σ).comp h :=
      ContinuousMap.ext fun x => (g.coe_exteriorHomeomorph (F.toLink.complementMap x)).symm
    rw [e, singularHomologyMap_comp, singularHomologyMap_cycleClass h z hhz, hf]
    refine congrArg QuotientAddGroup.mk (funext fun i => ?_)
    rw [g.evalChain_coresLinkingCocycle, ← pushChain_comp]
    exact congrArg (fun k => evalChain (F.toLink.linkingCocycle i) (pushChain k 1 z.1))
      (ContinuousMap.ext fun x => g.exteriorHomeomorph.symm_apply_apply _)
  refine ⟨fixedSet ψ σ', classInvariant g' ε r cb',
    (g'.isCompact_iUnion_solid 4).union isCompact_singleton, ?_,
    isLocalFieldInvariant_classInvariant g' hr hr4 hS' hcb' hb' hf', ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      refine hRO j ⟨tubeScale c p, ⟨hp.1, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
      rw [norm_tubeScale_snd hc.le]
      nlinarith [mem_closedBall_zero_iff.1 hp.2]
    · rw [mem_singleton_iff] at hx
      exact hx ▸ hNO
  intro X η hXc hXa hXN hind hη S hSb hSE
  -- the field is its own representative
  have hlt : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 4 → ‖(tubeScale c p).2‖ < 1 := fun p hp => by
    rw [norm_tubeScale_snd hc.le]; nlinarith
  have hfix : ∀ x ∈ fixedSet ψ σ', X x ≠ 0 := by
    rintro x (hx | hx)
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact g.adapted_ne_zero (hXa j _ (hlt p (mem_closedBall_zero_iff.1 hp.2)))
    · rwa [mem_singleton_iff.1 hx]
  have hadm : IsAdmissibleField (fixedSet ψ σ') HasFieldIndices X η := by
    refine ⟨hXc, hfix, chainsWithin_mono (B := (fixedSet ψ σ')ᶜ) (fun x hx hm => ?_) hη, hind⟩
    rcases hm with hm | hm
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hm
      exact hx.2 j _ (hlt p (mem_closedBall_zero_iff.1 hp.2)) rfl
    · exact hx.1 hm
  have hrep : IsRep τ' σ' X X :=
    ⟨hXc, fun _ => Iff.rfl, AreHomotopicOn.of_continuous hXc fun _ h => h, fun j p hp => by
      refine (hXa j _ (hlt p (by linarith))).trans ?_
      rw [g.tubes.tubeSign_scale hc, differential_comp_tubeScale
          ((g.solid_localDiffeomorph j _).contMDiffAt.mdifferentiableAt (by simp)),
        show tubeScale c (1, 0) = (1, 0) by simp],
      fun _ _ => rfl⟩
  have hSX : IsSeifert g' ε r X η fun i => S i + w i := fun i => by
    obtain ⟨E, hE, hSiE, hηE⟩ := hSE i
    refine ⟨by rw [map_add, hSb, hl], E ∪ Link.thinCollar τ 1, union_subset hE fun x hx => ?_,
      add_mem (chainsWithin_mono subset_union_left hSiE)
        (chainsWithin_mono subset_union_right (hwone i)), ?_⟩
    · obtain ⟨j, p, hp, e⟩ := g.exists_solid_eq_of_mem_thinCollar hx
      exact ⟨g.tubes.thinCollar_subset_complement hx,
        show X (ψ (toSphereThree x)) ≠ 0 from e ▸ g.adapted_ne_zero (hXa j p hp)⟩
    · refine chainsOf_le (fun e he => toChain_mem_chainsOf ?_) hηE
      refine ⟨fun h => h.elim he.1 (he.2.2 _), fun h => h.elim he.2.1 (he.2.2 _), fun t ht => ?_⟩
      rw [Link.thinCollar_scale hc, mul_one] at ht
      exact he.2.2 t (Link.thinCollar_mono (by linarith) ht)
  rw [classInvariant_eq g' hr hr4 hcb' hb' hadm hrep hSX]
  refine congrArg QuotientAddGroup.mk (funext fun i => ?_)
  obtain ⟨E, hE, hSiE, hηE⟩ := hSE i
  exact fieldInvariant_add_collar (g.eqOn_pullVector_collarField hXa) hSiE
    (hSb i ▸ g.tubes.tubeBoundary_mem_thinCollar i _ hr (by linarith)) (hwone i) (cb i) hηE

end SpatialFramedLink

end Canon

end
