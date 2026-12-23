/-
The boundary tori of a chamber with a normalised element.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberTori
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusChain
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.CornerPiece
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval

/-!
# Boundary tori of chambers

A chamber of a tree of chambers has on its boundary the ends of the walls and regions of
the seam.  When an element with normal cyclic span is carried by every region, a torus of the
boundary lies off the seam, or in it, or is a chain of walls and regions, all of them annuli.

## Main results

* `LowDimensionalTopology.Chambers.nonempty_annulusChain_of_rims`: annuli meeting in components of a set.
* `LowDimensionalTopology.Chambers.ChamberTree.boundaryTorus_cases`: the three cases.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Canon (TwoSidedCut manifoldBoundary manifoldInterior IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet mem_cutSet_end)
open FundamentalGroup (peripheralSubgroupB)

namespace LowDimensionalTopology.Chambers

/-- A height of a rim is that of a side. -/
theorem exists_sideHeight {t : I} (h : t = 0 ∨ t = 1) : ∃ b, t = sideHeight b := by
  rcases h with rfl | rfl
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-- The height of a side is an end of the interval. -/
theorem sideHeight_mem (b : Bool) : sideHeight b = 0 ∨ sideHeight b = 1 := by
  cases b <;> simp [sideHeight]

/-- **A rim of an annulus is a component** of a set meeting the annulus in its rims, if the
preconnected parts of the set that meet the annulus lie in it. -/
theorem range_rim_eq_component {X : Type*} [TopologicalSpace X] [T2Space X] (j : C(Circle × I, X))
    (hj : Injective j) {G : Set X} (hG : ∀ p, j p ∈ G ↔ p.2 = 0 ∨ p.2 = 1)
    (hrest : ∀ P, IsPreconnected P → P ⊆ G → (P ∩ range j).Nonempty → P ⊆ range j) (b : Bool) :
    (range fun z => j (z, sideHeight b)) = connectedComponentIn G (j (1, sideHeight b)) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hmem : ∀ z, j (z, sideHeight b) ∈ G := fun z => (hG _).2 (sideHeight_mem b)
  refine ((isPreconnected_range (by fun_prop)).subset_connectedComponentIn
    ⟨1, rfl⟩ (range_subset_iff.2 hmem)).antisymm ?_
  have hP := isPreconnected_connectedComponentIn (F := G) (x := j (1, sideHeight b))
  have hsub := hrest _ hP (connectedComponentIn_subset _ _)
    ⟨_, mem_connectedComponentIn (hmem 1), mem_range_self _⟩
  have hclosed : ∀ c, IsClosed (range fun z : Circle => j (z, sideHeight c)) :=
    fun c => (isCompact_range (by fun_prop)).isClosed
  refine subset_of_isClosed_rest hP (hclosed b) (hclosed (!b)) (fun y hy => ?_) ?_
    ⟨_, mem_connectedComponentIn (hmem 1), 1, rfl⟩
  · obtain ⟨⟨z, t⟩, rfl⟩ := hsub hy
    obtain ⟨c, rfl⟩ := exists_sideHeight ((hG _).1 (connectedComponentIn_subset _ _ hy))
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    exacts [.inl ⟨z, rfl⟩, .inr ⟨z, rfl⟩]
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have h : sideHeight (!b) = sideHeight b := congrArg Prod.snd (hj hw)
    cases b <;> simp [sideHeight] at h

/-- **Annuli of two kinds that meet in components of a set form a chain.** -/
theorem nonempty_annulusChain_of_rims {T : Type*} [TopologicalSpace T] [T2Space T]
    [PreconnectedSpace T] {κ : Type*} [Finite κ] [Nonempty κ] (kind : κ → Bool)
    (j : κ → C(Circle × I, T)) (hj : ∀ k, Injective (j k)) (hcover : ∀ y, ∃ k p, j k p = y)
    (G : Set T) (hG : ∀ k p, j k p ∈ G ↔ p.2 = 0 ∨ p.2 = 1)
    (hcomp : ∀ k b, (range fun z => j k (z, sideHeight b)) =
      connectedComponentIn G (j k (1, sideHeight b)))
    (hsame : ∀ k k', kind k = kind k' → k ≠ k' → Disjoint (range (j k)) (range (j k')))
    (hmix : ∀ k k', kind k ≠ kind k' → ∀ p q, j k p = j k' q → j k p ∈ G)
    (hother : ∀ k b, ∃ k', kind k' = !kind k ∧ j k (1, sideHeight b) ∈ range (j k')) :
    Nonempty (AnnulusChain kind j) := by
  classical
  choose g hg q hq using fun x : κ × Bool => hother x.1 x.2
  have hq' : ∀ x : κ × Bool, ∃ c, (q x).2 = sideHeight c := fun x =>
    exists_sideHeight ((hG _ _).1 ((hq x).symm ▸ (hG _ _).2 (sideHeight_mem x.2)))
  choose s hs using hq'
  -- a common point of rims of the two kinds fixes both
  have hrange : ∀ {k k₁ b b₁ z z₁}, j k (z, sideHeight b) = j k₁ (z₁, sideHeight b₁) →
      (range fun w => j k (w, sideHeight b)) = range fun w => j k₁ (w, sideHeight b₁) :=
    fun {k k₁ b b₁ z z₁} h => by
    have h1 : j k (z, sideHeight b) ∈ connectedComponentIn G (j k (1, sideHeight b)) :=
      (hcomp k b).le ⟨z, rfl⟩
    have h2 : j k (z, sideHeight b) ∈ connectedComponentIn G (j k₁ (1, sideHeight b₁)) :=
      (hcomp k₁ b₁).le ⟨z₁, h.symm⟩
    rw [hcomp, hcomp, connectedComponentIn_eq h1, connectedComponentIn_eq h2]
  have key : ∀ {k k₁ b b₁ z z₁}, kind k₁ = !kind k →
      j k (z, sideHeight b) = j k₁ (z₁, sideHeight b₁) → (g (k, b), s (k, b)) = (k₁, b₁) :=
    fun {k k₁ b b₁ z z₁} hk h => by
    obtain ⟨w, hw⟩ := (hrange h).le ⟨1, rfl⟩
    have e : g (k, b) = k₁ := by_contra fun hne => disjoint_left.1
      (hsame _ _ ((hg (k, b)).trans hk.symm) hne) ⟨_, hq (k, b)⟩ ⟨_, hw⟩
    subst e
    have h' := congrArg Prod.snd (hj _ (hw.trans (hq (k, b)).symm))
    simp only at h'
    rw [hs (k, b)] at h'
    refine Prod.ext rfl ?_
    show s (k, b) = b₁
    cases h1 : s (k, b) <;> cases b₁ <;> simp [h1, sideHeight] at h' ⊢
  have hq2 : ∀ x : κ × Bool, j x.1 (1, sideHeight x.2) = j (g x) ((q x).1, sideHeight (s x)) :=
    fun x => by rw [← hs x]; exact (hq x).symm
  refine nonempty_annulusChain kind (fun x => (g x, s x)) (fun x => ?_) (fun x => hg x) j hcover
    (fun x => hrange (hq2 x)) fun k k' p q' h => ?_
  · exact key (by rw [hg, Bool.not_not]) (hq2 x).symm
  · rcases eq_or_ne (kind k) (kind k') with hk | hk
    · refine .inl ?_
      obtain rfl : k = k' := by_contra fun hne =>
        disjoint_left.1 (hsame k k' hk hne) (mem_range_self p) ⟨q', h.symm⟩
      exact ⟨rfl, hj k h⟩
    · obtain ⟨b, hb⟩ := exists_sideHeight ((hG _ _).1 (hmix k k' hk p q' h))
      obtain ⟨b', hb'⟩ := exists_sideHeight ((hG _ _).1 (h ▸ hmix k k' hk p q' h))
      refine .inr ⟨b, b', hb, hb', key ?_ (z := p.1) (z₁ := q'.1) (by
        rw [← hb, ← hb']; exact h)⟩
      cases h1 : kind k <;> cases h2 : kind k' <;> simp_all

/-- A preconnected set of ends of the band that meets an end of a component lies in it. -/
theorem subset_wall_of_isPreconnected {X : Type*} [TopologicalSpace X] (C : TwoSidedCut X)
    (u : C.surface) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {P : Set X} (hP : IsPreconnected P)
    (hPE : P ⊆ C.collar '' {p | p.2 = 1 ∨ p.2 = -1})
    (hne : (P ∩ C.collar ''
      {q | (q.1 : X) ∈ connectedComponentIn C.surface u ∧ q.2 = ε}).Nonempty) :
    P ⊆ C.collar '' {q | (q.1 : X) ∈ connectedComponentIn C.surface u ∧ q.2 = ε} := by
  have hc := C.isOpenEmbedding
  obtain ⟨_, hzP, ⟨s, τ⟩, ⟨hs, rfl⟩, rfl⟩ := hne
  set P' := C.collar ⁻¹' P with hP'
  have himage : C.collar '' P' = P :=
    image_preimage_eq_of_subset (hPE.trans (image_subset_range _ _))
  have hpre : IsPreconnected P' := hc.isInducing.isPreconnected_image.1 (himage.symm ▸ hP)
  have hend : ∀ q ∈ P', q.2 = 1 ∨ q.2 = -1 := fun q hq => by
    obtain ⟨q', hq', e⟩ := hPE hq
    exact hc.injective e ▸ hq'
  have h2 : ∀ q ∈ P', q.2 = τ := fun q hq => by
    by_contra hne
    have hoc := (hpre.image Prod.snd continuous_snd.continuousOn).ordConnected
    have h1 : (1 : ℝ) ∈ Prod.snd '' P' ∧ (-1 : ℝ) ∈ Prod.snd '' P' := by
      rcases hε with rfl | rfl <;> rcases hend q hq with h | h
      · exact absurd h hne
      · exact ⟨⟨(s, 1), hzP, rfl⟩, q, hq, h⟩
      · exact ⟨⟨q, hq, h⟩, (s, -1), hzP, rfl⟩
      · exact absurd h hne
    obtain ⟨r, hr, hr0⟩ := hoc.out h1.2 h1.1 (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
    rcases hend r hr with h | h <;> rw [hr0] at h <;> norm_num at h
  have h1 : (fun q : C.surface × ℝ => (q.1 : X)) '' P' ⊆ connectedComponentIn C.surface u := by
    rw [connectedComponentIn_eq hs]
    exact (hpre.image _ (by fun_prop)).subset_connectedComponentIn ⟨(s, τ), hzP, rfl⟩
      (image_subset_iff.2 fun q _ => q.1.2)
  rw [← himage]
  exact image_mono fun q hq => ⟨h1 ⟨q, hq, rfl⟩, h2 q hq⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace ChamberTree

variable {M : Type} [TopologicalSpace M] [PathConnectedSpace X] [T2Space M] {D : Doubling X M}
  {a₀ : D.seam} {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W}
  (R : ChamberTree D a₀ T) (hseam : D.seam = manifoldBoundary 3 X)
  (hor : Canon.IsOrientableManifold 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
  {x : X} (hx : x ∈ cutSet R.cut.collar)
  {c : FundamentalGroup ↥(piece R.cut x) (pieceBase hx)} (hinf : ¬ IsOfFinOrder c)
  (hn : (Subgroup.zpowers c).Normal)
  (hreg : ∀ a : ↥(Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)),
    ∃ δ : Path (a : ↥(piece R.cut x)) (pieceBase hx),
      c ∈ peripheralSubgroupB (Subtype.val ⁻¹' D.seam) a δ)
include hseam hor hbinj hinf hn hreg

omit [PathConnectedSpace X] in
/-- **A boundary torus of a chamber with a normalised element** lies off the seam, or in it, or
is a chain of ends of walls and regions of the seam. -/
theorem boundaryTorus_cases
    {φ : C(Circle × Circle, ↥(piece R.cut x))} (hφ : IsEmbedding φ)
    (hφb : range φ ⊆ manifoldBoundary 3 ↥(piece R.cut x)) :
    (∀ p, (φ p : X) ∉ D.seam) ∨ (∀ p, (φ p : X) ∈ D.seam) ∨
    ∃ (κ : Type) (_ : Finite κ) (kind : κ → Bool)
      (j : κ → C(Circle × unitInterval, Circle × Circle)),
      (∀ k, Injective (j k)) ∧ (∀ p, ∃ k q, j k q = p) ∧ Nonempty (AnnulusChain kind j) ∧
      (∀ p, (φ p : X) ∈ D.seam ↔ ∃ k, kind k = true ∧ p ∈ range (j k)) ∧
      (∀ k k', kind k = kind k' → k ≠ k' → Disjoint (range (j k)) (range (j k'))) ∧
      ∀ k, kind k = false → ∃ u : R.cut.surface, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        (fun p => (φ p : X)) '' range (j k) =
          R.cut.collar '' {q | (q.1 : X) ∈ connectedComponentIn R.cut.surface u ∧ q.2 = ε} := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hCs := R.collar_mem_seam
  have hsurf := R.isSurface.isTopologicalManifoldWithBoundary
  have hclop := R.isSurface.isClosed_component
  have hkind := R.annulus_or_torus
  let ψ : C(Circle × Circle, X) := ⟨fun p => (φ p : X), by fun_prop⟩
  have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp hφ
  let E := R.cut.collar '' {p : R.cut.surface × ℝ | p.2 = 1 ∨ p.2 = -1}
  -- the boundary of the chamber
  have hbd : ∀ v : ↥(piece R.cut x), v ∈ manifoldBoundary 3 ↥(piece R.cut x) ↔
      (v : X) ∈ E ∨ (v : X) ∈ D.seam := fun v => by
    rw [R.manifoldBoundary_chamber hseam hx]
    rfl
  have hint := (isTopologicalManifoldWithBoundary_cornerPiece hx hsurf)
    |>.manifoldInterior_boundary_eq_univ
  have htor : ∀ p : Circle × Circle, p ∈ manifoldInterior 2 (Circle × Circle) :=
    fun p => Canon.manifoldInterior_torus.ge (mem_univ p)
  let φ' : C(Circle × Circle, manifoldBoundary 3 ↥(piece R.cut x)) :=
    ⟨fun p => ⟨φ p, hφb (mem_range_self p)⟩, by fun_prop⟩
  have hclopen : IsClopen (range φ') :=
    ⟨(isCompact_range φ'.continuous).isClosed, (Canon.isOpenMap_of_injective_interior htor
      (fun v => hint.ge (mem_univ v)) φ'.continuous
      fun p p' e => hφ.injective (congrArg Subtype.val e)).isOpen_range⟩
  have hsub : ∀ P, IsPreconnected P → P ⊆ cutSet R.cut.collar → P ⊆ E ∪ D.seam →
      (P ∩ range ψ).Nonempty → P ⊆ range ψ := by
    intro P hP hPc hPb hne v hv
    obtain ⟨_, hwP, p, rfl⟩ := hne
    have hPQ : P ⊆ piece R.cut x := by
      rw [piece, connectedComponentIn_eq (φ p).2]
      exact hP.subset_connectedComponentIn hwP hPc
    let P' : Set (manifoldBoundary 3 ↥(piece R.cut x)) := (fun v => (v.1 : X)) ⁻¹' P
    have hP' : IsPreconnected P' := by
      refine (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isPreconnected_image.1 ?_
      rw [show (Subtype.val ∘ Subtype.val) '' P' = P from image_preimage_eq_of_subset fun v hv =>
        ⟨⟨⟨v, hPQ hv⟩, (hbd _).2 (hPb hv)⟩, rfl⟩]
      exact hP
    obtain ⟨p', hp'⟩ := hP'.subset_isClopen hclopen ⟨φ' p, hwP, mem_range_self p⟩
      (show (⟨⟨v, hPQ hv⟩, (hbd _).2 (hPb hv)⟩ : manifoldBoundary 3 ↥(piece R.cut x)) ∈ P' from hv)
    exact ⟨p', congrArg (fun v : manifoldBoundary 3 ↥(piece R.cut x) => (v.1 : X)) hp'⟩
  have hwhole : ∀ g : C(Circle × Circle, X), Injective g → range g ⊆ range ψ →
      range ψ ⊆ range g := by
    intro g hg hgr
    let e := hψ.toHomeomorph
    let g' : C(Circle × Circle, Circle × Circle) :=
      ⟨fun p => e.symm ⟨g p, hgr (mem_range_self p)⟩, by fun_prop⟩
    have hg' : ∀ p, ψ (g' p) = g p := fun p => congrArg Subtype.val
      (e.apply_symm_apply ⟨g p, hgr (mem_range_self p)⟩)
    have hu := IsClopen.eq_univ ⟨(isCompact_range g'.continuous).isClosed,
      (Canon.isOpenMap_of_injective_interior htor htor g'.continuous fun p p' h =>
        hg (by rw [← hg', ← hg', h])).isOpen_range⟩ (range_nonempty g')
    rintro _ ⟨p, rfl⟩
    obtain ⟨p', rfl⟩ := hu.ge (mem_univ p)
    exact ⟨p', (hg' p').symm⟩
  have hEc : E ⊆ cutSet R.cut.collar := by
    rintro _ ⟨⟨s, ε⟩, hε, rfl⟩
    exact mem_cutSet_end R.cut.isOpenEmbedding s hε
  by_cases hF : ∀ p, (φ p : X) ∉ D.seam
  · exact .inl hF
  by_cases hE : ∀ p, (φ p : X) ∈ D.seam
  · exact .inr (.inl hE)
  refine .inr (.inr ?_)
  push Not at hF hE
  obtain ⟨p₁, hp₁⟩ := hF
  obtain ⟨p₀, hp₀⟩ := hE
  -- the walls
  let Wal : R.cut.surface × ℝ → Set X := fun s =>
    R.cut.collar '' {q | (q.1 : X) ∈ connectedComponentIn R.cut.surface s.1 ∧ q.2 = s.2}
  have hWE : ∀ {s}, s.2 = 1 ∨ s.2 = -1 → Wal s ⊆ E := fun {s} hε => by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, show q.2 = 1 ∨ q.2 = -1 from hq.2.symm ▸ hε, rfl⟩
  have hWmem : ∀ s, R.cut.collar s ∈ Wal s := fun s =>
    ⟨s, ⟨mem_connectedComponentIn s.1.2, rfl⟩, rfl⟩
  let Kw : Set (Set X) := Wal '' {s | (s.2 = 1 ∨ s.2 = -1) ∧ R.cut.collar s ∈ range ψ}
  have hwall : ∀ w ∈ Kw, ∃ j : C(Circle × I, X), Injective j ∧ range j = w ∧ w ⊆ range ψ ∧
      (∀ p, j p ∈ D.seam ↔ p.2 = 0 ∨ p.2 = 1) ∧
      ∀ P, IsPreconnected P → P ⊆ E → (P ∩ w).Nonempty → P ⊆ w := by
    rintro _ ⟨⟨s, ε⟩, ⟨hε, hsψ⟩, rfl⟩
    have hWc : IsPreconnected (Wal (s, ε)) := by
      rw [show Wal (s, ε) = (fun v : R.cut.surface => R.cut.collar (v, ε)) ''
          (Subtype.val ⁻¹' connectedComponentIn R.cut.surface s) from ?_]
      · refine IsPreconnected.image ?_ _
          (R.cut.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn
        refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]
                                            exact connectedComponentIn_subset _ _)]
        exact isPreconnected_connectedComponentIn
      · exact Set.ext fun v => ⟨fun ⟨⟨q, τ⟩, ⟨hq, (hτ : τ = ε)⟩, e⟩ => ⟨q, hq, hτ ▸ e⟩,
          fun ⟨q, hq, e⟩ => ⟨(q, ε), ⟨hq, rfl⟩, e⟩⟩
    have hWψ : Wal (s, ε) ⊆ range ψ := hsub _ hWc ((hWE hε).trans hEc)
      ((hWE hε).trans subset_union_left) ⟨_, hWmem _, hsψ⟩
    rcases hkind s s.2 with ⟨j, hj, hr, hiff⟩ | ⟨hdis, ⟨e⟩⟩
    · have hjS : ∀ p, j p ∈ R.cut.surface := fun p =>
        connectedComponentIn_subset _ _ (hr.le (mem_range_self p))
      refine ⟨⟨fun p => R.cut.collar (⟨j p, hjS p⟩, ε), R.cut.isOpenEmbedding.continuous.comp
        (by fun_prop)⟩, fun p p' h => hj (congrArg (fun q : R.cut.surface × ℝ => (q.1 : X))
          (R.cut.isOpenEmbedding.injective h)), ?_, hWψ, fun p => (hCs _ _).trans (hiff p),
        fun P hP hPE hne => subset_wall_of_isPreconnected R.cut s hε hP hPE hne⟩
      ext v
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(⟨j p, hjS p⟩, ε), ⟨hr.le (mem_range_self p), rfl⟩, rfl⟩
      · rintro ⟨⟨q, τ⟩, ⟨hq, (hτ : τ = ε)⟩, rfl⟩
        obtain ⟨p, hp⟩ := hr.ge hq
        exact ⟨p, by simp [hp, hτ]⟩
    · exfalso
      let g : C(Circle × Circle, X) := ⟨fun p => R.cut.collar
          (⟨e.symm p, connectedComponentIn_subset _ _ (e.symm p).2⟩, ε),
        R.cut.isOpenEmbedding.continuous.comp (by fun_prop)⟩
      have hg : Injective g := fun p p' h => e.symm.injective (Subtype.ext
        (congrArg (fun q : R.cut.surface × ℝ => (q.1 : X)) (R.cut.isOpenEmbedding.injective h)))
      obtain ⟨p, hp⟩ := hwhole g hg (range_subset_iff.2 fun p =>
        hWψ ⟨(⟨e.symm p, connectedComponentIn_subset _ _ (e.symm p).2⟩, ε),
          ⟨(e.symm p).2, rfl⟩, rfl⟩) ⟨p₁, rfl⟩
      exact disjoint_left.1 hdis (e.symm p).2 ((hCs _ _).1
        ((show g p = φ p₁ from hp).symm ▸ hp₁))
  -- the regions
  let Rgn : X → Set X := fun v => connectedComponentIn (D.seam ∩ cutSet R.cut.collar) v
  have hregion : ∀ p, (φ p : X) ∈ D.seam → ∃ j : C(Circle × I, X), Injective j ∧
      range j = Rgn (φ p) ∧ Rgn (φ p) ⊆ range ψ ∧ ∀ q, j q ∈ E ↔ q.2 = 0 ∨ q.2 = 1 := by
    intro p hp
    have hpc : (φ p : X) ∈ D.seam ∩ cutSet R.cut.collar :=
      ⟨hp, connectedComponentIn_subset _ _ (φ p).2⟩
    have hRψ : Rgn (φ p) ⊆ range ψ := hsub _ isPreconnected_connectedComponentIn
      (fun v hv => (connectedComponentIn_subset _ _ hv).2)
      (fun v hv => .inr (connectedComponentIn_subset _ _ hv).1)
      ⟨_, mem_connectedComponentIn hpc, p, rfl⟩
    have hRQ : Rgn (φ p) = connectedComponentIn (piece R.cut x ∩ D.seam) (φ p) := by
      refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hpc) fun v hv => ⟨?_, (connectedComponentIn_subset _ _ hv).1⟩)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn ⟨(φ p).2, hp⟩) fun v hv =>
            ⟨(connectedComponentIn_subset _ _ hv).2,
              connectedComponentIn_subset _ _ (connectedComponentIn_subset _ _ hv).1⟩)
      rw [piece, connectedComponentIn_eq (φ p).2]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hpc)
        (fun w hw => (connectedComponentIn_subset _ _ hw).2) hv
    rcases R.exists_region_annulus_or_torus hseam hbinj hor hx hinf hn hreg (φ p).2 hp with
      ⟨j, hj, hr, hiff⟩ | ⟨⟨e⟩⟩
    · exact ⟨j, hj, hr.trans hRQ.symm, hRψ, hiff⟩
    · exfalso
      obtain ⟨q, hq⟩ := hwhole ⟨fun q => (e.symm q : X), by fun_prop⟩
        (Subtype.val_injective.comp e.symm.injective)
        (range_subset_iff.2 fun q => hRψ (hRQ.ge (e.symm q).2)) ⟨p₀, rfl⟩
      exact hp₀ ((show (e.symm q : X) = φ p₀ from hq) ▸
        (connectedComponentIn_subset _ _ (e.symm q).2).2)
  let Kr : Set (Set X) := (fun p => Rgn (φ p)) ''
    {p | (φ p : X) ∈ D.seam ∧ (φ p : X) ∈ E}
  have hRsub : ∀ {P : Set X} {v}, IsPreconnected P → P ⊆ D.seam ∩ cutSet R.cut.collar →
      (P ∩ Rgn v).Nonempty → P ⊆ Rgn v := fun {P v} hP hPs ⟨w, hw, hwR⟩ => by
    show P ⊆ connectedComponentIn _ v
    rw [connectedComponentIn_eq hwR]
    exact hP.subset_connectedComponentIn hw hPs
  -- every point lies in one of them
  have hcoverE : ∀ p, (φ p : X) ∈ E → ∃ w ∈ Kw, (φ p : X) ∈ w := by
    rintro p ⟨s, hs, e⟩
    exact ⟨Wal s, ⟨s, ⟨hs, p, e.symm⟩, rfl⟩, e ▸ hWmem s⟩
  have hcoverF : ∀ p, (φ p : X) ∈ D.seam → ∃ r ∈ Kr, (φ p : X) ∈ r := by
    intro p hp
    obtain ⟨j, -, hr, hRψ, hiff⟩ := hregion p hp
    obtain ⟨p', hp'⟩ := hRψ (hr.le (mem_range_self ((1 : Circle), (0 : I))))
    have hp'' : (φ p' : X) = j (1, 0) := hp'
    have hmem : (φ p' : X) ∈ Rgn (φ p) := hp'' ▸ hr.le (mem_range_self _)
    refine ⟨Rgn (φ p'), ⟨p', ⟨(connectedComponentIn_subset _ _ hmem).1,
      hp''.symm ▸ (hiff _).2 (.inl rfl)⟩, rfl⟩, ?_⟩
    show (φ p : X) ∈ connectedComponentIn _ _
    rw [← connectedComponentIn_eq hmem]
    exact mem_connectedComponentIn ⟨hp, connectedComponentIn_subset _ _ (φ p).2⟩
  choose jw hjw hwr hwψ hwseam hwrest using hwall
  -- finitely many
  have hKw : Kw.Finite := by
    have hopen : ∀ s : R.cut.surface,
        IsOpen (Subtype.val ⁻¹' connectedComponentIn R.cut.surface s : Set R.cut.surface) :=
      fun s => by
      convert ((hclop s).2.preimage
        (continuous_subtype_val (p := (· ∈ R.cut.surface)))).isOpen_compl using 1
      exact Set.ext fun v => ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨v.2, h'⟩⟩
    have := isCompact_iff_compactSpace.1 R.cut.isCompact
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen fun s _ =>
      mem_iUnion.2 ⟨s, mem_connectedComponentIn s.2⟩
    refine ((t.finite_toSet.prod (Set.toFinite ({1, -1} : Set ℝ))).image Wal).subset ?_
    rintro _ ⟨⟨s, ε⟩, ⟨hε, -⟩, rfl⟩
    obtain ⟨v, hv, hsv⟩ := mem_iUnion₂.1 (ht (mem_univ s))
    refine ⟨(v, ε), ⟨hv, by simpa using hε⟩, ?_⟩
    show Wal (v, ε) = Wal (s, ε)
    simp only [Wal, connectedComponentIn_eq (show (s : X) ∈ connectedComponentIn R.cut.surface v
      from hsv)]
  have hrimW : ∀ (w : Kw) (b : Bool), IsPreconnected (range fun z => jw w w.2 (z, sideHeight b)) ∧
      (range fun z => jw w w.2 (z, sideHeight b)) ⊆ D.seam ∩ cutSet R.cut.collar := by
    intro ⟨w, hw⟩ b
    refine ⟨isPreconnected_range (by fun_prop), range_subset_iff.2 fun z =>
      ⟨(hwseam w hw _).2 (sideHeight_mem b), ?_⟩⟩
    obtain ⟨s, ⟨hε, -⟩, rfl⟩ := hw
    exact hEc (hWE hε ((hwr _ _).le (mem_range_self _)))
  have : Finite Kw := hKw.to_subtype
  have hKr : Kr.Finite := by
    refine (finite_range fun a : Kw × Bool => Rgn (jw a.1 a.1.2 (1, sideHeight a.2))).subset ?_
    rintro _ ⟨p, ⟨hp, hpE⟩, rfl⟩
    obtain ⟨w, hw, hpw⟩ := hcoverE p hpE
    obtain ⟨⟨z, t⟩, hzt⟩ := (hwr w hw).ge hpw
    obtain ⟨b, rfl⟩ := exists_sideHeight ((hwseam w hw (z, t)).1 (hzt ▸ hp))
    refine ⟨(⟨w, hw⟩, b), ?_⟩
    have hmem : (φ p : X) ∈ Rgn (jw w hw (1, sideHeight b)) :=
      (hrimW ⟨w, hw⟩ b).1.subset_connectedComponentIn ⟨1, rfl⟩ (hrimW ⟨w, hw⟩ b).2 ⟨z, hzt⟩
    exact (connectedComponentIn_eq hmem)
  have : Finite Kr := hKr.to_subtype
  have hreg' : ∀ r : Kr, ∃ j : C(Circle × I, X), Injective j ∧ range j = r ∧ (r : Set X) ⊆ range ψ ∧
      ∀ q, j q ∈ E ↔ q.2 = 0 ∨ q.2 = 1 := by
    rintro ⟨_, p, ⟨hp, -⟩, rfl⟩
    exact hregion p hp
  choose jr hjr hrr hrψ hrE using hreg'
  have hrF : ∀ r : Kr, (r : Set X) ⊆ D.seam ∩ cutSet R.cut.collar := by
    rintro ⟨_, p, -, rfl⟩
    exact connectedComponentIn_subset _ _
  -- the annuli on the torus
  let J : Kw ⊕ Kr → C(Circle × I, X) := Sum.elim (fun w => jw w w.2) jr
  have hJψ : ∀ k q, J k q ∈ range ψ := by
    rintro (w | r) q
    exacts [hwψ w w.2 ((hwr _ _).le (mem_range_self q)), hrψ r ((hrr r).le (mem_range_self q))]
  let j : Kw ⊕ Kr → C(Circle × I, Circle × Circle) := fun k =>
    ⟨fun q => hψ.toHomeomorph.symm ⟨J k q, hJψ k q⟩, by fun_prop⟩
  have hj : ∀ k q, (φ (j k q) : X) = J k q := fun k q => congrArg Subtype.val
    (hψ.toHomeomorph.apply_symm_apply ⟨J k q, hJψ k q⟩)
  have hJE : ∀ k q, (J k q ∈ D.seam ∧ J k q ∈ E) ↔ q.2 = 0 ∨ q.2 = 1 := by
    rintro (⟨w, hw⟩ | r) q
    · refine ⟨fun h => (hwseam w hw q).1 h.1, fun h => ⟨(hwseam w hw q).2 h, ?_⟩⟩
      obtain ⟨s, ⟨hε, -⟩, rfl⟩ := hw
      exact hWE hε ((hwr _ _).le (mem_range_self q))
    · exact ⟨fun h => (hrE r q).1 h.2,
        fun h => ⟨(hrF r ((hrr r).le (mem_range_self q))).1, (hrE r q).2 h⟩⟩
  have hJseam : ∀ k q, J k q ∈ E ∨ J k q ∈ D.seam := fun k q => by
    obtain ⟨p, hp⟩ := hJψ k q
    exact hp ▸ (hbd (φ p)).1 (hφb (mem_range_self p))
  have hjinj : ∀ k, Injective (j k) := fun k q q' h => by
    have h' : J k q = J k q' := by rw [← hj, ← hj, h]
    rcases k with w | r
    exacts [hjw _ _ h', hjr _ h']
  have hcoverT : ∀ p, ∃ k q, j k q = p := fun p => by
    have hin : ∀ k, (φ p : X) ∈ range (J k) → ∃ k q, j k q = p := fun k ⟨q, hq⟩ =>
      ⟨k, q, hψ.injective (show (φ (j k q) : X) = φ p from (hj k q).trans hq)⟩
    rcases (hbd (φ p)).1 (hφb (mem_range_self p)) with h | h
    · obtain ⟨w, hw, hpw⟩ := hcoverE p h
      exact hin (.inl ⟨w, hw⟩) ((hwr w hw).ge hpw)
    · obtain ⟨r, hr, hpr⟩ := hcoverF p h
      exact hin (.inr ⟨r, hr⟩) ((hrr ⟨r, hr⟩).ge hpr)
  have hrest : ∀ k P, IsPreconnected P → P ⊆ {p | (φ p : X) ∈ D.seam ∧ (φ p : X) ∈ E} →
      (P ∩ range (j k)).Nonempty → P ⊆ range (j k) := by
    intro k P hP hPG hne p hp
    obtain ⟨_, hq, q, rfl⟩ := hne
    suffices h : (φ p : X) ∈ range (J k) by
      obtain ⟨q', hq'⟩ := h
      exact ⟨q', hψ.injective (show (φ (j k q') : X) = φ p from (hj k q').trans hq')⟩
    have hP' : IsPreconnected (ψ '' P) := hP.image _ ψ.continuous.continuousOn
    rcases k with ⟨w, hw⟩ | r
    · rw [show range (J (.inl ⟨w, hw⟩)) = w from hwr w hw]
      exact hwrest w hw _ hP' (image_subset_iff.2 fun v hv => (hPG hv).2)
        ⟨_, ⟨_, hq, rfl⟩, (hwr w hw).le ⟨q, (hj (.inl ⟨w, hw⟩) q).symm⟩⟩ ⟨p, hp, rfl⟩
    · rw [show range (J (.inr r)) = r from hrr r]
      have h := (hrr r).le ⟨q, (hj (.inr r) q).symm⟩
      obtain ⟨p', -, hp'⟩ := id r.2
      rw [← hp'] at h ⊢
      exact hRsub hP' (image_subset_iff.2 fun v hv =>
        ⟨(hPG hv).1, hEc (hPG hv).2⟩) ⟨_, ⟨_, hq, rfl⟩, h⟩ ⟨p, hp, rfl⟩
  have hrange : ∀ k, (fun p => (φ p : X)) '' range (j k) = range (J k) := fun k => by
    rw [← range_comp]
    exact congrArg range (funext fun q => hj k q)
  have hdisj : ∀ k k', (Sum.isRight k : Bool) = Sum.isRight k' → k ≠ k' →
      Disjoint (range (j k)) (range (j k')) := by
    intro k k' hk hne
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
    have he : J k' q' = J k q := by rw [← hj, ← hj, hq']
    rcases k with ⟨w, hw⟩ | ⟨r, hr⟩ <;> rcases k' with ⟨w', hw'⟩ | ⟨r', hr'⟩ <;>
      simp at hk
    · refine hne (congrArg Sum.inl (Subtype.ext ?_))
      have h1 : jw w hw q ∈ w := (hwr w hw).le (mem_range_self q)
      have h2 : jw w hw q ∈ w' := (hwr w' hw').le ⟨q', he⟩
      obtain ⟨⟨s, ε⟩, -, hs⟩ := id hw
      obtain ⟨⟨s', ε'⟩, -, hs'⟩ := id hw'
      obtain ⟨q₁, ⟨h11, h12⟩, e₁⟩ := hs.ge h1
      obtain ⟨q₂, ⟨h21, h22⟩, e₂⟩ := hs'.ge h2
      obtain rfl := R.cut.isOpenEmbedding.injective (e₁.trans e₂.symm)
      show w = w'
      rw [← hs, ← hs']
      simp only [Wal]
      rw [connectedComponentIn_eq h11, connectedComponentIn_eq h21,
        show ε = ε' from h12.symm.trans h22]
    · refine hne (congrArg Sum.inr (Subtype.ext ?_))
      have h1 := (hrr ⟨r, hr⟩).le (mem_range_self q)
      have h2 := (hrr ⟨r', hr'⟩).le ⟨q', he⟩
      obtain ⟨p, -, hp⟩ := id hr
      obtain ⟨p', -, hp'⟩ := id hr'
      exact hp.symm.trans (((connectedComponentIn_eq (hp.ge h1)).trans
        (connectedComponentIn_eq (hp'.ge h2)).symm).trans hp')
  have : Nonempty (Kw ⊕ Kr) := let ⟨k, _⟩ := hcoverT p₀; ⟨k⟩
  refine ⟨Kw ⊕ Kr, inferInstance, Sum.isRight, j, hjinj, hcoverT,
    nonempty_annulusChain_of_rims _ j hjinj hcoverT
      {p | (φ p : X) ∈ D.seam ∧ (φ p : X) ∈ E} (fun k q => by
        simp only [mem_ofPred_eq, hj]; exact hJE k q)
      (fun k b => range_rim_eq_component (j k) (hjinj k) (fun q => by
        simp only [mem_ofPred_eq, hj]; exact hJE k q) (hrest k) b)
      hdisj (fun k k' hk q q' h => ?_) fun k b => ?_, fun p => ⟨fun hp => ?_, ?_⟩,
    hdisj, fun k hk => ?_⟩
  · rw [mem_ofPred_eq, hj]
    have h' : J k q = J k' q' := by rw [← hj, ← hj, h]
    rcases k with ⟨w, hw⟩ | r <;> rcases k' with ⟨w', hw'⟩ | r' <;> simp at hk
    · refine ⟨h' ▸ (hrF r' ((hrr r').le (mem_range_self q'))).1, ?_⟩
      obtain ⟨s, ⟨hε, -⟩, rfl⟩ := hw
      exact hWE hε ((hwr _ _).le (mem_range_self q))
    · refine ⟨(hrF r ((hrr r).le (mem_range_self q))).1, h' ▸ ?_⟩
      obtain ⟨s, ⟨hε, -⟩, rfl⟩ := hw'
      exact hWE hε ((hwr _ _).le (mem_range_self q'))
  · have h := (hJE k (1, sideHeight b)).2 (sideHeight_mem b)
    rw [← hj] at h
    have hk' : ∀ k', (φ (j k (1, sideHeight b)) : X) ∈ range (J k') →
        j k (1, sideHeight b) ∈ range (j k') := fun k' ⟨q, hq⟩ =>
      ⟨q, hψ.injective (show (φ (j k' q) : X) = _ from (hj k' q).trans hq)⟩
    rcases k with w | r
    · obtain ⟨r, hr, hpr⟩ := hcoverF _ h.1
      exact ⟨.inr ⟨r, hr⟩, rfl, hk' _ ((hrr ⟨r, hr⟩).ge hpr)⟩
    · obtain ⟨w, hw, hpw⟩ := hcoverE _ h.2
      exact ⟨.inl ⟨w, hw⟩, rfl, hk' _ ((hwr w hw).ge hpw)⟩
  · obtain ⟨r, hr, hpr⟩ := hcoverF p hp
    obtain ⟨q, hq⟩ := (hrr ⟨r, hr⟩).ge hpr
    exact ⟨.inr ⟨r, hr⟩, rfl, q, hψ.injective
      (show (φ (j _ q) : X) = φ p from (hj _ q).trans hq)⟩
  · rintro ⟨k, hk, q, rfl⟩
    rcases k with w | r
    · simp at hk
    · rw [hj]
      exact (hrF r ((hrr r).le (mem_range_self q))).1
  · rcases k with ⟨w, hw⟩ | r
    · obtain ⟨⟨s, ε⟩, ⟨hε, hs⟩, rfl⟩ := hw
      exact ⟨s, ε, hε, (hrange _).trans (hwr _ _)⟩
    · simp at hk

end ChamberTree

end LowDimensionalTopology.Chambers

end
