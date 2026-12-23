/-
Finite families of disjoint collared incompressible tori.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces
import Canon.Manifold3.TorusDecomposition.Proofs.ProductSide

/-!
# Families of topological bands

A family of topological bands is a finite family of disjoint open collars of tori in the interior
of a 3-manifold whose middles are injective on fundamental groups.  The bands make one collar of
the union of the middles, so the pieces beside them are manifolds whose boundary consists of the
ends and of the boundary of the manifold, and they are injective on fundamental groups.  An
embedding in a 3-manifold that is injective on fundamental groups carries a family to a family.

## Main definitions

* `NormalSurfaces.TorusUniqueness.TopBandFamily`: the family, with its `cut` and its `piece`s.
* `NormalSurfaces.TorusUniqueness.TopBandFamily.map`: its image under an embedding.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_collar_of_bands`: disjoint bands as one collar.
* `NormalSurfaces.TorusUniqueness.TopBandFamily.manifoldBoundary_piece`
* `NormalSurfaces.TorusUniqueness.TopBandFamily.isPi1Injective_piece`
-/

noncomputable section

open Set Function Topology
open scoped Manifold

namespace NormalSurfaces.TorusUniqueness

set_option quotPrecheck false in
/-- The image of an injective subset under an embedding that is injective on fundamental groups
is injective. -/
theorem isPi1Injective_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {j : C(X, Y)}
    (hj : IsEmbedding j) (hji : ∀ x, Injective (FundamentalGroup.map j x)) {F : Set X}
    (hF : Canon.IsPi1Injective F) : Canon.IsPi1Injective (j '' F) := fun y => by
  let φ : F ≃ₜ ↥(j '' F) := hj.homeomorphImage F
  let a : C(↥(j '' F), F) := φ.symm
  let b : C(F, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(j '' F), Y)) = j.comp (b.comp a) :=
    ContinuousMap.ext fun z => (congrArg Subtype.val (φ.apply_symm_apply z)).symm
  have key : Injective (FundamentalGroup.map (j.comp (b.comp a)) y) := by
    intro u v huv
    simp only [Canon.fundamentalGroup_map_comp_apply] at huv
    exact (Canon.fundamentalGroup_map_bijective_of_homeomorph φ.symm y).1 (hF _ (hji _ huv))
  generalize hi : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(j '' F), Y)) = i
  obtain rfl := hi.symm.trans hcomp
  exact key

/-- An embedding with an injective range is injective on fundamental groups. -/
theorem injective_map_of_isPi1Injective_range {A Y : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] {f : C(A, Y)} (hf : IsEmbedding f) (h : Canon.IsPi1Injective (range f))
    (a : A) : Injective (FundamentalGroup.map f a) :=
  (Canon.fundamentalGroup_map_injective_iff f a).2 fun l hl => by
    induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
    rw [← Path.Homotopic.Quotient.mk_refl]
    exact Path.Homotopic.Quotient.eq.2 (Canon.homotopic_of_isPi1Injective_range hf h l (Path.refl a)
      (by rw [show (Path.refl a).map _ = Path.refl _ from Path.ext rfl]
          exact Path.Homotopic.Quotient.eq.1 hl))

/-- A finite union of disjoint bands of tori is the image of one collar of the middles. -/
theorem exists_collar_of_bands {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {band : Fin n → (Circle × Circle) × ℝ → X} (ho : ∀ i, IsOpenEmbedding (band i))
    (hd : Pairwise fun i j => Disjoint (range (band i)) (range (band j))) :
    ∃ (φ : (Σ _ : Fin n, Circle × Circle) ≃ₜ ↥(⋃₀ range fun i => range fun k => band i (k, 0)))
      (c : ↥(⋃₀ range fun i => range fun k => band i (k, 0)) × ℝ → X),
      IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧ (∀ i k t, c (φ ⟨i, k⟩, t) = band i (k, t)) ∧
      ∀ A : Set ℝ, c '' {p | p.2 ∈ A} = ⋃ i, band i '' {p | p.2 ∈ A} := by
  have heq : ∀ {i j : Fin n} {p q : (Circle × Circle) × ℝ},
      band i p = band j q → i = j ∧ p = q := fun {i j p q} h => by
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hd hij) ⟨p, rfl⟩ ⟨q, h.symm⟩
    exact ⟨rfl, (ho i).injective h⟩
  let f : (Σ _ : Fin n, Circle × Circle) → ↥(⋃₀ range fun i => range fun k => band i (k, 0)) :=
    fun a => ⟨band a.1 (a.2, 0), _, mem_range_self a.1, a.2, rfl⟩
  have hfi : Injective f := fun a b h => by
    obtain ⟨h1, h2⟩ := heq (congrArg Subtype.val h)
    exact Sigma.ext h1 (heq_of_eq (congrArg Prod.fst h2))
  have hfs : Surjective f := by
    rintro ⟨y, _, ⟨i, rfl⟩, k, rfl⟩
    exact ⟨⟨i, k⟩, rfl⟩
  have hfc : Continuous f :=
    (continuous_sigma fun i => (ho i).continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
  let φ : (Σ _ : Fin n, Circle × Circle) ≃ₜ
      ↥(⋃₀ range fun i => range fun k => band i (k, 0)) :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩)
  let b : (Σ _ : Fin n, (Circle × Circle) × ℝ) → X := fun a => band a.1 a.2
  have hb : IsOpenEmbedding b := .of_continuous_injective_isOpenMap
    (continuous_sigma fun i => (ho i).continuous)
    (fun x y h => by
      obtain ⟨h1, h2⟩ := heq (i := x.1) (j := y.1) h
      exact Sigma.ext h1 (heq_of_eq h2))
    (isOpenMap_sigma.2 fun i => (ho i).isOpenMap)
  let c : ↥(⋃₀ range fun i => range fun k => band i (k, 0)) × ℝ → X :=
    b ∘ ((φ.symm.prodCongr (Homeomorph.refl ℝ)).trans Homeomorph.sigmaProdDistrib)
  have hcd : ∀ (i : Fin n) k t, c (φ ⟨i, k⟩, t) = band i (k, t) := fun i k t => by
    show b (Homeomorph.sigmaProdDistrib (φ.symm (φ ⟨i, k⟩), t)) = _
    rw [φ.symm_apply_apply]
    rfl
  refine ⟨φ, c, hb.comp (Homeomorph.isOpenEmbedding _), fun x => ?_, hcd, fun A => ?_⟩
  · obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective x
    exact hcd i k 0
  · ext y
    simp only [mem_image, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective x
      exact ⟨i, (k, t), ht, (hcd i k t).symm⟩
    · rintro ⟨i, ⟨k, t⟩, ht, rfl⟩
      exact ⟨(φ ⟨i, k⟩, t), ht, hcd i k t⟩

/-- Finitely many disjoint open collars of tori in the interior, the middles injective on
fundamental groups. -/
structure TopBandFamily (X : Type) [TopologicalSpace X] where
  /-- The number of bands. -/
  n : ℕ
  /-- The bands. -/
  band : Fin n → (Circle × Circle) × ℝ → X
  isOpenEmbedding : ∀ i, IsOpenEmbedding (band i)
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (band i)) (range (band j))
  range_subset_interior : ∀ i, range (band i) ⊆ Canon.manifoldInterior 3 X
  isPi1Injective : ∀ i, Canon.IsPi1Injective (range fun k => band i (k, 0))

namespace TopBandFamily

variable {X : Type} [TopologicalSpace X] (S : TopBandFamily X)

/-- The union of the middles of the bands. -/
def middle : Set X := ⋃₀ range fun i => range fun k => S.band i (k, 0)

/-- The manifold cut along the bands. -/
def cut : Set X := (⋃ i, S.band i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ

/-- The two ends of the bands. -/
def ends : Set X := ⋃ i, S.band i '' {p | p.2 = 1 ∨ p.2 = -1}

/-- A component of the cut manifold. -/
def piece (x : X) : Set X := connectedComponentIn S.cut x

/-- The family without bands. -/
def empty (X : Type) [TopologicalSpace X] : TopBandFamily X where
  n := 0
  band i := i.elim0
  isOpenEmbedding i := i.elim0
  pairwise_disjoint i := i.elim0
  range_subset_interior i := i.elim0
  isPi1Injective i := i.elim0

theorem piece_subset (x : X) : S.piece x ⊆ S.cut := connectedComponentIn_subset _ _

theorem mem_piece {x : X} (hx : x ∈ S.cut) : x ∈ S.piece x := mem_connectedComponentIn hx

theorem isPreconnected_piece (x : X) : IsPreconnected (S.piece x) :=
  isPreconnected_connectedComponentIn

theorem isClosed_cut : IsClosed S.cut :=
  (isOpen_iUnion fun i => (S.isOpenEmbedding i).isOpenMap _
    (isOpen_Ioo.preimage continuous_snd)).isClosed_compl

theorem isClosed_piece {x : X} (hx : x ∈ S.cut) : IsClosed (S.piece x) := by
  rw [piece, connectedComponentIn_eq_image hx]
  exact S.isClosed_cut.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

theorem ends_subset_cut : S.ends ⊆ S.cut := by
  intro z hz
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hz
  simp only [cut, mem_compl_iff, mem_iUnion, not_exists]
  rintro j ⟨q, hq, hqp⟩
  obtain rfl : j = i := by_contra fun hij =>
    disjoint_left.1 (S.pairwise_disjoint hij) ⟨q, hqp⟩ (mem_range_self p)
  rw [(S.isOpenEmbedding j).injective hqp] at hq
  rcases hp with h | h <;> rw [mem_ofPred_eq, h] at hq <;> simp at hq

theorem ends_subset_interior : S.ends ⊆ Canon.manifoldInterior 3 X :=
  iUnion_subset fun i => (image_subset_range _ _).trans (S.range_subset_interior i)

section T2

variable [T2Space X]

/-- The bands are one collar of the union of the middles. -/
theorem exists_collar : ∃ c : ↥S.middle × ℝ → X, IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
    cutSet c = S.cut ∧ c '' {p | p.2 = 1 ∨ p.2 = -1} = S.ends ∧
    range c ⊆ Canon.manifoldInterior 3 X := by
  obtain ⟨φ, c, hc, h0, hcd, himg⟩ := exists_collar_of_bands S.isOpenEmbedding S.pairwise_disjoint
  refine ⟨c, hc, h0, congrArg compl (himg (Ioo (-1) 1)), himg {1, -1}, ?_⟩
  rintro _ ⟨⟨x, t⟩, rfl⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective x
  exact S.range_subset_interior i ⟨(k, t), (hcd i k t).symm⟩

omit [T2Space X] in
theorem isCompact_middle : IsCompact S.middle :=
  (finite_range _).isCompact_sUnion <| forall_mem_range.2 fun i =>
    isCompact_range ((S.isOpenEmbedding i).continuous.comp (continuous_id.prodMk continuous_const))

theorem isClosed_ends : IsClosed S.ends :=
  isClosed_iUnion_of_finite fun i => by
    rw [show {p : (Circle × Circle) × ℝ | p.2 = 1 ∨ p.2 = -1} = univ ×ˢ {1, -1} by ext p; simp]
    exact ((isCompact_univ.prod (toFinite _).isCompact).image
      (S.isOpenEmbedding i).continuous).isClosed

/-- The union of the middles is a surface without boundary. -/
theorem manifoldInterior_middle : Canon.manifoldInterior 2 ↥S.middle = univ := by
  obtain ⟨φ, -, -, -, -, -⟩ := exists_collar_of_bands S.isOpenEmbedding S.pairwise_disjoint
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective y
  let f : Circle × Circle → ↥S.middle := fun k => φ ⟨i, k⟩
  have hf : IsOpenEmbedding f := φ.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
  have : Nonempty (Circle × Circle) := ⟨k⟩
  exact (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff (n := 2)
    (hf.toOpenPartialHomeomorph f) (x := k) (by simp)).1
    (Canon.manifoldInterior_torus ▸ mem_univ k)

/-- The union of the middles is injective on fundamental groups. -/
theorem isPi1Injective_middle : Canon.IsPi1Injective S.middle := by
  refine isPi1Injective_of_forall_isClopen fun y ⟨_, ⟨i, rfl⟩, hy⟩ =>
    ⟨_, subset_sUnion_of_mem (mem_range_self i),
      ⟨(isCompact_range ((S.isOpenEmbedding i).continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed.preimage continuous_subtype_val, ?_⟩,
      hy, S.isPi1Injective i⟩
  convert ((S.isOpenEmbedding i).isOpen_range.preimage continuous_subtype_val :
    IsOpen (Subtype.val ⁻¹' range (S.band i) : Set ↥S.middle)) using 1
  ext ⟨z, _, ⟨j, rfl⟩, k, rfl⟩
  refine ⟨fun ⟨k', h⟩ => ⟨_, h⟩, fun ⟨q, hq⟩ => ?_⟩
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (S.pairwise_disjoint hij) ⟨q, hq⟩ ⟨(k, 0), rfl⟩
  exact ⟨k, rfl⟩

end T2

section Charted

variable [T2Space X] [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X]

/-- The boundary of a piece consists of the ends and of the boundary of the manifold in it. -/
theorem manifoldBoundary_piece {x : X} (hx : x ∈ S.cut) :
    Canon.manifoldBoundary 3 ↥(S.piece x) =
      Subtype.val ⁻¹' (S.ends ∪ Canon.manifoldBoundary 3 X) := by
  obtain ⟨c, hc, -, hcut, hends, -⟩ := S.exists_collar
  rw [← hcut] at hx
  rw [piece, ← hcut, ← hends, Canon.manifoldBoundary_eq_boundary (M := X)]
  exact TorusUniqueness.manifoldBoundary_piece S.isCompact_middle hc hx

/-- A piece is a manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_piece {x : X} (hx : x ∈ S.cut) :
    Canon.IsTopologicalManifoldWithBoundary 3 ↥(S.piece x) := by
  obtain ⟨c, hc, -, hcut, -, -⟩ := S.exists_collar
  rw [← hcut] at hx
  rw [piece, ← hcut]
  exact TorusUniqueness.isTopologicalManifoldWithBoundary_piece S.isCompact_middle hc hx
    S.manifoldInterior_middle

/-- A piece is injective on fundamental groups. -/
theorem isPi1Injective_piece (x : X) : Canon.IsPi1Injective (S.piece x) := by
  obtain ⟨c, hc, h0, hcut, -, -⟩ := S.exists_collar
  rw [piece, ← hcut]
  exact isPi1Injective_piece_of_collar S.isCompact_middle S.isPi1Injective_middle hc h0 x

/-- A piece of an orientable manifold is orientable. -/
theorem isOrientableManifold_piece {x : X} (hx : x ∈ S.cut)
    (hX : Canon.IsOrientableManifold 3 X) : Canon.IsOrientableManifold 3 ↥(S.piece x) := by
  obtain ⟨c, hc, -, hcut, -, -⟩ := S.exists_collar
  rw [← hcut] at hx
  rw [piece, ← hcut]
  exact TorusUniqueness.isOrientableManifold_piece S.isCompact_middle hc hx
    S.manifoldInterior_middle hX

/-- A piece of an irreducible manifold is irreducible. -/
theorem isIrreducible_piece {x : X} (hx : x ∈ S.cut) (hX : Canon.IsIrreducible X) :
    Canon.IsIrreducible ↥(S.piece x) := by
  obtain ⟨c, hc, -, hcut, hends, -⟩ := S.exists_collar
  rw [← hcut] at hx
  rw [piece, ← hcut]
  refine TorusUniqueness.isIrreducible_piece S.isCompact_middle hc hx S.manifoldInterior_middle hX
    fun z hz f hf hsub => ?_
  rw [hends] at hz hsub
  obtain ⟨i, ⟨k, σ⟩, hσ, rfl⟩ := mem_iUnion.1 hz
  let level : ℝ → C(Circle × Circle, X) := fun t =>
    ⟨fun k => S.band i (k, t), (S.isOpenEmbedding i).continuous.comp (by fun_prop)⟩
  have hhom : (level 0).Homotopic (level σ) := ⟨{
    toFun := fun u => S.band i (u.2, (u.1 : ℝ) * σ)
    continuous_toFun := (S.isOpenEmbedding i).continuous.comp (by fun_prop)
    map_zero_left := fun k => by simp [level]
    map_one_left := fun k => by simp [level] }⟩
  have hsub' : range (level σ) ⊆ S.ends :=
    range_subset_iff.2 fun k' => mem_iUnion.2 ⟨i, (k', σ), hσ, rfl⟩
  refine not_range_subset_ball (g := level σ) (fun p =>
    Canon.fundamentalGroup_map_injective_of_homotopic hhom (injective_map_of_isPi1Injective_range
      ((S.isOpenEmbedding i).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))
      (S.isPi1Injective i) p)) hf ?_
  exact ((isPreconnected_range (level σ).continuous).subset_connectedComponentIn
    ⟨k, rfl⟩ hsub').trans hsub

end Charted

/-- The image of a family under an embedding that is injective on fundamental groups. -/
def map {Y : Type} [TopologicalSpace Y] (hY : Canon.IsTopologicalManifoldWithBoundary 3 Y)
    (j : C(X, Y)) (hj : IsEmbedding j) (hji : ∀ x, Injective (FundamentalGroup.map j x)) :
    TopBandFamily Y where
  n := S.n
  band i := j ∘ S.band i
  isOpenEmbedding i := .of_continuous_injective_isOpenMap
    (j.continuous.comp (S.isOpenEmbedding i).continuous)
    (hj.injective.comp (S.isOpenEmbedding i).injective) fun W hW =>
      (TorusFamily.isOpen_image_and_subset_interior_torusLine hY hW
        (j.continuous.comp (S.isOpenEmbedding i).continuous).continuousOn
        (hj.injective.comp (S.isOpenEmbedding i).injective).injOn).1
  pairwise_disjoint i k hik := by
    show Disjoint (range (j ∘ S.band i)) (range (j ∘ S.band k))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hj.injective).2 (S.pairwise_disjoint hik)
  range_subset_interior i := by
    rw [← image_univ]
    exact (TorusFamily.isOpen_image_and_subset_interior_torusLine hY isOpen_univ
      (j.continuous.comp (S.isOpenEmbedding i).continuous).continuousOn
      (hj.injective.comp (S.isOpenEmbedding i).injective).injOn).2
  isPi1Injective i := by
    rw [show (range fun k => (j ∘ S.band i) (k, 0)) = j '' range fun k => S.band i (k, 0) by
      rw [← range_comp]; rfl]
    exact isPi1Injective_image hj hji (S.isPi1Injective i)

end TopBandFamily

end NormalSurfaces.TorusUniqueness

end
