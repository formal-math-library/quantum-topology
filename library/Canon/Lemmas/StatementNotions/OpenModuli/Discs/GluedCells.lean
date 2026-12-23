/-
Cells of surfaces that are glued from strips and discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FlagChains
import Canon.Lemmas.StatementNotions.OpenModuli.NerveCells

/-!
# Cells of glued surfaces

Let a surface be glued from discs and from strips, which have one filling system only. The filling
systems of the discs are embedded into those of the surface, and chains of the one are composed with
the strips to chains of the other. Embeddings onto upper sets map cells to cells.

## Main definitions

* `StatementNotions.OpenModuli.IsCell`: the cells of a poset.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.addStrips`: filling systems of the discs on
  the surface.

## Main results

* `StatementNotions.OpenModuli.IsCell.map`: the images of cells.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.exists_cross_chains`
-/

open CategoryTheory Simplicial ChainFactorization Opposite Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet Finsupp SurfaceFamily

variable {K : Type u} [Field K]

section Cells

variable {P P' : Type u} [PartialOrder P] [PartialOrder P'] {dim : P → ℕ} {dim' : P' → ℕ} {b : P}

variable (dim) in
/-- A cell over `b`: the cone of a top cycle above `b`. -/
def IsCell (b : P) (x : (ofSSet (nerve P)).Chains K 0) : Prop :=
  x ≠ 0 ∧ ∃ y ∈ linkCycles K dim b, toLists K x = listCone K b y

theorem IsCell.smul {x : (ofSSet (nerve P)).Chains K 0} (hx : IsCell dim b x) {k : K} (hk : k ≠ 0) :
    IsCell dim b (k • x) := by
  obtain ⟨hx, y, hy, hxy⟩ := hx
  exact ⟨smul_ne_zero hk hx, _, Submodule.smul_mem _ k hy, by rw [map_smul, map_smul, hxy]⟩

/-- An embedding onto the elements above some element maps cells to cells. -/
theorem IsCell.map (h : HasSphericalLinks K dim) (h' : HasSphericalLinks K dim') (e : P ↪o P')
    (he : IsUpperSet (range e)) {x : (ofSSet (nerve P)).Chains K 0} (hx : IsCell dim b x) :
    IsCell dim' (e b) ((homOfSSet (nerveMap e.monotone.functor)).mapChains K 0 x) := by
  obtain ⟨hx, y, hy, hxy⟩ := hx
  have hl := toLists_mapChains (K := K) e.strictMono x
  refine ⟨fun h0 => hx (toLists_injective K ?_), _, lmapDomain_mem_linkCycles e.strictMono
    (h.dim_eq_of_orderEmbedding h' e he) hy, ?_⟩
  · rw [map_zero]
    refine mapDomain_injective (List.map_injective_iff.2 e.injective) ?_
    rw [← lmapDomain_apply K K, ← hl, mapDomain_zero]
    exact (congrArg _ h0).trans (map_zero _)
  · rw [← lmapDomain_listCone, ← hxy]
    exact hl

/-- The same for monotone maps of posets in the lowest universe. -/
theorem IsCell.mapChains {P P' : Type} [PartialOrder P] [PartialOrder P'] {dim : ULift.{u} P → ℕ}
    {dim' : ULift.{u} P' → ℕ} (h : HasSphericalLinks K dim) (h' : HasSphericalLinks K dim')
    {f : P →o P'} (hf : ∀ a b, f a ≤ f b → a ≤ b) (hf' : IsUpperSet (range f)) {b : P}
    {x : (ofSSet (nerve (ULift.{u} P))).Chains K 0} (hx : IsCell dim ⟨b⟩ x) : IsCell dim' ⟨f b⟩
      ((homOfSSet (nerveMap (OrderHom.uliftMap f).monotone.functor)).mapChains K 0 x) :=
  hx.map h h' (.ofMapLEIff (fun a => ⟨f a.down⟩) fun _ _ => ⟨hf _ _, fun h => f.monotone h⟩) (by
    rintro _ ⟨x⟩ hx ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hf' hx ⟨_, rfl⟩
    exact ⟨⟨z⟩, rfl⟩)

/-- The nerve of one element has one nondegenerate simplex. -/
theorem exists_eq_smul_chain [Subsingleton P] (b : P) (x : (ofSSet (nerve P)).Chains K 0) :
    ∃ k : K, x = k • chain K 0 (X := ofSSet (nerve P)) (n := 0) (ComposableArrows.mk₀ b) := by
  have h := toLists_chain K (σ := (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌))
    (SSet.nondegenerate_zero _ ▸ trivial)
  refine ⟨toLists K x [b], toLists_injective K (Finsupp.ext fun σ => ?_)⟩
  rw [map_smul, h, List.ofFn_succ, List.ofFn_zero, smul_single, smul_eq_mul, mul_one]
  obtain _ | ⟨c, _ | ⟨c', σ⟩⟩ := σ
  · rw [toLists_nil, single_eq_of_ne (by simp)]
  · rw [Subsingleton.elim c b]
    exact single_eq_same.symm
  · rw [single_eq_of_ne (by simp)]
    by_contra h0
    exact (List.rel_of_pairwise_cons ((mem_supported K _).1 (toLists_mem K x)
      (mem_support_iff.2 h0)).1 List.mem_cons_self).ne (Subsingleton.elim _ _)

end Cells

/-- Maps of glued surfaces respect the union of all arcs of one piece and some arcs of the other. -/
theorem IsEmbeddingFamily.image_range_union {n : ℕ} {M N P M' N' P' : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 2) M'] [TopologicalSpace N']
    [ChartedSpace (EuclideanHalfSpace 2) N'] [TopologicalSpace P']
    [ChartedSpace (EuclideanHalfSpace 2) P'] {i : ExtendedSimplex n → M → P}
    {j : ExtendedSimplex n → N → P} {i' : ExtendedSimplex n → M' → P'}
    {j' : ExtendedSimplex n → N' → P'} {φ : ExtendedSimplex n → M → M'}
    {ψ : ExtendedSimplex n → N → N'} {χ : ExtendedSimplex n → P → P'} (hi : IsEmbeddingFamily i)
    (hj : IsEmbeddingFamily j) (hi' : IsEmbeddingFamily i') (hj' : IsEmbeddingFamily j')
    (hφ : IsEmbeddingFamily φ) (hφs : ∀ b, Function.Surjective (φ b)) (hψ : IsEmbeddingFamily ψ)
    (hχ : IsEmbeddingFamily χ) (e : ∀ b x, χ b (i b x) = i' b (φ b x))
    (e' : ∀ b x, χ b (j b x) = j' b (ψ b x)) (A : Set (ArcClass ((𝓡∂ 2).boundary N))) :
    hχ.arcs '' (range hi.arcs ∪ hj.arcs '' A) = range hi'.arcs ∪ hj'.arcs '' (hψ.arcs '' A) := by
  rw [image_union, ← image_univ, hi.image_arcs_image_arcs hχ hφ hi' e, image_univ,
    (hφ.bijective_arcs hφs).2.range_eq, image_univ, hj.image_arcs_image_arcs hχ hψ hj' e']

section Surfaces

variable {L : Type u} {α β γ : OpenBoundary L} {B : SurfaceFamily α.1 γ.1 0}
  {D : SurfaceFamily γ.1 β.1 0} {Z : SurfaceFamily α.1 β.1 0} {i j} {d : ℤ}

/-- An oriented surface with one constant filling system. -/
def SurfaceFamily.constFilling {T : OrientationTheory L} (A : B.Fillings) (a : T.Or B) (P : Type)
    [Preorder P] : FlaggedFamily T α.1 γ.1 0 P :=
  ⟨B, a, fun _ => A.1, fun _ => A.2, monotone_const⟩

/-- The chains of filling systems of a surface that has one only. -/
theorem SurfaceFamily.exists_chains_eq_smul [Subsingleton B.Fillings] (A : B.Fillings)
    (a : (orientationTheory L).Or B) {x : (ofSSet (nerve (ULift.{u} B.Fillings))).Chains K 0}
    (hx : x ≠ 0) : ∃ k : K, k ≠ 0 ∧ (B.allFillings a).chains K d x =
      k • chain K d (n := 0) (flagClass (B.constFilling A a (Fin (0 + 1)))) := by
  obtain ⟨k, rfl⟩ := exists_eq_smul_chain ⟨A⟩ x
  refine ⟨k, fun h0 => hx (by rw [h0, zero_smul]), ?_⟩
  rw [map_smul]
  exact congrArg _ (((B.allFillings a).chains_chain K d _).trans (congrArg _ (flagClass_eq.2
    (GluingSystem.joined_of_iso (B.constFilling A a (Fin (0 + 1))).exists_isIso_pull_id))))

/-- The chains of filling systems of the surface of a type. -/
theorem chains_coverFillingFlags (o : ∀ t : ThickType α.1 β.1, (orientationTheory L).Or t.surface)
    (t : ThickType α.1 β.1) :
    (coverFillingFlags o).chains K d t = (t.surface.allFillings (o t)).chains K d :=
  chains_ext fun A => ((coverFillingFlags o).chains_chain K d _).trans ((congrArg _ (flagClass_eq.2
    (((flagSystem _).joined _ _ _).symm (GluingSystem.joined_of_iso
      (flaggedType o t A).exists_isIso_pull_id)))).trans
        ((t.surface.allFillings (o t)).chains_chain K d A).symm)

namespace SurfaceFamily.IsComposite

/-- Filling systems of discs are filling systems of the surface that is glued from strips and
discs. -/
def addStrips (h : SurfaceFamily.IsComposite B D Z i j) (hB : B.IsFilling univ) :
    D.Fillings →o Z.Fillings where
  toFun A := ⟨range h.left.isEmbeddingFamily.arcs ∪ h.right.isEmbeddingFamily.arcs '' A.1,
    image_univ ▸ h.isFilling hB A.2⟩
  monotone' _ _ h' := union_subset_union_right _ (image_mono h')

/-- **Chains of filling systems of discs** that are glued to strips. -/
theorem exists_cross_chains (h : SurfaceFamily.IsComposite B D Z i j) (hB : B.IsFilling univ)
    [Subsingleton B.Fillings] {a : (orientationTheory L).Or B} {b : (orientationTheory L).Or D}
    {o : (orientationTheory L).Or Z} (ho : (orientationTheory L).Glues i j a b o)
    {x : (ofSSet (nerve (ULift.{u} B.Fillings))).Chains K 0} (hx : x ≠ 0) : ∃ k : K, k ≠ 0 ∧ ∀ c,
      ((fillingFlags (orientationTheory L)).comp α γ β).cross K d ((D.allFillings b).chains K d c)
        ((B.allFillings a).chains K d x) = k • (Z.allFillings o).chains K d ((homOfSSet (nerveMap
          (OrderHom.uliftMap (h.addStrips hB)).monotone.functor)).mapChains K 0 c) := by
  obtain ⟨k, hk, hx'⟩ := exists_chains_eq_smul (d := d) ⟨univ, hB⟩ a hx
  let z : FlaggedFamily (orientationTheory L) α.1 β.1 0 D.Fillings :=
    ⟨Z, o, fun A => (h.addStrips hB A).1, fun A => (h.addStrips hB A).2, fun _ _ h' =>
      (h.addStrips hB).monotone h'⟩
  have h1 {α β : OpenBoundary L} {P : Type} [PartialOrder P]
      (x : FlaggedFamily (orientationTheory L) α.1 β.1 0 P) :
      (flagSystem (orientationTheory L)).joined α β (.of P) x (x.pull id .id) :=
    ((flagSystem (orientationTheory L)).joined _ _ _).symm
      (GluingSystem.joined_of_iso x.exists_isIso_pull_id)
  refine ⟨k, hk, fun c => ?_⟩
  have h2 := (B.constFilling ⟨univ, hB⟩ a D.Fillings).comp_chains K d
    (v := B.constFilling ⟨univ, hB⟩ a _) (η := ⟨fun _ => 0, monotone_const⟩) (h1 _)
    (y := D.allFillings b) (z := z) ⟨h, ho, fun _ => congrArg (· ∪ _) image_univ.symm⟩ c
  rw [hx', map_smul, h2, z.chains_eq K d (h1 z)]
  exact congrArg _ ((Z.allFillings o).chains_pull K d (h.addStrips hB) c)

end SurfaceFamily.IsComposite

end Surfaces

end StatementNotions.OpenModuli

end
