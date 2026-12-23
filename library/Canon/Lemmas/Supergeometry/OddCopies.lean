import Canon.Lemmas.Supergeometry.OddFrames
import Canon.Lemmas.Supergeometry.OddUnion

/-!
# Disjoint unions of bordisms of dimension `0|1`

## Main definitions

* `Supermanifold.EuclideanBordism.disjointUnion B`: the disjoint union of bordisms `B i` over `X`.
* `Supermanifold.EuclideanBordism.copies P`: the bordism over `S` with one component for each of the
  maps `P i : S × ℝ^{0|1} → X`, with its frame `Supermanifold.EuclideanBordism.copiesFrame P`.
* `Supermanifold.EuclideanBordism.ofFrame φ`: the morphism from it that belongs to a frame.
-/

open TopologicalSpace Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u

/-- A finite family of proper maps gives a proper map on the disjoint union. -/
theorem isProperMap_sigma {ι : Type*} [Finite ι] {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    {S : Type*} [TopologicalSpace S] {f : ∀ i, Y i → S} (h : ∀ i, IsProperMap (f i)) :
    IsProperMap fun x : Σ i, Y i => f x.1 x.2 := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨continuous_sigma fun i => (h i).continuous, fun C hC => ?_, fun s => ?_⟩
  · have e : (fun x : Σ i, Y i => f x.1 x.2) '' C = ⋃ i, f i '' (Sigma.mk i ⁻¹' C) := by
      ext s
      simp
    rw [e]
    exact isClosed_iUnion_of_finite fun i => (h i).isClosedMap _ (hC.preimage continuous_sigmaMk)
  · have e : (fun x : Σ i, Y i => f x.1 x.2) ⁻¹' {s} = ⋃ i, Sigma.mk i '' (f i ⁻¹' {s}) := by
      refine Subset.antisymm (fun x hx => mem_iUnion.2 ⟨x.1, x.2, hx, rfl⟩) (iUnion_subset ?_)
      rintro i _ ⟨y, hy, rfl⟩
      exact hy
    rw [e]
    exact isCompact_iUnion fun i => ((h i).isCompact_preimage isCompact_singleton).image
      continuous_sigmaMk

theorem bijective_castSucc_last {k : ℕ} (A : Type*) : Function.Bijective
    (Sum.elim (fun x : Σ _ : Fin k, A => (⟨x.1.castSucc, x.2⟩ : Σ _ : Fin (k + 1), A))
      fun a => ⟨Fin.last k, a⟩) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨i, s⟩ | s) (⟨j, t⟩ | t) e
    · obtain ⟨h, e⟩ := Sigma.mk.inj_iff.1 e
      exact congrArg Sum.inl (Sigma.ext (Fin.castSucc_injective k h) e)
    · exact (Fin.castSucc_ne_last i (congrArg Sigma.fst e)).elim
    · exact (Fin.castSucc_ne_last j (congrArg Sigma.fst e).symm).elim
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  · rintro ⟨i, s⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    exacts [⟨.inr s, rfl⟩, ⟨.inl ⟨i, s⟩, rfl⟩]

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X] {M N S T : Supermanifold.{u}}

namespace SheafMap

/-- Two maps with the same map of spaces and the same pullbacks are equal. -/
theorem ext_of_pullback {F G : SheafMap I X M} (h : F.toContinuousMap = G.toContinuousMap)
    (h' : ∀ V a, F.pullback V a = M.restrict (h ▸ le_rfl :
      Opens.comap F.toContinuousMap V ≤ Opens.comap G.toContinuousMap V) (G.pullback V a)) :
    F = G := by
  obtain ⟨c, P, hP, hP'⟩ := F
  obtain ⟨d, Q, hQ, hQ'⟩ := G
  obtain rfl : c = d := h
  congr 1
  exact funext fun V => AlgHom.ext fun a => (h' V a).trans (M.restrict_refl _ _)

theorem pullback_congr {F G : SheafMap I X M} (h : F = G) (V : Opens X) (a : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯) :
    F.pullback V a = M.restrict (h ▸ le_rfl :
      Opens.comap F.toContinuousMap V ≤ Opens.comap G.toContinuousMap V) (G.pullback V a) := by
  subst h
  exact (M.restrict_refl _ _).symm

theorem comp_comp (F : SheafMap I X N) (f : Hom M N) (g : Hom S M) :
    (F.comp f).comp g = F.comp (f.comp g) :=
  rfl

variable {ι : Type} [Countable ι] {M : ι → Supermanifold.{u}} {p q : ℕ}
  {hp : ∀ i, (M i).evenDim = p} {hq : ∀ i, (M i).oddDim = q}

/-- The map from a disjoint union that is `F i` on the summand `M i`. -/
def disjointUnionDesc (F : ∀ i, SheafMap I X (M i)) :
    SheafMap I X (Supermanifold.disjointUnion M hp hq) where
  toContinuousMap := ⟨fun x : Σ i, (M i).space => (F x.1).toContinuousMap x.2,
    continuous_sigma fun i => (F i).toContinuousMap.continuous⟩
  pullback V := AlgHom.pi fun i => (F i).pullback V
  parity_pullback V f := funext fun i => (F i).parity_pullback V f
  pullback_restrict h f := funext fun i => (F i).pullback_restrict h f

theorem disjointUnion_ext {F G : SheafMap I X (Supermanifold.disjointUnion M hp hq)}
    (h : ∀ i, F.comp (Supermanifold.disjointUnionIncl i) = G.comp
      (Supermanifold.disjointUnionIncl i)) : F = G :=
  ext_of_pullback (ContinuousMap.ext fun x : Σ i, (M i).space =>
    congrArg (fun k : SheafMap I X (M x.1) => k.toContinuousMap x.2) (h x.1))
    fun V a => funext fun i => pullback_congr (h i) V a

end SheafMap

namespace EuclideanBordism

variable {ι : Type} [Finite ι] (B : ι → EuclideanBordism I X S) {p q : ℕ}
  (hp : ∀ i, (B i).total.evenDim = p) (hq : ∀ i, (B i).total.oddDim = q)

/-- The disjoint union of finitely many bordisms. -/
def disjointUnion : EuclideanBordism I X S where
  toOddFamily := .disjointUnion (fun i => (B i).toOddFamily) hp hq
  isProperMap := isProperMap_sigma fun i => (B i).isProperMap
  toTarget := .disjointUnionDesc (M := fun i => (B i).total) (hp := hp) (hq := hq)
    fun i => (B i).toTarget

variable {k : ℕ} (P : Fin k → OddPath I X S)

/-- The bordism with one component for each of the maps `P i : S × ℝ^{0|1} → X`. -/
def copies : EuclideanBordism I X S :=
  disjointUnion (fun i => single (P i)) (p := S.evenDim) (q := S.oddDim + 1) (fun _ => rfl)
    fun _ => rfl

/-- The inclusion of a component. -/
def copiesIncl (i : Fin k) : OddFamily.Isometry (.id S) (.line S) (copies P).toOddFamily :=
  OddFamily.disjointUnionIncl (Y := fun _ => .line S) i

/-- The frame that consists of the components. -/
def copiesFrame : (copies P).Frame S k :=
  ⟨⟨.id S, copiesIncl P⟩, by
    rintro t ⟨i, y⟩ rfl
    exact ⟨i, rfl, fun j hj => congrArg Sigma.fst hj⟩⟩

variable {P} {B : EuclideanBordism I X T}

/-- A morphism from a disjoint union of components, given by a frame. -/
def ofFrame (φ : B.Frame S k) (h : ∀ i, B.toTarget.comp (φ.map i).map = .ofOddPath (P i)) :
    Hom φ.base (copies P) B where
  toIsometry := OddFamily.disjointUnionDesc (Y := fun _ => .line S) (hp := fun _ => rfl)
    (hq := fun _ => rfl) φ.map
  existsUnique t y hy := by
    obtain ⟨i, hi, hu⟩ := φ.2 t y hy
    refine ⟨⟨i, t⟩, ⟨rfl, hi⟩, ?_⟩
    rintro ⟨j, _⟩ ⟨rfl, hj⟩
    exact congrArg (Sigma.mk · _) (hu j hj)
  toTarget_comp := SheafMap.disjointUnion_ext (M := fun _ => oddLine S) (hp := fun _ => rfl)
    (hq := fun _ => rfl) fun i => (SheafMap.comp_comp _ _ _).trans
      ((congrArg B.toTarget.comp (disjointUnionDesc_comp_disjointUnionIncl _ i)).trans (h i))

theorem isImage_ofFrame (φ : B.Frame S k)
    (h : ∀ i, B.toTarget.comp (φ.map i).map = .ofOddPath (P i)) :
    (copiesFrame P).IsImage (ofFrame φ h).toIsometry id φ :=
  ⟨rfl, fun _ => rfl⟩

end EuclideanBordism

end Supermanifold

end
