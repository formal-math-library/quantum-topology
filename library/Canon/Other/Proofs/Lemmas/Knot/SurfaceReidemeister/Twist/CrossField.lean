import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Cross products on an oriented three-manifold

An oriented three-manifold carries a smooth field of bilinear products that completes every pair
of independent tangent vectors to a positive frame. It is glued by a partition of unity from cross
products in coordinates, the positivity being a convex condition.
-/

noncomputable section

open Module Set Bundle Filter
open scoped Manifold ContDiff Topology Matrix

namespace Canon

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (h : finrank ℝ V = 3)

/-- Three vectors as a frame indexed by the dimension. -/
def frameTriple (a b c : V) : Fin (finrank ℝ V) → V := fun k => ![a, b, c] (Fin.cast h k)

/-- The last place of a frame of three vectors is linear. -/
lemma frameTriple_update (a b c : V) :
    frameTriple h a b c =
      Function.update (frameTriple h a b 0) (Fin.cast h.symm 2) c := by
  refine Function.eq_update_iff.2 ⟨by simp [frameTriple], fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, Fin.cast h.symm j = k := ⟨Fin.cast h k, Fin.ext rfl⟩
  fin_cases j
  · rfl
  · rfl
  · exact absurd rfl hk

/-- The vectors that complete two given vectors to a positive frame form a convex set. -/
lemma convex_setOf_isPositiveFrame (o : Orientation ℝ V (Fin (finrank ℝ V))) (a b : V) :
    Convex ℝ {c | IsPositiveFrame o (frameTriple h a b c)} := by
  induction o using Module.Ray.ind with | h f hf =>
  simp only [isPositiveFrame_rayOfNeZero]
  let ℓ := f.toMultilinearMap.toLinearMap (frameTriple h a b 0) (Fin.cast h.symm 2)
  have hℓ : ∀ c, ℓ c = f (frameTriple h a b c) := fun c =>
    congrArg f (frameTriple_update h a b c).symm
  simpa only [hℓ] using convex_halfSpace_gt ℓ.isLinear (0 : ℝ)

/-- Maps that preserve orientations take positive triples to positive triples. -/
lemma PreservesOrientation.isPositiveFrame_frameTriple {W : Type*} [AddCommGroup W] [Module ℝ W]
    {h' : finrank ℝ W = 3} {A : V →ₗ[ℝ] W} {o : Orientation ℝ V (Fin (finrank ℝ V))}
    {o' : Orientation ℝ W (Fin (finrank ℝ W))} (hA : PreservesOrientation A o o') (a b c : V) :
    IsPositiveFrame o' (frameTriple h' (A a) (A b) (A c)) ↔
      IsPositiveFrame o (frameTriple h a b c) := by
  rw [hA.2]
  refine iff_of_eq (congrArg _ (funext fun k => ?_))
  obtain ⟨j, rfl⟩ : ∃ j, Fin.cast h'.symm j = k := ⟨Fin.cast h' k, by simp⟩
  fin_cases j <;> rfl

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An oriented space of dimension three has a cross product: a bilinear product that completes
independent pairs to positive frames. -/
lemma exists_cross (h : finrank ℝ E = 3) (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ B : E →L[ℝ] E →L[ℝ] E, ∀ a b, LinearIndependent ℝ ![a, b] →
      IsPositiveFrame o (frameTriple h a b (B a b)) := by
  induction o using Module.Ray.ind with | h f hf =>
  let e := finBasisOfFinrankEq ℝ E h
  let g : E [⋀^Fin 3]→ₗ[ℝ] ℝ := f.domDomCongr (finCongr h)
  have hg : ∀ a b c, f (frameTriple h a b c) = g ![a, b, c] := fun _ _ _ => rfl
  have hge : g e ≠ 0 := by
    refine (g.map_basis_ne_zero_iff e).2 fun h0 => hf ?_
    exact AlternatingMap.domDomCongr_eq_zero_iff (finCongr h) f |>.1 h0
  let φ : E →ₗ[ℝ] Fin 3 → ℝ := e.equivFun.toLinearMap
  let ψ : E →ₗ[ℝ] E →ₗ[ℝ] E :=
    (((crossProduct : (Fin 3 → ℝ) →ₗ[ℝ] _).compl₁₂ φ φ).compr₂ e.equivFun.symm.toLinearMap)
  let B : E →L[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).toLinearMap ∘ₗ
      (g e • ψ))
  refine ⟨B, fun a b hab => ?_⟩
  rw [isPositiveFrame_rayOfNeZero, hg, g.eq_smul_basis_det e, AlternatingMap.smul_apply,
    smul_eq_mul]
  have hB : B a b = g e • e.equivFun.symm (φ a ⨯₃ φ b) := rfl
  have hdet : e.det ![a, b, B a b] = g e * ((φ a ⨯₃ φ b) ⬝ᵥ (φ a ⨯₃ φ b)) := by
    rw [hB, Basis.det_apply]
    have hm : e.toMatrix ![a, b, g e • e.equivFun.symm (φ a ⨯₃ φ b)] =
        (Matrix.of ![φ a, φ b, g e • (φ a ⨯₃ φ b)]).transpose := by
      ext i j
      rw [Basis.toMatrix_apply, ← Basis.equivFun_apply, Matrix.transpose_apply, Matrix.of_apply]
      fin_cases j
      · rfl
      · rfl
      · show e.equivFun (g e • e.equivFun.symm (φ a ⨯₃ φ b)) i = (g e • (φ a ⨯₃ φ b)) i
        rw [map_smul, LinearEquiv.apply_symm_apply]
    rw [hm, Matrix.det_transpose]
    change Matrix.det ![φ a, φ b, g e • (φ a ⨯₃ φ b)] = _
    rw [← triple_product_eq_det, triple_product_permutation,
      triple_product_permutation]
    simp only [smul_dotProduct, smul_eq_mul]
  rw [hdet, ← mul_assoc]
  refine mul_pos (mul_self_pos.2 hge) ?_
  have hne : φ a ⨯₃ φ b ≠ 0 := by
    rw [crossProduct_ne_zero_iff_linearIndependent]
    exact LinearIndependent.pair_iff.2 fun s t hst => LinearIndependent.pair_iff.1 hab s t
      (e.equivFun.injective (by rw [map_add, map_smul, map_smul, map_zero]; exact hst))
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => hne
    (funext fun i => mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0.symm i
        (Finset.mem_univ i)))

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace H M]
  [IsManifold J ∞ M]

variable (J) in
/-- A smooth field of bilinear products completing independent pairs to positive frames. -/
structure IsCrossField (h : finrank ℝ E = 3) (o : ManifoldOrientation J M)
    (K : Π x : M, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] TangentSpace J x) : Prop where
  smooth : ContMDiff J (J.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞ fun x =>
    TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun x : M => TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] TangentSpace J x) x (K x)
  positive : ∀ x (a b : E), LinearIndependent ℝ ![a, b] →
    IsPositiveFrame (o.orient x) (frameTriple h a b (K x a b))

/-- An oriented three-manifold has a smooth field of cross products. -/
theorem exists_isCrossField (h : finrank ℝ E = 3) (o : ManifoldOrientation J M) :
    ∃ K, IsCrossField J h o K := by
  have := J.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  let V : M → Type _ := fun x => TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] TangentSpace J x
  let t : ∀ x, Set (V x) := fun x => {L | ∀ a b : E, LinearIndependent ℝ ![a, b] →
    IsPositiveFrame (o.orient x) (frameTriple h a b (L a b))}
  have hconv : ∀ x, Convex ℝ (t x) := fun x L hL L' hL' r s hr hs hrs a b hab =>
    convex_setOf_isPositiveFrame h (o.orient x) a b (hL a b hab) (hL' a b hab) hr hs hrs
  obtain ⟨K, hK⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) J V t hconv
    fun x₀ => by
      obtain ⟨B, hB⟩ := exists_cross h (o.orient x₀)
      let e := trivializationAt (E →L[ℝ] E →L[ℝ] E) V x₀
      let U := {y | PreservesOrientation (tangentCoordChange J y x₀ y).toLinearMap
        (o.orient y) (o.orient x₀)} ∩ (chartAt H x₀).source ∩ e.baseSet
      refine ⟨U, inter_mem (inter_mem (o.eventually_preserves x₀)
        ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)))
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ V x₀)),
        fun y => e.symm y B, ?_, fun y hy a b hab => ?_⟩
      · have hsec := (e.contMDiffOn_section_baseSet_iff (n := ∞) (IB := J)
          (F := E →L[ℝ] E →L[ℝ] E) (s := fun y => e.symm y B)).2 ?_
        · exact hsec.mono fun y hy => hy.2
        exact (contMDiffOn_const (c := B)).congr fun y hy =>
          congrArg Prod.snd (e.apply_mk_symm hy B)
      · obtain ⟨⟨ho, hs⟩, hb⟩ := hy
        set D := tangentCoordChange J y x₀ y with hD
        have hsym : ∀ w : E, (trivializationAt E (TangentSpace J (M := M)) x₀).symm y (D w) = w := by
          intro w
          rw [← Trivialization.symmL_apply (R := ℝ)]
          swap; · exact hs
          rw [TangentBundle.symmL_trivializationAt_eq_core hs]
          exact tangentCoordChange_symm (I := J) hs (mem_chart_source H y) w
        have key : D ((e.symm y B) a b) = B (D a) (D b) := by
          have e1 : (e ⟨y, e.symm y B⟩).2 = B := congrArg Prod.snd (e.apply_mk_symm hb B)
          rw [show e = trivializationAt (E →L[ℝ] E →L[ℝ] E) V x₀ from rfl,
            hom_trivializationAt_apply] at e1
          conv_rhs => rw [← e1]
          rw [inCoordinates_apply_eq₂ hs hs hs, hsym, hsym,
            ← Trivialization.continuousLinearMapAt_apply ℝ,
            TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hs]
          rfl
        have hinj : Function.Injective D := ho.bijective.1
        refine (ho.isPositiveFrame_frameTriple (h' := h) h a b _).1 ?_
        have := hB (D a) (D b) <| LinearIndependent.pair_iff.2 fun s t hst =>
          LinearIndependent.pair_iff.1 hab s t
            (hinj (by rw [map_add, map_smul, map_smul, map_zero]; exact hst))
        rwa [← key] at this
  exact ⟨K, K.contMDiff, fun x => hK x⟩

namespace IsCrossField

variable {h : finrank ℝ E = 3} {o : ManifoldOrientation J M}
  {K : Π x : M, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] TangentSpace J x}

omit [T2Space M] [SecondCountableTopology M] in
/-- The product of two fields along a map is smooth where they are. -/
lemma contMDiffAt_apply (hK : IsCrossField J h o K) {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I : ModelWithCorners ℝ E'' H''}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N] {γ : N → M}
    {a b : Π y, TangentSpace J (γ y)} {z : N}
    (ha : ContMDiffAt I J.tangent ∞ (fun y => (⟨γ y, a y⟩ : TangentBundle J M)) z)
    (hb : ContMDiffAt I J.tangent ∞ (fun y => (⟨γ y, b y⟩ : TangentBundle J M)) z) :
    ContMDiffAt I J.tangent ∞
      (fun y => (⟨γ y, K (γ y) (a y) (b y)⟩ : TangentBundle J M)) z :=
  ContMDiffAt.clm_bundle_apply₂ (((hK.smooth _).comp z (Bundle.contMDiffAt_totalSpace.1 ha).1)) ha hb

end IsCrossField

end Canon
